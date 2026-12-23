// SPDX-License-Identifier: MIT
//! Dependency-free host driver for tools/check_interop.py.
//! Only deterministic test keys pass through this program.

#![cfg_attr(
    all(target_arch = "arm", target_feature = "neon"),
    feature(stdarch_arm_neon_intrinsics)
)]

#[path = "../src/shrincs.rs"]
mod shrincs;

use shrincs::{FxmssStructure, SignaturePath, TreeCache, TreeShape};
use std::io::{self, BufRead, Write};

struct Key {
    secret: [u8; 82],
    public: [u8; 48],
    structure: FxmssStructure,
    cache: Option<TreeCache>,
}

fn decode(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0, "odd hex length");
    s.as_bytes()
        .chunks_exact(2)
        .map(|c| {
            let h = (c[0] as char).to_digit(16).expect("invalid hex");
            let l = (c[1] as char).to_digit(16).expect("invalid hex");
            ((h << 4) | l) as u8
        })
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        write!(&mut out, "{b:02x}").unwrap();
    }
    out
}

fn reject_tampering(key: &Key, message: &[u8], ctx: &[u8], signature: &[u8]) {
    assert!(shrincs::shrincs_verify(
        message,
        signature,
        ctx,
        &key.public
    ));
    let mut changed_message = message.to_vec();
    changed_message.push(0x5a);
    assert!(!shrincs::shrincs_verify(
        &changed_message,
        signature,
        ctx,
        &key.public
    ));
    let mut changed_ctx = ctx.to_vec();
    if changed_ctx.is_empty() {
        changed_ctx.push(1);
    } else {
        changed_ctx[0] ^= 1;
    }
    assert!(!shrincs::shrincs_verify(
        message,
        signature,
        &changed_ctx,
        &key.public
    ));
    for offset in [0, 1, 17, signature.len() / 2, signature.len() - 1] {
        let mut changed = signature.to_vec();
        changed[offset] ^= 1;
        assert!(
            !shrincs::shrincs_verify(message, &changed, ctx, &key.public),
            "signature mutation accepted at offset {offset}"
        );
    }
    // Both component roots must be bound even on the other signing path.
    for offset in [0, 16, 32] {
        let mut changed = key.public;
        changed[offset] ^= 1;
        assert!(!shrincs::shrincs_verify(message, signature, ctx, &changed));
    }
    assert!(!shrincs::shrincs_verify(message, &[], ctx, &key.public));
    assert!(!shrincs::shrincs_verify(
        message,
        &signature[..signature.len() - 1],
        ctx,
        &key.public
    ));
    let mut extended = signature.to_vec();
    extended.push(0);
    assert!(!shrincs::shrincs_verify(
        message,
        &extended,
        ctx,
        &key.public
    ));
    assert!(!shrincs::shrincs_verify(
        message,
        signature,
        &[0u8; 256],
        &key.public
    ));
}

fn check_cache(key: &Key) {
    let Some(cache) = key.cache.as_ref() else {
        return;
    };
    let encoded = cache.to_bytes(&key.secret).unwrap();
    assert_eq!(cache.len_bytes(), encoded.len());
    let reloaded = TreeCache::from_bytes(&encoded, &key.secret, key.structure).unwrap();
    assert_eq!(
        reloaded.to_bytes(&key.secret).unwrap(),
        encoded,
        "cache serialization round trip"
    );
    for offset in [0, 8, encoded.len() / 2, encoded.len() - 1] {
        let mut changed = encoded.clone();
        changed[offset] ^= 1;
        assert!(
            TreeCache::from_bytes(&changed, &key.secret, key.structure).is_err(),
            "corrupt cache accepted at offset {offset}"
        );
    }
    // A recomputed public SHA-256 checksum must never pass as a cache MAC.
    let header = 110;
    let stateful_leaf_bytes = (1usize << key.structure.depth) * 16;
    for offset in [header, header + stateful_leaf_bytes, encoded.len() - 33] {
        let mut changed = encoded.clone();
        changed[offset] ^= 1;
        let end = changed.len() - 32;
        let checksum = shrincs::sha256(&changed[..end]);
        changed[end..].copy_from_slice(&checksum);
        assert!(
            TreeCache::from_bytes(&changed, &key.secret, key.structure).is_err(),
            "altered cache accepted after recomputing its checksum at offset {offset}"
        );
    }
    assert!(TreeCache::from_bytes(&[], &key.secret, key.structure).is_err());
    assert!(
        TreeCache::from_bytes(&encoded[..encoded.len() - 1], &key.secret, key.structure).is_err()
    );
    let mut extended = encoded.clone();
    extended.push(0);
    assert!(TreeCache::from_bytes(&extended, &key.secret, key.structure).is_err());
    let mut wrong_key = key.secret;
    wrong_key[48] ^= 1;
    assert!(TreeCache::from_bytes(&encoded, &wrong_key, key.structure).is_err());
    let wrong_structure =
        FxmssStructure::new(TreeShape::Balanced, key.structure.depth + 1).unwrap();
    assert!(TreeCache::from_bytes(&encoded, &key.secret, wrong_structure).is_err());
}

fn main() {
    // These changed in the v0.2.0 draft and can regress independently of KATs.
    assert!(FxmssStructure::new(TreeShape::Balanced, 0).is_err());
    assert!(FxmssStructure::new(TreeShape::Unbalanced, 0).is_err());
    assert!(FxmssStructure::new(TreeShape::Balanced, 65).is_err());
    assert!(FxmssStructure::from_bytes([2, 8]).is_err());

    let mut key: Option<Key> = None;
    for line in io::stdin().lock().lines() {
        let line = line.expect("read command");
        let p: Vec<&str> = line.split('\t').collect();
        match p[0] {
            "key" => {
                assert_eq!(p.len(), 5);
                let shape = match p[1] {
                    "balanced" => TreeShape::Balanced,
                    "unbalanced" => TreeShape::Unbalanced,
                    _ => panic!("unknown tree shape"),
                };
                let structure = FxmssStructure::new(shape, p[2].parse().unwrap()).unwrap();
                let seed: [u8; 48] = decode(p[3]).try_into().expect("seed length");
                let (secret, public) = shrincs::shrincs_keygen(&seed, structure).unwrap();
                let cache = if p[4] == "cached" {
                    let generated = shrincs::shrincs_keygen_cached(&seed, structure).unwrap();
                    assert_eq!(generated.seckey, secret, "cached keygen secret differs");
                    assert_eq!(generated.pubkey, public, "cached keygen public differs");
                    let serialized = generated.cache.to_bytes(&secret).unwrap();
                    Some(TreeCache::from_bytes(&serialized, &secret, structure).unwrap())
                } else {
                    None
                };
                assert_eq!(shrincs::shrincs_pubkey_from_seckey(&secret), public);
                let next = Key {
                    secret,
                    public,
                    structure,
                    cache,
                };
                check_cache(&next);
                assert!(
                    shrincs::shrincs_sign(b"m", &[0u8; 256], &next.secret, Some(0), None).is_err()
                );
                let cache_size = next.cache.as_ref().map_or(0, TreeCache::len_bytes);
                println!(
                    "key\t{}\t{}\t{}",
                    hex(&next.secret),
                    hex(&next.public),
                    cache_size
                );
                key = Some(next);
            }
            "sign" => {
                assert_eq!(p.len(), 5);
                let key = key.as_ref().expect("generate key first");
                let ctr = if p[1] == "-" {
                    None
                } else {
                    Some(p[1].parse::<u64>().unwrap())
                };
                let message = decode(p[2]);
                let ctx = decode(p[3]);
                let randomness: Option<[u8; 16]> = if p[4] == "-" {
                    None
                } else {
                    Some(decode(p[4]).try_into().expect("randomness length"))
                };
                let (plain, path) =
                    shrincs::shrincs_sign(&message, &ctx, &key.secret, ctr, randomness.as_ref())
                        .unwrap();
                if let Some(cache) = key.cache.as_ref() {
                    let result = shrincs::shrincs_sign_cached(
                        &message,
                        &ctx,
                        &key.secret,
                        ctr,
                        randomness.as_ref(),
                        cache,
                    );
                    if ctr.is_some()
                        && shrincs::shrincs_sf_leaf_select(key.structure, ctr).is_none()
                    {
                        // The app API keeps an explicit XMSS request from silently
                        // falling back to a stateless signature.
                        assert!(matches!(result, Err(shrincs::ShrincsError::StateExhausted)));
                    } else {
                        let (cached, cached_path) = result.unwrap();
                        assert_eq!(plain, cached, "cache changes signature bytes");
                        assert_eq!(path, cached_path, "cache changes signature path");
                    }
                }
                assert_eq!(
                    plain.len(),
                    shrincs::expected_signature_size(key.structure, ctr)
                );
                assert_eq!(shrincs::inspect_signature_path(&plain), Some(path));
                let expected_stateless =
                    shrincs::shrincs_sf_leaf_select(key.structure, ctr).is_none();
                assert_eq!(matches!(path, SignaturePath::Stateless), expected_stateless);
                reject_tampering(key, &message, &ctx, &plain);
                println!("signature\t{}", hex(&plain));
            }
            "verify" => {
                assert_eq!(p.len(), 5);
                let message = decode(p[1]);
                let ctx = decode(p[2]);
                let public: [u8; 48] = decode(p[3]).try_into().expect("public key length");
                let signature = decode(p[4]);
                println!(
                    "verify\t{}",
                    shrincs::shrincs_verify(&message, &signature, &ctx, &public)
                );
            }
            "quit" => break,
            _ => panic!("unknown command"),
        }
        io::stdout().flush().unwrap();
    }
}
