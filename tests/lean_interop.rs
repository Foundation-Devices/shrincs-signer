// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT
//! Synthetic app transactions for tools/check_lean_interop.py. No device I/O.

#![allow(dead_code)]
#![cfg_attr(
    all(
        target_arch = "arm",
        target_feature = "neon",
        not(feature = "force-scalar")
    ),
    feature(stdarch_arm_neon_intrinsics)
)]

#[path = "../src/model.rs"]
mod model;
#[path = "../src/shrincs.rs"]
mod shrincs;

use model::{Algorithm, KeyRecord, Session, Store, Transaction, CONTEXT, STATE_FILE};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;

#[derive(Default)]
struct Memory {
    files: RefCell<BTreeMap<String, Vec<u8>>>,
    // For the next reservation, fail with or without landing the write.
    fail: Cell<Option<bool>>,
}

impl Store for Memory {
    fn read(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        Ok(self.files.borrow().get(name).cloned())
    }

    fn write(&self, name: &str, bytes: &[u8]) -> Result<(), String> {
        let fail = if name == STATE_FILE {
            self.fail.take()
        } else {
            None
        };
        if fail != Some(false) {
            self.files
                .borrow_mut()
                .insert(name.to_owned(), bytes.to_vec());
        }
        if fail.is_some() {
            return Err("injected reservation failure".into());
        }
        Ok(())
    }

    fn remove(&self, name: &str) -> Result<(), String> {
        self.files.borrow_mut().remove(name);
        Ok(())
    }
}

impl Memory {
    fn durable(&self) -> u32 {
        let key = KeyRecord::decode(&self.files.borrow()[STATE_FILE]).unwrap();
        assert_eq!(key.next_index, key.high_water);
        key.next_index
    }

    fn observe(&self, trace: &mut String, label: &str, session: &Session, issued: &[u32]) {
        let ram = session.record.next_index;
        assert_eq!(ram, session.record.high_water);
        writeln!(trace, "{label} {ram} {} {issued:?}", self.durable()).unwrap();
    }

    fn sign(
        &self,
        trace: &mut String,
        label: &str,
        s: &mut Session,
        tx: &Transaction,
        mode: Algorithm,
    ) {
        let mut completed = 0;
        let start = self.durable();
        let end = if mode == Algorithm::Xmss {
            start + tx.input_count
        } else {
            start
        };
        let result = model::sign_transaction(s, self, tx, mode, |done, count| {
            assert_eq!(self.durable(), end, "transaction not durably reserved");
            assert_eq!((done, count), (completed + 1, tx.input_count));
            completed = done;
        });
        let mut issued = Vec::new();
        if matches!(label, "before" | "after" | "exhausted") {
            assert!(result.is_err());
            assert_eq!(completed, 0);
            assert_eq!(self.fail.get(), None, "injection was not consumed");
        } else {
            let result = result.unwrap();
            assert!(!result.reused_state);
            assert_eq!(completed, tx.input_count);
            assert_eq!(result.signatures.len(), tx.digests.len());
            for (i, signature) in result.signatures.iter().enumerate() {
                let name = match result.first_index {
                    Some(first) => {
                        let index = first + i as u32;
                        issued.push(index);
                        format!("xmss-{index}")
                    }
                    None => "slh".to_owned(),
                };
                fs::write(format!("{name}.msg"), tx.digests[i]).unwrap();
                fs::write(format!("{name}.rust"), signature).unwrap();
            }
        }
        self.observe(trace, label, s, &issued);
    }
}

fn create() {
    let store = Memory::default();
    let mut s = model::generate_session(&store, |seed| {
        for (i, b) in seed.iter_mut().enumerate() {
            *b = i as u8;
        }
        Ok(())
    })
    .unwrap();
    fs::write("sk", s.record.secret).unwrap();
    fs::write("pk", s.record.public).unwrap();
    fs::write("cache", &store.files.borrow()[model::CACHE_FILE]).unwrap();
    fs::write("ctx", CONTEXT).unwrap();
    let public = s.record.public;
    let tx = |count, id| Transaction::new(count, [id; 32], &public).unwrap();
    let mut trace = String::new();
    store.observe(&mut trace, "initial", &s, &[]);
    store.sign(&mut trace, "batch", &mut s, &tx(2, 1), Algorithm::Xmss);
    for (landed, label, reload) in [(false, "before", "reload"), (true, "after", "reopen")] {
        store.fail.set(Some(landed));
        store.sign(&mut trace, label, &mut s, &tx(2, 2), Algorithm::Xmss);
        drop(s);
        s = model::load_session(&store).unwrap().unwrap();
        store.observe(&mut trace, reload, &s, &[]);
    }
    s.record.set_index(&store, 255).unwrap();
    store.observe(&mut trace, "advance", &s, &[]);
    store.sign(&mut trace, "last", &mut s, &tx(1, 3), Algorithm::Xmss);
    store.sign(&mut trace, "exhausted", &mut s, &tx(1, 4), Algorithm::Xmss);
    store.sign(
        &mut trace,
        "stateless",
        &mut s,
        &tx(1, 5),
        Algorithm::SlhDsa,
    );
    fs::write("trace", trace).unwrap();
    fallback(&s);
}

// The generic BIP signer falls back on exhaustion. The app's cached
// signing interface must reject an explicit exhausted XMSS request.
fn fallback(s: &Session) {
    use shrincs::{shrincs_sign, shrincs_sign_cached, ShrincsError, SignaturePath};
    let ctx: Vec<u8> = (0..255).collect();
    let msg: Vec<u8> = (0..=256).map(|i| i as u8).collect();
    let rand: [u8; 16] = std::array::from_fn(|i| 15 - i as u8);
    let sign = |q| {
        shrincs_sign_cached(
            &msg,
            &ctx,
            &s.record.secret,
            q,
            Some(&rand),
            s.cache().unwrap(),
        )
    };
    assert!(matches!(sign(Some(256)), Err(ShrincsError::StateExhausted)));
    let generic = shrincs_sign(&msg, &ctx, &s.record.secret, Some(256), Some(&rand)).unwrap();
    assert_eq!(generic.1, SignaturePath::Stateless);
    assert_eq!(generic, sign(None).unwrap());
    #[cfg(feature = "partial-cache")]
    assert_eq!(generic, sign(None).unwrap(), "warm subtree changed bytes");
    fs::write("fallback.msg", msg).unwrap();
    fs::write("fallback.rust", generic.0).unwrap();
}

fn verify() {
    use shrincs::shrincs_verify as valid;
    let pk = fs::read("pk").unwrap().try_into().unwrap();
    for name in ["xmss-0", "xmss-1", "xmss-255", "slh", "fallback"] {
        let msg = fs::read(format!("{name}.msg")).unwrap();
        let sig = fs::read(format!("{name}.lean")).unwrap();
        let ctx = if name == "fallback" {
            (0..255).collect()
        } else {
            CONTEXT.to_vec()
        };
        assert!(valid(&msg, &sig, &ctx, &pk), "Rust rejected Lean {name}");
        assert!(!valid(&[&msg[..], &[1]].concat(), &sig, &ctx, &pk));
        let mut changed_ctx = ctx.clone();
        changed_ctx[0] ^= 1;
        assert!(!valid(&msg, &sig, &changed_ctx, &pk));
        let mut changed = sig.clone();
        changed[sig.len() / 2] ^= 1;
        assert!(!valid(&msg, &changed, &ctx, &pk));
        assert!(!valid(&msg, &sig[..sig.len() - 1], &ctx, &pk));
        for offset in [0, 16, 32] {
            let mut other = pk;
            other[offset] ^= 1;
            assert!(!valid(&msg, &sig, &ctx, &other));
        }
    }
}

fn main() {
    let dir = std::env::args_os()
        .nth(2)
        .expect("expected fixture directory");
    std::env::set_current_dir(dir).unwrap();
    match std::env::args().nth(1).as_deref() {
        Some("create") => create(),
        Some("verify") => verify(),
        _ => panic!("expected create or verify"),
    }
}
