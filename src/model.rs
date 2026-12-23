// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

//! Device-independent benchmark state and transactions. All signatures are real,
//! but the synthetic input digests are deliberately not Bitcoin sighashes.
//! The Store implementation must make successful writes durable before returning.

use std::time::Instant;

use crate::shrincs::{
    erase_secret, sha256, shrincs_keygen_cached, shrincs_pubkey_from_seckey, shrincs_sign_cached,
    shrincs_verify, FxmssStructure, GeneratedKey, SignaturePath, TreeCache, TreeShape,
    SHRINCS_PUBKEY_SIZE, SHRINCS_SECKEY_SIZE,
};

pub const CAPACITY: u32 = 256;
pub const MAX_INPUTS: u32 = 64;
pub const STATE_FILE: &str = "shrincs-bench-state-v1.bin";
// Keep the path stable so the new format replaces legacy files in place.
pub const CACHE_FILE: &str = "shrincs-bench-cache-v1.bin";
pub const CONTEXT: &[u8] = b"SHRINCS benchmark v1";
const STATE_MAGIC: &[u8; 8] = b"SHRBNCH1";
const RESET_RECORD: &[u8] = b"SHRINCS-BENCH-RESET-v1";
const RECORD_SIZE: usize = 8 + 82 + 48 + 4 + 4 + 4 * 8 + 32;

pub trait Store {
    fn read(&self, name: &str) -> Result<Option<Vec<u8>>, String>;
    fn write(&self, name: &str, bytes: &[u8]) -> Result<(), String>;
    fn remove(&self, name: &str) -> Result<(), String>;
}

#[derive(Clone, Copy, Default, Debug)]
pub struct KeygenTimes {
    pub seed_us: u64,
    pub xmss_us: u64,
    pub slh_us: u64,
    /// Seed generation + both roots + in-memory public-node cache construction.
    /// File writes are excluded.
    pub total_us: u64,
}

#[derive(Clone)]
pub struct KeyRecord {
    pub secret: [u8; SHRINCS_SECKEY_SIZE],
    pub public: [u8; SHRINCS_PUBKEY_SIZE],
    pub next_index: u32,
    pub high_water: u32,
    pub times: KeygenTimes,
}

impl Drop for KeyRecord {
    fn drop(&mut self) {
        erase_secret(&mut self.secret);
    }
}

pub fn structure() -> FxmssStructure {
    FxmssStructure::new(TreeShape::Balanced, 8).expect("fixed valid BXMSS structure")
}

pub fn micros(started: Instant) -> u64 {
    started.elapsed().as_micros().min(u64::MAX as u128) as u64
}

impl KeyRecord {
    pub fn validate(&self) -> Result<(), String> {
        if self.next_index > CAPACITY
            || self.high_water > CAPACITY
            || self.high_water < self.next_index
            || self.secret[64..66] != structure().to_bytes()
            || shrincs_pubkey_from_seckey(&self.secret) != self.public
        {
            return Err(
                "Saved key or XMSS state is inconsistent. Reset this benchmark to continue.".into(),
            );
        }
        Ok(())
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(RECORD_SIZE);
        bytes.extend_from_slice(STATE_MAGIC);
        bytes.extend_from_slice(&self.secret);
        bytes.extend_from_slice(&self.public);
        bytes.extend_from_slice(&self.next_index.to_le_bytes());
        bytes.extend_from_slice(&self.high_water.to_le_bytes());
        for value in [
            self.times.seed_us,
            self.times.xmss_us,
            self.times.slh_us,
            self.times.total_us,
        ] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        // Detect accidental corruption. AppData supplies device encryption and isolation.
        // This checksum is not a claim of protection against restoration of old files.
        let checksum = sha256(&bytes);
        bytes.extend_from_slice(&checksum);
        bytes
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() != RECORD_SIZE
            || &bytes[..8] != STATE_MAGIC
            || sha256(&bytes[..RECORD_SIZE - 32]) != bytes[RECORD_SIZE - 32..]
        {
            return Err("Saved signer state is corrupt or from another version. Reset this benchmark to continue.".into());
        }
        let u32_at = |n| u32::from_le_bytes(bytes[n..n + 4].try_into().unwrap());
        let u64_at = |n| u64::from_le_bytes(bytes[n..n + 8].try_into().unwrap());
        let record = Self {
            secret: bytes[8..90].try_into().unwrap(),
            public: bytes[90..138].try_into().unwrap(),
            next_index: u32_at(138),
            high_water: u32_at(142),
            times: KeygenTimes {
                seed_us: u64_at(146),
                xmss_us: u64_at(154),
                slh_us: u64_at(162),
                total_us: u64_at(170),
            },
        };
        record.validate()?;
        Ok(record)
    }

    pub fn save(&self, store: &impl Store) -> Result<(), String> {
        let mut encoded = self.encode();
        let result = store.write(STATE_FILE, &encoded);
        erase_secret(&mut encoded);
        result
    }

    /// Reserve *all* input slots before emitting even the first signature.
    /// A failed write returns without signing. Keep the in-memory range burned
    /// conservatively even if the filesystem's failure happened after commit.
    pub fn reserve(&mut self, store: &impl Store, count: u32) -> Result<u32, String> {
        check_inputs(count)?;
        let start = self.next_index;
        let end = start.checked_add(count).filter(|end| *end <= CAPACITY)
            .ok_or_else(|| format!("XMSS has {} slots left, but this transaction needs {count}. Use SLH-DSA or create a smaller transaction.", CAPACITY.saturating_sub(start)))?;
        self.next_index = end;
        self.high_water = self.high_water.max(end);
        self.save(store).map_err(|e| {
            format!("Could not durably reserve XMSS state. No signatures were produced. {e}")
        })?;
        Ok(start)
    }

    /// Deliberate research control. The UI requires confirmation below high_water.
    /// This is not a production wallet's state-management interface.
    pub fn set_index(&mut self, store: &impl Store, next: u32) -> Result<(), String> {
        if next > CAPACITY {
            return Err(format!("Index must be between 0 and {CAPACITY}."));
        }
        let mut candidate = self.clone();
        candidate.next_index = next;
        candidate.high_water = candidate.high_water.max(next);
        match candidate.save(store) {
            Ok(()) => {
                *self = candidate;
                Ok(())
            }
            Err(error) => {
                // A commit may have succeeded before its final rename reported
                // an error. Preserve forward skips conservatively. A failed
                // rewind must never enable one-time-key reuse in memory.
                if next >= self.next_index {
                    self.next_index = next;
                    self.high_water = self.high_water.max(next);
                }
                Err(error)
            }
        }
    }
}

pub struct Session {
    pub record: KeyRecord,
    cache: Option<TreeCache>,
}

impl Session {
    pub fn cache(&self) -> Option<&TreeCache> {
        self.cache.as_ref()
    }

    /// A mismatched live session cannot tell whether the key or cache changed.
    /// Discard all RAM entries and require a reload from durable state.
    pub fn check_cache(&mut self) -> Result<(), String> {
        if self.record.validate().is_err()
            || self
                .cache
                .as_ref()
                .is_none_or(|c| c.check_key(&self.record.secret).is_err())
        {
            self.cache = None;
            return Err("Key or cache mismatch. Reopen the app to reload the saved key.".into());
        }
        Ok(())
    }
}

fn save_cache(store: &impl Store, record: &KeyRecord, cache: &TreeCache) -> Result<(), String> {
    let bytes = cache
        .to_bytes(&record.secret)
        .map_err(|e| format!("Cache binding failed: {e:?}"))?;
    store.write(CACHE_FILE, &bytes)
}

/// Shared timing boundary for saved and temporary keys. The caller must clear
/// the returned secret after use. AppData writes are outside this function.
pub(crate) fn generate_key(
    tree: FxmssStructure,
    random: impl FnOnce(&mut [u8]) -> Result<(), String>,
) -> Result<(GeneratedKey, KeygenTimes), String> {
    let started = Instant::now();
    let seed_started = Instant::now();
    let mut seed = [0u8; 48];
    if let Err(error) = random(&mut seed) {
        erase_secret(&mut seed);
        return Err(error);
    }
    let seed_us = micros(seed_started);
    let generated = shrincs_keygen_cached(&seed, tree);
    erase_secret(&mut seed);
    let generated = generated.map_err(|e| format!("Key generation failed: {e:?}"))?;
    let times = KeygenTimes {
        seed_us,
        xmss_us: generated.stateful_us.min(u64::MAX as u128) as u64,
        slh_us: generated.stateless_us.min(u64::MAX as u128) as u64,
        total_us: micros(started),
    };
    Ok((generated, times))
}

pub fn generate_session(
    store: &impl Store,
    random: impl FnOnce(&mut [u8]) -> Result<(), String>,
) -> Result<Session, String> {
    let (mut generated, times) = generate_key(structure(), random)?;
    let record = KeyRecord {
        secret: generated.seckey,
        public: generated.pubkey,
        next_index: 0,
        high_water: 0,
        times,
    };
    erase_secret(&mut generated.seckey);
    // Commit the key last. An interrupted generation cannot expose a key whose
    // cache was never saved. A leftover cache cannot authenticate under another key.
    save_cache(store, &record, &generated.cache)?;
    record.save(store)?;
    Ok(Session {
        record,
        cache: Some(generated.cache),
    })
}

pub fn load_session(store: &impl Store) -> Result<Option<Session>, String> {
    let Some(mut bytes) = store.read(STATE_FILE)? else {
        // Power may have failed between the cache write and the key commit.
        store.remove(CACHE_FILE)?;
        return Ok(None);
    };
    if bytes == RESET_RECORD {
        // Reset's durable tombstone also makes interrupted cache deletion safe.
        store.remove(CACHE_FILE)?;
        store.remove(STATE_FILE)?;
        return Ok(None);
    }
    let record = KeyRecord::decode(&bytes);
    erase_secret(&mut bytes);
    let record = record?;
    let saved_cache = store.read(CACHE_FILE)?;
    let cache = saved_cache
        .as_ref()
        .and_then(|bytes| TreeCache::from_bytes(bytes, &record.secret, structure()).ok());
    let cache = match cache {
        Some(cache) => cache,
        None => {
            if saved_cache.is_some() {
                // Also evict legacy files and any staged generations before a
                // rebuild that might fail or be interrupted. Never erase state.
                store.remove(CACHE_FILE)?;
            }
            // A missing/corrupt public cache never resets state. Reconstruct it
            // using the saved key, and reject a root mismatch before saving.
            let mut seed: [u8; 48] = record.secret[..48].try_into().unwrap();
            let rebuilt = shrincs_keygen_cached(&seed, structure());
            erase_secret(&mut seed);
            let mut rebuilt = rebuilt.map_err(|e| format!("Cache rebuild failed: {e:?}"))?;
            let matches = rebuilt.pubkey == record.public && rebuilt.seckey == record.secret;
            erase_secret(&mut rebuilt.seckey);
            if !matches {
                return Err(
                    "Saved key roots do not match. Reset this benchmark to continue.".into(),
                );
            }
            save_cache(store, &record, &rebuilt.cache)?;
            rebuilt.cache
        }
    };
    Ok(Some(Session {
        record,
        cache: Some(cache),
    }))
}

pub fn reset(store: &impl Store) -> Result<(), String> {
    // Replace the secret first. If power fails while deleting other files, load
    // finishes Reset rather than reopening a key with an uncertain state.
    store.write(STATE_FILE, RESET_RECORD)?;
    store.remove(CACHE_FILE)?;
    store.remove(STATE_FILE)
}

pub fn check_inputs(count: u32) -> Result<(), String> {
    if !(1..=MAX_INPUTS).contains(&count) {
        return Err(format!("Choose between 1 and {MAX_INPUTS} inputs."));
    }
    Ok(())
}

#[derive(Clone)]
pub struct Transaction {
    pub input_count: u32,
    pub bytes: Vec<u8>,
    pub id: [u8; 32],
    pub digests: Vec<[u8; 32]>,
}

impl Transaction {
    pub fn new(input_count: u32, entropy: [u8; 32], public: &[u8; 48]) -> Result<Self, String> {
        check_inputs(input_count)?;
        let mut bytes = Vec::with_capacity(input_count as usize * 41 + 96);
        bytes.extend_from_slice(&2u32.to_le_bytes());
        bytes.push(input_count as u8); // CompactSize, count <= 64.
        for input in 0..input_count {
            let mut outpoint = b"SHRINCS-BENCH/outpoint/v1".to_vec();
            outpoint.extend_from_slice(&entropy);
            outpoint.extend_from_slice(&input.to_le_bytes());
            bytes.extend_from_slice(&sha256(&outpoint));
            bytes.extend_from_slice(&input.to_le_bytes());
            bytes.push(0); // Empty scriptSig.
            bytes.extend_from_slice(&0xffff_fffeu32.to_le_bytes());
        }
        // A fake key-committed output plus an explicit OP_RETURN demo marker.
        // These bytes only make a useful transaction-shaped benchmark payload.
        bytes.push(2);
        bytes.extend_from_slice(&(10_000u64 * input_count as u64 - 1_000).to_le_bytes());
        bytes.push(34);
        bytes.extend_from_slice(&[0x51, 0x20]);
        bytes.extend_from_slice(&sha256(public));
        let marker = b"SHRINCS benchmark";
        bytes.extend_from_slice(&0u64.to_le_bytes());
        bytes.push((marker.len() + 2) as u8);
        bytes.extend_from_slice(&[0x6a, marker.len() as u8]);
        bytes.extend_from_slice(marker);
        bytes.extend_from_slice(&0u32.to_le_bytes());
        let id = sha256(&sha256(&bytes));
        let digests = (0..input_count)
            .map(|input| {
                let mut preimage = b"SHRINCS-BENCH/input/v1\0".to_vec();
                preimage.extend_from_slice(&id);
                preimage.extend_from_slice(&input.to_le_bytes());
                preimage.extend_from_slice(&10_000u64.to_le_bytes());
                preimage.extend_from_slice(public);
                sha256(&preimage)
            })
            .collect();
        Ok(Self {
            input_count,
            bytes,
            id,
            digests,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Algorithm {
    Xmss,
    SlhDsa,
}

impl Algorithm {
    pub fn label(self) -> &'static str {
        match self {
            Self::Xmss => "XMSS",
            Self::SlhDsa => "SLH-DSA",
        }
    }
}

pub struct SignResult {
    pub algorithm: Algorithm,
    pub input_count: u32,
    pub signatures: Vec<Vec<u8>>,
    pub signing_us: u64,
    pub verification_us: u64,
    pub persistence_us: u64,
    pub total_us: u64,
    pub first_index: Option<u32>,
    pub reused_state: bool,
    #[cfg(feature = "partial-cache")]
    pub subtree_hits: u32,
}

impl SignResult {
    pub fn signature_bytes(&self) -> usize {
        self.signatures.iter().map(Vec::len).sum()
    }
}

pub fn sign_transaction(
    session: &mut Session,
    store: &impl Store,
    transaction: &Transaction,
    algorithm: Algorithm,
    mut progress: impl FnMut(u32, u32),
) -> Result<SignResult, String> {
    check_inputs(transaction.input_count)?;
    if transaction.digests.len() != transaction.input_count as usize {
        return Err("Transaction input count is inconsistent.".into());
    }
    let started = Instant::now();
    let mut persistence_us = 0;
    // Do not burn one-time slots for a key/cache mismatch.
    session.check_cache()?;
    let cache = session.cache.as_ref().ok_or("Missing tree cache.")?;
    #[cfg(feature = "partial-cache")]
    let prior_entries = cache.cached_subtrees();
    let reused_state =
        algorithm == Algorithm::Xmss && session.record.next_index < session.record.high_water;
    let first_index = if algorithm == Algorithm::Xmss {
        let persistence_started = Instant::now();
        let first = session.record.reserve(store, transaction.input_count)?;
        persistence_us = micros(persistence_started);
        Some(first)
    } else {
        None
    };

    let mut signing_us: u64 = 0;
    let mut verification_us: u64 = 0;
    let mut signatures = Vec::with_capacity(transaction.input_count as usize);
    for (input, digest) in transaction.digests.iter().enumerate() {
        let counter = first_index.map(|first| first as u64 + input as u64);
        let sign_started = Instant::now();
        let signed = shrincs_sign_cached(
            digest,
            CONTEXT,
            &session.record.secret,
            counter,
            None,
            cache,
        );
        signing_us = signing_us.saturating_add(micros(sign_started));
        let (signature, path) = signed.map_err(|e| {
            format!(
                "Signing input {} failed: {e:?}. Any reserved XMSS slots remain consumed.",
                input + 1
            )
        })?;
        if !matches!(
            (algorithm, path),
            (Algorithm::Xmss, SignaturePath::Stateful { .. })
                | (Algorithm::SlhDsa, SignaturePath::Stateless)
        ) {
            return Err(
                "Unexpected signing path. The app refuses to label a stateless fallback as XMSS."
                    .into(),
            );
        }
        let verify_started = Instant::now();
        let verified = shrincs_verify(digest, &signature, CONTEXT, &session.record.public);
        verification_us = verification_us.saturating_add(micros(verify_started));
        if !verified {
            return Err(format!("Verification failed for input {}. No result was accepted. Any reserved XMSS slots remain consumed.", input + 1));
        }
        signatures.push(signature);
        progress(input as u32 + 1, transaction.input_count);
    }
    Ok(SignResult {
        algorithm,
        input_count: transaction.input_count,
        signatures,
        signing_us,
        verification_us,
        persistence_us,
        total_us: micros(started),
        first_index,
        reused_state,
        // The session has one owner. Each successful stateless signature
        // either adds one new entry or reuses one already in RAM.
        #[cfg(feature = "partial-cache")]
        subtree_hits: if algorithm == Algorithm::SlhDsa {
            transaction.input_count - (cache.cached_subtrees() - prior_entries)
        } else {
            0
        },
    })
}

pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        output.push(DIGITS[(byte >> 4) as usize] as char);
        output.push(DIGITS[(byte & 15) as usize] as char);
    }
    output
}

pub fn format_time(us: u64) -> String {
    if us < 100 {
        "<0.1 ms".into()
    } else if us < 1_000_000 {
        format!("{:.1} ms", us as f64 / 1_000.0)
    } else {
        format!("{:.2} s", us as f64 / 1_000_000.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct MemoryStore {
        files: RefCell<BTreeMap<String, Vec<u8>>>,
        fail_write: Cell<bool>,
        fail_remove: Cell<bool>,
        operations: RefCell<Vec<String>>,
    }
    impl Store for MemoryStore {
        fn read(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
            Ok(self.files.borrow().get(name).cloned())
        }
        fn write(&self, name: &str, bytes: &[u8]) -> Result<(), String> {
            self.operations.borrow_mut().push(format!("write:{name}"));
            if self.fail_write.get() {
                return Err("injected durable write failure".into());
            }
            self.files.borrow_mut().insert(name.into(), bytes.into());
            Ok(())
        }
        fn remove(&self, name: &str) -> Result<(), String> {
            self.operations.borrow_mut().push(format!("remove:{name}"));
            if self.fail_remove.get() {
                return Err("injected removal failure".into());
            }
            self.files.borrow_mut().remove(name);
            Ok(())
        }
    }

    fn record() -> KeyRecord {
        let mut secret = [42; 82];
        secret[64..66].copy_from_slice(&structure().to_bytes());
        KeyRecord {
            public: shrincs_pubkey_from_seckey(&secret),
            secret,
            next_index: 0,
            high_water: 0,
            times: KeygenTimes {
                seed_us: 1,
                xmss_us: 2,
                slh_us: 3,
                total_us: 6,
            },
        }
    }

    #[test]
    fn records_roundtrip_and_corruption_never_means_fresh_state() {
        let mut record = record();
        record.next_index = 15;
        record.high_water = 30;
        let encoded = record.encode();
        let decoded = KeyRecord::decode(&encoded).unwrap();
        assert_eq!(decoded.secret, record.secret);
        assert_eq!(decoded.public, record.public);
        assert_eq!(decoded.next_index, 15);
        assert_eq!(decoded.high_water, 30);
        assert_eq!(decoded.times.slh_us, 3);
        for offset in [0, 16, 89, 137, 138, 145, 170, RECORD_SIZE - 1] {
            let mut damaged = encoded.clone();
            damaged[offset] ^= 1;
            assert!(KeyRecord::decode(&damaged).is_err());
        }
        assert!(KeyRecord::decode(&encoded[..encoded.len() - 1]).is_err());
        let store = MemoryStore::default();
        store.write(STATE_FILE, b"incomplete").unwrap();
        assert!(load_session(&store).is_err());
    }

    #[test]
    fn reservations_survive_restart_and_exhaust_without_fallback() {
        let store = MemoryStore::default();
        let mut current = record();
        current.set_index(&store, 252).unwrap();
        assert_eq!(current.reserve(&store, 4).unwrap(), 252);
        let reopened = KeyRecord::decode(&store.read(STATE_FILE).unwrap().unwrap()).unwrap();
        assert_eq!(reopened.next_index, 256);
        assert_eq!(reopened.high_water, 256);
        assert!(current.reserve(&store, 1).is_err());
        assert!(current.reserve(&store, 0).is_err());
        assert!(current.set_index(&store, 257).is_err());
    }

    #[test]
    fn failed_reservation_never_returns_a_usable_range() {
        let store = MemoryStore::default();
        let mut current = record();
        current.save(&store).unwrap();
        store.fail_write.set(true);
        assert!(current.reserve(&store, 4).is_err());
        assert_eq!(current.next_index, 4); // Conservative burn in memory.
        assert_eq!(
            KeyRecord::decode(&store.read(STATE_FILE).unwrap().unwrap())
                .unwrap()
                .next_index,
            0
        );
        store.fail_write.set(false);
        assert_eq!(current.reserve(&store, 1).unwrap(), 4);
    }

    #[test]
    fn manual_rewind_preserves_high_water_and_is_persisted() {
        let store = MemoryStore::default();
        let mut current = record();
        current.reserve(&store, 16).unwrap();
        current.set_index(&store, 3).unwrap();
        let reopened = KeyRecord::decode(&store.read(STATE_FILE).unwrap().unwrap()).unwrap();
        assert_eq!(reopened.next_index, 3);
        assert_eq!(reopened.high_water, 16);
    }

    #[test]
    fn failed_index_changes_never_rewind_memory_or_drop_a_forward_skip() {
        let store = MemoryStore::default();
        let mut current = record();
        store.fail_write.set(true);
        assert!(current.set_index(&store, 100).is_err());
        assert_eq!(current.next_index, 100);
        assert_eq!(current.high_water, 100);
        assert!(current.set_index(&store, 3).is_err());
        assert_eq!(current.next_index, 100);
        assert_eq!(current.high_water, 100);
        store.fail_write.set(false);
        assert_eq!(current.reserve(&store, 1).unwrap(), 100);
        assert_eq!(current.high_water, 101);
    }

    #[test]
    fn transaction_binds_all_inputs_and_input_position() {
        let public = record().public;
        let transaction = Transaction::new(4, [1; 32], &public).unwrap();
        assert_eq!(transaction.digests.len(), 4);
        for a in 0..4 {
            for b in 0..a {
                assert_ne!(transaction.digests[a], transaction.digests[b]);
            }
        }
        let second = Transaction::new(4, [2; 32], &public).unwrap();
        assert_ne!(transaction.id, second.id);
        assert_ne!(transaction.digests[0], second.digests[0]);
        assert!(Transaction::new(0, [0; 32], &public).is_err());
        assert!(Transaction::new(MAX_INPUTS + 1, [0; 32], &public).is_err());
        assert_eq!(
            Transaction::new(MAX_INPUTS, [0; 32], &public)
                .unwrap()
                .digests
                .len(),
            MAX_INPUTS as usize
        );
    }

    #[test]
    fn reset_is_key_first_and_recovers_from_interrupted_deletion() {
        let store = MemoryStore::default();
        record().save(&store).unwrap();
        store.write(CACHE_FILE, b"public nodes").unwrap();
        store.operations.borrow_mut().clear();
        store.fail_remove.set(true);
        assert!(reset(&store).is_err());
        assert_eq!(store.read(STATE_FILE).unwrap().unwrap(), RESET_RECORD);
        assert_eq!(store.operations.borrow()[0], format!("write:{STATE_FILE}"));
        store.fail_remove.set(false);
        assert!(load_session(&store).unwrap().is_none());
        assert!(store.files.borrow().is_empty());
    }
}
