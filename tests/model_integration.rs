// SPDX-License-Identifier: MIT
//! Independent application-model checks with the real signing engine.
//! Build with: rustc --edition=2021 --test -O tests/model_integration.rs -o /tmp/shrincs-model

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

#[cfg(test)]
mod integration {
    use super::*;
    use model::{Algorithm, KeyRecord, Store, Transaction, CACHE_FILE, STATE_FILE};
    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap;

    #[derive(Clone, Copy, Default)]
    enum Failure {
        #[default]
        None,
        BeforeStateCommit,
        AfterStateCommit,
        CacheWrite,
        Remove,
    }

    #[derive(Default)]
    struct TestStore {
        files: RefCell<BTreeMap<String, Vec<u8>>>,
        failure: Cell<Failure>,
        writes: RefCell<Vec<String>>,
    }

    impl Store for TestStore {
        fn read(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
            Ok(self.files.borrow().get(name).cloned())
        }
        fn write(&self, name: &str, bytes: &[u8]) -> Result<(), String> {
            self.writes.borrow_mut().push(name.to_owned());
            if name == CACHE_FILE && matches!(self.failure.get(), Failure::CacheWrite) {
                return Err("injected cache write failure".into());
            }
            if name == STATE_FILE && matches!(self.failure.get(), Failure::BeforeStateCommit) {
                return Err("injected failure before commit".into());
            }
            self.files
                .borrow_mut()
                .insert(name.to_owned(), bytes.to_vec());
            if name == STATE_FILE && matches!(self.failure.get(), Failure::AfterStateCommit) {
                return Err("injected failure after commit".into());
            }
            Ok(())
        }
        fn remove(&self, name: &str) -> Result<(), String> {
            if matches!(self.failure.get(), Failure::Remove) {
                return Err("injected remove failure".into());
            }
            self.files.borrow_mut().remove(name);
            Ok(())
        }
    }

    fn create(store: &TestStore, byte: u8) -> model::Session {
        model::generate_session(store, |seed| {
            seed.fill(byte);
            Ok(())
        })
        .unwrap()
    }

    fn stored_record(store: &TestStore) -> KeyRecord {
        KeyRecord::decode(&store.read(STATE_FILE).unwrap().unwrap()).unwrap()
    }

    #[test]
    fn distinct_inputs_real_signatures_reserved_before_first_completion() {
        let store = TestStore::default();
        let mut session = create(&store, 7);
        let tx = Transaction::new(3, [9; 32], &session.record.public).unwrap();
        store.writes.borrow_mut().clear();
        let mut completions = Vec::new();
        let result =
            model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |done, total| {
                // Even the first completed signature requires the whole range to
                // have reached persistent storage already.
                assert_eq!(stored_record(&store).next_index, 3);
                assert_eq!(stored_record(&store).high_water, 3);
                completions.push((done, total));
            })
            .unwrap();
        assert_eq!(result.input_count, 3);
        assert_eq!(result.first_index, Some(0));
        assert_eq!(result.signatures.len(), 3);
        assert_eq!(completions, vec![(1, 3), (2, 3), (3, 3)]);
        assert_eq!(&*store.writes.borrow(), &[STATE_FILE]);
        for i in 0..3 {
            assert!(shrincs::shrincs_verify(
                &tx.digests[i],
                &result.signatures[i],
                model::CONTEXT,
                &session.record.public
            ));
            assert!(!shrincs::shrincs_verify(
                &tx.digests[(i + 1) % 3],
                &result.signatures[i],
                model::CONTEXT,
                &session.record.public
            ));
        }
        drop(session);
        let mut reopened = model::load_session(&store).unwrap().unwrap();
        assert_eq!(reopened.record.next_index, 3);
        let short_tx = Transaction::new(2, [4; 32], &reopened.record.public).unwrap();
        store.writes.borrow_mut().clear();
        let sl = model::sign_transaction(
            &mut reopened,
            &store,
            &short_tx,
            Algorithm::SlhDsa,
            |_, _| {},
        )
        .unwrap();
        #[cfg(feature = "partial-cache")]
        {
            assert_eq!(
                sl.subtree_hits + reopened.cache().unwrap().cached_subtrees(),
                short_tx.input_count
            );
            let again = model::sign_transaction(
                &mut reopened,
                &store,
                &short_tx,
                Algorithm::SlhDsa,
                |_, _| {},
            )
            .unwrap();
            assert_eq!(again.subtree_hits, short_tx.input_count);
            assert_eq!(again.signatures, sl.signatures);
            let reloaded = model::load_session(&store).unwrap().unwrap();
            assert_eq!(reloaded.cache().unwrap().cached_subtrees(), 0);
        }
        assert_eq!(sl.signatures.len(), 2);
        assert!(sl
            .signatures
            .iter()
            .all(|signature| signature.len() == 5777));
        assert_eq!(sl.first_index, None);
        assert_eq!(reopened.record.next_index, 3);
        assert!(store.writes.borrow().is_empty());
    }

    #[test]
    fn failed_reservations_do_not_complete_signatures_even_after_commit() {
        let store = TestStore::default();
        let mut session = create(&store, 8);
        let tx = Transaction::new(2, [8; 32], &session.record.public).unwrap();
        let progress = Cell::new(0);
        store.failure.set(Failure::BeforeStateCommit);
        assert!(
            model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |_, _| progress
                .set(progress.get() + 1))
            .is_err()
        );
        assert_eq!(progress.get(), 0);
        assert_eq!(session.record.next_index, 2); // Conservatively burnt in RAM.
        assert_eq!(stored_record(&store).next_index, 0); // No signature used it.

        store.failure.set(Failure::AfterStateCommit);
        assert!(
            model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |_, _| progress
                .set(progress.get() + 1))
            .is_err()
        );
        assert_eq!(progress.get(), 0);
        assert_eq!(session.record.next_index, 4);
        assert_eq!(stored_record(&store).next_index, 4);
        store.failure.set(Failure::None);
        drop(session);
        let mut reopened = model::load_session(&store).unwrap().unwrap();
        let result =
            model::sign_transaction(&mut reopened, &store, &tx, Algorithm::Xmss, |_, _| {})
                .unwrap();
        assert_eq!(result.first_index, Some(4));
        assert_eq!(stored_record(&store).next_index, 6);
    }

    #[test]
    fn cache_rebuild_keeps_state_and_exhausted_xmss_stays_explicit() {
        let store = TestStore::default();
        let mut session = create(&store, 11);
        session.record.set_index(&store, 255).unwrap();
        let public = session.record.public;
        drop(session);
        store.files.borrow_mut().get_mut(CACHE_FILE).unwrap()[150] ^= 1;
        store.writes.borrow_mut().clear();
        let mut reopened = model::load_session(&store).unwrap().unwrap();
        assert_eq!(reopened.record.public, public);
        assert_eq!(reopened.record.next_index, 255);
        assert_eq!(reopened.record.high_water, 255);
        assert_eq!(&*store.writes.borrow(), &[CACHE_FILE]);
        let tx = Transaction::new(2, [1; 32], &public).unwrap();
        store.writes.borrow_mut().clear();
        let mut completed = 0;
        assert!(
            model::sign_transaction(&mut reopened, &store, &tx, Algorithm::Xmss, |_, _| {
                completed += 1
            })
            .is_err()
        );
        assert_eq!(completed, 0);
        assert_eq!(reopened.record.next_index, 255);
        assert!(store.writes.borrow().is_empty());
        reopened.record.set_index(&store, 1).unwrap();
        let reused =
            model::sign_transaction(&mut reopened, &store, &tx, Algorithm::Xmss, |_, _| {})
                .unwrap();
        assert!(reused.reused_state);
        assert_eq!(reused.first_index, Some(1));
        assert_eq!(stored_record(&store).high_water, 255);
    }

    #[test]
    fn changed_prf_with_identical_roots_invalidates_disk_and_ram_before_reservation() {
        let store = TestStore::default();
        let mut session = create(&store, 17);
        session.record.set_index(&store, 84).unwrap();
        session.record.set_index(&store, 13).unwrap();
        let tx = Transaction::new(1, [4; 32], &session.record.public).unwrap();
        #[cfg(feature = "partial-cache")]
        {
            model::sign_transaction(&mut session, &store, &tx, Algorithm::SlhDsa, |_, _| {})
                .unwrap();
            assert_eq!(session.cache().unwrap().cached_subtrees(), 1);
        }
        let old = store.read(CACHE_FILE).unwrap().unwrap();
        session.record.secret[16] ^= 1; // Only SK.prf changes. The public key is identical.
        session.record.validate().unwrap();
        store.writes.borrow_mut().clear();
        let result = model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |_, _| {
            panic!("stale cache produced a signature")
        });
        assert!(result.is_err());
        assert!(session.cache().is_none());
        assert_eq!(
            (session.record.next_index, session.record.high_water),
            (13, 84)
        );
        assert!(store.writes.borrow().is_empty());

        // Simulate restoring the changed key with the previous cache file.
        session.record.save(&store).unwrap();
        let saved = store.read(STATE_FILE).unwrap();
        store.writes.borrow_mut().clear();
        let reopened = model::load_session(&store).unwrap().unwrap();
        assert_eq!(reopened.record.public, session.record.public);
        assert_eq!(&*store.writes.borrow(), &[CACHE_FILE]);
        assert_eq!(store.read(STATE_FILE).unwrap(), saved);
        let new = store.read(CACHE_FILE).unwrap().unwrap();
        let end = new.len() - 32;
        assert_eq!(old[..end], new[..end]);
        assert_ne!(old[end..], new[end..]);
        store.writes.borrow_mut().clear();
        assert!(model::load_session(&store).unwrap().is_some());
        assert!(store.writes.borrow().is_empty());
    }

    #[test]
    fn foreign_cache_is_removed_even_if_the_rebuild_is_interrupted() {
        let store = TestStore::default();
        drop(create(&store, 1));
        let foreign = store.read(CACHE_FILE).unwrap().unwrap();
        let mut current = create(&store, 2);
        current.record.set_index(&store, 99).unwrap();
        let saved = store.read(STATE_FILE).unwrap();
        let expected = store.read(CACHE_FILE).unwrap();
        store.write(CACHE_FILE, &foreign).unwrap();
        store.failure.set(Failure::Remove);
        assert!(model::load_session(&store).is_err());
        store.failure.set(Failure::CacheWrite);
        assert!(model::load_session(&store).is_err());
        assert!(store.read(CACHE_FILE).unwrap().is_none());
        assert_eq!(store.read(STATE_FILE).unwrap(), saved);
        store.failure.set(Failure::None);
        let reopened = model::load_session(&store).unwrap().unwrap();
        assert_eq!(reopened.record.public, current.record.public);
        assert_eq!(store.read(CACHE_FILE).unwrap(), expected);
        assert_eq!(store.read(STATE_FILE).unwrap(), saved);
    }

    #[test]
    fn inconsistent_secret_seed_cannot_reuse_cache_or_replace_key_roots() {
        let store = TestStore::default();
        let mut session = create(&store, 3);
        session.record.set_index(&store, 56).unwrap();
        session.record.secret[0] ^= 1;
        session.record.save(&store).unwrap(); // Valid state checksum, inconsistent SK.seed.
        let saved = store.read(STATE_FILE).unwrap();
        assert!(model::load_session(&store).is_err());
        assert!(store.read(CACHE_FILE).unwrap().is_none());
        assert_eq!(store.read(STATE_FILE).unwrap(), saved);
    }

    #[test]
    fn orphaned_and_legacy_caches_are_evicted_without_changing_state() {
        let store = TestStore::default();
        store.failure.set(Failure::BeforeStateCommit);
        assert!(model::generate_session(&store, |s| {
            s.fill(5);
            Ok(())
        })
        .is_err());
        store.failure.set(Failure::None);
        assert!(store.read(CACHE_FILE).unwrap().is_some());
        assert!(model::load_session(&store).unwrap().is_none());
        assert!(store.files.borrow().is_empty());

        let mut current = create(&store, 6);
        current.record.set_index(&store, 256).unwrap();
        let saved = store.read(STATE_FILE).unwrap();
        let expected = store.read(CACHE_FILE).unwrap().unwrap();
        let mut legacy = expected.clone();
        legacy[8..12].copy_from_slice(&1u32.to_le_bytes());
        let end = legacy.len() - 32;
        let checksum = shrincs::sha256(&legacy[..end]);
        legacy[end..].copy_from_slice(&checksum);
        store.write(CACHE_FILE, &legacy).unwrap();
        assert!(model::load_session(&store).unwrap().is_some());
        assert_eq!(store.read(CACHE_FILE).unwrap().unwrap(), expected);
        assert_eq!(store.read(STATE_FILE).unwrap(), saved);
    }

    #[test]
    fn rng_failure_uncertain_creation_and_reset_recovery() {
        let store = TestStore::default();
        assert!(model::generate_session(&store, |seed| {
            seed.fill(0x42);
            Err("TRNG unavailable".into())
        })
        .is_err());
        assert!(store.files.borrow().is_empty());
        assert!(store.writes.borrow().is_empty());

        store.failure.set(Failure::AfterStateCommit);
        assert!(model::generate_session(&store, |seed| {
            seed.fill(0x52);
            Ok(())
        })
        .is_err());
        store.failure.set(Failure::None);
        let recovered = model::load_session(&store).unwrap().unwrap();
        let old_public = recovered.record.public;
        drop(recovered);
        store.failure.set(Failure::Remove);
        assert!(model::reset(&store).is_err());
        // The durable tombstone replaced the key before any deletion failed.
        assert!(KeyRecord::decode(&store.read(STATE_FILE).unwrap().unwrap()).is_err());
        store.failure.set(Failure::None);
        assert!(model::load_session(&store).unwrap().is_none());
        assert!(store.files.borrow().is_empty());
        let replacement = create(&store, 0x53);
        assert_ne!(replacement.record.public, old_public);
        assert_eq!(replacement.record.next_index, 0);
    }
}
