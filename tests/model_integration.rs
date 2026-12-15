// SPDX-License-Identifier: MIT
//! Independent application-model checks with the real signing engine.
//! Build with: rustc --edition=2021 --test -O tests/model_integration.rs -o /tmp/shrincs-model

#![allow(dead_code)]
#![cfg_attr(
    all(target_arch = "arm", target_feature = "neon", not(feature = "force-scalar")),
    feature(stdarch_arm_neon_intrinsics)
)]

#[path = "../src/shrincs.rs"]
mod shrincs;
#[path = "../src/model.rs"]
mod model;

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
            if name == STATE_FILE && matches!(self.failure.get(), Failure::BeforeStateCommit) {
                return Err("injected failure before commit".into());
            }
            self.files.borrow_mut().insert(name.to_owned(), bytes.to_vec());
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
        model::generate_session(store, |seed| { seed.fill(byte); Ok(()) }).unwrap()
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
        let result = model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |done, total| {
            // Even the first completed signature requires the whole range to
            // have reached persistent storage already.
            assert_eq!(stored_record(&store).next_index, 3);
            assert_eq!(stored_record(&store).high_water, 3);
            completions.push((done, total));
        }).unwrap();
        assert_eq!(result.input_count, 3);
        assert_eq!(result.first_index, Some(0));
        assert_eq!(result.signatures.len(), 3);
        assert_eq!(completions, vec![(1, 3), (2, 3), (3, 3)]);
        assert_eq!(&*store.writes.borrow(), &[STATE_FILE]);
        for i in 0..3 {
            assert!(shrincs::shrincs_verify(&tx.digests[i], &result.signatures[i], model::CONTEXT, &session.record.public));
            assert!(!shrincs::shrincs_verify(&tx.digests[(i + 1) % 3], &result.signatures[i], model::CONTEXT, &session.record.public));
        }
        drop(session);
        let mut reopened = model::load_session(&store).unwrap().unwrap();
        assert_eq!(reopened.record.next_index, 3);
        let short_tx = Transaction::new(2, [4; 32], &reopened.record.public).unwrap();
        store.writes.borrow_mut().clear();
        let sl = model::sign_transaction(&mut reopened, &store, &short_tx, Algorithm::SlhDsa, |_, _| {}).unwrap();
        #[cfg(feature = "partial-cache")]
        {
            assert_eq!(sl.subtree_hits + reopened.cache.cached_subtrees(), short_tx.input_count);
            let again = model::sign_transaction(&mut reopened, &store, &short_tx, Algorithm::SlhDsa, |_, _| {}).unwrap();
            assert_eq!(again.subtree_hits, short_tx.input_count);
            assert_eq!(again.signatures, sl.signatures);
            let reloaded = model::load_session(&store).unwrap().unwrap();
            assert_eq!(reloaded.cache.cached_subtrees(), 0);
        }
        assert_eq!(sl.signatures.len(), 2);
        assert!(sl.signatures.iter().all(|signature| signature.len() == 5777));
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
        assert!(model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |_, _| progress.set(progress.get() + 1)).is_err());
        assert_eq!(progress.get(), 0);
        assert_eq!(session.record.next_index, 2); // Conservatively burnt in RAM.
        assert_eq!(stored_record(&store).next_index, 0); // No signature used it.

        store.failure.set(Failure::AfterStateCommit);
        assert!(model::sign_transaction(&mut session, &store, &tx, Algorithm::Xmss, |_, _| progress.set(progress.get() + 1)).is_err());
        assert_eq!(progress.get(), 0);
        assert_eq!(session.record.next_index, 4);
        assert_eq!(stored_record(&store).next_index, 4);
        store.failure.set(Failure::None);
        drop(session);
        let mut reopened = model::load_session(&store).unwrap().unwrap();
        let result = model::sign_transaction(&mut reopened, &store, &tx, Algorithm::Xmss, |_, _| {}).unwrap();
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
        assert!(model::sign_transaction(&mut reopened, &store, &tx, Algorithm::Xmss, |_, _| completed += 1).is_err());
        assert_eq!(completed, 0);
        assert_eq!(reopened.record.next_index, 255);
        assert!(store.writes.borrow().is_empty());
        reopened.record.set_index(&store, 1).unwrap();
        let reused = model::sign_transaction(&mut reopened, &store, &tx, Algorithm::Xmss, |_, _| {}).unwrap();
        assert!(reused.reused_state);
        assert_eq!(reused.first_index, Some(1));
        assert_eq!(stored_record(&store).high_water, 255);
    }

    #[test]
    fn rng_failure_uncertain_creation_and_reset_recovery() {
        let store = TestStore::default();
        assert!(model::generate_session(&store, |seed| { seed.fill(0x42); Err("TRNG unavailable".into()) }).is_err());
        assert!(store.files.borrow().is_empty());
        assert!(store.writes.borrow().is_empty());

        store.failure.set(Failure::AfterStateCommit);
        assert!(model::generate_session(&store, |seed| { seed.fill(0x52); Ok(()) }).is_err());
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
