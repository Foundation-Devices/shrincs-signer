// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

#![cfg_attr(
    all(
        target_arch = "arm",
        target_feature = "neon",
        not(feature = "force-scalar")
    ),
    feature(stdarch_arm_neon_intrinsics)
)]

mod benchmark;
mod model;
mod shrincs;
mod theme;

use model::{Algorithm, Session, SignResult, Store, Transaction};
use slint_keyos_platform::{app_ui2, fs, slint::ComponentHandle};
use std::sync::{Arc, Mutex};

app_ui2!("SHRINCS Bench");

struct DeviceStore(Arc<FileSystem>);

impl Store for DeviceStore {
    fn read(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        match self.0.durable_file_read(name, fs::Location::AppData) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(fs::Error::FileNotFound) => Ok(None),
            Err(error) => Err(format!("Could not read app storage: {error:?}")),
        }
    }
    fn write(&self, name: &str, bytes: &[u8]) -> Result<(), String> {
        self.0
            .durable_file_write(name, fs::Location::AppData, bytes)
            .map_err(|error| format!("Could not save app storage: {error:?}"))
    }
    fn remove(&self, name: &str) -> Result<(), String> {
        self.0
            .durable_file_remove(name, fs::Location::AppData)
            .map_err(|error| format!("Could not erase app storage: {error:?}"))
    }
}

#[derive(Default)]
struct Controller {
    session: Option<Session>,
    transaction: Option<Transaction>,
    result: Option<SignResult>,
    report: Option<benchmark::Report>,
    last_xmss: Option<u64>,
    last_slh: Option<u64>,
    busy: bool,
    storage_blocked: bool,
}

fn random_seed(seed: &mut [u8]) -> Result<(), String> {
    getrandom::getrandom(seed).map_err(|e| format!("Random seed generation failed: {e}"))
}

fn milliseconds(us: u64) -> slint::SharedString {
    format!("{:.1} ms", us as f64 / 1_000.0).into()
}

fn path_metrics(path: &benchmark::PathStats) -> PathMetrics {
    PathMetrics {
        uncached: milliseconds(path.uncached_us),
        cached: milliseconds(path.cached_us),
        verify: milliseconds(path.verify_us),
        bytes: format!("{} B", path.signature_bytes).into(),
    }
}

fn benchmark_report(report: &benchmark::Report) -> BenchmarkReport {
    BenchmarkReport {
        depth: report.depth.into(),
        rounds: report.rounds as i32,
        keygen: milliseconds(report.keygen.total_us),
        seed: milliseconds(report.keygen.seed_us),
        xmss_tree: milliseconds(report.keygen.xmss_us),
        slh_tree: milliseconds(report.keygen.slh_us),
        cache_size: format!("{} B", report.cache_bytes).into(),
        xmss: path_metrics(&report.xmss),
        slh: path_metrics(&report.slh),
    }
}

fn backend_label() -> &'static str {
    if cfg!(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    )) {
        if cfg!(feature = "fault-checks") {
            "ARM NEON ×4 · clearing + fault checks"
        } else {
            "ARM NEON ×4 · clearing"
        }
    } else if cfg!(feature = "fault-checks") {
        "Scalar SHA-256 · clearing + fault checks"
    } else if cfg!(feature = "force-scalar") {
        "Scalar SHA-256 · comparison build"
    } else {
        "Scalar SHA-256 · this host has no ARM NEON"
    }
}

fn sync_ui(ui: &AppWindow, controller: &Controller) {
    let state = ui.global::<AppState>();
    state.set_platform(if cfg!(target_os = "xous") {
        "Passport Prime".into()
    } else {
        "Simulator".into()
    });
    state.set_report(
        controller
            .report
            .as_ref()
            .map(benchmark_report)
            .unwrap_or_default(),
    );
    state.set_has_key(controller.session.is_some());
    state.set_has_transaction(controller.transaction.is_some());
    state.set_capacity(model::CAPACITY as i32);
    #[cfg(not(feature = "partial-cache"))]
    state.set_backend(backend_label().into());
    #[cfg(feature = "partial-cache")]
    state.set_backend(format!("{} · RAM cache", backend_label()).into());
    state.set_last_xmss(
        controller
            .last_xmss
            .map(model::format_time)
            .unwrap_or_else(|| "Not measured".into())
            .into(),
    );
    state.set_last_slh(
        controller
            .last_slh
            .map(model::format_time)
            .unwrap_or_else(|| "Not measured".into())
            .into(),
    );

    if let Some(session) = &controller.session {
        let record = &session.record;
        state.set_key_id(model::hex(&shrincs::sha256(&record.public)[..8]).into());
        state.set_next_index(record.next_index as i32);
        state.set_high_water(record.high_water as i32);
        state.set_remaining(model::CAPACITY.saturating_sub(record.next_index) as i32);
        state.set_keygen_seed(model::format_time(record.times.seed_us).into());
        state.set_keygen_xmss(model::format_time(record.times.xmss_us).into());
        state.set_keygen_slh(model::format_time(record.times.slh_us).into());
        state.set_keygen_total(model::format_time(record.times.total_us).into());
        let cache_bytes = session.cache().map_or(0, shrincs::TreeCache::len_bytes);
        state.set_cache_size(format!("{:.1} KiB", cache_bytes as f64 / 1024.0).into());
        state.set_xmss_available(
            controller.transaction.as_ref().is_some_and(|tx| {
                tx.input_count <= model::CAPACITY.saturating_sub(record.next_index)
            }),
        );
    } else {
        state.set_key_id("".into());
        state.set_next_index(0);
        state.set_high_water(0);
        state.set_remaining(model::CAPACITY as i32);
        state.set_edit_index(0);
        state.set_xmss_available(false);
        state.set_cache_size("—".into());
        state.set_keygen_seed("—".into());
        state.set_keygen_xmss("—".into());
        state.set_keygen_slh("—".into());
        state.set_keygen_total("—".into());
    }

    if let Some(tx) = &controller.transaction {
        state.set_input_count(tx.input_count as i32);
        state.set_tx_id(model::hex(&tx.id).into());
        state.set_tx_bytes(format!("{} bytes", tx.bytes.len()).into());
    } else {
        state.set_tx_id("".into());
        state.set_tx_bytes("".into());
    }

    if let Some(result) = &controller.result {
        state.set_result_title(format!("{} signed", result.algorithm.label()).into());
        state.set_result_time(model::format_time(result.signing_us).into());
        state.set_result_average(
            model::format_time(result.signing_us / result.input_count as u64).into(),
        );
        state.set_result_verify(model::format_time(result.verification_us).into());
        state.set_result_persist(if result.algorithm == Algorithm::SlhDsa {
            "None required".into()
        } else {
            model::format_time(result.persistence_us).into()
        });
        state.set_result_total(model::format_time(result.total_us).into());
        state.set_result_bytes(format!("{} B total", result.signature_bytes()).into());
        state.set_result_states(match result.first_index {
            Some(first) if result.input_count == 1 => format!("{first} (1 consumed)").into(),
            Some(first) => format!(
                "{}–{} ({} consumed)",
                first,
                first + result.input_count - 1,
                result.input_count
            )
            .into(),
            None => "Unchanged".into(),
        });
        let suffix = if result.reused_state {
            " Test state reuse was enabled."
        } else {
            ""
        };
        state.set_result_detail(
            format!(
                "{} of {} input signatures verified.{suffix}",
                result.input_count, result.input_count
            )
            .into(),
        );
        #[cfg(feature = "partial-cache")]
        if result.algorithm == Algorithm::SlhDsa {
            state.set_result_detail(
                format!(
                    "{} verified · cache used for {} of {}",
                    result.input_count, result.subtree_hits, result.input_count
                )
                .into(),
            );
        }
    }
}

fn queue_progress(ui: &slint::Weak<AppWindow>, completed: u32, total: u32, detail: String) {
    let weak = ui.clone();
    let _ = slint::invoke_from_event_loop(move || {
        if let Some(ui) = weak.upgrade() {
            let state = ui.global::<AppState>();
            state.set_progress(completed as i32);
            state.set_progress_total(total as i32);
            state.set_busy_detail(detail.into());
        }
    });
}

/// One worker owns the key/state/cache at a time. UI remains event-driven and
/// cannot mutate the index, transaction, or key while an operation is running.
fn run_job(
    ui: &AppWindow,
    controller: Arc<Mutex<Controller>>,
    filesystem: Arc<FileSystem>,
    title: &str,
    detail: &str,
    job: impl FnOnce(&mut Controller, &DeviceStore, &slint::Weak<AppWindow>) -> Result<i32, String>
        + Send
        + 'static,
) {
    {
        let mut guard = controller.lock().unwrap();
        if guard.busy {
            return;
        }
        guard.busy = true;
    }
    let state = ui.global::<AppState>();
    state.set_busy(true);
    state.set_error("".into());
    state.set_busy_title(title.into());
    state.set_busy_detail(detail.into());
    state.set_progress(0);
    state.set_progress_total(0);
    let weak = ui.as_weak();
    std::thread::spawn(move || {
        let outcome = {
            let mut guard = controller.lock().unwrap();
            let result = job(&mut guard, &DeviceStore(filesystem), &weak);
            guard.busy = false;
            result
        };
        let _ = slint::invoke_from_event_loop(move || {
            let Some(ui) = weak.upgrade() else { return };
            let guard = controller.lock().unwrap();
            sync_ui(&ui, &guard);
            let state = ui.global::<AppState>();
            state.set_busy(false);
            match outcome {
                Ok(page) => state.set_page(page),
                Err(error) => {
                    if guard.session.is_none() && state.get_page() != 6 {
                        state.set_page(0);
                    } else if state.get_page() == 0 {
                        state.set_page(1);
                    }
                    state.set_error(error.into());
                }
            }
        });
    });
}

fn app_main(cx: AppContext, ui: AppWindow) {
    log_server::init_wait(env!("CARGO_CRATE_NAME")).unwrap();
    log::set_max_level(log::LevelFilter::Info);
    theme::init(&ui);
    let filesystem = cx.fs.clone();
    let controller = Arc::new(Mutex::new(Controller::default()));
    sync_ui(&ui, &controller.lock().unwrap());

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        let filesystem = filesystem.clone();
        ui.global::<Callbacks>().on_generate_key(move || {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() { return; }
            run_job(&ui, controller.clone(), filesystem.clone(), "Creating your key", "Building both trees and saving their public nodes", move |controller, store, _| {
                if controller.storage_blocked {
                    return Err("Existing state could not be read safely. Use Reset from the menu before creating a new key.".into());
                }
                if controller.session.is_some() { return Ok(1); }
                match model::generate_session(store, random_seed) {
                    Ok(session) => {
                        controller.session = Some(session);
                        controller.transaction = None;
                        controller.result = None;
                        controller.last_slh = None;
                        controller.last_xmss = None;
                        Ok(1)
                    }
                    Err(error) => {
                        // Distinguish a transient RNG failure (no file was
                        // written) from a storage error after a possible commit.
                        // Reconcile the actual durable record before any retry.
                        match model::load_session(store) {
                            Ok(session) => {
                                controller.session = session;
                                controller.storage_blocked = false;
                            }
                            Err(_) => controller.storage_blocked = true,
                        }
                        Err(error)
                    }
                }
            });
        });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        let filesystem = filesystem.clone();
        ui.global::<Callbacks>().on_run_benchmark(move |depth, rounds| {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() { return; }
            run_job(
                &ui, controller.clone(), filesystem.clone(),
                "Running benchmark", "Preparing a temporary key",
                move |controller, _, weak| {
                    let depth = u8::try_from(depth).map_err(|_| "Invalid tree depth.")?;
                    let rounds = u32::try_from(rounds).map_err(|_| "Invalid run count.")?;
                    let report = benchmark::run(depth, rounds, random_seed, |done, total, stage| {
                        queue_progress(weak, done, total, stage.to_owned());
                        // Give the progress redraw and USB input a frame before
                        // starting the next timer, especially for short XMSS calls.
                        if done < total {
                            std::thread::sleep(std::time::Duration::from_millis(50));
                        }
                    })?;
                    // Public timings and sizes only. All times are means in microseconds.
                    log::info!("SHRINCS_KEYGEN,depth={depth},runs={rounds},seed_us={},xmss_us={},slh_us={},total_us={},cache_bytes={},backend={}",
                        report.keygen.seed_us, report.keygen.xmss_us, report.keygen.slh_us,
                        report.keygen.total_us, report.cache_bytes, backend_label());
                    for (name, path) in [("XMSS", &report.xmss), ("SLH-DSA", &report.slh)] {
                        log::info!("SHRINCS_COMPARE,depth={depth},runs={rounds},path={name},uncached_us={},cached_us={},verify_us={},bytes={}",
                            path.uncached_us, path.cached_us, path.verify_us, path.signature_bytes);
                    }
                    controller.report = Some(report);
                    Ok(7)
                },
            );
        });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        ui.global::<Callbacks>()
            .on_create_transaction(move |count| {
                let Some(ui) = weak.upgrade() else { return };
                if ui.global::<AppState>().get_busy() {
                    return;
                }
                let mut guard = controller.lock().unwrap();
                if guard.busy {
                    return;
                }
                let result = (|| {
                    let session = guard.session.as_ref().ok_or("Create a key first.")?;
                    let count =
                        u32::try_from(count).map_err(|_| "Input count must be positive.")?;
                    model::check_inputs(count)?;
                    let mut entropy = [0u8; 32];
                    getrandom::getrandom(&mut entropy)
                        .map_err(|e| format!("Transaction randomness failed: {e}"))?;
                    Transaction::new(count, entropy, &session.record.public)
                })();
                match result {
                    Ok(transaction) => {
                        guard.transaction = Some(transaction);
                        guard.result = None;
                        guard.last_slh = None;
                        guard.last_xmss = None;
                        sync_ui(&ui, &guard);
                        ui.global::<AppState>().set_page(2);
                    }
                    Err(error) => ui.global::<AppState>().set_error(error.into()),
                }
            });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        let filesystem = filesystem.clone();
        ui.global::<Callbacks>().on_sign(move |stateful| {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() { return; }
            let algorithm = if stateful { Algorithm::Xmss } else { Algorithm::SlhDsa };
            run_job(&ui, controller.clone(), filesystem.clone(), &format!("Signing with {}", algorithm.label()), "Signing and verifying each synthetic input", move |controller, store, weak| {
                if controller.storage_blocked { return Err("Storage is unavailable. Reopen the app or Reset to continue.".into()); }
                let session = controller.session.as_mut().ok_or("Create a key first.")?;
                let transaction = controller.transaction.as_ref().ok_or("Create a transaction first.")?;
                let progress = |done, total| queue_progress(weak, done, total,
                    format!("Signed and verified {done} of {total} inputs"));
                progress(0, transaction.input_count);
                let result = model::sign_transaction(session, store, transaction, algorithm, progress)?;
                // The log carries only public benchmark metrics, never key bytes.
                log::info!("SHRINCS_BENCH,path={},inputs={},sign_us={},verify_us={},persist_us={},total_us={},bytes={},backend={}",
                    algorithm.label(), result.input_count, result.signing_us, result.verification_us,
                    result.persistence_us, result.total_us, result.signature_bytes(), backend_label());
                #[cfg(feature = "partial-cache")]
                log::info!("SHRINCS_CACHE,hits={},entries={}", result.subtree_hits, session.cache().map_or(0, shrincs::TreeCache::cached_subtrees));
                if algorithm == Algorithm::SlhDsa { controller.last_slh = Some(result.signing_us); }
                else { controller.last_xmss = Some(result.signing_us); }
                controller.result = Some(result);
                Ok(3)
            });
        });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        ui.global::<Callbacks>().on_back(move || {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() {
                return;
            }
            let mut guard = controller.lock().unwrap();
            if guard.busy {
                return;
            }
            guard.transaction = None;
            guard.result = None;
            guard.last_xmss = None;
            guard.last_slh = None;
            sync_ui(&ui, &guard);
            ui.global::<AppState>()
                .set_page(if guard.session.is_some() { 1 } else { 0 });
        });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        ui.global::<Callbacks>().on_dismiss_result(move || {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() {
                return;
            }
            let guard = controller.lock().unwrap();
            sync_ui(&ui, &guard);
            ui.global::<AppState>()
                .set_page(if guard.transaction.is_some() {
                    2
                } else if guard.session.is_some() {
                    1
                } else {
                    0
                });
        });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        let filesystem = filesystem.clone();
        ui.global::<Callbacks>().on_set_index(move |index| {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() { return; }
            run_job(&ui, controller.clone(), filesystem.clone(), "Saving XMSS state", "Writing the new index to app storage", move |controller, store, _| {
                if controller.storage_blocked { return Err("Storage is unavailable. Reopen the app or Reset to continue.".into()); }
                let index = u32::try_from(index).map_err(|_| "Index must be positive or zero.")?;
                let session = controller.session.as_mut().ok_or("Create a key first.")?;
                session.check_cache()?;
                if let Err(error) = session.record.set_index(store, index) {
                    controller.storage_blocked = true;
                    return Err(format!("The index write could not be confirmed. Reopen the app to reload its saved state, or Reset. {error}"));
                }
                Ok(if controller.transaction.is_some() { 2 } else { 1 })
            });
        });
    }

    {
        let weak = ui.as_weak();
        let controller = controller.clone();
        let filesystem = filesystem.clone();
        ui.global::<Callbacks>().on_reset(move || {
            let Some(ui) = weak.upgrade() else { return };
            if ui.global::<AppState>().get_busy() {
                return;
            }
            run_job(
                &ui,
                controller.clone(),
                filesystem.clone(),
                "Resetting the app",
                "Erasing the key, state, and precomputed trees",
                move |controller, store, _| {
                    let result = model::reset(store);
                    controller.session = None;
                    controller.report = None;
                    controller.transaction = None;
                    controller.result = None;
                    controller.last_xmss = None;
                    controller.last_slh = None;
                    controller.storage_blocked = result.is_err();
                    result.map(|_| 0)
                },
            );
        });
    }

    {
        let weak = ui.as_weak();
        ui.global::<Callbacks>().on_dismiss_error(move || {
            if let Some(ui) = weak.upgrade() {
                ui.global::<AppState>().set_error("".into());
            }
        });
    }

    run_job(
        &ui,
        controller,
        filesystem,
        "Opening SHRINCS",
        "Loading the key and checking the saved tree cache",
        |controller, store, _| match model::load_session(store) {
            Ok(session) => {
                controller.session = session;
                controller.storage_blocked = false;
                Ok(if controller.session.is_some() { 1 } else { 0 })
            }
            Err(error) => {
                controller.storage_blocked = true;
                Err(error)
            }
        },
    );
    ui.run().expect("SHRINCS UI running");
}
