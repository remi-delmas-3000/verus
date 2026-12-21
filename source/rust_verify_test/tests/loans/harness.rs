//! Runner for the loan-checker tests.
//!
//! The shared harness (`common::run_verus_with_crate_args`) accepts a fixed set of options and
//! has no way to pass `--check-loans`, so this module builds the same `rust_verify` command line
//! itself and adds the flags of each checker mode. A test is a `Case`: a set of source files
//! and a sequence of runs (`Step`s) in one directory, so that a later run can import a crate
//! that an earlier run exported. Each step states the outcome it expects; a mismatch fails the
//! test and prints the observed outcome in the same builder syntax.
//!
//! Setting `LOANS_RECORD=<dir>` writes the observed outcome of every case to `<dir>/<case>.json`
//! and skips the comparison. For regression evidence use `LOANS_REPORT=<dir>`,
//! which writes a report and still checks every expectation.

use crate::common::{Diagnostic, parse_diags, target_profile_dir, verus_target_profile_dir};
use std::path::{Path, PathBuf};

/// The checker configuration of one run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Plain Verus (rustc lifetime checking on, no loan checker).
    A,
    /// The loan checker in place of rustc lifetime checking: `--check-loans --no-lifetime`.
    B,
    /// Mode B with the control that drops the returned tag at calls through a pointer:
    /// `--check-loans --no-lifetime --loan-pointer-control`.
    C,
    /// The loan checker with rustc lifetime checking on: `--check-loans`. Proved monitor
    /// effects are exported only in this mode.
    L,
}

impl Mode {
    fn flags(self) -> &'static [&'static str] {
        match self {
            Mode::A => &[],
            Mode::B => &["--check-loans", "--no-lifetime"],
            Mode::C => &["--check-loans", "--no-lifetime", "--loan-pointer-control"],
            Mode::L => &["--check-loans"],
        }
    }
}

pub use Mode::{A, B, C, L};

/// One reported error: message, primary location (`file:line:column`) and the source text
/// under the primary span (first line only, trimmed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErrorSite {
    pub message: String,
    pub location: String,
    pub text: String,
}

/// Loan-check assertions and monitor operations found in the SST of one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SstSummary {
    pub function: String,
    pub notes: Vec<String>,
    pub operations: Vec<String>,
    pub wrapped: Vec<String>,
}

/// What one run produced.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub ok: bool,
    /// `(verified, errors)` from the `verification-results` of `--output-json`; `None` when
    /// the run stopped before verification.
    pub counts: Option<(u64, u64)>,
    pub errors: Vec<ErrorSite>,
    /// Coverage status (`func-details[..].physical_loans.status`) of every function outside
    /// vstd; the path is relative to the crate when the function is local.
    pub coverage: Vec<(String, String)>,
    pub sst: Vec<SstSummary>,
    pub sites: Vec<(String, serde_json::Value)>,
    pub flows: Vec<(String, serde_json::Value)>,
    pub seconds: f64,
}

/// What a step expects. A field left `None` is not checked.
#[derive(Clone, Debug, Default)]
pub struct Expect {
    ok: Option<bool>,
    counts: Option<Option<(u64, u64)>>,
    errors: Option<Vec<(&'static str, &'static str, &'static str)>>,
    coverage: Option<Vec<(&'static str, &'static str)>>,
    coverage_not: Vec<(&'static str, &'static str)>,
    calls: Vec<CallExpectation>,
    callback_results: Vec<(&'static str, &'static str, &'static str)>,
    flows: Vec<(&'static str, Vec<(&'static str, u64)>)>,
    wrapped: Vec<(&'static str, Vec<&'static str>)>,
    sst: Vec<(&'static str, Vec<&'static str>, Vec<&'static str>)>,
}

#[derive(Clone, Debug)]
struct CallExpectation {
    function: &'static str,
    rule: &'static str,
    origin: u64,
    // Each expected pair is an input projection and a binder slot.
    bounds: Vec<(u64, u64)>,
}

/// One run of `rust_verify` inside a case.
#[derive(Clone, Debug)]
pub struct Step {
    mode: Mode,
    file: &'static str,
    crate_name: Option<&'static str>,
    lib: bool,
    export: bool,
    deps: Vec<&'static str>,
    args: Vec<&'static str>,
    expect: Expect,
}

/// Starts a step that runs `file` in `mode`. The crate name defaults to the file stem.
pub fn run(mode: Mode, file: &'static str) -> Step {
    Step {
        mode,
        file,
        crate_name: None,
        lib: false,
        export: false,
        deps: Vec::new(),
        args: Vec::new(),
        expect: Expect::default(),
    }
}

impl Step {
    pub fn crate_name(mut self, name: &'static str) -> Self {
        self.crate_name = Some(name);
        self
    }

    /// Passes `--crate-type lib` (the default is a binary crate, as for `verus file.rs`).
    pub fn lib(mut self) -> Self {
        self.lib = true;
        self
    }

    /// Compiles the crate to `lib<name>.rlib` and exports its VIR to `<name>.vir`, for later
    /// steps that list it in `deps`.
    pub fn export(mut self) -> Self {
        self.export = true;
        self
    }

    /// Imports crates exported by earlier steps of the same case.
    pub fn deps(mut self, deps: &[&'static str]) -> Self {
        self.deps.extend_from_slice(deps);
        self
    }

    /// Passes further arguments verbatim (for example `--verify-function f`).
    pub fn args(mut self, args: &[&'static str]) -> Self {
        self.args.extend_from_slice(args);
        self
    }

    /// The run exits with status 0.
    pub fn succeeds(mut self) -> Self {
        self.expect.ok = Some(true);
        self
    }

    /// The run exits with a nonzero status.
    pub fn fails(mut self) -> Self {
        self.expect.ok = Some(false);
        self
    }

    /// `verification-results` reports `verified` functions and `errors` failures.
    pub fn counts(mut self, verified: u64, errors: u64) -> Self {
        self.expect.counts = Some(Some((verified, errors)));
        self
    }

    /// The run stops before verification, so it reports no verification results.
    pub fn no_counts(mut self) -> Self {
        self.expect.counts = Some(None);
        self
    }

    /// Exactly these errors are reported, in any order: (message prefix, `file:line:column`,
    /// prefix of the source text under the primary span).
    pub fn errors(mut self, errors: &[(&'static str, &'static str, &'static str)]) -> Self {
        self.expect.errors = Some(errors.to_vec());
        self
    }

    /// Exactly these functions outside vstd report a loan coverage status.
    pub fn coverage(mut self, coverage: &[(&'static str, &'static str)]) -> Self {
        self.expect.coverage = Some(coverage.to_vec());
        self
    }

    /// The function does not report this coverage status (used by known-gap tests).
    pub fn coverage_not(mut self, function: &'static str, status: &'static str) -> Self {
        self.expect.coverage_not.push((function, status));
        self
    }

    /// Distinguish a verified getter from a declared external promise.
    pub fn callback_result(mut self, caller: &'static str, provider: &'static str, rule: &'static str) -> Self {
        self.expect.callback_results.push((caller, provider, rule));
        self
    }

    /// Require exactly one invocation, with a complete residual map and
    /// at least one emitted proof obligation at that site.
    pub fn call(mut self, function: &'static str, rule: &'static str, origin: u64, bounds: &[(u64, u64)]) -> Self {
        self.expect.calls.push(CallExpectation { function, rule, origin, bounds: bounds.to_vec() });
        self
    }

    /// Require a flat tuple transfer, with every result connected to
    /// the specified input and the expected Rust kind at both endpoints.
    pub fn transfer(mut self, function: &'static str, outputs: &[(&'static str, u64)]) -> Self {
        self.expect.flows.push((function, outputs.to_vec()));
        self
    }

    /// The SST of `function` carries exactly these loan-check assertion messages, in order,
    /// and uses exactly this set of monitor operations.
    pub fn sst(
        mut self,
        function: &'static str,
        notes: &[&'static str],
        operations: &[&'static str],
    ) -> Self {
        self.expect.sst.push((function, notes.to_vec(), operations.to_vec()));
        self
    }

    /// Require a use of the packed local, beyond just declaring it.
    pub fn wrapped(mut self, function: &'static str, locals: &[&'static str]) -> Self {
        self.expect.wrapped.push((function, locals.to_vec()));
        self
    }

    fn crate_name_or_stem(&self) -> &'static str {
        self.crate_name.unwrap_or_else(|| self.file.strip_suffix(".rs").unwrap_or(self.file))
    }
}

/// A set of files and the runs over them.
pub struct Case {
    name: &'static str,
    files: Vec<(&'static str, String)>,
    steps: Vec<Step>,
}

pub fn case(name: &'static str) -> Case {
    Case { name, files: Vec::new(), steps: Vec::new() }
}

impl Case {
    pub fn file(mut self, name: &'static str, contents: &'static str) -> Self {
        self.files.push((name, contents.to_owned()));
        self
    }

    /// Build a paired control from the same fixture. Fail on source drift
    /// instead of silently testing an unchanged or ambiguous program.
    pub fn variant(mut self, source: &str, name: &'static str, edits: &[(&str, &str)]) -> Self {
        let mut text = self.files.iter().find(|(file, _)| *file == source).unwrap().1.clone();
        for &(before, after) in edits {
            assert_eq!(text.matches(before).count(), 1, "{source}: expected one {before:?}");
            text = text.replace(before, after);
        }
        self.files.push((name, text));
        self
    }

    pub fn step(mut self, step: Step) -> Self {
        self.steps.push(step);
        self
    }

    /// Runs every step in order and panics if any outcome differs from its expectation.
    pub fn check(self) {
        let dir = target_profile_dir().join("test_inputs").join(format!("loans-{}", self.name));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        std::fs::create_dir_all(&dir).unwrap();
        for (name, contents) in &self.files {
            std::fs::write(dir.join(name), contents).expect("failed to write test file");
        }
        let record_dir = std::env::var_os("LOANS_RECORD").map(PathBuf::from);
        let report_dir = std::env::var_os("LOANS_REPORT").map(PathBuf::from);
        assert!(record_dir.is_none() || report_dir.is_none(), "LOANS_REPORT cannot disable comparison");
        let mut outcomes = Vec::new();
        let mut mismatches = Vec::new();
        for (index, step) in self.steps.iter().enumerate() {
            let outcome = run_step(&dir, index, step);
            if record_dir.is_none() {
                let problems = compare(&step.expect, &outcome);
                if !problems.is_empty() {
                    mismatches.push(format!(
                        "step {index} ({:?} {}):\n  {}\n  observed: {}",
                        step.mode,
                        step.file,
                        problems.join("\n  "),
                        render(&outcome)
                    ));
                }
            }
            outcomes.push(outcome);
        }
        let recording = record_dir.is_some();
        if let Some(record_dir) = record_dir.or(report_dir) {
            std::fs::create_dir_all(&record_dir).unwrap();
            let json = serde_json::json!({
                "case": self.name,
                "compared": !recording,
                "matched": !recording && mismatches.is_empty(),
                "steps": outcomes.iter().zip(&self.steps).map(|(o, s)| outcome_json(s, o))
                    .collect::<Vec<_>>(),
            });
            std::fs::write(
                record_dir.join(format!("{}.json", self.name)),
                serde_json::to_string_pretty(&json).unwrap(),
            )
            .unwrap();
            if recording { return; }
        }
        if !mismatches.is_empty() {
            panic!(
                "case {} (inputs kept in {}):\n{}",
                self.name,
                dir.display(),
                mismatches.join("\n")
            );
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

fn run_step(dir: &Path, index: usize, step: &Step) -> Outcome {
    if std::env::var("VERUS_IN_VARGO").is_err() {
        panic!("not running in vargo, read the README for instructions");
    }
    #[cfg(target_os = "macos")]
    let (pre, dl) = ("lib", "dylib");
    #[cfg(target_os = "linux")]
    let (pre, dl) = ("lib", "so");
    #[cfg(target_os = "windows")]
    let (pre, dl) = ("", "dll");
    let exe = if cfg!(target_os = "windows") { ".exe" } else { "" };

    let verus = verus_target_profile_dir();
    let lib = |name: &str| verus.join(name).to_str().unwrap().to_string();
    let crate_name = step.crate_name_or_stem();

    let mut args: Vec<String> = vec!["--internal-test-mode".into()];
    args.extend(step.mode.flags().iter().map(|s| s.to_string()));
    args.extend(["--num-threads", "1", "--crate-name", crate_name].map(String::from));
    if step.lib {
        args.extend(["--crate-type", "lib"].map(String::from));
    }
    args.extend([
        "--extern".into(),
        format!("verus_builtin={}", lib("libverus_builtin.rlib")),
        "--extern".into(),
        format!("verus_builtin_macros={}", lib(&format!("{pre}verus_builtin_macros.{dl}"))),
        "--extern".into(),
        format!(
            "verus_state_machines_macros={}",
            lib(&format!("{pre}verus_state_machines_macros.{dl}"))
        ),
        "-L".into(),
        format!("dependency={}", verus.to_str().unwrap()),
        "-Z".into(),
        "write_long_types_to_disk=no".into(),
        "-A".into(),
        "non_snake_case".into(),
        "-A".into(),
        "deprecated".into(),
    ]);
    args.push("-o".into());
    if step.export {
        args.extend([
            format!("lib{crate_name}.rlib"),
            "--compile".into(),
            "--export".into(),
            format!("{crate_name}.vir"),
        ]);
    } else {
        args.extend([format!("lib{crate_name}-{index}.rmeta"), "--emit=metadata".into()]);
    }
    args.extend(["--error-format=json", "--output-json"].map(String::from));
    args.extend(step.args.iter().map(|s| s.to_string()));
    let sst_dir = format!("sst-{index}");
    if !step.expect.sst.is_empty() || !step.expect.wrapped.is_empty() || std::env::var_os("LOANS_RECORD").is_some() {
        args.extend(["--log-dir", &sst_dir, "--log", "vir-sst"].map(String::from));
    }
    args.push(step.file.to_string());
    args.extend([
        "--cfg".into(),
        "vstd_todo".into(),
        "--extern".into(),
        format!("vstd={}", lib("libvstd.rlib")),
        "--import".into(),
        format!("vstd={}", lib("vstd.vir")),
    ]);
    for dep in &step.deps {
        args.extend([
            "--extern".into(),
            format!("{dep}=lib{dep}.rlib"),
            "--import".into(),
            format!("{dep}={dep}.vir"),
        ]);
    }

    let z3 = std::env::var("VERUS_Z3_PATH")
        .map(|p| {
            let p = PathBuf::from(p);
            if p.is_relative() { PathBuf::from("..").join(p) } else { p }
        })
        .unwrap_or_else(|_| PathBuf::from(format!("../z3{exe}")));
    let z3 = std::path::absolute(z3).expect("absolute path of the Z3 executable");

    let start = std::time::Instant::now();
    let run = std::process::Command::new(verus.join(format!("rust_verify{exe}")))
        .current_dir(dir)
        .env("VERUS_Z3_PATH", z3)
        .args(&args)
        .output()
        .expect("could not execute rust_verify");
    let seconds = start.elapsed().as_secs_f64();

    let stderr = std::str::from_utf8(&run.stderr).unwrap().trim();
    let mut errors = Vec::new();
    let mut expand_notes = Vec::new();
    let mut unexpected_output = false;
    let _ = parse_diags(stderr, &mut errors, &mut expand_notes, &mut unexpected_output);
    let json: Option<serde_json::Value> =
        serde_json::from_str(std::str::from_utf8(&run.stdout).unwrap_or("").trim()).ok();
    let counts = json.as_ref().and_then(|j| {
        let r = j.get("verification-results")?;
        Some((r.get("verified")?.as_u64()?, r.get("errors")?.as_u64()?))
    });
    let mut coverage = Vec::new();
    let mut sites = Vec::new();
    let mut flows = Vec::new();
    if let Some(details) = json.as_ref().and_then(|j| j.get("func-details")?.as_object()) {
        let prefix = format!("{crate_name}::");
        for (path, detail) in details {
            if path.starts_with("vstd::") {
                continue;
            }
            if let Some(list) = detail.get("loan_sites").and_then(|v| v.as_array()) {
                let name = path.strip_prefix(&prefix).unwrap_or(path);
                sites.extend(list.iter().map(|v| (name.to_owned(), v.clone())));
            }
            if let Some(status) =
                detail.get("physical_loans").and_then(|p| p.get("status")).and_then(|s| s.as_str())
            {
                let path = path.strip_prefix(&prefix).unwrap_or(path);
                coverage.push((path.to_string(), status.to_string()));
                if let Some(flow) = detail["physical_loans"].get("flow") {
                    flows.push((path.to_string(), flow.clone()));
                }
            }
        }
    }
    coverage.sort();
    let sst_file = dir.join(&sst_dir).join("root-sst.vir");
    let sst_text = std::fs::read_to_string(&sst_file).unwrap_or_default();
    let mut sst_functions: Vec<&str> = step.expect.sst.iter().map(|(f, _, _)| *f).collect();
    for (function, _) in &step.expect.wrapped {
        if !sst_functions.contains(function) { sst_functions.push(function); }
    }
    if std::env::var_os("LOANS_RECORD").is_some() {
        sst_functions = coverage.iter().map(|(f, _)| f.as_str()).collect();
    }
    let sst = sst_functions
        .iter()
        .filter_map(|function| sst_summary(&sst_text, crate_name, function))
        .collect();
    Outcome {
        ok: run.status.success(),
        counts,
        errors: errors.iter().map(error_site).collect(),
        coverage,
        sites,
        flows,
        sst,
        seconds,
    }
}

fn error_site(diag: &Diagnostic) -> ErrorSite {
    let primary = diag.spans.iter().find(|s| s.is_primary);
    let (location, text) = match primary {
        None => (String::new(), String::new()),
        Some(span) => {
            let file = Path::new(&span.file_name)
                .file_name()
                .map(|f| f.to_string_lossy().to_string())
                .unwrap_or_default();
            let text = span
                .text
                .first()
                .map(|t| {
                    let chars: Vec<char> = t.text.chars().collect();
                    let start = t.highlight_start.saturating_sub(1).min(chars.len());
                    let end = t.highlight_end.saturating_sub(1).clamp(start, chars.len());
                    chars[start..end].iter().collect::<String>().trim().to_string()
                })
                .unwrap_or_default();
            (format!("{file}:{}:{}", span.line_start, span.column_start), text)
        }
    };
    ErrorSite { message: diag.message.clone(), location, text }
}

/// Mirrors the reading of `root-sst.vir` used when the expectations were measured: the body of
/// one `FunctionSst`, its `loan check:` error notes in order, and the set of monitor operations
/// it names.
fn sst_summary(sst: &str, crate_name: &str, function: &str) -> Option<SstSummary> {
    let head = format!("(FunctionSst :name (Fun :path {crate_name}::{function})");
    let start = sst.find(&head)?;
    let rest = &sst[start + head.len()..];
    let body =
        &sst[start..start + head.len() + rest.find("(FunctionSst :name").unwrap_or(rest.len())];
    let note_re = regex::Regex::new(r#"Message :level Error :note "(loan check: [^"]+)""#).unwrap();
    let op_re = regex::Regex::new(
        r"vstd::t%loans::(?:t%transfer::)?((?:transfer|shared_callback|shared_return|shared_static|shared_frame|projection|callback_operand|group)_\w+|checked_callback|check_callback_operand|checked_copy_exit|checked_read_borrow|checked_read_end|checked_frozen_read|scalar_frame_post|access_ok|below_at_watch|extent_of_tag|same_alloc_of|span_of_tag)",
    )
    .unwrap();
    let notes = note_re.captures_iter(body).map(|c| c[1].to_string()).collect();
    let mut operations: Vec<String> = op_re.captures_iter(body).map(|c| c[1].to_string()).collect();
    operations.sort();
    operations.dedup();
    let packed = regex::Regex::new(r#"Exp Var \(VarIdent "loan_ref%([^"]+)""#).unwrap();
    let mut wrapped = packed.captures_iter(body).map(|c| c[1].to_string()).collect::<Vec<_>>();
    wrapped.sort();
    wrapped.dedup();
    Some(SstSummary { function: function.to_string(), notes, operations, wrapped })
}

fn compare(expect: &Expect, outcome: &Outcome) -> Vec<String> {
    let mut problems = Vec::new();
    if let Some(ok) = expect.ok {
        if ok != outcome.ok {
            problems.push(format!("expected exit success {ok}, observed {}", outcome.ok));
        }
    }
    if let Some(counts) = expect.counts {
        if counts != outcome.counts {
            problems.push(format!("expected counts {counts:?}, observed {:?}", outcome.counts));
        }
    }
    if let Some(errors) = &expect.errors {
        let mut unmatched: Vec<&ErrorSite> = outcome.errors.iter().collect();
        for (message, location, text) in errors {
            let found = unmatched.iter().position(|e| {
                e.message.starts_with(message)
                    && e.location == *location
                    && e.text.starts_with(text)
            });
            match found {
                Some(i) => {
                    unmatched.remove(i);
                }
                None => problems.push(format!("missing error {message:?} at {location} {text:?}")),
            }
        }
        for e in unmatched {
            problems
                .push(format!("unexpected error {:?} at {} {:?}", e.message, e.location, e.text));
        }
    }
    if let Some(coverage) = &expect.coverage {
        let mut expected: Vec<(String, String)> =
            coverage.iter().map(|(f, s)| (f.to_string(), s.to_string())).collect();
        expected.sort();
        if expected != outcome.coverage {
            problems
                .push(format!("expected coverage {expected:?}, observed {:?}", outcome.coverage));
        }
    }
    for (function, status) in &expect.coverage_not {
        if outcome.coverage.iter().any(|(f, s)| f == function && s == status) {
            problems.push(format!("{function} still reports {status}"));
        }
    }
    for (function, expected) in &expect.flows {
        let Some((_, v)) = outcome.flows.iter().find(|(f, _)| f == function) else {
            problems.push(format!("missing pointer transfer for {function}"));
            continue;
        };
        if v["results"].as_array().map(Vec::len) != Some(expected.len())
            || v["sources"].as_array().map(Vec::len) != Some(expected.len())
            || !v["sites"].as_u64().is_some_and(|n| n > 0) {
            problems.push(format!("incomplete transfer in {function}: {v}"));
        }
        for (i, &(kind, src)) in expected.iter().enumerate() {
            let input = &v["inputs"][src as usize];
            let result = &v["results"][i];
            if v["sources"][i] != src || result["kind"] != kind || input["kind"] != kind
                || input["path"] != serde_json::json!([{"Input": src}])
                || result["path"] != serde_json::json!(["Output", {"Field": i}])
                || input["width"] != result["width"] {
                problems.push(format!("wrong origin or type for {function} result {i}: {v}"));
            }
        }
    }
    for &(caller, provider, rule) in &expect.callback_results {
        let sites = outcome.sites.iter().filter_map(|(f, site)| {
            (f == caller && site["kind"] == "callback_result").then_some(site)
        }).collect::<Vec<_>>();
        if !matches!(sites.as_slice(), [site] if site["rule"] == rule &&
            site["providers"] == serde_json::json!([provider]) && site["span"].is_string()) {
            problems.push(format!("expected {rule} from {provider} in {caller}, observed {sites:?}"));
        }
    }
    for x in &expect.calls {
        let calls: Vec<_> = outcome.sites.iter().filter_map(|(f, v)| {
            (f == x.function && matches!(v["kind"].as_str(), Some("call" | "direct_call"))).then_some(v)
        }).collect();
        let [site] = calls.as_slice() else {
            problems.push(format!("expected one invocation in {}, got {calls:?}", x.function));
            continue;
        };
        let mut bounds = site["residuals"].as_array().and_then(|items| {
            items.iter().map(|r| {
                let input = &r["longer"];
                let index = input["path"][0]["Input"].as_u64()?;
                let slot = input["region"]["Bound"].as_array()?;
                (input["variance"] == "Contravariant" && input["binder_depth"] == 0 && slot.first()? == 0
                    && r["shorter"]["path"][0] == "Output" && r["shorter"]["variance"] == "Covariant")
                    .then_some((index, slot.get(1)?.as_u64()?))
            }).collect::<Option<Vec<_>>>()
        });
        if let Some(b) = &mut bounds { b.sort(); }
        let mut expected = x.bounds.clone();
        expected.sort();
        if site["rule"] != x.rule || site["origin"] != x.origin
            || bounds.as_ref() != Some(&expected)
            || !site["obligations"].as_array().is_some_and(|ops| !ops.is_empty())
            || site["kind"] == "call" && !site["coercions"].as_array().is_some_and(|from| {
                !from.is_empty() && from.iter().all(|id| outcome.sites.iter().any(|(f, c)|
                    f == x.function && c["kind"] == "coercion" && c["id"] == *id))
            })
            || site["kind"] == "direct_call" && !site["causes"].as_array().is_some_and(|at| !at.is_empty()) {
            problems.push(format!("expected {x:?}, observed {site}"));
        }
    }
    for (function, names) in &expect.wrapped {
        let summary = outcome.sst.iter().find(|s| s.function == *function);
        for name in names {
            if !summary.is_some_and(|s| s.wrapped.iter().any(|n| n == name)) {
                problems.push(format!("SST of {function} lacks a use of wrapped {name}"));
            }
        }
    }
    for (function, notes, operations) in &expect.sst {
        match outcome.sst.iter().find(|s| s.function == *function) {
            None => problems.push(format!("no SST found for {function}")),
            Some(found) => {
                if found.notes != *notes {
                    problems.push(format!(
                        "SST of {function}: expected notes {notes:?}, observed {:?}",
                        found.notes
                    ));
                }
                if found.operations != *operations {
                    problems.push(format!(
                        "SST of {function}: expected operations {operations:?}, observed {:?}",
                        found.operations
                    ));
                }
            }
        }
    }
    problems
}

/// The observed outcome in the builder syntax of this module.
fn render(outcome: &Outcome) -> String {
    let mut s = String::from(if outcome.ok { ".succeeds()" } else { ".fails()" });
    match outcome.counts {
        Some((v, e)) => s.push_str(&format!(".counts({v}, {e})")),
        None => s.push_str(".no_counts()"),
    }
    if !outcome.errors.is_empty() {
        let errors: Vec<String> = outcome
            .errors
            .iter()
            .map(|e| format!("({:?}, {:?}, {:?})", e.message, e.location, e.text))
            .collect();
        s.push_str(&format!(".errors(&[{}])", errors.join(", ")));
    }
    let coverage: Vec<String> =
        outcome.coverage.iter().map(|(f, st)| format!("({f:?}, {st:?})")).collect();
    s.push_str(&format!(".coverage(&[{}])", coverage.join(", ")));
    s
}

fn outcome_json(step: &Step, o: &Outcome) -> serde_json::Value {
    serde_json::json!({
        "mode": format!("{:?}", step.mode),
        "file": step.file,
        "args": step.args,
        "deps": step.deps,
        "sites": o.sites,
        "flows": o.flows,
        "crate": step.crate_name_or_stem(),
        "ok": o.ok,
        "counts": o.counts.map(|(v, e)| vec![v, e]),
        "errors": o.errors.iter().map(|e| vec![&e.message, &e.location, &e.text])
            .collect::<Vec<_>>(),
        "coverage": o.coverage.iter().map(|(f, s)| vec![f, s]).collect::<Vec<_>>(),
        "sst": o.sst.iter().map(|s| serde_json::json!({
            "function": s.function, "notes": s.notes, "operations": s.operations, "wrapped": s.wrapped,
        })).collect::<Vec<_>>(),
        "seconds": o.seconds,
    })
}
