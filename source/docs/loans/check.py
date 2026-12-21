#!/usr/bin/env python3
"""Replay the book's examples. See src/appendix/reproduce.md for prerequisites."""
import argparse
import json
import os
import re
import subprocess
import tempfile
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

from book_source import ROOT, outline

SOURCE_DIR = ROOT.parents[1]
FIXTURES = SOURCE_DIR / "rust_verify_test" / "tests" / "loans" / "fixtures"
EXAMPLES = ROOT / "examples"
BOOK = ROOT / "book"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, cwd=SOURCE_DIR, env=None, fails=False):
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    expected = 1 if fails else 0
    require(result.returncode == expected,
            f"{cmd} exited {result.returncode}, expected {expected}\n"
            f"{result.stdout[-1500:]}\n{result.stderr[-2500:]}")
    return result


class Page(HTMLParser):
    def __init__(self, file):
        super().__init__()
        self.ids = set()
        self.links = set()
        html = file.read_text(encoding="utf-8")
        require("{{#include" not in html, f"{file}: unresolved include")
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        for name, value in attrs:
            if name == "id":
                self.ids.add(value)
            if name in ("href", "src") and value:
                self.links.add(value)


def check_book(tmp):
    chapters = outline()
    run("mdbook", "build", ROOT)
    paths = [BOOK / (c.key + ".html") for c in chapters]
    paths += [BOOK / "index.html", BOOK / "print.html", BOOK / "toc.html"]
    pages = {path: Page(path) for path in paths}
    checked = 0
    for file, page in pages.items():
        for link in page.links:
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            path = (file.parent / unquote(url.path)).resolve() if url.path else file
            require(path.is_file(), f"{file.name}: missing local link {link}")
            if url.fragment:
                require(path in pages and unquote(url.fragment) in pages[path].ids,
                        f"{file.name}: missing anchor {link}")
            checked += 1
    print(f"Book: {len(chapters)} entries, {checked} local links and assets", flush=True)
    run("mdbook", "test", ROOT)
    rustc = ["rustc", "--edition=2021", "--out-dir", tmp]
    run(*rustc, EXAMPLES / "two_phase.rs")
    run(tmp / "two_phase")
    err = run(*rustc, "--emit=metadata", EXAMPLES / "explicit.rs", fails=True).stderr
    require("error[E0502]" in err and "v.len()" in err, err)
    run(*rustc, "--emit=metadata", "--crate-type=lib", EXAMPLES / "translator.rs")
    print("Rust: documentation tests, two-phase pair and type-only conversion passed", flush=True)


def theorem_names(source):
    # The three files use named namespaces, named ends and top-level theorem declarations.
    names, stack = [], []
    for line in source.splitlines():
        match = re.match(r"^(namespace|end|theorem) ([\w.]+)", line)
        if not match:
            continue
        kind, name = match.groups()
        if kind == "namespace":
            stack.append(name)
        elif kind == "end":
            require(stack.pop() == name, f"Mismatched namespace {name}")
        else:
            names.append(".".join(stack + [name]))
    require(not stack, f"Unclosed namespaces: {stack}")
    return names


def check_lean(tmp):
    lean = ["lean", "+leanprover/lean4:v4.35.0", "-DwarningAsError=true"]
    env = dict(os.environ, LEAN_PATH=str(tmp))
    modules = {"Pointwise": 14, "ModularLoans": 28, "Protectors": 22}
    theorems = []
    for module, count in modules.items():
        file = ROOT / "lean" / (module + ".lean")
        names = theorem_names(file.read_text(encoding="utf-8"))
        require(len(names) == count, f"Update the count for {module}: {len(names)}")
        theorems.extend(names)
        run(*lean, "-o", tmp / (module + ".olean"), file.name, cwd=file.parent, env=env)
    audit = tmp / "Audit.lean"
    audit.write_text("".join(f"import {m}\n" for m in modules) +
                     "".join(f"#print axioms {t}\n" for t in theorems), encoding="utf-8")
    report = run(*lean, audit.name, cwd=tmp, env=env).stdout
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in theorems:
        match = re.search(re.escape(f"'{name}'") +
                          r"\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
                          report)
        require(match, f"Missing axiom report for {name}\n{report[:400]}")
        deps = set(re.findall(r"[\w.]+", match[1] or ""))
        require(deps <= allowed, f"{name} uses unexpected axioms: {deps - allowed}")
    print(f"Lean: {len(theorems)} named theorems checked, axiom audit passed", flush=True)


def check_miri():
    sysroot = run("cargo", "+nightly", "miri", "setup", "--print-sysroot").stdout.strip()
    miri = ["rustup", "run", "nightly", "miri", "--sysroot", sysroot,
            "--edition", "2024", "-Zmiri-tree-borrows"]
    mirror = FIXTURES / "composed" / "miri" / "composed_miri.rs"
    # Each outcome is a return value or the first forbidden access (kind and site).
    # Some ub_* functions have perfectly legal executions on particular inputs.
    cases = {
        "ok_parent_read_before_child_write": 0,
        "ub_parent_read_after_child_write": "write 24:27",
        "ok_shared_child_read_then_parent_write": 2,
        "ub_parent_write_then_shared_child_read": "read 30:95",
        "ok_two_phase": 2,
        "ok_reserved_receiver": 2,
        "ub_active_receiver": "write 36:34",
        "ok_write_after_return": 2,
        "ub_write_during_call": "write 49:73",
        "ok_sibling_write": 4,
        "ub_same_field_write": "write 65:15",
        "ub_record_write": "write 69:32",
        "ok_read_then_write": 1,
        "ok_other_field_written": 1,
        "ub_same_field_written": "read 123:42",
        "ok_reads_then_owner_write": 1,
        "ub_owner_write_in_loop": "read 137:23",
    }
    for n in range(4):
        cases[f"ok_reads_then_write {n}"] = 0
        cases[f"ub_write_then_read_in_loop {n}"] = 0 if n < 2 else "write 80:19"
    for suffix, site in [("", "95:5"), ("_if_expr", "108:5")]:
        cases[f"ok_write_other{suffix} false"] = 2
        cases[f"ok_write_other{suffix} true"] = 1
        cases[f"ub_write_selected{suffix} false"] = 2
        cases[f"ub_write_selected{suffix} true"] = "read " + site
    functions = set(re.findall(r'"((?:ok|ub)_\w+)" =>', mirror.read_text(encoding="utf-8")))
    require({case.split()[0] for case in cases} == functions, "Update the Miri replay matrix")

    def execute(file, case, expected):
        ub = isinstance(expected, str)
        result = run(*miri, file, "--", *case.split(), fails=ub)
        if ub:
            kind, site = expected.split()
            first = re.search(r"-->\s+(.+?:\d+:\d+)", result.stderr)
            require(f"error: Undefined Behavior: {kind} access" in result.stderr and
                    first and first[1].endswith(f"{file.name}:{site}"),
                    f"{case} expected {expected}\n{result.stderr[:1200]}")
        else:
            actual = result.stdout.strip()
            require(actual == ("" if expected is None else f"returned {expected}"),
                    f"{case} returned {actual!r}")
        return result.stderr

    for case, expected in cases.items():
        error = execute(mirror, case, expected)
        if case == "ub_write_during_call":
            require("Reserved (conflicted)" in error, error)
    sample = EXAMPLES / "end_access.rs"
    execute(sample, "read", None)
    error = execute(sample, "write", "write 17:14")
    require("Disabled due to a protector release" in error, error)
    print(f"Miri: {len(cases)} mirror runs and both release branches matched", flush=True)


def check_verus(tmp):
    verus = SOURCE_DIR / "target-verus" / "debug" / "verus"
    local, shared = "local_frame_instrumented", "shared_scalar_return_instrumented"
    pending, gap = "returned_reference_needs_lowering", "missing_call_contract"
    reader = {"reader": local, "lifetime_translator": pending}
    pointer = {"first": shared, "read": local}
    flags = {"A": [], "B": ["--check-loans", "--no-lifetime"]}
    flags["C"] = flags["B"] + ["--loan-pointer-control"]

    def probe(name, mode, expected, statuses=None, *, file=None):
        if file is None:
            file = (FIXTURES if "/" in name else EXAMPLES) / (name + ".rs")
        cfg = ["--cfg", "rustc_rejects"] if name.startswith("composed/") else []
        reject = isinstance(expected, tuple)
        result = run(verus, "--num-threads", "1", "--output-json", *flags[mode], *cfg, file,
                     fails=reject)
        data = json.loads(result.stdout)
        summary = data["verification-results"]
        label = f"{name} in mode {mode}"
        require(summary.get("success") == (not reject), f"{label}: {summary}")
        if reject:
            msg, site = expected
            require(msg in result.stderr and f"{file.name}:{site}" in result.stderr,
                    f"{label} expected {msg} at {site}\n{result.stderr[:1500]}")
        else:
            require(summary["verified"] == expected, f"{label}: {summary}")
        for func, status in (statuses or {}).items():
            details = data["func-details"][file.stem + "::" + func]
            actual = details["physical_loans"]["status"]
            require(actual == status, f"{label}::{func}: {actual}, expected {status}")
        return result.stderr

    probe("callables", "A", 5)
    probe("watch_y", "A", 1)
    probe("read_loop", "B", 3, {"read": local, "forward": shared})
    probe("observe", "B", 1, {"observe": pending})
    probe("acceptance/row2_pointer", "B", 2, pointer)
    diagnostic = probe("acceptance/row2_pointer", "C",
                       ("shared borrow must be permitted", "16:13"), pointer)
    require("deallocation must be permitted" in diagnostic, diagnostic)
    probe("acceptance/apply_opaque_v2", "B", 5,
          {"first": shared, "second_static": "shared_static_return_instrumented",
           "apply": "shared_frame_body_instrumented", "uses": gap})
    probe("dropped_bounds/exec_lender_live", "B", 2, reader)
    probe("dropped_bounds/exec_lender_written", "B",
          ("read must be permitted", "18:5"), reader)
    probe("dropped_bounds/expand_fnptr", "A", ("lifetime may not live long enough", "14:5"))
    probe("dropped_bounds/expand_fnptr", "B", ("this use reads the result", "30:5"))
    probe("dropped_bounds/moved_lender_direct", "B",
          ("tracked borrow retained by `a` must still be live", "13:24"),
          {"write_through": "no_local_owner_selected"})
    probe("composed/protector_end", "B", 5, {"keep": pending, "keep_write": pending,
          "ok_write_after_return": gap, "ub_write_during_call": gap})
    probe("composed/two_phase", "B", ("the call must establish the protected mutable argument",
          "55:5"), {"ub_active_receiver": local})

    controls = [
        ("callables", "wrong_answer", "forall|y: u64| f.ensures((5u64,), y) ==> y == 6",
         "f.ensures((5u64,), 6u64)", "A", ("postcondition not satisfied", "18:13")),
        ("callables", "wrong_pre", "apply_once(p, 5)", "apply_once(p, 1000)",
         "A", ("precondition not satisfied", "28:13")),
        ("read_loop", "negation", "i <= 2, readable(r)", "i <= 2, !readable(r)",
         "B", ("positive conjuncts", "14:28")),
        ("read_loop", "publish", "span(r) == span(x)", "readable(r)",
         "B", ("this public postcondition supports span observations", "6:13")),
    ]
    for base, name, before, after, mode, expected in controls:
        source = (EXAMPLES / (base + ".rs")).read_text(encoding="utf-8")
        require(source.count(before) == 1, f"Update negative control {name}")
        file = tmp / (name + ".rs")
        file.write_text(source.replace(before, after), encoding="utf-8")
        probe(name, mode, expected, file=file)
    print("Verus: 14 probes and 4 negative controls matched the recorded baseline", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check Lean files and axiom reports")
    parser.add_argument("--miri", action="store_true", help="replay Tree Borrows schedules")
    parser.add_argument("--verus", action="store_true", help="check the fork's focused probes")
    parser.add_argument("--all", action="store_true", help="combine all checks, including the book")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        if args.all or not (args.lean or args.miri or args.verus):
            check_book(tmp)
        if args.all or args.lean:
            check_lean(tmp)
        if args.all or args.miri:
            check_miri()
        if args.all or args.verus:
            check_verus(tmp)


if __name__ == "__main__":
    main()
