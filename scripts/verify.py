"""Replay and verify the six-column Connect Four Lean 4 proof (Python 3.11+, Lean 4.34.0-rc2)."""
import argparse
import concurrent.futures
from graphlib import TopologicalSorter
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

from artifacts import LEAN, ROOT, STATE, manifest, materialize_groups, sources, verify_tracked_sources
from scan_tokens import META, scan_paths

COMMIT = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

CORE_ENDPOINTS = (
    "PairLeaf180.AllEven.c4w6_empty_6x2_not_wwin",
    "PairLeaf180.AllEven.GenH4.h4_empty_win",
    "PairLeaf180.AllEven.opening_all_even_of_roots",
    "CheckCore.all_even_conditional_h6",
    "C4W6Inf.six_columns_inf_draw",
    "C4W6Inf.six_columns_inf_neither_wins",
    "C4W6Inf.winForInf_empty_embeds",
)

SMALL_DRAW_ENDPOINTS = (
    "Landing.sameEmpty",
    "Landing.exclusive",
    "Landing.full_draw",
    "Landing.legal_step",
    "Landing.Low.draw1",
    "Landing.draw2",
    "Landing.Low.draw3",
    "draw5_not_wwin",
    "draw5",
    "SmallDrawsAll",
    "CheckSmallDraws.c4w6_all_positive_heights_of_even_and_odd",
)

REVIEW_H4_ENDPOINTS = (
    "PairLeaf180.AllEven.GenH4.h4_empty_win",
    "ReviewAuditH4.review_conditional_h6",
)

H6_ENDPOINTS = (
    "PairLeaf180.AllEven.c4w6_empty_6x2_not_wwin",
    "PairLeaf180.AllEven.GenH4.h4_empty_win",
    "PairLeaf180.AllEven.GenH6.h6_empty_win",
    "PairLeaf180.AllEven.opening_all_even_of_roots",
    "ReviewAudit.review_conditional",
)

EVEN_ENDPOINTS = (
    "PairLeaf180.AllEven.Generated.Witness14.win",
    "PairLeaf180.AllEven.Generated.Witness22.win",
    "PairLeaf180.AllEven.Generated.Witness34.win",
    "PairLeaf180.AllEven.c4w6_all_even_hge4",
    "PairLeaf180.AllEven.c4w6_all_even_characterization",
    "C4W6Inf.six_columns_inf_draw",
    "C4W6Inf.six_columns_inf_neither_wins",
    "C4W6Inf.winForInf_empty_embeds",
)

ODD_ENDPOINTS = (
    "C4W6OddWin.pinpointLeaves_unconditional",
    "C4W6OddWin.c4w6_all_odd_hge7_unconditional",
    "C4W6OddWin.c4w6_all_odd_characterization_unconditional",
    "C4W6OddWin.c4w6_all_odd_win_iff_unconditional",
)

FULL_ENDPOINTS = (
    "PairLeaf180.AllEven.c4w6_all_even_characterization",
    "C4W6OddWin.c4w6_all_odd_win_iff_unconditional",
    "SmallDrawsAll",
    "CheckAllEndpoints.c4w6_all_positive_heights",
    "C4W6Inf.six_columns_inf_draw",
    "C4W6Inf.six_columns_inf_neither_wins",
    "C4W6Inf.winForInf_empty_embeds",
)

AUDIT_SCRIPTS = (
    "CheckCore.lean",
    "CheckSmallDraws.lean",
    "CheckEndpoints.lean",
    "CheckOddEndpoints.lean",
    "CheckAllEndpoints.lean",
    "ReviewAudit.lean",
    "ReviewAuditH4.lean",
)


def checked(args, **kwargs):
    return subprocess.run(args, cwd=LEAN, text=True, encoding="utf-8", check=True, **kwargs)


def environment(obj):
    lean_exe = os.environ.get("LEAN_BIN", "lean")
    prefix = Path(checked([lean_exe, "--print-prefix"], capture_output=True).stdout.strip())
    suffix = ".exe" if os.name == "nt" else ""
    compiler = str(prefix / "bin" / ("lean" + suffix))
    checker = prefix / "bin" / ("leanchecker" + suffix)
    version = checked([compiler, "--version"], capture_output=True).stdout.strip()
    if COMMIT not in version or "4.34.0-rc2" not in version:
        raise ValueError(f"Unexpected Lean toolchain: {version}")
    lock = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    if lock.get("packages") != []:
        raise ValueError(f"Expected zero external Lean packages, found: {lock.get('packages')!r}")
    env = dict(os.environ, LEAN_PATH=str(obj))
    return compiler, (str(checker) if checker.is_file() else None), env, version


def check_axioms(output, endpoints):
    reports = {}
    for name in endpoints:
        pat_some = r"(?m)^'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\][ \t]*$"
        pat_none = r"(?m)^'" + re.escape(name) + r"' does not depend on any axioms[ \t]*$"
        matches_some = re.findall(pat_some, output)
        matches_none = re.findall(pat_none, output)
        if len(matches_some) + len(matches_none) != 1:
            raise ValueError(f"Missing or repeated axiom report for {name}")
        if matches_none:
            axioms = set()
        else:
            raw = matches_some[0].strip()
            axioms = {s.strip() for s in raw.split(",") if s.strip()} if raw else set()
        if not axioms.issubset(STD_AXIOMS):
            raise ValueError(f"Unexpected axioms for {name}: {sorted(axioms)}")
        reports[name] = sorted(axioms)
    return reports


def verify_dag(graph, files):
    if {m.replace(".", "/") + ".lean" for m in graph} != files.keys():
        raise ValueError("Source and dependency inventories disagree")
    for name, deps in graph.items():
        if not isinstance(deps, list) or len(deps) != len(set(deps)) or any(dep not in graph for dep in deps):
            raise ValueError(f"Invalid, duplicate, or unknown dependency in {name}")
    return list(TopologicalSorter(graph).static_order())


def check_headers(graph):
    """Match the ordered local imports, rejecting previously unseen external imports."""
    external = {"Init", "Std", "Lean", "Lean.Elab.Deriving.ToExpr", "Lean.Elab.Print", "Lean.Elab.Tactic.Basic"}
    STATE.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=STATE) as tmp:
        compiler, _, env, _ = environment(Path(tmp))
        inputs = Path(tmp) / "files"
        paths = {m.replace(".", "/") + ".lean": m for m in graph}
        inputs.write_bytes("".join(f"{p}\n" for p in paths).encode("utf-8"))
        out = checked([compiler, "--run", str(ROOT / "scripts" / "ReadHeaders.lean"), str(inputs)],
                      env=env, capture_output=True).stdout
        for row in out.splitlines():
            source, imports = row.split("\t")
            mod = paths.pop(source)
            actual = [m for m in imports.split() if m not in external]
            if graph[mod] != actual:
                raise ValueError(f"Import mismatch in {source}: {actual} vs {graph[mod]}")
        if paths:
            raise ValueError(f"Unparsed Lean source: {next(iter(paths))}")
    print(f"Compared all {len(graph)} project source headers to imports.json", flush=True)


def closure_of(roots, graph):
    seen = set()
    stack = list(roots)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        for dep in graph[m]:
            if dep not in seen:
                stack.append(dep)
    return sorted(seen)


def run_token_audit(rel_paths):
    abs_paths = [LEAN / p for p in sorted(rel_paths)]
    count, forbidden_hits, meta_hits, audited_hits = scan_paths(abs_paths, return_audited=True)
    if count != len(abs_paths):
        raise ValueError("Incomplete token scan")
    if forbidden_hits:
        raise ValueError(f"Forbidden Lean constructs detected: {forbidden_hits}")
    if "#eval" in meta_hits:
        raise ValueError(f"Unexpected #eval in proof sources: {sorted(meta_hits['#eval'])}")
    return count, {t: sorted(meta_hits[t]) for t in META if t in meta_hits}, audited_hits


def compile_subset(
    mode,
    target_modules,
    graph,
    args,
    endpoint_script,
    endpoints,
    extra_checks=(),
    checker_targets=(),
):
    STATE.mkdir(exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix=mode + "-", dir=STATE))
    obj = run / "objects"
    obj.mkdir()
    compiler, checker, env, version = environment(obj)
    print(version, flush=True)
    threads = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)
    lean = [compiler, "-j", str(threads), "-R", str(LEAN)]

    target_set = set(target_modules)
    for m in target_set:
        unknown = set(graph[m]) - target_set
        if unknown:
            raise ValueError(f"Subset is not closed: {m} depends on {sorted(unknown)}")

    missing = {m: set(graph[m]) for m in target_set}
    total = len(missing)
    print(f"Compiling {total} modules from source (jobs={args.jobs}, threads/proc={threads})", flush=True)
    t0 = time.time()

    def compile_one(m):
        rel = Path(*m.split("."))
        out = (obj / rel).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        log = run / (m + ".log")
        with log.open("w", encoding="utf-8") as stream:
            status = subprocess.run(
                lean + ["-o", str(out), str((LEAN / rel).with_suffix(".lean"))],
                cwd=LEAN,
                env=env,
                stdout=stream,
                stderr=subprocess.STDOUT,
            )
        if status.returncode or not out.is_file():
            raise RuntimeError(f"{m} failed\n" + log.read_text(encoding="utf-8", errors="replace")[-3500:])

    done = 0
    pending = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while missing or pending:
            ready = sorted(m for m, deps in missing.items() if not deps)[: args.jobs - len(pending)]
            for m in ready:
                pending[pool.submit(compile_one, m)] = m
                del missing[m]
            if not pending:
                raise ValueError("Dependency cycle in target module subset")
            completed, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in completed:
                task.result()
                m = pending.pop(task)
                done += 1
                for deps in missing.values():
                    deps.discard(m)
                if done % 25 == 0 or done == total:
                    print(f"  {done}/{total} compiled ({time.time() - t0:.1f}s)", flush=True)

    reports = {}
    extra_ok = []
    for script, script_endpoints in [(endpoint_script, endpoints), *extra_checks]:
        res = subprocess.run(
            lean + [str(LEAN / script)], cwd=LEAN, env=env, text=True,
            encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(res.stdout, end="", flush=True)
        (run / (Path(script).stem + ".log")).write_text(res.stdout, encoding="utf-8")
        if res.returncode:
            raise RuntimeError(f"{script} failed:\n{res.stdout[-3500:]}")
        for name, axioms in check_axioms(res.stdout, script_endpoints).items():
            if name in reports and reports[name] != axioms:
                raise ValueError(f"Inconsistent axiom reports for {name}")
            reports[name] = axioms
        if script != endpoint_script:
            extra_ok.append(script)

    leanchecker_results = {}
    if args.leanchecker:
        if checker is None:
            raise RuntimeError("leanchecker binary not found in the active Lean toolchain")
        for mod in checker_targets:
            t_lc = time.time()
            res = subprocess.run(
                [checker, mod],
                cwd=LEAN,
                env=env,
                text=True,
                encoding="utf-8",
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if res.returncode != 0:
                raise RuntimeError(f"leanchecker {mod} failed:\n{res.stdout[-3500:]}")
            leanchecker_results[mod] = round(time.time() - t_lc, 2)
            print(f"  leanchecker {mod}: PASS ({leanchecker_results[mod]}s)", flush=True)

    receipt = {
        "mode": mode,
        "toolchain": version,
        "external_packages": [],
        "compiled_from_source": done,
        "imported_from_cache": 0,
        "elapsed_seconds": round(time.time() - t0, 2),
        "endpoint_script": endpoint_script,
        "extra_scripts_passed": extra_ok,
        "axioms": reports,
        "leanchecker_passed": leanchecker_results,
    }
    receipt_path = run / "acceptance.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Acceptance receipt: {receipt_path}", flush=True)
    return receipt


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["sources", "core", "h6", "full-even", "full-odd", "full"])
    ap.add_argument("--assets", type=Path, help="read Release source archives offline from this directory")
    ap.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes (default 2)")
    ap.add_argument("--leanchecker", action="store_true", help="also run standalone leanchecker on top compiled modules")
    ap.add_argument("--check-headers", action="store_true",
                    help="in sources mode, also parse all direct imports with the pinned Lean")
    args = ap.parse_args()
    if args.check_headers and args.mode != "sources":
        ap.error("--check-headers requires sources mode")
    if args.leanchecker and args.mode == "sources":
        ap.error("--leanchecker requires a build mode")
    if args.jobs < 1:
        ap.error("--jobs must be positive")

    graph = manifest("imports.json")
    files = manifest("modules.json")
    verify_dag(graph, files)
    core = manifest("core-modules.json")
    core_mods = core["core_modules"]
    if core["count"] != len(core_mods) or len(core_mods) != len(set(core_mods)):
        raise ValueError("Invalid core inventory or count")
    if any(files[m.replace(".", "/") + ".lean"][1] is not None
           or not set(graph[m]).issubset(core_mods) for m in core_mods):
        raise ValueError("Core must be closed and tracked")
    if {grp for _, grp in files.values() if grp is not None} != manifest("sources.json")["assets"].keys():
        raise ValueError("Mismatched archive groups")
    tracked_total = sum(1 for _, (_, grp) in files.items() if grp is None)

    if args.mode == "sources":
        sources(args.assets)
        if args.check_headers:
            check_headers(graph)
        print(
            f"{len(files)} project source hashes verified ({tracked_total} Git + {len(files) - tracked_total} Release archive members)",
            flush=True,
        )
        audit_files = list(files.keys()) + list(AUDIT_SCRIPTS)
        scanned, meta, audited = run_token_audit(audit_files)
        print(
            f"{scanned} Lean files passed token scan (0 unverified forbidden constructs, 0 #eval; {len(audited)} SHA-256-locked tactic helper exception)",
            flush=True,
        )
        for rel, reason in audited:
            print(f"  audited exception: {rel} ({reason})", flush=True)
        for k, v in meta.items():
            print(f"  meta {k}: {len(v)} files", flush=True)
        return

    if args.mode == "core":
        tracked = verify_tracked_sources(files)
        print(f"{tracked} Git-tracked project source hashes verified (no Release download required)", flush=True)
        core_rel = [m.replace(".", "/") + ".lean" for m in core_mods] + [
            "CheckCore.lean",
            "CheckSmallDraws.lean",
            "ReviewAuditH4.lean",
        ]
        scanned, _, _ = run_token_audit(core_rel)
        print(f"{scanned} core Lean files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
        compile_subset(
            mode="core",
            target_modules=core_mods,
            graph=graph,
            args=args,
            endpoint_script="CheckCore.lean",
            endpoints=CORE_ENDPOINTS,
            extra_checks=(("CheckSmallDraws.lean", SMALL_DRAW_ENDPOINTS),
                          ("ReviewAuditH4.lean", REVIEW_H4_ENDPOINTS)),
            checker_targets=(
                "Empty6x2Refutation",
                "Generated.W6x4Z.Main",
                "OpeningGlue",
                "SixColumnsInfinite_PureCore",
                "RuleAudit",
                "LowDraw",
                "SmallHeights",
                "DefendH5",
                "H5Defense",
                "H5Draw",
                "OddHybridFast",
            ),
        )
        return

    if args.mode == "h6":
        tracked = verify_tracked_sources(files)
        materialize_groups(["h6"], args.assets, files=files)
        h6_mods = {m for m in graph if m.startswith("Generated.W6x6Z.")}
        subset = sorted(set(core_mods) | h6_mods)
        print(f"{tracked} Git-tracked + {len(h6_mods) - 1} H=6 shard source hashes verified", flush=True)
        rel_files = [m.replace(".", "/") + ".lean" for m in subset] + [
            "CheckCore.lean",
            "CheckSmallDraws.lean",
            "ReviewAudit.lean",
        ]
        scanned, _, _ = run_token_audit(rel_files)
        print(f"{scanned} core + H=6 Lean files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
        compile_subset(
            mode="h6",
            target_modules=subset,
            graph=graph,
            args=args,
            endpoint_script="ReviewAudit.lean",
            endpoints=H6_ENDPOINTS,
            extra_checks=(("CheckSmallDraws.lean", SMALL_DRAW_ENDPOINTS),
                          ("CheckCore.lean", CORE_ENDPOINTS)),
            checker_targets=("Generated.W6x6Z.Main", "OpeningGlue", "SixColumnsInfinite_PureCore", "H5Draw"),
        )
        return

    if args.mode == "full-even":
        even_groups = sorted(k for k in manifest("sources.json")["assets"] if not k.startswith("odd-"))
        verify_tracked_sources(files)
        materialize_groups(even_groups, args.assets, files=files)
        # The even inventory also contains 186 shards and five tracked modules
        # outside the two endpoint closures. AxiomAudit imports CounterexampleQ20.
        even_shards = [path[:-5].replace("/", ".") for path, (_, group) in files.items() if group in even_groups]
        subset = closure_of(["C4W6AllEvenWin", "SixColumnsInfinite_PureCore", "AxiomAudit",
                             "AxiomAuditAll", "W12RigidFast", "W12RigidCached", *even_shards], graph)
        rel_files = [m.replace(".", "/") + ".lean" for m in subset] + ["CheckEndpoints.lean", "CheckCore.lean", "ReviewAudit.lean"]
        scanned, _, _ = run_token_audit(rel_files)
        print(f"{scanned} even inventory and audit files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
        compile_subset(
            mode="full-even",
            target_modules=subset,
            graph=graph,
            args=args,
            endpoint_script="CheckEndpoints.lean",
            endpoints=EVEN_ENDPOINTS,
            extra_checks=(("CheckCore.lean", CORE_ENDPOINTS), ("ReviewAudit.lean", H6_ENDPOINTS)),
            checker_targets=("C4W6AllEvenWin", "SixColumnsInfinite_PureCore"),
        )
        return

    if args.mode == "full-odd":
        odd_groups = sorted(k for k in manifest("sources.json")["assets"] if k.startswith("odd-"))
        verify_tracked_sources(files)
        materialize_groups(odd_groups, args.assets, files=files)
        subset = closure_of(["C4W6AllOddWinUnconditional", "H5Draw", "RuleAudit"], graph)
        rel_files = [m.replace(".", "/") + ".lean" for m in subset] + ["CheckOddEndpoints.lean", "CheckSmallDraws.lean"]
        scanned, _, audited = run_token_audit(rel_files)
        print(
            f"{scanned} odd-closure + SmallDraws Lean files passed token scan ({len(audited)} SHA-256-locked tactic helper exception)",
            flush=True,
        )
        compile_subset(
            mode="full-odd",
            target_modules=subset,
            graph=graph,
            args=args,
            endpoint_script="CheckOddEndpoints.lean",
            endpoints=ODD_ENDPOINTS,
            extra_checks=(("CheckSmallDraws.lean", SMALL_DRAW_ENDPOINTS),),
            checker_targets=("C4W6AllOddWinUnconditional", "H5Draw", "RuleAudit"),
        )
        return

    # Full 42,994-module cold build from source (all positive heights + 6×∞)
    sources(args.assets)
    print(f"{len(files)} project source hashes verified", flush=True)
    audit_files = list(files.keys()) + list(AUDIT_SCRIPTS)
    scanned, _, audited = run_token_audit(audit_files)
    print(
        f"{scanned} Lean files passed token scan (0 unverified forbidden constructs, 0 #eval; {len(audited)} SHA-256-locked tactic helper exception)",
        flush=True,
    )
    compile_subset(
        mode="full",
        target_modules=sorted(graph.keys()),
        graph=graph,
        args=args,
        endpoint_script="CheckAllEndpoints.lean",
        endpoints=FULL_ENDPOINTS,
        extra_checks=(
            ("CheckEndpoints.lean", EVEN_ENDPOINTS),
            ("CheckOddEndpoints.lean", ODD_ENDPOINTS),
            ("CheckSmallDraws.lean", SMALL_DRAW_ENDPOINTS),
            ("CheckCore.lean", CORE_ENDPOINTS),
            ("ReviewAudit.lean", H6_ENDPOINTS),
        ),
        checker_targets=("C4W6AllEvenWin", "C4W6AllOddWinUnconditional", "H5Draw", "RuleAudit", "SixColumnsInfinite_PureCore"),
    )


if __name__ == "__main__":
    main()
