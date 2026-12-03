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

H6_ENDPOINTS = (
    "PairLeaf180.AllEven.c4w6_empty_6x2_not_wwin",
    "PairLeaf180.AllEven.GenH4.h4_empty_win",
    "PairLeaf180.AllEven.GenH6.h6_empty_win",
    "PairLeaf180.AllEven.opening_all_even_of_roots",
    "ReviewAudit.review_conditional",
)

FULL_ENDPOINTS = (
    "PairLeaf180.AllEven.Generated.Witness14.win",
    "PairLeaf180.AllEven.Generated.Witness22.win",
    "PairLeaf180.AllEven.Generated.Witness34.win",
    "PairLeaf180.AllEven.c4w6_all_even_hge4",
    "PairLeaf180.AllEven.c4w6_all_even_characterization",
    "C4W6Inf.six_columns_inf_draw",
    "C4W6Inf.six_columns_inf_neither_wins",
    "C4W6Inf.winForInf_empty_embeds",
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
    if lock.get("packages"):
        raise ValueError(f"Expected zero external Lean packages, found: {lock['packages']}")
    env = dict(os.environ, LEAN_PATH=str(obj))
    return compiler, (str(checker) if checker.is_file() else None), env, version


def check_axioms(output, endpoints):
    reports = {}
    for name in endpoints:
        pat = r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]"
        matches = re.findall(pat, output)
        if len(matches) != 1:
            raise ValueError(f"Missing or repeated axiom report for {name}")
        raw = matches[0].strip()
        axioms = {s.strip() for s in raw.split(",") if s.strip()} if raw else set()
        if not axioms.issubset(STD_AXIOMS):
            raise ValueError(f"Unexpected axioms for {name}: {sorted(axioms)}")
        reports[name] = sorted(axioms)
    return reports


def verify_dag(graph, files):
    if {m.replace(".", "/") + ".lean" for m in graph} != files.keys():
        raise ValueError("Source and dependency inventories disagree")
    order = list(TopologicalSorter({m: set(deps) for m, deps in graph.items()}).static_order())
    if len(order) != len(graph):
        raise ValueError("Dependency cycle in import graph")
    return order


def run_token_audit(rel_paths):
    abs_paths = [LEAN / p for p in sorted(rel_paths)]
    count, forbidden_hits, meta_hits = scan_paths(abs_paths)
    if forbidden_hits:
        raise ValueError(f"Forbidden Lean constructs detected: {forbidden_hits}")
    if "#eval" in meta_hits:
        raise ValueError(f"Unexpected #eval in proof sources: {sorted(meta_hits['#eval'])}")
    return count, {t: sorted(meta_hits[t]) for t in META if t in meta_hits}


def compile_subset(mode, target_modules, graph, args, endpoint_script, endpoints, extra_scripts=(), checker_targets=()):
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

    final = subprocess.run(lean + [str(LEAN / endpoint_script)], cwd=LEAN, env=env,
                           text=True, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = final.stdout
    print(output, end="", flush=True)
    if final.returncode != 0:
        raise RuntimeError(f"{endpoint_script} failed with exit code {final.returncode}")
    reports = check_axioms(output, endpoints)

    extra_ok = []
    for script in extra_scripts:
        res = subprocess.run(lean + [str(LEAN / script)], cwd=LEAN, env=env,
                             text=True, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (run / (Path(script).stem + ".log")).write_text(res.stdout, encoding="utf-8")
        if res.returncode != 0:
            raise RuntimeError(f"{script} failed:\n{res.stdout[-3500:]}")
        extra_ok.append(script)

    leanchecker_results = {}
    if args.leanchecker:
        if checker is None:
            raise RuntimeError("leanchecker binary not found in the active Lean toolchain")
        for mod in checker_targets:
            t_lc = time.time()
            res = subprocess.run([checker, mod], cwd=LEAN, env=env, text=True, encoding="utf-8",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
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
    ap.add_argument("mode", choices=["sources", "core", "h6", "full"])
    ap.add_argument("--assets", type=Path, help="read Release source archives offline from this directory")
    ap.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes (default 2)")
    ap.add_argument("--leanchecker", action="store_true", help="also run standalone leanchecker on top compiled modules")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")

    graph = manifest("imports.json")
    files = manifest("modules.json")
    verify_dag(graph, files)

    if args.mode == "sources":
        sources(args.assets)
        print(f"{len(files)} project source hashes verified (106 Git + {len(files) - 106} Release archive members)", flush=True)
        audit_files = list(files.keys()) + ["CheckCore.lean", "CheckEndpoints.lean", "ReviewAudit.lean", "ReviewAuditH4.lean"]
        scanned, meta = run_token_audit(audit_files)
        print(f"{scanned} Lean files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
        for k, v in meta.items():
            print(f"  meta {k}: {len(v)} files", flush=True)
        return

    if args.mode == "core":
        tracked = verify_tracked_sources(files)
        print(f"{tracked} Git-tracked project source hashes verified (no Release download required)", flush=True)
        core_mods = manifest("core-modules.json")["core_modules"]
        core_rel = [m.replace(".", "/") + ".lean" for m in core_mods] + ["CheckCore.lean", "ReviewAuditH4.lean"]
        scanned, _ = run_token_audit(core_rel)
        print(f"{scanned} core Lean files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
        compile_subset(
            mode="core",
            target_modules=core_mods,
            graph=graph,
            args=args,
            endpoint_script="CheckCore.lean",
            endpoints=CORE_ENDPOINTS,
            extra_scripts=("ReviewAuditH4.lean",),
            checker_targets=("Empty6x2Refutation", "Generated.W6x4Z.Main", "OpeningGlue", "SixColumnsInfinite_PureCore"),
        )
        return

    if args.mode == "h6":
        tracked = verify_tracked_sources(files)
        materialize_groups(["h6"], args.assets, files=files)
        core_mods = set(manifest("core-modules.json")["core_modules"])
        h6_mods = {m for m in graph if m.startswith("Generated.W6x6Z.")}
        subset = sorted(core_mods | h6_mods)
        print(f"{tracked} Git-tracked + {len(h6_mods) - 1} H=6 shard source hashes verified", flush=True)
        rel_files = [m.replace(".", "/") + ".lean" for m in subset] + ["CheckCore.lean", "ReviewAudit.lean"]
        scanned, _ = run_token_audit(rel_files)
        print(f"{scanned} core + H=6 Lean files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
        compile_subset(
            mode="h6",
            target_modules=subset,
            graph=graph,
            args=args,
            endpoint_script="ReviewAudit.lean",
            endpoints=H6_ENDPOINTS,
            extra_scripts=("CheckCore.lean",),
            checker_targets=("Generated.W6x6Z.Main", "OpeningGlue", "SixColumnsInfinite_PureCore"),
        )
        return

    # Full 14,209-module cold build from source
    sources(args.assets)
    print(f"{len(files)} project source hashes verified", flush=True)
    audit_files = list(files.keys()) + ["CheckCore.lean", "CheckEndpoints.lean", "ReviewAudit.lean", "ReviewAuditH4.lean"]
    scanned, _ = run_token_audit(audit_files)
    print(f"{scanned} Lean files passed token scan (0 forbidden constructs, 0 #eval)", flush=True)
    compile_subset(
        mode="full",
        target_modules=sorted(graph.keys()),
        graph=graph,
        args=args,
        endpoint_script="CheckEndpoints.lean",
        endpoints=FULL_ENDPOINTS,
        extra_scripts=("CheckCore.lean", "ReviewAudit.lean"),
        checker_targets=("C4W6AllEvenWin", "SixColumnsInfinite_PureCore"),
    )


if __name__ == "__main__":
    main()
