#!/usr/bin/env python3
"""Audit the source and replay the closed LiebP2 proof terms in four independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "LiebP2"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b")
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

DISCOVER = """import Lean
import LiebP2
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    if ci.isTheorem && !isPrivateName n then
      if let some idx := env.getModuleIdxFor? n then
        if (`LiebP2).isPrefixOf env.header.moduleNames[idx.toNat]! then
          logInfo m!"PUBLIC_THEOREM {n}"
"""


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_audit():
    files = sorted(p for p in ROOT.rglob("*.lean")
                   if not {".lake", ".git"}.intersection(p.relative_to(ROOT).parts))
    counts, digests, findings = {}, {}, []
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        for number, line in enumerate(lines, 1):
            if FORBIDDEN.search(line):
                findings.append(f"{name}:{number}: {line.strip()}")
            match = re.match(r"^\s*(?:public\s+)?import\s+(\S+)\s*$", line)
            if match and match[1].split(".")[0] not in ("Init", PACKAGE):
                findings.append(f"{name}:{number}: external import {match[1]}")
    require(not findings, "\n".join(findings))
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
            "Unexpected Lean toolchain pin")
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    require(manifest["packages"] == [], "External Lake dependencies found")
    return {"file_count": len(files), "total_lines": sum(counts.values()), "per_file_lines": counts,
            "source_sha256": digests, "forbidden_constructs": 0, "external_packages": []}


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    output = checked(lean, env, stdin=DISCOVER)
    targets = sorted(set(re.findall(r"^PUBLIC_THEOREM (\S+)$", output, flags=re.MULTILINE)))
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = set(PRINT.findall(audit_text))
    require(AUDIT + ".verified_bundle" in explicit and explicit.issubset(targets),
            f"Public theorem discovery disagrees with Audit.lean: {sorted(explicit - set(targets))}")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in targets)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(targets) == set(found), "Missing or unexpected theorem axiom output")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return targets, sorted(explicit), found


def inspect_export(path, targets):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"),
                        f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(kind == "thm" and "type" in decl and "value" in decl,
                            f"{name} is missing an exported theorem type or proof")
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {"lean_version": VERSION, "lean_githash": meta["lean"]["githash"],
            "exporter": meta["exporter"], "format": meta["format"], "bytes": path.stat().st_size,
            "lines": lines, "sha256": digest.hexdigest(), "axioms": sorted(assumptions),
            "targets": sorted(found), "decl_counts": dict(counts),
            "total_exported_decls": sum(counts.values())}


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="Also recheck the compiled audit module from scratch.")
    parser.add_argument("--threads", type=int, default=2, help="Rust checker threads.")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--archive", type=Path, help="Optionally retain the independently replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()
    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin") + os.pathsep + str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, explicit, axioms = check_axioms(lake, env)
    report.update(axioms=axioms, explicit_audit_targets=explicit, public_theorems=len(targets))
    print(f"Build and theorem axiom checks passed for {len(targets)} public declarations.", flush=True)
    with tempfile.TemporaryDirectory(prefix="lieb-p2-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run([lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                           cwd=ROOT, env=env, stdout=out, check=True)
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls, {report['export']['bytes']} bytes).", flush=True)
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({"export_file_path": str(export), "permitted_axioms": sorted(ALLOWED),
                                      "unpermitted_axiom_hard_error": True, "nat_extension": True,
                                      "string_extension": True, "pp_to_stdout": True,
                                      "print_success_message": True, "num_threads": args.threads}))
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(count == report["export"]["total_exported_decls"],
                f"Rust declaration count {count} disagrees with the expanded NDJSON inventory")
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(binary + " --from-export",
                                                     [bins[binary], "--from-export", str(export)], env)
        if args.fresh:
            report["leanchecker_fresh"] = replay("lake env leanchecker --fresh " + AUDIT,
                                                 [lake, "env", "leanchecker", "--fresh", AUDIT], env)
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)
    report["elapsed_seconds"] = elapsed(started)
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=args.json_out.parent, delete=False) as dest:
            json.dump(report, dest, indent=2, sort_keys=True)
            dest.write("\n")
        Path(dest.name).replace(args.json_out)
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    main()
