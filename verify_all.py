#!/usr/bin/env python3
"""Master exact-rational verification driver for:
  Principal Permanental Dominance for Every Non-Giant Primitive Permutation Group.

Runs all 17 standalone pure-Python-stdlib exact verifiers covering:
- All 2,845 non-giant primitive subgroups in 33 <= n <= 531;
- 36 of the 52 non-solvable non-giant primitive subgroups in 18 <= n <= 32 via T_exact <= 1;
- All 54 remaining non-solvable non-giant primitive subgroups in 8 <= n <= 32
  (including M_11, M_12, M_22:2, M_23, M_24, O_7(2), ASL(5,2), AGL(4,2),
   PGammaL(2,9), PGammaL(2,8), ASL(3,2), PGL(2,7), PSL(2,8));
- Exact AST check confirming zero bare assert statements across every script.

Requires Python 3.10 or later (standard library only); byte-identical output under -I -B and -O -I -B.
"""
import ast
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
VER_DIR = ROOT / "verifiers"

SCRIPTS = [
    "cert_ge33_and_mid.py",
    "cert_m12.py",
    "cert_pgammal28.py",
    "cert_asl32.py",
    "cert_m11_deg11.py",
    "cert_pgammal29_s6.py",
    "cert_pgl27_psl28.py",
    "cert_m11_deg12.py",
    "cert_s5_deg10.py",
    "cert_s6_deg15.py",
    "cert_chain_deg10_13.py",
    "cert_fusion_deg11_16.py",
    "cert_chain_deg15_16_24.py",
    "cert_tilted_deg17_28.py",
    "cert_capacity_p14_3.py",
    "cert_capacity_p16_3.py",
    "cert_pgl211.py",
]


def check(ok, msg):
    if not ok:
        raise RuntimeError(str(msg))


def audit_ast():
    all_py = [Path(__file__).resolve()] + [VER_DIR / s for s in SCRIPTS]
    total_asserts = 0
    for p in all_py:
        tree = ast.parse(p.read_text(encoding="utf-8"))
        cnt = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
        total_asserts += cnt
        check(cnt == 0, ("bare assert found", p.name, cnt))
    return len(all_py), total_asserts


def main():
    check(sys.version_info >= (3, 10), "Python 3.10 or later is required.")
    n_files, n_asserts = audit_ast()
    print("AST audit: %d Python files checked, %d ast.Assert nodes." % (n_files, n_asserts))

    census = json.loads((VER_DIR / "census_54.json").read_text(encoding="utf-8"))
    check(len(census) == 54, ("census_54 count", len(census)))
    check(all(x["status"] == "CLOSED" for x in census), "all 54 closed")
    referenced = {x["verifier"] for x in census}
    check(referenced.issubset(set(SCRIPTS)), ("unrun verifier", referenced - set(SCRIPTS)))

    flags = ["-I", "-B"]
    if not __debug__:
        flags.append("-O")

    for name in SCRIPTS:
        script_path = VER_DIR / name
        res = subprocess.run(
            [sys.executable, *flags, str(script_path)],
            cwd=str(VER_DIR),
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError("Verifier %s failed (rc=%d):\n%s\n%s" % (
                name, res.returncode, res.stdout[-800:], res.stderr[-800:]))
        last_line = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()][-1]
        print("[PASS] %-26s | %s" % (name, last_line))

    print("ALL %d STANDALONE EXACT VERIFIERS PASSED (2845 non-giant primitive groups in [33,531] + 90 non-solvable in [8,32]: 36 via T_exact <= 1 + 54 dedicated)." % len(SCRIPTS))


if __name__ == "__main__":
    main()
