#!/usr/bin/env python3
"""Master exact-rational verification driver for:
  All-character permanental dominance for every non-giant primitive permutation group.

Runs all 19 standalone pure-Python-stdlib exact verifiers covering:
- All 2,845 non-giant primitive subgroups in 33 <= n <= 531;
- 36 of the 52 non-solvable non-giant primitive subgroups in 18 <= n <= 32 via T_exact <= 1;
- All 54 remaining non-solvable non-giant primitive subgroups in 8 <= n <= 32
  (including M_11, M_12, M_22:2, M_23, M_24, O_7(2), ASL(5,2), AGL(4,2),
   PGammaL(2,9), PGL(2,7), PSL(2,8), plus all 11 irreps of ASL(3,2) and
   all 11 irreps of PGammaL(2,8) including the 282-row Eisenstein cubic pair);
- Both non-solvable degree-6 primitive actions PGL(2,5) (all 7 irreps) and
  PSL(2,5) (all 5 irreps plus unweighted absolute-monomial dominance at slope 19/20);
- Strict AST audit confirming stdlib-only imports, zero bare assert statements,
  zero floating-point literals, and zero dynamic code execution across all 20 scripts.

Requires Python 3.10 or later (standard library only); byte-identical output under
`-W error -I -B` and `-O -W error -I -B`.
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
    "cert_asl32_allchars.py",
    "cert_pgammal28_highdeg.py",
    "cert_pgammal28_cubic.py",
    "cert_pgl25_psl25_allchars.py",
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
    total_floats = 0
    for p in all_py:
        tree = ast.parse(p.read_bytes(), filename=p.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                total_asserts += 1
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                total_floats += 1
            if isinstance(node, ast.Import):
                for alias in node.names:
                    check(
                        alias.name.split(".")[0] in sys.stdlib_module_names,
                        ("non-stdlib import", p.name, alias.name),
                    )
            elif isinstance(node, ast.ImportFrom):
                check(
                    node.level == 0 and node.module,
                    ("relative import", p.name, node.module),
                )
                check(
                    node.module.split(".")[0] in sys.stdlib_module_names,
                    ("non-stdlib import", p.name, node.module),
                )
            elif isinstance(node, ast.Call):
                fn = node.func
                check(
                    not (isinstance(fn, ast.Name) and fn.id in ("__import__", "eval", "exec"))
                    and not (isinstance(fn, ast.Attribute) and fn.attr == "import_module"),
                    ("dynamic code/import", p.name),
                )
        check(total_asserts == 0, ("bare assert found", p.name))
        check(total_floats == 0, ("float literal found", p.name))
    return len(all_py), total_asserts, total_floats


def main():
    check(sys.version_info >= (3, 10), "Python 3.10 or later is required.")
    n_files, n_asserts, n_floats = audit_ast()
    print(
        "AST audit: %d Python files checked, %d ast.Assert nodes, %d float literals, stdlib-only."
        % (n_files, n_asserts, n_floats),
        flush=True,
    )

    census = json.loads((VER_DIR / "census_54.json").read_text(encoding="utf-8"))
    check(len(census) == 54, ("census_54 count", len(census)))
    check(all(x["status"] == "CLOSED" for x in census), "all 54 closed")
    referenced = set()
    for entry in census:
        referenced.add(entry["verifier"])
        for extra in entry.get("extra_verifiers", ()):
            referenced.add(extra)
    check(referenced.issubset(set(SCRIPTS)), ("unrun verifier", referenced - set(SCRIPTS)))
    check("cert_pgl25_psl25_allchars.py" in set(SCRIPTS), "missing degree-6 allchars verifier")

    flags = ["-W", "error", "-I", "-B"]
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
        check(not res.stderr, ("unexpected stderr", name, res.stderr[-400:]))
        lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        check(bool(lines), ("empty stdout", name))
        print("[PASS] %-30s | %s" % (name, lines[-1]), flush=True)

    print(
        "ALL %d STANDALONE EXACT VERIFIERS PASSED "
        "(2845 in [33,531] + 90 non-solvable in [8,32] + all 34 irreps across ASL(3,2), PGammaL(2,8), PGL(2,5), PSL(2,5))."
        % len(SCRIPTS)
    )


if __name__ == "__main__":
    main()
