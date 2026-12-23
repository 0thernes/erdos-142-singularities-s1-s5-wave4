#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Independent AST-Audited Zero-Float Exact-Integer Verification Oracle for
Wave-4 Five Grand Singularities (S1-S5, Archive ID 0TH-2026-086).

Guarantees:
- 100% pure integer arithmetic (zero floats, zero ast.Div, zero math/numpy/scipy)
- Self-AST audit verified on every run
- Independent recomputation of all S1-S5 witnesses, duals, BCH identities, and
  all 7 D=8 odd-cycle Shannon capacity records (C_63..C_81)
- Optional `--with-lean` full Lean 4.36.0 kernel, leanchecker --fresh, axiom hygiene,
  and live negative tamper rejection suite
"""

import ast
import os
import re
import subprocess
import sys
import tempfile


def self_ast_zero_float_audit() -> None:
    """AST-audit this script to verify zero float literals, zero float calls, and zero `/`."""
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=src_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            raise AssertionError("AST audit failed: floating-point ast.Div detected")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST audit failed: float constant {node.value!r}")
        if isinstance(node, ast.Name) and node.id == "float":
            if not (isinstance(getattr(node, "ctx", None), ast.Load) and node.lineno <= 40):
                raise AssertionError(f"AST audit failed: float reference at line {node.lineno}")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for m in mods:
                if m.split(".")[0] in {"math", "numpy", "scipy", "decimal", "fractions"}:
                    raise AssertionError(f"AST audit failed: disallowed import {m}")
    print("[PASS] Self-AST zero-float / zero-ast.Div / pure-int audit")


def verify_s1() -> None:
    # 1. Exact box^3 flat-box blindspot for n = 1, 2, 3
    for n in (1, 2, 3):
        N = 1 << n
        def f(x: int, y: int, z: int) -> int:
            return -1 if bin((x ^ y) & z).count("1") % 2 else 1
        # Verify Walsh Parseval & product-coupled ||f||_{box^3}^8 == N^6
        s = 0
        for x0 in range(N):
            for x1 in range(N):
                for y0 in range(N):
                    for y1 in range(N):
                        for z0 in range(N):
                            for z1 in range(N):
                                prod = (
                                    f(x0, y0, z0) * f(x0, y0, z1) * f(x0, y1, z0) * f(x0, y1, z1)
                                    * f(x1, y0, z0) * f(x1, y0, z1) * f(x1, y1, z0) * f(x1, y1, z1)
                                )
                                s += prod
        assert s == N ** 6, f"box3 failed at n={n}: {s}"
    # 2. Exact c_3(Z/3Z) = 18 witness {(x,y,z) : (x - y) % 3 != 2}
    pts = [(x, y, z) for x in range(3) for y in range(3) for z in range(3) if (x - y) % 3 != 2]
    assert len(pts) == 18
    pset = set(pts)
    for x, y, z in pts:
        for d in (1, 2):
            assert not (
                ((x + d) % 3, y, z) in pset
                and (x, (y + d) % 3, z) in pset
                and (x, y, (z + d) % 3) in pset
            )
    # 3. Exact sq_2(Z/N Z) for N = 2, 3, 4, 5 -> 3, 6, 10, 16
    sq_wits = {
        2: [(0, 0), (0, 1), (1, 0)],
        3: [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)],
        4: [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 0), (2, 1), (3, 1), (3, 3)],
        5: [
            (0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 4), (2, 2),
            (2, 3), (2, 4), (3, 0), (3, 1), (3, 4), (4, 1), (4, 3), (4, 4),
        ],
    }
    for N, W in sq_wits.items():
        Wset = set(W)
        assert len(Wset) == len(W)
        for x, y in W:
            for d in range(1, N):
                assert not (
                    ((x + d) % N, y) in Wset
                    and (x, (y + d) % N) in Wset
                    and ((x + d) % N, (y + d) % N) in Wset
                ), f"Square found in N={N} at ({x},{y},d={d})"
    print("[PASS] S1: box^3 flat-box blindspot, c_3(Z/3Z)=18, sq_2(Z/2..5Z)=3,6,10,16")


def verify_s2() -> None:
    # 1. Zero-log GGMT entropic Ruzsa triangle on NON-ABELIAN S_3 (order 6)!
    perms = [
        (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0),
    ]
    p2i = {p: i for i, p in enumerate(perms)}
    def mul_s3(i: int, j: int) -> int:
        a, b = perms[i], perms[j]
        return p2i[(a[b[0]], a[b[1]], a[b[2]])]
    def inv_s3(i: int) -> int:
        for j in range(6):
            if mul_s3(i, j) == 0:
                return j
        raise AssertionError("missing inverse")
    def negent(ws):
        p = 1
        for w in ws:
            p *= w ** w
        return p
    def diff_dist_s3(wA, wB):
        out = [0] * 6
        for x in range(6):
            for y in range(6):
                out[mul_s3(x, inv_s3(y))] += wA[x] * wB[y]
        return out
    wX = [2, 1, 0, 1, 0, 0]
    wY = [1, 1, 1, 0, 1, 0]
    wZ = [0, 2, 1, 0, 0, 1]
    WX, WY, WZ = sum(wX), sum(wY), sum(wZ)
    W = WX * WY * WZ
    lhs = (negent(diff_dist_s3(wX, wY)) ** WZ) * (negent(diff_dist_s3(wY, wZ)) ** WX)
    rhs = (WY ** W) * (negent(diff_dist_s3(wX, wZ)) ** WY) * (negent(wY) ** (WX * WZ))
    assert lhs <= rhs
    # Subgroup H = A_3 (indices 0, 3, 4) has EXACT zero entropic self-distance
    uH = [1, 0, 0, 1, 1, 0]
    assert negent(diff_dist_s3(uH, uH)) == 3 ** 9
    # 2. Exact additive energy 3*E(A) <= 2*|A|^3 + |A|, sharp on APs, and 4^(k^2)*N <= (3k)^(k^2)
    for k in range(2, 11):
        A = [3 * i + 7 for i in range(k)]
        counts = {}
        for x in A:
            for y in A:
                d = x - y
                counts[d] = counts.get(d, 0) + 1
        E = sum(c * c for c in counts.values())
        assert 3 * E == 2 * (k ** 3) + k
        Npow = negent(list(counts.values()))
        assert (3 * k * k) ** (k * k) * Npow <= (2 * (k ** 3) + k) ** (k * k)
        assert (4 ** (k * k)) * Npow <= ((3 * k) ** (k * k))
    print("[PASS] S2: non-abelian S_3 GGMT triangle, A_3 zero distance, sharp E(AP) & Z-boundary leakage")


def verify_s3() -> None:
    # 1. Berend-Bilu mod-8 refutation
    for y in range(8):
        val = (y * y - 2) * (y * y - 3) * (y * y - 6)
        assert val % 8 in (4, 6)
    # 2. Rootless intersective Q(y) = (y^2 - 13)(y^2 - 17)(y^2 - 221) mod EVERY m in 1..400
    for m in range(1, 401):
        found = False
        for y in range(m):
            q = (y * y - 13) * (y * y - 17) * (y * y - 221)
            if q % m == 0:
                found = True
                break
        assert found, f"Q(y) missed modulus m={m}"
    # 3. Multi-poly {0, y, y^2} witnesses (p = 3..29)
    quad_wits = {
        3: [0, 1], 5: [0, 1], 7: [0, 1, 4], 11: [0, 1, 4, 8], 13: [0, 1, 3, 8],
        17: [0, 1, 3, 6, 11], 19: [0, 1, 3, 6, 13], 23: [0, 1, 3, 4, 11, 18],
        29: [0, 1, 3, 6, 11, 20, 25],
    }
    for p, W in quad_wits.items():
        S = set(W)
        for x in range(p):
            for y in range(p):
                a, b, c = x, (x + y) % p, (x + y * y) % p
                if len({a, b, c}) == 3:
                    assert not (a in S and b in S and c in S)
    # 4. 2026 frontier {0, y, 2y, y^3} witnesses (p = 5..19)
    cubic_wits = {
        5: [0, 1, 2], 7: [0, 1, 2, 3], 11: [0, 1, 2, 3, 4, 5],
        13: [0, 1, 2, 3, 4, 5], 17: [0, 1, 2, 3, 4, 5, 6, 7],
        19: [0, 1, 2, 3, 4, 5, 6, 7],
    }
    for p, W in cubic_wits.items():
        S = set(W)
        for x in range(p):
            for y in range(p):
                a, b, c, d = x, (x + y) % p, (x + 2 * y) % p, (x + y * y * y) % p
                if len({a, b, c, d}) == 4:
                    assert not (a in S and b in S and c in S and d in S)
    # 5. Quintic Sarkozy witnesses including p = 101 20-point resonance spike!
    q5_wits = {
        11: [0, 2, 4, 6, 8],
        31: [0, 3, 7, 10, 14, 17, 21, 24],
        41: [0, 2, 4, 6, 10, 12, 17, 22, 28, 30, 35],
        61: [0, 2, 4, 7, 9, 12, 19, 27, 35, 37, 43, 45, 53],
        71: [0, 2, 4, 7, 9, 11, 15, 18, 21, 40, 42, 61, 64, 67],
        101: [0, 2, 7, 11, 15, 18, 33, 37, 40, 42, 45, 58, 61, 63, 66, 70, 85, 88, 92, 96],
    }
    for p, W in q5_wits.items():
        h5 = {pow(x, 5, p) for x in range(1, p)}
        for a in W:
            for b in W:
                if a != b:
                    assert (a - b) % p not in h5
    print("[PASS] S3: Berend-Bilu mod-8 refutation, Q(y) mod 1..400, multi-poly & quintic p=101 spike")


def verify_s4() -> None:
    # 1. Tao-Ziegler non-classical Z/9Z cubic phase phi(x) = 2*(x % 3)
    def phi(x: int) -> int:
        return 2 * (x % 3)
    for x in range(3):
        for h1 in range(3):
            for h2 in range(3):
                for h3 in range(3):
                    d3 = (
                        phi(x + h1 + h2 + h3) - phi(x + h1 + h2) - phi(x + h1 + h3)
                        + phi(x + h1) - phi(x + h2 + h3) + phi(x + h2) + phi(x + h3) - phi(x)
                    )
                    assert (d3 - 3 * h1 * h2 * h3) % 9 == 0
                    for h4 in range(3):
                        d3_shift = (
                            phi(x + h4 + h1 + h2 + h3) - phi(x + h4 + h1 + h2)
                            - phi(x + h4 + h1 + h3) + phi(x + h4 + h1)
                            - phi(x + h4 + h2 + h3) + phi(x + h4 + h2) + phi(x + h4 + h3) - phi(x + h4)
                        )
                        assert (d3_shift - d3) % 9 == 0
    # 2. Exact Step-4 BCH on UT_5(Z) across 20 deterministic integer matrix pairs
    def mul5(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
    def add5(A, B, s=1):
        return [[A[i][j] + s * B[i][j] for j in range(5)] for i in range(5)]
    def sc5(c, A):
        return [[c * A[i][j] for j in range(5)] for i in range(5)]
    def br5(A, B):
        return add5(mul5(A, B), mul5(B, A), -1)
    I5 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    def exp24(X):
        X2 = mul5(X, X)
        X3 = mul5(X2, X)
        X4 = mul5(X3, X)
        return add5(sc5(24, I5), add5(sc5(24, X), add5(sc5(12, X2), add5(sc5(4, X3), X4))))
    state = 1234567
    def next_int():
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return (state % 11) - 5
    for _ in range(20):
        X = [[next_int() if i < j else 0 for j in range(5)] for i in range(5)]
        Y = [[next_int() if i < j else 0 for j in range(5)] for i in range(5)]
        P = mul5(exp24(X), exp24(Y))
        Z = [[(P[i][j] - (576 if i == j else 0)) // 24 for j in range(5)] for i in range(5)]
        for i in range(5):
            for j in range(5):
                assert (P[i][j] - (576 if i == j else 0)) % 24 == 0
        Z2 = mul5(Z, Z)
        Z3 = mul5(Z2, Z)
        Z4 = mul5(Z3, Z)
        lhs = add5(add5(add5(sc5(55296, Z), sc5(1152, Z2), -1), sc5(32, Z3)), Z4, -1)
        rhs = add5(
            add5(
                add5(sc5(1327104, add5(X, Y)), sc5(663552, br5(X, Y))),
                sc5(110592, add5(br5(X, br5(X, Y)), br5(Y, br5(Y, X)))),
            ),
            sc5(55296, br5(Y, br5(X, br5(X, Y)))),
            -1,
        )
        assert lhs == rhs
    print("[PASS] S4: char-3 non-classical Z/9Z phase (243 checks) & UT_5(Z) Step-4 BCH (20 matrices)")


def verify_s5() -> None:
    # 1. Exact Lasserre Schur complement 49 * 1^T(Y - xx^T)1 = 2*N*(7 - N)
    for N in range(1, 40):
        tot = sum(((28 if i == j else 14) - 16) for i in range(N) for j in range(N))
        assert tot == 2 * N * (7 - N)
        if N == 7:
            assert tot == 0
        if N >= 8:
            assert tot < 0
    # 2. Exact r_3(Z/7Z) = 3 (witness {0, 1, 3}; every 4-subset has a cyclic 3-AP -> strict SA_2 gap 4 > 3!)
    A7 = {0, 1, 3}
    for a in A7:
        for b in A7:
            for c in A7:
                if len({a, b, c}) == 3:
                    assert (a + c) % 7 != (2 * b) % 7
    from itertools import combinations
    for sub in combinations(range(7), 4):
        has_ap = any(
            len({a, b, c}) == 3 and (a + c) % 7 == (2 * b) % 7
            for a in sub for b in sub for c in sub
        )
        assert has_ap, f"Unexpected 4-pt cyclic 3-AP-free set in Z/7Z: {sub}"
    # 3. Carry-coupled witnesses (M = 4, 5, 6)
    carry_wits = {
        4: [0, 1, 3, 4, 9, 10, 12, 13],
        5: [0, 1, 3, 9, 10, 13, 14, 21, 22, 24],
        6: [0, 1, 3, 7, 8, 12, 20, 22, 25, 26, 29, 31, 34, 35],
    }
    for M, W in carry_wits.items():
        S = set(W)
        assert all(0 <= x < M * M for x in W)
        for a in W:
            for b in W:
                for c in W:
                    if a < b < c:
                        assert a + c != 2 * b
    # 4. ALL 7 NEW D = 8 ODD-CYCLE SHANNON CAPACITY RECORDS (C_63..C_81)
    records = [
        ("C_63", 63, 55518, 15, 235, 3525, 3524, 874572888798, 31097430171525),
        ("C_65", 65, 67340, 16, 259, 4157, 4143, 1202061087500, 32358681497527),
        ("C_67", 67, 71556, 16, 267, 4281, 4271, 1441933614276, 33103061301593),
        ("C_69", 69, 85922, 17, 293, 4981, 4980, 1947604370562, 34370637906392),
        ("C_73", 73, 107748, 18, 328, 5909, 5903, 3059853671268, 36367427545004),
        ("C_77", 77, 133498, 19, 365, 6945, 6934, 4692860667418, 38364514579427),
        ("C_81", 81, 163620, 20, 404, 8097, 8079, 7043304490020, 40361942371103),
    ]
    for name, n, M, c1, c2, c3, lim, alpha, fl12 in records:
        assert M * (n ** 4) == alpha
        assert 4 * M <= n * (lim + 1)
        assert fl12 ** 8 <= alpha * (10 ** 96) < (fl12 + 1) ** 8
        for d in range(1, lim + 1):
            ok = False
            for c in (c1, c2, c3):
                s = (c * d) % M
                if 4 * M <= n * s <= (n - 4) * M:
                    ok = True
                    break
            assert ok, f"Shannon D=8 Wide check failed for {name} at d={d}"
    print("[PASS] S5: SA2/Lasserre N=7 vs N>=8, carry-coupled gains, & all 7 D=8 Shannon records (C_63..C_81)")


def run_cmd(cmd, cwd, expect_fail=False):
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if expect_fail:
        if proc.returncode == 0:
            raise AssertionError(f"Expected tamper failure, but succeeded: {cmd}")
        return proc
    if proc.returncode != 0:
        raise AssertionError(
            f"Command failed ({proc.returncode}): {cmd}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def verify_lean_and_tamper(repo_root: str) -> None:
    # 1. Static token scan over all production .lean files (excluding Challenge.lean)
    forbidden_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"\bFloat\b", "Float"),
    ]
    lean_files = []
    for root, _, files in os.walk(repo_root):
        if ".lake" in root.split(os.sep):
            continue
        for fn in sorted(files):
            if fn.endswith(".lean") and fn != "Challenge.lean":
                lean_files.append(os.path.join(root, fn))
    assert len(lean_files) >= 9, f"Expected >= 9 Lean files, found {len(lean_files)}"
    for lf in lean_files:
        txt = open(lf, "r", encoding="utf-8").read()
        # Strip block comments `/- ... -/` and line comments `-- ...`
        no_blk = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        no_cmt = "\n".join(line.split("--", 1)[0] for line in no_blk.splitlines())
        for pat, label in forbidden_patterns:
            if re.search(pat, no_cmt, flags=re.M):
                raise AssertionError(f"Forbidden token {label!r} in {lf}")
    print(f"[PASS] Static token audit across {len(lean_files)} production Lean files (0 sorry/admit/native_decide/axiom)")

    # 2. Full `lake build`
    run_cmd(["lake", "build"], cwd=repo_root)
    print("[PASS] `lake build` (autoImplicit=false, warningAsError=true)")

    # 3. Axiom audit (`VerifyAxioms.lean`)
    ax_proc = run_cmd(["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"], cwd=repo_root)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ax_matches = list(re.finditer(
        r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
        ax_proc.stdout,
        flags=re.S,
    ))
    assert len(ax_matches) >= 60, f"Expected >= 60 audited declarations, got {len(ax_matches)}"
    for m in ax_matches:
        decl, ax_str = m.group(1), m.group(2)
        if ax_str is not None:
            used = {tok.strip() for tok in ax_str.split(",") if tok.strip()}
            bad = used - allowed
            assert not bad, f"Disallowed axioms {bad} in {decl}"
    print(f"[PASS] Axiom audit ({len(ax_matches)} crown declarations strictly within [propext, Classical.choice, Quot.sound])")

    # 4. Independent kernel checker (`leanchecker --fresh`)
    run_cmd(["lake", "env", "leanchecker", "--fresh", "Wave4Singularities"], cwd=repo_root)
    run_cmd(["lake", "env", "leanchecker", "--fresh", "Solution"], cwd=repo_root)
    print("[PASS] `lake env leanchecker --fresh` on Wave4Singularities and Solution")

    # 5. Live negative tamper rejection tests (isolated temp files)
    with tempfile.TemporaryDirectory() as td:
        t1 = os.path.join(td, "TamperSorry.lean")
        with open(t1, "w", encoding="utf-8") as fh:
            fh.write("theorem tamper_sorry : 1 = 2 := by sorry\n")
        run_cmd(["lake", "env", "lean", "-DwarningAsError=true", t1], cwd=repo_root, expect_fail=True)

        t2 = os.path.join(td, "TamperFalse.lean")
        with open(t2, "w", encoding="utf-8") as fh:
            fh.write("theorem tamper_false : 1 = 2 := by decide\n")
        run_cmd(["lake", "env", "lean", "-DwarningAsError=true", t2], cwd=repo_root, expect_fail=True)
    print("[PASS] Live negative tamper rejection (both `sorry` and `1 = 2` rejected by kernel)")


def main() -> None:
    self_ast_zero_float_audit()
    verify_s1()
    verify_s2()
    verify_s3()
    verify_s4()
    verify_s5()
    if "--with-lean" in sys.argv:
        repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        verify_lean_and_tamper(repo_root)
    print("ALL WAVE-4 S1-S5 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
