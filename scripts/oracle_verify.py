#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Independent Exact Python Oracle Verification for Pillar 6 (`06_Erdos160_Upper_and_Direct4AP`).
Finite witness and grid checks in Python. Lean handles the universal statements.
"""

import json
import math
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / ".lake" / "replay" / "oracle_report.json"

COL41_9 = [7, 0, 5, 4, 4, 8, 7, 5, 1, 2, 6, 1, 6, 0, 7, 0, 3, 3, 2, 1, 3,
           6, 6, 2, 7, 1, 1, 5, 8, 3, 8, 2, 3, 3, 0, 8, 8, 4, 2, 4, 5]
COL31_8 = [7, 6, 4, 6, 7, 5, 2, 0, 2, 1, 0, 2, 1, 5, 3, 5, 4, 0, 3, 6, 2, 7, 4, 5, 1, 3, 0, 4, 1, 3, 7]
COL19_7 = [0, 0, 1, 2, 0, 0, 3, 1, 1, 2, 4, 2, 5, 3, 5, 6, 3, 4, 6]
WIT12_3 = [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2]
WIT13_4 = [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2, 3]


def digits(B, d, n):
    out = []
    for _ in range(d):
        out.append(n % B)
        n //= B
    return out


def shell_set(b, d, R, w):
    B = 2 * b - 1
    S = []
    for n in range(B ** d):
        ds = digits(B, d, n)
        if all(x < b for x in ds):
            q = sum(x * x for x in ds)
            if R <= q < R + w:
                S.append(n)
    return S


def has_4ap(S):
    st = set(S)
    for i, a in enumerate(S):
        for j in range(i + 1, len(S)):
            D = S[j] - a
            if (a + 2 * D) in st and (a + 3 * D) in st:
                return (a, a + D, a + 2 * D, a + 3 * D)
    return None


def main():
    if not __debug__:
        raise RuntimeError("Oracle requires enabled assertions. Remove -O and PYTHONOPTIMIZE.")
    report = {}

    # Check 1: Quadruple-Sphere Shell 4-AP-freeness + four-layer pigeonhole bound across grids
    shell_checks = []
    for (b, d) in [(2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (5, 2)]:
        M = d * (b - 1) ** 2
        best_sz = 0
        for R in range(M + 1):
            S = shell_set(b, d, R, 4)
            assert has_4ap(S) is None, f"Unexpected 4-AP in quadSphere({b},{d},{R})"
            if len(S) > best_sz:
                best_sz = len(S)
        assert 4 * (b ** d) <= (M + 4) * best_sz
        shell_checks.append({"b": b, "d": d, "N": (2 * b - 1) ** d, "best_quad_size": best_sz,
                             "ratio_vs_four_layer_bound": round((M + 4) * best_sz / (4 * b ** d), 4)})
    report["check1_quad_sphere_grid"] = {"status": "PASS", "grids": shell_checks}

    # Check 2: Sharpness (width 4 allows 3-AP (2,8,14), width 5 fails at (3,9,15,21))
    s4 = set(shell_set(4, 2, 1, 4))
    assert {2, 8, 14}.issubset(s4) and has_4ap(sorted(s4)) is None
    s5 = shell_set(4, 2, 5, 5)
    ap5 = has_4ap(s5)
    assert ap5 is not None and {3, 9, 15, 21}.issubset(set(s5))
    report["check2_sharpness_and_3ap"] = {"status": "PASS", "3ap_witness": [2, 8, 14], "width5_4ap": list(ap5)}

    # Check 3: Modular 4-AP 3-colorings (Z/19Z C=7, Z/31Z C=8, Z/41Z C=9)
    mod_res = []
    for (p, C, col) in [(19, 7, COL19_7), (31, 8, COL31_8), (41, 9, COL41_9)]:
        assert len(col) == p and all(0 <= c < C for c in col)
        for a in range(p):
            for d in range(1, p):
                vals = {col[(a + j * d) % p] for j in range(4)}
                assert len(vals) >= 3, f"Modular violation at p={p}, a={a}, d={d}"
        mod_res.append({"p": p, "C": C, "exponent": round(math.log(C) / math.log(p), 6)})
    assert 9 ** 5 < 41 ** 3 and 7 ** 3 < 19 ** 2
    assert 41 ** 28 < 9 ** 49 < 41 ** 29 and 29 * 5 < 3 * 49
    report["check3_modular_colorings"] = {"status": "PASS", "witnesses": mod_res}

    # Check 4: Product-lifting spot check on [1, p^2] for the three listed bases
    for (p, C, col) in [(19, 7, COL19_7), (31, 8, COL31_8), (41, 9, COL41_9)]:
        N = p * p
        lifted = [col[n % p] + C * col[(n // p) % p] for n in range(N + 1)]
        for a in range(1, N + 1):
            for d in range(1, (N - a) // 3 + 1):
                assert len({lifted[a + j * d] for j in range(4)}) >= 3
    report["check4_product_lifting_exact"] = {"status": "PASS", "checked_bases": [19, 31, 41]}

    # Check 5: Algebraic cubic-norm ABBA obstruction + (Q, P) 3-coloring for all primes 5 <= p <= 23
    primes = [5, 7, 11, 13, 17, 19, 23]
    for p in primes:
        for A in range(p):
            for B in range(p):
                P = [(j ** 3 + A * j * j + B * j) % p for j in range(4)]
                assert not (P[0] == P[3] and P[1] == P[2]), f"Cubic ABBA failed at p={p}"
                for u in range(p):
                    Q = [(j * j + u * j) % p for j in range(4)]
                    assert len({(Q[j], P[j]) for j in range(4)}) >= 3
    report["check5_cubic_norm_all_primes"] = {"status": "PASS", "exhaustive_primes": primes}

    # Check 6: Exact finite transition h_160(12) = 3 and h_160(13) = 4
    def valid_finite(arr):
        N = len(arr)
        for a in range(N):
            for d in range(1, (N - 1 - a) // 3 + 1):
                if len({arr[a + j * d] for j in range(4)}) < 3:
                    return False
        return True

    assert valid_finite(WIT12_3) and max(WIT12_3) < 3
    assert valid_finite(WIT13_4) and max(WIT13_4) < 4
    # Exhaustive DFS proving zero 3-colorings of [1, 13]
    solutions13 = 0
    arr = [0] * 13
    def dfs(pos):
        nonlocal solutions13
        if pos == 13:
            solutions13 += 1
            return
        for c in range(3):
            arr[pos] = c
            ok = True
            for d in range(1, pos // 3 + 1):
                if len({arr[pos - 3 * d], arr[pos - 2 * d], arr[pos - d], c}) < 3:
                    ok = False
                    break
            if ok:
                dfs(pos + 1)
    dfs(0)
    assert solutions13 == 0
    report["check6_exact_transition_12_13"] = {"status": "PASS", "h160_12": 3, "h160_13": 4, "valid_3col_13": 0}

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    print("\nSix finite checks passed.")


if __name__ == "__main__":
    main()
