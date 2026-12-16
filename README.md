# Sharp Quadruple-Sphere Direct 4-AP-Free Sets & Explicit Deterministic Sub-3/5 Erdős #160 Bounds in Zero-Mathlib Lean 4

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes/erdos142-erdos160-upper-direct4ap](https://github.com/0thernes/erdos142-erdos160-upper-direct4ap) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.0` (2026-12-15) · **DOI:** [`10.5281/zenodo.25266997`](https://doi.org/10.5281/zenodo.25266997) · **SWHID:** `swh:1:snp:654825066f6ce694e6e90bc8c6394021401ea6f4` · **Status:** *Not peer reviewed* · **License:** **Apache-2.0** (`LICENSE`)

## One-Line Purpose

Zero-Mathlib Lean 4.35.0 formalization of the Sharp Quadruple-Sphere direct 4-AP-free shell (genuinely allowing 3-APs, achieving 4x Behrend pigeonhole density with sharp width 4) and an explicit deterministic sub-`3/5` upper bound (`k^5 <= 59049 * N^3`), all-prime cubic-norm `ABBA` obstruction, and exact transition `h_160(12) = 3, h_160(13) = 4` for Erdős Problem #160.

## Selected Palomar Targets (`comparator.json`, 8 declarations)

All eight theorem **proofs** in `Solution.lean` (and supporting modules in `Erdos160Direct4AP/`) contain zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and axioms strictly `<= [propext, Classical.choice, Quot.sound]`. Palomar's `comparator` checks those `Solution.lean` proofs against the zero-import statement signatures in `Challenge.lean`, which intentionally contain `sorry` placeholders:

1. `Erdos160Direct4AP.Palomar.quadSphere_4AP_free` — Any 4 consecutive squared-norm spheres `{R, R+1, R+2, R+3}` in `{0, ..., b-1}^d` (base `2b-1`) are strictly 4-AP-free.
2. `Erdos160Direct4AP.Palomar.quadSphere_4AP_sharp_and_allows_3AP` — Exact sharpness of width 4: width 4 allows nontrivial 3-AP `(2, 8, 14)`, while width 5 (`{5..9}`) contains 4-AP `(3, 9, 15, 21)`.
3. `Erdos160Direct4AP.Palomar.quadSphere_4x_pigeonhole_lower` — Exact 4x Behrend density pigeonhole lower bound `4 * b^d <= (d * (b-1)^2 + 4) * |S|` for all `b >= 2, d >= 1`.
4. `Erdos160Direct4AP.Palomar.behrend_sphere_coloring_only_ABBA` — Squared-norm coloring kills all 6 non-`ABBA` 2-colored 4-AP patterns (`Q0 = Q3 > Q1 = Q2` only).
5. `Erdos160Direct4AP.Palomar.prime_product_erdos160_lifting` — Universal base-`p` product lifting `h_160(p^m) <= C^m`.
6. `Erdos160Direct4AP.Palomar.erdos160_all_N_explicit_sub_3_5` — Explicit deterministic coloring of `[1, N]` for ALL `N >= 1` with `k^5 <= 59049 * N^3` (`log 9 / log 41 ~ 0.591674 < 3/5 < 2/3`), plus verified `Z/41Z`, `Z/31Z`, `Z/19Z` towers.
7. `Erdos160Direct4AP.Palomar.cubic_norm_kills_ABBA_all_prime` — For all primes `p >= 5`, monic cubics kill `ABBA` mod `p` and `(Q, P)` guarantees `>= 3` colors on `{0, 1, 2, 3}` (`[propext, Quot.sound]`).
8. `Erdos160Direct4AP.Palomar.erdos160_two_sided_sandwich` — Combines sub-`3/5` upper bound, prefix-`2/3` Roth lower reduction, and pure-kernel exact transition `h_160(12) = 3, h_160(13) = 4`.

## Quickstart (Clean Clone)

```bash
lake build Erdos160Direct4AP Solution VerifyAxioms
lake env lean VerifyAxioms.lean
python3 scripts/oracle_verify.py
```

## Local Multi-Checker Verification Summary (`Solution.lean`)

Every command below ran locally on `Solution.lean` (or its kernel `.export` file), distinguishing Lean's C++ kernel (`lean` / `leanchecker` / `leanchecker-paranoid`), the Rocq-extracted checker (`con-leche --verified`), and two distinct Rust kernel implementations (`con-ron --verified`, `nanoda_bin`):

| Checker / Check | Scope Checked | Implementation | Result | Time |
|---|---|---|---|---|
| Lean 4.35.0 (`lake build`, 9 jobs) | Full package | Lean C++ kernel | PASS | 0.25s |
| `leanchecker --fresh Solution` | Compiled `Solution.olean` | Lean C++ kernel (fresh env) | PASS | 42.75s |
| `leanchecker-paranoid --fresh Solution` | Compiled `Solution.olean` | Lean C++ kernel (paranoid) | PASS | 51.64s |
| `con-leche --verified` (58,233 decls) | `Solution` kernel export | Rocq-extracted checker | PASS | 10.21s |
| `con-ron --verified` (58,233 decls) | `Solution` kernel export | Rust checker (`con-ron`) | PASS | 8.15s |
| `nanoda_bin` (59,662 decls) | `Solution` kernel export | Rust checker (`nanoda`) | PASS | 42.35s |
| `lean4lean --fresh` | Compiled `Solution.olean` | Lean-in-Lean checker | N/A (incompatible header on 4.35.0 `module` `.olean`) | 0.51s |
| Challenge/Solution Exact Signature Match | `Challenge.lean` vs `Solution.lean` | Type-signature check | 8/8 PASS | 0.00s |
| Live Negative Tamper Test (width-5 4-AP-free) | Mutated `Solution` | Lean kernel rejection | REJECTED (PASS) | 0.00s |
| `python3 scripts/oracle_verify.py` | 6 finite/algebraic checks | Python 3 exact integers | 6/6 PASS | <1.0s |

## Honest Boundary Notice

- **Deterministic Polynomial vs. Subpolynomial External Upper Bounds:** Our `k^5 <= 59049 * N^3` bound is an explicit-constant deterministic zero-Mathlib construction; stronger asymptotic probabilistic subpolynomial upper bounds exist externally (Shi–Dong `arXiv:2607.20752`; `555tery` Lean 4 + Mathlib Draft PR #1 `exp(C(log N)^(3/4)(loglog N)^(1/4))`).
- **Erdős Problems #142 and #160 (asymptotic growth of `h_160(N)`) remain OPEN.** See `CLAIMS.md`, `LIMITATIONS.md`, and `paper/main.pdf`.
