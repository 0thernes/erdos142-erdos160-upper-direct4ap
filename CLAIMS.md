# Claims Ledger (Build Standard B04)

| ID | Claim | Verification Method | Evidence | Status |
|---|---|---|---|---|
| C1 | Quadruple-Sphere Shell `{R, R+1, R+2, R+3}` in base `2b-1` is 4-AP-free for all `b >= 2, d, R` | 5 Lean 4 kernels + Python oracle (6 grids) | `Erdos160Direct4AP.Palomar.quadSphere_4AP_free` | VERIFIED |
| C2 | Width 4 is sharp: allows 3-AP `(2,8,14)`, width 5 contains 4-AP `(3,9,15,21)` | 5 Lean 4 kernels + Python oracle + negative tamper test | `Erdos160Direct4AP.Palomar.quadSphere_4AP_sharp_and_allows_3AP` | VERIFIED |
| C3 | Exact 4x Behrend pigeonhole density `4*b^d <= (d*(b-1)^2 + 4)*|S|` for all `b >= 2, d >= 1` | 5 Lean 4 kernels + Python oracle | `Erdos160Direct4AP.Palomar.quadSphere_4x_pigeonhole_lower` | VERIFIED |
| C4 | Squared-norm coloring kills all 6 non-`ABBA` 2-colored 4-AP patterns | 5 Lean 4 kernels | `Erdos160Direct4AP.Palomar.behrend_sphere_coloring_only_ABBA` | VERIFIED |
| C5 | Base-`p` product lifting `h_160(p^m) <= C^m` for all `p >= 2, C >= 1, m` | 5 Lean 4 kernels + Python oracle | `Erdos160Direct4AP.Palomar.prime_product_erdos160_lifting` | VERIFIED |
| C6 | Explicit deterministic `k^5 <= 59049 * N^3` for all `N >= 1` (`Z/41Z`, `Z/31Z`, `Z/19Z`) | 5 Lean 4 kernels + Python oracle | `Erdos160Direct4AP.Palomar.erdos160_all_N_explicit_sub_3_5` | VERIFIED |
| C7 | Monic cubics kill `ABBA` mod `p` for all primes `p >= 5`; `(Q, P)` gives `>= 3` colors | 5 Lean 4 kernels + Python oracle (`p = 5..23`) | `Erdos160Direct4AP.Palomar.cubic_norm_kills_ABBA_all_prime` | VERIFIED |
| C8 | Prefix-`2/3` Roth lower reduction + exact `h_160(12) = 3, h_160(13) = 4` | 5 Lean 4 kernels + Python exhaustive oracle | `Erdos160Direct4AP.Palomar.erdos160_two_sided_sandwich` | VERIFIED |
| C9 | Asymptotic growth of `h_160(N)` & Erdős Problem #142 `r_k(N)` | N/A | Explicitly marked OPEN | OPEN |
