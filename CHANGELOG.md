# Changelog

## [1.0.0] - 2026-12-15

- Initial release of the zero-Mathlib Lean 4.35.0 formalization of:
  1. The Sharp Quadruple-Sphere Shell direct 4-AP-free construction allowing 3-APs (`{R, R+1, R+2, R+3}` in base `2b - 1`, exact width-4 sharpness, 3-AP witness `(2, 8, 14)`, width-5 4-AP counterexample `(3, 9, 15, 21)`, exact 4x Behrend density pigeonhole lower bound, and squared-norm `ABBA` rigidity).
  2. Deterministic Erdős Problem #160 upper and two-sided bounds: universal base-`p` product lifting `h_160(p^m) <= C^m`, explicit deterministic sub-`3/5` upper bound `k^5 <= 59049 * N^3` for ALL `N >= 1` via kernel-verified `Z/41Z` 9-coloring (`log 9 / log 41 ~ 0.591674 < 3/5 < 2/3`), All-Prime Cubic-Norm `ABBA` Obstruction (`p >= 5`), unconditional prefix-`2/3` Roth lower reduction, and exact finite transition `h_160(12) = 3, h_160(13) = 4`.
- Verified all 8 Palomar targets across five independent Lean 4.35.0 kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) and a 6-check exact Python oracle.
- Published 5-page AMS-LaTeX preprint (`paper/main.pdf`) and arXiv bundle (`paper/arxiv_submission.tar.gz`).
