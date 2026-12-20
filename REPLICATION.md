# Replay from a clean checkout

Record `git rev-parse HEAD` and `git status --short`. Use Python 3.10 or newer with assertions enabled, and elan with [Lean 4.35.0](lean-toolchain). No Mathlib or third-party Python packages are required. Use `python` in place of `python3` where appropriate.

```sh
sha256sum -c CHECKSUMS.sha256
python3 scripts/test_replay_strict.py
python3 scripts/replay_strict.py
python3 scripts/oracle_verify.py
```

The checksum file covers tracked files other than itself. Verify it before rebuilding PDFs. Checksums check content against this checkout. Authenticate the Git revision separately if provenance matters.

## Lean

The replay script runs the equivalent of

```sh
lake build Erdos160Direct4AP Solution VerifyAxioms Erdos160Direct4AP.StrictPower
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env lean -DwarningAsError=true StrictCheck.lean
```

It checks exactly eight original and three supplemental axiom reports, including multiline output. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. [StrictCheck.lean](StrictCheck.lean) also checks the three full supplemental statement types and the reverse comparison $41^{28}<9^{49}$. The Python regression tests include missing, duplicate, truncated, unexpected and disallowed reports.

## Finite checks

The oracle enumerates six shell grids, the sharpness examples, the modular colorings and all positive-step 4-APs up to $p^2$ for $p=19,31,41$. It checks the exponent comparisons by integer arithmetic, samples the algebraic result at primes through 23 and exhausts the three-color search at length 13. Its JSON output goes to `.lake/replay/oracle_report.json`. The reported decimal exponents are illustrative only.

## Optional checks of the original solution

```sh
python3 scripts/verify_six_kernels.py
```

The historical script name is retained. It discovers tools under the selected Lean toolchain's `bin` directory. Missing programs are reported and skipped. Inspect the summary and `.lake/replay/six_kernel_report.json` for the programs actually executed and their outcomes. A known incompatible header can make `lean4lean` fail while the script continues. The original [archived reports](audit_artifacts/) are preserved. This command can create a large export under `.lake/replay/`.

## Papers

In a separate working copy, run

```sh
cd paper
tectonic --untrusted StrictPower.tex
tectonic --untrusted main.tex
```

Check rendered formulas and references. PDF hashes can change with the TeX bundle, fonts and timestamps. The [new supplement](paper/StrictPower.pdf) and [original paper](paper/main.pdf) have distinct scopes.
