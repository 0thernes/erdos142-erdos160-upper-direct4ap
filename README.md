# Erdős #160 colorings and direct 4-AP-free sets

[Alexander Stephen Donahue](https://orcid.org/0009-0006-8168-9648) · Lean 4.35.0 without Mathlib · [Apache-2.0](LICENSE) · AI-assisted research, unrefereed

For a positive integer $N$, let $h_{160}(N)$ be the fewest colors on $[1,N]$ such that every four-term arithmetic progression with positive step receives at least three colors.

**The supplemental bound is $h_{160}(N) \le 9N^{29/49}$ for every $N\ge 1$.** [Read the one-page proof](paper/StrictPower.pdf) or inspect the [Lean theorem](Erdos160Direct4AP/StrictPower.lean) and [LaTeX source](paper/StrictPower.tex).

| Result | What Lean checks |
|---|---|
| Original target 6 | A coloring with $k^5 \le 59049N^3$ and explicit product colorings with $9^m$ colors at lengths $41^m$. The first inequality alone gives exponent $3/5$. |
| Supplemental corollary | A coloring with $k^{49} \le 9^{49}N^{29}$. The exponent drops by $2/245$ since $9^{49}<41^{29}$ and $29/49<3/5$. |

Restrict the coloring at the next power of 41 to the desired interval. This keeps every progression constraint and costs a factor of at most 9 in the bound. The improvement concerns the explicit exponent extracted from this construction. It establishes neither a global best bound nor the growth rate of $h_{160}$.

## Direct construction

In a base-$(2b-1)$ digit box with digits below $b$, four consecutive squared norms give a 4-AP-free set. One such set contains the 3-AP $(2,8,14)$. A width-five example contains the 4-AP $(3,9,15,21)$. See the [exact size guarantee](CLAIMS.md) and [original manuscript](paper/main.pdf). These results do not resolve Erdős #142.

## Replay

With the [pinned toolchain](lean-toolchain) and Python 3.10 or newer, run

```sh
python3 scripts/replay_strict.py
python3 scripts/test_replay_strict.py
python3 scripts/oracle_verify.py
```

The first command builds the proofs and checks axiom dependencies for the eight [original solution declarations](Solution.lean) and three supplemental declarations. Only the original eight appear in the [Palomar comparator](comparator.json). The [challenge](Challenge.lean) has intentional statement placeholders. The supplement is imported separately by [StrictCheck.lean](StrictCheck.lean). Historical [checker output](audit_artifacts/six_kernel_report.json) concerns the original solution and records a failed `lean4lean` invocation. See [replication](REPLICATION.md), [statement fidelity](STATEMENT_FIDELITY.md) and [limitations](LIMITATIONS.md).

## Citation

Cite the Git revision used for the supplement. The prior [Zenodo identifier](https://doi.org/10.5281/zenodo.25266997) and recorded [Software Heritage snapshot](https://archive.softwareheritage.org/swh:1:snp:654825066f6ce694e6e90bc8c6394021401ea6f4/) predate this addition. Neither is evidence that the supplement has been archived or reviewed.
