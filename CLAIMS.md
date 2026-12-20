# Statements and evidence

The first eight rows refer to [Solution.lean](Solution.lean), namespace `Erdos160Direct4AP.Palomar`. Each row summarizes a statement. Refer to the Lean source for the quantifiers and all hypotheses.

| Target | Conclusion and domain |
|---|---|
| 1. `quadSphere_4AP_free` | For natural $b\ge2$, $d,R\ge0$, the width-four squared-norm shell in the base-$(2b-1)$ digit box is 4-AP-free. |
| 2. `quadSphere_4AP_sharp_and_allows_3AP` | For $b=4,d=2$, width four starting at 1 includes $(2,8,14)$. Width five starting at 5 includes $(3,9,15,21)$. |
| 3. `quadSphere_4x_pigeonhole_lower` | For $b\ge2,d\ge1$ some width-four shell $S$ satisfies $4b^d\le(d(b-1)^2+4)\,\#S$. |
| 4. `behrend_sphere_coloring_only_ABBA` | If a positive-step 4-AP in the box has at most two squared norms, the outer pair has equal, strictly larger norm than the equal inner pair. |
| 5. `prime_product_erdos160_lifting` | Given a valid modular coloring for $p\ge2$, $C\ge1$, its product is valid with $C^m$ colors on $[1,p^m]$. Primality is unnecessary here. |
| 6. `erdos160_all_N_explicit_sub_3_5` | For all $N\ge1$ there is a valid coloring with $k^5\le59049N^3$. The statement also gives three product families with $(p,C)=(41,9),(31,8),(19,7)$. |
| 7. `cubic_norm_kills_ABBA_all_prime` | For primes $p\ge5$ a monic cubic modulo $p$ cannot realize both ABBA equalities on $0,1,2,3$. Pairing with a monic quadratic gives at least three distinct pairs there. |
| 8. `erdos160_two_sided_sandwich` | Includes the $3/5$ estimate, a 3-AP-free set of size at least $M/k$ for $M=2\lfloor N/3\rfloor$ and valid $k>0$, and the finite witnesses and exclusion in [statement fidelity](STATEMENT_FIDELITY.md). |

## Supplemental declarations

[StrictPower.lean](Erdos160Direct4AP/StrictPower.lean) uses the base-41 family of target 6 through the underlying proof in `Erdos160Direct4AP`.

* `erdos160_rational_envelope` gives $k^b\le9^bN^a$ for some valid coloring whenever $a,b$ are natural numbers, $9^b\le41^a$ and $N\ge1$. Only $b>0$ gives an exponent by taking roots.
* `erdos160_29_49_constants` proves $9^{49}<41^{29}$ and $29\cdot5<3\cdot49$.
* `erdos160_all_N_29_49` specializes the first statement to $a=29,b=49$. The [supplement](paper/StrictPower.pdf) takes the positive root in ordinary mathematical prose.

[Replay instructions](REPLICATION.md) separate Lean checks, finite Python tests and historical third-party runs.
