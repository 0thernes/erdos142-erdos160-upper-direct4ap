#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the original eight targets and the separate rational-exponent corollary."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORIGINAL = (
    "quadSphere_4AP_free",
    "quadSphere_4AP_sharp_and_allows_3AP",
    "quadSphere_4x_pigeonhole_lower",
    "behrend_sphere_coloring_only_ABBA",
    "prime_product_erdos160_lifting",
    "erdos160_all_N_explicit_sub_3_5",
    "cubic_norm_kills_ABBA_all_prime",
    "erdos160_two_sided_sandwich",
)
SUPPLEMENT = (
    "erdos160_rational_envelope",
    "erdos160_29_49_constants",
    "erdos160_all_N_29_49",
)
REPORT = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
)


def check_report(output: str, expected: set[str]) -> None:
    """Fail on malformed lines, duplicate declarations and unexpected dependencies."""
    seen = set()
    # Lean wraps long axiom lists over several lines.
    for line in re.sub(r",\s*\n\s*", ", ", output.strip()).splitlines():
        match = REPORT.fullmatch(line.strip())
        if not match:
            raise ValueError(f"Unexpected Lean output: {line!r}")
        name, axioms = match.groups()
        if name in seen:
            raise ValueError(f"Duplicate report for {name}")
        seen.add(name)
        if axioms is not None:
            forbidden = {item.strip() for item in axioms.split(",")} - ALLOWED
            if forbidden:
                raise ValueError(f"{name}: unexpected axioms {sorted(forbidden)}")
    if seen != expected:
        raise ValueError(f"Declaration mismatch: {sorted(seen ^ expected)}")


def main() -> None:
    subprocess.run(
        ["lake", "build", "Erdos160Direct4AP", "Solution", "VerifyAxioms",
         "Erdos160Direct4AP.StrictPower"],
        cwd=ROOT, check=True,
    )
    for source, prefix, names in (
        ("VerifyAxioms.lean", "Erdos160Direct4AP.Palomar.", ORIGINAL),
        ("StrictCheck.lean", "Erdos160Direct4AP.", SUPPLEMENT),
    ):
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", source],
            cwd=ROOT, check=True, stdout=subprocess.PIPE, encoding="utf-8",
        )
        print(run.stdout, end="")
        check_report(run.stdout, {prefix + name for name in names})
        print(f"{source}: {len(names)} declarations within the axiom allowlist")


if __name__ == "__main__":
    main()
