#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for Lean 4.35.0 axiom report validation."""

import unittest

from replay_strict import check_report


class ReplayTests(unittest.TestCase):
    def test_multiline_reports(self):
        check_report(
            "'one' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'two' does not depend on any axioms\n",
            {"one", "two"},
        )

    def test_invalid_reports(self):
        valid = "'one' depends on axioms: [propext]\n"
        for invalid in (
            "",
            valid + valid,
            valid.replace("one", "other"),
            valid.replace("propext", "propext, sorryAx"),
            valid.replace("propext", "custom"),
            valid + "warning: incomplete report\n",
            valid[:-2],
        ):
            with self.subTest(output=invalid), self.assertRaises(ValueError):
                check_report(invalid, {"one"})


if __name__ == "__main__":
    unittest.main()
