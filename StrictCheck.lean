/-
SPDX-License-Identifier: Apache-2.0
Statement and dependency checks outside the original Palomar interface.
-/
import Erdos160Direct4AP.StrictPower

open Erdos160Direct4AP

example (a b : Nat) (comparison : 9 ^ b ≤ 41 ^ a) (N : Nat) (hN : 1 ≤ N) :
    ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ b ≤ 9 ^ b * N ^ a :=
  erdos160_rational_envelope a b comparison N hN

example : (9 : Nat) ^ 49 < 41 ^ 29 ∧ 29 * 5 < 3 * 49 :=
  erdos160_29_49_constants

example : (41 : Nat) ^ 28 < 9 ^ 49 := by decide

example (N : Nat) (hN : 1 ≤ N) :
    ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ 49 ≤ 9 ^ 49 * N ^ 29 :=
  erdos160_all_N_29_49 N hN

#print axioms Erdos160Direct4AP.erdos160_rational_envelope
#print axioms Erdos160Direct4AP.erdos160_29_49_constants
#print axioms Erdos160Direct4AP.erdos160_all_N_29_49
