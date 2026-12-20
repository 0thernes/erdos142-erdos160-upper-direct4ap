/-
SPDX-License-Identifier: Apache-2.0
A rational-exponent corollary of the product coloring from
0thernes/erdos142-erdos160-upper-direct4ap, commit
1330c4c7952cf0501808457492aa514f5d0b4e10.
This concerns the deterministic construction for Erdős #160.
-/
module

public import Erdos160Direct4AP.Erdos160Upper

@[expose] public section
namespace Erdos160Direct4AP

private theorem bracket41 (N : Nat) (hN : 1 ≤ N) :
    ∃ m : Nat, 41 ^ m ≤ N ∧ N ≤ 41 ^ (m + 1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by decide, by decide⟩
    obtain ⟨m, hlo, hhi⟩ := ih (by omega)
    by_cases h : n + 1 ≤ 41 ^ (m + 1)
    · exact ⟨m, by omega, h⟩
    · refine ⟨m + 1, by omega, ?_⟩
      rw [Nat.pow_succ 41 (m + 1)]
      omega

/-- Transfer a power comparison for 9 and 41 to every positive interval
length. The extra factor 9 in the color bound pays for rounding the length
up to a power of 41. -/
theorem erdos160_rational_envelope (a b : Nat) (comparison : 9 ^ b ≤ 41 ^ a)
    (N : Nat) (hN : 1 ≤ N) :
    ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ b ≤ 9 ^ b * N ^ a := by
  obtain ⟨m, hlo, hhi⟩ := bracket41 N hN
  have tower := erdos160_all_N_explicit_sub_3_5.2.1 (m + 1)
  refine ⟨9 ^ (m + 1), prodCol 41 9 col41_9 (m + 1), ?_, ?_⟩
  · exact ⟨fun x hx hxN => tower.1 x hx (Nat.le_trans hxN hhi),
      fun u d hd hu hend => tower.2 u d hd hu (Nat.le_trans hend hhi)⟩
  · calc
      (9 ^ (m + 1)) ^ b = 9 ^ b * (9 ^ b) ^ m := by
        rw [← Nat.pow_mul, Nat.mul_comm (m + 1) b, Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      _ ≤ 9 ^ b * (41 ^ a) ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left comparison m)
      _ = 9 ^ b * (41 ^ m) ^ a := by
        rw [← Nat.pow_mul, Nat.mul_comm a m, Nat.pow_mul]
      _ ≤ 9 ^ b * N ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo a)

/-- Exact integer comparisons for the exponent 29/49, strictly below 3/5. -/
theorem erdos160_29_49_constants : (9 : Nat) ^ 49 < 41 ^ 29 ∧ 29 * 5 < 3 * 49 := by
  decide

/-- An all-length deterministic coloring with a strict sub-3/5 exponent. -/
theorem erdos160_all_N_29_49 (N : Nat) (hN : 1 ≤ N) :
    ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ 49 ≤ 9 ^ 49 * N ^ 29 :=
  erdos160_rational_envelope 29 49 (Nat.le_of_lt erdos160_29_49_constants.1) N hN

end Erdos160Direct4AP
