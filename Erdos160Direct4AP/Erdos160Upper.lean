/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 6 (`06_Erdos160_Upper_and_Direct4AP`):
Explicit Deterministic Upper Bounds, Algebraic Cubic-Norm ABBA Obstruction,
and Two-Sided Sandwich for Erdos Problem #160 (`h_160(N)`):
  - `prime_product_erdos160_lifting`: general base-`p` product lifting `h_160(p^m) ≤ C^m`.
  - `erdos160_all_N_explicit_sub_3_5`: unconditional deterministic coloring of `[1, N]` for ALL `N ≥ 1`
    using `k` colors with `k ^ 5 ≤ 59049 * N ^ 3` (`log 9 / log 41 ≈ 0.5917 < 3/5 < 2/3`),
    plus verified `Z/19Z` (`C = 7`) and `Z/31Z` (`C = 8`) witnesses.
  - `cubic_norm_kills_ABBA_all_prime`: for ALL primes `p ≥ 5`, every monic cubic kills `ABBA`
    and every `(monic quadratic, monic cubic)` pair gives ≥ 3 colors on `{0, 1, 2, 3}`.
  - `erdos160_two_sided_sandwich`: combines the explicit `N^(3/5)` upper bound, unconditional
    prefix-`2/3` Roth lower-bound reduction, and exact finite transition `h_160(12) = 3`, `h_160(13) = 4`.
-/
module

public import Erdos160Direct4AP.QuadSphere4AP

@[expose] public section

namespace Erdos160Direct4AP

/-- Pure elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Count of elements in `[1, N]` belonging to `A`. -/
def countIcc (N : Nat) (A : Nat → Bool) : Nat :=
  listSum (List.range N) (fun i => if A (i + 1) then 1 else 0)

/-- 3-AP-free subset of `[1, N]`. -/
def Is3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + 2 * d ≤ N → ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true)

/-- Four values take at least 3 distinct values (no pair `{u, v}` covers all four). -/
def AtLeast3Colors {α : Type} (c0 c1 c2 c3 : α) : Prop :=
  ¬ ∃ u v : α, (c0 = u ∨ c0 = v) ∧ (c1 = u ∨ c1 = v) ∧ (c2 = u ∨ c2 = v) ∧ (c3 = u ∨ c3 = v)

/-- Valid Erdos #160 `k`-coloring of `[1, N]`: uses colors `< k`, and every 4-AP in `[1, N]`
    receives at least 3 distinct colors. -/
def ValidErdos160 (N k : Nat) (c : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ N → c x < k) ∧
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + 3 * d ≤ N →
    AtLeast3Colors (c a) (c (a + d)) (c (a + 2 * d)) (c (a + 3 * d))

/-- Valid modular `C`-coloring of `ℤ/pℤ` giving every nontrivial 4-AP at least 3 distinct colors. -/
def Valid4AP3ColMod (p C : Nat) (χ : Nat → Nat) : Prop :=
  (∀ x < p, χ x < C) ∧
  ∀ a d : Nat, d % p ≠ 0 →
    AtLeast3Colors (χ (a % p)) (χ ((a + d) % p)) (χ ((a + 2 * d) % p)) (χ ((a + 3 * d) % p))

/-! ### Part 1: Universal Prime-Product Lifting Theorem (Target 5) -/

/-- Base-`p` digit product coloring lifting `χ : ℤ/pℤ → [0, C)` to `[1, p^m] → [0, C^m)`. -/
def prodCol (p C : Nat) (χ : Nat → Nat) (m n : Nat) : Nat :=
  listSum (List.range m) (fun i => χ ((n / p ^ i) % p) * C ^ i)

private theorem prodCol_lt {p C : Nat} {χ : Nat → Nat} (hp : 1 ≤ p) (hχ : ∀ x < p, χ x < C) :
    ∀ m n : Nat, prodCol p C χ m n < C ^ m := by
  intro m; induction m with
  | zero => intro n; simp [prodCol, listSum_nil]
  | succ k ih =>
    intro n; unfold prodCol; rw [listSum_range_succ]
    have hlt1 : prodCol p C χ k n < C ^ k := ih n
    have hlt2 : χ ((n / p ^ k) % p) < C := hχ _ (Nat.mod_lt _ (by omega))
    have h1 : χ ((n / p ^ k) % p) * C ^ k + C ^ k ≤ C * C ^ k := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right (C ^ k) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (C ^ k) C]
    unfold prodCol at hlt1; omega

private theorem prodCol_digit {p C : Nat} {χ : Nat → Nat} (hp : 1 ≤ p) (hC : 1 ≤ C)
    (hχ : ∀ x < p, χ x < C) :
    ∀ m n i : Nat, i < m → (prodCol p C χ m n / C ^ i) % C = χ ((n / p ^ i) % p) := by
  intro m; induction m with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro n i hi
    unfold prodCol; rw [listSum_range_succ]
    by_cases hik : i = k
    · subst hik
      have hlt : prodCol p C χ i n < C ^ i := prodCol_lt hp hχ i n
      have hpow_pos : 0 < C ^ i := Nat.pow_pos (by omega)
      have hdiv : (prodCol p C χ i n + χ ((n / p ^ i) % p) * C ^ i) / C ^ i = χ ((n / p ^ i) % p) := by
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      unfold prodCol at hdiv; rw [hdiv, Nat.mod_eq_of_lt (hχ _ (Nat.mod_lt _ (by omega)))]
    · have hilt : i < k := by omega
      have hpow_split : C ^ k = C ^ i * C ^ (k - i) := by rw [← Nat.pow_add, show i + (k - i) = k by omega]
      have hpow_i_pos : 0 < C ^ i := Nat.pow_pos (by omega)
      have hC_div : C ∣ C ^ (k - i) := by
        rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left C _
      obtain ⟨q, hq⟩ := hC_div
      have hmul_eq : χ ((n / p ^ k) % p) * C ^ k = (χ ((n / p ^ k) % p) * (q * C)) * C ^ i := by
        rw [hpow_split, hq, Nat.mul_comm (C ^ i) (C * q), Nat.mul_comm C q, ← Nat.mul_assoc]
      rw [hmul_eq, Nat.add_mul_div_right _ _ hpow_i_pos, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact ih n i hilt

private theorem prime_valuation_split {p : Nat} (_hp : 2 ≤ p) :
    ∀ m d : Nat, 1 ≤ d → d < p ^ m → ∃ t < m, ∃ d' : Nat, d = d' * p ^ t ∧ d' % p ≠ 0 := by
  intro m; induction m with
  | zero => intro d hd1 hlt; simp at hlt; omega
  | succ k ih =>
    intro d hd1 hlt
    by_cases hmod : d % p = 0
    · have hdiv_pos : 1 ≤ d / p := by
        cases hdq : d / p with
        | zero => have := Nat.div_add_mod d p; rw [hdq, hmod] at this; simp at this; omega
        | succ _ => omega
      have hdiv_lt : d / p < p ^ k := by
        apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, ← Nat.pow_succ]; exact hlt
      obtain ⟨t, ht, d', hd', hne⟩ := ih (d / p) hdiv_pos hdiv_lt
      refine ⟨t + 1, by omega, d', ?_, hne⟩
      have h1 := Nat.div_add_mod d p
      rw [hd', hmod, Nat.add_zero] at h1
      rw [Nat.pow_succ, Nat.mul_comm (p ^ t) p, ← Nat.mul_assoc, Nat.mul_comm d' p, Nat.mul_assoc]
      exact h1.symm
    · exact ⟨0, by omega, d, by simp, hmod⟩

/-- **Target 5 (`prime_product_erdos160_lifting`):**
    For EVERY `p ≥ 2` (in particular every prime `p ≥ 5`), EVERY `C ≥ 1`, and EVERY valid
    modular `C`-coloring `χ` of `ℤ/pℤ`, for ALL `m ≥ 1`, the explicit deterministic base-`p`
    product coloring `prodCol p C χ m` is a valid Erdos #160 `(C ^ m)`-coloring of `[1, p ^ m]`! -/
theorem prime_product_erdos160_lifting (p C : Nat) (χ : Nat → Nat)
    (hp : 2 ≤ p) (hC : 1 ≤ C) (hχ : Valid4AP3ColMod p C χ) (m : Nat) :
    ValidErdos160 (p ^ m) (C ^ m) (prodCol p C χ m) := by
  refine ⟨fun x _ _ => prodCol_lt (by omega) hχ.1 m x, fun a d hd ha hle => ?_⟩
  have hd_lt : d < p ^ m := by omega
  obtain ⟨t, ht, d', hd_eq, hd'_ne⟩ := prime_valuation_split hp m d hd hd_lt
  intro ⟨u, v, h0, h1, h2, h3⟩
  -- Project colors to base-`C` coordinate `t`!
  let proj (c : Nat) : Nat := (c / C ^ t) % C
  have hcoord : ∀ j : Nat, proj (prodCol p C χ m (a + j * d)) = χ ((a / p ^ t + j * d') % p) := by
    intro j
    unfold proj
    rw [prodCol_digit (by omega) hC hχ.1 m (a + j * d) t ht]
    have hpt_pos : 0 < p ^ t := Nat.pow_pos (by omega)
    have hmul : j * d = (j * d') * p ^ t := by rw [hd_eq, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_right _ _ hpt_pos]
  have hp0 : χ ((a / p ^ t) % p) = proj u ∨ χ ((a / p ^ t) % p) = proj v := by
    have := hcoord 0; simp at this; rw [← this]; rcases h0 with h | h <;> simp [h]
  have hp1 : χ ((a / p ^ t + d') % p) = proj u ∨ χ ((a / p ^ t + d') % p) = proj v := by
    have := hcoord 1; simp at this; rw [← this]; rcases h1 with h | h <;> simp [h]
  have hp2 : χ ((a / p ^ t + 2 * d') % p) = proj u ∨ χ ((a / p ^ t + 2 * d') % p) = proj v := by
    have := hcoord 2; rw [← this]; rcases h2 with h | h <;> simp [h]
  have hp3 : χ ((a / p ^ t + 3 * d') % p) = proj u ∨ χ ((a / p ^ t + 3 * d') % p) = proj v := by
    have := hcoord 3; rw [← this]; rcases h3 with h | h <;> simp [h]
  exact hχ.2 (a / p ^ t) d' hd'_ne ⟨proj u, proj v, hp0, hp1, hp2, hp3⟩

/-! ### Part 2: Explicit Sub-`3/5` Deterministic Upper Bound for ALL `N ≥ 1` (Target 6) -/

def col41_9_list : List Nat :=
  [7, 0, 5, 4, 4, 8, 7, 5, 1, 2, 6, 1, 6, 0, 7, 0, 3, 3, 2, 1, 3,
   6, 6, 2, 7, 1, 1, 5, 8, 3, 8, 2, 3, 3, 0, 8, 8, 4, 2, 4, 5]

def col31_8_list : List Nat :=
  [7, 6, 4, 6, 7, 5, 2, 0, 2, 1, 0, 2, 1, 5, 3, 5, 4, 0, 3, 6, 2, 7, 4, 5, 1, 3, 0, 4, 1, 3, 7]

def col19_7_list : List Nat :=
  [0, 0, 1, 2, 0, 0, 3, 1, 1, 2, 4, 2, 5, 3, 5, 6, 3, 4, 6]

def col41_9 (x : Nat) : Nat := col41_9_list.getD x 0
def col31_8 (x : Nat) : Nat := col31_8_list.getD x 0
def col19_7 (x : Nat) : Nat := col19_7_list.getD x 0

private def atLeast3Bool (c0 c1 c2 c3 : Nat) : Bool :=
  let d01 := if c0 == c1 then 0 else 1
  let d02 := if c0 == c2 || c1 == c2 then 0 else 1
  let d03 := if c0 == c3 || c1 == c3 || c2 == c3 then 0 else 1
  decide (3 ≤ 1 + d01 + d02 + d03)

private theorem atLeast3Bool_sound {c0 c1 c2 c3 : Nat} (h : atLeast3Bool c0 c1 c2 c3 = true) :
    AtLeast3Colors c0 c1 c2 c3 := by
  rintro ⟨u, v, h0, h1, h2, h3⟩
  unfold atLeast3Bool at h
  by_cases huv : u = v
  · subst huv
    rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;>
      (rw [e0, e1, e2, e3] at h; simp at h)
  · have hne1 : (u == v) = false := beq_false_of_ne huv
    have hne2 : (v == u) = false := beq_false_of_ne (Ne.symm huv)
    rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;>
      (rw [e0, e1, e2, e3] at h; simp [hne1, hne2] at h)

private theorem atLeast3Bool_complete {c0 c1 c2 c3 : Nat}
    (h : AtLeast3Colors c0 c1 c2 c3) : atLeast3Bool c0 c1 c2 c3 = true := by
  by_cases hres : atLeast3Bool c0 c1 c2 c3 = true
  · exact hres
  · exfalso; apply h
    unfold atLeast3Bool at hres
    by_cases e01 : c0 = c1
    · subst e01
      by_cases e02 : c0 = c2
      · subst e02; exact ⟨c0, c3, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl⟩
      · by_cases e03 : c0 = c3
        · subst e03; exact ⟨c0, c2, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
        · by_cases e23 : c2 = c3
          · subst e23; exact ⟨c0, c2, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩
          · simp [e02, e03, e23] at hres
    · by_cases e02 : c0 = c2
      · subst e02
        by_cases e03 : c0 = c3
        · subst e03; exact ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
        · by_cases e13 : c1 = c3
          · subst e13; exact ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
          · simp [e01, e03, e13] at hres
      · by_cases e12 : c1 = c2
        · subst e12
          by_cases e03 : c0 = c3
          · subst e03; exact ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl⟩
          · by_cases e13 : c1 = c3
            · subst e13; exact ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
            · simp [e01, e03, e13] at hres
        · simp [e01, e02, e12] at hres

private def checkModColoring (p C : Nat) (χ : Nat → Nat) : Bool :=
  (List.range p).all (fun x => decide (χ x < C)) &&
  (List.range p).all (fun a =>
    (List.range (p - 1)).all (fun d0 =>
      let d := d0 + 1
      atLeast3Bool (χ a) (χ ((a + d) % p)) (χ ((a + 2 * d) % p)) (χ ((a + 3 * d) % p))))

private theorem checkModColoring_sound {p C : Nat} {χ : Nat → Nat} (hp : 2 ≤ p)
    (hok : checkModColoring p C χ = true) : Valid4AP3ColMod p C χ := by
  simp only [checkModColoring, Bool.and_eq_true] at hok
  refine ⟨fun x hx => of_decide_eq_true (List.all_eq_true.mp hok.1 x (List.mem_range.mpr hx)),
          fun a d hd => ?_⟩
  let a' := a % p
  let d' := d % p
  have ha' : a' < p := Nat.mod_lt a (by omega)
  have hd'_pos : 1 ≤ d' := by dsimp [d']; omega
  have hd'_lt : d' < p := Nat.mod_lt d (by omega)
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hok.2 a' (List.mem_range.mpr ha')) (d' - 1) (List.mem_range.mpr (by omega))
  rw [show d' - 1 + 1 = d' by omega] at h1
  have hm1 : (a' + d') % p = (a + d) % p := by dsimp [a', d']; rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have hm2 : (a' + 2 * d') % p = (a + 2 * d) % p := by
    dsimp [a', d']; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hm3 : (a' + 3 * d') % p = (a + 3 * d) % p := by
    dsimp [a', d']; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hm1, hm2, hm3] at h1
  exact atLeast3Bool_sound h1

theorem col41_9_valid : Valid4AP3ColMod 41 9 col41_9 := checkModColoring_sound (by decide) (by decide)
theorem col31_8_valid : Valid4AP3ColMod 31 8 col31_8 := checkModColoring_sound (by decide) (by decide)
theorem col19_7_valid : Valid4AP3ColMod 19 7 col19_7 := checkModColoring_sound (by decide) (by decide)

private theorem validErdos160_mono {N M k : Nat} {c : Nat → Nat} (hNM : N ≤ M)
    (h : ValidErdos160 M k c) : ValidErdos160 N k c :=
  ⟨fun x hx1 hxN => h.1 x hx1 (by omega), fun a d hd ha hle => h.2 a d hd ha (by omega)⟩

private theorem exists_pow_bracket {B : Nat} (hB : 2 ≤ B) :
    ∀ N : Nat, 1 ≤ N → ∃ m : Nat, N ≤ B ^ m ∧ (m = 0 ∨ B ^ (m - 1) < N) := by
  intro N hN
  -- Strong induction on `N`!
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h1 : N = 1
    · exact ⟨0, by rw [h1]; exact Nat.le_refl 1, Or.inl rfl⟩
    · have hq_pos : 1 ≤ (N + B - 1) / B := Nat.div_pos (by omega) (by omega)
      have hq_lt : (N + B - 1) / B < N := by
        apply Nat.div_lt_of_lt_mul
        have hpos : 1 ≤ (B - 1) * (N - 1) := Nat.mul_pos (by omega) (by omega)
        have hA : (B - 1) * (N - 1) + (B - 1) = (B - 1) * N := by
          conv => rhs; rw [show N = (N - 1) + 1 by omega]
          rw [Nat.mul_add, Nat.mul_one]
        have hB' : (B - 1) * N + N = B * N := by
          conv => rhs; rw [show B = (B - 1) + 1 by omega]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨m', hm'_ge, _⟩ := ih ((N + B - 1) / B) hq_lt hq_pos
      -- Now find the smallest `m ≤ m' + 1` with `N ≤ B ^ m`!
      have hex_le : ∃ m : Nat, N ≤ B ^ m := ⟨m' + 1, by
        have h1 : N ≤ ((N + B - 1) / B) * B := by
          have hd := Nat.div_add_mod (N + B - 1) B
          have hm := Nat.mod_lt (N + B - 1) (by omega : 0 < B)
          rw [Nat.mul_comm] at hd; omega
        have h2 : ((N + B - 1) / B) * B ≤ B ^ m' * B := Nat.mul_le_mul_right B hm'_ge
        rw [Nat.pow_succ]; omega⟩
      -- Walk down to minimal `m`!
      suffices hmin : ∀ r : Nat, N ≤ B ^ r → ∃ m : Nat, N ≤ B ^ m ∧ (m = 0 ∨ B ^ (m - 1) < N) by
        obtain ⟨r, hr⟩ := hex_le; exact hmin r hr
      intro r; induction r with
      | zero => intro h0; exact ⟨0, h0, Or.inl rfl⟩
      | succ s ihs =>
        intro hs
        by_cases hprev : N ≤ B ^ s
        · exact ihs hprev
        · exact ⟨s + 1, hs, Or.inr (by simp; omega)⟩

/-- **Target 6 (`erdos160_all_N_explicit_sub_3_5`):**
    For EVERY `N ≥ 1`, there exists an explicit deterministic Erdos #160 `k`-coloring of `[1, N]`
    satisfying `k ^ 5 ≤ 59049 * N ^ 3` (`log 9 / log 41 ≈ 0.59167 < 3/5 < 2/3`), strictly beating
    the classic `O(N^(2/3))` bound for all `N ≥ 1`! Also certifies exact power-tower bounds for
    `Z/41Z` (`9^m` on `41^m`), `Z/31Z` (`8^m` on `31^m`), and `Z/19Z` (`7^m` on `19^m`). -/
theorem erdos160_all_N_explicit_sub_3_5 :
    (∀ N : Nat, 1 ≤ N → ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ 5 ≤ 59049 * N ^ 3) ∧
    (∀ m : Nat, ValidErdos160 (41 ^ m) (9 ^ m) (prodCol 41 9 col41_9 m)) ∧
    (∀ m : Nat, ValidErdos160 (31 ^ m) (8 ^ m) (prodCol 31 8 col31_8 m)) ∧
    (∀ m : Nat, ValidErdos160 (19 ^ m) (7 ^ m) (prodCol 19 7 col19_7 m)) ∧
    (9 ^ 5 < 41 ^ 3 ∧ 7 ^ 3 < 19 ^ 2) := by
  refine ⟨?_,
          fun m => prime_product_erdos160_lifting 41 9 col41_9 (by decide) (by decide) col41_9_valid m,
          fun m => prime_product_erdos160_lifting 31 8 col31_8 (by decide) (by decide) col31_8_valid m,
          fun m => prime_product_erdos160_lifting 19 7 col19_7 (by decide) (by decide) col19_7_valid m,
          by decide⟩
  intro N hN
  obtain ⟨m, hm_ge, hm_min⟩ := exists_pow_bracket (B := 41) (by decide) N hN
  refine ⟨9 ^ m, prodCol 41 9 col41_9 m,
          validErdos160_mono hm_ge (prime_product_erdos160_lifting 41 9 col41_9 (by decide) (by decide) col41_9_valid m), ?_⟩
  rcases hm_min with rfl | hm_lt
  · have : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN; simp; omega
  · have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hm_lt; omega
      | succ _ => omega
    have hpow9 : (9 ^ m) ^ 5 = 59049 * (9 ^ 5) ^ (m - 1) := by
      rw [← Nat.pow_mul, show m * 5 = 5 + 5 * (m - 1) by omega, Nat.pow_add, Nat.pow_mul]
    have hbase : (9 ^ 5) ^ (m - 1) ≤ (41 ^ 3) ^ (m - 1) := Nat.pow_le_pow_left (by decide) (m - 1)
    have hpow41 : (41 ^ 3) ^ (m - 1) = (41 ^ (m - 1)) ^ 3 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    have hN3 : (41 ^ (m - 1)) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [hpow9]
    exact Nat.mul_le_mul_left 59049 (Nat.le_trans hbase (hpow41 ▸ hN3))

/-! ### Part 3: Algebraic Cubic-Norm `ABBA` Obstruction for ALL Primes `p ≥ 5` (Target 7) -/

/-- **Target 7 (`cubic_norm_kills_ABBA_all_prime`):**
    For EVERY prime `p ≥ 5` and ALL coefficients `A, B, C, u, v : Nat`:
    1. The monic cubic `P(j) = j^3 + A*j^2 + B*j + C` NEVER has `ABBA` mod `p` (`P(0) ≡ P(3) ∧ P(1) ≡ P(2)`).
    2. Paired with any monic quadratic `Q(j) = j^2 + u*j + v`, the map `j ↦ (Q(j) % p, P(j) % p)`
       assigns AT LEAST 3 distinct colors to `{0, 1, 2, 3}`! -/
theorem cubic_norm_kills_ABBA_all_prime (p A B C u v : Nat)
    (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    let P (j : Nat) : Nat := j ^ 3 + A * j ^ 2 + B * j + C
    let Q (j : Nat) : Nat := j ^ 2 + u * j + v
    ¬ (P 0 % p = P 3 % p ∧ P 1 % p = P 2 % p) ∧
    AtLeast3Colors (Q 0 % p, P 0 % p) (Q 1 % p, P 1 % p) (Q 2 % p, P 2 % p) (Q 3 % p, P 3 % p) := by
  intro P Q
  have hp_ne6 : p ≠ 6 := by
    intro h6; subst h6; rcases hp.2 2 (by decide) with h | h <;> omega
  have hnot_dvd2 : ¬ (p ∣ 2) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_dvd3 : ¬ (p ∣ 3) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_dvd4 : ¬ (p ∣ 4) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_dvd6 : ¬ (p ∣ 6) := fun hd => by
    have hle6 := Nat.le_of_dvd (by decide) hd
    have hp5_eq : p = 5 := by omega
    subst hp5_eq; exact absurd hd (by decide)
  have hmod_cancel : ∀ x y : Nat, x % p = (x + y) % p → p ∣ y := by
    intro x y hxy
    have hsub : (x + y) % p = (x % p + y % p) % p := Nat.add_mod x y p
    rw [← hxy] at hsub
    have hxlt : x % p < p := Nat.mod_lt x (by omega)
    have hylt : y % p < p := Nat.mod_lt y (by omega)
    have hy0 : y % p = 0 := by
      by_cases hsum : x % p + y % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hsub; omega
      · have h1 : (x % p + y % p) % p = x % p + y % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hsub; omega
    exact Nat.dvd_of_mod_eq_zero hy0
  have hp_dvd_mul : ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y := fun x y hd => by
    by_cases hx : p ∣ x
    · exact Or.inl hx
    · right
      have hcop : Nat.gcd p x = 1 := by
        rcases hp.2 _ (Nat.gcd_dvd_left p x) with h1 | hEq
        · exact h1
        · exact absurd (hEq ▸ Nat.gcd_dvd_right p x) hx
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hd
  -- Part 1: Cubic kills `ABBA`!
  have hno_ABBA : ¬ (P 0 % p = P 3 % p ∧ P 1 % p = P 2 % p) := by
    rintro ⟨h03, h12⟩
    have e03 : P 3 = P 0 + 3 * (9 + 3 * A + B) := by
      dsimp only [P]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; omega
    have e12 : P 2 = P 1 + (7 + 3 * A + B) := by
      dsimp only [P]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; omega
    have hd1 : p ∣ 3 * (9 + 3 * A + B) := hmod_cancel (P 0) _ (e03 ▸ h03)
    have hd2 : p ∣ 7 + 3 * A + B := hmod_cancel (P 1) _ (e12 ▸ h12)
    have hd1' : p ∣ 9 + 3 * A + B := by
      rcases hp_dvd_mul 3 (9 + 3 * A + B) hd1 with h3 | h
      · exact absurd h3 hnot_dvd3
      · exact h
    have hdiff : 9 + 3 * A + B = (7 + 3 * A + B) + 2 := by omega
    rw [hdiff] at hd1'
    exact hnot_dvd2 ((Nat.dvd_add_right hd2).mp hd1')
  refine ⟨hno_ABBA, ?_⟩
  -- Part 2: Quadratic `Q` kills ALL 6 non-ABBA patterns mod `p` (`p ≥ 5`)!
  have hQ02 : Q 0 + Q 2 = 2 * Q 1 + 2 := by dsimp only [Q]; omega
  have hQ13 : Q 1 + Q 3 = 2 * Q 2 + 2 := by dsimp only [Q]; omega
  have hQ03 : Q 0 + Q 3 = Q 1 + Q 2 + 4 := by dsimp only [Q]; omega
  have h203 : 2 * Q 0 + Q 3 = 3 * Q 1 + 6 := by dsimp only [Q]; omega
  have h023 : Q 0 + 2 * Q 3 = 3 * Q 2 + 6 := by dsimp only [Q]; omega
  have hkill_012 : ¬ (Q 0 % p = Q 1 % p ∧ Q 1 % p = Q 2 % p) := by
    rintro ⟨a, b⟩
    have hm : (Q 0 + Q 2) % p = (2 * Q 1 + 2) % p := congrArg (· % p) hQ02
    have h1 : (Q 0 + Q 2) % p = (2 * Q 1) % p := by
      rw [Nat.add_mod, a, ← b, ← Nat.add_mod, ← Nat.two_mul]
    exact hnot_dvd2 (hmod_cancel (2 * Q 1) 2 (h1.symm.trans hm))
  have hkill_123 : ¬ (Q 1 % p = Q 2 % p ∧ Q 2 % p = Q 3 % p) := by
    rintro ⟨a, b⟩
    have hm : (Q 1 + Q 3) % p = (2 * Q 2 + 2) % p := congrArg (· % p) hQ13
    have h1 : (Q 1 + Q 3) % p = (2 * Q 2) % p := by
      rw [Nat.add_mod, a, ← b, ← Nat.add_mod, ← Nat.two_mul]
    exact hnot_dvd2 (hmod_cancel (2 * Q 2) 2 (h1.symm.trans hm))
  have hkill_013 : ¬ (Q 0 % p = Q 1 % p ∧ Q 1 % p = Q 3 % p) := by
    rintro ⟨a, b⟩
    have hm : (2 * Q 0 + Q 3) % p = (3 * Q 1 + 6) % p := congrArg (· % p) h203
    have h1 : (2 * Q 0 + Q 3) % p = (3 * Q 1) % p := by
      have hs : 2 * Q 0 + Q 3 = Q 0 + (Q 0 + Q 3) := by omega
      have ht : Q 1 + (Q 1 + Q 1) = 3 * Q 1 := by omega
      rw [hs, Nat.add_mod, Nat.add_mod (Q 0) (Q 3), a, ← b, ← Nat.add_mod (Q 1) (Q 1), ← Nat.add_mod (Q 1) (Q 1 + Q 1), ht]
    exact hnot_dvd6 (hmod_cancel (3 * Q 1) 6 (h1.symm.trans hm))
  have hkill_023 : ¬ (Q 0 % p = Q 2 % p ∧ Q 2 % p = Q 3 % p) := by
    rintro ⟨a, b⟩
    have hm : (Q 0 + 2 * Q 3) % p = (3 * Q 2 + 6) % p := congrArg (· % p) h023
    have h1 : (Q 0 + 2 * Q 3) % p = (3 * Q 2) % p := by
      have hs : Q 0 + 2 * Q 3 = Q 0 + (Q 3 + Q 3) := by omega
      have ht : Q 2 + (Q 2 + Q 2) = 3 * Q 2 := by omega
      rw [hs, Nat.add_mod, Nat.add_mod (Q 3) (Q 3), a, ← b, ← Nat.add_mod (Q 2) (Q 2), ← Nat.add_mod (Q 2) (Q 2 + Q 2), ht]
    exact hnot_dvd6 (hmod_cancel (3 * Q 2) 6 (h1.symm.trans hm))
  have hkill_AABB : ¬ (Q 0 % p = Q 1 % p ∧ Q 2 % p = Q 3 % p) := by
    rintro ⟨a, b⟩
    have hm : (Q 0 + Q 3) % p = (Q 1 + Q 2 + 4) % p := congrArg (· % p) hQ03
    have h1 : (Q 0 + Q 3) % p = (Q 1 + Q 2) % p := by rw [Nat.add_mod, a, ← b, ← Nat.add_mod]
    exact hnot_dvd4 (hmod_cancel (Q 1 + Q 2) 4 (h1.symm.trans hm))
  have hkill_ABAB : ¬ (Q 0 % p = Q 2 % p ∧ Q 1 % p = Q 3 % p) := by
    rintro ⟨a, b⟩
    have hm : (Q 0 + Q 3) % p = (Q 1 + Q 2 + 4) % p := congrArg (· % p) hQ03
    have h1 : (Q 0 + Q 3) % p = (Q 1 + Q 2) % p := by
      rw [Nat.add_mod, a, ← b, Nat.add_comm (Q 2 % p), ← Nat.add_mod]
    exact hnot_dvd4 (hmod_cancel (Q 1 + Q 2) 4 (h1.symm.trans hm))
  rintro ⟨cA, cB, e0, e1, e2, e3⟩
  rcases e0 with h0 | h0 <;> rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rcases e3 with h3 | h3
  · exact hkill_012 ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h1.trans h2.symm)⟩
  · exact hkill_012 ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h1.trans h2.symm)⟩
  · exact hkill_013 ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h1.trans h3.symm)⟩
  · exact hkill_AABB ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h2.trans h3.symm)⟩
  · exact hkill_023 ⟨congrArg Prod.fst (h0.trans h2.symm), congrArg Prod.fst (h2.trans h3.symm)⟩
  · exact hkill_ABAB ⟨congrArg Prod.fst (h0.trans h2.symm), congrArg Prod.fst (h1.trans h3.symm)⟩
  · exact hno_ABBA ⟨congrArg Prod.snd (h0.trans h3.symm), congrArg Prod.snd (h1.trans h2.symm)⟩
  · exact hkill_123 ⟨congrArg Prod.fst (h1.trans h2.symm), congrArg Prod.fst (h2.trans h3.symm)⟩
  · exact hkill_123 ⟨congrArg Prod.fst (h1.trans h2.symm), congrArg Prod.fst (h2.trans h3.symm)⟩
  · exact hno_ABBA ⟨congrArg Prod.snd (h0.trans h3.symm), congrArg Prod.snd (h1.trans h2.symm)⟩
  · exact hkill_ABAB ⟨congrArg Prod.fst (h0.trans h2.symm), congrArg Prod.fst (h1.trans h3.symm)⟩
  · exact hkill_023 ⟨congrArg Prod.fst (h0.trans h2.symm), congrArg Prod.fst (h2.trans h3.symm)⟩
  · exact hkill_AABB ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h2.trans h3.symm)⟩
  · exact hkill_013 ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h1.trans h3.symm)⟩
  · exact hkill_012 ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h1.trans h2.symm)⟩
  · exact hkill_012 ⟨congrArg Prod.fst (h0.trans h1.symm), congrArg Prod.fst (h1.trans h2.symm)⟩

/-! ### Part 4: Exact Finite Transition `h_160(12) = 3, h_160(13) = 4` & Two-Sided Sandwich (Target 8) -/

def witness12_3 (x : Nat) : Nat := ([0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2] : List Nat).getD (x - 1) 0
def witness13_4 (x : Nat) : Nat := ([0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2, 3] : List Nat).getD (x - 1) 0

private def checkFinite160 (N k : Nat) (c : Nat → Nat) : Bool :=
  (List.range N).all (fun i => decide (c (i + 1) < k)) &&
  (List.range N).all (fun a0 =>
    let a := a0 + 1
    (List.range N).all (fun d0 =>
      let d := d0 + 1
      if !(decide (a + 3 * d ≤ N)) then true
      else atLeast3Bool (c a) (c (a + d)) (c (a + 2 * d)) (c (a + 3 * d))))

private theorem checkFinite160_sound {N k : Nat} {c : Nat → Nat} (hok : checkFinite160 N k c = true) :
    ValidErdos160 N k c := by
  simp only [checkFinite160, Bool.and_eq_true] at hok
  refine ⟨fun x hx1 hxN => by
            have := of_decide_eq_true (List.all_eq_true.mp hok.1 (x - 1) (List.mem_range.mpr (by omega)))
            rwa [show x - 1 + 1 = x by omega] at this,
          fun a d hd ha hle => ?_⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hok.2 (a - 1) (List.mem_range.mpr (by omega))) (d - 1) (List.mem_range.mpr (by omega))
  rw [show a - 1 + 1 = a by omega, show d - 1 + 1 = d by omega] at h1
  simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
  exact atLeast3Bool_sound h1

/-- Pure-kernel incremental backtracking certifying NO 3-coloring of `[1, 13]` satisfies Erdos #160! -/
private def checkStep13 (revPref : List Nat) (pos : Nat) (c : Nat) : Bool :=
  (List.range 4).all (fun d0 =>
    let d := d0 + 1
    if !(decide (3 * d ≤ pos)) then true
    else
      let c1 := revPref.getD (d - 1) 0
      let c2 := revPref.getD (2 * d - 1) 0
      let c3 := revPref.getD (3 * d - 1) 0
      atLeast3Bool c3 c2 c1 c)

private def noCol13 : Nat → List Nat → Bool
  | 0, _ => false
  | rem + 1, revPref =>
    let pos := 13 - (rem + 1)
    ([0, 1, 2] : List Nat).all (fun c =>
      if checkStep13 revPref pos c then noCol13 rem (c :: revPref) else true)

private theorem noCol13_cert : noCol13 13 [] = true := by decide

private theorem no_3col_13 (c : Nat → Nat) : ¬ ValidErdos160 13 3 c := by
  intro hval
  have hsound : ∀ rem (revPref : List Nat), rem ≤ 13 → revPref.length = 13 - rem →
      (∀ j < 13 - rem, revPref.getD j 0 = c (13 - rem - j)) →
      noCol13 rem revPref = true → False := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ h; simp [noCol13] at h
    | succ k ih =>
      intro revPref hle hlen hget hok
      let pos := 13 - (k + 1)
      have hcp_lt : c (pos + 1) < 3 := hval.1 (pos + 1) (by omega) (by omega)
      have hcp_mem : c (pos + 1) ∈ ([0, 1, 2] : List Nat) := by
        have : c (pos + 1) = 0 ∨ c (pos + 1) = 1 ∨ c (pos + 1) = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      have hstep := List.all_eq_true.mp hok (c (pos + 1)) hcp_mem
      have hchk : checkStep13 revPref pos (c (pos + 1)) = true := by
        unfold checkStep13; rw [List.all_eq_true]; intro d0 hd0
        have hd0_lt := List.mem_range.mp hd0
        dsimp only
        by_cases h3d : 3 * (d0 + 1) ≤ pos
        · simp only [h3d, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hpos_def : pos = 13 - (k + 1) := rfl
          have g1 := hget ((d0 + 1) - 1) (by omega)
          have g2 := hget (2 * (d0 + 1) - 1) (by omega)
          have g3 := hget (3 * (d0 + 1) - 1) (by omega)
          rw [g1, g2, g3]
          let d := d0 + 1
          let a := pos + 1 - 3 * d
          have ha1 : 1 ≤ a := by dsimp [a, d]; omega
          have ha_end : a + 3 * d ≤ 13 := by dsimp [a, pos, d]; omega
          have h3col := hval.2 a d (by dsimp [d]; omega) ha1 ha_end
          have e0 : 13 - (k + 1) - (3 * (d0 + 1) - 1) = a := by dsimp [a, pos, d]; omega
          have e1 : 13 - (k + 1) - (2 * (d0 + 1) - 1) = a + d := by dsimp [a, pos, d]; omega
          have e2 : 13 - (k + 1) - ((d0 + 1) - 1) = a + 2 * d := by dsimp [a, pos, d]; omega
          have e3 : pos + 1 = a + 3 * d := by dsimp [a, d]; omega
          rw [e0, e1, e2, e3]
          exact atLeast3Bool_complete h3col
        · simp only [h3d, decide_false, Bool.not_false, ↓reduceIte]
      change checkStep13 revPref (13 - (k + 1)) (c (pos + 1)) = true at hchk
      simp only [hchk, ↓reduceIte] at hstep
      apply ih (c (pos + 1) :: revPref) (by omega) (by simp [hlen]; omega) _ hstep
      intro j hj
      cases j with
      | zero => simp [List.getD, pos]; congr 1; omega
      | succ j' =>
        have h1 : (c (pos + 1) :: revPref).getD (j' + 1) 0 = revPref.getD j' 0 := by simp [List.getD]
        rw [h1, hget j' (by omega)]; congr 1; omega
  exact hsound 13 [] (Nat.le_refl _) rfl (fun _ hj => by omega) noCol13_cert

/-- Unconditional prefix-`2/3` Roth reduction for Erdos #160: every valid `k`-coloring of `[1, N]`
    contains a 3-AP-free color class of size `≥ 2*(N/3) / k` inside `[1, 2*(N/3)]`. -/
theorem erdos160_prefix_two_thirds_lower (N k : Nat) (c : Nat → Nat) (hval : ValidErdos160 N k c) :
    ∃ A : Nat → Bool, Is3APFree (2 * (N / 3)) A ∧ 2 * (N / 3) ≤ k * countIcc (2 * (N / 3)) A := by
  let M := 2 * (N / 3)
  by_cases hM0 : M = 0
  · refine ⟨fun _ => false, fun a d hd ha hle => by omega, by omega⟩
  · have hk_pos : 1 ≤ k := by have := hval.1 1 (by decide) (by dsimp [M] at hM0; omega); omega
    -- Every color class `j < k` is 3-AP-free on `[1, M]`!
    have hcls_free : ∀ j < k, Is3APFree M (fun x => c x == j) := by
      intro j _ a d hd ha hle ⟨h0, h1, h2⟩
      have ha3 : a + 3 * d ≤ N := by dsimp [M] at hle; omega
      have e0 := beq_iff_eq.mp h0; have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
      exact hval.2 a d hd ha ha3 ⟨j, c (a + 3 * d), Or.inl e0, Or.inl e1, Or.inl e2, Or.inr rfl⟩
    -- Sum of class counts over `j ∈ [0, k)` equals `M`!
    have hsum : listSum (List.range k) (fun j => countIcc M (fun x => c x == j)) = M := by
      unfold countIcc; rw [listSum_range_swap]
      have hinner : ∀ i ∈ List.range M, listSum (List.range k) (fun j => if (c (i + 1) == j) = true then 1 else 0) = 1 := by
        intro i hi
        have hilt := List.mem_range.mp hi
        have hci : c (i + 1) < k := hval.1 (i + 1) (by omega) (by dsimp [M] at hilt; omega)
        rw [listSum_congr (g := fun j => if j == c (i + 1) then 1 else 0) (fun j _ => by
              by_cases h : j = c (i + 1)
              · subst h; simp
              · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)])]
        exact listSum_range_beq_val k (c (i + 1)) 1 hci
      rw [listSum_congr hinner, listSum_const, List.length_range, Nat.mul_one]
    -- Pigeonhole over `j ∈ [0, k)`!
    have hpig : ∃ j ∈ List.range k, M ≤ k * countIcc M (fun x => c x == j) := by
      by_cases hex : ∃ j ∈ List.range k, M ≤ k * countIcc M (fun x => c x == j)
      · exact hex
      · exfalso
        have hlt : ∀ j ∈ List.range k, k * countIcc M (fun x => c x == j) < M := by
          intro j hj; by_cases hge : M ≤ k * countIcc M (fun x => c x == j)
          · exact absurd ⟨j, hj, hge⟩ hex
          · omega
        have hsm : k * M = listSum (List.range k) (fun j => k * countIcc M (fun x => c x == j)) := by
          rw [listSum_mul_const, hsum]
        have hle : listSum (List.range k) (fun j => k * countIcc M (fun x => c x == j)) ≤ k * (M - 1) := by
          have h1 := listSum_le_congr (l := List.range k)
            (f := fun j => k * countIcc M (fun x => c x == j)) (g := fun _ => M - 1)
            (fun j hj => by have := hlt j hj; omega)
          rw [listSum_const, List.length_range] at h1; exact h1
        have hgap : k * (M - 1) + k = k * M := by
          conv => rhs; rw [show M = (M - 1) + 1 by omega]
          rw [Nat.mul_add, Nat.mul_one]
        omega
    obtain ⟨j, hj_r, hj_ge⟩ := hpig
    exact ⟨fun x => c x == j, hcls_free j (List.mem_range.mp hj_r), hj_ge⟩

/-- **Target 8 (`erdos160_two_sided_sandwich`):**
    Complete two-sided zero-Mathlib theorem suite for Erdos Problem #160:
    1. Explicit deterministic sub-`3/5` upper bound `k ^ 5 ≤ 59049 * N ^ 3` for ALL `N ≥ 1`.
    2. Unconditional prefix-`2/3` 3-AP-free lower-bound reduction for ALL `N, k, c`.
    3. Exact finite chromatic transition `h_160(12) = 3` and `h_160(13) = 4`. -/
theorem erdos160_two_sided_sandwich :
    (∀ N : Nat, 1 ≤ N → ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ 5 ≤ 59049 * N ^ 3) ∧
    (∀ N k : Nat, ∀ c : Nat → Nat, ValidErdos160 N k c →
      ∃ A : Nat → Bool, Is3APFree (2 * (N / 3)) A ∧ 2 * (N / 3) ≤ k * countIcc (2 * (N / 3)) A) ∧
    (ValidErdos160 12 3 witness12_3 ∧
     ValidErdos160 13 4 witness13_4 ∧
     ∀ c : Nat → Nat, ¬ ValidErdos160 13 3 c) :=
  ⟨erdos160_all_N_explicit_sub_3_5.1,
   erdos160_prefix_two_thirds_lower,
   ⟨checkFinite160_sound (by decide), checkFinite160_sound (by decide), no_3col_13⟩⟩

end Erdos160Direct4AP
