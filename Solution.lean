/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — Pillar 6.
Discharges all 8 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and standard axioms only.
-/
module

public import Erdos160Direct4AP

@[expose] public section

namespace Erdos160Direct4AP.Palomar

def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

def digitAt (B n i : Nat) : Nat := (n / B ^ i) % B

def sqNorm (B d n : Nat) : Nat :=
  listSum (List.range d) (fun i => digitAt B n i * digitAt B n i)

def inDigitBox (b d n : Nat) : Bool :=
  let B := 2 * b - 1
  decide (n < B ^ d) && (List.range d).all (fun i => decide (digitAt B n i < b))

def shellBool (b d R w n : Nat) : Bool :=
  let B := 2 * b - 1
  inDigitBox b d n && decide (R ≤ sqNorm B d n ∧ sqNorm B d n < R + w)

def quadSphereBool (b d R n : Nat) : Bool := shellBool b d R 4 n

def countBelow (M : Nat) (P : Nat → Bool) : Nat :=
  listSum (List.range M) (fun n => if P n then 1 else 0)

def Is4APFree (S : Nat → Bool) : Prop :=
  ∀ a D : Nat, 1 ≤ D → ¬ (S a = true ∧ S (a + D) = true ∧ S (a + 2 * D) = true ∧ S (a + 3 * D) = true)

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def countIcc (N : Nat) (A : Nat → Bool) : Nat :=
  listSum (List.range N) (fun i => if A (i + 1) then 1 else 0)

def Is3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + 2 * d ≤ N → ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true)

def AtLeast3Colors {α : Type} (c0 c1 c2 c3 : α) : Prop :=
  ¬ ∃ u v : α, (c0 = u ∨ c0 = v) ∧ (c1 = u ∨ c1 = v) ∧ (c2 = u ∨ c2 = v) ∧ (c3 = u ∨ c3 = v)

def ValidErdos160 (N k : Nat) (c : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ N → c x < k) ∧
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + 3 * d ≤ N →
    AtLeast3Colors (c a) (c (a + d)) (c (a + 2 * d)) (c (a + 3 * d))

def Valid4AP3ColMod (p C : Nat) (χ : Nat → Nat) : Prop :=
  (∀ x < p, χ x < C) ∧
  ∀ a d : Nat, d % p ≠ 0 →
    AtLeast3Colors (χ (a % p)) (χ ((a + d) % p)) (χ ((a + 2 * d) % p)) (χ ((a + 3 * d) % p))

def prodCol (p C : Nat) (χ : Nat → Nat) (m n : Nat) : Nat :=
  listSum (List.range m) (fun i => χ ((n / p ^ i) % p) * C ^ i)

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

def witness12_3 (x : Nat) : Nat := ([0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2] : List Nat).getD (x - 1) 0
def witness13_4 (x : Nat) : Nat := ([0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2, 3] : List Nat).getD (x - 1) 0

/-! ### Headline Theorems (8 Targets — Byte-Exact Match to `Challenge.lean`) -/

/-- Target 1: Quadruple-Sphere Shell `{R, R+1, R+2, R+3}` is 100% 4-AP-free for ALL `b ≥ 2, d, R`. -/
theorem quadSphere_4AP_free (b d R : Nat) (hb : 2 ≤ b) :
    Is4APFree (quadSphereBool b d R) :=
  Erdos160Direct4AP.quadSphere_4AP_free b d R hb

/-- Target 2: Exact sharpness of width 4 (width 4 allows 3-AP `(2,8,14)`, width 5 contains 4-AP `(3,9,15,21)`). -/
theorem quadSphere_4AP_sharp_and_allows_3AP :
    (Is4APFree (quadSphereBool 4 2 1) ∧
     quadSphereBool 4 2 1 2 = true ∧ quadSphereBool 4 2 1 8 = true ∧ quadSphereBool 4 2 1 14 = true) ∧
    (shellBool 4 2 5 5 3 = true ∧ shellBool 4 2 5 5 9 = true ∧
     shellBool 4 2 5 5 15 = true ∧ shellBool 4 2 5 5 21 = true) :=
  Erdos160Direct4AP.quadSphere_4AP_sharp_and_allows_3AP

/-- Target 3: Exact 4x Behrend density pigeonhole lower bound for ALL `b ≥ 2, d ≥ 1`. -/
theorem quadSphere_4x_pigeonhole_lower (b d : Nat) (hb : 2 ≤ b) (hd : 1 ≤ d) :
    ∃ R : Nat,
      Is4APFree (quadSphereBool b d R) ∧
      4 * b ^ d ≤ (d * (b - 1) ^ 2 + 4) * countBelow ((2 * b - 1) ^ d) (quadSphereBool b d R) :=
  Erdos160Direct4AP.quadSphere_4x_pigeonhole_lower b d hb hd

/-- Target 4: Squared-norm coloring on `{0, ..., b-1}^d` eliminates all 6 non-ABBA 2-colored 4-AP patterns. -/
theorem behrend_sphere_coloring_only_ABBA {b d a D u v : Nat}
    (hb : 2 ≤ b) (hD : 1 ≤ D)
    (h0 : inDigitBox b d a = true)
    (h1 : inDigitBox b d (a + D) = true)
    (h2 : inDigitBox b d (a + 2 * D) = true)
    (h3 : inDigitBox b d (a + 3 * D) = true)
    (hu0 : sqNorm (2 * b - 1) d a = u ∨ sqNorm (2 * b - 1) d a = v)
    (hu1 : sqNorm (2 * b - 1) d (a + D) = u ∨ sqNorm (2 * b - 1) d (a + D) = v)
    (hu2 : sqNorm (2 * b - 1) d (a + 2 * D) = u ∨ sqNorm (2 * b - 1) d (a + 2 * D) = v)
    (hu3 : sqNorm (2 * b - 1) d (a + 3 * D) = u ∨ sqNorm (2 * b - 1) d (a + 3 * D) = v) :
    sqNorm (2 * b - 1) d a = sqNorm (2 * b - 1) d (a + 3 * D) ∧
    sqNorm (2 * b - 1) d (a + D) = sqNorm (2 * b - 1) d (a + 2 * D) ∧
    sqNorm (2 * b - 1) d (a + D) < sqNorm (2 * b - 1) d a :=
  Erdos160Direct4AP.behrend_sphere_coloring_only_ABBA hb hD h0 h1 h2 h3 hu0 hu1 hu2 hu3

/-- Target 5: Universal base-`p` product lifting `h_160(p^m) ≤ C^m` from any modular `C`-coloring of `ℤ/pℤ`. -/
theorem prime_product_erdos160_lifting (p C : Nat) (χ : Nat → Nat)
    (hp : 2 ≤ p) (hC : 1 ≤ C) (hχ : Valid4AP3ColMod p C χ) (m : Nat) :
    ValidErdos160 (p ^ m) (C ^ m) (prodCol p C χ m) :=
  Erdos160Direct4AP.prime_product_erdos160_lifting p C χ hp hC hχ m

/-- Target 6: Explicit deterministic sub-`3/5` upper bound `k^5 ≤ 59049 * N^3` for ALL `N ≥ 1` (`log 9 / log 41 ≈ 0.5917`). -/
theorem erdos160_all_N_explicit_sub_3_5 :
    (∀ N : Nat, 1 ≤ N → ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ 5 ≤ 59049 * N ^ 3) ∧
    (∀ m : Nat, ValidErdos160 (41 ^ m) (9 ^ m) (prodCol 41 9 col41_9 m)) ∧
    (∀ m : Nat, ValidErdos160 (31 ^ m) (8 ^ m) (prodCol 31 8 col31_8 m)) ∧
    (∀ m : Nat, ValidErdos160 (19 ^ m) (7 ^ m) (prodCol 19 7 col19_7 m)) ∧
    (9 ^ 5 < 41 ^ 3 ∧ 7 ^ 3 < 19 ^ 2) :=
  Erdos160Direct4AP.erdos160_all_N_explicit_sub_3_5

/-- Target 7: Algebraic cubic-norm `ABBA` obstruction for ALL primes `p ≥ 5` + `(Q, P)` 3-color guarantee. -/
theorem cubic_norm_kills_ABBA_all_prime (p A B C u v : Nat)
    (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    let P (j : Nat) : Nat := j ^ 3 + A * j ^ 2 + B * j + C
    let Q (j : Nat) : Nat := j ^ 2 + u * j + v
    ¬ (P 0 % p = P 3 % p ∧ P 1 % p = P 2 % p) ∧
    AtLeast3Colors (Q 0 % p, P 0 % p) (Q 1 % p, P 1 % p) (Q 2 % p, P 2 % p) (Q 3 % p, P 3 % p) :=
  Erdos160Direct4AP.cubic_norm_kills_ABBA_all_prime p A B C u v hp hp5

/-- Target 8: Complete Erdos #160 two-sided sandwich (sub-`3/5` upper bound, prefix-`2/3` Roth lower reduction, exact `h_160(12)=3, h_160(13)=4`). -/
theorem erdos160_two_sided_sandwich :
    (∀ N : Nat, 1 ≤ N → ∃ k : Nat, ∃ c : Nat → Nat, ValidErdos160 N k c ∧ k ^ 5 ≤ 59049 * N ^ 3) ∧
    (∀ N k : Nat, ∀ c : Nat → Nat, ValidErdos160 N k c →
      ∃ A : Nat → Bool, Is3APFree (2 * (N / 3)) A ∧ 2 * (N / 3) ≤ k * countIcc (2 * (N / 3)) A) ∧
    (ValidErdos160 12 3 witness12_3 ∧
     ValidErdos160 13 4 witness13_4 ∧
     ∀ c : Nat → Nat, ¬ ValidErdos160 13 3 c) :=
  Erdos160Direct4AP.erdos160_two_sided_sandwich

end Erdos160Direct4AP.Palomar
