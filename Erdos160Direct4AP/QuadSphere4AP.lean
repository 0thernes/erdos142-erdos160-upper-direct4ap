/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 6 (`06_Erdos160_Upper_and_Direct4AP`):
Direct 4-AP-Free Quadruple-Sphere Shell Construction (`{R, R+1, R+2, R+3}` in base `2*b - 1`):
  1. `quadSphere_4AP_free`: ANY 4 consecutive squared-norm spheres in `{0, ..., b-1}^d`
     embedded in base `B = 2*b - 1` is 100% strictly 4-AP-free.
  2. `quadSphere_4AP_sharp_and_allows_3AP`: width 4 strictly allows nontrivial 3-APs
     (beating 3-AP inheritance) while width 5 (`{5, 6, 7, 8, 9}`) contains a 4-AP (EXACT sharpness!).
  3. `quadSphere_4x_pigeonhole_lower`: exact 4x Behrend density lower bound
     `4 * b ^ d ≤ (d * (b - 1) ^ 2 + 4) * |S|` for ALL `b ≥ 2, d ≥ 1`.
  4. `behrend_sphere_coloring_only_ABBA`: under squared-norm coloring `x ↦ ‖x‖^2` on `{0, ..., b-1}^d`,
     ALL SIX non-ABBA 2-colored 4-AP patterns are impossible (ONLY `ABBA` survives!).
-/
module

@[expose] public section

namespace Erdos160Direct4AP

/-- Sum of `f` over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + f x), ih (f x), Nat.add_assoc]

theorem listSum_nil {α : Type} (f : α → Nat) : listSum ([] : List α) f = 0 := rfl

theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    listSum (x :: xs) f = f x + listSum xs f := by
  unfold listSum; simp only [List.foldl_cons, Nat.zero_add]; exact foldl_add_shift xs f (f x)

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum_nil]
  | cons x xs ih => rw [List.cons_append, listSum_cons, listSum_cons, ih, Nat.add_assoc]

theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_le_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [listSum_cons, listSum_cons, listSum_cons, ih]; omega

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum_nil]
  | cons x xs ih => rw [listSum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem listSum_range_succ (n : Nat) (f : Nat → Nat) :
    listSum (List.range (n + 1)) f = listSum (List.range n) f + f n := by
  rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, Nat.add_zero]

theorem listSum_range_swap (m n : Nat) (f : Nat → Nat → Nat) :
    listSum (List.range m) (fun i => listSum (List.range n) (fun j => f i j)) =
      listSum (List.range n) (fun j => listSum (List.range m) (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [List.range_zero, listSum_nil]; symm
    rw [listSum_const, Nat.mul_zero]
  | succ k ih =>
    rw [listSum_range_succ, ih]; symm; rw [← listSum_add]
    exact listSum_congr (fun j _ => listSum_range_succ k (fun i => f i j))

theorem listSum_mul_const {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum_nil]
  | cons x xs ih => rw [listSum_cons, listSum_cons, ih, Nat.mul_add]

theorem listSum_range_beq_val (n v c : Nat) (hv : v < n) :
    listSum (List.range n) (fun i => if i == v then c else 0) = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [listSum_range_succ]
    by_cases hmv : m = v
    · subst hmv
      have hz : listSum (List.range m) (fun i => if i == m then c else 0) = 0 := by
        rw [listSum_congr (g := fun _ => 0) (fun i hi => by
              have := List.mem_range.mp hi
              simp [beq_false_of_ne (by omega : i ≠ m)]),
            listSum_const, Nat.mul_zero]
      rw [hz, Nat.zero_add]; simp
    · have hne : (m == v) = false := beq_false_of_ne hmv
      rw [hne, ih (by omega)]; simp

theorem exists_of_listSum_ge {α : Type} {l : List α} {f : α → Nat} {M : Nat}
    (hne : l ≠ []) (h : l.length * M ≤ listSum l f) :
    ∃ x ∈ l, M ≤ f x := by
  by_cases hex : ∃ x ∈ l, M ≤ f x
  · exact hex
  · exfalso
    have hlt : ∀ x ∈ l, f x < M := by
      intro x hx; by_cases hge : M ≤ f x
      · exact absurd ⟨x, hx, hge⟩ hex
      · omega
    have hMpos : 1 ≤ M := by
      cases l with
      | nil => exact absurd rfl hne
      | cons a _ => have := hlt a (List.mem_cons_self ..); omega
    have hle : listSum l f ≤ listSum l (fun _ => M - 1) :=
      listSum_le_congr (fun x hx => by have := hlt x hx; omega)
    rw [listSum_const] at hle
    have hlen : 1 ≤ l.length := by cases l with | nil => exact absurd rfl hne | cons _ _ => simp
    have hmul : l.length * (M - 1) + l.length = l.length * M := by
      conv => rhs; rw [show M = (M - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-! ### Base-`B` Digit Expansion & Squared Norm -/

def digitAt (B n i : Nat) : Nat := (n / B ^ i) % B

def sqNorm (B d n : Nat) : Nat :=
  listSum (List.range d) (fun i => digitAt B n i * digitAt B n i)

/-- Boolean membership in the carry-free Behrend digit box `{0, ..., b - 1}^d` in base `B = 2 * b - 1`. -/
def inDigitBox (b d n : Nat) : Bool :=
  let B := 2 * b - 1
  decide (n < B ^ d) && (List.range d).all (fun i => decide (digitAt B n i < b))

/-- Boolean membership in the `w`-consecutive-radius shell `{R, ..., R + w - 1}` inside `{0, ..., b - 1}^d`. -/
def shellBool (b d R w n : Nat) : Bool :=
  let B := 2 * b - 1
  inDigitBox b d n && decide (R ≤ sqNorm B d n ∧ sqNorm B d n < R + w)

/-- Quadruple-Sphere Shell (`w = 4`: `{R, R+1, R+2, R+3}`). -/
def quadSphereBool (b d R n : Nat) : Bool := shellBool b d R 4 n

/-- Count of elements `n < M` satisfying `P n = true`. -/
def countBelow (M : Nat) (P : Nat → Bool) : Nat :=
  listSum (List.range M) (fun n => if P n then 1 else 0)

/-- 4-AP-free predicate on a Boolean subset `S : Nat → Bool`. -/
def Is4APFree (S : Nat → Bool) : Prop :=
  ∀ a D : Nat, 1 ≤ D → ¬ (S a = true ∧ S (a + D) = true ∧ S (a + 2 * D) = true ∧ S (a + 3 * D) = true)

/-! ### Carry-Free Base-`2b - 1` Coordinatewise Identities -/

private theorem digitAt_succ (B n i : Nat) :
    digitAt B n (i + 1) = digitAt B (n / B) i := by
  unfold digitAt
  rw [Nat.pow_succ, Nat.mul_comm (B ^ i) B, ← Nat.div_div_eq_div_mul]

private theorem carryFree_3AP_coord {b : Nat} (hb : 2 ≤ b) :
    ∀ (d n0 n1 n2 : Nat),
      inDigitBox b d n0 = true → inDigitBox b d n1 = true → inDigitBox b d n2 = true →
      n0 + n2 = 2 * n1 →
      ∀ i < d, digitAt (2 * b - 1) n0 i + digitAt (2 * b - 1) n2 i = 2 * digitAt (2 * b - 1) n1 i := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ _ i hi; omega
  | succ m ih =>
    intro n0 n1 n2 h0 h1 h2 hsum i hi
    let B := 2 * b - 1
    have hB_pos : 0 < B := by dsimp [B]; omega
    simp only [inDigitBox, Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2
    have hr0 : n0 % B < b := by
      have := of_decide_eq_true (List.all_eq_true.mp h0.2 0 (List.mem_range.mpr (by omega)))
      simpa [digitAt, B] using this
    have hr1 : n1 % B < b := by
      have := of_decide_eq_true (List.all_eq_true.mp h1.2 0 (List.mem_range.mpr (by omega)))
      simpa [digitAt, B] using this
    have hr2 : n2 % B < b := by
      have := of_decide_eq_true (List.all_eq_true.mp h2.2 0 (List.mem_range.mpr (by omega)))
      simpa [digitAt, B] using this
    -- Lowest digit equality (zero carry because `n0%B + n2%B ≤ 2b - 2 = B - 1` and `2*(n1%B) ≤ B - 1`!)
    have hB_def : B = 2 * b - 1 := rfl
    have hmod_eq : n0 % B + n2 % B = 2 * (n1 % B) := by
      have hmod : (n0 + n2) % B = (2 * n1) % B := congrArg (· % B) hsum
      have hlhs : (n0 + n2) % B = n0 % B + n2 % B := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrhs : (2 * n1) % B = 2 * (n1 % B) := by
        rw [Nat.mul_mod, Nat.mod_eq_of_lt (show 2 < B by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hq_sum : n0 / B + n2 / B = 2 * (n1 / B) := by
      have hdiv0 := Nat.div_add_mod n0 B
      have hdiv1 := Nat.div_add_mod n1 B
      have hdiv2 := Nat.div_add_mod n2 B
      have hmul : B * (n0 / B + n2 / B) = B * (2 * (n1 / B)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]; omega
      exact Nat.eq_of_mul_eq_mul_left hB_pos hmul
    cases i with
    | zero => simpa [digitAt, B] using hmod_eq
    | succ i' =>
      rw [digitAt_succ, digitAt_succ, digitAt_succ]
      have hbox_div : ∀ n, n < B ^ (m + 1) →
          ((List.range (m + 1)).all (fun j => decide (digitAt B n j < b)) = true) →
          inDigitBox b m (n / B) = true := by
        intro n hn hall
        simp only [inDigitBox, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hn), ?_⟩
        rw [List.all_eq_true]; intro j hj
        have hlt := List.mem_range.mp hj
        have hstep := List.all_eq_true.mp hall (j + 1) (List.mem_range.mpr (by omega))
        simpa [digitAt_succ] using hstep
      exact ih (n0 / B) (n1 / B) (n2 / B) (hbox_div n0 h0.1 h0.2) (hbox_div n1 h1.1 h1.2)
        (hbox_div n2 h2.1 h2.2) hq_sum i' (by omega)

private theorem digits_eq_imp_eq {B : Nat} (_hB : 1 ≤ B) :
    ∀ (d n m : Nat), n < B ^ d → m < B ^ d →
      (∀ i < d, digitAt B n i = digitAt B m i) → n = m := by
  intro d; induction d with
  | zero => intro n m hn hm _; simp at hn hm; omega
  | succ k ih =>
    intro n m hn hm hdig
    have h0 : n % B = m % B := by simpa [digitAt] using hdig 0 (by omega)
    have hq : n / B = m / B := ih (n / B) (m / B)
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hn))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hm))
      (fun i hi => by have := hdig (i + 1) (by omega); simpa [digitAt_succ] using this)
    have h1 := Nat.div_add_mod n B
    have h2 := Nat.div_add_mod m B
    rw [hq, h0] at h1
    omega

/-- Per-coordinate squared-step distance `|x1 - x0|^2` in `Nat`. -/
def stepSq (a c : Nat) : Nat :=
  if a ≤ c then (c - a) * (c - a) else (a - c) * (a - c)

private theorem coord_4AP_identities {x0 x1 x2 x3 : Nat}
    (h1 : x0 + x2 = 2 * x1) (h2 : x1 + x3 = 2 * x2) :
    x0 * x0 + x2 * x2 = 2 * (x1 * x1) + 2 * stepSq x0 x1 ∧
    x1 * x1 + x3 * x3 = 2 * (x2 * x2) + 2 * stepSq x0 x1 ∧
    x0 * x0 + x3 * x3 = x1 * x1 + x2 * x2 + 4 * stepSq x0 x1 ∧
    2 * (x0 * x0) + x3 * x3 = 3 * (x1 * x1) + 6 * stepSq x0 x1 ∧
    x0 * x0 + 2 * (x3 * x3) = 3 * (x2 * x2) + 6 * stepSq x0 x1 := by
  by_cases hle : x0 ≤ x1
  · let v := x1 - x0
    have hx1 : x1 = x0 + v := by dsimp [v]; omega
    have hx2 : x2 = x0 + 2 * v := by dsimp [v]; omega
    have hx3 : x3 = x0 + 3 * v := by dsimp [v]; omega
    have hs : stepSq x0 x1 = v * v := by simp [stepSq, hle, v]
    rw [hs, hx1, hx2, hx3]
    have e1 : (x0 + v) * (x0 + v) = x0 * x0 + 2 * (x0 * v) + v * v := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm v x0]; omega
    have hv2 : (2 * v) * (2 * v) = 4 * (v * v) := by
      rw [Nat.mul_assoc 2 v (2 * v), Nat.mul_comm v (2 * v), Nat.mul_assoc 2 v v, ← Nat.mul_assoc 2 2 (v * v)]
    have hv3 : (3 * v) * (3 * v) = 9 * (v * v) := by
      rw [Nat.mul_assoc 3 v (3 * v), Nat.mul_comm v (3 * v), Nat.mul_assoc 3 v v, ← Nat.mul_assoc 3 3 (v * v)]
    have e2 : (x0 + 2 * v) * (x0 + 2 * v) = x0 * x0 + 4 * (x0 * v) + 4 * (v * v) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (2 * v) x0,
          ← Nat.mul_assoc, Nat.mul_comm x0 2, Nat.mul_assoc, hv2]; omega
    have e3 : (x0 + 3 * v) * (x0 + 3 * v) = x0 * x0 + 6 * (x0 * v) + 9 * (v * v) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (3 * v) x0,
          ← Nat.mul_assoc, Nat.mul_comm x0 3, Nat.mul_assoc, hv3]; omega
    omega
  · let v := x0 - x1
    have hx2 : x2 = x3 + v := by dsimp [v]; omega
    have hx1 : x1 = x3 + 2 * v := by dsimp [v]; omega
    have hx0 : x0 = x3 + 3 * v := by dsimp [v]; omega
    have hs : stepSq x0 x1 = v * v := by simp [stepSq, hle, v]
    rw [hs, hx0, hx1, hx2]
    have e1 : (x3 + v) * (x3 + v) = x3 * x3 + 2 * (x3 * v) + v * v := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm v x3]; omega
    have hv2 : (2 * v) * (2 * v) = 4 * (v * v) := by
      rw [Nat.mul_assoc 2 v (2 * v), Nat.mul_comm v (2 * v), Nat.mul_assoc 2 v v, ← Nat.mul_assoc 2 2 (v * v)]
    have hv3 : (3 * v) * (3 * v) = 9 * (v * v) := by
      rw [Nat.mul_assoc 3 v (3 * v), Nat.mul_comm v (3 * v), Nat.mul_assoc 3 v v, ← Nat.mul_assoc 3 3 (v * v)]
    have e2 : (x3 + 2 * v) * (x3 + 2 * v) = x3 * x3 + 4 * (x3 * v) + 4 * (v * v) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (2 * v) x3,
          ← Nat.mul_assoc, Nat.mul_comm x3 2, Nat.mul_assoc, hv2]; omega
    have e3 : (x3 + 3 * v) * (x3 + 3 * v) = x3 * x3 + 6 * (x3 * v) + 9 * (v * v) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (3 * v) x3,
          ← Nat.mul_assoc, Nat.mul_comm x3 3, Nat.mul_assoc, hv3]; omega
    omega

/-- Complete squared-norm 4-AP algebra on `{0, ..., b-1}^d` in base `B = 2 * b - 1`. -/
theorem sqNorm_4AP_algebra {b d n0 D : Nat} (hb : 2 ≤ b) (hD : 1 ≤ D)
    (h0 : inDigitBox b d n0 = true)
    (h1 : inDigitBox b d (n0 + D) = true)
    (h2 : inDigitBox b d (n0 + 2 * D) = true)
    (h3 : inDigitBox b d (n0 + 3 * D) = true) :
    let B := 2 * b - 1
    let Q0 := sqNorm B d n0
    let Q1 := sqNorm B d (n0 + D)
    let Q2 := sqNorm B d (n0 + 2 * D)
    let Q3 := sqNorm B d (n0 + 3 * D)
    let vSq := listSum (List.range d) (fun i => stepSq (digitAt B n0 i) (digitAt B (n0 + D) i))
    1 ≤ vSq ∧
    Q0 + Q2 = 2 * Q1 + 2 * vSq ∧
    Q1 + Q3 = 2 * Q2 + 2 * vSq ∧
    Q0 + Q3 = Q1 + Q2 + 4 * vSq ∧
    2 * Q0 + Q3 = 3 * Q1 + 6 * vSq ∧
    Q0 + 2 * Q3 = 3 * Q2 + 6 * vSq ∧
    (vSq = 1 → Q0 + 9 ≤ Q3 ∨ Q3 + 9 ≤ Q0) := by
  intro B Q0 Q1 Q2 Q3 vSq
  have hc1 : ∀ i < d, digitAt B n0 i + digitAt B (n0 + 2 * D) i = 2 * digitAt B (n0 + D) i :=
    carryFree_3AP_coord hb d n0 (n0 + D) (n0 + 2 * D) h0 h1 h2 (by omega)
  have hc2 : ∀ i < d, digitAt B (n0 + D) i + digitAt B (n0 + 3 * D) i = 2 * digitAt B (n0 + 2 * D) i :=
    carryFree_3AP_coord hb d (n0 + D) (n0 + 2 * D) (n0 + 3 * D) h1 h2 h3 (by omega)
  have hcoord : ∀ i < d,
      let x0 := digitAt B n0 i; let x1 := digitAt B (n0 + D) i
      let x2 := digitAt B (n0 + 2 * D) i; let x3 := digitAt B (n0 + 3 * D) i
      x0 * x0 + x2 * x2 = 2 * (x1 * x1) + 2 * stepSq x0 x1 ∧
      x1 * x1 + x3 * x3 = 2 * (x2 * x2) + 2 * stepSq x0 x1 ∧
      x0 * x0 + x3 * x3 = x1 * x1 + x2 * x2 + 4 * stepSq x0 x1 ∧
      2 * (x0 * x0) + x3 * x3 = 3 * (x1 * x1) + 6 * stepSq x0 x1 ∧
      x0 * x0 + 2 * (x3 * x3) = 3 * (x2 * x2) + 6 * stepSq x0 x1 :=
    fun i hi => coord_4AP_identities (hc1 i hi) (hc2 i hi)
  -- `vSq ≥ 1` because `n0 ≠ n0 + D` forces some coordinate to differ!
  have hvSq_pos : 1 ≤ vSq := by
    by_cases hv0 : vSq = 0
    · exfalso
      have halleq : ∀ i < d, digitAt B n0 i = digitAt B (n0 + D) i := by
        intro i hi
        have hle0 : stepSq (digitAt B n0 i) (digitAt B (n0 + D) i) ≤ vSq := by
          have aux : ∀ (l : List Nat) (f : Nat → Nat) (x : Nat), x ∈ l → f x ≤ listSum l f := by
            intro l f x hx; induction l with
            | nil => cases hx
            | cons a as ih =>
              rw [listSum_cons]; rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · have := ih hx'; omega
          exact aux (List.range d) (fun j => stepSq (digitAt B n0 j) (digitAt B (n0 + D) j)) i (List.mem_range.mpr hi)
        have hs0 : stepSq (digitAt B n0 i) (digitAt B (n0 + D) i) = 0 := by omega
        unfold stepSq at hs0; split at hs0
        · have : digitAt B (n0 + D) i - digitAt B n0 i = 0 := by
            cases hsub : digitAt B (n0 + D) i - digitAt B n0 i with
            | zero => rfl
            | succ k => rw [hsub] at hs0; simp [Nat.mul_eq_zero] at hs0
          omega
        · have : digitAt B n0 i - digitAt B (n0 + D) i = 0 := by
            cases hsub : digitAt B n0 i - digitAt B (n0 + D) i with
            | zero => rfl
            | succ k => rw [hsub] at hs0; simp [Nat.mul_eq_zero] at hs0
          omega
      simp only [inDigitBox, Bool.and_eq_true, decide_eq_true_eq] at h0 h1
      have heq := digits_eq_imp_eq (B := B) (by dsimp [B]; omega) d n0 (n0 + D) h0.1 h1.1 halleq
      omega
    · omega
  -- Sum the 5 coordinatewise identities over `i ∈ List.range d`!
  have hQ02 : Q0 + Q2 = 2 * Q1 + 2 * vSq := by
    unfold Q0 Q1 Q2 vSq sqNorm
    rw [← listSum_add, ← listSum_mul_const, ← listSum_mul_const, ← listSum_add]
    exact listSum_congr (fun i hi => (hcoord i (List.mem_range.mp hi)).1)
  have hQ13 : Q1 + Q3 = 2 * Q2 + 2 * vSq := by
    unfold Q1 Q2 Q3 vSq sqNorm
    rw [← listSum_add, ← listSum_mul_const, ← listSum_mul_const, ← listSum_add]
    exact listSum_congr (fun i hi => (hcoord i (List.mem_range.mp hi)).2.1)
  have hQ03 : Q0 + Q3 = Q1 + Q2 + 4 * vSq := by
    unfold Q0 Q1 Q2 Q3 vSq sqNorm
    rw [← listSum_add, ← listSum_add, ← listSum_mul_const, ← listSum_add]
    exact listSum_congr (fun i hi => (hcoord i (List.mem_range.mp hi)).2.2.1)
  have h203 : 2 * Q0 + Q3 = 3 * Q1 + 6 * vSq := by
    unfold Q0 Q1 Q3 vSq sqNorm
    rw [← listSum_mul_const, ← listSum_add, ← listSum_mul_const, ← listSum_mul_const, ← listSum_add]
    exact listSum_congr (fun i hi => (hcoord i (List.mem_range.mp hi)).2.2.2.1)
  have h023 : Q0 + 2 * Q3 = 3 * Q2 + 6 * vSq := by
    unfold Q0 Q2 Q3 vSq sqNorm
    rw [← listSum_mul_const, ← listSum_add, ← listSum_mul_const, ← listSum_mul_const, ← listSum_add]
    exact listSum_congr (fun i hi => (hcoord i (List.mem_range.mp hi)).2.2.2.2)
  -- Nonnegativity `vSq = 1` jump: unique coordinate `k` moves by `±1`, so `|Q3 - Q0| ≥ 9`!
  have hv1 : vSq = 1 → Q0 + 9 ≤ Q3 ∨ Q3 + 9 ≤ Q0 := by
    intro hv_eq
    have hex : ∃ k < d, stepSq (digitAt B n0 k) (digitAt B (n0 + D) k) = 1 ∧
        ∀ i < d, i ≠ k → stepSq (digitAt B n0 i) (digitAt B (n0 + D) i) = 0 := by
      have aux : ∀ (l : List Nat) (f : Nat → Nat), l.Nodup → listSum l f = 1 →
          ∃ k ∈ l, f k = 1 ∧ ∀ i ∈ l, i ≠ k → f i = 0 := by
        intro l f hnd hsum; induction l with
        | nil => simp [listSum_nil] at hsum
        | cons a as ih =>
          rw [listSum_cons] at hsum
          obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
          by_cases hfa : f a = 1
          · have hrest0 : listSum as f = 0 := by omega
            refine ⟨a, List.mem_cons_self .., hfa, fun i hi hne => ?_⟩
            rcases List.mem_cons.mp hi with rfl | hi'
            · exact absurd rfl hne
            · have hle : f i ≤ listSum as f := by
                have aux_le : ∀ (l : List Nat), i ∈ l → f i ≤ listSum l f := by
                  intro l hl; induction l with
                  | nil => cases hl
                  | cons b bs ihb =>
                    rw [listSum_cons]; rcases List.mem_cons.mp hl with rfl | h'
                    · omega
                    · have := ihb h'; omega
                exact aux_le as hi'
              omega
          · have hfa0 : f a = 0 := by omega
            obtain ⟨k, hk, hfk, hoth⟩ := ih hnd' (by omega)
            refine ⟨k, List.mem_cons_of_mem a hk, hfk, fun i hi hne => ?_⟩
            rcases List.mem_cons.mp hi with rfl | hi'
            · exact hfa0
            · exact hoth i hi' hne
      obtain ⟨k, hk_m, hk1, hoth⟩ := aux (List.range d) _ List.nodup_range hv_eq
      exact ⟨k, List.mem_range.mp hk_m, hk1, fun i hi hne => hoth i (List.mem_range.mpr hi) hne⟩
    obtain ⟨k, hk_lt, hk1, hoth⟩ := hex
    -- At every `i ≠ k`, `digitAt B n0 i = digitAt B (n0 + 3 * D) i`!
    have heq_oth : ∀ i < d, i ≠ k → digitAt B n0 i = digitAt B (n0 + 3 * D) i := by
      intro i hi hne
      have hs0 := hoth i hi hne
      have h01 : digitAt B n0 i = digitAt B (n0 + D) i := by
        unfold stepSq at hs0; split at hs0
        · cases hsub : digitAt B (n0 + D) i - digitAt B n0 i with
          | zero => omega
          | succ r => rw [hsub] at hs0; simp [Nat.mul_eq_zero] at hs0
        · cases hsub : digitAt B n0 i - digitAt B (n0 + D) i with
          | zero => omega
          | succ r => rw [hsub] at hs0; simp [Nat.mul_eq_zero] at hs0
      have h12 := hc1 i hi; have h23 := hc2 i hi; omega
    -- At coordinate `k`, either `x3 = x0 + 3` (`x3^2 ≥ x0^2 + 9`) or `x0 = x3 + 3` (`x0^2 ≥ x3^2 + 9`)!
    have hk_step : digitAt B n0 k * digitAt B n0 k + 9 ≤ digitAt B (n0 + 3 * D) k * digitAt B (n0 + 3 * D) k ∨
        digitAt B (n0 + 3 * D) k * digitAt B (n0 + 3 * D) k + 9 ≤ digitAt B n0 k * digitAt B n0 k := by
      have h12 := hc1 k hk_lt; have h23 := hc2 k hk_lt
      have hsq1 : ∀ v : Nat, v * v = 1 → v = 1 := by
        intro v hv
        match v with
        | 0 => simp at hv
        | 1 => rfl
        | r + 2 => rw [Nat.succ_mul, Nat.mul_succ] at hv; omega
      unfold stepSq at hk1; split at hk1
      · have hdiff1 : digitAt B (n0 + D) k - digitAt B n0 k = 1 := hsq1 _ hk1
        have hx3 : digitAt B (n0 + 3 * D) k = digitAt B n0 k + 3 := by omega
        left; rw [hx3, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      · have hdiff1 : digitAt B n0 k - digitAt B (n0 + D) k = 1 := hsq1 _ hk1
        have hx0 : digitAt B n0 k = digitAt B (n0 + 3 * D) k + 3 := by omega
        right; rw [hx0, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    -- Lift the single-coordinate jump of `≥ 9` to `Q0` vs `Q3`!
    have hlift : ∀ (f g : Nat → Nat), (∀ i < d, i ≠ k → f i = g i) → f k + 9 ≤ g k →
        listSum (List.range d) f + 9 ≤ listSum (List.range d) g := by
      intro f g heq hkg
      have hsplit : listSum (List.range d) (fun i => f i + if i == k then 9 else 0) ≤ listSum (List.range d) g :=
        listSum_le_congr (fun i hi => by
          have hilt := List.mem_range.mp hi
          by_cases hik : i = k
          · subst hik; simpa using hkg
          · simp [beq_false_of_ne hik, heq i hilt hik])
      rw [listSum_add] at hsplit
      have h9 : listSum (List.range d) (fun i => if i == k then 9 else 0) = 9 :=
        listSum_range_beq_val d k 9 hk_lt
      omega
    rcases hk_step with hup | hdn
    · exact Or.inl (hlift _ _ (fun i hi hne => by rw [heq_oth i hi hne]) hup)
    · exact Or.inr (hlift _ _ (fun i hi hne => by rw [heq_oth i hi hne]) hdn)
  exact ⟨hvSq_pos, hQ02, hQ13, hQ03, h203, h023, hv1⟩

/-! ### Headline Direct-4-AP Theorems (Targets 1–4) -/

/-- **Target 1 (`quadSphere_4AP_free`):**
    For EVERY `b ≥ 2`, `d ≥ 1`, and ANY threshold `R : Nat`, the Quadruple-Sphere Shell
    `{R, R + 1, R + 2, R + 3}` in `{0, ..., b - 1}^d` (base `2 * b - 1`) is strictly 4-AP-free! -/
theorem quadSphere_4AP_free (b d R : Nat) (hb : 2 ≤ b) :
    Is4APFree (quadSphereBool b d R) := by
  intro a D hD ⟨h0, h1, h2, h3⟩
  simp only [quadSphereBool, shellBool, Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2 h3
  have ⟨hv1, _, _, hQ03, _, _, hjump⟩ := sqNorm_4AP_algebra hb hD h0.1 h1.1 h2.1 h3.1
  by_cases hv_eq1 : listSum (List.range d) (fun i => stepSq (digitAt (2 * b - 1) a i) (digitAt (2 * b - 1) (a + D) i)) = 1
  · rcases hjump hv_eq1 with hup | hdn <;> omega
  · -- `vSq ≥ 2` ⇒ `Q0 + Q3 = Q1 + Q2 + 4 * vSq ≥ 2 * R + 8`, contradicting `Q0, Q3 ≤ R + 3`!
    omega

/-- **Target 2 (`quadSphere_4AP_sharp_and_allows_3AP`):**
    (a) At `b = 4, d = 2, R = 1` (base 7), the 4-AP-free Quadruple-Sphere Shell CONTAINS the nontrivial 3-AP `(2, 8, 14)`.
    (b) At `b = 4, d = 2, R = 5` (base 7), the width-5 shell `{5, 6, 7, 8, 9}` CONTAINS the nontrivial 4-AP `(3, 9, 15, 21)`,
        proving shell width `4` is EXACTLY SHARP! -/
theorem quadSphere_4AP_sharp_and_allows_3AP :
    (Is4APFree (quadSphereBool 4 2 1) ∧
     quadSphereBool 4 2 1 2 = true ∧ quadSphereBool 4 2 1 8 = true ∧ quadSphereBool 4 2 1 14 = true) ∧
    (shellBool 4 2 5 5 3 = true ∧ shellBool 4 2 5 5 9 = true ∧
     shellBool 4 2 5 5 15 = true ∧ shellBool 4 2 5 5 21 = true) := by
  refine ⟨⟨quadSphere_4AP_free 4 2 1 (by decide), by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Exact cardinality of the Behrend digit box `{0, ..., b - 1}^d` in `[0, (2 * b - 1)^d)` is `b ^ d`. -/
theorem countBelow_inDigitBox (b : Nat) (hb : 2 ≤ b) :
    ∀ d : Nat, countBelow ((2 * b - 1) ^ d) (inDigitBox b d) = b ^ d := by
  intro d
  let B := 2 * b - 1
  induction d with
  | zero => simp [countBelow, inDigitBox, listSum_cons, listSum_nil]
  | succ m ih =>
    unfold countBelow
    have hpow : B ^ (m + 1) = B ^ m * B := Nat.pow_succ B m
    rw [hpow]
    -- Partition `[0, B^m * B)` by quotient `q < B^m` and remainder `r < B` (`n = q * B + r`)!
    have hmul_sum : ∀ k c (f : Nat → Nat),
        listSum (List.range (k * c)) f = listSum (List.range k) (fun q => listSum (List.range c) (fun r => f (q * c + r))) := by
      intro k c f; induction k with
      | zero => simp [listSum_nil]
      | succ t iht =>
        rw [Nat.succ_mul]
        have hadd : ∀ u v (g : Nat → Nat), listSum (List.range (u + v)) g = listSum (List.range u) g + listSum (List.range v) (fun j => g (u + j)) := by
          intro u v g; induction v with
          | zero => simp [listSum_nil]
          | succ s ihs => rw [← Nat.add_assoc, listSum_range_succ, listSum_range_succ, ihs, Nat.add_assoc]
        rw [hadd, listSum_range_succ, iht]
    rw [hmul_sum (B ^ m) B]
    have hinner : ∀ q ∈ List.range (B ^ m),
        listSum (List.range B) (fun r => if inDigitBox b (m + 1) (q * B + r) = true then 1 else 0) =
        if inDigitBox b m q = true then b else 0 := by
      intro q hq
      have hq_lt := List.mem_range.mp hq
      have hB_pos : 0 < B := by dsimp [B]; omega
      have hiff : ∀ r < B, inDigitBox b (m + 1) (q * B + r) = (inDigitBox b m q && decide (r < b)) := by
        intro r hr
        have hlt_pow : q * B + r < B ^ (m + 1) := by
          have h1 : (q + 1) * B ≤ B ^ m * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.succ_mul] at h1; rw [Nat.pow_succ]; omega
        have hdiv : (q * B + r) / B = q := by
          rw [Nat.mul_comm q B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : (q * B + r) % B = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        change (decide (q * B + r < B ^ (m + 1)) && (List.range (m + 1)).all (fun i => decide (digitAt B (q * B + r) i < b))) =
            ((decide (q < B ^ m) && (List.range m).all (fun i => decide (digitAt B q i < b))) && decide (r < b))
        simp only [hlt_pow, hq_lt, decide_true, Bool.true_and]
        have hhead : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
          intro k; induction k with
          | zero => rfl
          | succ t iht =>
            conv => lhs; rw [List.range_succ, iht]
            conv => rhs; rw [List.range_succ (n := t), List.map_append]
            rfl
        rw [hhead m, List.all_cons, List.all_map]
        have hd0 : digitAt B (q * B + r) 0 = r := by simpa [digitAt] using hmod
        have hds : (List.range m).all ((fun i => decide (digitAt B (q * B + r) i < b)) ∘ (· + 1)) =
            (List.range m).all (fun i => decide (digitAt B q i < b)) := by
          have aux : ∀ (l : List Nat) (p1 p2 : Nat → Bool), (∀ x ∈ l, p1 x = p2 x) → l.all p1 = l.all p2 := by
            intro l p1 p2 heq; induction l with
            | nil => rfl
            | cons a as ihl => rw [List.all_cons, List.all_cons, heq a (List.mem_cons_self ..), ihl (fun y hy => heq y (List.mem_cons_of_mem a hy))]
          exact aux (List.range m) _ _ (fun i _ => by simp only [Function.comp, digitAt_succ, hdiv])
        rw [hd0, hds, Bool.and_comm]
      rw [listSum_congr (fun r hr => by rw [hiff r (List.mem_range.mp hr)])]
      cases hqm : inDigitBox b m q with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [listSum_const, Nat.mul_zero]
      | true =>
        simp only [Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        have hB_split : B = b + (B - b) := by dsimp [B]; omega
        have hadd : ∀ u v (g : Nat → Nat), listSum (List.range (u + v)) g = listSum (List.range u) g + listSum (List.range v) (fun j => g (u + j)) := by
          intro u v g; induction v with
          | zero => simp [listSum_nil]
          | succ s ihs => rw [← Nat.add_assoc, listSum_range_succ, listSum_range_succ, ihs, Nat.add_assoc]
        rw [hB_split, hadd]
        have h1 : listSum (List.range b) (fun r => if r < b then 1 else 0) = b := by
          rw [listSum_congr (g := fun _ => 1) (fun r hr => by simp [List.mem_range.mp hr]), listSum_const, List.length_range, Nat.mul_one]
        have h2 : listSum (List.range (B - b)) (fun j => if b + j < b then 1 else 0) = 0 := by
          rw [listSum_congr (g := fun _ => 0) (fun j _ => by simp [show ¬ (b + j < b) by omega]), listSum_const, Nat.mul_zero]
        omega
    rw [listSum_congr hinner]
    have hmul_b : listSum (List.range (B ^ m)) (fun q => if inDigitBox b m q = true then b else 0) =
        b * countBelow (B ^ m) (inDigitBox b m) := by
      unfold countBelow; rw [← listSum_mul_const]
      exact listSum_congr (fun q _ => by cases inDigitBox b m q <;> simp)
    rw [hmul_b, ih, Nat.pow_succ, Nat.mul_comm]

/-- **Target 3 (`quadSphere_4x_pigeonhole_lower`):**
    For EVERY `b ≥ 2` and `d ≥ 1`, there exists `R` such that the Quadruple-Sphere Shell
    `quadSphereBool b d R` is 4-AP-free inside `[0, (2 * b - 1)^d)` AND achieves the exact
    **4x single-sphere Behrend density lower bound**:
    `4 * b ^ d ≤ (d * (b - 1) ^ 2 + 4) * countBelow ((2 * b - 1) ^ d) (quadSphereBool b d R)`. -/
theorem quadSphere_4x_pigeonhole_lower (b d : Nat) (hb : 2 ≤ b) (_hd : 1 ≤ d) :
    ∃ R : Nat,
      Is4APFree (quadSphereBool b d R) ∧
      4 * b ^ d ≤ (d * (b - 1) ^ 2 + 4) * countBelow ((2 * b - 1) ^ d) (quadSphereBool b d R) := by
  let B := 2 * b - 1
  let M := d * (b - 1) ^ 2
  let K := M / 4 + 1
  have hsq_le : ∀ n, inDigitBox b d n = true → sqNorm B d n ≤ M := by
    intro n hn
    simp only [inDigitBox, Bool.and_eq_true, decide_eq_true_eq] at hn
    unfold sqNorm
    have hle : listSum (List.range d) (fun i => digitAt B n i * digitAt B n i) ≤
        listSum (List.range d) (fun _ => (b - 1) ^ 2) :=
      listSum_le_congr (fun i hi => by
        have hilt : digitAt B n i < b := of_decide_eq_true (List.all_eq_true.mp hn.2 i hi)
        have h1 : digitAt B n i ≤ b - 1 := by omega
        have h2 : digitAt B n i * digitAt B n i ≤ (b - 1) * (b - 1) := Nat.mul_le_mul h1 h1
        simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h2)
    rw [listSum_const, List.length_range] at hle; exact hle
  -- Partition `inDigitBox b d` into `K` disjoint quadruple-sphere shells `R = 4 * q` (`q < K`)!
  have hsum_shells : listSum (List.range K) (fun q => countBelow (B ^ d) (quadSphereBool b d (4 * q))) = b ^ d := by
    unfold countBelow; rw [listSum_range_swap]
    have hinner : ∀ n ∈ List.range (B ^ d),
        listSum (List.range K) (fun q => if quadSphereBool b d (4 * q) n = true then 1 else 0) =
        if inDigitBox b d n = true then 1 else 0 := by
      intro n _
      cases hbox : inDigitBox b d n with
      | false =>
        simp only [quadSphereBool, shellBool, hbox, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [listSum_const, Nat.mul_zero]
      | true =>
        simp only [quadSphereBool, shellBool, hbox, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        let q0 := sqNorm B d n / 4
        have hq0_lt : q0 < K := by have := hsq_le n hbox; dsimp [q0, K]; omega
        have hcon : listSum (List.range K) (fun q => if 4 * q ≤ sqNorm B d n ∧ sqNorm B d n < 4 * q + 4 then 1 else 0) =
            listSum (List.range K) (fun q => if q == q0 then 1 else 0) :=
          listSum_congr (fun q _ => by
            by_cases heq : q = q0
            · subst heq; simp [q0]; omega
            · simp [beq_false_of_ne heq, show ¬ (4 * q ≤ sqNorm B d n ∧ sqNorm B d n < 4 * q + 4) by dsimp [q0] at heq; omega])
        rw [hcon]
        exact listSum_range_beq_val K q0 1 hq0_lt
    rw [listSum_congr hinner]
    exact countBelow_inDigitBox b hb d
  -- Pigeonhole over `List.range K`!
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hpig : ∃ q ∈ List.range K, b ^ d ≤ K * countBelow (B ^ d) (quadSphereBool b d (4 * q)) := by
    by_cases hex : ∃ q ∈ List.range K, b ^ d ≤ K * countBelow (B ^ d) (quadSphereBool b d (4 * q))
    · exact hex
    · exfalso
      have hlt : ∀ q ∈ List.range K, K * countBelow (B ^ d) (quadSphereBool b d (4 * q)) < b ^ d := by
        intro q hq; by_cases hge : b ^ d ≤ K * countBelow (B ^ d) (quadSphereBool b d (4 * q))
        · exact absurd ⟨q, hq, hge⟩ hex
        · omega
      have hsum_mul : K * b ^ d = listSum (List.range K) (fun q => K * countBelow (B ^ d) (quadSphereBool b d (4 * q))) := by
        rw [listSum_mul_const, hsum_shells]
      have hbd_pos : 1 ≤ b ^ d := Nat.one_le_pow d b (by omega)
      have hsum_le : listSum (List.range K) (fun q => K * countBelow (B ^ d) (quadSphereBool b d (4 * q))) ≤ K * (b ^ d - 1) := by
        have h1 := listSum_le_congr (l := List.range K)
          (f := fun q => K * countBelow (B ^ d) (quadSphereBool b d (4 * q))) (g := fun _ => b ^ d - 1)
          (fun q hq => by have := hlt q hq; omega)
        rw [listSum_const, List.length_range] at h1; exact h1
      have hgap : K * (b ^ d - 1) + K = K * b ^ d := by
        conv => rhs; rw [show b ^ d = (b ^ d - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
  obtain ⟨q, _, hq_ge⟩ := hpig
  refine ⟨4 * q, quadSphere_4AP_free b d (4 * q) hb, ?_⟩
  have h4K : 4 * K ≤ M + 4 := by dsimp [K, M]; omega
  have h1 : 4 * b ^ d ≤ 4 * (K * countBelow (B ^ d) (quadSphereBool b d (4 * q))) := Nat.mul_le_mul_left 4 hq_ge
  have h2 : 4 * (K * countBelow (B ^ d) (quadSphereBool b d (4 * q))) =
      (4 * K) * countBelow (B ^ d) (quadSphereBool b d (4 * q)) := by rw [Nat.mul_assoc]
  have h3 : (4 * K) * countBelow (B ^ d) (quadSphereBool b d (4 * q)) ≤
      (M + 4) * countBelow (B ^ d) (quadSphereBool b d (4 * q)) := Nat.mul_le_mul_right _ h4K
  exact Nat.le_trans h1 (h2 ▸ h3)

/-- **Target 4 (`behrend_sphere_coloring_only_ABBA`):**
    On ANY nontrivial 4-AP `(a, a + D, a + 2 * D, a + 3 * D)` inside `{0, ..., b - 1}^d`
    (base `2 * b - 1`), if the squared-norm coloring `n ↦ sqNorm (2 * b - 1) d n` uses
    at most two colors `{u, v}`, then STRICTLY `Q0 = Q3 ∧ Q1 = Q2 ∧ Q1 < Q0` (pattern `ABBA` ONLY)! -/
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
    sqNorm (2 * b - 1) d (a + D) < sqNorm (2 * b - 1) d a := by
  have ⟨hv1, hQ02, hQ13, hQ03, h203, h023, _⟩ := sqNorm_4AP_algebra hb hD h0 h1 h2 h3
  rcases hu0 with e0 | e0 <;> rcases hu1 with e1 | e1 <;> rcases hu2 with e2 | e2 <;> rcases hu3 with e3 | e3 <;> omega

end Erdos160Direct4AP
