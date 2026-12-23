import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Step (1) of Theorem 6: the propagator is nearly constant

Kernels on a finite set with weights `m`.  `G₀` is the reference propagator, `G` the propagator with the extra term
`A/2 ∑ m χ²` in the exponent, `A = 2 - M²`.  The only inputs are the inequalities (SL) and (D) and properties of `G₀`:

* `up`: `∑ G₀(x,z) m_z ≤ 1`, and `row`: `|2 ∑ G₀(x,z) m_z - 1| ≤ ρ x`, where `∑ m ρ ≤ e V`.  The defect `ρ` need not be small at
  every point, because near the boundary of a box with free boundary conditions it is not;
* `three`: the threefold product of `G₀` is at most `B`;
* `gap` (only for `l1_close`): the spectral gap of `2 G₀` in `L¹`.

All bounds are explicit.  `Q = ∑ m G₀²` is the quantity of order `log(1/a)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Propagator

variable {ι : Type*} [Fintype ι]

/-- Product of kernels with respect to the weights `m`. -/
def cmp (m : ι → ℝ) (F G : ι → ι → ℝ) (x y : ι) : ℝ := ∑ z, m z * (F x z * G z y)

lemma cmp_assoc (m : ι → ℝ) (F G H : ι → ι → ℝ) (x y : ι) : cmp m F (cmp m G H) x y = cmp m (cmp m F G) H x y := by
  simp only [cmp, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- What is used about the reference propagator `G₀` and about `G`. -/
structure Data (m : ι → ℝ) (G0 G : ι → ι → ℝ) (ρ : ι → ℝ) (lam A e B : ℝ) : Prop where
  m0 : ∀ x, 0 ≤ m x
  lam0 : 0 ≤ lam
  A0 : 0 ≤ A
  A3 : A ≤ 3
  B0 : 0 ≤ B
  p0 : ∀ x y, 0 ≤ G0 x y
  p : ∀ x y, 0 ≤ G x y
  s0 : ∀ x y, G0 x y = G0 y x
  s : ∀ x y, G x y = G y x
  up : ∀ x, ∑ z, m z * G0 x z ≤ 1
  row : ∀ x, |2 * ∑ z, m z * G0 x z - 1| ≤ ρ x
  small : ∑ x, m x * ρ x ≤ e * ∑ x, m x
  three : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ B
  sl : ∀ x y, G x y ≤ G0 x y + A * cmp m G0 G x y
  d : ∀ x y, G0 x y + A * cmp m G0 G x y - G x y
    ≤ lam * ∑ w, m w * (G0 x w * (A * cmp m G0 G w w) * (G0 w y + A * cmp m G0 G w y + 2 * G w y))

/-- `∑ m G(·, y)`. -/
def bar (m : ι → ℝ) (G : ι → ι → ℝ) (y : ι) : ℝ := ∑ x, m x * G x y
/-- `∑∑ m m G = V² σ²`. -/
def tot (m : ι → ℝ) (G : ι → ι → ℝ) : ℝ := ∑ y, m y * bar m G y
/-- `∑∑ m m G₀²`. -/
def Qq (m : ι → ℝ) (G0 : ι → ι → ℝ) : ℝ := ∑ w, m w * cmp m G0 G0 w w
/-- The total defect of (SL). -/
def def1 (m : ι → ℝ) (G0 G : ι → ι → ℝ) (A : ℝ) : ℝ :=
  ∑ y, m y * ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y)
/-- Bound for `bar`. -/
def gam (B S : ℝ) : ℝ := 13 + 27 * B * S

namespace Data

variable {m : ι → ℝ} {G0 G : ι → ι → ℝ} {ρ : ι → ℝ} {lam A e B : ℝ} (D : Data m G0 G ρ lam A e B)
include D

lemma R0 (x : ι) : 0 ≤ ∑ z, m z * G0 x z := sum_nonneg fun z _ => mul_nonneg (D.m0 z) (D.p0 x z)
lemma R1 (x : ι) : ∑ z, m z * G0 x z ≤ 1 := D.up x
lemma rho0 (x : ι) : 0 ≤ ρ x := (abs_nonneg _).trans (D.row x)
lemma Rs (x : ι) : ∑ z, m z * G0 z x = ∑ z, m z * G0 x z := sum_congr rfl fun z _ => by rw [D.s0]
lemma bar_symm (y : ι) : ∑ x, m x * G y x = bar m G y := sum_congr rfl fun x _ => by rw [D.s]
lemma bar0 (y : ι) : 0 ≤ bar m G y := sum_nonneg fun x _ => mul_nonneg (D.m0 x) (D.p x y)
lemma tot0 : 0 ≤ tot m G := sum_nonneg fun x _ => mul_nonneg (D.m0 x) (D.bar0 x)
lemma V0 : 0 ≤ ∑ x, m x := sum_nonneg fun x _ => D.m0 x

/-- `cmp G₀` is monotone. -/
lemma mono {F H : ι → ι → ℝ} (h : ∀ x y, F x y ≤ H x y) (x y : ι) : cmp m G0 F x y ≤ cmp m G0 H x y :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z y) (D.p0 x z)) (D.m0 z)

lemma pos {F : ι → ι → ℝ} (h : ∀ x y, 0 ≤ F x y) (x y : ι) : 0 ≤ cmp m G0 F x y :=
  sum_nonneg fun z _ => mul_nonneg (D.m0 z) (mul_nonneg (D.p0 x z) (h z y))

/-- `cmp G₀` does not increase a bound that is uniform in the first variable. -/
lemma sup {F : ι → ι → ℝ} {y : ι} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, F x y ≤ c) (x : ι) : cmp m G0 F x y ≤ c := by
  calc _ ≤ ∑ z, m z * (G0 x z * c) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (D.p0 x z)) (D.m0 z)
    _ = (∑ z, m z * G0 x z) * c := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by nlinarith [D.R1 x]

/-- Row sums of `cmp G₀ F`. -/
lemma rowsum {F : ι → ι → ℝ} (h0 : ∀ x y, 0 ≤ F x y) (h : ∀ x, ∑ y, m y * F x y ≤ 1) (x : ι) :
    ∑ y, m y * cmp m G0 F x y ≤ 1 := by
  calc _ = ∑ z, m z * (G0 x z * ∑ y, m y * F z y) := by
        simp only [cmp, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, m z * (G0 x z * 1) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (D.p0 x z)) (D.m0 z)
    _ ≤ 1 := by simpa using D.R1 x

/-- The part of the bound on `G` that does not involve `σ²`. -/
lemma iter (x y : ι) : G x y ≤ G0 x y + A * cmp m G0 G0 x y + A ^ 2 * cmp m G0 (cmp m G0 G0) x y + A ^ 3 * (B * bar m G y) := by
  have a := D.A0
  have l : ∀ (F H : ι → ι → ℝ) (x y : ι), cmp m G0 (fun x y => F x y + A * H x y) x y
      = cmp m G0 F x y + A * cmp m G0 H x y := fun F H x y => by
    simp only [cmp, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h1 : ∀ x y, cmp m G0 G x y ≤ cmp m G0 G0 x y + A * cmp m G0 (cmp m G0 G) x y := fun x y =>
    (D.mono D.sl x y).trans_eq (l _ _ x y)
  have h2 : ∀ x y, cmp m G0 (cmp m G0 G) x y ≤ cmp m G0 (cmp m G0 G0) x y + A * cmp m G0 (cmp m G0 (cmp m G0 G)) x y := fun x y =>
    (D.mono h1 x y).trans_eq (l _ _ x y)
  have h3 : cmp m G0 (cmp m G0 (cmp m G0 G)) x y ≤ B * bar m G y := by
    have e1 : cmp m G0 (cmp m G0 (cmp m G0 G)) x y = cmp m (cmp m G0 (cmp m G0 G0)) G x y := by
      rw [← cmp_assoc]
      exact sum_congr rfl fun z _ => by rw [cmp_assoc]
    rw [e1, bar, mul_sum]
    exact sum_le_sum fun z _ => by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.three x z) (D.p z y)) (D.m0 z)
      linarith
  have i1 := D.sl x y
  have i2 := mul_le_mul_of_nonneg_left (h1 x y) a
  have i3 := mul_le_mul_of_nonneg_left (h2 x y) (pow_nonneg a 2)
  have i4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg a 3)
  nlinarith

lemma pow_bounds : A ^ 2 ≤ 9 ∧ A ^ 3 ≤ 27 ∧ A ^ 4 ≤ 81 := by
  have a := D.A0; have b := D.A3
  refine ⟨?_, ?_, ?_⟩
  · calc A ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ a b 2
      _ = 9 := by norm_num
  · calc A ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ a b 3
      _ = 27 := by norm_num
  · calc A ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ a b 4
      _ = 81 := by norm_num

lemma P2 (x y : ι) : 0 ≤ cmp m G0 G0 x y := D.pos D.p0 x y
lemma P3 (x y : ι) : 0 ≤ cmp m G0 (cmp m G0 G0) x y := D.pos D.P2 x y

/-- The simplified pointwise bound. -/
lemma G_le (x y : ι) : G x y ≤ G0 x y + 3 * cmp m G0 G0 x y + 9 * cmp m G0 (cmp m G0 G0) x y + 27 * (B * bar m G y) := by
  obtain ⟨a2, a3, -⟩ := D.pow_bounds
  have h := D.iter x y
  have i1 := mul_le_mul_of_nonneg_right D.A3 (D.P2 x y)
  have i2 := mul_le_mul_of_nonneg_right a2 (D.P3 x y)
  have i3 := mul_le_mul_of_nonneg_right a3 (mul_nonneg D.B0 (D.bar0 y))
  linarith

/-- `∑ m G(·,y) ≤ C (1 + σ²)`. -/
lemma bar_le (y : ι) : bar m G y ≤ gam B (tot m G) := by
  rw [← D.bar_symm y]
  have r1 : ∀ x, ∑ y, m y * G0 x y ≤ 1 := D.R1
  have r2 := D.rowsum D.p0 r1
  have r3 := D.rowsum D.P2 r2
  calc _ ≤ ∑ x, m x * (G0 y x + 3 * cmp m G0 G0 y x + 9 * cmp m G0 (cmp m G0 G0) y x + 27 * (B * bar m G x)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (D.G_le y x) (D.m0 x)
    _ = ∑ x, m x * G0 y x + 3 * ∑ x, m x * cmp m G0 G0 y x + 9 * ∑ x, m x * cmp m G0 (cmp m G0 G0) y x + 27 * B * tot m G := by
        simp only [tot, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by unfold gam; linarith [r1 y, r2 y, r3 y]

lemma gam0 : 13 ≤ gam B (tot m G) := by
  unfold gam; have := mul_nonneg D.B0 D.tot0; linarith

/-- The defect, weighted with `bar`. -/
lemma rho_bar : ∑ x, m x * (ρ x * bar m G x) ≤ e * (∑ x, m x) * gam B (tot m G) := by
  have g0 : 0 ≤ gam B (tot m G) := by
    unfold gam; have := mul_nonneg D.B0 D.tot0; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.small g0)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_left (D.bar_le x) (mul_nonneg (D.m0 x) (D.rho0 x))
  linarith

/-- `(G₀ G)(w, w)`. -/
lemma diag_le (w : ι) : cmp m G0 G w w ≤ cmp m G0 G0 w w + B * (12 + 27 * gam B (tot m G)) := by
  have g0 := D.gam0
  have hc : 0 ≤ B * (3 + 9 + 27 * gam B (tot m G)) := mul_nonneg D.B0 (by linarith)
  have s3 : cmp m G0 (cmp m G0 (cmp m G0 G0)) w w ≤ B := D.sup D.B0 (fun x => D.three x w) w
  calc _ ≤ ∑ z, m z * (G0 w z * (G0 z w + 3 * cmp m G0 G0 z w + 9 * cmp m G0 (cmp m G0 G0) z w + 27 * (B * bar m G w))) :=
        D.mono D.G_le w w
    _ = cmp m G0 G0 w w + 3 * cmp m G0 (cmp m G0 G0) w w + 9 * cmp m G0 (cmp m G0 (cmp m G0 G0)) w w
          + 27 * (B * bar m G w) * ∑ z, m z * G0 w z := by
        simp only [cmp, mul_sum, ← sum_add_distrib, mul_add]
        refine sum_congr rfl fun z _ => ?_
        congr 1
        · congr 1
          · congr 1
            exact sum_congr rfl fun _ _ => by ring
          · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        · ring
    _ ≤ _ := by
        have b1 : B * bar m G w ≤ B * gam B (tot m G) := mul_le_mul_of_nonneg_left (D.bar_le w) D.B0
        have b2 : 27 * (B * bar m G w) * ∑ z, m z * G0 w z ≤ 27 * (B * bar m G w) * 1 :=
          mul_le_mul_of_nonneg_left (D.R1 w) (by have := mul_nonneg D.B0 (D.bar0 w); linarith)
        linarith [D.three w w]

lemma def0 (x y : ι) : 0 ≤ G0 x y + A * cmp m G0 G x y - G x y := by linarith [D.sl x y]

lemma def1_nonneg : 0 ≤ def1 m G0 G A :=
  sum_nonneg fun y _ => mul_nonneg (D.m0 y) (sum_nonneg fun x _ => mul_nonneg (D.m0 x) (D.def0 x y))

lemma sum_cmp (y : ι) : ∑ x, m x * cmp m G0 G x y = ∑ z, m z * ((∑ x, m x * G0 z x) * G z y) := by
  simp only [cmp, mul_sum, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [D.s0 x z]; ring

/-- **The total defect** is of order `λ (1 + σ²)(1 + σ² + log(1/a))`. -/
theorem def1_le : def1 m G0 G A
    ≤ 3 * lam * (1 + 5 * gam B (tot m G)) * (Qq m G0 + (∑ x, m x) * (B * (12 + 27 * gam B (tot m G)))) := by
  set g := gam B (tot m G) with hg
  have g0 : 13 ≤ g := D.gam0
  set k := fun w => A * cmp m G0 G w w with hk
  have k0 : ∀ w, 0 ≤ k w := fun w => mul_nonneg D.A0 (D.pos D.p w w)
  have kle : ∀ w, k w ≤ 3 * (cmp m G0 G0 w w + B * (12 + 27 * g)) := fun w =>
    mul_le_mul D.A3 (D.diag_le w) (D.pos D.p w w) (by norm_num)
  -- the last bracket, summed over `y`
  have col : ∀ w, ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y) ≤ 1 + 5 * g := fun w => by
    have e1 : ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y)
        = ∑ y, m y * G0 w y + A * ∑ z, m z * (G0 w z * bar m G z) + 2 * bar m G w := by
      have : ∑ y, m y * cmp m G0 G w y = ∑ z, m z * (G0 w z * bar m G z) := by
        simp only [cmp, mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← D.bar_symm z, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [← this, ← D.bar_symm w]
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have e2 : ∑ z, m z * (G0 w z * bar m G z) ≤ g :=
      D.sup (F := fun z _ => bar m G z) (y := w) (by linarith) (fun z => D.bar_le z) w
    have e3 : 0 ≤ ∑ z, m z * (G0 w z * bar m G z) := sum_nonneg fun z _ => mul_nonneg (D.m0 z) (mul_nonneg (D.p0 w z) (D.bar0 z))
    rw [e1]
    have := mul_le_mul D.A3 e2 e3 (by norm_num)
    linarith [D.R1 w, D.bar_le w]
  have col0 : ∀ w y, 0 ≤ G0 w y + A * cmp m G0 G w y + 2 * G w y := fun w y => by
    have := mul_nonneg D.A0 (D.pos D.p w y); linarith [D.p0 w y, D.p w y]
  calc _ ≤ ∑ y, m y * ∑ x, m x * (lam * ∑ w, m w * (G0 x w * k w * (G0 w y + A * cmp m G0 G w y + 2 * G w y))) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (D.d x y) (D.m0 x)) (D.m0 y)
    _ = lam * ∑ w, m w * ((∑ x, m x * G0 x w) * k w * ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y)) := by
        have s1 : ∀ y, ∑ x, m x * (lam * ∑ w, m w * (G0 x w * k w * (G0 w y + A * cmp m G0 G w y + 2 * G w y)))
            = lam * ∑ w, m w * ((∑ x, m x * G0 x w) * k w * (G0 w y + A * cmp m G0 G w y + 2 * G w y)) := fun y => by
          simp only [mul_sum, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        simp only [s1]
        rw [mul_sum, sum_congr rfl fun y _ => by rw [mul_left_comm, mul_sum], ← mul_sum, sum_comm, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        congr 1
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ lam * ∑ w, m w * (1 * (3 * (cmp m G0 G0 w w + B * (12 + 27 * g))) * (1 + 5 * g)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (D.m0 w)) D.lam0
        have a1 : ∑ x, m x * G0 x w ≤ 1 := by rw [D.Rs]; exact D.R1 w
        have a0 : 0 ≤ ∑ x, m x * G0 x w := by rw [D.Rs]; exact D.R0 w
        exact mul_le_mul (mul_le_mul a1 (kle w) (k0 w) zero_le_one) (col w)
          (sum_nonneg fun y _ => mul_nonneg (D.m0 y) (col0 w y)) (mul_nonneg zero_le_one ((k0 w).trans (kle w)))
    _ = _ := by
        have : ∑ w, m w * (1 * (3 * (cmp m G0 G0 w w + B * (12 + 27 * g))) * (1 + 5 * g))
            = 3 * (1 + 5 * g) * (Qq m G0 + (∑ x, m x) * (B * (12 + 27 * g))) := by
          simp only [Qq, sum_mul, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        rw [this]; ring

/-- **The averaged equation**, `M² σ² = 1/V + errors`, multiplied by `V²`. -/
theorem ward : |(2 - A) * tot m G - ∑ x, m x| ≤ 2 * def1 m G0 G A + e * (∑ x, m x) * (1 + 3 * gam B (tot m G)) := by
  set R := fun z => ∑ x, m x * G0 z x with hR
  have ex : def1 m G0 G A = ∑ y, m y * R y + A * ∑ z, m z * (R z * bar m G z) - tot m G := by
    have h : ∀ y, ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) = R y + A * ∑ z, m z * (R z * G z y) - bar m G y := fun y => by
      rw [← D.sum_cmp y, show R y = ∑ z, m z * G0 z y from (D.Rs y).symm, bar]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    unfold def1
    simp only [h]
    have h2 : ∑ y, m y * ∑ z, m z * (R z * G z y) = ∑ z, m z * (R z * bar m G z) := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← D.bar_symm z, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [← h2, tot]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_add, mul_sub]
    refine sum_congr rfl fun _ _ => ?_
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  have r1 : |2 * ∑ y, m y * R y - ∑ x, m x| ≤ e * ∑ x, m x := by
    have : 2 * ∑ y, m y * R y - ∑ x, m x = ∑ y, m y * (2 * R y - 1) := by
      simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this]
    refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)) D.small
    rw [abs_mul, abs_of_nonneg (D.m0 y)]
    exact mul_le_mul_of_nonneg_left (D.row y) (D.m0 y)
  have r2 : |2 * ∑ z, m z * (R z * bar m G z) - tot m G| ≤ e * (∑ x, m x) * gam B (tot m G) := by
    have : 2 * ∑ z, m z * (R z * bar m G z) - tot m G = ∑ z, m z * ((2 * R z - 1) * bar m G z) := by
      simp only [tot, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this]
    refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)) D.rho_bar
    rw [abs_mul, abs_mul, abs_of_nonneg (D.m0 z), abs_of_nonneg (D.bar0 z)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.row z) (D.bar0 z)) (D.m0 z)
  have r3 : |A * (2 * ∑ z, m z * (R z * bar m G z) - tot m G)| ≤ 3 * (e * (∑ x, m x) * gam B (tot m G)) := by
    rw [abs_mul, abs_of_nonneg D.A0]
    exact mul_le_mul D.A3 r2 (abs_nonneg _) (by norm_num)
  have d0 := D.def1_nonneg
  rw [abs_le] at r1 r3 ⊢
  constructor <;> nlinarith

/-- **The propagator is nearly constant in `L¹`**, given the spectral gap of the reference propagator. -/
theorem l1_close {κ : ℝ} (k0 : 0 ≤ κ) (hV : 0 < ∑ x, m x)
    (gap : ∀ f : ι → ℝ, ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z|
      ≤ κ * (∑ x, m x * |f x - 2 * ∑ z, m z * (G0 x z * f z)| + ∑ x, m x * (ρ x * |f x|))) :
    ∑ y, m y * ∑ x, m x * |G x y - tot m G / (∑ z, m z) ^ 2|
      ≤ 2 * (κ * (∑ x, m x + def1 m G0 G A + |2 - A| * tot m G + e * (∑ x, m x) * gam B (tot m G))) := by
  set V := ∑ x, m x with hVd
  have one : ∀ y, ∑ x, m x * |G x y - bar m G y / V| ≤ κ * (∑ x, m x * G0 y x
      + ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) + |2 - A| * bar m G y + ∑ x, m x * (ρ x * G x y)) := fun y => by
    refine (gap fun x => G x y).trans (mul_le_mul_of_nonneg_left ?_ k0)
    have a1 : ∑ x, m x * (ρ x * |G x y|) = ∑ x, m x * (ρ x * G x y) := sum_congr rfl fun x _ => by rw [abs_of_nonneg (D.p x y)]
    have a2 : ∑ x, m x * |G x y - 2 * ∑ z, m z * (G0 x z * G z y)| ≤ ∑ x, m x * G0 y x
        + ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) + |2 - A| * bar m G y := by
      have c : ∑ x, m x * cmp m G0 G x y ≤ bar m G y := by
        rw [D.sum_cmp y]
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (D.m0 z)
        nlinarith [D.R1 z, D.p z y]
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left c (abs_nonneg (2 - A))))
      rw [← D.Rs y]
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have e1 : G x y - ∑ z, 2 * (m z * (G0 x z * G z y))
          = G0 x y + (-(2 - A) * cmp m G0 G x y) + -(G0 x y + A * cmp m G0 G x y - G x y) := by
        rw [← mul_sum]; unfold cmp; ring
      have t : |G x y - ∑ z, 2 * (m z * (G0 x z * G z y))|
          ≤ G0 x y + |2 - A| * cmp m G0 G x y + (G0 x y + A * cmp m G0 G x y - G x y) := by
        rw [e1]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_of_nonneg (D.p0 x y), abs_mul, abs_neg, abs_neg, abs_of_nonneg (D.pos D.p x y), abs_of_nonneg (D.def0 x y)]
      have := mul_le_mul_of_nonneg_left t (D.m0 x)
      nlinarith
    rw [a1]; linarith
  have first : ∑ y, m y * ∑ x, m x * |G x y - bar m G y / V| ≤ κ * (V + def1 m G0 G A + |2 - A| * tot m G + e * V * gam B (tot m G)) := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (one y) (D.m0 y)).trans ?_
    have r : ∑ y, m y * ∑ x, m x * G0 y x ≤ V :=
      sum_le_sum fun y _ => by nlinarith [D.R1 y, D.m0 y]
    have rb : ∑ y, m y * ∑ x, m x * (ρ x * G x y) ≤ e * V * gam B (tot m G) := by
      refine le_trans (le_of_eq ?_) D.rho_bar
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← D.bar_symm x, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e1 : ∑ y, m y * (κ * (∑ x, m x * G0 y x + ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) + |2 - A| * bar m G y
          + ∑ x, m x * (ρ x * G x y)))
        = κ * (∑ y, m y * ∑ x, m x * G0 y x + def1 m G0 G A + |2 - A| * tot m G + ∑ y, m y * ∑ x, m x * (ρ x * G x y)) := by
      unfold def1 tot
      rw [mul_sum (s := univ) (a := |2 - A|), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) k0
  have second : ∑ y, m y * ∑ x, m x * |bar m G y / V - tot m G / V ^ 2| ≤ ∑ y, m y * ∑ x, m x * |G x y - bar m G y / V| := by
    have s : ∀ y, ∑ x, m x * |bar m G y / V - tot m G / V ^ 2| = V * |bar m G y / V - tot m G / V ^ 2| := fun y => by
      rw [← sum_mul]
    have t : ∀ y, V * |bar m G y / V - tot m G / V ^ 2| ≤ ∑ x, m x * |G y x - bar m G x / V| := fun y => by
      have : V * (bar m G y / V - tot m G / V ^ 2) = ∑ x, m x * (G y x - bar m G x / V) := by
        have e1 : ∑ x, m x * (G y x - bar m G x / V) = bar m G y - tot m G / V := by
          rw [← D.bar_symm y, tot, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [e1]; field_simp
      rw [← abs_of_pos hV, ← abs_mul, abs_of_pos hV, this]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      rw [abs_mul, abs_of_nonneg (D.m0 x)]
    simp only [s]
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (t y) (D.m0 y)).trans (le_of_eq ?_)
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  calc _ ≤ ∑ y, m y * ∑ x, m x * |G x y - bar m G y / V| + ∑ y, m y * ∑ x, m x * |bar m G y / V - tot m G / V ^ 2| := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left (abs_sub_le (G x y) (bar m G y / V) (tot m G / V ^ 2)) (mul_nonneg (D.m0 y) (D.m0 x))
        linarith
    _ ≤ _ := by linarith

/-- **From `L¹` to `L²`.** -/
theorem l2_close {σ : ℝ} (hσ : 0 ≤ σ) : ∑ y, m y * ∑ x, m x * (G x y - σ) ^ 2
    ≤ 2 * (27 * B * gam B (tot m G) + σ) * (∑ y, m y * ∑ x, m x * |G x y - σ|) + 3 * Qq m G0 + 270 * B * ∑ x, m x := by
  set M := 27 * B * gam B (tot m G) + σ with hM
  have M0 : 0 ≤ M := by have := mul_nonneg D.B0 ((by norm_num : (0:ℝ) ≤ 13).trans D.gam0); linarith
  have pt : ∀ x y, (G x y - σ) ^ 2 ≤ 2 * M * |G x y - σ|
      + (3 * (G0 x y * G0 y x) + 27 * (cmp m G0 G0 x y * cmp m G0 G0 y x) + 243 * (B * cmp m G0 (cmp m G0 G0) x y)) := fun x y => by
    set t := |G x y - σ| with ht
    set D' := G0 x y + 3 * cmp m G0 G0 x y + 9 * cmp m G0 (cmp m G0 G0) x y with hD
    have p1 := D.p0 x y; have p2 := D.P2 x y; have p3 := D.P3 x y
    have D0 : 0 ≤ D' := by positivity
    have t0 : 0 ≤ t := abs_nonneg _
    have b1 : t ≤ D' + M := by
      have h := D.G_le x y
      have h2 := mul_le_mul_of_nonneg_left (D.bar_le y) D.B0
      have := D.p x y
      rw [ht, abs_le]; constructor <;> linarith
    have sqq : (G x y - σ) ^ 2 = t ^ 2 := (sq_abs _).symm
    have k1 : t ^ 2 ≤ 2 * M * t + D' ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left b1 t0, sq_nonneg (t - D')]
    have k2 : D' ^ 2 ≤ 3 * (G0 x y ^ 2 + 9 * cmp m G0 G0 x y ^ 2 + 81 * cmp m G0 (cmp m G0 G0) x y ^ 2) := by
      rw [hD]
      nlinarith [sq_nonneg (G0 x y - 3 * cmp m G0 G0 x y), sq_nonneg (G0 x y - 9 * cmp m G0 (cmp m G0 G0) x y),
        sq_nonneg (3 * cmp m G0 G0 x y - 9 * cmp m G0 (cmp m G0 G0) x y)]
    have k3 : cmp m G0 (cmp m G0 G0) x y ^ 2 ≤ B * cmp m G0 (cmp m G0 G0) x y := by
      rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (D.three x y) p3
    have k4 : cmp m G0 G0 y x = cmp m G0 G0 x y := sum_congr rfl fun z _ => by rw [D.s0 y z, D.s0 z x]; ring
    rw [sqq, D.s0 y x, k4]
    nlinarith
  have q2 : ∀ y, ∑ x, m x * (cmp m G0 G0 x y * cmp m G0 G0 y x) ≤ B := fun y => by
    have e1 : ∑ x, m x * (cmp m G0 G0 x y * cmp m G0 G0 y x) = cmp m G0 (cmp m G0 (cmp m G0 G0)) y y := by
      rw [cmp_assoc]; exact sum_congr rfl fun _ _ => by ring
    rw [e1]; exact D.sup D.B0 (fun x => D.three x y) y
  have q3 : ∀ y, ∑ x, m x * cmp m G0 (cmp m G0 G0) x y ≤ 1 := fun y => by
    have sy : ∀ x, cmp m G0 (cmp m G0 G0) x y = cmp m G0 (cmp m G0 G0) y x := fun x => by
      rw [cmp_assoc]
      refine sum_congr rfl fun z _ => ?_
      have k4 : cmp m G0 G0 x z = cmp m G0 G0 z x := sum_congr rfl fun u _ => by rw [D.s0 x u, D.s0 u z]; ring
      rw [k4, D.s0 z y]; ring
    simp only [sy]
    exact D.rowsum D.P2 (D.rowsum D.p0 D.R1) y
  calc _ ≤ ∑ y, m y * ∑ x, m x * (2 * M * |G x y - σ|
      + (3 * (G0 x y * G0 y x) + 27 * (cmp m G0 G0 x y * cmp m G0 G0 y x) + 243 * (B * cmp m G0 (cmp m G0 G0) x y))) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pt x y) (D.m0 x)) (D.m0 y)
    _ = 2 * M * (∑ y, m y * ∑ x, m x * |G x y - σ|) + ∑ y, m y * (3 * cmp m G0 G0 y y
          + 27 * ∑ x, m x * (cmp m G0 G0 x y * cmp m G0 G0 y x) + 243 * (B * ∑ x, m x * cmp m G0 (cmp m G0 G0) x y)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        have : cmp m G0 G0 y y = ∑ x, m x * (G0 x y * G0 y x) := sum_congr rfl fun _ _ => by ring
        rw [this]
        generalize cmp m G0 (cmp m G0 G0) = P
        generalize cmp m G0 G0 = P'
        rw [mul_left_comm, ← mul_add]
        congr 1
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * M * (∑ y, m y * ∑ x, m x * |G x y - σ|) + ∑ y, m y * (3 * cmp m G0 G0 y y + 270 * B) := by
        refine add_le_add le_rfl (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (D.m0 y))
        have := mul_le_mul_of_nonneg_left (q3 y) D.B0
        linarith [q2 y]
    _ = _ := by
        have : ∑ y, m y * (3 * cmp m G0 G0 y y + 270 * B) = 3 * Qq m G0 + 270 * B * ∑ x, m x := by
          simp only [Qq, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [this]; ring

end Data

end DSTriviality.Propagator
