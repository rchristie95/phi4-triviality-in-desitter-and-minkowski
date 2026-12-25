module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# Step (1) of Theorem 6: the propagator is nearly constant

Kernels on a finite set with weights `m`.  `G₀` is the reference propagator, `G` the propagator with the extra term
`A/2 ∑ m χ²` in the exponent, `A = 2 - M²`.  The only inputs are the inequalities (SL) and (D) and properties of `G₀`:

* `kk`: `∑ G₀(x,z) m_z ≤ k` for a constant `k ≥ 1` with `13 k⁶ ≤ 13 + B`, and `row`: `|2 ∑ G₀(x,z) m_z - 1| ≤ ρ x`, where `∑ m ρ ≤ e V`.  The defect `ρ` need not be small at
  every point, because near the boundary of a box with free boundary conditions it is not;
* `kk`, second part: the threefold product of `G₀` is at most `B / k⁴`;
* `gap` (only for `l1_close`): the spectral gap of `2 G₀` in `L¹`.

All bounds are explicit.  `Q = ∑ m G₀²` is the quantity of order `log(1/a)`.
-/

@[expose] public section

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
  kk : ∃ k : ℝ, 1 ≤ k ∧ 13 * k ^ 6 ≤ 13 + B ∧ (∀ x, ∑ z, m z * G0 x z ≤ k) ∧ ∀ x y, k ^ 4 * cmp m G0 (cmp m G0 G0) x y ≤ B
  row : ∀ x, |2 * ∑ z, m z * G0 x z - 1| ≤ ρ x
  small : ∑ x, m x * ρ x ≤ e * ∑ x, m x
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
def gam (B S : ℝ) : ℝ := 13 + B + 27 * B * S

namespace Data

variable {m : ι → ℝ} {G0 G : ι → ι → ℝ} {ρ : ι → ℝ} {lam A e B : ℝ} (D : Data m G0 G ρ lam A e B)
include D

lemma R0 (x : ι) : 0 ≤ ∑ z, m z * G0 x z := sum_nonneg fun z _ => mul_nonneg (D.m0 z) (D.p0 x z)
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

/-- `cmp G₀` increases a bound that is uniform in the first variable at most by the factor `k`. -/
lemma supk {F : ι → ι → ℝ} {y : ι} {c k : ℝ} (up : ∀ x, ∑ z, m z * G0 x z ≤ k) (hc : 0 ≤ c) (h : ∀ x, F x y ≤ c) (x : ι) : cmp m G0 F x y ≤ k * c := by
  calc _ ≤ ∑ z, m z * (G0 x z * c) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (D.p0 x z)) (D.m0 z)
    _ = (∑ z, m z * G0 x z) * c := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (up x) hc

/-- Row sums of `cmp G₀ F`, with constants. -/
lemma rowsum' {F : ι → ι → ℝ} {r c : ℝ} (c0 : 0 ≤ c) (hr : ∀ x, ∑ z, m z * G0 x z ≤ r) (h : ∀ x, ∑ y, m y * F x y ≤ c) (x : ι) :
    ∑ y, m y * cmp m G0 F x y ≤ r * c := by
  calc _ = ∑ z, m z * (G0 x z * ∑ y, m y * F z y) := by
        simp only [cmp, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, m z * (G0 x z * c) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (D.p0 x z)) (D.m0 z)
    _ = (∑ z, m z * G0 x z) * c := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hr x) c0

/-- The part of the bound on `G` that does not involve `σ²`. -/
lemma iter {b : ℝ} (hb : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ b) (x y : ι) : G x y ≤ G0 x y + A * cmp m G0 G0 x y + A ^ 2 * cmp m G0 (cmp m G0 G0) x y + A ^ 3 * (b * bar m G y) := by
  have a := D.A0
  have l : ∀ (F H : ι → ι → ℝ) (x y : ι), cmp m G0 (fun x y => F x y + A * H x y) x y
      = cmp m G0 F x y + A * cmp m G0 H x y := fun F H x y => by
    simp only [cmp, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h1 : ∀ x y, cmp m G0 G x y ≤ cmp m G0 G0 x y + A * cmp m G0 (cmp m G0 G) x y := fun x y =>
    (D.mono D.sl x y).trans_eq (l _ _ x y)
  have h2 : ∀ x y, cmp m G0 (cmp m G0 G) x y ≤ cmp m G0 (cmp m G0 G0) x y + A * cmp m G0 (cmp m G0 (cmp m G0 G)) x y := fun x y =>
    (D.mono h1 x y).trans_eq (l _ _ x y)
  have h3 : cmp m G0 (cmp m G0 (cmp m G0 G)) x y ≤ b * bar m G y := by
    have e1 : cmp m G0 (cmp m G0 (cmp m G0 G)) x y = cmp m (cmp m G0 (cmp m G0 G0)) G x y := by
      rw [← cmp_assoc]
      exact sum_congr rfl fun z _ => by rw [cmp_assoc]
    rw [e1, bar, mul_sum]
    exact sum_le_sum fun z _ => by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb x z) (D.p z y)) (D.m0 z)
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

lemma k_facts {k : ℝ} (k1 : 1 ≤ k) (kB : 13 * k ^ 6 ≤ 13 + B) : k ≤ 1 + B := by
  have : k ^ 1 ≤ k ^ 6 := pow_le_pow_right₀ k1 (by norm_num)
  have := D.B0; linarith

lemma three (x y : ι) : cmp m G0 (cmp m G0 G0) x y ≤ B := by
  obtain ⟨k, k1, -, -, h⟩ := D.kk
  exact (le_mul_of_one_le_left (D.P3 x y) (one_le_pow₀ k1)).trans (h x y)

/-- Up to three further factors `G₀` do no harm. -/
lemma three_up : (∀ x y, cmp m G0 (cmp m G0 (cmp m G0 G0)) x y ≤ B) ∧ (∀ x y, cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 G0))) x y ≤ B)
    ∧ ∀ x y, cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 G0)))) x y ≤ B := by
  obtain ⟨k, k1, -, up, h⟩ := D.kk
  have k0 : 0 < k := by linarith
  have b0 : 0 ≤ B / k ^ 4 := div_nonneg D.B0 (by positivity)
  have h3 : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ B / k ^ 4 := fun x y => by rw [le_div_iff₀ (by positivity), mul_comm]; exact h x y
  have h4 : ∀ x y, cmp m G0 (cmp m G0 (cmp m G0 G0)) x y ≤ k * (B / k ^ 4) := fun x y => D.supk up b0 (fun x => h3 x y) x
  have h5 : ∀ x y, cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 G0))) x y ≤ k * (k * (B / k ^ 4)) := fun x y => D.supk up (by positivity) (fun x => h4 x y) x
  have h6 : ∀ x y, cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 G0)))) x y ≤ k * (k * (k * (B / k ^ 4))) := fun x y => D.supk up (by positivity) (fun x => h5 x y) x
  have e : k * (k * (k * (k * (B / k ^ 4)))) = B := by field_simp
  have s1 : ∀ t : ℝ, 0 ≤ t → t ≤ k * t := fun t ht => le_mul_of_one_le_left ht k1
  have a1 := s1 (k * (B / k ^ 4)) (by positivity)
  have a2 := s1 (k * (k * (B / k ^ 4))) (by positivity)
  have a3 := s1 (k * (k * (k * (B / k ^ 4)))) (by positivity)
  exact ⟨fun x y => (h4 x y).trans (by linarith), fun x y => (h5 x y).trans (by linarith), fun x y => (h6 x y).trans (by linarith)⟩

/-- The simplified pointwise bound. -/
lemma G_le' {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ b) (x y : ι) : G x y ≤ G0 x y + 3 * cmp m G0 G0 x y + 9 * cmp m G0 (cmp m G0 G0) x y + 27 * (b * bar m G y) := by
  obtain ⟨a2, a3, -⟩ := D.pow_bounds
  have h := D.iter hb x y
  have i1 := mul_le_mul_of_nonneg_right D.A3 (D.P2 x y)
  have i2 := mul_le_mul_of_nonneg_right a2 (D.P3 x y)
  have i3 := mul_le_mul_of_nonneg_right a3 (mul_nonneg b0 (D.bar0 y))
  linarith

lemma G_le (x y : ι) : G x y ≤ G0 x y + 3 * cmp m G0 G0 x y + 9 * cmp m G0 (cmp m G0 G0) x y + 27 * (B * bar m G y) := D.G_le' D.B0 D.three x y

/-- `∑ m G(·,y) ≤ C (1 + σ²)`, with room for three factors `k`. -/
lemma kbar : ∃ k : ℝ, 1 ≤ k ∧ k ≤ 1 + B ∧ 13 * k ^ 6 ≤ gam B (tot m G) ∧ (∀ x, ∑ z, m z * G0 x z ≤ k) ∧ (∀ x y, k ^ 4 * cmp m G0 (cmp m G0 G0) x y ≤ B)
    ∧ ∀ y, k ^ 3 * bar m G y ≤ gam B (tot m G) := by
  obtain ⟨k, k1, kB, up, h⟩ := D.kk
  have k0 : 0 < k := by linarith
  have t0 := mul_nonneg D.B0 D.tot0
  refine ⟨k, k1, D.k_facts k1 kB, by unfold gam; linarith, up, h, fun y => ?_⟩
  set b := B / k ^ 4 with hb
  have b0 : 0 ≤ b := div_nonneg D.B0 (by positivity)
  have h3 : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ b := fun x y => by rw [hb, le_div_iff₀ (by positivity), mul_comm]; exact h x y
  have r2 := D.rowsum' k0.le up up
  have r3 := D.rowsum' (by positivity : 0 ≤ k * k) up r2
  have m1 : bar m G y ≤ k + 3 * (k * k) + 9 * (k * (k * k)) + 27 * b * tot m G := by
    rw [← D.bar_symm y]
    calc _ ≤ ∑ x, m x * (G0 y x + 3 * cmp m G0 G0 y x + 9 * cmp m G0 (cmp m G0 G0) y x + 27 * (b * bar m G x)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (D.G_le' b0 h3 y x) (D.m0 x)
      _ = ∑ x, m x * G0 y x + 3 * ∑ x, m x * cmp m G0 G0 y x + 9 * ∑ x, m x * cmp m G0 (cmp m G0 G0) y x + 27 * b * tot m G := by
          simp only [tot, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by linarith [up y, r2 y, r3 y]
  have p4 : k ^ 4 ≤ k ^ 6 := pow_le_pow_right₀ k1 (by norm_num)
  have p5 : k ^ 5 ≤ k ^ 6 := pow_le_pow_right₀ k1 (by norm_num)
  have e : k ^ 3 * (27 * b * tot m G) ≤ 27 * B * tot m G := by
    have h0 : 0 ≤ 27 * b * tot m G := by have := D.tot0; positivity
    calc _ ≤ k * (k ^ 3 * (27 * b * tot m G)) := le_mul_of_one_le_left (by positivity) k1
      _ = _ := by rw [hb]; field_simp
  calc _ ≤ k ^ 3 * (k + 3 * (k * k) + 9 * (k * (k * k)) + 27 * b * tot m G) := mul_le_mul_of_nonneg_left m1 (by positivity)
    _ = k ^ 4 + 3 * k ^ 5 + 9 * k ^ 6 + k ^ 3 * (27 * b * tot m G) := by ring
    _ ≤ _ := by unfold gam; linarith

lemma bar_le (y : ι) : bar m G y ≤ gam B (tot m G) := by
  obtain ⟨k, k1, -, -, -, -, h⟩ := D.kbar
  exact (le_mul_of_one_le_left (D.bar0 y) (one_le_pow₀ k1)).trans (h y)

lemma gam0 : 13 ≤ gam B (tot m G) := by
  unfold gam; have := mul_nonneg D.B0 D.tot0; have := D.B0; linarith

/-- The defect, weighted with `bar`. -/
lemma rho_bar : ∑ x, m x * (ρ x * bar m G x) ≤ e * (∑ x, m x) * gam B (tot m G) := by
  have g0 : 0 ≤ gam B (tot m G) := by linarith [D.gam0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.small g0)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_left (D.bar_le x) (mul_nonneg (D.m0 x) (D.rho0 x))
  linarith

/-- `(G₀ G)(w, w)`. -/
lemma diag_le (w : ι) : cmp m G0 G w w ≤ cmp m G0 G0 w w + B * (12 + 27 * gam B (tot m G)) := by
  have g0 := D.gam0
  have hc : 0 ≤ B * (3 + 9 + 27 * gam B (tot m G)) := mul_nonneg D.B0 (by linarith)
  have s3 : cmp m G0 (cmp m G0 (cmp m G0 G0)) w w ≤ B := D.three_up.1 w w
  obtain ⟨k, k1, -, -, up, -, kb⟩ := D.kbar
  have k0 : 0 < k := by linarith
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
        have b0 : k * bar m G w ≤ gam B (tot m G) := (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ k1 (by norm_num : 1 ≤ 3)) (D.bar0 w)).trans (kb w)
        have b1 : B * (k * bar m G w) ≤ B * gam B (tot m G) := mul_le_mul_of_nonneg_left b0 D.B0
        have b2 : 27 * (B * bar m G w) * ∑ z, m z * G0 w z ≤ 27 * (B * bar m G w) * k :=
          mul_le_mul_of_nonneg_left (up w) (by have := mul_nonneg D.B0 (D.bar0 w); linarith)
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
  set κ := fun w => A * cmp m G0 G w w with hk
  have k0 : ∀ w, 0 ≤ κ w := fun w => mul_nonneg D.A0 (D.pos D.p w w)
  have kle : ∀ w, κ w ≤ 3 * (cmp m G0 G0 w w + B * (12 + 27 * g)) := fun w =>
    mul_le_mul D.A3 (D.diag_le w) (D.pos D.p w w) (by norm_num)
  obtain ⟨k, k1, -, kg, up, -, kb⟩ := D.kbar
  rw [← hg] at kg kb
  have kp : 0 < k := by linarith
  set h := g / k with hh
  have gh : g = k * h := by rw [hh]; field_simp
  have h0 : 0 ≤ h := div_nonneg (by linarith) kp.le
  have k2b : ∀ w, k ^ 2 * bar m G w ≤ h := fun w => by rw [hh, le_div_iff₀ kp]; refine le_trans (le_of_eq ?_) (kb w); ring
  have kh : k ≤ h := by
    rw [hh, le_div_iff₀ kp]
    have : k ^ 2 ≤ k ^ 6 := pow_le_pow_right₀ k1 (by norm_num)
    have : 0 ≤ k ^ 6 := by positivity
    nlinarith
  -- the last bracket, summed over `y`
  have col : ∀ w, k * ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y) ≤ 1 + 5 * g := fun w => by
    have e1 : ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y)
        = ∑ y, m y * G0 w y + A * ∑ z, m z * (G0 w z * bar m G z) + 2 * bar m G w := by
      have : ∑ y, m y * cmp m G0 G w y = ∑ z, m z * (G0 w z * bar m G z) := by
        simp only [cmp, mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← D.bar_symm z, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [← this, ← D.bar_symm w]
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have e2 : ∑ z, m z * (G0 w z * bar m G z) ≤ k * (h / k ^ 2) :=
      D.supk (F := fun z _ => bar m G z) (y := w) up (by positivity) (fun z => by rw [le_div_iff₀ (by positivity), mul_comm]; exact k2b z) w
    have e3 : 0 ≤ ∑ z, m z * (G0 w z * bar m G z) := sum_nonneg fun z _ => mul_nonneg (D.m0 z) (mul_nonneg (D.p0 w z) (D.bar0 z))
    rw [e1]
    have a1 := mul_le_mul D.A3 e2 e3 (by norm_num)
    have a2 : k * (3 * (k * (h / k ^ 2))) = 3 * h := by field_simp
    have a3 : k * bar m G w ≤ h := (mul_le_mul_of_nonneg_right (by nlinarith) (D.bar0 w)).trans (k2b w)
    have a4 : k * (∑ y, m y * G0 w y + A * ∑ z, m z * (G0 w z * bar m G z) + 2 * bar m G w) ≤ k * k + 3 * h + 2 * h := by
      have b1 := mul_le_mul_of_nonneg_left (up w) kp.le
      have b2 := mul_le_mul_of_nonneg_left a1 kp.le
      rw [a2] at b2
      linarith
    refine a4.trans ?_
    rw [gh]
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 kh), mul_nonneg (sub_nonneg.2 k1) h0]
  have col0 : ∀ w y, 0 ≤ G0 w y + A * cmp m G0 G w y + 2 * G w y := fun w y => by
    have := mul_nonneg D.A0 (D.pos D.p w y); linarith [D.p0 w y, D.p w y]
  calc _ ≤ ∑ y, m y * ∑ x, m x * (lam * ∑ w, m w * (G0 x w * κ w * (G0 w y + A * cmp m G0 G w y + 2 * G w y))) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (D.d x y) (D.m0 x)) (D.m0 y)
    _ = lam * ∑ w, m w * ((∑ x, m x * G0 x w) * κ w * ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y)) := by
        have s1 : ∀ y, ∑ x, m x * (lam * ∑ w, m w * (G0 x w * κ w * (G0 w y + A * cmp m G0 G w y + 2 * G w y)))
            = lam * ∑ w, m w * ((∑ x, m x * G0 x w) * κ w * (G0 w y + A * cmp m G0 G w y + 2 * G w y)) := fun y => by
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
        set c := ∑ y, m y * (G0 w y + A * cmp m G0 G w y + 2 * G w y) with hc
        have c0 : 0 ≤ c := sum_nonneg fun y _ => mul_nonneg (D.m0 y) (col0 w y)
        have a1 : ∑ x, m x * G0 x w ≤ k := by rw [D.Rs]; exact up w
        have a0 : 0 ≤ ∑ x, m x * G0 x w := by rw [D.Rs]; exact D.R0 w
        calc _ = κ w * ((∑ x, m x * G0 x w) * c) := by ring
          _ ≤ κ w * (k * c) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 c0) (k0 w)
          _ ≤ 3 * (cmp m G0 G0 w w + B * (12 + 27 * g)) * (1 + 5 * g) := mul_le_mul (kle w) (col w) (mul_nonneg kp.le c0) ((k0 w).trans (kle w))
          _ = _ := by ring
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
      ≤ 2 * (κ * ((1 + B) * (∑ x, m x + def1 m G0 G A + |2 - A| * tot m G + e * (∑ x, m x) * gam B (tot m G)))) := by
  set V := ∑ x, m x with hVd
  obtain ⟨k, k1, kB, -, up, -, -⟩ := D.kbar
  have K0 : 0 ≤ 1 + B := by linarith
  have one : ∀ y, ∑ x, m x * |G x y - bar m G y / V| ≤ κ * (∑ x, m x * G0 y x
      + ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) + (1 + B) * (|2 - A| * bar m G y) + ∑ x, m x * (ρ x * G x y)) := fun y => by
    refine (gap fun x => G x y).trans (mul_le_mul_of_nonneg_left ?_ k0)
    have a1 : ∑ x, m x * (ρ x * |G x y|) = ∑ x, m x * (ρ x * G x y) := sum_congr rfl fun x _ => by rw [abs_of_nonneg (D.p x y)]
    have a2 : ∑ x, m x * |G x y - 2 * ∑ z, m z * (G0 x z * G z y)| ≤ ∑ x, m x * G0 y x
        + ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) + (1 + B) * (|2 - A| * bar m G y) := by
      have c : ∑ x, m x * cmp m G0 G x y ≤ (1 + B) * bar m G y := by
        rw [D.sum_cmp y, bar, mul_sum]
        refine sum_le_sum fun z _ => ?_
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((up z).trans kB) (D.p z y)) (D.m0 z)
        linarith
      have c' : |2 - A| * ∑ x, m x * cmp m G0 G x y ≤ (1 + B) * (|2 - A| * bar m G y) := (mul_le_mul_of_nonneg_left c (abs_nonneg (2 - A))).trans (le_of_eq (by ring))
      refine le_trans ?_ (add_le_add le_rfl c')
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
  have first : ∑ y, m y * ∑ x, m x * |G x y - bar m G y / V| ≤ κ * ((1 + B) * (V + def1 m G0 G A + |2 - A| * tot m G + e * V * gam B (tot m G))) := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (one y) (D.m0 y)).trans ?_
    have r : ∑ y, m y * ∑ x, m x * G0 y x ≤ (1 + B) * V := by
      rw [hVd, mul_sum]
      exact sum_le_sum fun y _ => by have := mul_le_mul_of_nonneg_left ((up y).trans kB) (D.m0 y); linarith
    have rb : ∑ y, m y * ∑ x, m x * (ρ x * G x y) ≤ e * V * gam B (tot m G) := by
      refine le_trans (le_of_eq ?_) D.rho_bar
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← D.bar_symm x, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e1 : ∑ y, m y * (κ * (∑ x, m x * G0 y x + ∑ x, m x * (G0 x y + A * cmp m G0 G x y - G x y) + (1 + B) * (|2 - A| * bar m G y)
          + ∑ x, m x * (ρ x * G x y)))
        = κ * (∑ y, m y * ∑ x, m x * G0 y x + def1 m G0 G A + (1 + B) * (|2 - A| * tot m G) + ∑ y, m y * ∑ x, m x * (ρ x * G x y)) := by
      unfold def1 tot
      rw [mul_sum (s := univ) (a := |2 - A|), mul_sum (s := univ) (a := 1 + B), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ k0
    have rb0 : 0 ≤ ∑ y, m y * ∑ x, m x * (ρ x * G x y) := sum_nonneg fun y _ => mul_nonneg (D.m0 y) (sum_nonneg fun x _ => mul_nonneg (D.m0 x) (mul_nonneg (D.rho0 x) (D.p x y)))
    have z1 := mul_nonneg D.B0 D.def1_nonneg
    have z2 := mul_nonneg D.B0 (rb0.trans rb)
    linarith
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
  obtain ⟨k, k1, -, -, up, t4, -⟩ := D.kbar
  have kp : 0 < k := by linarith
  set b := B / k ^ 4 with hb
  have b0 : 0 ≤ b := div_nonneg D.B0 (by positivity)
  have t3 : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ b := fun x y => by rw [hb, le_div_iff₀ (by positivity), mul_comm]; exact t4 x y
  have pt : ∀ x y, (G x y - σ) ^ 2 ≤ 2 * M * |G x y - σ|
      + (3 * (G0 x y * G0 y x) + 27 * (cmp m G0 G0 x y * cmp m G0 G0 y x) + 243 * (b * cmp m G0 (cmp m G0 G0) x y)) := fun x y => by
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
    have k3 : cmp m G0 (cmp m G0 G0) x y ^ 2 ≤ b * cmp m G0 (cmp m G0 G0) x y := by
      rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (t3 x y) p3
    have k4 : cmp m G0 G0 y x = cmp m G0 G0 x y := sum_congr rfl fun z _ => by rw [D.s0 y z, D.s0 z x]; ring
    rw [sqq, D.s0 y x, k4]
    nlinarith
  have q2 : ∀ y, ∑ x, m x * (cmp m G0 G0 x y * cmp m G0 G0 y x) ≤ B := fun y => by
    have e1 : ∑ x, m x * (cmp m G0 G0 x y * cmp m G0 G0 y x) = cmp m G0 (cmp m G0 (cmp m G0 G0)) y y := by
      rw [cmp_assoc]; exact sum_congr rfl fun _ _ => by ring
    rw [e1]; exact D.three_up.1 y y
  have q3 : ∀ y, ∑ x, m x * cmp m G0 (cmp m G0 G0) x y ≤ k * (k * k) := fun y => by
    have sy : ∀ x, cmp m G0 (cmp m G0 G0) x y = cmp m G0 (cmp m G0 G0) y x := fun x => by
      rw [cmp_assoc]
      refine sum_congr rfl fun z _ => ?_
      have k4 : cmp m G0 G0 x z = cmp m G0 G0 z x := sum_congr rfl fun u _ => by rw [D.s0 x u, D.s0 u z]; ring
      rw [k4, D.s0 z y]; ring
    simp only [sy]
    exact D.rowsum' (by positivity) up (D.rowsum' kp.le up up) y
  calc _ ≤ ∑ y, m y * ∑ x, m x * (2 * M * |G x y - σ|
      + (3 * (G0 x y * G0 y x) + 27 * (cmp m G0 G0 x y * cmp m G0 G0 y x) + 243 * (b * cmp m G0 (cmp m G0 G0) x y))) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pt x y) (D.m0 x)) (D.m0 y)
    _ = 2 * M * (∑ y, m y * ∑ x, m x * |G x y - σ|) + ∑ y, m y * (3 * cmp m G0 G0 y y
          + 27 * ∑ x, m x * (cmp m G0 G0 x y * cmp m G0 G0 y x) + 243 * (b * ∑ x, m x * cmp m G0 (cmp m G0 G0) x y)) := by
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
        have h1 := mul_le_mul_of_nonneg_left (q3 y) b0
        have h2 : b * (k * (k * k)) ≤ B := by
          calc _ ≤ k * (b * (k * (k * k))) := le_mul_of_one_le_left (by positivity) k1
            _ = B := by rw [hb]; field_simp
        linarith [q2 y]
    _ = _ := by
        have : ∑ y, m y * (3 * cmp m G0 G0 y y + 270 * B) = 3 * Qq m G0 + 270 * B * ∑ x, m x := by
          simp only [Qq, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [this]; ring

end Data

end DSTriviality.Propagator
