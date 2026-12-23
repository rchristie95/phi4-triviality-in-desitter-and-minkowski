import DSTriviality.Propagator

/-!
# Iteration of (L) for the averaged four-point function

Kernel estimates for step (3) of Theorem 6.
-/

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Propagator.Data

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {G0 G : ι → ι → ℝ} {ρ : ι → ℝ} {lam A e B : ℝ} (D : Data m G0 G ρ lam A e B)
include D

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

omit D in
lemma cmp_lin (F H : ι → ι → ℝ) (a c : ℝ) (x y : ι) : cmp m G0 (fun x y => a * F x y + c * H x y) x y
    = a * cmp m G0 F x y + c * cmp m G0 H x y := by
  simp only [cmp, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

omit D in
lemma cmp_four (F1 F2 F3 : ι → ι → ℝ) (c : ℝ) (x y : ι) :
    ∑ z, m z * (G0 x z * (F1 z y + 3 * F2 z y + 9 * F3 z y + c))
      = cmp m G0 F1 x y + 3 * cmp m G0 F2 x y + 9 * cmp m G0 F3 x y + c * ∑ z, m z * G0 x z := by
  unfold cmp
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- `G₀ G₀ G` is bounded by `C (1 + σ²)`. -/
lemma tri (x y : ι) : cmp m G0 (cmp m G0 G) x y ≤ B * (13 + 27 * gam B (tot m G)) := by
  have g0 := D.gam0
  have s4 : ∀ x, cmp m G0 (cmp m G0 (cmp m G0 G0)) x y ≤ B := D.sup D.B0 (fun x => D.three x y)
  have s5 : ∀ x, cmp m G0 (cmp m G0 (cmp m G0 (cmp m G0 G0))) x y ≤ B := D.sup D.B0 s4
  set c := 27 * (B * bar m G y) with hc
  have c0 : 0 ≤ c := by have := mul_nonneg D.B0 (D.bar0 y); positivity
  have h1 : ∀ x, cmp m G0 G x y
      ≤ cmp m G0 G0 x y + 3 * cmp m G0 (cmp m G0 G0) x y + 9 * cmp m G0 (cmp m G0 (cmp m G0 G0)) x y + c := fun x => by
    have h : cmp m G0 G x y ≤ ∑ z, m z * (G0 x z * (G0 z y + 3 * cmp m G0 G0 z y + 9 * cmp m G0 (cmp m G0 G0) z y + c)) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D.G_le z y) (D.p0 x z)) (D.m0 z)
    rw [cmp_four] at h
    have := mul_le_mul_of_nonneg_left (D.R1 x) c0
    linarith
  have h2 : cmp m G0 (cmp m G0 G) x y ≤ ∑ z, m z * (G0 x z * (cmp m G0 G0 z y + 3 * cmp m G0 (cmp m G0 G0) z y
      + 9 * cmp m G0 (cmp m G0 (cmp m G0 G0)) z y + c)) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 z) (D.p0 x z)) (D.m0 z)
  rw [cmp_four] at h2
  have := mul_le_mul_of_nonneg_left (D.R1 x) c0
  have := mul_le_mul_of_nonneg_left (D.bar_le y) D.B0
  linarith [D.three x y, s4 x, s5 x]

/-- **Iteration of (L)** three times in each of two arguments, on the diagonal.  `O` is the four-point function with two arguments
averaged. -/
theorem iterL {O : ι → ι → ℝ} (Os : ∀ x y, O x y = O y x) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ x y, O x y ≤ A * cmp m G0 O x y + c * cmp m G0 G x y) (x : ι) :
    O x x ≤ ∑ z, ∑ w, m z * (A ^ 3 * cmp m G0 (cmp m G0 G0) x z) * (m w * (A ^ 3 * cmp m G0 (cmp m G0 G0) x w)) * O z w
      + 27 * B * (13 * c * gam B (tot m G)) + c * (cmp m G0 G0 x x + 13 * B * (13 + 27 * gam B (tot m G))) := by
  obtain ⟨a2, a3, -⟩ := D.pow_bounds
  have a := D.A0; have a' := D.A3; have b0 := D.B0
  have g0 := D.gam0
  set g := gam B (tot m G) with hg
  set E : ι → ι → ℝ := fun x y => c * (cmp m G0 G x y + A * cmp m G0 (cmp m G0 G) x y + A ^ 2 * cmp m G0 (cmp m G0 (cmp m G0 G)) x y) with hE
  have q1 : ∀ x y, 0 ≤ cmp m G0 G x y := D.pos D.p
  have q2 := D.pos q1
  have q3 := D.pos q2
  have it : ∀ x y, O x y ≤ A ^ 3 * ∑ z, m z * (cmp m G0 (cmp m G0 G0) x z * O z y) + E x y := fun x y => by
    have h1 : ∀ x y, cmp m G0 O x y ≤ A * cmp m G0 (cmp m G0 O) x y + c * cmp m G0 (cmp m G0 G) x y := fun x y =>
      (D.mono h x y).trans_eq (cmp_lin _ _ _ _ x y)
    have h2 : ∀ x y, cmp m G0 (cmp m G0 O) x y ≤ A * cmp m G0 (cmp m G0 (cmp m G0 O)) x y + c * cmp m G0 (cmp m G0 (cmp m G0 G)) x y :=
      fun x y => (D.mono h1 x y).trans_eq (cmp_lin _ _ _ _ x y)
    have e1 : cmp m G0 (cmp m G0 (cmp m G0 O)) x y = ∑ z, m z * (cmp m G0 (cmp m G0 G0) x z * O z y) := by
      change _ = cmp m (cmp m G0 (cmp m G0 G0)) O x y
      rw [← cmp_assoc]
      exact sum_congr rfl fun z _ => by rw [cmp_assoc]
    rw [← e1]
    have i1 := h x y
    have i2 := mul_le_mul_of_nonneg_left (h1 x y) a
    have i3 := mul_le_mul_of_nonneg_left (h2 x y) (pow_nonneg a 2)
    simp only [hE]
    nlinarith
  have K0 : 0 ≤ B * (13 + 27 * g) := mul_nonneg b0 (by linarith)
  have Ed : E x x ≤ c * (cmp m G0 G0 x x + 13 * B * (13 + 27 * g)) := by
    have t := D.tri
    have t3 := D.sup (F := cmp m G0 (cmp m G0 G)) (y := x) K0 (fun z => t z x) x
    have d := D.diag_le x
    have j1 := mul_le_mul a' (t x x) (q2 x x) (by norm_num)
    have j2 := mul_le_mul a2 t3 (q3 x x) (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ c0
    linarith
  have Er : ∑ z, m z * E x z ≤ 13 * c * g := by
    have rb : ∀ x, ∑ y, m y * G x y ≤ g := fun x => by rw [D.bar_symm]; exact D.bar_le x
    have g0' : 0 ≤ g := by linarith
    have r1 := fun x => (D.rowsum' g0' D.up rb x).trans_eq (one_mul g)
    have r2 := fun x => (D.rowsum' g0' D.up r1 x).trans_eq (one_mul g)
    have r3 := fun x => (D.rowsum' g0' D.up r2 x).trans_eq (one_mul g)
    have n : ∀ {F : ι → ι → ℝ}, (∀ x y, 0 ≤ F x y) → 0 ≤ ∑ y, m y * F x y := fun hF =>
      sum_nonneg fun y _ => mul_nonneg (D.m0 y) (hF x y)
    calc _ = c * (∑ y, m y * cmp m G0 G x y + A * ∑ y, m y * cmp m G0 (cmp m G0 G) x y
          + A ^ 2 * ∑ y, m y * cmp m G0 (cmp m G0 (cmp m G0 G)) x y) := by
          simp only [hE, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ c * (g + 3 * g + 9 * g) := by
          have j1 := mul_le_mul a' (r2 x) (n q2) (by norm_num)
          have j2 := mul_le_mul a2 (r3 x) (n q3) (by norm_num)
          exact mul_le_mul_of_nonneg_left (by linarith [r1 x]) c0
      _ = _ := by ring
  have E0 : ∀ y, 0 ≤ E x y := fun y => mul_nonneg c0 (by have := q1 x y; have := q2 x y; have := q3 x y; positivity)
  have f0 : ∀ z, 0 ≤ A ^ 3 * cmp m G0 (cmp m G0 G0) x z := fun z => mul_nonneg (pow_nonneg a 3) (D.P3 x z)
  have f1 : ∀ z, A ^ 3 * cmp m G0 (cmp m G0 G0) x z ≤ 27 * B := fun z => mul_le_mul a3 (D.three x z) (D.P3 x z) (by norm_num)
  calc O x x ≤ ∑ z, m z * (A ^ 3 * cmp m G0 (cmp m G0 G0) x z) * O x z + E x x := by
        refine (it x x).trans_eq ?_
        rw [mul_sum]; congr 1
        exact sum_congr rfl fun z _ => by rw [Os z x]; ring
    _ ≤ ∑ z, m z * (A ^ 3 * cmp m G0 (cmp m G0 G0) x z) * (A ^ 3 * ∑ w, m w * (cmp m G0 (cmp m G0 G0) x w * O w z) + E x z) + E x x :=
        add_le_add (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (it x z) (mul_nonneg (D.m0 z) (f0 z))) le_rfl
    _ = ∑ z, ∑ w, m z * (A ^ 3 * cmp m G0 (cmp m G0 G0) x z) * (m w * (A ^ 3 * cmp m G0 (cmp m G0 G0) x w)) * O z w
          + ∑ z, m z * (A ^ 3 * cmp m G0 (cmp m G0 G0) x z) * E x z + E x x := by
        rw [← sum_add_distrib]; congr 1
        refine sum_congr rfl fun z _ => ?_
        rw [mul_add, mul_sum, mul_sum]; congr 1
        exact sum_congr rfl fun w _ => by rw [Os w z]; ring
    _ ≤ _ := by
        refine add_le_add (add_le_add le_rfl ?_) Ed
        refine le_trans ?_ (mul_le_mul_of_nonneg_left Er (mul_nonneg (by norm_num) b0))
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        have := mul_le_mul_of_nonneg_right (f1 z) (mul_nonneg (D.m0 z) (E0 z))
        linarith

end DSTriviality.Propagator.Data
