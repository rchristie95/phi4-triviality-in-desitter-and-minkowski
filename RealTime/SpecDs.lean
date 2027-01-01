import RealTime.SpecBv2

/-!
# The conformal time of de Sitter space on complex points

A point `Z` of the complex hyperboloid is the point `(Z, 1)` of the cone `-P₀² + P₁² + … + P₄² - P₅² = 0`, and `1 - Z·V̄` is minus the product of two such points.  The rotations of `(P₀, P₅)` keep
the cone.  `dq q Z` is the rotated point, for the complex angle with `e^{it} = q`, and `D5 q Z` is its last coordinate before it is divided by it.
For `|q| ≤ 1` the domain `Tube .dS` is mapped to itself.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

/-- The rotating coordinates `P₀ ± i P₅`. -/
def pu (Z : Fin 5 → ℂ) : ℂ := Z 0 + Complex.I
def pm (Z : Fin 5 → ℂ) : ℂ := Z 0 - Complex.I

noncomputable def D0 (q : ℂ) (Z : Fin 5 → ℂ) : ℂ := (q⁻¹ * pu Z + q * pm Z) / 2
noncomputable def D5 (q : ℂ) (Z : Fin 5 → ℂ) : ℂ := (q⁻¹ * pu Z - q * pm Z) / (2 * Complex.I)

/-- The point `Z` with its conformal time moved. -/
noncomputable def dq (q : ℂ) (Z : Fin 5 → ℂ) : Fin 5 → ℂ := fun i => (if i = 0 then D0 q Z else Z i) / D5 q Z

lemma dq_ap (q : ℂ) (Z) : dq q Z 0 = D0 q Z / D5 q Z ∧ dq q Z 1 = Z 1 / D5 q Z ∧ dq q Z 2 = Z 2 / D5 q Z ∧ dq q Z 3 = Z 3 / D5 q Z ∧ dq q Z 4 = Z 4 / D5 q Z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [dq]

lemma D_plus (q : ℂ) (Z) : D0 q Z + Complex.I * D5 q Z = q⁻¹ * pu Z := by
  unfold D0 D5; generalize q⁻¹ = p; field_simp [Complex.I_ne_zero]; ring
lemma D_minus (q : ℂ) (Z) : D0 q Z - Complex.I * D5 q Z = q * pm Z := by
  unfold D0 D5; generalize q⁻¹ = p; field_simp [Complex.I_ne_zero]; ring

lemma D_sq {q : ℂ} (q0 : q ≠ 0) (Z) : D0 q Z ^ 2 + D5 q Z ^ 2 = Z 0 ^ 2 + 1 := by
  have a : D0 q Z ^ 2 + D5 q Z ^ 2 = (D0 q Z + Complex.I * D5 q Z) * (D0 q Z - Complex.I * D5 q Z) := by linear_combination D5 q Z ^ 2 * Complex.I_sq
  have b : q⁻¹ * q = 1 := inv_mul_cancel₀ q0
  rw [a, D_plus, D_minus]; unfold pu pm
  linear_combination (Z 0 ^ 2 - Complex.I ^ 2) * b - Complex.I_sq

/-- The domain in these coordinates. -/
lemma tube_dS (Z : Fin 5 → ℂ) : Tube .dS Z ↔ formC .dS Z Z = 1 ∧ Complex.normSq (Z 1) + Complex.normSq (Z 2) + Complex.normSq (Z 3) + Complex.normSq (Z 4) < (Complex.normSq (pu Z) + Complex.normSq (pm Z)) / 2 ∧
    Complex.normSq (pm Z) < Complex.normSq (pu Z) := by
  have s : ((Space.dS.sgn : ℝ) : ℂ) = 1 := by simp [Space.sgn]
  unfold Tube
  rw [s]
  refine and_congr_right fun h => ?_
  have h' := congrArg Complex.re h
  simp only [formC, Space.sgn, Complex.ofReal_one, one_mul, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.one_re] at h'
  refine and_congr ?_ ?_
  · simp only [form, Space.sgn, Complex.normSq_apply, pu, pm, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im]
    constructor <;> intro k <;> linarith
  · change 0 < (Z 0).im ↔ _
    simp only [Complex.normSq_apply, pu, pm, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im]
    constructor <;> intro k <;> linarith

lemma nsq_inv {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ ≤ 1) : 0 < Complex.normSq q ∧ Complex.normSq q ≤ 1 ∧ 1 ≤ (Complex.normSq q)⁻¹ := by
  have r0 : 0 < Complex.normSq q := Complex.normSq_pos.2 q0
  have r1 : Complex.normSq q ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) q1
  exact ⟨r0, r1, (one_le_inv₀ r0).2 r1⟩

/-- The last coordinate does not vanish, if the two rotating coordinates have the right order. -/
lemma D5_ne {q : ℂ} {Z : Fin 5 → ℂ} (h : Complex.normSq (q * pm Z) < Complex.normSq (q⁻¹ * pu Z)) : D5 q Z ≠ 0 := fun k => by
  have a := D_plus q Z
  have b := D_minus q Z
  rw [k] at a b
  rw [← a, ← b] at h
  simp at h

/-- The general statement about the domain. -/
lemma dq_tube' {q : ℂ} (q0 : q ≠ 0) {Z : Fin 5 → ℂ} (f : formC .dS Z Z = 1) (h1 : Complex.normSq (Z 1) + Complex.normSq (Z 2) + Complex.normSq (Z 3) + Complex.normSq (Z 4) < (Complex.normSq (q⁻¹ * pu Z) + Complex.normSq (q * pm Z)) / 2)
    (h2 : Complex.normSq (q * pm Z) < Complex.normSq (q⁻¹ * pu Z)) : D5 q Z ≠ 0 ∧ Tube .dS (dq q Z) := by
  have d := D5_ne h2
  refine ⟨d, (tube_dS _).2 ⟨?_, ?_⟩⟩
  · obtain ⟨a0, a1, a2, a3, a4⟩ := dq_ap q Z
    have s := D_sq q0 Z
    have e : formC .dS (dq q Z) (dq q Z) = (-(D0 q Z) ^ 2 + Z 1 ^ 2 + Z 2 ^ 2 + Z 3 ^ 2 + Z 4 ^ 2) / D5 q Z ^ 2 := by
      rw [formC, a0, a1, a2, a3, a4]; simp only [Space.sgn, Complex.ofReal_one]; field_simp
    have f' : -(Z 0 ^ 2) + Z 1 ^ 2 + Z 2 ^ 2 + Z 3 ^ 2 + Z 4 ^ 2 = 1 := by
      rw [← f, formC]; simp only [Space.sgn, Complex.ofReal_one]; ring
    rw [e, div_eq_one_iff_eq (pow_ne_zero 2 d)]
    linear_combination f' - s
  · have np : pu (dq q Z) = q⁻¹ * pu Z / D5 q Z := by rw [pu, (dq_ap q Z).1, ← D_plus]; field_simp
    have nm : pm (dq q Z) = q * pm Z / D5 q Z := by rw [pm, (dq_ap q Z).1, ← D_minus]; field_simp
    have n0 : 0 < Complex.normSq (D5 q Z) := Complex.normSq_pos.2 d
    obtain ⟨a0, a1, a2, a3, a4⟩ := dq_ap q Z
    rw [np, nm, a1, a2, a3, a4]
    simp only [Complex.normSq_div]
    refine ⟨?_, (div_lt_div_iff_of_pos_right n0).2 h2⟩
    rw [← add_div, ← add_div, ← add_div, ← add_div, div_right_comm]
    exact (div_lt_div_iff_of_pos_right n0).2 h1

/-- **The domain is mapped to itself.** -/
lemma dq_tube {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ ≤ 1) {Z : Fin 5 → ℂ} (h : Tube .dS Z) : D5 q Z ≠ 0 ∧ Tube .dS (dq q Z) := by
  obtain ⟨f, h2, h3⟩ := (tube_dS Z).1 h
  obtain ⟨r0, r1, e⟩ := nsq_inv q0 q1
  have v0 := Complex.normSq_nonneg (pm Z)
  have re := mul_inv_cancel₀ r0.ne'
  refine dq_tube' q0 f ?_ ?_ <;> rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv] <;> generalize Complex.normSq q = r at * <;> generalize Complex.normSq (pu Z) = u at * <;> generalize Complex.normSq (pm Z) = v at *
  · have k : u + v ≤ r⁻¹ * u + r * v := by nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 h3.le), mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 h3.le), mul_nonneg (mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 e)) v0]
    linarith
  · nlinarith

lemma pu_real (X : Fin 5 → ℝ) : Complex.normSq (pu (real X)) = X 0 ^ 2 + 1 ∧ Complex.normSq (pm (real X)) = X 0 ^ 2 + 1 := by
  constructor <;> simp [pu, pm, real, Complex.normSq_apply] <;> ring

/-- **Real points are moved into the domain.** -/
lemma dq_real {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ < 1) {X : Fin 5 → ℝ} (h : Pt .dS X) : D5 q (real X) ≠ 0 ∧ Tube .dS (dq q (real X)) := by
  have f : formC .dS (real X) (real X) = 1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h
    simp only [form, Space.sgn] at this; push_cast at this
    simp only [formC, real, Space.sgn, Complex.ofReal_one]; exact this
  have h' : -(X 0 * X 0) + X 1 * X 1 + X 2 * X 2 + X 3 * X 3 + X 4 * X 4 = 1 := by
    have := h; simp only [Pt, form, Space.sgn] at this; linarith
  obtain ⟨u, v⟩ := pu_real X
  have r0 : 0 < Complex.normSq q := Complex.normSq_pos.2 q0
  have r1 : Complex.normSq q < 1 := by rw [Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) q1 two_ne_zero
  have e : 1 < (Complex.normSq q)⁻¹ := (one_lt_inv₀ r0).2 r1
  have re := mul_inv_cancel₀ r0.ne'
  have x0 := sq_nonneg (X 0)
  refine dq_tube' q0 f ?_ ?_ <;> rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv, u, v] <;> generalize Complex.normSq q = r at *
  · simp only [real, Complex.normSq_ofReal]
    have : 2 < r⁻¹ + r := by nlinarith [mul_pos (sub_pos.2 r1) (sub_pos.2 e)]
    nlinarith
  · nlinarith

end RealTime.Spec
