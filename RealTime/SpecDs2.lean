import RealTime.SpecDs

/-!
# The two-point function of de Sitter space and the conformal time

`pd V Z q` is `-q` times the product of `V̄` and the rotated `Z` on the cone, up to the sign a polynomial in `q`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

/-- The polynomial. -/
noncomputable def pd (V Z : Fin 5 → ℂ) (q : ℂ) : ℂ := pu Z * conj (pu V) / 2 - q * (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3) + Z 4 * conj (V 4)) + q ^ 2 * (pm Z * conj (pm V)) / 2

lemma pd_eq (V : Fin 5 → ℂ) {Z : Fin 5 → ℂ} {q : ℂ} (q0 : q ≠ 0) (d : D5 q Z ≠ 0) : q * (D5 q Z * (1 - formC .dS (dq q Z) (bar V))) = pd V Z q := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := dq_ap q Z
  have e : D5 q Z * (1 - formC .dS (dq q Z) (bar V)) = D5 q Z + D0 q Z * conj (V 0) - (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3) + Z 4 * conj (V 4)) := by
    rw [formC, a0, a1, a2, a3, a4]; simp only [Space.sgn, Complex.ofReal_one, bar]; field_simp; ring
  have a := D_plus q Z
  have b := D_minus q Z
  have c : q * q⁻¹ = 1 := mul_inv_cancel₀ q0
  have p : conj (pu V) = conj (V 0) - Complex.I := by rw [pu, map_add, Complex.conj_I]; ring
  have m : conj (pm V) = conj (V 0) + Complex.I := by rw [pm, map_sub, Complex.conj_I]; ring
  rw [e, pd, p, m]
  linear_combination (q * (conj (V 0) - Complex.I) / 2) * a + (q * (conj (V 0) + Complex.I) / 2) * b + (pu Z * (conj (V 0) - Complex.I) / 2) * c + (q * D5 q Z) * Complex.I_sq

lemma ker_dS {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) : 1 - formC .dS Z (bar V) ≠ 0 := by
  have := ker_ne hV hZ
  simp only [Space.sgn, Complex.ofReal_one] at this
  exact this

lemma pd_ne {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) {q : ℂ} (q1 : ‖q‖ ≤ 1) : pd V Z q ≠ 0 := by
  by_cases q0 : q = 0
  · have z : ∀ {Z}, Tube .dS Z → pu Z ≠ 0 := fun {Z} h k => by
      have := ((tube_dS Z).1 h).2.2
      rw [k, map_zero] at this; exact absurd this (not_lt.2 (Complex.normSq_nonneg _))
    have : pu Z * conj (pu V) ≠ 0 := mul_ne_zero (z hZ) ((map_ne_zero _).2 (z hV))
    subst q0
    simpa [pd] using this
  · obtain ⟨d, T⟩ := dq_tube q0 q1 hZ
    rw [← pd_eq V q0 d]
    exact mul_ne_zero q0 (mul_ne_zero d (ker_dS hV T))

/-- The polynomial for two real points and real `q`, with the roles exchanged. -/
lemma pd_symm (V Z : Fin 5 → ℂ) (r : ℝ) : conj (pd V Z r) = pd Z V r := by
  simp only [pd, map_add, map_sub, map_mul, map_div₀, map_pow, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]; ring

/-- `t ↦` the rotated points is an action. -/
lemma dq_mul (a : ℂ) {b : ℂ} {Z : Fin 5 → ℂ} (d : D5 b Z ≠ 0) : D5 a (dq b Z) = D5 (a * b) Z / D5 b Z ∧ dq a (dq b Z) = dq (a * b) Z := by
  have np : pu (dq b Z) = b⁻¹ * pu Z / D5 b Z := by rw [pu, (dq_ap b Z).1, ← D_plus]; field_simp
  have nm : pm (dq b Z) = b * pm Z / D5 b Z := by rw [pm, (dq_ap b Z).1, ← D_minus]; field_simp
  have h5 : D5 a (dq b Z) = D5 (a * b) Z / D5 b Z := by unfold D5 at np nm ⊢; rw [np, nm, mul_inv]; generalize a⁻¹ = a'; generalize b⁻¹ = b'; ring
  have h0 : D0 a (dq b Z) = D0 (a * b) Z / D5 b Z := by unfold D0; rw [np, nm, mul_inv]; generalize a⁻¹ = a'; generalize b⁻¹ = b'; ring
  refine ⟨h5, funext fun i => ?_⟩
  by_cases i0 : i = 0
  · simp only [dq, i0, ↓reduceIte] at h0 h5 ⊢
    rw [h0, h5, div_div_div_cancel_right₀ d]
  · have : dq b Z i = Z i / D5 b Z := by simp [dq, i0]
    rw [dq, ite_eq_right i0, h5, this, div_div_div_cancel_right₀ d, dq, ite_eq_right i0]

lemma dq_one (Z : Fin 5 → ℂ) : D5 1 Z = 1 ∧ dq 1 Z = Z := by
  have a : D5 1 Z = 1 := by rw [D5, pu, pm]; field_simp [Complex.I_ne_zero]; ring
  have b : D0 1 Z = Z 0 := by rw [D0, pu, pm]; field_simp; ring
  refine ⟨a, funext fun i => ?_⟩
  rw [dq, a, b, div_one]; split_ifs with h
  · rw [h]
  · rfl

/-- The rotations keep the product. -/
lemma dq_iso {a : ℂ} (h : conj a = a⁻¹) (a0 : a ≠ 0) (V : Fin 5 → ℂ) {Z : Fin 5 → ℂ} (dV : D5 a V ≠ 0) (dZ : D5 a Z ≠ 0) :
    conj (D5 a V) * (D5 a Z * (1 - formC .dS (dq a Z) (bar (dq a V)))) = 1 - formC .dS Z (bar V) := by
  have e := pd_eq (dq a V) a0 dZ
  have np : pu (dq a V) = a⁻¹ * pu V / D5 a V := by rw [pu, (dq_ap a V).1, ← D_plus]; field_simp
  have nm : pm (dq a V) = a * pm V / D5 a V := by rw [pm, (dq_ap a V).1, ← D_minus]; field_simp
  obtain ⟨-, a1, a2, a3, a4⟩ := dq_ap a V
  have dV' : conj (D5 a V) ≠ 0 := (map_ne_zero _).2 dV
  have c : a * a⁻¹ = 1 := mul_inv_cancel₀ a0
  have p : conj (pu V) = conj (V 0) - Complex.I := by rw [pu, map_add, Complex.conj_I]; ring
  have m : conj (pm V) = conj (V 0) + Complex.I := by rw [pm, map_sub, Complex.conj_I]; ring
  have k : conj (D5 a V) * pd (dq a V) Z a = a * (1 - formC .dS Z (bar V)) := by
    rw [pd, np, nm, a1, a2, a3, a4]
    simp only [map_div₀, map_mul, map_inv₀, h, inv_inv, map_add, map_sub, Complex.conj_I, formC, Space.sgn, Complex.ofReal_one, bar, pu, pm]
    field_simp
    linear_combination (-2 : ℂ) * Complex.I_sq
  refine mul_left_cancel₀ a0 ?_
  rw [← k, ← e]; ring

end RealTime.Spec
