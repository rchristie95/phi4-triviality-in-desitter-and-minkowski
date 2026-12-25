module

public import DSTriviality.MomConv

/-!
# The flow in the coupling: real analysis

`X`, `Y` are the sums of the two-point function against `1` and a character, as functions of the coupling.  `flow_ode`: `1/Y - 1/X ≤ γ J` up to an error of second order in the vertex with three logarithms.
-/

@[expose] public section

open Set

namespace DSTriviality.Mom

lemma inv_deriv {X : ℝ → ℝ} {x' s : ℝ} (h : HasDerivAt X x' s) (h0 : X s ≠ 0) : HasDerivAt (fun s => 1 / X s) (-x' / X s ^ 2) s := by
  simp only [one_div]; exact h.fun_inv h0

/-- **The inequality at the end of the flow.** -/
theorem flow_ode {X Y w0 wc : ℝ → ℝ} {α αc lam B m J P : ℝ} (J0 : 0 ≤ J) (α0 : 0 < α) (l0 : 0 ≤ lam) (B0 : 0 ≤ B) (m0 : 0 ≤ m)
    (dX : ∀ s ∈ Icc 0 J, HasDerivAt X (α * X s ^ 2 - 1 / 2 * w0 s) s) (dY : ∀ s ∈ Icc 0 J, HasDerivAt Y (αc * Y s ^ 2 - 1 / 2 * wc s) s)
    (Y0 : ∀ s ∈ Icc 0 J, 0 < Y s) (YX : ∀ s ∈ Icc 0 J, Y s ≤ X s) (start : Y 0 = X 0)
    (w1 : ∀ s ∈ Icc 0 J, 0 ≤ w0 s) (w2 : ∀ s ∈ Icc 0 J, w0 s ≤ 6 * lam * (α * B) * X s ^ 2) (hB : 6 * lam * B ≤ 1)
    (err : ∀ s ∈ Icc 0 J, wc s / Y s ^ 2 - w0 s / X s ^ 2 ≤ 18 * lam ^ 2 * α * (3 * B ^ 2 * ((X s / Y s) ^ 2 - 1) + 2 * B * m * X s))
    (hP : (α - αc) * J ≤ P) (γ0 : 0 ≤ α - αc)
    (small : 216 * lam ^ 2 * B ^ 2 * P ^ 2 * X J + (216 * lam ^ 2 * B ^ 2 * P + 36 * lam ^ 2 * B * m) * Real.log (1 + α * J * X J) < P) :
    1 / Y J - 1 / X J ≤ (α - αc) * J + (216 * lam ^ 2 * B ^ 2 * P ^ 2 * X J + (216 * lam ^ 2 * B ^ 2 * P + 36 * lam ^ 2 * B * m) * Real.log (1 + α * J * X J)) := by
  have X0 : ∀ s ∈ Icc 0 J, 0 < X s := fun s hs => (Y0 s hs).trans_le (YX s hs)
  have z : (0 : ℝ) ∈ Icc 0 J := left_mem_Icc.2 J0
  have e : J ∈ Icc 0 J := right_mem_Icc.2 J0
  have P0 : 0 ≤ P := (mul_nonneg γ0 J0).trans hP
  -- the derivative of `X`
  have x1 : ∀ s ∈ Icc 0 J, α / 2 * X s ^ 2 ≤ α * X s ^ 2 - 1 / 2 * w0 s := fun s hs => by
    have h := w2 s hs
    have : 6 * lam * (α * B) * X s ^ 2 ≤ α * X s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hB (show 0 ≤ α * X s ^ 2 by positivity)
      linarith
    linarith
  have mono : MonotoneOn X (Icc 0 J) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 J) (fun s hs => (dX s hs).continuousAt.continuousWithinAt) (fun s hs => (dX s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(dX s (interior_subset hs)).deriv]
    exact le_trans (by positivity) (x1 s (interior_subset hs))
  -- the lower bound for the start
  have st : X J ≤ X 0 * (1 + α * J * X J) := by
    have an : MonotoneOn (fun s => 1 / X s + α * s) (Icc 0 J) := by
      have d : ∀ s ∈ Icc 0 J, HasDerivAt (fun s => 1 / X s + α * s) (-(α * X s ^ 2 - 1 / 2 * w0 s) / X s ^ 2 + α * 1) s := fun s hs =>
        (inv_deriv (dX s hs) (X0 s hs).ne').add ((hasDerivAt_id s).const_mul α)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 J) (fun s hs => (d s hs).continuousAt.continuousWithinAt) (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      have hs := interior_subset hs
      rw [(d s hs).deriv]
      have p := X0 s hs
      have : -(α * X s ^ 2 - 1 / 2 * w0 s) / X s ^ 2 + α * 1 = w0 s / (2 * X s ^ 2) := by field_simp; ring
      rw [this]; exact div_nonneg (w1 s hs) (by positivity)
    have h := an z e J0
    simp only [mul_zero, add_zero] at h
    have p := X0 0 z
    have q := X0 J e
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg p.le q.le)
    have e1 : X 0 * X J * (1 / X 0) = X J := by field_simp
    have e2 : X 0 * X J * (1 / X J + α * J) = X 0 * (1 + α * J * X J) := by field_simp
    rwa [e1, e2] at h2
  set c1 := 216 * lam ^ 2 * B ^ 2 * P ^ 2 with hc1
  set c2 := 216 * lam ^ 2 * B ^ 2 * P + 36 * lam ^ 2 * B * m with hc2
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have lg : ∀ s ∈ Icc 0 J, c1 * (X s - X 0) + c2 * (Real.log (X s) - Real.log (X 0)) ≤ c1 * X J + c2 * Real.log (1 + α * J * X J) := fun s hs => by
    have a1 := mono hs e hs.2
    have p := X0 0 z
    have a2 : Real.log (X s) ≤ Real.log (X 0) + Real.log (1 + α * J * X J) := by
      have q := X0 J e
      rw [← Real.log_mul p.ne' (by positivity)]
      exact Real.log_le_log (X0 s hs) (a1.trans st)
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) c10) (mul_le_mul_of_nonneg_left (by linarith) c20)
  set D := fun s => 1 / Y s - 1 / X s with hD
  have dD : ∀ s ∈ Icc 0 J, HasDerivAt D (-(αc * Y s ^ 2 - 1 / 2 * wc s) / Y s ^ 2 - -(α * X s ^ 2 - 1 / 2 * w0 s) / X s ^ 2) s := fun s hs =>
    (inv_deriv (dY s hs) (Y0 s hs).ne').sub (inv_deriv (dX s hs) (X0 s hs).ne')
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  set R := c1 * X J + c2 * Real.log (1 + α * J * X J) with hR
  obtain ⟨δ, δ0, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * J ≤ ε ∧ δ * J ≤ P - R := by
    refine ⟨min ε (P - R) / (J + 1), div_pos (lt_min ε0 (by linarith)) (by linarith), ?_, ?_⟩
    all_goals
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    · have := min_le_left ε (P - R); nlinarith
    · have := min_le_right ε (P - R); nlinarith
  set φ := fun s => (α - αc + δ) * s + (c1 * (X s - X 0) + c2 * (Real.log (X s) - Real.log (X 0))) with hφ
  have dφ : ∀ s ∈ Icc 0 J, HasDerivAt φ ((α - αc + δ) * 1 + (c1 * (α * X s ^ 2 - 1 / 2 * w0 s) + c2 * ((α * X s ^ 2 - 1 / 2 * w0 s) / X s))) s := fun s hs =>
    ((hasDerivAt_id s).const_mul _).add ((((dX s hs).sub_const _).const_mul c1).add ((((dX s hs).log (X0 s hs).ne').sub_const _).const_mul c2))
  have main := image_le_of_deriv_right_lt_deriv_boundary' (f := D) (B := φ) (a := 0) (b := J) (fun s hs => (dD s hs).continuousAt.continuousWithinAt) (fun s hs => (dD s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [hD, hφ, start]) (fun s hs => (dφ s hs).continuousAt.continuousWithinAt) (fun s hs => (dφ s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun s hs' eq => ?_) e
  · refine main.trans ?_
    have := lg J e
    simp only [hφ]
    linarith
  · have hs := Ico_subset_Icc_self hs'
    have Xp := X0 s hs
    have Yp := Y0 s hs
    have D2 : D s ≤ 2 * P := by
      rw [eq]; simp only [hφ]
      have a1 := lg s hs
      have a2 : (α - αc) * s ≤ (α - αc) * J := mul_le_mul_of_nonneg_left hs.2 γ0
      have a3 : δ * s ≤ δ * J := mul_le_mul_of_nonneg_left hs.2 δ0.le
      linarith
    have D0 : 0 ≤ D s := sub_nonneg.2 (one_div_le_one_div_of_le Yp (YX s hs))
    have r : X s / Y s = 1 + D s * X s := by simp only [hD]; field_simp; ring
    have h := err s hs
    have k1 : (X s / Y s) ^ 2 - 1 ≤ 4 * P ^ 2 * X s ^ 2 + 4 * P * X s := by
      rw [r]
      have u := mul_le_mul_of_nonneg_right D2 Xp.le
      have u0 := mul_nonneg D0 Xp.le
      nlinarith
    have k2 : wc s / Y s ^ 2 - w0 s / X s ^ 2 ≤ 18 * lam ^ 2 * α * (3 * B ^ 2 * (4 * P ^ 2 * X s ^ 2 + 4 * P * X s) + 2 * B * m * X s) := h.trans (by gcongr)
    have e1 : -(αc * Y s ^ 2 - 1 / 2 * wc s) / Y s ^ 2 - -(α * X s ^ 2 - 1 / 2 * w0 s) / X s ^ 2 = α - αc + 1 / 2 * (wc s / Y s ^ 2 - w0 s / X s ^ 2) := by field_simp; ring
    have e2 : 1 / 2 * (18 * lam ^ 2 * α * (3 * B ^ 2 * (4 * P ^ 2 * X s ^ 2 + 4 * P * X s) + 2 * B * m * X s)) = c1 * (α / 2 * X s ^ 2) + c2 * (α / 2 * X s ^ 2 / X s) := by
      rw [hc1, hc2]; field_simp; ring
    have e3 : c1 * (α / 2 * X s ^ 2) + c2 * (α / 2 * X s ^ 2 / X s) ≤ c1 * (α * X s ^ 2 - 1 / 2 * w0 s) + c2 * ((α * X s ^ 2 - 1 / 2 * w0 s) / X s) :=
      add_le_add (mul_le_mul_of_nonneg_left (x1 s hs) c10) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (x1 s hs) Xp.le) c20)
    rw [e1]; linarith

end DSTriviality.Mom
