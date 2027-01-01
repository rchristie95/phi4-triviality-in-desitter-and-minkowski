import RealTime.DsMThOrbit
import RealTime.DsMThBound

/-!
# The generator of the time translations on test functions

`gL g = ∑ xᵢ ∂ᵢ g + 4 g` is the derivative of the dilations.  `Wz_der`: inside the strip `d/dz ⟨χ, Wz m g z⟩ = ⟨χ, Wz m (gL g) z⟩`.  Consequences on the boundary: `Wz_rder` (the derivative in the real
time) and `Wz_near` (the distance to the values inside the strip, with the decay at late times).
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap ContDiff LineDeriv

namespace RealTime.DsM.Th

open DSTriviality.Mink

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ}

/-- The generator. -/
noncomputable def gL (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := fderiv ℝ g x x + 4 * g x

lemma gL_supp : tsupport (gL g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra k
  refine hx ?_
  have a : fderiv ℝ g x = 0 := by
    by_contra q; exact k (support_fderiv_subset ℝ q)
  simp [gL, a, image_eq_zero_of_notMem_tsupport k]

lemma gL_tf (h : Tf g) : Tf (gL g) := by
  refine ⟨?_, h.2.mono' ((subset_tsupport _).trans gL_supp)⟩
  exact ((h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id).add (contDiff_const.mul h.1)

lemma gL_inC (c : InC g) : InC (gL g) := fun x hx => c x (gL_supp hx)

/-- The derivative of the Laplace transform under dilations of the momentum. -/
lemma lap_der (h : Tf g) (q : Fin 4 → ℂ) {z : ℂ} (gd : Good g fun i => cexp (-z) * q i) :
    HasDerivAt (fun z => lap g fun i => cexp (-z) * q i) (lap (gL g) fun i => cexp (-z) * q i) z := by
  have dq : ∀ (z : ℂ) x, dt (fun i => cexp (-z) * q i) x = cexp (-z) * dt q x := fun z x => by
    unfold dt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨A, hA⟩ := h.2.isCompact.exists_bound_of_continuousOn (dt_cont q).continuousOn
  have A' : ∀ x, g x ≠ 0 → ‖dt q x‖ ≤ |A| := fun x hx => (hA x (subset_tsupport _ hx)).trans (le_abs_self _)
  set B := Real.exp (|z.re| + 1) * |A| with hB
  have b1 : ∀ w ∈ Metric.ball z 1, ∀ x, g x ≠ 0 → ‖cexp (-w) * dt q x‖ ≤ B := fun w hw x hx => by
    rw [norm_mul, norm_exp, neg_re]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (A' x hx) (norm_nonneg _) (Real.exp_pos _).le
    have := (abs_re_le_norm (w - z)).trans (show ‖w - z‖ ≤ 1 by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hw).le)
    rw [sub_re] at this
    linarith [(abs_le.1 this).1, neg_abs_le z.re]
  have gi : Integrable g := h.int
  have cg : Continuous fun x => (g x : ℂ) := continuous_ofReal.comp h.1.continuous
  have cd := dt_cont q
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := (volume : Measure (Fin 4 → ℝ))) (F := fun z x => (g x : ℂ) * cexp (I * (cexp (-z) * dt q x)))
    (F' := fun z x => (g x : ℂ) * (cexp (I * (cexp (-z) * dt q x)) * (I * (-cexp (-z) * dt q x)))) (bound := fun x => ‖g x‖ * (Real.exp B * B)) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (by fun_prop : Continuous fun x => (g x : ℂ) * cexp (I * (cexp (-w) * dt q x))).aestronglyMeasurable) ?_
    (by fun_prop : Continuous fun x => (g x : ℂ) * (cexp (I * (cexp (-z) * dt q x)) * (I * (-cexp (-z) * dt q x)))).aestronglyMeasurable (ae_of_all _ fun x w hw => ?_) (gi.norm.mul_const _) (ae_of_all _ fun x w _ => ?_)
  · have k := key.2
    unfold lap
    simp only [dq]
    refine k.congr_deriv ?_
    -- integration by parts
    have tx : ∀ i, Tf fun x => x i * g x := fun i => ⟨(by fun_prop : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => x i).mul h.1, h.2.mul_left⟩
    let u : 𝓢(Fin 4 → ℝ, ℝ) := h.2.toSchwartzMap h.1
    let v : Fin 4 → 𝓢(Fin 4 → ℝ, ℝ) := fun i => (tx i).2.toSchwartzMap (tx i).1
    have sv : ∀ i, tsupport (v i) ⊆ tsupport u := fun i => tsupport_mul_subset_right (f := fun x : Fin 4 → ℝ => x i) (g := g)
    have gd' : Good u fun i => cexp (-z) * q i := gd
    have ibp := fun i => lap_ibp u gd' i (sv i)
    have dv : ∀ i x, dd i (v i) x = g x + x i * fderiv ℝ g x (Pi.single i 1) := fun i x => by
      have e := SchwartzMap.lineDerivOp_apply_eq_fderiv (m := (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) (f := v i) (x := x)
      refine e.trans ?_
      have p : HasFDerivAt (fun x : Fin 4 → ℝ => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
      have d := p.mul (h.1.differentiable (by simp) x).hasFDerivAt
      have d' : fderiv ℝ (v i) x = _ := d.fderiv
      rw [d']; simp; ring
    have s1 : ∀ x, gL g x = ∑ i, dd i (v i) x := fun x => by
      simp only [dv, Finset.sum_add_distrib]
      have : fderiv ℝ g x x = ∑ i, x i * fderiv ℝ g x (Pi.single i 1) := by
        conv_lhs => rw [show x = ∑ i, x i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        have e : ∀ y : Fin 4 → ℝ, y = x → ∑ i, fderiv ℝ g y (x i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) = ∑ i, x i * fderiv ℝ g x (Pi.single i 1) := fun y hy => by
          rw [hy]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        exact e _ (by ext j; simp [Finset.sum_apply, Pi.single_apply])
      unfold gL; rw [this]; simp; ring
    set E : (Fin 4 → ℝ) → ℂ := fun x => cexp (I * (cexp (-z) * dt q x)) with hE
    have E' : ∀ x, cexp (I * dt (fun i => cexp (-z) * q i) x) = E x := fun x => by rw [dq]
    have i1 : ∀ i, Integrable fun x => (dd i (v i) x : ℂ) * E x := fun i => by
      have := lap_int u gd' ((dd_supp i _).trans (sv i)); simp only [E'] at this; exact this
    have i2 : ∀ i, Integrable fun x => (v i x : ℂ) * E x := fun i => by
      have := lap_int u gd' (sv i); simp only [E'] at this; exact this
    have r1 : ∫ x, (gL g x : ℂ) * E x = ∑ i, ∫ x, (dd i (v i) x : ℂ) * E x := by
      rw [← integral_finsetSum _ fun i _ => i1 i]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [s1]; push_cast; rw [Finset.sum_mul]
    have r2 : ∀ i, ∫ x, (dd i (v i) x : ℂ) * E x = -I * (cexp (-z) * q i) * ∫ x, (v i x : ℂ) * E x := fun i => by
      have := ibp i
      unfold lap at this; simp only [E'] at this
      linear_combination I * this + (∫ x, (dd i (v i) x : ℂ) * E x) * I_sq
    rw [r1]
    simp only [r2]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (i2 i).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    have vi : ∀ i, v i x = x i * g x := fun i => rfl
    rw [show cexp (I * (cexp (-z) * dt q x)) = E x from rfl]
    simp only [vi, dt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  · refine (gi.norm.mul_const (Real.exp B)).mono' (by fun_prop : Continuous fun x => (g x : ℂ) * cexp (I * (cexp (-z) * dt q x))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_real]
    by_cases hx : g x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    rw [norm_mul, norm_I, one_mul]; exact b1 z (Metric.mem_ball_self one_pos) x hx
  · rw [norm_mul, norm_real]
    by_cases hx : g x = 0
    · simp [hx]
    have b := b1 w hw x hx
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_I, one_mul, neg_mul, norm_neg]
    refine mul_le_mul ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) b (norm_nonneg _) (Real.exp_pos _).le
    rw [norm_mul, norm_I, one_mul]; exact b
  · have e1 : HasDerivAt (fun z : ℂ => cexp (-z)) (-cexp (-w)) w := by simpa using (hasDerivAt_neg w).cexp
    exact (((e1.mul_const (dt q x)).const_mul I).cexp).const_mul _

end RealTime.DsM.Th
