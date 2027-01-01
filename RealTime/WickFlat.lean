import RealTime.WickCov
import RealTime.WickStatement
import DSTriviality.ConeDense

/-!
# The one-particle vectors on Minkowski space

`wv_box`: the one-particle vector of `□h` is zero.  `wv_cont`: the one-particle vector depends continuously on the Schwartz function.
-/

open Filter Topology MeasureTheory LineDeriv FourierTransform
open scoped ComplexConjugate InnerProductSpace Real SchwartzMap Matrix

namespace RealTime.Wick

open FlatTriviality hiding cone
open DSTriviality DSTriviality.Mink DSTriviality.Flat

/-! ### The wave equation -/

/-- Real Schwartz functions as complex ones. -/
noncomputable def cplx : 𝓢(R4, ℝ) →L[ℝ] 𝓢(R4, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM

lemma wf_four (h : 𝓢(R4, ℝ)) (p : P) : wf h p = 𝓕 (cplx h) (qv p) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, wf]
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, qv_ph, smul_eq_mul]
  rw [mul_comm]; rfl

lemma cplx_deriv (m : R4) (h : 𝓢(R4, ℝ)) : cplx (∂_{m} h) = ∂_{m} (cplx h) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change ((∂_{m} h x : ℝ) : ℂ) = fderiv ℝ (fun y => (h y : ℂ)) x m
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have := (Complex.ofRealCLM.hasFDerivAt.comp x h.differentiableAt.hasFDerivAt).fderiv
  rw [show (fun y => (h y : ℂ)) = Complex.ofRealCLM ∘ h from rfl, this]; rfl

lemma four_deriv (m : R4) (f : 𝓢(R4, ℂ)) (ξ : R4) : 𝓕 (∂_{m} f) ξ = (2 * π * Complex.I) * ((inner ℝ ξ m : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have : (inner ℝ · m).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, smul_eq_mul, Complex.real_smul]; ring

lemma wf_deriv (i : Fin 4) (h : 𝓢(R4, ℝ)) (p : P) : wf (∂_{axis i} (∂_{axis i} h)) p = -(2 * π) ^ 2 * ((qv p i) ^ 2 : ℝ) * wf h p := by
  rw [wf_four, cplx_deriv, cplx_deriv, four_deriv, four_deriv, wf_four]
  have : inner ℝ (qv p) (axis i) = qv p i := by simp [axis, EuclideanSpace.inner_single_right]
  rw [this]; push_cast
  linear_combination (2 * π) ^ 2 * (qv p i : ℂ) ^ 2 * 𝓕 (cplx h) (qv p) * Complex.I_sq

lemma wf_sub (h g : 𝓢(R4, ℝ)) (p : P) : wf (h - g) p = wf h p - wf g p := by
  rw [wf_four, wf_four, wf_four, map_sub, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg]; rfl

/-- On the light cone the Fourier transform of `□h` vanishes. -/
lemma wf_box (h : 𝓢(R4, ℝ)) (p : P) : wf (box h) p = 0 := by
  have q : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have q : ((‖p‖ : ℝ) : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) q
  unfold box
  rw [wf_sub, wf_sub, wf_sub, wf_deriv, wf_deriv, wf_deriv, wf_deriv]
  simp only [qv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination (-(2 * π : ℂ) ^ 2 * ((2 * π : ℂ)⁻¹) ^ 2 * wf h p) * q

lemma wv_box (h : 𝓢(R4, ℝ)) : wv (box h) = 0 := by
  refine Lp.ext ?_
  filter_upwards [wv_ae (box h), Lp.coeFn_zero ℂ 2 cone] with p a b
  rw [a, b, wf_box, mul_zero]; rfl

/-! ### Continuity in the test function -/

/-- A continuous seminorm that bounds the one-particle vectors. -/
noncomputable def sn (h : 𝓢(R4, ℝ)) : ℝ := 2 * SchwartzMap.seminorm ℝ 0 0 (𝓕 (cplx h)) + 2 * (2 * π) ^ 2 * SchwartzMap.seminorm ℝ 2 0 (𝓕 (cplx h))

lemma sn_cont : Continuous sn := by
  have a : Continuous fun h => 𝓕 (cplx h) := (FourierTransform.continuous_fourier (E := 𝓢(R4, ℂ)) (F := 𝓢(R4, ℂ))).comp cplx.continuous
  have b : ∀ i j, Continuous (SchwartzMap.seminorm ℝ i j : 𝓢(R4, ℂ) → ℝ) := fun i j => (schwartz_withSeminorms ℝ R4 ℂ).continuous_seminorm (i, j)
  unfold sn
  exact (((b 0 0).comp a).const_mul _).add (((b 2 0).comp a).const_mul _)

lemma wf_le (h : 𝓢(R4, ℝ)) (p : P) : (1 + ‖p‖) ^ 2 * ‖wf h p‖ ≤ sn h := by
  have pi0 := Real.pi_pos
  have a1 := SchwartzMap.norm_le_seminorm ℝ (𝓕 (cplx h)) (qv p)
  have a2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 (cplx h)) 2 (qv p)
  rw [← wf_four] at a1 a2
  have a3 : ‖p‖ ^ 2 ≤ (2 * π) ^ 2 * ‖qv p‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have := mul_le_mul_of_nonneg_left (qv_norm p) (by positivity : 0 ≤ 2 * π)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have a4 : ‖p‖ ^ 2 * ‖wf h p‖ ≤ (2 * π) ^ 2 * SchwartzMap.seminorm ℝ 2 0 (𝓕 (cplx h)) := by
    calc _ ≤ (2 * π) ^ 2 * ‖qv p‖ ^ 2 * ‖wf h p‖ := mul_le_mul_of_nonneg_right a3 (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have a5 : (1 + ‖p‖) ^ 2 ≤ 2 + 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖p‖)]
  calc _ ≤ (2 + 2 * ‖p‖ ^ 2) * ‖wf h p‖ := mul_le_mul_of_nonneg_right a5 (norm_nonneg _)
    _ ≤ _ := by unfold sn; linarith

lemma wv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖wv h‖ ≤ C * sn h := by
  set I := ∫ p : P, (1 + ‖p‖) ^ (-4 : ℝ) ∂cone with hI
  have I0 : 0 ≤ I := integral_nonneg fun p => by positivity
  refine ⟨|c0| * √I, by positivity, fun h => ?_⟩
  have s0 : 0 ≤ sn h := le_trans (by positivity) (wf_le h 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  have a : ((‖wv h‖ ^ 2 : ℝ) : ℂ) = ((c0 * c0 * ∫ p, ‖wf h p‖ ^ 2 ∂cone : ℝ) : ℂ) := by
    have := wv_ip h h
    rw [inner_self_eq_norm_sq_to_K] at this
    rw [Complex.ofReal_pow]
    refine this.trans ?_
    rw [Complex.ofReal_mul (c0 * c0)]
    congr 1
    refine Eq.trans ?_ integral_complex_ofReal
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change conj (wf h p) * wf h p = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have a := Complex.ofReal_injective a
  have b : ∫ p, ‖wf h p‖ ^ 2 ∂cone ≤ sn h ^ 2 * I := by
    rw [hI, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) (dec_int.const_mul _) (ae_of_all _ fun p => ?_)
    have q : 0 < 1 + ‖p‖ := by positivity
    simp only
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg q.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖wf h p‖ ^ 2 * (1 + ‖p‖) ^ 4 = ((1 + ‖p‖) ^ 2 * ‖wf h p‖) ^ 2 := by ring
      _ ≤ sn h ^ 2 := pow_le_pow_left₀ (by positivity) (wf_le h p) 2
  rw [a, mul_pow, mul_pow, Real.sq_sqrt I0, sq_abs, sq c0]
  calc _ ≤ c0 * c0 * (sn h ^ 2 * I) := mul_le_mul_of_nonneg_left b (mul_self_nonneg _)
    _ = _ := by ring

/-- **Temperedness of the one-particle vectors**: `h ↦ φ(h)Ω` is continuous on Schwartz space. -/
theorem wv_cont : Continuous wv := by
  obtain ⟨C, C0, hC⟩ := wv_le
  refine continuous_iff_continuousAt.2 fun h => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have a : ∀ g, ‖wv g - wv h‖ ≤ C * sn (g - h) := fun g => by rw [← show wv (g - h) = wv g - wv h from wL.map_sub g h]; exact hC _
  have c : Continuous fun g => C * sn (g - h) := (sn_cont.comp (continuous_id.sub continuous_const)).const_mul C
  have z : C * sn (h - h) = 0 := by rw [sub_self]; simp [sn]
  refine squeeze_zero (fun _ => norm_nonneg _) a ?_
  have := c.tendsto h
  rwa [z] at this

end RealTime.Wick
