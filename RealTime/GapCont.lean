import RealTime.GapHalf

/-!
# The reflection inequality for continuum limits
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

/-! ### Second moments of limits -/

lemma gauss_sq (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) ∧ ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  refine ⟨(memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq, ?_⟩
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa using h

/-- If the characteristic functions of linear combinations approach those of normal laws with bounded variances, the variances converge to the second moments of the limit. -/
lemma mom_lim {k : ℕ} {X : ℕ → Cfg → Fin k → ℝ} {P : ℕ → ProbabilityMeasure Cfg} {ν : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (X n φ) ∂(P n : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ) {V : ℕ → ℝ} {C : ℝ}
    (Vb : ∀ᶠ n in atTop, V n ∈ Set.Icc 0 C) (ch : ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * ∑ i, c i * X n φ i : ℝ) * Complex.I) ∂(P n : Measure Cfg) - (Real.exp (-V n * u ^ 2 / 2) : ℂ)) atTop (𝓝 0)) :
    Integrable (fun x => (∑ i, c i * x i) ^ 2) (ν : Measure (Fin k → ℝ)) ∧ Tendsto V atTop (𝓝 (∫ x, (∑ i, c i * x i) ^ 2 ∂(ν : Measure (Fin k → ℝ)))) := by
  let E : ℝ → BoundedContinuousFunction (Fin k → ℝ) ℂ := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have q : ∀ u : ℝ, Tendsto (fun n => (Real.exp (-V n * u ^ 2 / 2) : ℂ)) atTop (𝓝 (∫ x, Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)))) := fun u => by
    have := (lim (E u)).sub (ch u)
    rw [sub_zero] at this
    exact this.congr fun n => sub_sub_cancel _ _
  -- the variances converge
  obtain ⟨v, v0, hv⟩ : ∃ v : ℝ, 0 ≤ v ∧ Tendsto V atTop (𝓝 v) := by
    have a := (Complex.continuous_re.tendsto _).comp (q 1)
    have a : Tendsto (fun n => Real.exp (-V n * 1 ^ 2 / 2)) atTop (𝓝 (∫ x, Complex.exp (((1 : ℝ) * ∑ i, c i * x i : ℝ) * Complex.I) ∂(ν : Measure (Fin k → ℝ))).re) := a.congr fun n => by
      simp only [Function.comp_apply, Complex.ofReal_re]
    set r := (∫ x, Complex.exp (((1 : ℝ) * ∑ i, c i * x i : ℝ) * Complex.I) ∂(ν : Measure (Fin k → ℝ))).re
    have r0 : 0 < r := (Real.exp_pos (-C / 2)).trans_le (ge_of_tendsto a (Vb.mono fun n h => Real.exp_le_exp.2 (by have := h.2; linarith)))
    have b := ((Real.continuousAt_log r0.ne').tendsto.comp a).const_mul (-2)
    have b : Tendsto V atTop (𝓝 (-2 * Real.log r)) := b.congr fun n => by simp only [Function.comp_apply, Real.log_exp]; ring
    exact ⟨_, ge_of_tendsto b (Vb.mono fun n h => h.1), b⟩
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have pm : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have law : (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun ?_
    ext u
    rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have l3 : Tendsto (fun m => (Real.exp (-V m * u ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * u ^ 2 / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((hv.neg.mul_const _).div_const 2))
    have e := tendsto_nhds_unique (q u) l3
    have e' : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)) = (Real.exp (-v * u ^ 2 / 2) : ℂ) := by
      rw [← e]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)
      push_cast; rfl
    rw [e', Real.coe_toNNReal v v0]
    push_cast; congr 1; ring
  obtain ⟨g1, g2⟩ := gauss_sq v.toNNReal
  rw [← law] at g1 g2
  rw [integral_map mc.aemeasurable (by fun_prop), Real.coe_toNNReal v v0] at g2
  exact ⟨(integrable_map_measure (by fun_prop) mc.aemeasurable).1 g1, by rw [g2]; exact hv⟩

/-! ### Test functions -/

/-- `y₃³ f`. -/
noncomputable def up3 (f : Test) (y : Fin 4 → ℝ) : ℝ := y 3 ^ 3 * f y

lemma up3_in {f : Test} (hf : PosIn f) : Inside (up3 f) := by
  have s : Function.support (up3 f) ⊆ Function.support f := fun y hy h => hy (by change y 3 ^ 3 * f y = 0; rw [h, mul_zero])
  refine ⟨((continuous_apply 3).pow 3).mul f.continuous, f.hasCompactSupport.mono s, (closure_mono s).trans hf.2⟩

lemma ww_up3 {f : Test} (hf : PosIn f) : ww (up3 f) = f := by
  ext y
  by_cases h : f y = 0
  · simp [ww, up3, h]
  · have : 0 < y 3 := hf.2 (subset_tsupport _ h)
    unfold ww up3
    field_simp

lemma up3_nn {f : Test} (hf : PosIn f) (y : Fin 4 → ℝ) : 0 ≤ up3 f y := by
  by_cases h : f y = 0
  · simp [up3, h]
  · have : 0 < y 3 := hf.2 (subset_tsupport _ h)
    have := hf.1 y
    unfold up3; positivity

lemma WW_up3 {f : Test} (hf : PosIn f) : WW (up3_in hf) = f := by ext y; exact congrFun (ww_up3 hf) y

lemma TA_up3 {f : Test} (hf : PosIn f) (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) (φ : Site → ℝ) : TA (Sig μ L) L (up3 f) φ = T μ L f φ := by
  rw [TA_TT (up3_in hf), ww_up3 hf]; rfl

end RealTime.Gap
