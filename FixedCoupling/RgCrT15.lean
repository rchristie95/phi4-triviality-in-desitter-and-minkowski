import FixedCoupling.RgCrT13
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
/-!
# Continuity of one step, part 6: Gaussian integrals with converging covariance and integrand

The noise is `Γ^{1/2} x`, `x` standard. If the integrands converge locally uniformly (`crT_c`) and are bounded in `L²`, the integrals converge (Vitali).
-/
open Finset Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Vitali, with a bound of the second moments. -/
theorem crT_vitali {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} {f₀ : Ω → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    {M : ℝ≥0} (hM : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ ≤ M) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) (h0 : Integrable f₀ μ) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
  have ui : UnifIntegrable f 1 μ := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
    by_cases ht : ε = ⊤
    · exact ⟨0, fun n => by rw [ht]; exact le_top⟩
    have hε' : ε.toNNReal ≠ 0 := fun h => by simp [ENNReal.toNNReal_eq_zero_iff, hε.ne', ht] at h
    refine ⟨M / ε.toNNReal + 1, fun n => ?_⟩
    set C : ℝ≥0 := M / ε.toNNReal + 1
    have hC : (C : ENNReal) ≠ 0 := by simp [C]
    have hC' : (C : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    rw [eLpNorm_one_eq_lintegral_eNorm]
    calc ∫⁻ x, ‖{x | C ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ∂μ ≤ ∫⁻ x, (C : ENNReal)⁻¹ * ‖f n x‖ₑ ^ 2 ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : C ≤ ‖f n x‖₊
          · rw [Set.indicator_of_mem (by exact hx)]
            have : (C : ENNReal) ≤ ‖f n x‖ₑ := by exact_mod_cast hx
            calc ‖f n x‖ₑ = (C : ENNReal)⁻¹ * (C * ‖f n x‖ₑ) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC hC', one_mul]
              _ ≤ _ := by rw [sq]; gcongr
          · rw [Set.indicator_of_notMem (by exact hx)]; simp
      _ = (C : ENNReal)⁻¹ * ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ := lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hC)
      _ ≤ (C : ENNReal)⁻¹ * M := by gcongr; exact hM n
      _ ≤ (C : ENNReal)⁻¹ * (C * ε) := by
          gcongr
          rw [← ENNReal.coe_toNNReal ht, ← ENNReal.coe_mul]
          norm_cast
          simp only [C, add_mul, div_mul_cancel₀ _ hε', one_mul]; exact le_self_add
      _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC hC', one_mul]
    exact (hf n).indicator₀ (nullMeasurableSet_le aemeasurable_const (hf n).aemeasurable.nnnorm)
  have h1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf (memLp_one_iff_integrable.2 h0) ui (ae_of_all _ h)
  refine tendsto_integral_of_L1' f₀ (Eventually.of_forall fun n => ?_) h1
  have h2 : ∫⁻ x, ‖f n x‖ₑ ∂μ < ⊤ := by
    calc ∫⁻ x, ‖f n x‖ₑ ∂μ ≤ ∫⁻ x, (1 + ‖f n x‖ₑ ^ 2) ∂μ := lintegral_mono fun x => by
          rcases le_total ‖f n x‖ₑ 1 with h | h
          · exact h.trans le_self_add
          · calc ‖f n x‖ₑ = 1 * ‖f n x‖ₑ := (one_mul _).symm
              _ ≤ ‖f n x‖ₑ * ‖f n x‖ₑ := by gcongr
              _ = ‖f n x‖ₑ ^ 2 := (sq _).symm
              _ ≤ _ := le_add_self
      _ = 1 + ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ := by rw [lintegral_add_left measurable_const]; simp
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, (hM n).trans_lt ENNReal.coe_lt_top⟩
  exact ⟨hf n, h2⟩

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem crT_sqrt {C : ℕ → Matrix ι ι ℝ} {C₀ : Matrix ι ι ℝ} (p : ∀ n, (C n).PosSemidef) (p0 : C₀.PosSemidef)
    (h : ∀ x y, Tendsto (fun n => C n x y) atTop (𝓝 (C₀ x y))) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun n => toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (C n)) x) atTop (𝓝 (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C₀) x)) := by
  have h1 : Tendsto C atTop (𝓝 C₀) := tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => h x y
  have h2 : Tendsto (fun n => CFC.sqrt (C n)) atTop (𝓝 (CFC.sqrt C₀)) :=
    ((CFC.continuousOn_sqrt (A := Matrix ι ι ℝ)) C₀ p0.nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => (p n).nonneg⟩)
  have h3 : ∀ i j, Tendsto (fun n => CFC.sqrt (C n) i j) atTop (𝓝 (CFC.sqrt C₀ i j)) := fun i j => ((h2.apply_nhds i).apply_nhds j)
  refine ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  exact tendsto_finsetSum _ fun j _ => (h3 i j).mul_const _
end
section
variable {L N : ℕ} [NeZero L]
open scoped MatrixOrder in
/-- **The integrals converge.** -/
theorem crT_int_lim {C : ℕ → st_Cov L N} {C₀ : st_Cov L N} (hC : crT_MC C C₀) (p : ∀ n, (C n).PosSemidef) (p0 : C₀.PosSemidef) {F : ℕ → st_Fn L N} {F₀ : st_Fn L N}
    (hF : crT_c F F₀) (c : ∀ n, Continuous (F n)) (c0 : Continuous F₀) {M : ℝ≥0} (hM : ∀ n, ∫⁻ ζ, ‖F n (WithLp.ofLp ζ)‖ₑ ^ 2 ∂(st_P (C n)) ≤ M)
    (h0 : Integrable (fun ζ => F₀ (WithLp.ofLp ζ)) (st_P C₀)) :
    Tendsto (fun n => ∫ ζ, F n (WithLp.ofLp ζ) ∂(st_P (C n))) atTop (𝓝 (∫ ζ, F₀ (WithLp.ofLp ζ) ∂(st_P C₀))) := by
  let A : st_Cov L N → EuclideanSpace ℝ (norm_Site 4 (L ^ N)) → EuclideanSpace ℝ (norm_Site 4 (L ^ N)) := fun C x =>
    0 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) x
  have hA : ∀ C, Measurable (A C) := fun C => by fun_prop
  have hP : ∀ C : st_Cov L N, st_P C = (stdGaussian (EuclideanSpace ℝ (norm_Site 4 (L ^ N)))).map (A C) := fun _ => rfl
  have cc : ∀ {F : st_Fn L N}, Continuous F → Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => F (WithLp.ofLp ζ) := fun h =>
    h.comp (PiLp.continuous_ofLp 2 _)
  have e : ∀ (C : st_Cov L N) {F : st_Fn L N}, Continuous F → ∫ ζ, F (WithLp.ofLp ζ) ∂(st_P C) =
      ∫ x, F (WithLp.ofLp (A C x)) ∂(stdGaussian (EuclideanSpace ℝ (norm_Site 4 (L ^ N)))) := fun C F h => by
    rw [hP, integral_map (hA C).aemeasurable (cc h).aestronglyMeasurable]
  rw [e C₀ c0]; simp only [e _ (c _)]
  refine crT_vitali (M := M) (fun n => ((cc (c n)).measurable.comp (hA _)).aestronglyMeasurable) (fun n => ?_) (fun x => ?_) ?_
  · refine le_trans (le_of_eq ?_) (hM n)
    rw [hP, lintegral_map ((cc (c n)).measurable.eNorm.pow_const 2) (hA _)]
  · have h1 := crT_sqrt p p0 hC x
    have h2 : Tendsto (fun n => WithLp.ofLp (A (C n) x)) atTop (𝓝 (WithLp.ofLp (A C₀ x))) :=
      ((PiLp.continuous_ofLp 2 _).tendsto _).comp (h1.const_add 0)
    exact (hF _).comp (tendsto_id.prodMk h2)
  · rw [hP] at h0; exact h0.comp_measurable (hA _)
end
end Rg
