import RealTime.SpecStatement
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Complex measures with a density, and their Fourier transforms

* `cmeas`, `cmeas_int`: the image of `g ν` under a map `p`, and integrals over it.
* `ft_zero`: if the Fourier transform of the image of `g ν` is zero, the image is zero.
* `ft_ext`: finite measures on energy-momentum space with the same Fourier transform are equal.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal

namespace RealTime.Spec

/-- The wave `exp(i (a₀p₀ - 𝐚·𝐩))`. -/
noncomputable def wv (a p : Fin 4 → ℝ) : ℂ := Complex.exp (Complex.I * mdot a p)

lemma mdot_cont : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => mdot z.1 z.2 := by unfold mdot; fun_prop

lemma wv_cont (a : Fin 4 → ℝ) : Continuous (wv a) := by
  have := mdot_cont.comp (Continuous.prodMk_right a)
  unfold wv; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp this))

lemma wv_norm (a p : Fin 4 → ℝ) : ‖wv a p‖ = 1 := by unfold wv; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma wv_neg (a p : Fin 4 → ℝ) : wv (-a) p = conj (wv a p) := by
  unfold wv; rw [← Complex.exp_conj]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; simp only [mdot, Pi.neg_apply]; push_cast; ring

/-- **Finite measures with the same Fourier transform are equal.** -/
theorem ft_ext {m m' : Measure (Fin 4 → ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m'] (h : ∀ a, ∫ p, wv a p ∂m = ∫ p, wv a p ∂m') : m = m' := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have e : ∀ p, Complex.exp (L p * Complex.I) = wv ![L (Pi.single 0 1), -L (Pi.single 1 1), -L (Pi.single 2 1), -L (Pi.single 3 1)] p := fun p => by
    have := LinearMap.pi_apply_eq_sum_univ L.toLinearMap p
    simp only [ContinuousLinearMap.coe_coe, Fin.sum_univ_four, smul_eq_mul] at this
    unfold wv mdot; rw [mul_comm]; congr 3
    have s : ∀ i : Fin 4, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := fun i => by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [this]; simp only [s]; simp; ring
  simp only [e, h]

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {ν : Measure Ω} {p : Ω → E} {g : Ω → ℂ}

/-- The image of `g ν` under `p`. -/
noncomputable def cmeas (ν : Measure Ω) (p : Ω → E) (g : Ω → ℂ) : ComplexMeasure E := (ν.withDensityᵥ g).map p

lemma cmeas_apply (hp : Measurable p) (hg : Integrable g ν) {B : Set E} (hB : MeasurableSet B) : cmeas ν p g B = ∫ ω in p ⁻¹' B, g ω ∂ν := by
  rw [cmeas, VectorMeasure.map_apply _ hp hB, withDensityᵥ_apply hg (hp hB)]

lemma cmeas_fin (hp : Measurable p) (hg : Integrable g ν) : IsFiniteMeasure (cmeas ν p g).variation := by
  have f : IsFiniteMeasure (ν.withDensity fun ω => ‖g ω‖ₑ) := isFiniteMeasure_withDensity hg.2.ne
  refine isFiniteMeasure_of_le ((ν.withDensity fun ω => ‖g ω‖ₑ).map p) (VectorMeasure.variation_le_of_forall_eNorm_le fun B hB => ?_)
  rw [cmeas_apply hp hg hB, Measure.map_apply hp hB, withDensity_apply _ (hp hB)]
  exact eNorm_integral_le_lintegral_eNorm _

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma ind_mul {S : Set E} (c : ℂ) (ω : Ω) : S.indicator (fun _ => c) (p ω) * g ω = (p ⁻¹' S).indicator (fun a => c * g a) ω := by
  by_cases h : p ω ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ p ⁻¹' S from h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉ p ⁻¹' S from h), zero_mul]

/-- **Integrals over the image of `g ν`.** -/
theorem cmeas_int (hp : Measurable p) (hg : Integrable g ν) {F : E → ℂ} (hF : StronglyMeasurable F) {C : ℝ} (C0 : 0 ≤ C) (hC : ∀ x, ‖F x‖ ≤ C) :
    ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; cmeas ν p g] = ∫ ω, F (p ω) * g ω ∂ν := by
  have fin := cmeas_fin hp hg
  have simple : ∀ G : SimpleFunc E ℂ, ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; cmeas ν p g] = ∫ ω, G (p ω) * g ω ∂ν := fun G => by
    have e : ∀ x, G x = ∑ c ∈ G.range, (G ⁻¹' {c}).indicator (fun _ => c) x := fun x => by
      rw [Finset.sum_eq_single (G x)]
      · simp
      · intro c _ hc; rw [Set.indicator_of_notMem]; simpa using hc.symm
      · intro h; exact absurd (SimpleFunc.mem_range_self G x) h
    simp only [e]
    have m : ∀ c, MeasurableSet (G ⁻¹' {c}) := fun c => G.measurableSet_fiber c
    have i1 : ∀ c ∈ G.range, (cmeas ν p g).Integrable ((G ⁻¹' {c}).indicator fun _ => c) := fun c _ => (integrable_const c).indicator (m c)
    rw [VectorMeasure.integral_finsetSum _ i1]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [VectorMeasure.integral_indicator (m c), VectorMeasure.setIntegral_const, cmeas_apply hp hg (m c), ContinuousLinearMap.mul_apply', ← integral_const_mul, ← integral_indicator (hp (m c))]
      exact integral_congr_ae (ae_of_all _ fun ω => (ind_mul (p := p) (g := g) (S := G ⁻¹' {c}) c ω).symm)
    · intro c _
      exact (hg.const_mul c).indicator (hp (m c)) |>.congr (ae_of_all _ fun ω => (ind_mul (p := p) (g := g) (S := G ⁻¹' {c}) c ω).symm)
  have l1 : Tendsto (fun n => ∫ᵛ x, hF.approxBounded C n x ∂[ContinuousLinearMap.mul ℝ ℂ; cmeas ν p g]) atTop (𝓝 (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; cmeas ν p g])) := VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hF.approxBounded C n).aestronglyMeasurable) (integrable_const C) (fun n => ae_of_all _ fun x => hF.norm_approxBounded_le C0 n x) (ae_of_all _ fun x => hF.tendsto_approxBounded_of_norm_le (hC x))
  have l2 := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun n ω => hF.approxBounded C n (p ω) * g ω) (f := fun ω => F (p ω) * g ω) (fun ω => C * ‖g ω‖)
    (fun n => ((hF.approxBounded C n).measurable.comp hp).aestronglyMeasurable.mul hg.1) (hg.norm.const_mul C) (fun n => ae_of_all _ fun ω => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF.norm_approxBounded_le C0 n _) (norm_nonneg _)) (ae_of_all _ fun ω => (hF.tendsto_approxBounded_of_norm_le (hC (p ω))).mul_const _)
  simp only [simple] at l1
  exact tendsto_nhds_unique l1 l2

/-- A real density whose image has Fourier transform zero. -/
lemma ft_zero_re {p : Ω → Fin 4 → ℝ} (hp : Measurable p) {h : Ω → ℝ} (hh : Integrable h ν) (z : ∀ a, ∫ ω, wv a (p ω) * (h ω : ℂ) ∂ν = 0) {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) :
    ∫ ω in p ⁻¹' B, h ω ∂ν = 0 := by
  have f1 : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (h ω)) := isFiniteMeasure_withDensity_ofReal hh.2
  have f2 : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-h ω)) := isFiniteMeasure_withDensity_ofReal hh.neg.2
  have key : ∀ k : Ω → ℝ, Integrable k ν → ∀ a, ∫ q, wv a q ∂(ν.withDensity fun ω => ENNReal.ofReal (k ω)).map p = ∫ ω, wv a (p ω) * (max (k ω) 0 : ℝ) ∂ν := fun k hk a => by
    rw [integral_map hp.aemeasurable (wv_cont a).aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀ hk.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]; rw [mul_comm]
  have bd : ∀ (k : Ω → ℝ), Integrable k ν → ∀ a, Integrable (fun ω => wv a (p ω) * (k ω : ℂ)) ν := fun k hk a =>
    hk.ofReal.bdd_mul (c := 1) ((wv_cont a).measurable.comp hp).aestronglyMeasurable (ae_of_all _ fun ω => (wv_norm a _).le)
  have e := ft_ext (m := (ν.withDensity fun ω => ENNReal.ofReal (h ω)).map p) (m' := (ν.withDensity fun ω => ENNReal.ofReal (-h ω)).map p) fun a => by
    rw [key h hh a, key (fun ω => -h ω) hh.neg a, ← sub_eq_zero, ← integral_sub (bd _ hh.pos_part a) (bd (fun ω => max (-h ω) 0) hh.neg.pos_part a), ← z a]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [← mul_sub]; congr 1
    rw [← Complex.ofReal_sub]; congr 1
    have := max_zero_sub_max_neg_zero_eq_self (h ω)
    exact this
  have e' := congrArg (fun m => (m B).toReal) e
  simp only [Measure.map_apply hp hB, withDensity_apply _ (hp hB)] at e'
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh.integrableOn, e', sub_self]

/-- **A density whose image has Fourier transform zero has image zero.** -/
theorem ft_zero {p : Ω → Fin 4 → ℝ} (hp : Measurable p) (hg : Integrable g ν) (z : ∀ a, ∫ ω, wv a (p ω) * g ω ∂ν = 0) {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) :
    ∫ ω in p ⁻¹' B, g ω ∂ν = 0 := by
  have bd : ∀ (k : Ω → ℂ), Integrable k ν → ∀ a, Integrable (fun ω => wv a (p ω) * k ω) ν := fun k hk a =>
    hk.bdd_mul (c := 1) ((wv_cont a).measurable.comp hp).aestronglyMeasurable (ae_of_all _ fun ω => (wv_norm a _).le)
  have cg : Integrable (fun ω => conj (g ω)) ν := (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hg :)
  have zc : ∀ a, ∫ ω, wv a (p ω) * conj (g ω) ∂ν = 0 := fun a => by
    have := congrArg conj (z (-a))
    rw [← integral_conj, map_zero] at this
    rw [← this]; refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [wv_neg, map_mul, Complex.conj_conj]
  have r := ft_zero_re hp (h := fun ω => (g ω).re) hg.re (fun a => by
    have := integral_add (bd _ hg a) (bd _ cg a)
    rw [z a, zc a, add_zero] at this
    have t : ∀ ω, wv a (p ω) * ((g ω).re : ℂ) = (1 / 2 : ℂ) * (wv a (p ω) * g ω + wv a (p ω) * conj (g ω)) := fun ω => by
      rw [← mul_add, Complex.add_conj]; push_cast; ring
    simp only [t]; rw [integral_const_mul, this, mul_zero]) hB
  have i := ft_zero_re hp (h := fun ω => (g ω).im) hg.im (fun a => by
    have := integral_sub (bd _ hg a) (bd _ cg a)
    rw [z a, zc a, sub_zero] at this
    have t : ∀ ω, wv a (p ω) * ((g ω).im : ℂ) = (1 / (2 * Complex.I) : ℂ) * (wv a (p ω) * g ω - wv a (p ω) * conj (g ω)) := fun ω => by
      rw [← mul_sub, Complex.sub_conj]; push_cast; field_simp
    simp only [t]; rw [integral_const_mul, this, mul_zero]) hB
  rw [← integral_re_add_im hg.integrableOn]
  have r' : ∫ ω in p ⁻¹' B, RCLike.re (g ω) ∂ν = 0 := r
  have i' : ∫ ω in p ⁻¹' B, RCLike.im (g ω) ∂ν = 0 := i
  rw [r', i']; simp

end RealTime.Spec
