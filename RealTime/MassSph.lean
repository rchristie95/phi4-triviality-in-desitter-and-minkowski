import FixedCoupling.RgVal1
import FixedCoupling.RgSmcC39
import DSTriviality.StatementSmallCoupling
import DSTriviality.SphRot
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Probability.Distributions.Gaussian.Real
/-!
# Renormalised masses on the sphere, part 2: from smooth test functions to all continuous ones

`sobo_two`: for smooth `h` the variance of Case 1 with `M² = 2` is `∬ h h/(4π²|p-q|²)`.  `smooth_dense`: smooth functions are dense.
`case1_chf`: Case 1 gives the characteristic functions of the averages against smooth functions.  `chf_all`: against all continuous functions.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped NNReal ENNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-! ### The covariance -/

lemma green_lip (h g : C(S4, ℝ)) : |greenCov h h - greenCov g g| ≤ ‖h - g‖ * (‖h‖ + ‖g‖) * ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area := by
  have im : ∀ f : C(S4, ℝ), Integrable (fun z : S4 × S4 => f z.1 * f z.2 * green z.1 z.2) (area.prod area) := fun f =>
    S4.green_int.bdd_mul (c := ‖f‖ * ‖f‖) (by fun_prop) (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  unfold greenCov
  rw [← integral_sub (im h) (im g), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (((im h).sub (im g)).abs) (S4.green_int.const_mul _) fun z => ?_)
  have g0 := S4.green_nonneg z.1 z.2
  dsimp only
  rw [← sub_mul, abs_mul, abs_of_nonneg g0]
  refine mul_le_mul_of_nonneg_right ?_ g0
  have e : h z.1 * h z.2 - g z.1 * g z.2 = (h - g) z.1 * h z.2 + g z.1 * (h - g) z.2 := by simp only [sub_apply]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := (h - g).norm_coe_le_norm z.1
  have a2 := (h - g).norm_coe_le_norm z.2
  have a3 := h.norm_coe_le_norm z.2
  have a4 := g.norm_coe_le_norm z.1
  rw [Real.norm_eq_abs] at a1 a2 a3 a4
  calc _ ≤ ‖h - g‖ * ‖h‖ + ‖g‖ * ‖h - g‖ := by gcongr
    _ = _ := by ring

/-- **The covariance of Case 1 at `M² = 2`.** -/
lemma sobo_two {h : C(S4, ℝ)} (hh : bx_Smooth h) : bx_sobo 2 h = greenCov h h ∧ 0 ≤ greenCov h h := by
  obtain ⟨H, sH, eH⟩ := hh
  obtain ⟨G, sG, e⟩ := smc_reso two_pos le_rfl sH
  have sG2 : ContDiff ℝ 2 G := sG.of_le ((WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  have f1 : (fun p : S4 => -sphLap G p + 2 * G p) = h := funext fun p => by rw [eH, e]
  have a1 := bx_sobo_eq (M2 := 2) zero_le_two sG2
  rw [f1] at a1
  have f2 : ∀ p : S4, G p * (-sphLap G p + 2 * G p) = G p * h p := fun p => by rw [← f1]
  simp only [f2] at a1
  have a2 : greenCov h h = ∫ p : S4, G p * h p ∂area := by
    unfold greenCov
    have im : Integrable (fun z : S4 × S4 => h z.1 * h z.2 * green z.1 z.2) (area.prod area) :=
      S4.green_int.bdd_mul (c := ‖h‖ * ‖h‖) (by fun_prop) (ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul (h.norm_coe_le_norm _) (h.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    rw [integral_prod_symm _ im]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    have k := (S4.green_all sG2 q).2
    have f3 : ∀ p : S4, h p * h q * green p q = h q * (green p q * (-sphLap G p + 2 * G p)) := fun p => by rw [show -sphLap G p + 2 * G p = h p from congrFun f1 p]; ring
    simp only [f3]
    rw [integral_const_mul, k, mul_comm]
  refine ⟨a1.trans a2.symm, ?_⟩
  have cG : Continuous fun p : S4 => G p := sG2.continuous.comp continuous_subtypeVal
  have lG : Continuous fun p : S4 => sphLap G p := S4.lap_cont sG2
  rw [a2]
  simp only [← f2]
  have e : ∀ p : S4, G p * (-sphLap G p + 2 * G p) = G p * -sphLap G p + 2 * G p ^ 2 := fun p => by ring
  simp only [e]
  rw [int_ad (g := fun p : S4 => G p * -sphLap G p) (by fun_prop) (by fun_prop), integral_const_mul]
  exact add_nonneg (lap_pos sG2) (mul_nonneg zero_le_two (integral_nonneg fun p => sq_nonneg _))

/-! ### Density -/

/-- The smooth functions. -/
def smoothAlg : Subalgebra ℝ C(S4, ℝ) where
  carrier := {h | bx_Smooth h}
  mul_mem' := fun ⟨H, s, e⟩ ⟨G, s', e'⟩ => ⟨fun x => H x * G x, s.mul s', fun p => by simp [e, e']⟩
  add_mem' := fun ⟨H, s, e⟩ ⟨G, s', e'⟩ => ⟨fun x => H x + G x, s.add s', fun p => by simp [e, e']⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, contDiff_const, fun p => by simp⟩

lemma smooth_dense (h : C(S4, ℝ)) {ε : ℝ} (e0 : 0 < ε) : ∃ g : C(S4, ℝ), bx_Smooth g ∧ ‖h - g‖ < ε := by
  haveI : CompactSpace S4 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have sep : smoothAlg.SeparatesPoints := fun p q hpq => by
    have : (p : R5) ≠ q := fun k => hpq (Subtype.ext k)
    obtain ⟨i, hi⟩ : ∃ i, (p : R5) i ≠ (q : R5) i := by
      by_contra k; push Not at k; exact this (PiLp.ext k)
    let g : C(S4, ℝ) := ⟨fun p => (p : R5) i, by fun_prop⟩
    exact ⟨g, ⟨g, ⟨fun x => x i, by fun_prop, fun p => rfl⟩, rfl⟩, hi⟩
  have d := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints smoothAlg sep
  have m : h ∈ closure (smoothAlg : Set C(S4, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, d]; trivial
  obtain ⟨g, hg, k⟩ := Metric.mem_closure_iff.1 m ε e0
  exact ⟨g, hg, by rwa [← dist_eq_norm]⟩

/-! ### The characteristic functions -/

/-- Cosine and sine. -/
lemma int_cis {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (mf : Measurable f) :
    ∫ o, Complex.exp (Complex.I * (f o : ℂ)) ∂μ = ((∫ o, Real.cos (f o) ∂μ : ℝ) : ℂ) + ((∫ o, Real.sin (f o) ∂μ : ℝ) : ℂ) * Complex.I := by
  have i2 : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := fun x => by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have c1 : Integrable (fun o => Real.cos (f o)) μ := Integrable.of_bound (Real.measurable_cos.comp mf).aestronglyMeasurable 1 (ae_of_all _ fun o => Real.abs_cos_le_one _)
  have c2 : Integrable (fun o => Real.sin (f o)) μ := Integrable.of_bound (Real.measurable_sin.comp mf).aestronglyMeasurable 1 (ae_of_all _ fun o => Real.abs_sin_le_one _)
  have d1 : Integrable (fun o => (Real.cos (f o) : ℂ)) μ := c1.ofReal
  have d2 : Integrable (fun o => (Real.sin (f o) : ℂ) * Complex.I) μ := c2.ofReal.mul_const _
  calc _ = ∫ o, ((Real.cos (f o) : ℂ) + (Real.sin (f o) : ℂ) * Complex.I) ∂μ := integral_congr_ae (ae_of_all _ fun o => i2 (f o))
    _ = ∫ o, (Real.cos (f o) : ℂ) ∂μ + ∫ o, (Real.sin (f o) : ℂ) * Complex.I ∂μ := integral_add d1 d2
    _ = _ := by rw [integral_mul_const]; congr 1; exacts [integral_ofReal, congrArg (· * Complex.I) integral_ofReal]

/-- **Case 1 gives the characteristic functions.** -/
lemma case1_chf {r M2 : ℝ} {s : ℕ → bx_Sys} (Ps : ∀ n, IsProbabilityMeasure (s n).P) (mf : ∀ n g, Measurable ((s n).fld g)) (H : bx_Case1 r M2 s) {h : C(S4, ℝ)} (hh : bx_Smooth h) (p0 : 0 ≤ r * bx_sobo M2 h) :
    Tendsto (fun n => ∫ o, Complex.exp (Complex.I * ((s n).fld h o : ℂ)) ∂(s n).P) atTop (𝓝 (Real.exp (-(r * bx_sobo M2 h) / 2) : ℂ)) := by
  obtain ⟨ν, hν, L⟩ := H.2 1 (fun _ => h) fun _ => hh
  have e := hν fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Fin.default_eq_zero] at e
  have mx : Measurable fun x : Fin 1 → ℝ => x 0 := measurable_pi_apply 0
  have ch : ∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * (x 0 : ℂ)) ∂(ν : Measure (Fin 1 → ℝ)) = (Real.exp (-(r * bx_sobo M2 h) / 2) : ℂ) := by
    have k := charFun_gaussianReal (μ := 0) (v := (r * bx_sobo M2 h).toNNReal) 1
    rw [charFun_apply_real, ← e, integral_map mx.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at k
    have q : ((r * bx_sobo M2 h).toNNReal : ℝ) = r * bx_sobo M2 h := Real.coe_toNNReal _ p0
    calc _ = ∫ x : Fin 1 → ℝ, Complex.exp (((1 : ℝ) : ℂ) * (x 0 : ℂ) * Complex.I) ∂(ν : Measure (Fin 1 → ℝ)) := integral_congr_ae (ae_of_all _ fun x => by dsimp only; congr 1; push_cast; ring)
      _ = _ := by
        rw [k]
        have q' : (((r * bx_sobo M2 h).toNNReal : ℝ) : ℂ) = ((r * bx_sobo M2 h : ℝ) : ℂ) := by rw [q]
        rw [q', Complex.ofReal_exp]
        congr 1; push_cast; ring
  have lc := (L (fun x => Real.cos (x.2 0)) (by fun_prop) ⟨1, 0, fun x => by simpa using Real.abs_cos_le_one _⟩).2
  have ls := (L (fun x => Real.sin (x.2 0)) (by fun_prop) ⟨1, 0, fun x => by simpa using Real.abs_sin_le_one _⟩).2
  have pr : ∀ F : (Fin 1 → ℝ) → ℝ, ∫ x : ℝ × (Fin 1 → ℝ), F x.2 ∂(Measure.dirac 0).prod (ν : Measure (Fin 1 → ℝ)) = ∫ x, F x ∂(ν : Measure (Fin 1 → ℝ)) := fun F => by
    have := integral_fun_snd (μ := Measure.dirac (0 : ℝ)) (ν := (ν : Measure (Fin 1 → ℝ))) F
    simpa using this
  rw [pr fun x => Real.cos (x 0)] at lc
  rw [pr fun x => Real.sin (x 0)] at ls
  rw [← ch, int_cis (ν : Measure (Fin 1 → ℝ)) (fun x => x 0) mx]
  refine (((Complex.continuous_ofReal.tendsto _).comp lc).add (((Complex.continuous_ofReal.tendsto _).comp ls).mul_const Complex.I)).congr fun n => ?_
  exact (int_cis _ _ (mf n h)).symm
end RealTime.Mass
