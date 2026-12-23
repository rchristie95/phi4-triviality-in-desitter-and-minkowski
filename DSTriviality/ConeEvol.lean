module

public import DSTriviality.ConeOps

/-!
# The time evolution of one particle

Multiplication by `e^{-z|p|}` is the time evolution of the one-particle space reconstructed from the Euclidean covariance.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate CompactlySupported

namespace DSTriviality.Mink

open Flat FlatTriviality OS

lemma lap_norm (z : ℂ) (p : P) : ‖Complex.exp (-z * ‖p‖)‖ = Real.exp (-z.re * ‖p‖) := by rw [Complex.norm_exp]; simp

lemma lap_diff {h : P → ℂ} (hi : Integrable h cone) : DifferentiableOn ℂ (fun z : ℂ => ∫ p, h p * Complex.exp (-z * ‖p‖) ∂cone) {z | 0 < z.re} := fun z hz => by
  have hz : 0 < z.re := hz
  set σ := z.re / 2 with hσ
  have s0 : 0 < σ := by positivity
  have mc : ∀ w : ℂ, AEStronglyMeasurable (fun p : P => Complex.exp (-w * ‖p‖)) cone := fun w => (by fun_prop : Continuous _).aestronglyMeasurable
  have near : {w : ℂ | σ < w.re} ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change σ < z.re; linarith)
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := cone) (F := fun (w : ℂ) p => h p * Complex.exp (-w * ‖p‖)) (F' := fun (w : ℂ) p => h p * (Complex.exp (-w * ‖p‖) * (-‖p‖)))
    (x₀ := z) (bound := fun p => ‖h p‖ * (1 / σ)) near (Eventually.of_forall fun w => hi.1.mul (mc w)) ?_ ?_ ?_ (hi.norm.mul_const _) ?_
  · exact k.2.differentiableAt.differentiableWithinAt
  · refine hi.norm.mono' (hi.1.mul (mc z)) (ae_of_all _ fun p => ?_)
    rw [norm_mul, lap_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg p]))
  · exact hi.1.mul ((mc z).mul (by fun_prop : Continuous fun p : P => (-(‖p‖ : ℂ))).aestronglyMeasurable)
  · refine ae_of_all _ fun p w hw => ?_
    have hw : σ < w.re := hw
    rw [norm_mul, norm_mul, lap_norm, norm_neg, Complex.norm_real, norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have a : σ * ‖p‖ ≤ Real.exp (σ * ‖p‖) := by linarith [Real.add_one_le_exp (σ * ‖p‖)]
    have b : Real.exp (-w.re * ‖p‖) ≤ Real.exp (-(σ * ‖p‖)) := Real.exp_le_exp.2 (by nlinarith [norm_nonneg p])
    rw [Real.exp_neg] at b
    have q := Real.exp_pos (σ * ‖p‖)
    calc Real.exp (-w.re * ‖p‖) * ‖p‖ ≤ (Real.exp (σ * ‖p‖))⁻¹ * ‖p‖ := by gcongr
      _ ≤ 1 / σ := by rw [inv_mul_eq_div, div_le_div_iff₀ q s0]; linarith
  · refine ae_of_all _ fun p w _ => ?_
    have d : HasDerivAt (fun w : ℂ => -w * (‖p‖ : ℂ)) (-‖p‖) w := by simpa using (hasDerivAt_neg w).mul_const (‖p‖ : ℂ)
    exact d.cexp.const_mul _

lemma lap_cont {h : P → ℂ} (hi : Integrable h cone) : ContinuousOn (fun z : ℂ => ∫ p, h p * Complex.exp (-z * ‖p‖) ∂cone) {z | 0 ≤ z.re} := by
  refine continuousOn_of_dominated (bound := fun p => ‖h p‖) (fun z _ => hi.1.mul (by fun_prop : Continuous _).aestronglyMeasurable) (fun z hz => ae_of_all _ fun p => ?_) hi.norm
    (ae_of_all _ fun p => by fun_prop)
  have hz : 0 ≤ z.re := hz
  rw [norm_mul, lap_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg p]))

/-- Multiplication by `e^{-z|p|}`. -/
noncomputable def mE (z : ℂ) : OneP →L[ℂ] OneP := wop (fun p => Complex.exp (-z * ‖p‖)) id

lemma ok_mE {z : ℂ} (hz : 0 ≤ z.re) : Ok (fun p => Complex.exp (-z * ‖p‖)) id where
  mm := by fun_prop
  le p := by rw [lap_norm]; exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg p])
  mp := MeasurePreserving.id _

lemma mE_ae {z : ℂ} (hz : 0 ≤ z.re) (ψ : OneP) : mE z ψ =ᵐ[cone] fun p => Complex.exp (-z * ‖p‖) * ψ p := wop_ae (ok_mE hz) ψ

lemma mE_ip {z : ℂ} (hz : 0 ≤ z.re) (χ ψ : OneP) : inner ℂ χ (mE z ψ) = ∫ p, conj (χ p) * ψ p * Complex.exp (-z * ‖p‖) ∂cone := by
  rw [ip_eq]
  refine integral_congr_ae ?_
  filter_upwards [mE_ae hz ψ] with p hp
  rw [hp]; ring

lemma nk_shift_time {t : ℝ} (ht : 0 ≤ t) {f : Test} (hf : PosTime f) : mE t (nk f) = nk (shift (timeVec t) f) := by
  have h : 0 ≤ (t : ℂ).re := by simpa using ht
  refine Lp.ext ?_
  filter_upwards [mE_ae h (nk f), nk_ae hf, nk_ae (pos_shift (a := timeVec t) (by rw [timeVec_zero]; exact ht) hf)] with p a b c
  rw [a, b, c, kk_shift, pw_time]; push_cast; ring

/-- The vectors at positive times. -/
noncomputable def nv (f : PT) : OneP := nk f.1

lemma nv_rep : Rep (K1 freeCov) OneP nv where
  ip f g := nk_inner f.2 g.2
  dense := by
    have := nk_dense
    have e : nk '' {f | PosTime f} = Set.range nv := by
      ext x; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
      · rintro ⟨f, rfl⟩; exact ⟨f.1, f.2, rfl⟩
    rw [e, ← Finsupp.range_linearCombination, LinearMap.coe_range] at this
    exact this

lemma ext_nv : ext0 nv = nk := by
  funext f
  by_cases h : PosTime f
  · exact ext0_pos nv h
  · unfold ext0 nk; rw [dite_eq_right h, dite_eq_right h]

/-- **The time evolution of one particle.** -/
theorem one_evolution : Evolution nk mE := by
  have T := nv_rep.csemi (shift1 free_euclid)
  have V := evolution nv_rep (shift1 free_euclid)
  rw [ext_nv] at V
  set F := E fun t => op nv (tau t) with hF
  have e : ∀ z : ℂ, 0 ≤ z.re → mE z = F z := fun z hz => by
    refine nv_rep.ext fun f => ext_inner_left ℂ fun x => sub_eq_zero.1 ?_
    have hi := ip_int x (nv f)
    have k := half_unique (F := fun z => (∫ p, conj (x p) * nv f p * Complex.exp (-z * ‖p‖) ∂cone) - inner ℂ x (F z (nv f))) (fun w hw => ?_) ?_ (fun t ht => ?_) hz
    · rw [mE_ip hz]; exact k
    · have d := V.holo w hw
      exact (lap_diff hi w hw).sub ((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt w (d.clm_apply (differentiableWithinAt_const (nv f))))
    · exact (lap_cont hi).sub ((innerSL ℂ x).continuous.comp_continuousOn (V.cont _))
    · have h : 0 ≤ (t : ℂ).re := by simpa using ht.le
      rw [← mE_ip h]
      change inner ℂ x (mE t (nk f.1)) - inner ℂ x (F t (nk f.1)) = 0
      rw [nk_shift_time ht.le f.2, V.euclid t ht.le f.1 f.2, sub_self]
  have I : ∀ t : ℝ, (Complex.I * (t : ℂ)).re = 0 := fun t => by simp
  refine ⟨V.dense, fun t ht f hf => nk_shift_time ht hf, ?_, fun z w hz hw => ?_, fun z hz => ?_, fun z hz => ?_, ?_, fun x => ?_, fun t => ?_⟩
  · rw [e 0 le_rfl, V.zero]
  · rw [e z hz, e w hw, e (z + w) (by rw [Complex.add_re]; exact add_nonneg hz hw), V.add z w hz hw]
  · rw [e z hz]; exact V.contr z hz
  · rw [e z hz, e (star z) (by simpa using hz)]; exact V.adj z hz
  · exact V.holo.congr fun z hz => e z (le_of_lt hz)
  · exact (V.cont x).congr fun z hz => by simp only [e z hz]
  · rw [e _ (I t).ge]; exact V.unitary t

end DSTriviality.Mink
