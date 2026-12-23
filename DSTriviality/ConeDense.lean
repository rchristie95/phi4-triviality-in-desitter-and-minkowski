module

public import DSTriviality.ConeField
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The vectors `φ(h)Ω` of real test functions are dense in the one-particle space
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate Matrix SchwartzMap ContDiff

namespace DSTriviality.Mink

open Flat FlatTriviality OS

/-- A smooth bump at the origin. -/
noncomputable def sb (n : ℕ) : ContDiffBump (0 : R4) := ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

/-- The bump as a Schwartz function. -/
noncomputable def sbs (n : ℕ) : 𝓢(R4, ℝ) := (sb n).hasCompactSupport.toSchwartzMap (sb n).contDiff

lemma sbs_app (n : ℕ) (x : R4) : sbs n x = sb n x := rfl

lemma sbs_ne (p : P) : ∃ n, wf (sbs n) p ≠ 0 := by
  have c := ph_c1 p
  have l : 0 < (ph 0 p).re := by rw [ph_zero]; exact one_pos
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 (((Complex.continuous_re.comp c).tendsto 0).eventually (lt_mem_nhds l))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ε0
  refine ⟨n, fun k => ?_⟩
  have fc : Continuous (cr (sbs n)) := cr_cont _
  have nn : ∀ x, 0 ≤ cr (sbs n) x := fun x => (sb n).nonneg
  have near : ∀ x, cr (sbs n) x ≠ 0 → 0 < (ph x p).re := fun x hx => h (by
    have a : WithLp.toLp 2 x ∈ Function.support (sb n) := hx
    rw [(sb n).support_eq] at a
    have a : ‖WithLp.toLp 2 x‖ < 1 / ((n : ℝ) + 1) := by simpa [sb] using a
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i) (a.trans hn))
  have cs : HasCompactSupport (cr (sbs n)) := (sb n).hasCompactSupport.comp_homeomorph (PiLp.homeomorph 2 fun _ : Fin 4 => ℝ).symm
  have cc : Continuous fun x => (cr (sbs n) x : ℂ) * ph x p := (Complex.continuous_ofReal.comp fc).mul c
  have cs' : HasCompactSupport fun x => (cr (sbs n) x : ℂ) * ph x p := (cs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right
  have re : (wf (sbs n) p).re = ∫ x, cr (sbs n) x * (ph x p).re := by
    have := integral_re (cc.integrable_of_hasCompactSupport (μ := volume) cs')
    unfold wf
    refine (this.symm).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact Complex.re_ofReal_mul _ _
  have pos : 0 < ∫ x, cr (sbs n) x * (ph x p).re := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) (fc.mul (Complex.continuous_re.comp c)) cs.mul_right (fun y => ?_) ?_
    · by_cases hy : cr (sbs n) y = 0
      · simp [hy]
      · exact mul_nonneg (nn y) (near y hy).le
    · refine mul_ne_zero ?_ l.ne'
      have : (sb n) (0 : R4) ≠ 0 := ((sb n).pos_of_mem_ball (by simp [(sb n).rOut_pos])).ne'
      exact this
  rw [← re, k] at pos
  exact lt_irrefl _ pos

lemma wf_shift (h : 𝓢(R4, ℝ)) (a : Fin 4 → ℝ) (p : P) : wf (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 a) h) p = ph a p * wf h p := by
  unfold wf
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ))) (fun x => (cr (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 a) h) x : ℂ) * ph x p) a, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have : cr (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 a) h) (x + a) = cr h x := by
    unfold cr
    rw [SchwartzMap.compSubConstCLM_apply, WithLp.toLp_add, add_sub_cancel_right]
  simp only [this, ph_add]; ring

/-- `h ↦ φ(h)Ω` as a real linear map. -/
noncomputable def wL : 𝓢(R4, ℝ) →ₗ[ℝ] OneP where
  toFun := wv
  map_add' h g := by
    refine Lp.ext ?_
    filter_upwards [wv_ae (h + g), wv_ae h, wv_ae g, Lp.coeFn_add (wv h) (wv g)] with p a b c d
    rw [a, d, Pi.add_apply, b, c, ← mul_add]
    congr 1
    unfold wf
    have i : ∀ k : 𝓢(R4, ℝ), Integrable fun x => (cr k x : ℂ) * ph x p := fun k => by
      refine (cr_int k).norm.mono' ((Complex.continuous_ofReal.comp (cr_cont k)).mul (ph_c1 p)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul, ph_norm, mul_one, Complex.norm_real]
    rw [← integral_add (i h) (i g)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((cr h x + cr g x : ℝ) : ℂ) * _ = _
    push_cast; ring
  map_smul' c h := by
    refine Lp.ext ?_
    filter_upwards [wv_ae (c • h), wv_ae h, Lp.coeFn_smul c (wv h)] with p a b d
    rw [a, RingHom.id_apply, d, Pi.smul_apply, b, Complex.real_smul]
    unfold wf
    rw [← mul_assoc, mul_comm (c : ℂ), mul_assoc, ← integral_const_mul (c : ℂ)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((c * cr h x : ℝ) : ℂ) * _ = _
    push_cast; ring

lemma ip_re (χ ψ : OneP) : inner ℝ χ ψ = (∫ p, conj (χ p) * ψ p ∂cone).re := by
  have h := integral_re (ip_int χ ψ)
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h
  exact (Complex.inner _ _).trans (congrArg Complex.re (mul_comm _ _))

/-- The dilated reflection argument: a function `g` with `Re ∫ g e^{i(a₀|p| - a·p)} d³p/2|p| = 0` for all `a` vanishes. -/
lemma re_inj {g : P → ℂ} (hi : Integrable g cone) (z : ∀ a : Fin 4 → ℝ, (∫ p, g p * ph a p ∂cone).re = 0) : ∀ᵐ p : P, g p = 0 := by
  have fin : ∀ᵐ p : P, ENNReal.ofReal (1 / (2 * ‖p‖)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  set d : P → ℝ := fun p => (ENNReal.ofReal (1 / (2 * ‖p‖))).toReal with hd
  have dn : ∀ p, d (-p) = d p := fun p => by simp only [hd, norm_neg]
  have J : Integrable fun p => d p • g p := (integrable_withDensity_iff_integrable_smul₀' cone_dens.aemeasurable fin).1 hi
  set G : ℝ → P → ℂ := fun t p => d p • g p * Complex.exp (Complex.I * ((t * ‖p‖ : ℝ) : ℂ)) with hG
  have Gi : ∀ t, Integrable (G t) := fun t => by
    refine J.norm.mono' (J.1.mul (by fun_prop : Continuous fun p : P => Complex.exp (Complex.I * ((t * ‖p‖ : ℝ) : ℂ))).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have key : ∀ t, ∀ᵐ p : P, G t (-p) + conj (G t p) = 0 := fun t => by
    have Gn : Integrable fun p => G t (-p) := (Gi t).comp_neg
    have Gc : Integrable fun p => conj (G t p) := (Gi t).norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable (Gi t).1) (ae_of_all _ fun p => (Complex.norm_conj _).le)
    refine fourier_inj (Gn.add Gc) fun w => ?_
    have b : ∀ F : P → ℂ, Integrable F → Integrable fun p => Complex.exp (Complex.I * ⟪w, p⟫) * F p := fun F hF => by
      refine hF.norm.mono' ((by fun_prop : Continuous fun p : P => Complex.exp (Complex.I * ⟪w, p⟫)).aestronglyMeasurable.mul hF.1) (ae_of_all _ fun p => ?_)
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have s : ∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * (G t (-p) + conj (G t p)) = (∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * G t (-p)) + ∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * conj (G t p) := by
      rw [← integral_add (b _ Gn) (b _ Gc)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      exact mul_add _ _ _
    set a : Fin 4 → ℝ := emb w + timeVec t with ha
    have pa : ∀ p, ph a p = Complex.exp (Complex.I * ((t * ‖p‖ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * ⟪w, p⟫)) := fun p => by
      have h0 : a 0 = t := by rw [ha, Pi.add_apply, timeVec_zero]; simp [emb]
      rw [ph, ← Complex.exp_add, h0, ha, sp_add, sp_emb, sp_timeVec, add_zero]; congr 1; push_cast; ring
    have T : ∫ p, g p * ph a p ∂cone = ∫ p, Complex.exp (-(Complex.I * ⟪w, p⟫)) * G t p := by
      change ∫ p, _ ∂(volume.withDensity _) = _
      rw [integral_withDensity_eq_integral_toReal_smul cone_dens fin]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [hG, hd, pa, Complex.real_smul]; ring
    have s1 : ∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * G t (-p) = ∫ p, g p * ph a p ∂cone := by
      rw [T, ← integral_neg_eq_self]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [inner_neg_right, Complex.ofReal_neg, mul_neg, neg_neg]
    have s2 : ∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * conj (G t p) = conj (∫ p, g p * ph a p ∂cone) := by
      rw [T, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    rw [s, s1, s2, Complex.add_conj, z a]; simp
  filter_upwards [key 0, ae_all_iff.2 fun n : ℕ => key (1 / ((n : ℝ) + 1)), ae_ne0] with p h0 h1 hp
  have r0 := norm_pos_iff.2 hp
  have pi0 := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (‖p‖ / Real.pi)
  have h1 := h1 n
  set t : ℝ := 1 / ((n : ℝ) + 1) with ht
  have t0 : 0 < t := by positivity
  have small : t * ‖p‖ < Real.pi := by
    rw [div_lt_iff₀ pi0] at hn
    rw [ht, one_div, inv_mul_lt_iff₀ (by positivity)]; nlinarith
  have sn : Real.sin (t * ‖p‖) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) small).ne'
  have dp : 0 < d p := by simp only [hd]; rw [ENNReal.toReal_ofReal (by positivity)]; positivity
  simp only [hG, dn, norm_neg, map_mul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, mul_one, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, Complex.real_smul] at h0 h1
  have e1 : Complex.exp (Complex.I * ((t * ‖p‖ : ℝ) : ℂ)) = Real.cos (t * ‖p‖) + Real.sin (t * ‖p‖) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have e2 : Complex.exp (-Complex.I * ((t * ‖p‖ : ℝ) : ℂ)) = Real.cos (t * ‖p‖) - Real.sin (t * ‖p‖) * Complex.I := by
    rw [show -Complex.I * ((t * ‖p‖ : ℝ) : ℂ) = ((-(t * ‖p‖) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [e1, e2] at h1
  have f : (d p : ℂ) * conj (g p) * (2 * Real.sin (t * ‖p‖) * Complex.I) = 0 := by
    linear_combination (Real.cos (t * ‖p‖) + Real.sin (t * ‖p‖) * Complex.I : ℂ) * h0 - h1
  have q : (2 * Real.sin (t * ‖p‖) * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast sn)) Complex.I_ne_zero
  have := (mul_eq_zero.1 ((mul_eq_zero.1 f).resolve_right q)).resolve_left (by exact_mod_cast dp.ne')
  exact (map_eq_zero _).1 this

/-- **Density for real test functions.** -/
theorem wv_dense : Dense (Set.range wv) := by
  have : Set.range wv = (LinearMap.range wL : Set OneP) := by rw [LinearMap.coe_range]; rfl
  rw [this, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  have o : ∀ h, (∫ p, conj (wf h p) * ψ p ∂cone).re = 0 := fun h => by
    have a := (Submodule.mem_orthogonal _ _).1 hψ (wv h) ⟨h, rfl⟩
    rw [ip_re] at a
    have b : ∫ p, conj (wv h p) * ψ p ∂cone = ∫ p, (c0 : ℂ) * (conj (wf h p) * ψ p) ∂cone := by
      refine integral_congr_ae ?_
      filter_upwards [wv_ae h] with p hp
      rw [hp, map_mul, Complex.conj_ofReal, mul_assoc]
    rw [b, integral_const_mul, Complex.re_ofReal_mul] at a
    exact (mul_eq_zero.1 a).resolve_left c0_pos.ne'
  have z : ∀ n, ∀ᵐ p : P, conj (wf (sbs n) p) * ψ p = 0 := fun n => by
    have I : Integrable (fun p => conj (wf (sbs n) p) * ψ p) cone := ((Lp.memLp ψ).integrable_mul (wf_mem (sbs n)).star).congr (ae_of_all _ fun p => mul_comm _ _)
    refine re_inj I fun a => ?_
    rw [← o (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 (-a)) (sbs n))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [wf_shift, map_mul, ph_conj, neg_neg]; ring
  refine Lp.ext ?_
  have : ∀ᵐ p : P, ψ p = 0 := by
    filter_upwards [ae_all_iff.2 z] with p hp
    obtain ⟨n, hn⟩ := sbs_ne p
    exact (mul_eq_zero.1 (hp n)).resolve_left ((map_ne_zero _).2 hn)
  have : ∀ᵐ p ∂cone, ψ p = 0 := (withDensity_absolutelyContinuous _ _).ae_le this
  filter_upwards [this, Lp.coeFn_zero ℂ 2 cone] with p a b
  rw [a, b]; rfl

end DSTriviality.Mink
