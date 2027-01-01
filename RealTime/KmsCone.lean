import RealTime.KmsOrb
import RealTime.KmsLap
import DSTriviality.ConeField

/-!
# Holomorphic families on the light cone

For a Schwartz function `u` on Minkowski space and complex momenta `q z p` that stay in the good region for `0 ≤ Im z ≤ π`, the functions `p ↦ c(z) ∫ u(x) exp(i q(z,p)·x) dx` are a family
of vectors in `L²(d³p/2|p|)`, norm continuous up to the boundary and holomorphic inside (`fam_lap`).
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap

namespace RealTime.Kms

open DSTriviality.Mink

/-- A Schwartz function on `ℝ⁴` in coordinates, as a Schwartz function for the maximum norm. -/
noncomputable def co (h : 𝓢(R4, ℝ)) : 𝓢(Fin 4 → ℝ, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm h

lemma co_apply (h : 𝓢(R4, ℝ)) (x : Fin 4 → ℝ) : co h x = cr h x := rfl

/-- The functions of `z` and the momentum. -/
noncomputable def lam (h : 𝓢(R4, ℝ)) (c : ℂ → ℂ) (q : ℂ → P → Fin 4 → ℂ) (z : ℂ) (p : P) : ℂ := c z * lap (co h) (q z p)

theorem fam_lap (h : 𝓢(R4, ℝ)) {c : ℂ → ℂ} (dc : Differentiable ℂ c) {q : ℂ → P → Fin 4 → ℂ} (dq : ∀ p i, Differentiable ℂ fun z => q z p i) (cq : ∀ z i, Continuous fun p => q z p i)
    (g : ∀ z ∈ strip Real.pi, ∀ p, Good (co h) (q z p)) (low : ∀ R : ℝ, ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ strip Real.pi, |z.re| ≤ R → ∀ p, κ * (1 + ‖p‖) ^ 2 ≤ 1 + ∑ i, ‖q z p i‖ ^ 2) :
    Fam cone Real.pi (lam h c q) where
  meas z hz := by
    have : ContinuousOn (fun p => lap (co h) (q z p)) univ := lap_cont (co h) (fun i => (cq z i).continuousOn) fun p _ => g z hz p
    exact (continuous_const.mul (continuousOn_univ.1 this)).aestronglyMeasurable
  cont p := dc.continuous.continuousOn.mul (lap_cont (co h) (fun i => (dq p i).continuous.continuousOn) fun z hz => g z hz p)
  holo p := dc.differentiableOn.mul (lap_holo (co h) (strip'_open _) (fun i => (dq p i).differentiableOn) fun z hz => g z (strip'_sub _ hz) p)
  bound R := by
    obtain ⟨κ, k0, hκ⟩ := low R
    have cpt : IsCompact (Icc (-R) R ×ℂ Icc 0 Real.pi) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨B, hB⟩ := cpt.exists_bound_of_continuousOn dc.continuous.continuousOn
    have C0 : 0 ≤ lapC (co h) := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _)
    refine ⟨fun p => |B| * (lapC (co h) / κ) / (1 + ‖p‖) ^ 2, ?_, fun z hz hR p => ?_⟩
    · refine (dec_int.const_mul ((|B| * (lapC (co h) / κ)) ^ 2)).congr (ae_of_all _ fun p => ?_)
      have q0 : 0 < 1 + ‖p‖ := by positivity
      simp only
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg q0.le, Real.rpow_natCast, div_pow _ ((1 + ‖p‖) ^ 2), ← pow_mul, div_eq_mul_inv _ ((1 + ‖p‖) ^ (2 * 2))]
    · have q0 : 0 < 1 + ‖p‖ := by positivity
      have b := lap_le (co h) (g z hz p)
      have n := norm_nonneg (lap (co h) (q z p))
      have b2 : ‖lap (co h) (q z p)‖ ≤ lapC (co h) / κ / (1 + ‖p‖) ^ 2 := by
        rw [div_div, le_div_iff₀ (by positivity), mul_comm]
        exact (mul_le_mul_of_nonneg_right (hκ z hz hR p) n).trans b
      have b1 : ‖c z‖ ≤ |B| := (hB z ⟨abs_le.1 hR, hz⟩).trans (le_abs_self B)
      simp only [lam]
      rw [norm_mul, mul_div_assoc]
      exact mul_le_mul b1 b2 n (abs_nonneg _)

/-- The momentum on the light cone: `exp(i dt (q0 p) x)` is the plane wave. -/
noncomputable def q0 (p : P) : Fin 4 → ℂ := ![(‖p‖ : ℂ), -(p 0 : ℂ), -(p 1 : ℂ), -(p 2 : ℂ)]

lemma ph_dt (x : Fin 4 → ℝ) (p : P) : ph x p = cexp (I * dt (q0 p) x) := by
  rw [ph_lip]; congr 2
  simp [dt, q0, lip, sh, Fin.sum_univ_four]; ring

lemma wf_lap (h : 𝓢(R4, ℝ)) (p : P) : wf h p = lap (co h) (q0 p) := by
  unfold wf lap
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [ph_dt, co_apply])

/-- Conjugation at real momenta. -/
lemma lap_conj (u : (Fin 4 → ℝ) → ℝ) {q q' : Fin 4 → ℂ} (h : ∀ i, q' i = -conj (q i)) : lap u q' = conj (lap u q) := by
  unfold lap
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, conj_I]
  congr 2
  simp only [dt, map_sum, map_mul, conj_ofReal, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma p_sq (p : P) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  have := sh_Q p; simp [Q, sh] at this; linarith

lemma p_abs (p : P) : |p 0| ≤ ‖p‖ := by
  have := p_sq p
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]) (norm_nonneg p)

/-- Integrals over the light cone under dilations. -/
lemma cone_scale (F : P → ℂ) {r : ℝ} (hr : 0 < r) : ∫ p, F p ∂cone = r ^ 2 * ∫ p, F (r • p) ∂cone := by
  have dm : Measurable fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖)) := by fun_prop
  have e : ∀ G : P → ℂ, ∫ p, G p ∂cone = ∫ p, ((1 / (2 * ‖p‖) : ℝ) : ℂ) * G p := fun G => by
    rw [cone, integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have s := Measure.integral_comp_smul (volume : Measure P) (fun p => ((1 / (2 * ‖p‖) : ℝ) : ℂ) * F p) r
  rw [e, e]
  have d : Module.finrank ℝ P = 3 := by simp
  rw [d, abs_of_pos (by positivity)] at s
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have t : ∀ p : P, ((1 / (2 * ‖r • p‖) : ℝ) : ℂ) * F (r • p) = (r : ℂ)⁻¹ * (((1 / (2 * ‖p‖) : ℝ) : ℂ) * F (r • p)) := fun p => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    push_cast; simp only [one_div, mul_inv]; ring
  simp only [t] at s
  rw [integral_const_mul, Complex.real_smul] at s
  push_cast at s
  have : ∫ p : P, ((1 / (2 * ‖p‖) : ℝ) : ℂ) * F p = (r : ℂ) ^ 3 * ((r : ℂ)⁻¹ * ∫ p : P, ((1 / (2 * ‖p‖) : ℝ) : ℂ) * F (r • p)) := by
    push_cast; rw [s]; field_simp
  rw [this]; field_simp

end RealTime.Kms
