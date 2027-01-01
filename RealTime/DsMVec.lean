import RealTime.DsMInt2
import DSTriviality.CurvVec

/-!
# The mode functions of the field of mass `M`

For a point `w` of the forward tube of Minkowski space, the conformal coordinates of a complex point of de Sitter space, `kM m w` is the vector
`p ↦ (4π²)⁻¹ (-i w₀)^{3/2} √|p| ∫ c(t) exp(i(w₀ |p| cosh t - w⃗·p)) dt` of `L²(d³p/2|p|)`.  With `c(t) = cosh νt` this is `w₀^{3/2} H_ν(|p| w₀) e^{-i w⃗·p}` up to a constant.
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace ComplexConjugate

namespace RealTime.DsM

variable {m : ℝ}

/-- `(-i w₀)^{3/2}` -/
noncomputable def amp (z : ℂ) : ℂ := (-Complex.I * z) ^ ((3 / 2 : ℝ) : ℂ)

/-- The plane wave with the momentum `(|p| cosh t, p)`. -/
noncomputable def mo (w : Fin 4 → ℂ) (p : P) (t : ℝ) : ℂ := Complex.exp (Complex.I * (w 0 * (‖p‖ * Real.cosh t : ℝ) - (w 1 * p 0 + w 2 * p 1 + w 3 * p 2)))

/-- The integrand. -/
noncomputable def ig (m : ℝ) (w : Fin 4 → ℂ) (p : P) (t : ℝ) : ℂ := ((4 * Real.pi ^ 2)⁻¹ : ℝ) * amp (w 0) * ((√‖p‖ : ℂ) * ((cM m t : ℂ) * mo w p t))

/-- The mode function. -/
noncomputable def Ph (m : ℝ) (w : Fin 4 → ℂ) (p : P) : ℂ := ∫ t, ig m w p t

/-- The distance to the boundary of the tube. -/
noncomputable def gap (w : Fin 4 → ℂ) : ℝ := (w 0).im - ‖spi w‖

lemma gap_pos {w : Fin 4 → ℂ} (h : Tb w) : 0 < gap w := sub_pos.2 h

lemma gap_cont : Continuous gap := by
  unfold gap spi
  exact (by fun_prop : Continuous fun w : Fin 4 → ℂ => (w 0).im).sub (sp_cont.comp (by fun_prop : Continuous fun w : Fin 4 → ℂ => fun i => (w i).im)).norm

lemma Tb_im {w : Fin 4 → ℂ} (h : Tb w) : 0 < (w 0).im := (norm_nonneg _).trans_lt h

lemma amp_slit {z : ℂ} (h : 0 < z.im) : -Complex.I * z ∈ Complex.slitPlane := Or.inl (by simpa using h)

lemma amp_hol {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ amp z := by
  unfold amp
  exact DifferentiableAt.cpow_const (by fun_prop) (amp_slit h)

lemma mo_norm (w : Fin 4 → ℂ) (p : P) (t : ℝ) : ‖mo w p t‖ ≤ Real.exp (-(gap w * (‖p‖ * Real.cosh t))) := by
  have c := Real.one_le_cosh t
  have e : (Complex.I * (w 0 * (‖p‖ * Real.cosh t : ℝ) - (w 1 * p 0 + w 2 * p 1 + w 3 * p 2))).re = -((w 0).im * (‖p‖ * Real.cosh t)) + ⟪p, spi w⟫ := by
    unfold spi; rw [inner_sp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  unfold mo
  rw [Complex.norm_exp, e]
  refine Real.exp_le_exp.2 ?_
  have h1 := real_inner_le_norm p (spi w)
  have h2 : ‖p‖ * ‖spi w‖ ≤ ‖spi w‖ * (‖p‖ * Real.cosh t) := by
    have := mul_nonneg (norm_nonneg (spi w)) (norm_nonneg p); nlinarith
  unfold gap; nlinarith

lemma mo_cont (w : Fin 4 → ℂ) : Continuous fun z : P × ℝ => mo w z.1 z.2 := by
  unfold mo
  have b : ∀ i : Fin 3, Continuous fun z : P × ℝ => (z.1 i : ℂ) := fun i => by fun_prop
  have c : Continuous fun z : P × ℝ => ((‖z.1‖ * Real.cosh z.2 : ℝ) : ℂ) := by fun_prop
  have d : Continuous fun z : P × ℝ => w 0 * ((‖z.1‖ * Real.cosh z.2 : ℝ) : ℂ) - (w 1 * (z.1 0 : ℂ) + w 2 * (z.1 1 : ℂ) + w 3 * (z.1 2 : ℂ)) :=
    (continuous_const.mul c).sub (((continuous_const.mul (b 0)).add (continuous_const.mul (b 1))).add (continuous_const.mul (b 2)))
  exact Complex.continuous_exp.comp (continuous_const.mul d)

lemma ig_cont (m : ℝ) (w : Fin 4 → ℂ) : Continuous fun z : P × ℝ => ig m w z.1 z.2 := by
  unfold ig
  have a : Continuous fun z : P × ℝ => (√‖z.1‖ : ℂ) := by fun_prop
  have b : Continuous fun z : P × ℝ => (cM m z.2 : ℂ) := Complex.continuous_ofReal.comp ((cM_cont m).comp continuous_snd)
  exact continuous_const.mul (a.mul (b.mul (mo_cont w)))

/-- The bound, uniform on sets with `gap ≥ δ` and `|amp| ≤ A`. -/
lemma ig_bd {w : Fin 4 → ℂ} {δ A : ℝ} (d0 : 0 < δ) (d : δ ≤ gap w) (hA : ‖amp (w 0)‖ ≤ A) (p : P) (t : ℝ) :
    ‖ig m w p t‖ ≤ (4 * Real.pi ^ 2)⁻¹ * A * (1 + 2 / δ ^ 2) * Dk (kap m) p t := by
  have pi0 := Real.pi_pos
  have c := Real.cosh_pos t
  have A0 : 0 ≤ A := (norm_nonneg _).trans hA
  have h1 : ‖mo w p t‖ ≤ Real.exp (-(δ * (‖p‖ * Real.cosh t))) := (mo_norm w p t).trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right d (by positivity))))
  have h2 := exp_Dk d0 (kap m) p t
  unfold ig
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  calc _ ≤ (4 * Real.pi ^ 2)⁻¹ * A * (√‖p‖ * (Real.cosh (kap m * t) * Real.exp (-(δ * (‖p‖ * Real.cosh t))))) := by
        have := cM_le m t
        gcongr
    _ ≤ (4 * Real.pi ^ 2)⁻¹ * A * ((1 + 2 / δ ^ 2) * Dk (kap m) p t) := by gcongr
    _ = _ := by ring

lemma Ph_mem (h : kap m < 3 / 2) {w : Fin 4 → ℂ} (hw : Tb w) : MemLp (Ph m w) 2 cone := by
  refine ((Ek_mem (kap_nonneg m) h).const_mul ((4 * Real.pi ^ 2)⁻¹ * ‖amp (w 0)‖ * (1 + 2 / gap w ^ 2))).mono ?_ (ae_of_all _ fun p => ?_)
  · exact (StronglyMeasurable.integral_prod_right (f := fun p t => ig m w p t) (ig_cont m w).stronglyMeasurable).aestronglyMeasurable
  · by_cases hp : p = 0
    · subst hp
      have : Ph m w 0 = 0 := by unfold Ph ig; simp
      rw [this, norm_zero]; exact norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (by have := gap_pos hw; positivity) (Ek_nonneg _ _))]
    unfold Ph Ek
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((Dk_int (kap_nonneg m) h hp).const_mul _) (ae_of_all _ fun t => ig_bd (gap_pos hw) le_rfl le_rfl p t)

/-- The vector of a point. -/
noncomputable def kM (m : ℝ) (w : Fin 4 → ℂ) : OneP := open Classical in if h : kap m < 3 / 2 ∧ Tb w then (Ph_mem h.1 h.2).toLp (Ph m w) else 0

lemma kM_ae (h : kap m < 3 / 2) {w : Fin 4 → ℂ} (hw : Tb w) : kM m w =ᵐ[cone] Ph m w := by
  unfold kM; rw [dite_eq_left ⟨h, hw⟩]; exact (Ph_mem h hw).coeFn_toLp

lemma pair_int (h : kap m < 3 / 2) (ψ : OneP) {w : Fin 4 → ℂ} (hw : Tb w) : Integrable (fun z : P × ℝ => conj (ψ z.1) * ig m w z.1 z.2) (cone.prod volume) := by
  have j := joint_int (kap_nonneg m) h (Lp.memLp ψ)
  refine (j.const_mul ((4 * Real.pi ^ 2)⁻¹ * ‖amp (w 0)‖ * (1 + 2 / gap w ^ 2))).mono' ?_ (ae_of_all _ fun z => ?_)
  · have a : AEStronglyMeasurable (fun z : P × ℝ => conj (ψ z.1)) (cone.prod volume) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)).comp_fst
    exact a.mul (ig_cont m w).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj]
    calc _ ≤ ‖ψ z.1‖ * ((4 * Real.pi ^ 2)⁻¹ * ‖amp (w 0)‖ * (1 + 2 / gap w ^ 2) * Dk (kap m) z.1 z.2) := mul_le_mul_of_nonneg_left (ig_bd (gap_pos hw) le_rfl le_rfl _ _) (norm_nonneg _)
      _ = _ := by ring

/-- Inner products as integrals over momentum and rapidity. -/
lemma kM_pair (h : kap m < 3 / 2) (ψ : OneP) {w : Fin 4 → ℂ} (hw : Tb w) : inner ℂ ψ (kM m w) = ∫ z : P × ℝ, conj (ψ z.1) * ig m w z.1 z.2 ∂cone.prod volume := by
  rw [integral_prod _ (pair_int h ψ hw), ip_eq]
  refine integral_congr_ae ?_
  filter_upwards [kM_ae h hw] with p hp
  rw [hp, Ph, integral_const_mul]

/-- The vectors depend holomorphically on the point. -/
theorem kM_holo (h : kap m < 3 / 2) (ψ : OneP) {Ω : Set ℂ} (o : IsOpen Ω) {w : ℂ → Fin 4 → ℂ} (t : ∀ z ∈ Ω, Tb (w z)) (d : ∀ i, DifferentiableOn ℂ (fun z => w z i) Ω) :
    DifferentiableOn ℂ (fun z => inner ℂ ψ (kM m (w z))) Ω := by
  have wc : ContinuousOn w Ω := continuousOn_pi.2 fun i => (d i).continuousOn
  refine DifferentiableOn.congr (f := fun z => ∫ x : P × ℝ, conj (ψ x.1) * ig m (w z) x.1 x.2 ∂cone.prod volume) ?_ fun z hz => kM_pair h ψ (t z hz)
  refine holo_int (fun z hz => (pair_int h ψ (t z hz)).aestronglyMeasurable) (fun x => ?_) fun z0 h0 => ?_
  · have a : DifferentiableOn ℂ (fun z => amp (w z 0)) Ω := fun z hz =>
      DifferentiableAt.comp_differentiableWithinAt (g := amp) (f := fun z => w z 0) z (amp_hol (Tb_im (t z hz))) (d 0 z hz)
    have b : DifferentiableOn ℂ (fun z => mo (w z) x.1 x.2) Ω := by
      unfold mo
      exact (((((d 0).mul_const _).sub ((((d 1).mul_const _).add ((d 2).mul_const _)).add ((d 3).mul_const _)))).const_mul _).cexp
    unfold ig
    exact ((a.const_mul _).mul ((b.const_mul _).const_mul _)).const_mul _
  · have g0 := gap_pos (t z0 h0)
    have c1 : ContinuousAt (fun z => gap (w z)) z0 := (gap_cont.continuousAt).comp (wc.continuousAt (o.mem_nhds h0))
    have c2 : ContinuousAt (fun z => ‖amp (w z 0)‖) z0 := (((amp_hol (Tb_im (t z0 h0))).continuousAt).comp (f := fun z => w z 0) ((d 0).continuousOn.continuousAt (o.mem_nhds h0))).norm
    have ev : ∀ᶠ z in 𝓝 z0, z ∈ Ω ∧ gap (w z0) / 2 < gap (w z) ∧ ‖amp (w z 0)‖ < ‖amp (w z0 0)‖ + 1 :=
      (o.eventually_mem h0).and ((c1.eventually (lt_mem_nhds (by linarith))).and (c2.eventually (gt_mem_nhds (by linarith))))
    obtain ⟨R, R0, hR⟩ := Metric.eventually_nhds_iff_ball.1 ev
    refine ⟨R, R0, fun x => (4 * Real.pi ^ 2)⁻¹ * (‖amp (w z0 0)‖ + 1) * (1 + 2 / (gap (w z0) / 2) ^ 2) * (‖ψ x.1‖ * Dk (kap m) x.1 x.2), (joint_int (kap_nonneg m) h (Lp.memLp ψ)).const_mul _,
      fun z hz => (hR z hz).1, fun z hz x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hR z hz
    rw [norm_mul, Complex.norm_conj]
    calc _ ≤ ‖ψ x.1‖ * ((4 * Real.pi ^ 2)⁻¹ * (‖amp (w z0 0)‖ + 1) * (1 + 2 / (gap (w z0) / 2) ^ 2) * Dk (kap m) x.1 x.2) :=
          mul_le_mul_of_nonneg_left (ig_bd (half_pos g0) h2.le h3.le _ _) (norm_nonneg _)
      _ = _ := by ring

end RealTime.DsM
