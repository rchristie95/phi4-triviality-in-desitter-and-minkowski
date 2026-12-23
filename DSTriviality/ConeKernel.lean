module

public import DSTriviality.Kern
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# The invariant measure on the forward light cone and its Laplace transform

`cone` is `d³p / 2|p|` on `ℝ³`.  For `|w| < τ`: `∫ e^{-τ|p| + w·p} d³p/2|p| = 2π/(τ² - |w|²)` (`cone_exp`), and by analytic continuation
`∫ e^{-τ|p| + i x·p} d³p/2|p| = 2π/(τ² + |x|²)` for complex `τ` with `Re τ > 0` (`cone_kern`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace DSTriviality.Mink

open Flat

/-- Momentum space, and position space at fixed time. -/
abbrev P := EuclideanSpace ℝ (Fin 3)

/-- `d³p / 2|p|`. -/
noncomputable def cone : Measure P := volume.withDensity fun p => ENNReal.ofReal (1 / (2 * ‖p‖))

/-- Integration of a derivative over `(0, ∞)`. -/
lemma ftc_pos {F F' : ℝ → ℝ} {a b : ℝ} (d : ∀ t, 0 < t → HasDerivAt F (F' t) t) (pos : ∀ t, 0 < t → 0 ≤ F' t)
    (l0 : Tendsto F (𝓝[>] 0) (𝓝 a)) (l1 : Tendsto F atTop (𝓝 b)) : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (F' t) = ENNReal.ofReal (b - a) := by
  set g : ℝ → ℝ := fun t => if t ≤ 0 then a else F t with hg
  have gF : ∀ t, 0 < t → g t = F t := fun t ht => by simp [hg, not_le.2 ht]
  have g0 : g 0 = a := by simp [hg]
  have cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [← Set.Ioi_union_left, continuousWithinAt_union]
    refine ⟨?_, continuousWithinAt_singleton⟩
    unfold ContinuousWithinAt
    rw [g0]
    refine l0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (gF t ht).symm
  have der : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (F' t) t := fun t ht => (d t ht).congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds (Set.mem_Ioi.1 ht)] with x hx using gF x hx)
  have top : Tendsto g atTop (𝓝 b) := l1.congr' (by filter_upwards [eventually_gt_atTop 0] with t ht using (gF t ht).symm)
  have p : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F' t := fun t ht => pos t ht
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg cont der p top) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ p)),
    integral_Ioi_of_hasDerivAt_of_nonneg cont der p top, g0]

/-- `∫₀ᵘ e^{-v²} dv`. -/
noncomputable def gi (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, Real.exp (-v ^ 2)

lemma gi_der (u : ℝ) : HasDerivAt gi (Real.exp (-u ^ 2)) u := by
  have c : Continuous fun v : ℝ => Real.exp (-v ^ 2) := by fun_prop
  exact c.integral_hasStrictDerivAt 0 u |>.hasDerivAt

lemma gi_neg (u : ℝ) : gi (-u) = -gi u := by
  unfold gi
  have := intervalIntegral.integral_comp_neg (a := 0) (b := u) fun v : ℝ => Real.exp (-v ^ 2)
  simp only [neg_sq, neg_zero] at this
  rw [this, intervalIntegral.integral_symm]

lemma gi_top : Tendsto gi atTop (𝓝 (√Real.pi / 2)) := by
  have i : IntegrableOn (fun v : ℝ => Real.exp (-v ^ 2)) (Set.Ioi 0) := by
    have := (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Set.Ioi 0)
    simpa using this
  have e := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at e
  rw [← e]
  exact intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id

lemma gi_bot : Tendsto gi atBot (𝓝 (-(√Real.pi / 2))) := by
  have := (gi_top.comp tendsto_neg_atBot_atTop).neg
  exact this.congr fun u => by simp [gi_neg]

/-- `e^{-τr}/2r` as an integral of heat kernels. -/
lemma heat_one {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (hk s τ * Real.exp (-s * r ^ 2)) = ENNReal.ofReal (Real.exp (-τ * r) * (1 / (2 * r))) := by
  have pi0 := Real.pi_pos
  have sp : 0 < √Real.pi := Real.sqrt_pos.2 pi0
  set c : ℝ := 1 / (2 * r * √Real.pi) with hc
  set u : ℝ → ℝ := fun s => r * √s - τ / 2 * (√s)⁻¹ with hu
  set w : ℝ → ℝ := fun s => -(r * √s) - τ / 2 * (√s)⁻¹ with hw
  have s0 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0); rw [Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using Real.sqrt_pos.2 hs
  have i0 : Tendsto (fun s : ℝ => τ / 2 * (√s)⁻¹) (𝓝[>] 0) atTop := (tendsto_inv_nhdsGT_zero.comp s0).const_mul_atTop (by positivity)
  have r0 : Tendsto (fun s : ℝ => r * √s) (𝓝[>] 0) (𝓝 (r * 0)) := (s0.mono_right nhdsWithin_le_nhds).const_mul r
  have i1 : Tendsto (fun s : ℝ => τ / 2 * (√s)⁻¹) atTop (𝓝 (τ / 2 * 0)) := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul _
  have r1 : Tendsto (fun s : ℝ => r * √s) atTop atTop := Real.tendsto_sqrt_atTop.const_mul_atTop hr
  have u0 : Tendsto u (𝓝[>] 0) atBot := by
    have := r0.add_atBot (tendsto_neg_atTop_atBot.comp i0)
    exact this
  have w0 : Tendsto w (𝓝[>] 0) atBot := by
    have := r0.neg.add_atBot (tendsto_neg_atTop_atBot.comp i0)
    exact this
  have u1 : Tendsto u atTop atTop := by
    have := r1.atTop_add i1.neg
    exact this
  have w1 : Tendsto w atTop atBot := by
    have := (tendsto_neg_atTop_atBot.comp r1).atBot_add i1.neg
    exact this
  have key := ftc_pos (F := fun s => c * (Real.exp (-τ * r) * gi (u s) - Real.exp (τ * r) * gi (w s))) (F' := fun s => hk s τ * Real.exp (-s * r ^ 2))
    (fun s hs => ?_) (fun s _ => mul_nonneg (hk_nonneg _ _) (Real.exp_pos _).le)
    ((((gi_bot.comp u0).const_mul _).sub ((gi_bot.comp w0).const_mul _)).const_mul c)
    ((((gi_top.comp u1).const_mul _).sub ((gi_bot.comp w1).const_mul _)).const_mul c)
  · rw [key]
    congr 1
    rw [hc]; field_simp; ring
  · have q : 0 < √s := Real.sqrt_pos.2 hs
    have q2 : √s ^ 2 = s := Real.sq_sqrt hs.le
    have ds : HasDerivAt (fun s : ℝ => √s) (1 / (2 * √s)) s := Real.hasDerivAt_sqrt hs.ne'
    have du : HasDerivAt u (r * (1 / (2 * √s)) - τ / 2 * (-(1 / (2 * √s)) / √s ^ 2)) s := (ds.const_mul r).sub ((ds.inv q.ne').const_mul (τ / 2))
    have dw : HasDerivAt w (-(r * (1 / (2 * √s))) - τ / 2 * (-(1 / (2 * √s)) / √s ^ 2)) s := (ds.const_mul r).neg.sub ((ds.inv q.ne').const_mul (τ / 2))
    have d := ((((gi_der _).comp s du).const_mul (Real.exp (-τ * r))).sub (((gi_der _).comp s dw).const_mul (Real.exp (τ * r)))).const_mul c
    refine d.congr_deriv ?_
    have e1 : Real.exp (-τ * r) * Real.exp (-u s ^ 2) = Real.exp (-τ ^ 2 / (4 * s)) * Real.exp (-s * r ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have : u s ^ 2 = r ^ 2 * √s ^ 2 - τ * r + τ ^ 2 / 4 * (√s ^ 2)⁻¹ := by simp only [hu]; field_simp; ring
      rw [this, q2]; field_simp; ring
    have e2 : Real.exp (τ * r) * Real.exp (-w s ^ 2) = Real.exp (-τ ^ 2 / (4 * s)) * Real.exp (-s * r ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have : w s ^ 2 = r ^ 2 * √s ^ 2 + τ * r + τ ^ 2 / 4 * (√s ^ 2)⁻¹ := by simp only [hw]; field_simp; ring
      rw [this, q2]; field_simp; ring
    have h4 : √(4 * Real.pi * s) = 2 * √Real.pi * √s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    rw [← mul_assoc (Real.exp (-τ * r)), ← mul_assoc (Real.exp (τ * r)), e1, e2, hk, h4, hc]
    generalize Real.exp (-τ ^ 2 / (4 * s)) = A
    generalize Real.exp (-s * r ^ 2) = B
    field_simp; ring

lemma gauss_three {s : ℝ} (hs : 0 < s) (w : P) :
    Integrable (fun p : P => Real.exp (-s * ‖p‖ ^ 2 + ⟪w, p⟫)) ∧ ∫ p : P, Real.exp (-s * ‖p‖ ^ 2 + ⟪w, p⟫) = (2 * Real.pi * (√(4 * Real.pi * s))⁻¹) ^ 3 * Real.exp (‖w‖ ^ 2 / (4 * s)) := by
  have pi0 := Real.pi_pos
  have hb : 0 < (s : ℂ).re := by simpa using hs
  have e : ∀ p : P, Complex.exp (-(s : ℂ) * ‖p‖ ^ 2 + 1 * ⟪w, p⟫) = ((Real.exp (-s * ‖p‖ ^ 2 + ⟪w, p⟫) : ℝ) : ℂ) := fun p => by push_cast; ring_nf
  have i := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 1 w
  have k := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb 1 w
  simp only [e] at i k
  refine ⟨i.re.congr (ae_of_all _ fun p => Complex.ofReal_re _), ?_⟩
  rw [integral_complex_ofReal] at k
  have y0 : 0 ≤ Real.pi / s := by positivity
  have a : ((Real.pi : ℂ) / s) ^ ((Module.finrank ℝ P : ℂ) / 2) = ((√(Real.pi / s) ^ 3 : ℝ) : ℂ) := by
    have f : (Module.finrank ℝ P : ℂ) / 2 = (((1 / 2 : ℝ) * (3 : ℕ) : ℝ) : ℂ) := by
      rw [show Module.finrank ℝ P = 3 from finrank_euclideanSpace_fin]; push_cast; ring
    rw [f, ← Complex.ofReal_div]
    generalize Real.pi / s = y at y0
    rw [← Complex.ofReal_cpow y0, Real.rpow_mul y0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have b : √(Real.pi / s) = 2 * Real.pi * (√(4 * Real.pi * s))⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 : √(4 * Real.pi * s) * √(4 * Real.pi * s) = 4 * Real.pi * s := Real.mul_self_sqrt (by positivity)
    have h2 : √(4 * Real.pi * s) ≠ 0 := by positivity
    generalize √(4 * Real.pi * s) = q at h1 h2
    have : 2 * Real.pi * q⁻¹ * (2 * Real.pi * q⁻¹) = 4 * Real.pi ^ 2 / (q * q) := by field_simp; norm_num
    rw [this, h1]; field_simp
  rw [a, b] at k
  apply Complex.ofReal_injective
  rw [k]; push_cast; ring_nf

lemma ae_ne0 : ∀ᵐ p : P, p ≠ 0 := by simp [ae_iff, measure_singleton]

lemma cone_dens : Measurable fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖)) := by fun_prop

/-- **The Laplace transform of the invariant measure**, `2π/(τ² - |w|²)`: a function of the Lorentz square of `(τ, w)`. -/
theorem cone_exp {τ : ℝ} {w : P} (h : ‖w‖ < τ) : ∫⁻ p, ENNReal.ofReal (Real.exp (-τ * ‖p‖ + ⟪w, p⟫)) ∂cone = ENNReal.ofReal (2 * Real.pi / (τ ^ 2 - ‖w‖ ^ 2)) := by
  have pi0 := Real.pi_pos
  have t0 : 0 < τ := (norm_nonneg _).trans_lt h
  have d0 : 0 < τ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  unfold cone
  rw [lintegral_withDensity_eq_lintegral_mul _ cone_dens (by fun_prop)]
  have a : ∫⁻ p : P, ((fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))) * fun p : P => ENNReal.ofReal (Real.exp (-τ * ‖p‖ + ⟪w, p⟫))) p
      = ∫⁻ p : P, ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (hk s τ * Real.exp (-s * ‖p‖ ^ 2 + ⟪w, p⟫)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne0] with p hp
    have r0 : 0 < ‖p‖ := norm_pos_iff.2 hp
    have : ∀ s : ℝ, ENNReal.ofReal (hk s τ * Real.exp (-s * ‖p‖ ^ 2 + ⟪w, p⟫)) = ENNReal.ofReal (hk s τ * Real.exp (-s * ‖p‖ ^ 2)) * ENNReal.ofReal (Real.exp ⟪w, p⟫) := fun s => by
      rw [← ENNReal.ofReal_mul (mul_nonneg (hk_nonneg _ _) (Real.exp_pos _).le), Real.exp_add, mul_assoc]
    simp only [this]
    rw [lintegral_mul_const _ (by unfold hk; fun_prop), heat_one r0 t0, Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.exp_add]
    congr 1; ring
  rw [a, lintegral_lintegral_swap (by unfold hk; fun_prop)]
  have b : ∀ s ∈ Set.Ioi (0 : ℝ), ∫⁻ p : P, ENNReal.ofReal (hk s τ * Real.exp (-s * ‖p‖ ^ 2 + ⟪w, p⟫))
      = ENNReal.ofReal ((2 * Real.pi) ^ 3) * ENNReal.ofReal ((√(4 * Real.pi * s))⁻¹ ^ 4 * Real.exp (-(τ ^ 2 - ‖w‖ ^ 2) / (4 * s))) := fun s hs => by
    have s0 : 0 < s := hs
    obtain ⟨i, e⟩ := gauss_three s0 w
    rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (ae_of_all _ fun p => mul_nonneg (hk_nonneg _ _) (Real.exp_pos _).le), integral_const_mul, e,
      ← ENNReal.ofReal_mul (by positivity), hk]
    congr 1
    rw [show -(τ ^ 2 - ‖w‖ ^ 2) / (4 * s) = -τ ^ 2 / (4 * s) + ‖w‖ ^ 2 / (4 * s) by ring, Real.exp_add]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi b, lintegral_const_mul _ (by fun_prop), heat_time d0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; norm_num

lemma cone_exp_int {τ : ℝ} {w : P} (h : ‖w‖ < τ) : Integrable (fun p => Real.exp (-τ * ‖p‖ + ⟪w, p⟫)) cone ∧ ∫ p, Real.exp (-τ * ‖p‖ + ⟪w, p⟫) ∂cone = 2 * Real.pi / (τ ^ 2 - ‖w‖ ^ 2) := by
  have pi0 := Real.pi_pos
  have d0 : 0 < τ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have m : AEStronglyMeasurable (fun p => Real.exp (-τ * ‖p‖ + ⟪w, p⟫)) cone := (by fun_prop : Continuous _).aestronglyMeasurable
  have n : 0 ≤ᵐ[cone] fun p => Real.exp (-τ * ‖p‖ + ⟪w, p⟫) := ae_of_all _ fun p => (Real.exp_pos _).le
  refine ⟨⟨m, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal n, cone_exp h]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae n m, cone_exp h, ENNReal.toReal_ofReal (by positivity)]

lemma cone_dec {τ : ℝ} (h : 0 < τ) : Integrable (fun p => Real.exp (-τ * ‖p‖)) cone := by
  simpa using (cone_exp_int (w := 0) (by simpa using h)).1

/-- **Analytic continuation**: `∫ e^{-τ|p| + i x·p} d³p/2|p| = 2π/(τ² + |x|²)` for `Re τ > 0`. -/
theorem cone_kern {τ : ℂ} (ht : 0 < τ.re) (x : P) :
    Integrable (fun p => Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫)) cone ∧ (τ ^ 2 + ‖x‖ ^ 2) * ∫ p, Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫) ∂cone = 2 * Real.pi := by
  have pi0 := Real.pi_pos
  set a := τ.re with ha
  set b := τ.im with hb
  have te : τ = a + b * Complex.I := (Complex.re_add_im τ).symm
  set μ : Measure P := cone.withDensity fun p => ENNReal.ofReal (Real.exp (-a * ‖p‖)) with hμ
  set X : P → ℝ := fun p => ⟪x, p⟫ - b * ‖p‖ with hX
  have mX : Measurable X := by simp only [hX]; fun_prop
  have dm : Measurable fun p : P => ENNReal.ofReal (Real.exp (-a * ‖p‖)) := by fun_prop
  have fin : ∀ᵐ p ∂cone, ENNReal.ofReal (Real.exp (-a * ‖p‖)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have I1 : ∀ F : P → ℂ, ∫ p, F p ∂μ = ∫ p, ((Real.exp (-a * ‖p‖) : ℝ) : ℂ) * F p ∂cone := fun F => by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul dm fin]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  set δ : ℝ := a / (2 * (‖x‖ + |b| + 1)) with hδ
  have n0 : 0 < 2 * (‖x‖ + |b| + 1) := by positivity
  have d0 : 0 < δ := div_pos ht n0
  have small : ∀ s : ℝ, |s| < δ → ‖s • x‖ < a + s * b := fun s hs => by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := (lt_div_iff₀ n0).1 hs
    have h2 : -(|s| * |b|) ≤ s * b := by rw [← abs_mul]; exact neg_abs_le _
    nlinarith [abs_nonneg s, abs_nonneg b, norm_nonneg x]
  have ee : ∀ (s : ℝ) p, Real.exp (-(a + s * b) * ‖p‖ + ⟪s • x, p⟫) = Real.exp (-a * ‖p‖) * Real.exp (s * X p) := fun s p => by
    rw [← Real.exp_add, real_inner_smul_left]; congr 1; simp only [hX]; ring
  have int : ∀ s : ℝ, |s| < δ → Integrable (fun p => Real.exp (s * X p)) μ := fun s hs => by
    rw [hμ, integrable_withDensity_iff_integrable_smul₀' dm.aemeasurable fin]
    refine (cone_exp_int (small s hs)).1.congr (ae_of_all _ fun p => ?_)
    simp only [ee, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have sub : Set.Ioo (-δ) δ ⊆ interior (ProbabilityTheory.integrableExpSet X μ) := isOpen_Ioo.subset_interior_iff.2 fun s hs => int s (abs_lt.2 hs)
  have z0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X μ) := sub ⟨by linarith, d0⟩
  set S : Set ℂ := {z | z.re ∈ interior (ProbabilityTheory.integrableExpSet X μ)} with hS
  have So : IsOpen S := isOpen_interior.preimage Complex.continuous_re
  have Sc : IsPreconnected S := by
    have : Convex ℝ (interior (ProbabilityTheory.integrableExpSet X μ)) := ProbabilityTheory.convex_integrableExpSet.interior
    exact (this.is_linear_preimage (f := Complex.re) Complex.reLm.isLinear).isPreconnected
  have A : AnalyticOnNhd ℂ (fun z : ℂ => ((a + z * b) ^ 2 - z ^ 2 * ‖x‖ ^ 2) * ProbabilityTheory.complexMGF X μ z) S := by
    refine DifferentiableOn.analyticOnNhd (DifferentiableOn.mul (by fun_prop) fun z hz => ?_) So
    exact (ProbabilityTheory.hasDerivAt_complexMGF hz).differentiableAt.differentiableWithinAt
  have real : ∀ s : ℝ, |s| < δ → ((a + (s : ℂ) * b) ^ 2 - (s : ℂ) ^ 2 * ‖x‖ ^ 2) * ProbabilityTheory.complexMGF X μ s = 2 * Real.pi := fun s hs => by
    have k := small s hs
    have e := (cone_exp_int k).2
    have p : 0 < (a + s * b) ^ 2 - ‖s • x‖ ^ 2 := by nlinarith [norm_nonneg (s • x)]
    have : ProbabilityTheory.complexMGF X μ s = ((2 * Real.pi / ((a + s * b) ^ 2 - ‖s • x‖ ^ 2) : ℝ) : ℂ) := by
      rw [ProbabilityTheory.complexMGF, I1, ← e, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [ee]; push_cast; rfl
    rw [this]
    have n : (((a + s * b) ^ 2 - ‖s • x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have n2 : ((a + (s : ℂ) * b) ^ 2 - (s : ℂ) ^ 2 * ‖x‖ ^ 2) = (((a + s * b) ^ 2 - ‖s • x‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
    rw [n2, Complex.ofReal_div, mul_div_cancel₀ _ n]; push_cast; ring
  have fr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ((a + z * b) ^ 2 - z ^ 2 * ‖x‖ ^ 2) * ProbabilityTheory.complexMGF X μ z = 2 * Real.pi := by
    have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) d0)] with s hs
    exact real s (by simpa using hs)
  have at0 : (0 : ℂ) ∈ S := by simpa [hS] using z0
  have atI : Complex.I ∈ S := by simpa [hS] using z0
  have E := A.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const Sc at0 fr atI
  have pt : ∀ p : P, Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫) = ((Real.exp (-a * ‖p‖) : ℝ) : ℂ) * Complex.exp (Complex.I * X p) := fun p => by
    rw [te, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [hX]; push_cast; ring
  refine ⟨(cone_dec ht).mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p => ?_), ?_⟩
  · rw [Complex.norm_exp]; simp [ha]
  · simp only at E
    have q : (a + Complex.I * b) ^ 2 - Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 = τ ^ 2 + (‖x‖ : ℂ) ^ 2 := by
      rw [Complex.I_sq, te]; ring
    rw [← E, ProbabilityTheory.complexMGF, I1, q]
    simp only [← pt]

lemma kern_ne {τ : ℂ} (ht : 0 < τ.re) (r : ℝ) : τ ^ 2 + (r : ℂ) ^ 2 ≠ 0 := fun h => by
  have re := congrArg Complex.re h
  have im := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at re im
  have : τ.im = 0 := by nlinarith [mul_eq_zero.1 (by linarith : τ.re * τ.im = 0) |>.resolve_left ht.ne']
  rw [this] at re
  nlinarith [mul_self_nonneg r, mul_pos ht ht]

theorem cone_kern' {τ : ℂ} (ht : 0 < τ.re) (x : P) : ∫ p, Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫) ∂cone = 2 * Real.pi / (τ ^ 2 + ‖x‖ ^ 2) := by
  rw [eq_div_iff (kern_ne ht _), mul_comm]; exact (cone_kern ht x).2

end DSTriviality.Mink
