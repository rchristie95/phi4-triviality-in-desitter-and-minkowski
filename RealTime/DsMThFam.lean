import RealTime.DsMThOrb
import RealTime.DsMThLap
import RealTime.DsMField

/-!
# The vectors of test functions in the static patch, continued to complex boosts

In the coordinates `x = (-1, X₁, X₂, X₃)/(X₀ + X₄)` the static patch of de Sitter space is the backward light cone and the boosts are the dilations `x ↦ e^{-s} x`.  For a test function `g` in this cone and
`0 ≤ Im z ≤ π` the function `p ↦ ∫ g(x) Ph m (e^{-z} x) p dx`, with the mode functions `Ph m` of mass `√m`, is square integrable, continuous in `z` up to the boundary and holomorphic inside (`fam_sc`).
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff

namespace RealTime.DsM.Th

open DSTriviality.Mink

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ}

/-- The point `e^{-z} x`. -/
noncomputable def sc (z : ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => cexp (-z) * x i

/-- The support is in the open backward light cone. -/
def InC (g : (Fin 4 → ℝ) → ℝ) : Prop := ∀ x ∈ tsupport g, ‖sp x‖ < -x 0

/-- The momentum `e^{-z}(|p| cosh t, -p)`. -/
noncomputable def qz (z : ℂ) (p : P) (t : ℝ) : Fin 4 → ℂ :=
  ![cexp (-z) * (‖p‖ * Real.cosh t : ℝ), cexp (-z) * (-p 0 : ℝ), cexp (-z) * (-p 1 : ℝ), cexp (-z) * (-p 2 : ℝ)]

/-- `(i e^{-z})^{3/2}` -/
noncomputable def cz (z : ℂ) : ℂ := cexp (((3 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) * I - z))

/-- The test function with the amplitude. -/
noncomputable def hh (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := g x * (-x 0) ^ (3 / 2 : ℝ)

lemma InC.neg (c : InC g) {x : Fin 4 → ℝ} (hx : x ∈ tsupport g) : 0 < -x 0 := (norm_nonneg _).trans_lt (c x hx)

lemma hh_supp : tsupport (hh g) ⊆ tsupport g := tsupport_mul_subset_left

lemma hh_tf (h : Tf g) (c : InC g) : Tf (hh g) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, h.2.mul_right⟩
  by_cases hx : x ∈ tsupport g
  · exact h.1.contDiffAt.mul (ContDiffAt.rpow_const_of_ne (by fun_prop) (c.neg hx).ne')
  · have : hh g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      simp [hh, image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- As a Schwartz function. -/
noncomputable def hS (h : Tf g) (c : InC g) : 𝓢(Fin 4 → ℝ, ℝ) := (hh_tf h c).2.toSchwartzMap (hh_tf h c).1

lemma hS_coe (h : Tf g) (c : InC g) : (hS h c : (Fin 4 → ℝ) → ℝ) = hh g := rfl

/-- The family of integrands. -/
noncomputable def Gz (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) (z : ℂ) (p : P) (t : ℝ) : ℂ := ∫ x, (g x : ℂ) * ig m (sc z x) p t

/-- The family of functions of the momentum. -/
noncomputable def Fz (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) (z : ℂ) (p : P) : ℂ := ∫ t, Gz m g z p t

lemma amp_sc {z : ℂ} (hz : z ∈ strip Real.pi) {a : ℝ} (ha : 0 < -a) : amp (cexp (-z) * a) = cz z * (((-a) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have pi0 := Real.pi_pos
  set w : ℂ := (Real.pi / 2 : ℝ) * I - z with hw
  have wi : w.im = Real.pi / 2 - z.im := by simp [hw]
  have e : -I * (cexp (-z) * a) = ((-a : ℝ) : ℂ) * cexp w := by
    rw [hw, sub_eq_add_neg, Complex.exp_add]; push_cast; rw [Complex.exp_pi_div_two_mul_I]; ring
  unfold amp cz
  rw [← hw, e, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ha.ne') (exp_ne_zero _)), log_ofReal_mul ha (exp_ne_zero _), Complex.log_exp (by rw [wi]; linarith [hz.2]) (by rw [wi]; linarith [hz.1]),
    add_mul, Complex.exp_add, ofReal_cpow ha.le, cpow_def_of_ne_zero (ofReal_ne_zero.2 ha.ne'), ← ofReal_log ha.le, mul_comm w, mul_comm]

lemma mo_sc (z : ℂ) (x : Fin 4 → ℝ) (p : P) (t : ℝ) : mo (sc z x) p t = cexp (I * dt (qz z p t) x) := by
  unfold mo; congr 2
  simp [sc, dt, qz, Fin.sum_univ_four]; ring

lemma ig_sc {z : ℂ} (hz : z ∈ strip Real.pi) {x : Fin 4 → ℝ} (hx : 0 < -x 0) (p : P) (t : ℝ) :
    ig m (sc z x) p t = ((4 * Real.pi ^ 2)⁻¹ : ℝ) * cz z * ((√‖p‖ : ℂ) * cM m t) * ((((-x 0) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp (I * dt (qz z p t) x)) := by
  unfold ig; rw [mo_sc]
  change _ * amp (cexp (-z) * x 0) * _ = _
  rw [amp_sc hz hx]; ring

lemma Gz_eq (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) (p : P) (t : ℝ) :
    Gz m g z p t = ((4 * Real.pi ^ 2)⁻¹ : ℝ) * cz z * ((√‖p‖ : ℂ) * cM m t) * lap (hh g) (qz z p t) := by
  unfold Gz lap
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases k : g x = 0
  · simp [k, hh]
  · rw [ig_sc hz (c.neg (subset_tsupport _ k))]; unfold hh; push_cast; ring

lemma exp_im (z : ℂ) : (cexp (-z)).im = -(Real.exp (-z.re) * Real.sin z.im) := by rw [Complex.exp_im]; simp

lemma cs_sp (p : P) (x : Fin 4 → ℝ) : |p 0 * x 1 + p 1 * x 2 + p 2 * x 3| ≤ ‖p‖ * ‖sp x‖ := by
  rw [← inner_sp]; exact abs_real_inner_le_norm p (sp x)

lemma qz_good (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) (p : P) (t : ℝ) : Good (hh g) (qz z p t) := fun x hx => by
  have wx := c x (hh_supp hx)
  have sn : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
  have cs := abs_le.1 (cs_sp p x)
  have ct := Real.one_le_cosh t
  have e : ∑ i, (qz z p t i).im * x i = Real.exp (-z.re) * Real.sin z.im * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3) - ‖p‖ * Real.cosh t * x 0) := by
    simp only [qz, Fin.sum_univ_four, Matrix.cons_val, Complex.im_mul_ofReal, exp_im]; ring
  rw [e]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le sn) ?_
  have n := norm_nonneg p
  have k0 : 0 ≤ -x 0 := ((norm_nonneg _).trans wx.le)
  have k1 : ‖p‖ * ‖sp x‖ ≤ ‖p‖ * (-x 0) := mul_le_mul_of_nonneg_left wx.le n
  have k2 : ‖p‖ * (-x 0) * 1 ≤ ‖p‖ * (-x 0) * Real.cosh t := mul_le_mul_of_nonneg_left ct (mul_nonneg n k0)
  nlinarith [cs.1]

lemma cz_norm (z : ℂ) : ‖cz z‖ = Real.exp (-(3 / 2 * z.re)) := by unfold cz; rw [norm_exp, re_ofReal_mul]; simp

lemma qz_low {R : ℝ} {z : ℂ} (hR : |z.re| ≤ R) (p : P) (t : ℝ) : Real.exp (-(2 * R)) * (1 + (‖p‖ * Real.cosh t) ^ 2) ≤ 1 + ∑ i, ‖qz z p t i‖ ^ 2 := by
  have R0 : 0 ≤ R := (abs_nonneg _).trans hR
  have hR' := abs_le.1 hR
  have m1 : Real.exp (-(2 * R)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e0 : ‖qz z p t 0‖ ^ 2 = Real.exp (-(2 * z.re)) * (‖p‖ * Real.cosh t) ^ 2 := by
    change ‖cexp (-z) * (‖p‖ * Real.cosh t : ℝ)‖ ^ 2 = _
    rw [norm_mul, norm_exp, mul_pow, ← Real.exp_natCast_mul, norm_real, Real.norm_eq_abs, sq_abs]; simp
  have e1 : ‖qz z p t 0‖ ^ 2 ≤ ∑ i, ‖qz z p t i‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖qz z p t i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  have l : Real.exp (-(2 * R)) * (‖p‖ * Real.cosh t) ^ 2 ≤ Real.exp (-(2 * z.re)) * (‖p‖ * Real.cosh t) ^ 2 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [e0] at e1
  nlinarith

/-- The constant of the bound. -/
noncomputable def CG (h : Tf g) (c : InC g) (R : ℝ) : ℝ := (4 * Real.pi ^ 2)⁻¹ * Real.exp (3 / 2 * R) * (Real.exp (2 * R) * lapC (hS h c))

lemma lapC_nonneg (u : 𝓢(Fin 4 → ℝ, ℝ)) : 0 ≤ lapC u := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)

lemma CG_nonneg (h : Tf g) (c : InC g) (R : ℝ) : 0 ≤ CG h c R := by
  have := lapC_nonneg (hS h c); have := Real.pi_pos; unfold CG; positivity

/-- **The bound**, uniform up to the boundary of the strip. -/
lemma Gz_bd (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) {R : ℝ} (hR : |z.re| ≤ R) (p : P) (t : ℝ) : ‖Gz m g z p t‖ ≤ CG h c R * Dk (kap m) p t := by
  have pi0 := Real.pi_pos
  have L := lap_le (hS h c) (qz_good c hz p t)
  rw [hS_coe] at L
  have n := norm_nonneg (lap (hh g) (qz z p t))
  have q0 : 0 < 1 + (‖p‖ * Real.cosh t) ^ 2 := by positivity
  have b : ‖lap (hh g) (qz z p t)‖ ≤ Real.exp (2 * R) * lapC (hS h c) * (1 + (‖p‖ * Real.cosh t) ^ 2)⁻¹ := by
    have a := (mul_le_mul_of_nonneg_right (qz_low hR p t) n).trans L
    rw [← div_eq_mul_inv, le_div_iff₀ q0]
    calc _ = Real.exp (2 * R) * (Real.exp (-(2 * R)) * (1 + (‖p‖ * Real.cosh t) ^ 2) * ‖lap (hh g) (qz z p t)‖) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a (Real.exp_pos _).le
  have b2 : ‖cz z‖ ≤ Real.exp (3 / 2 * R) := by rw [cz_norm]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hR).1])
  rw [Gz_eq c hz, norm_mul, norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  have cc := cM_le m t
  calc _ ≤ (4 * Real.pi ^ 2)⁻¹ * Real.exp (3 / 2 * R) * (√‖p‖ * Real.cosh (kap m * t)) * (Real.exp (2 * R) * lapC (hS h c) * (1 + (‖p‖ * Real.cosh t) ^ 2)⁻¹) := by gcongr
    _ = _ := by unfold CG Dk; ring

lemma Dk_int' {k : ℝ} (k0 : 0 ≤ k) (k1 : k < 3 / 2) (p : P) : Integrable (Dk k p) := by
  by_cases hp : p = 0
  · have : Dk k p = fun _ => 0 := by funext t; simp [hp, Dk]
    rw [this]; exact integrable_zero _ _ _
  · exact Dk_int k0 k1 hp

lemma qz_cont (z : ℂ) (i : Fin 4) : Continuous fun y : P × ℝ => qz z y.1 y.2 i := by
  unfold qz; fin_cases i <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> exact continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))

lemma qz_diff (p : P) (t : ℝ) (i : Fin 4) : Differentiable ℂ fun z => qz z p t i := by
  unfold qz; fin_cases i <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> exact Differentiable.mul_const (by fun_prop) _

lemma Gz_cont (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) : Continuous fun y : P × ℝ => Gz m g z y.1 y.2 := by
  have l : ContinuousOn (fun y : P × ℝ => lap (hS h c) (qz z y.1 y.2)) univ := lap_cont (hS h c) (fun i => (qz_cont z i).continuousOn) fun y _ => qz_good c hz y.1 y.2
  have l := continuousOn_univ.1 l
  simp only [Gz_eq c hz]
  have a : Continuous fun z : P × ℝ => (√‖z.1‖ : ℂ) := by fun_prop
  have b : Continuous fun z : P × ℝ => (cM m z.2 : ℂ) := Complex.continuous_ofReal.comp ((cM_cont m).comp continuous_snd)
  exact (continuous_const.mul (a.mul b)).mul l

lemma cz_diff : Differentiable ℂ cz := by unfold cz; fun_prop

/-- **The family.** -/
theorem fam_sc (km : kap m < 3 / 2) (h : Tf g) (c : InC g) : Fam cone Real.pi (Fz m g) where
  meas z hz := (StronglyMeasurable.integral_prod_right (f := fun p t => Gz m g z p t) (Gz_cont h c hz).stronglyMeasurable).aestronglyMeasurable
  cont p z0 h0 := by
    have pc : Continuous fun t : ℝ => (p, t) := by fun_prop
    have ev : ∀ᶠ z in 𝓝[strip Real.pi] z0, z ∈ strip Real.pi ∧ |z.re| ≤ |z0.re| + 1 := (eventually_mem_nhdsWithin).and
      (((continuous_re.abs.tendsto z0).eventually (gt_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds |>.mono fun z hz => hz.le)
    refine continuousWithinAt_of_dominated (F := fun z t => Gz m g z p t) (bound := fun t => CG h c (|z0.re| + 1) * Dk (kap m) p t) ?_ ?_ ((Dk_int' (kap_nonneg m) km p).const_mul _) (ae_of_all _ fun t => ?_)
    · filter_upwards [ev] with z hz using ((Gz_cont h c hz.1).comp pc).aestronglyMeasurable
    · filter_upwards [ev] with z hz using ae_of_all _ fun t => Gz_bd h c hz.1 hz.2 p t
    · have l : ContinuousOn (fun z => lap (hS h c) (qz z p t)) (strip Real.pi) := lap_cont (hS h c) (fun i => (qz_diff p t i).continuous.continuousOn) fun z hz => qz_good c hz p t
      exact (((continuousOn_const.mul cz_diff.continuous.continuousOn).mul continuousOn_const).mul l).congr (fun z hz => Gz_eq c hz p t) z0 h0
  holo p := by
    have pc : Continuous fun t : ℝ => (p, t) := by fun_prop
    refine holo_int (fun z hz => ((Gz_cont h c (strip'_sub _ hz)).comp pc).aestronglyMeasurable) (fun t => ?_) fun z0 h0 => ?_
    · have l : DifferentiableOn ℂ (fun z => lap (hS h c) (qz z p t)) (strip' Real.pi) := lap_holo (hS h c) (strip'_open _) (fun i => (qz_diff p t i).differentiableOn) fun z hz => qz_good c (strip'_sub _ hz) p t
      exact ((((differentiableOn_const _).mul cz_diff.differentiableOn).mul (differentiableOn_const _)).mul l).congr fun z hz => Gz_eq c (strip'_sub _ hz) p t
    · have o : IsOpen (strip' Real.pi ∩ {z | |z.re| < |z0.re| + 1}) := (strip'_open _).inter (isOpen_lt (by fun_prop) continuous_const)
      obtain ⟨R, R0, hR⟩ := Metric.isOpen_iff.1 o z0 ⟨h0, by simp⟩
      exact ⟨R, R0, _, (Dk_int' (kap_nonneg m) km p).const_mul (CG h c (|z0.re| + 1)), fun z hz => (hR hz).1, fun z hz t => Gz_bd h c (strip'_sub _ (hR hz).1) (hR hz).2.le p t⟩
  bound R := by
    refine ⟨fun p => CG h c R * Ek (kap m) p, ((memLp_two_iff_integrable_sq (Ek_meas (kap m)).aestronglyMeasurable).1 (Ek_mem (kap_nonneg m) km)).const_mul (CG h c R ^ 2) |>.congr (ae_of_all _ fun p => by simp only; ring), fun z hz hR p => ?_⟩
    unfold Fz Ek
    simp only
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((Dk_int' (kap_nonneg m) km p).const_mul _) (ae_of_all _ fun t => Gz_bd h c hz hR p t)

end RealTime.DsM.Th
