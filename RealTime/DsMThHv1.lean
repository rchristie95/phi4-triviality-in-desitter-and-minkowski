import RealTime.DsMThTail3

/-!
# Heavy fields: the bound `e^{-3s/2}` uniformly in the strip

For `M² > 9/4` the integrals over the rapidity contain `cos (μt)`, `μ = √(M² - 9/4)`.  Integration by parts in the rapidity shows `|Fz m g z p| ≤ C e^{-3/2 Re z} |p|^{1/2}` (`Fz_hv`) for all `z` in the closed strip, without
a logarithm.  `Wz_late_hv` is the consequence for the inner products.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap ContDiff

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ}

/-- The function times `x₀`. -/
def x0g (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := x 0 * g x

lemma x0g_tf (h : Tf g) : Tf (x0g g) := ⟨(by fun_prop : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => x 0).mul h.1, h.2.mul_left⟩

lemma x0g_inC (c : InC g) : InC (x0g g) := fun x hx => c x (tsupport_mul_subset_right (f := fun x : Fin 4 → ℝ => x 0) (g := g) hx)

lemma hh_x0g (x : Fin 4 → ℝ) : hh (x0g g) x = x 0 * hh g x := by unfold hh x0g; ring

lemma qz_dt (z : ℂ) (p : P) (t : ℝ) (x : Fin 4 → ℝ) : dt (qz z p t) x = cexp (-z) * (‖p‖ * Real.cosh t : ℝ) * x 0 + dt (fun i => if i = 0 then 0 else qz z p 0 i) x := by
  simp [dt, qz, Fin.sum_univ_four]; ring

/-- The derivative in the rapidity. -/
lemma lap_rap (h : Tf g) (c : InC g) (z : ℂ) (p : P) (t : ℝ) :
    HasDerivAt (fun t : ℝ => lap (hh g) (qz z p t)) (I * (cexp (-z) * (‖p‖ * Real.sinh t : ℝ)) * lap (hh (x0g g)) (qz z p t)) t := by
  have H := hh_tf h c
  set D : (Fin 4 → ℝ) → ℂ := dt (fun i => if i = 0 then 0 else qz z p 0 i) with hD
  have cD : Continuous D := dt_cont _
  set F : ℝ → (Fin 4 → ℝ) → ℂ := fun t x => (hh g x : ℂ) * cexp (I * (cexp (-z) * (‖p‖ * Real.cosh t : ℝ) * x 0 + D x)) with hF
  set F' : ℝ → (Fin 4 → ℝ) → ℂ := fun t x => (hh g x : ℂ) * (cexp (I * (cexp (-z) * (‖p‖ * Real.cosh t : ℝ) * x 0 + D x)) * (I * (cexp (-z) * (‖p‖ * Real.sinh t : ℝ) * x 0))) with hF'
  have cg : Continuous fun x => (hh g x : ℂ) := continuous_ofReal.comp H.1.continuous
  have cF' : Continuous fun y : ℝ × (Fin 4 → ℝ) => F' y.1 y.2 := by
    have := cg.comp (continuous_snd (X := ℝ)); simp only [hF']; fun_prop
  have cF : ∀ t, Continuous (F t) := fun t => by simp only [hF]; fun_prop
  have cm : ∀ (f : (Fin 4 → ℝ) → ℂ), Continuous f → (∀ x, hh g x = 0 → f x = 0) → Integrable f := fun f cf z0 =>
    cf.integrable_of_hasCompactSupport (H.2.mono fun x hx k => hx (z0 x k))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod H.2.isCompact).exists_bound_of_continuousOn cF'.continuousOn
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := (volume : Measure (Fin 4 → ℝ))) (F := F) (F' := F') (bound := (tsupport (hh g)).indicator fun _ => B) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (cF s).aestronglyMeasurable) (cm _ (cF t) fun x hx => by simp [hF, hx]) ((cF'.comp (by fun_prop : Continuous fun x : Fin 4 → ℝ => (t, x))).aestronglyMeasurable)
    (ae_of_all _ fun x s hs => ?_) ((integrable_indicator_iff (isClosed_tsupport _).measurableSet).2 (integrableOn_const H.2.isCompact.measure_lt_top.ne)) (ae_of_all _ fun x s _ => ?_)).2
  · have e1 : (fun t : ℝ => lap (hh g) (qz z p t)) = fun t => ∫ x, F t x := by
      funext t; unfold lap; simp only [qz_dt, ← hD, hF]
    rw [e1]
    refine key.congr_deriv ?_
    unfold lap
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF', hh_x0g, qz_dt, ← hD]; push_cast; ring
  · by_cases k : x ∈ tsupport (hh g)
    · rw [indicator_of_mem k]; exact hB (s, x) ⟨Metric.ball_subset_closedBall hs, k⟩
    · rw [indicator_of_notMem k]; simp [hF', image_eq_zero_of_notMem_tsupport k]
  · have a : HasDerivAt (fun t : ℝ => ((‖p‖ * Real.cosh t : ℝ) : ℂ)) ((‖p‖ * Real.sinh s : ℝ) : ℂ) s := ((Real.hasDerivAt_cosh s).const_mul ‖p‖).ofReal_comp
    exact ((((((a.const_mul (cexp (-z))).mul_const (x 0 : ℂ)).add_const (D x)).const_mul I).cexp).const_mul (hh g x : ℂ))

/-- Decay in the rapidity. -/
lemma lap_rap_le (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) (p : P) (t : ℝ) :
    ‖lap (hh g) (qz z p t)‖ ≤ lapC4 (hS h c) * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹ := by
  have L := lap_le4 (hS h c) (qz_good c hz p t)
  rw [hS_coe] at L
  have n := norm_nonneg (lap (hh g) (qz z p t))
  have q0 : 0 < (1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2 := by positivity
  have e1 : (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2 ≤ ∑ i, ‖qz z p t i‖ ^ 2 := by
    have e0 : ‖qz z p t 0‖ ^ 2 = (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2 := by
      change ‖cexp (-z) * (‖p‖ * Real.cosh t : ℝ)‖ ^ 2 = _
      rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (by have := Real.cosh_pos t; positivity), neg_re, mul_assoc]
    rw [← e0]; exact Finset.single_le_sum (f := fun i => ‖qz z p t i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [← div_eq_mul_inv, le_div_iff₀ q0, mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) n).trans L

lemma cosh_dec {a : ℝ} (ha : 0 < a) : Integrable fun t : ℝ => Real.cosh t * ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹ := by
  have cc : Continuous fun t : ℝ => Real.cosh t * ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹ := Real.continuous_cosh.mul ((by fun_prop : Continuous fun t : ℝ => (1 + (a * Real.cosh t) ^ 2) ^ 2).inv₀ fun t => by positivity)
  refine ((exp_abs_int one_pos).const_mul (2 * (a ^ 2)⁻¹)).mono' cc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have c0 := Real.cosh_pos t
  have c1 : Real.exp |t| / 2 ≤ Real.cosh t := by rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]
  rw [Real.norm_of_nonneg (by positivity)]
  have a1 : ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹ ≤ ((a * Real.cosh t) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (a * Real.cosh t)])
  calc _ ≤ Real.cosh t * ((a * Real.cosh t) ^ 2)⁻¹ := by gcongr
    _ = (a ^ 2)⁻¹ * (Real.cosh t)⁻¹ := by field_simp
    _ ≤ (a ^ 2)⁻¹ * (Real.exp |t| / 2)⁻¹ := by gcongr
    _ = _ := by rw [show -1 * |t| = -|t| by ring, Real.exp_neg]; field_simp

/-- **Integration by parts in the rapidity.** -/
lemma rap_parts (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) {p : P} (hp : p ≠ 0) {μ : ℝ} (m0 : 0 < μ) :
    ∫ t : ℝ, (Real.cos (μ * t) : ℂ) * lap (hh g) (qz z p t) = -∫ t : ℝ, I * (cexp (-z) * (‖p‖ * Real.sinh t : ℝ)) * lap (hh (x0g g)) (qz z p t) * ((Real.sin (μ * t) / μ : ℝ) : ℂ) := by
  have n := norm_pos_iff.2 hp
  have a0 : 0 < Real.exp (-z.re) * ‖p‖ := by positivity
  have h' := x0g_tf h
  have c' := x0g_inC c
  have D := cosh_dec a0
  have cu : Continuous fun t : ℝ => lap (hh g) (qz z p t) := continuous_iff_continuousAt.2 fun t => (lap_rap h c z p t).continuousAt
  have cu' : Continuous fun t : ℝ => lap (hh (x0g g)) (qz z p t) := continuous_iff_continuousAt.2 fun t => (lap_rap h' c' z p t).continuousAt
  have one : ∀ t : ℝ, 1 ≤ Real.cosh t := Real.one_le_cosh
  have L := lapC4_nonneg (hS h c)
  have L' := lapC4_nonneg (hS h' c')
  have b1 : ∀ t, ‖lap (hh g) (qz z p t)‖ ≤ lapC4 (hS h c) * (Real.cosh t * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹) := fun t =>
    (lap_rap_le h c hz p t).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one t)) L)
  have sb : ∀ t : ℝ, ‖((Real.sin (μ * t) / μ : ℝ) : ℂ)‖ ≤ μ⁻¹ := fun t => by
    rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos m0, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have shl : ∀ t : ℝ, |Real.sinh t| ≤ Real.cosh t := fun t => abs_le.2 ⟨by linarith [Real.sinh_lt_cosh (-t), Real.sinh_neg t, Real.cosh_neg t], (Real.sinh_lt_cosh t).le⟩
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ) (u := fun t : ℝ => lap (hh g) (qz z p t)) (v := fun t : ℝ => ((Real.sin (μ * t) / μ : ℝ) : ℂ)) (u' := fun t => I * (cexp (-z) * (‖p‖ * Real.sinh t : ℝ)) * lap (hh (x0g g)) (qz z p t))
    (v' := fun t => (Real.cos (μ * t) : ℂ)) (fun t _ => lap_rap h c z p t) (fun t _ => ?_) ?_ ?_ ?_
  · rw [← key]; exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  · have a : HasDerivAt (fun t : ℝ => Real.sin (μ * t) / μ) (Real.cos (μ * t)) t := by
      have := (((hasDerivAt_id t).const_mul μ).sin).div_const μ
      refine this.congr_deriv ?_
      simp only [id, mul_one]; field_simp
    exact a.ofReal_comp
  · refine (D.const_mul (lapC4 (hS h c))).mono' (cu.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Pi.mul_apply, norm_mul, norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (b1 t)
  · refine (D.const_mul (Real.exp (-z.re) * ‖p‖ * lapC4 (hS h' c') * μ⁻¹)).mono' ((((by fun_prop : Continuous fun t : ℝ => I * (cexp (-z) * ((‖p‖ * Real.sinh t : ℝ) : ℂ))).mul cu').mul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Pi.mul_apply, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_exp, neg_re, norm_real, norm_mul, norm_norm, Real.norm_eq_abs]
    calc _ ≤ Real.exp (-z.re) * (‖p‖ * Real.cosh t) * (lapC4 (hS h' c') * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹) * μ⁻¹ := by
          gcongr
          · exact shl t
          · exact lap_rap_le h' c' hz p t
          · exact sb t
      _ = _ := by ring
  · refine (D.const_mul (lapC4 (hS h c) * μ⁻¹)).mono' (cu.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Pi.mul_apply, norm_mul]
    calc _ ≤ lapC4 (hS h c) * (Real.cosh t * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹) * μ⁻¹ := mul_le_mul (b1 t) (sb t) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **The bound for heavy fields**, uniform in the closed strip. -/
theorem Fz_hv (hm : 9 / 4 < m) (h : Tf g) (c : InC g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip Real.pi, ∀ p : P, p ≠ 0 → ‖Fz m g z p‖ ≤ C * Real.exp (-(3 / 2 * z.re)) * ‖p‖ ^ (1 / 2 : ℝ) := by
  have h' := x0g_tf h
  have c' := x0g_inC c
  have L' := lapC4_nonneg (hS h' c')
  have m0 : 0 < √(m - 9 / 4) := Real.sqrt_pos.2 (by linarith)
  have pi0 := Real.pi_pos
  have J0 : 0 ≤ ∫ u, jk 1 u := integral_nonneg fun u => jk_nonneg 1 u
  refine ⟨(4 * Real.pi ^ 2)⁻¹ * (lapC4 (hS h' c') * (√(m - 9 / 4))⁻¹ * (2 ^ (1 : ℝ) * ∫ u, jk 1 u)), by positivity, fun z hz p hp => ?_⟩
  have n := norm_pos_iff.2 hp
  have a0 : 0 < Real.exp (-z.re) * ‖p‖ := by positivity
  have e : Fz m g z p = ((4 * Real.pi ^ 2)⁻¹ : ℝ) * cz z * (√‖p‖ : ℂ) * ∫ t : ℝ, (Real.cos (√(m - 9 / 4) * t) : ℂ) * lap (hh g) (qz z p t) := by
    unfold Fz
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [Gz_eq c hz, cM, ite_eq_right (not_le.2 hm)]; ring
  have b := rap_late (κ := 1) (k := 1) zero_le_one le_rfl one_pos (by norm_num) a0 (F := fun t : ℝ => I * (cexp (-z) * (‖p‖ * Real.sinh t : ℝ)) * lap (hh (x0g g)) (qz z p t) * ((Real.sin (√(m - 9 / 4) * t) / √(m - 9 / 4) : ℝ) : ℂ))
    (A := Real.exp (-z.re) * ‖p‖ * (lapC4 (hS h' c') * (√(m - 9 / 4))⁻¹)) (by positivity) fun t => by
      have shl : |Real.sinh t| ≤ Real.cosh t := abs_le.2 ⟨by linarith [Real.sinh_lt_cosh (-t), Real.sinh_neg t, Real.cosh_neg t], (Real.sinh_lt_cosh t).le⟩
      have sb : ‖((Real.sin (√(m - 9 / 4) * t) / √(m - 9 / 4) : ℝ) : ℂ)‖ ≤ (√(m - 9 / 4))⁻¹ := by
        rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos m0, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_exp, neg_re, norm_real, norm_mul, norm_norm, Real.norm_eq_abs, one_mul]
      calc _ ≤ Real.exp (-z.re) * (‖p‖ * Real.cosh t) * (lapC4 (hS h' c') * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹) * (√(m - 9 / 4))⁻¹ := by
            gcongr; exact lap_rap_le h' c' hz p t
        _ = _ := by ring
  rw [e, rap_parts h c hz hp m0, norm_mul, norm_mul, norm_mul, norm_neg, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _), cz_norm, ← Real.sqrt_eq_rpow]
  have b' : ‖∫ t : ℝ, I * (cexp (-z) * (‖p‖ * Real.sinh t : ℝ)) * lap (hh (x0g g)) (qz z p t) * ((Real.sin (√(m - 9 / 4) * t) / √(m - 9 / 4) : ℝ) : ℂ)‖ ≤ lapC4 (hS h' c') * (√(m - 9 / 4))⁻¹ * (2 ^ (1 : ℝ) * ∫ u, jk 1 u) := by
    refine b.trans (le_of_eq ?_)
    rw [Real.rpow_neg a0.le, Real.rpow_one (Real.exp (-z.re) * ‖p‖)]
    field_simp
  calc _ ≤ (4 * Real.pi ^ 2)⁻¹ * Real.exp (-(3 / 2 * z.re)) * √‖p‖ * (lapC4 (hS h' c') * (√(m - 9 / 4))⁻¹ * (2 ^ (1 : ℝ) * ∫ u, jk 1 u)) := by gcongr
    _ = _ := by ring

lemma kap_hv (hm : 9 / 4 < m) : kap m = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)

/-- **Decay of the inner products for heavy fields**, uniform in the closed strip. -/
theorem Wz_late_hv (hm : 9 / 4 < m) {f : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (h : Tf g) (c : InC g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip Real.pi, ‖inner ℂ (Wz m f 0) (Wz m g z)‖ ≤ C * Real.exp (-(3 / 2 * z.re)) := by
  have k0 := kap_hv hm
  have km : kap m < 3 / 2 := by rw [k0]; norm_num
  obtain ⟨C, C0, hC⟩ := Fz_hv hm h c
  have i0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have c1 := CF_nonneg hf cf 1
  have c2 := CF_nonneg hf cf (7 / 2)
  refine ⟨(CF hf cf 1 + CF hf cf (7 / 2)) * C * ∫ p, wt (1 / 2) p ∂cone, mul_nonneg (by positivity) (integral_nonneg fun p => wt_nonneg _ p), fun z hz => ?_⟩
  rw [Submodule.coe_inner, Wz_val km hf cf i0, Wz_val km h c hz, vec_ip3 ((fam_sc km hf cf).mem i0) ((fam_sc km h c).mem hz)]
  refine (norm_integral_le_of_norm_le ((wt_int (k := 1 / 2) (by norm_num) (by norm_num)).const_mul ((CF hf cf 1 + CF hf cf (7 / 2)) * C * Real.exp (-(3 / 2 * z.re)))) ?_).trans
    (le_of_eq (integral_const_mul _ _ |>.trans (mul_right_comm _ _ _)))
  filter_upwards [ae_ne_cone] with p hp
  have n := norm_pos_iff.2 hp
  have a := hC z hz p hp
  have b1 := Fz_pw hf cf (m := m) (k := 1) (by rw [k0]; norm_num) one_pos (by norm_num) i0 hp
  have b2 := Fz_pw hf cf (m := m) (k := 7 / 2) (by rw [k0]; norm_num) (by norm_num) (by norm_num) i0 hp
  rw [Complex.zero_re, mul_zero, neg_zero, Real.exp_zero, mul_one] at b1 b2
  rw [norm_mul, RCLike.norm_conj]
  unfold wt
  split_ifs
  · calc _ ≤ C * Real.exp (-(3 / 2 * z.re)) * ‖p‖ ^ (1 / 2 : ℝ) * (CF hf cf 1 * ‖p‖ ^ (1 / 2 - 1 : ℝ)) := by gcongr
      _ = CF hf cf 1 * C * Real.exp (-(3 / 2 * z.re)) * ‖p‖ ^ (1 - 2 * (1 / 2) : ℝ) := by
        rw [show (1 - 2 * (1 / 2) : ℝ) = 1 / 2 + (1 / 2 - 1) by ring, Real.rpow_add n]; ring
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ C * Real.exp (-(3 / 2 * z.re)) * ‖p‖ ^ (1 / 2 : ℝ) * (CF hf cf (7 / 2) * ‖p‖ ^ (1 / 2 - 7 / 2 : ℝ)) := by gcongr
      _ = CF hf cf (7 / 2) * C * Real.exp (-(3 / 2 * z.re)) * ‖p‖ ^ (-2 - 1 / 2 : ℝ) := by
        rw [show (-2 - 1 / 2 : ℝ) = 1 / 2 + (1 / 2 - 7 / 2) by ring, Real.rpow_add n]; ring
      _ ≤ _ := by gcongr; linarith

end RealTime.DsM.Th
