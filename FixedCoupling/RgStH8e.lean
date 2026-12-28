import FixedCoupling.RgStH8d
import FixedCoupling.RgStH8c
import FixedCoupling.RgStD8b
/-!
# Package 8, file 8e: Cauchy's estimate at one field; the derivatives of Maps 4 to 6 along `t ↦ t k`
* `stH_cauchy2`: as `stH_cauchy1`, with a second bound that need not be continuous in the field.
* `stH_Bdp_der`: the same for the bounds `Bdp`. * `stH_hl_lvl`: `ℓ₊ ≤ 𝔥₊`. * `stH_line_diff`: Maps 3 to 6 along `t ↦ t k` are holomorphic.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem stH_cauchy2 (p : Seminorm ℝ E) {r : ℝ} (hr : 0 < r) {F : ℂ → E → ℂ} {R R₀ : E → ℝ} (hR : Continuous R)
    (h : ∀ z, ‖z‖ < r → ContDiff ℝ ∞ (F z) ∧ ∀ φ, norm_T p (F z) φ ≤ ENNReal.ofReal (R φ) ∧ norm_T p (F z) φ ≤ ENNReal.ofReal (R₀ φ))
    (ha : ∀ φ, DifferentiableOn ℂ (fun z => F z φ) (Metric.ball 0 r)) :
    ContDiff ℝ ∞ (fun φ => deriv (fun z => F z φ) 0) ∧ ∀ φ, norm_T p (fun φ => deriv (fun z => F z φ) 0) φ ≤ ENNReal.ofReal (R₀ φ * r⁻¹) := by
  have main : ∀ s, 0 < s → s < r → ContDiff ℝ ∞ (fun φ => deriv (fun z => F z φ) 0) ∧
      ∀ φ, norm_T p (fun φ => deriv (fun z => F z φ) 0) φ ≤ ENNReal.ofReal (R₀ φ * s⁻¹) := fun s h0 hs => by
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let w : ℝ → ℂ := fun θ => (2 * Real.pi * Complex.I)⁻¹ * ((circleMap 0 s θ * Complex.I) * (circleMap 0 s θ ^ 2)⁻¹)
    have hpi := Real.pi_pos
    have hc : ∀ θ, ‖circleMap 0 s θ‖ = s := fun θ => by simp [abs_of_pos h0]
    have hc0 : ∀ θ, circleMap 0 s θ ≠ 0 := fun θ => by rw [← norm_pos_iff, hc]; exact h0
    have hw : ∀ θ, ‖w θ‖ = (2 * Real.pi * s)⁻¹ := fun θ => by
      simp only [w, norm_mul, norm_inv, norm_pow, hc, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpi, Complex.norm_ofNat]
      field_simp
    have hwc : Continuous w := by
      have h1 : Continuous (circleMap 0 s) := continuous_circleMap 0 s

      exact continuous_const.mul ((h1.mul continuous_const).mul ((h1.pow 2).inv₀ fun θ => pow_ne_zero 2 (hc0 θ)))
    have e : (fun φ => deriv (fun z => F z φ) 0) = fun φ => ∫ θ, w θ * F (circleMap 0 s θ) φ ∂μ := by
      funext φ
      have := (((ha φ).mono (Metric.closedBall_subset_ball hs))).deriv_eq_smul_circleIntegral h0
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Complex.I_ne_zero, Real.pi_ne_zero]
      rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)] at this
      have h2 : deriv (fun z => F z φ) 0 = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) • deriv (fun z => F z φ) 0) := by
        rw [smul_eq_mul, inv_mul_cancel_left₀ hne]
      rw [h2, ← this, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only [w, smul_eq_mul, deriv_circleMap, sub_zero, one_div]; ring
    have hz : ∀ θ, ‖circleMap 0 s θ‖ < r := fun θ => by rw [hc]; exact hs
    have b1 : ∀ θ φ, norm_T p (fun φ => w θ * F (circleMap 0 s θ) φ) φ ≤ ENNReal.ofReal ((2 * Real.pi * s)⁻¹ * R φ) := fun θ φ => by
      rw [sd_T_csmul p (h _ (hz θ)).1, ENNReal.ofReal_mul (by positivity), ← ofReal_norm, hw]
      gcongr
      exact ((h _ (hz θ)).2 φ).1
    have b2 : ∀ θ φ, norm_T p (fun φ => w θ * F (circleMap 0 s θ) φ) φ ≤ ENNReal.ofReal ((2 * Real.pi * s)⁻¹ * R₀ φ) := fun θ φ => by
      rw [sd_T_csmul p (h _ (hz θ)).1, ENNReal.ofReal_mul (by positivity), ← ofReal_norm, hw]
      gcongr
      exact ((h _ (hz θ)).2 φ).2
    obtain ⟨u, v⟩ := stH_int (μ := μ) p (F := fun φ θ => w θ * F (circleMap 0 s θ) φ) (R := fun φ => (2 * Real.pi * s)⁻¹ * R φ) (fun φ => by
      refine (hwc.mul ?_).aestronglyMeasurable
      refine (ha φ).continuousOn.comp_continuous (continuous_circleMap 0 s) fun θ => ?_
      simpa using hz θ) (fun θ => contDiff_const.mul (h _ (hz θ)).1) (continuous_const.mul hR) b1
    rw [e]
    refine ⟨u, fun φ => (v φ).trans ((lintegral_mono fun θ => b2 θ φ).trans ?_)⟩
    rw [lintegral_const]
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [← ENNReal.ofReal_mul' (by positivity)]
    refine le_of_eq (congrArg _ ?_)
    field_simp
  refine ⟨(main (r / 2) (by linarith) (by linarith)).1, fun φ => ?_⟩
  have t : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal (R₀ φ * s⁻¹)) (𝓝[<] r) (𝓝 (ENNReal.ofReal (R₀ φ * r⁻¹))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact ((tendsto_const_nhds).mul (tendsto_inv₀ hr.ne')).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs using (main s hs.1 hs.2).2 φ

end gen
variable {E : st_Env}
theorem stH_Bdp_der (hE : E.Ok) (hle : E.Hp false ≤ E.Hp true) {F : ℂ → E.Fn} {r M M' q : ℝ} (hr : 0 < r) {X : Finset E.Bp} (s : Bool)
    (h : ∀ z : ℂ, ‖z‖ < r → ContDiff ℝ ∞ (F z) ∧ E.Bdp true M' q X (F z) ∧ E.Bdp s M q X (F z)) (ha : ∀ φ, DifferentiableOn ℂ (fun z => F z φ) (Metric.ball 0 r)) :
    ContDiff ℝ ∞ (fun φ => deriv (fun z => F z φ) 0) ∧ E.Bdp s (M * r⁻¹) q X (fun φ => deriv (fun z => F z φ) 0) := by
  have hc : Continuous fun φ => M' * stG_wR E true q X φ := by
    simp only [stG_wR, ite_true, st_Env.Rp]; exact continuous_const.mul (stH_RcG_cont _ _ _)
  cases s with
  | true =>
    have key := stH_cauchy2 (st_Ph E.q E.N (E.j + 1) (E.Hp true)) hr (F := F) (R := fun φ => M' * stG_wR E true q X φ) (R₀ := fun φ => M * stG_wR E true q X φ) hc
      (fun z hz => ⟨(h z hz).1, fun φ => ⟨stG_Bdp.1 (h z hz).2.1 φ (by simp), stG_Bdp.1 (h z hz).2.2 φ (by simp)⟩⟩) ha
    refine ⟨key.1, stG_Bdp.2 fun φ _ => (key.2 φ).trans (le_of_eq (congrArg _ (by ring)))⟩
  | false =>
    classical
    have hT : ∀ z : ℂ, ‖z‖ < r → ∀ φ, E.Tp false (F z) φ ≤ ENNReal.ofReal (M' * stG_wR E true q X φ) := fun z hz φ =>
      (norm_T_mono_Phi (stE_Hp_ne hE true) (stE_Hp_ne hE false) hle le_rfl _ _ φ).trans (stG_Bdp.1 (h z hz).2.1 φ (by simp))
    have key := stH_cauchy2 (st_Ph E.q E.N (E.j + 1) (E.Hp false)) hr (F := F) (R := fun φ => M' * stG_wR E true q X φ)
      (R₀ := fun φ => if φ = 0 then M else M' * stG_wR E true q X φ) hc
      (fun z hz => ⟨(h z hz).1, fun φ => ⟨hT z hz φ, by
        split_ifs with h0
        · have := stG_Bdp.1 (h z hz).2.2 φ fun _ => h0
          simp only [stG_wR, Bool.false_eq_true, ite_false, mul_one] at this; exact this
        · exact hT z hz φ⟩⟩) ha
    refine ⟨key.1, stG_Bdp.2 fun φ hφ => (key.2 φ).trans (le_of_eq (congrArg _ ?_))⟩
    rw [ite_eq_left (hφ rfl)]; simp [stG_wR]
/-- `ℓ₊ ≤ 𝔥₊`. -/
theorem stH_hl_lvl : st_lvl3 fun E _ => E.Hp false ≤ E.Hp true := by
  refine st_lvl3_imp ?_ (st_lvl3_g (fun _ q _ _ c _ _ B => (1 / (1 + |2 * stD_KS q (c * (1 + B))|)) ^ (100 : ℝ)) (fun C q L Cp c e r B => by positivity) st_lvl3_ok)
  rintro E hE C hC ⟨-, hg⟩
  refine (stD_hlp hE (K := 1 + |2 * stD_KS E.q (E.c * (1 + E.B))|) ?_ (by linarith [le_abs_self (2 * stD_KS E.q (E.c * (1 + E.B)))])).1
  have h1 : E.g ^ (1 / 100 : ℝ) ≤ 1 / (1 + |2 * stD_KS E.q (E.c * (1 + E.B))|) := by
    refine (Real.rpow_le_rpow hE.g0.le hg (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ (1 + |2 * stD_KS E.q (E.c * (1 + E.B))|) * (1 / (1 + |2 * stD_KS E.q (E.c * (1 + E.B))|)) := by gcongr
    _ = 1 := by field_simp
/-- Maps 3 to 6 along `t ↦ t k` are holomorphic if Map 3 is. -/
theorem stH_line_diff (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {γ : ℂ} {V : E.Pot} {k : ℂ → E.Act} {r : ℝ}
    (a3 : ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => E.f3 V (k (z 0)) X φ) {z | ∀ i, ‖z i‖ < r}) (X) (φ : E.Fld) :
    (Conn E.Gp X → DifferentiableOn ℂ (fun t : ℂ => E.f3 V (k t) X φ) (Metric.ball 0 r)) ∧
    DifferentiableOn ℂ (fun t : ℂ => E.f4 V (k t) X φ) (Metric.ball 0 r) ∧
    DifferentiableOn ℂ (fun t : ℂ => E.f5 V (k t) X φ) (Metric.ball 0 r) ∧
    DifferentiableOn ℂ (fun t : ℂ => E.fKt γ V (k t) X φ) (Metric.ball 0 r) ∧
    DifferentiableOn ℂ (fun t : ℂ => E.fp γ V (k t) X φ) (Metric.ball 0 r) := by
  have hO := stH_poly_open (n := 1) fun _ => r
  have an := fun X => stH_fp_an h1a h1g h2a h2e hE hO (A := fun _ => V) (k := fun z => k (z 0)) (fun x S => analyticOnNhd_const) φ (fun X hX => a3 X hX φ) γ X
  have a5 : ∀ X, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => E.f5 V (k (z 0)) X φ) {z | ∀ i, ‖z i‖ < r} := fun X => by
    simp only [st_Env.f5, ← st_circ_eval]
    exact stH_circ_an (I := fun z B => (E.fItB V B - st_I (E.w + E.Γ) (E.fU V) B) φ) (fun B => analyticOnNhd_const) (fun Y _ => (an Y).1) X
  have aK : AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => E.fKt γ V (k (z 0)) X φ) {z | ∀ i, ‖z i‖ < r} := analyticOnNhd_const.mul (a5 X)
  have conv : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => f (z 0)) {z | ∀ i, ‖z i‖ < r} → DifferentiableOn ℂ f (Metric.ball 0 r) := fun f hf t ht => by
    have h3 : AnalyticAt ℂ (fun t : ℂ => fun _ : Fin 1 => t) t := (ContinuousLinearMap.pi (R := ℂ) fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ).analyticAt t
    have h4 := AnalyticAt.comp (g := fun z : Fin 1 → ℂ => f (z 0)) (f := fun t : ℂ => fun _ : Fin 1 => t) (x := t) (hf _ fun _ => by simpa using ht) h3
    exact h4.differentiableAt.differentiableWithinAt
  exact ⟨fun hX => conv _ (a3 X hX φ), conv _ (an X).1, conv _ (a5 X), conv _ aK, conv _ (an X).2⟩
end Rg
