import FixedCoupling.RgStSpec9
/-!
# Package 8, file 1: Cauchy's estimate in the Taylor norm (8c)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integral of a family of smooth functions with a locally uniform bound in the Taylor norm is smooth; norm under the integral. -/
theorem stH_int [IsFiniteMeasure μ] (p : Seminorm ℝ E) {F : E → Ω → ℂ} (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    (hF : ∀ o, ContDiff ℝ ∞ fun x => F x o) {R : E → ℝ} (hR : Continuous R)
    (hb : ∀ o x, norm_T p (fun x => F x o) x ≤ ENNReal.ofReal (R x)) :
    ContDiff ℝ ∞ (fun x => ∫ o, F x o ∂μ) ∧
      ∀ x, norm_T p (fun x => ∫ o, F x o ∂μ) x ≤ ∫⁻ o, norm_T p (fun x => F x o) x ∂μ := by
  have hp : Continuous p := (p.convexOn.locallyLipschitz).continuous
  obtain ⟨C, hC, hpC⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  have key : ∀ x₀ : E, ∃ M : ℝ, 0 ≤ M ∧ ∀ o, ∀ x ∈ Metric.ball x₀ 1, norm_T p (fun x => F x o) x ≤ ENNReal.ofReal M := fun x₀ => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1).bddAbove_image (f := R) hR.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun o x hx => (hb o x).trans (ENNReal.ofReal_le_ofReal ((hM ⟨x, Metric.ball_subset_closedBall hx, rfl⟩).trans (le_max_left _ _)))⟩
  have dom : ∀ x₀ : E, ∃ bd : ℕ → ℝ, ∀ n o, ∀ x ∈ Metric.ball x₀ 1, ‖iteratedFDeriv ℝ n (fun y => F y o) x‖ ≤ bd n := fun x₀ => by
    obtain ⟨M, hM, h⟩ := key x₀
    refine ⟨fun n => C ^ n * (n.factorial * M), fun n o x hx => ?_⟩
    refine (norm_op_le_T p hC.le hpC _ n x (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h o x hx))).trans ?_
    show C ^ n * (n.factorial * _) ≤ C ^ n * (n.factorial * M)
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal hM (h o x hx)
  constructor
  · refine contDiff_of_differentiable_iteratedFDeriv fun n _ x₀ => ?_
    obtain ⟨bd, h⟩ := dom x₀
    have hU : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds _ one_pos
    have e := norm_iter_integral (μ := μ) hm hF Metric.isOpen_ball (bd := fun n _ => bd n) (fun n => integrable_const _)
      (fun n => Filter.Eventually.of_forall fun o => h n o) n
    have hd : ∀ o, Differentiable ℝ (iteratedFDeriv ℝ n fun z => F z o) := fun o =>
      (hF o).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
    have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := fun x o => iteratedFDeriv ℝ n (fun z => F z o) x)
      (F' := fun x o => fderiv ℝ (iteratedFDeriv ℝ n fun z => F z o) x) (bound := fun _ => bd (n + 1)) hU
      (Filter.Eventually.of_forall (norm_aesm_iter hm hF n))
      ((integrable_const (bd n)).mono' (norm_aesm_iter hm hF n x₀) (Filter.Eventually.of_forall fun o => h n o x₀ (Metric.mem_ball_self one_pos)))
      (norm_aesm_fderiv (G := fun y o => iteratedFDeriv ℝ n (fun z => F z o) y) (norm_aesm_iter hm hF n) hd x₀)
      (Filter.Eventually.of_forall fun o x hx => by
        have := h (n + 1) o x hx
        rwa [← norm_fderiv_iteratedFDeriv] at this) (integrable_const _)
      (Filter.Eventually.of_forall fun o x _ => (hd o x).hasFDerivAt)
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem hU e)).differentiableAt
  · intro x
    -- the sharp form, order by order
    obtain ⟨bd, h⟩ := dom x
    have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self one_pos
    have e := norm_iter_integral (μ := μ) hm hF Metric.isOpen_ball (bd := fun n _ => bd n) (fun n => integrable_const _)
      (fun n => Filter.Eventually.of_forall fun o => h n o)
    have hint : ∀ n, Integrable (fun o => iteratedFDeriv ℝ n (fun y => F y o) x) μ := fun n =>
      (integrable_const (bd n)).mono' (norm_aesm_iter hm hF n x) (Filter.Eventually.of_forall fun o => h n o x hx)
    refine le_trans (tsum_le_tsum fun n => ?_) (norm_sum_lintegral_le fun n o => norm_A p (fun x => F x o) n x)
    have h2 : norm_D p (fun x => ∫ o, F x o ∂μ) n x ≤ ∫⁻ o, norm_D p (fun x => F x o) n x ∂μ := by
      refine norm_D_le fun f hf => ?_
      have h3 : (∫ o, iteratedFDeriv ℝ n (fun y => F y o) x ∂μ) f = ∫ o, iteratedFDeriv ℝ n (fun y => F y o) x f ∂μ :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ f).integral_comp_comm (hint n)).symm
      rw [e n x hx, h3]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun o => norm_le_D p _ x f hf)
    rw [norm_A]
    exact (mul_le_mul_right h2 _).trans (lintegral_const_mul_le _ _)

/-- Cauchy's estimate, one variable. -/
theorem stH_cauchy1 (p : Seminorm ℝ E) {r : ℝ} (hr : 0 < r) {F : ℂ → E → ℂ} {R : E → ℝ} (hR : Continuous R)
    (h : ∀ z, ‖z‖ < r → ContDiff ℝ ∞ (F z) ∧ ∀ φ, norm_T p (F z) φ ≤ ENNReal.ofReal (R φ))
    (ha : ∀ φ, DifferentiableOn ℂ (fun z => F z φ) (Metric.ball 0 r)) :
    ContDiff ℝ ∞ (fun φ => deriv (fun z => F z φ) 0) ∧ ∀ φ, norm_T p (fun φ => deriv (fun z => F z φ) 0) φ ≤ ENNReal.ofReal (R φ * r⁻¹) := by
  have main : ∀ s, 0 < s → s < r → ContDiff ℝ ∞ (fun φ => deriv (fun z => F z φ) 0) ∧
      ∀ φ, norm_T p (fun φ => deriv (fun z => F z φ) 0) φ ≤ ENNReal.ofReal (R φ * s⁻¹) := fun s h0 hs => by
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
      exact (h _ (hz θ)).2 φ
    obtain ⟨u, v⟩ := stH_int (μ := μ) p (F := fun φ θ => w θ * F (circleMap 0 s θ) φ) (R := fun φ => (2 * Real.pi * s)⁻¹ * R φ) (fun φ => by
      refine (hwc.mul ?_).aestronglyMeasurable
      refine (ha φ).continuousOn.comp_continuous (continuous_circleMap 0 s) fun θ => ?_
      simpa using hz θ) (fun θ => contDiff_const.mul (h _ (hz θ)).1) (continuous_const.mul hR) b1
    rw [e]
    refine ⟨u, fun φ => (v φ).trans ((lintegral_mono fun θ => b1 θ φ).trans ?_)⟩
    rw [lintegral_const]
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [← ENNReal.ofReal_mul' (by positivity)]
    refine le_of_eq (congrArg _ ?_)
    field_simp
  refine ⟨(main (r / 2) (by linarith) (by linarith)).1, fun φ => ?_⟩
  have t : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal (R φ * s⁻¹)) (𝓝[<] r) (𝓝 (ENNReal.ofReal (R φ * r⁻¹))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact ((tendsto_const_nhds).mul (tendsto_inv₀ hr.ne')).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs using (main s hs.1 hs.2).2 φ

/-- The mixed derivative, one variable at a time. -/
theorem stH_mixed {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℂ} {U : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U) (h0 : (0 : Fin (n + 1) → ℂ) ∈ U)
    (hf : AnalyticOnNhd ℂ f U) : iteratedFDeriv ℂ (n + 1) f 0 (fun i => Pi.single i 1) =
      iteratedFDeriv ℂ n (fun z : Fin n → ℂ => fderiv ℂ f (Fin.snoc (α := fun _ => ℂ) z 0) (Pi.single (Fin.last n) 1)) 0 fun i => Pi.single i 1 := by
  let S : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.pi fun i => Fin.lastCases (motive := fun _ => (Fin n → ℂ) →L[ℂ] ℂ) 0 (fun i => ContinuousLinearMap.proj i) i
  have hS : ∀ z, S z = Fin.snoc (α := fun _ => ℂ) z 0 := fun z => by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [S]
    · simp [S]
  let ev : ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.last n) 1)
  have hd : AnalyticOnNhd ℂ (fun z => fderiv ℂ f z) U := hf.fderiv
  have e1 : iteratedFDeriv ℂ (n + 1) f 0 (fun i => Pi.single i 1) = iteratedFDeriv ℂ n (fun z => fderiv ℂ f z) 0 (fun i : Fin n => Pi.single i.castSucc 1)
      (Pi.single (Fin.last n) 1) := iteratedFDeriv_succ_apply_right (𝕜 := ℂ) (f := f) (x := 0) (fun i => Pi.single i 1)
  have hU' : IsOpen (S ⁻¹' U) := hU.preimage S.continuous
  have h0' : (0 : Fin n → ℂ) ∈ S ⁻¹' U := by simpa using h0
  have hc : ContDiffOn ℂ n (fun z => fderiv ℂ f z) U := fun z hz => ((hd z hz).contDiffAt).contDiffWithinAt
  have e2 : iteratedFDeriv ℂ n (fun z : Fin n → ℂ => fderiv ℂ f (Fin.snoc (α := fun _ => ℂ) z 0) (Pi.single (Fin.last n) 1)) 0 =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℂ n (fun z : Fin n → ℂ => fderiv ℂ f (S z)) 0) := by
    simp only [← hS]
    refine ContinuousLinearMap.iteratedFDeriv_comp_left ev (f := fun z : Fin n → ℂ => fderiv ℂ f (S z)) (n := n) ?_ le_rfl
    refine ContDiffAt.comp (0 : Fin n → ℂ) ?_ S.contDiff.contDiffAt
    exact (hd _ h0').contDiffAt
  have e3 := S.iteratedFDerivWithin_comp_right (f := fun z => fderiv ℂ f z) hc hU.uniqueDiffOn hU'.uniqueDiffOn (x := 0) h0' (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hU' h0', iteratedFDerivWithin_of_isOpen _ hU (by simpa using h0)] at e3
  rw [e1, e2, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  change _ = ev (iteratedFDeriv ℂ n ((fun z => fderiv ℂ f z) ∘ S) 0 _)
  rw [e3, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  simp only [ev, ContinuousLinearMap.apply_apply]
  congr 2
  funext i
  rw [hS]
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [Fin.init, Pi.single_apply, Fin.ext_iff]
    omega
  · simp [Fin.init, Pi.single_apply, Fin.ext_iff]

/-- **Cauchy's estimate in the Taylor norm.** -/
theorem stH_cauchy (p : Seminorm ℝ E) : ∀ (n : ℕ) (r : Fin n → ℝ) (F : (Fin n → ℂ) → E → ℂ) (R : E → ℝ), (∀ i, 0 < r i) → Continuous R →
    (∀ z, (∀ i, ‖z i‖ < r i) → ContDiff ℝ ∞ (F z) ∧ ∀ φ, norm_T p (F z) φ ≤ ENNReal.ofReal (R φ)) →
    (∀ φ, AnalyticOnNhd ℂ (fun z => F z φ) {z | ∀ i, ‖z i‖ < r i}) →
    ContDiff ℝ ∞ (fun φ => iteratedFDeriv ℂ n (fun z => F z φ) 0 fun i => Pi.single i 1) ∧ ∀ φ,
    norm_T p (fun φ => iteratedFDeriv ℂ n (fun z => F z φ) 0 fun i => Pi.single i 1) φ ≤ ENNReal.ofReal (R φ * ∏ i, (r i)⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro r F R hr hR h ha
    simp only [iteratedFDeriv_zero_apply, univ_eq_empty, prod_empty, mul_one]
    exact h 0 fun i => i.elim0
  | succ n ih =>
    intro r F R hr hR h ha
    set U : Set (Fin (n + 1) → ℂ) := {z | ∀ i, ‖z i‖ < r i} with hUd
    have hU : IsOpen U := by
      rw [hUd, Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    have h0 : (0 : Fin (n + 1) → ℂ) ∈ U := fun i => by simpa using hr i
    have ms : ∀ (z : Fin n → ℂ) (t : ℂ), (∀ i, ‖z i‖ < r i.castSucc) → ‖t‖ < r (Fin.last n) → Fin.snoc (α := fun _ => ℂ) z t ∈ U := fun z t hz ht i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using ht
      · simpa using hz i
    let G : (Fin n → ℂ) → E → ℂ := fun z φ => fderiv ℂ (fun z => F z φ) (Fin.snoc (α := fun _ => ℂ) z 0) (Pi.single (Fin.last n) 1)
    have hA : ∀ (z : Fin n → ℂ) (t : ℂ), HasDerivAt (fun t : ℂ => (Fin.snoc (α := fun _ => ℂ) z t : Fin (n + 1) → ℂ)) (Pi.single (Fin.last n) 1) t := fun z t => by
      refine hasDerivAt_pi.2 fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hasDerivAt_id' t
      · have : (Pi.single (Fin.last n) (1:ℂ) : Fin (n + 1) → ℂ) i.castSucc = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
        rw [this]; simpa using hasDerivAt_const t (z i)
    have hG : ∀ z φ, (∀ i, ‖z i‖ < r i.castSucc) → G z φ = deriv (fun t => F (Fin.snoc (α := fun _ => ℂ) z t) φ) 0 := fun z φ hz => by
      have h1 := ((ha φ) _ (ms z 0 hz (by simpa using hr _))).differentiableAt.hasFDerivAt
      exact (h1.comp_hasDerivAt (0:ℂ) (hA z 0)).deriv.symm
    have step : ∀ z, (∀ i, ‖z i‖ < r i.castSucc) → ContDiff ℝ ∞ (G z) ∧ ∀ φ, norm_T p (G z) φ ≤ ENNReal.ofReal (R φ * (r (Fin.last n))⁻¹) := fun z hz => by
      rw [show G z = fun φ => deriv (fun t => F (Fin.snoc (α := fun _ => ℂ) z t) φ) 0 from funext fun φ => hG z φ hz]
      refine stH_cauchy1 p (hr _) hR (fun t ht => h _ (ms z t hz ht)) fun φ t ht => ?_
      have h1 := ((ha φ) _ (ms z t hz (by simpa using ht))).differentiableAt.hasFDerivAt
      exact (h1.comp_hasDerivAt t (hA z t)).differentiableAt.differentiableWithinAt
    have an : ∀ φ, AnalyticOnNhd ℂ (fun z => G z φ) {z | ∀ i, ‖z i‖ < r (Fin.castSucc i)} := fun φ z hz => by
      have h1 := (ha φ).fderiv _ (ms z 0 hz (by simpa using hr _))
      have h2 : AnalyticAt ℂ (fun z : Fin n → ℂ => (Fin.snoc (α := fun _ => ℂ) z 0 : Fin (n + 1) → ℂ)) z := by
        refine AnalyticAt.pi fun i => ?_
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using analyticAt_const
        · simp only [Fin.snoc_castSucc]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℂ)).analyticAt _).comp (AnalyticAt.comp (g := fderiv ℂ fun z => F z φ) h1 h2)
    have e : (fun φ => iteratedFDeriv ℂ (n + 1) (fun z => F z φ) 0 fun i => Pi.single i 1) =
        fun φ => iteratedFDeriv ℂ n (fun z => G z φ) 0 fun i => Pi.single i 1 := funext fun φ => stH_mixed hU h0 (ha φ)
    obtain ⟨u, v⟩ := ih (fun i => r i.castSucc) G _ (fun i => hr _) (hR.mul_const _) step an
    rw [e]
    refine ⟨u, fun φ => (v φ).trans_eq (congrArg _ ?_)⟩
    rw [Fin.prod_univ_castSucc]; ring
end gen

/-- 8c. -/
theorem st_8c : Spec8c := fun E _ n r p F R hr _ hR h ha => stH_cauchy p n r F R hr hR h ha
end Rg
