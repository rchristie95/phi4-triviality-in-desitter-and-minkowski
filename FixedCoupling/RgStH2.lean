import FixedCoupling.RgStH1b
/-!
# Package 8, file 2: analytic functions of several complex variables
* `stH_osgood`: continuous and differentiable in each variable implies analytic (not in Mathlib).
* `stH_int_an`: a dominated integral of analytic functions is analytic.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology Real
namespace Rg

/-- Cauchy's formula on a polydisc. -/
theorem stH_torus : ∀ (n : ℕ) (c : Fin n → ℂ) (r : ℝ), 0 < r → ∀ f : (Fin n → ℂ) → ℂ, ContinuousOn f (Metric.closedBall c r) →
    (∀ z ∈ Metric.closedBall c r, ∀ i, z i ∈ Metric.ball (c i) r → DifferentiableAt ℂ (fun t => f (Function.update z i t)) (z i)) →
    ∀ w ∈ Metric.ball c r, (∯ z in T(c, fun _ => r), (∏ i, (z i - w i)⁻¹) * f z) = (2 * π * Complex.I) ^ n * f w := by
  intro n
  induction n with
  | zero =>
    intro c r hr f _ _ w _
    rw [torusIntegral_dim0]; simp [Subsingleton.elim c w]
  | succ n ih =>
    intro c r hr f hc hd w hw
    have hw' : ∀ i, w i ∈ Metric.ball (c i) r := fun i => by
      rw [mem_ball_iff_norm] at hw ⊢; exact (norm_le_pi_norm (w - c) i).trans_lt hw
    have mem : ∀ z : Fin (n + 1) → ℂ, z ∈ Metric.closedBall c r ↔ ∀ i, z i ∈ Metric.closedBall (c i) r := fun z => by
      simp only [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    have hti : TorusIntegrable (fun z => (∏ i, (z i - w i)⁻¹) * f z) c fun _ => r := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      have tc : Continuous (torusMap c fun _ => r) := by unfold torusMap; fun_prop
      have ts : ∀ θ i, torusMap c (fun _ => r) θ i ∈ Metric.sphere (c i) r := fun θ i => by
        simp [torusMap, Complex.norm_exp, abs_of_pos hr]
      refine Continuous.continuousOn (Continuous.mul (continuous_finsetProd _ fun i _ => Continuous.inv₀ (by fun_prop) fun θ h => ?_) ?_)
      · have h1 := ts θ i; have h2 := hw' i
        rw [sub_eq_zero.1 h, Metric.mem_sphere] at h1; rw [Metric.mem_ball] at h2; linarith
      · exact hc.comp_continuous tc fun θ => (mem _).2 fun i => Metric.sphere_subset_closedBall (ts θ i)
    rw [torusIntegral_succ hti]
    have e1 : ∀ x ∈ Metric.sphere (c 0) r, (∯ y in T(c ∘ Fin.succ, (fun _ => r) ∘ Fin.succ),
        (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i)⁻¹) * f (Fin.cons x y)) =
        (x - w 0)⁻¹ * ((2 * π * Complex.I) ^ n * f (Fin.cons x (Fin.tail w))) := fun x hx => by
      have hm : ∀ y ∈ Metric.closedBall (c ∘ Fin.succ) r, (Fin.cons x y : Fin (n + 1) → ℂ) ∈ Metric.closedBall c r := fun y hy => by
        rw [mem]; refine Fin.cases ?_ fun i => ?_
        · exact Metric.sphere_subset_closedBall hx
        · simp only [Metric.mem_closedBall, dist_pi_le_iff hr.le] at hy ⊢; exact hy i
      have := ih (c ∘ Fin.succ) r hr (fun y => f (Fin.cons x y)) (hc.comp (by fun_prop) hm) (fun y hy i hi => by
        have := hd _ (hm y hy) i.succ (by simpa using hi)
        simpa only [← Fin.cons_update, Fin.cons_succ] using this) (Fin.tail w) (by
          rw [mem_ball_iff_norm, pi_norm_lt_iff hr]; intro i
          have := hw' i.succ; rw [mem_ball_iff_norm] at this; exact this)
      rw [← this, ← torusIntegral_const_mul]
      congr 1; funext y
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
    rw [circleIntegral.integral_congr hr.le e1]
    have hm0 : ∀ x ∈ Metric.closedBall (c 0) r, (Fin.cons x (Fin.tail w) : Fin (n + 1) → ℂ) ∈ Metric.closedBall c r := fun x hx => by
      rw [mem]; refine Fin.cases hx fun i => ?_
      simpa [Fin.tail] using Metric.ball_subset_closedBall (hw' i.succ)
    have h2 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (f := fun x => (2 * π * Complex.I) ^ n * f (Fin.cons x (Fin.tail w)))
      Set.countable_empty (hw' 0) (continuousOn_const.mul (hc.comp (by fun_prop) hm0)) (fun x hx => by
        have := hd _ (hm0 x (Metric.ball_subset_closedBall hx.1)) 0 (by simpa using hx.1)
        simp only [Fin.update_cons_zero, Fin.cons_zero] at this
        exact this.const_mul _)
    simp only [smul_eq_mul, Fin.cons_self_tail] at h2
    rw [h2]; ring

/-- **Osgood's lemma.** -/
theorem stH_osgood {n : ℕ} {f : (Fin n → ℂ) → ℂ} {O : Set (Fin n → ℂ)} (hO : IsOpen O) (hc : ContinuousOn f O)
    (hd : ∀ z ∈ O, ∀ i, DifferentiableAt ℂ (fun t => f (Function.update z i t)) (z i)) : AnalyticOnNhd ℂ f O := by
  intro c hcO
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hO c hcO
  let r := ρ / 2
  have hr : 0 < r := by positivity
  have hsub : Metric.closedBall c r ⊆ O := (Metric.closedBall_subset_ball (by simp only [r]; linarith)).trans hb
  have key := stH_torus n c r hr f (hc.mono hsub) fun z hz i _ => hd z (hsub hz) i
  let K := Set.Icc (0 : Fin n → ℝ) fun _ => 2 * π
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  let ν : Measure K := Measure.comap Subtype.val (volume : Measure (Fin n → ℝ))
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ]
    exact (measure_mono (by rintro _ ⟨x, -, rfl⟩; exact x.2)).trans_lt (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => 2 * π)).measure_lt_top⟩
  have hint : ∀ g : C(K, ℂ), Integrable g ν := fun g =>
    (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm x)
  let Λ : C(K, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g x ∂ν
      map_add' := fun g h => integral_add (hint g) (hint h)
      map_smul' := fun a g => integral_const_mul a g } (ν.real Set.univ) fun g => by
        rw [mul_comm]; exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm x)
  have hΛ : ∀ g, Λ g = ∫ x, g x ∂ν := fun g => rfl
  have tc : Continuous (torusMap c fun _ => r) := by unfold torusMap; fun_prop
  have ts : ∀ θ i, torusMap c (fun _ => r) θ i ∈ Metric.sphere (c i) r := fun θ i => by
    simp [torusMap, Complex.norm_exp, abs_of_pos hr]
  let Z : Fin n → C(K, ℂ) := fun i => ⟨fun θ => torusMap c (fun _ => r) θ i, by fun_prop⟩
  let g₀ : C(K, ℂ) := ⟨fun θ => (∏ i, (r : ℂ) * Complex.exp (θ.1 i * Complex.I) * Complex.I) * f (torusMap c (fun _ => r) θ), by
    have q : ∀ i, Continuous fun θ : K => (θ : Fin n → ℝ) i := fun i => (continuous_apply i).comp continuous_subtypeVal
    refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) ((hc.mono hsub).comp_continuous (tc.comp continuous_subtypeVal) fun θ => ?_)
    · exact (continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (q i)).mul continuous_const))).mul continuous_const
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]; exact fun i => (ts θ i).le⟩
  let a : Fin n → (Fin n → ℂ) → C(K, ℂ) := fun i w => Z i - w i • 1
  have hu : ∀ i, ∀ w ∈ Metric.ball c r, ∃ u : (C(K, ℂ))ˣ, (u : C(K, ℂ)) = a i w ∧ ∀ θ, (↑u⁻¹ : C(K, ℂ)) θ = (torusMap c (fun _ => r) θ i - w i)⁻¹ := fun i w hw => by
    have hne : ∀ θ : K, a i w θ ≠ 0 := fun θ h => by
      have h1 := ts θ i
      have h2 : w i ∈ Metric.ball (c i) r := by rw [mem_ball_iff_norm] at hw ⊢; exact (norm_le_pi_norm (w - c) i).trans_lt hw
      have h3 : torusMap c (fun _ => r) θ i - w i = 0 := by simpa [a, Z] using h
      rw [sub_eq_zero.1 h3, Metric.mem_sphere] at h1; rw [Metric.mem_ball] at h2; linarith
    let b : C(K, ℂ) := ⟨fun θ => (a i w θ)⁻¹, (a i w).continuous.inv₀ hne⟩
    have h1 : a i w * b = 1 := by ext θ; simp [b, hne θ]
    exact ⟨⟨a i w, b, h1, by rw [mul_comm]; exact h1⟩, rfl, fun θ => by simp [b, a, Z]⟩
  have h1 : (fun w => (2 * π * Complex.I)⁻¹ ^ n * Λ (g₀ * ∏ i, Ring.inverse (a i w))) =ᶠ[𝓝 c] f := by
    filter_upwards [Metric.ball_mem_nhds c hr] with w hw
    have hne : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, Real.pi_ne_zero]
    have : Λ (g₀ * ∏ i, Ring.inverse (a i w)) = (2 * π * Complex.I) ^ n * f w := by
      rw [← key w hw, torusIntegral, hΛ]
      refine Eq.trans ?_ (integral_subtype_comap (μ := volume) (s := K) measurableSet_Icc (fun θ => (∏ i, (r : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I) * ((∏ i, (torusMap c (fun _ => r) θ i - w i)⁻¹) * f (torusMap c (fun _ => r) θ))))
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      have e : ∀ i, (Ring.inverse (a i w)) θ = (torusMap c (fun _ => r) θ i - w i)⁻¹ := fun i => by
        obtain ⟨u, h1, h2⟩ := hu i w hw
        rw [← h1, Ring.inverse_unit]; exact h2 θ
      simp only [mul_apply, FunLike.coe_prod, Finset.prod_apply, e, g₀, ContinuousMap.coe_mk]; ring
    rw [this, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hne)]
  refine AnalyticAt.congr ?_ h1
  refine analyticAt_const.mul ((Λ.analyticAt _).comp (analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)))
  obtain ⟨u, h2, -⟩ := hu i c (Metric.mem_ball_self hr)
  have h3 : AnalyticAt ℂ (a i) c := analyticAt_const.sub
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt c).smul analyticAt_const)
  have h4 : AnalyticAt ℂ (Ring.inverse : C(K, ℂ) → C(K, ℂ)) (a i c) := by rw [← h2]; exact analyticAt_inverse u
  exact h4.comp h3

/-- **A dominated integral of analytic functions is analytic.** -/
theorem stH_int_an {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : (Fin n → ℂ) → Ω → ℂ} {O : Set (Fin n → ℂ)} (hO : IsOpen O)
    (hm : ∀ z ∈ O, AEStronglyMeasurable (F z) μ) (ha : ∀ o, AnalyticOnNhd ℂ (fun z => F z o) O) {g : Ω → ℝ} (hg : Integrable g μ)
    (hb : ∀ z ∈ O, ∀ o, ‖F z o‖ ≤ g o) : AnalyticOnNhd ℂ (fun z => ∫ o, F z o ∂μ) O := by
  refine stH_osgood hO (continuousOn_of_dominated hm (fun z hz => Filter.Eventually.of_forall (hb z hz)) hg
    (Filter.Eventually.of_forall fun o => (ha o).continuousOn)) fun z hz i => ?_
  have hu : Continuous (fun t : ℂ => Function.update z i t) := by fun_prop
  have hz' : Function.update z i (z i) ∈ O := by simpa using hz
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hu) (z i) hz'
  have hbl : ∀ t ∈ Metric.ball (z i) ρ, Function.update z i t ∈ O := fun t ht => hball ht
  have hdiff : ∀ o, ∀ t ∈ Metric.ball (z i) ρ, DifferentiableAt ℂ (fun t => F (Function.update z i t) o) t := fun o t ht => by
    have h1 := (ha o _ (hbl t ht)).differentiableAt
    exact DifferentiableAt.comp (g := fun z => F z o) t h1 (hasDerivAt_update z i t).differentiableAt
  have hball' : ∀ t ∈ Metric.ball (z i) (ρ / 2), Metric.closedBall t (ρ / 4) ⊆ Metric.ball (z i) ρ := fun t ht =>
    fun s hs => by
      rw [Metric.mem_ball] at ht ⊢; rw [Metric.mem_closedBall] at hs
      linarith [dist_triangle s t (z i)]
  have hbd : ∀ o, ∀ t ∈ Metric.ball (z i) (ρ / 2), ‖deriv (fun t => F (Function.update z i t) o) t‖ ≤ g o / (ρ / 4) := fun o t ht => by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun s hs => hb _ (hbl s (hball' t ht (Metric.sphere_subset_closedBall hs))) o
    refine DifferentiableOn.diffContOnCl fun s hs => ?_
    exact (hdiff o s (hball' t ht (Metric.closure_ball_subset_closedBall hs))).differentiableWithinAt
  have hsm : ∀ t ∈ Metric.ball (z i) (ρ / 2), t ∈ Metric.ball (z i) ρ := fun t ht => Metric.ball_subset_ball (by linarith) ht
  have hself : z i ∈ Metric.ball (z i) (ρ / 2) := Metric.mem_ball_self (by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t o => F (Function.update z i t) o)
    (F' := fun t o => deriv (fun t => F (Function.update z i t) o) t) (bound := fun o => g o / (ρ / 4)) (Metric.ball_mem_nhds (z i) (half_pos hρ))
    ?_ ?_ ?_ (Filter.Eventually.of_forall hbd) (hg.div_const _) (Filter.Eventually.of_forall fun o t ht => (hdiff o t (hsm t ht)).hasDerivAt)).2.differentiableAt
  · filter_upwards [Metric.ball_mem_nhds (z i) hρ] with t ht using hm _ (hbl t ht)
  · exact hg.mono' (hm _ (hbl _ (hsm _ hself))) (Filter.Eventually.of_forall fun o => hb _ (hbl _ (hsm _ hself)) o)
  · have hk : ∀ k : ℕ, z i + (((ρ / 2) * ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) ∈ Metric.ball (z i) ρ := fun k => by
      refine hsm _ ?_
      have h2 : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      have h3 : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun (k : ℕ) o => (((ρ / 2) * ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)⁻¹ • (F (Function.update z i (z i + ((ρ / 2) * ((k : ℝ) + 2)⁻¹ : ℝ))) o - F (Function.update z i (z i)) o))
      (fun k => by
        refine AEStronglyMeasurable.fun_const_smul ((hm _ (hbl _ (hk k))).sub (hm _ (hbl _ (hsm _ hself)))) _) (Filter.Eventually.of_forall fun o => ?_)
    · have h5 := (hdiff o (z i) (hsm _ hself)).hasDerivAt.tendsto_slope_zero
      have h6 : Filter.Tendsto (fun k : ℕ => (((ρ / 2) * ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)) Filter.atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
        · have h7 : Filter.Tendsto (fun k : ℕ => (ρ / 2) * ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 ((ρ / 2) * 0)) :=
            (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul _
          rw [mul_zero] at h7
          have h8 := (Complex.continuous_ofReal.tendsto 0).comp h7
          rw [Complex.ofReal_zero] at h8; exact h8
        · have : (0:ℝ) < (ρ / 2) * ((k : ℝ) + 2)⁻¹ := by positivity
          exact Complex.ofReal_ne_zero.2 this.ne'
      exact h5.comp h6
end Rg
