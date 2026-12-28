import FixedCoupling.RgLnG7
/-!
Package S4a, **Application** of Lemmas 8, 9 of `laststep.md`: Taylor coefficients in one complex parameter as bounded operators on `C(K × disc, ℂ)`.
-/
open Finset Filter Topology MeasureTheory
open scoped ContDiff Nat Real
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {ρ : ℝ}

/-- Functions analytic in the last variable. -/
def ln_An (K : Type*) [TopologicalSpace K] [CompactSpace K] {ρ : ℝ} (hρ : 0 ≤ ρ) : Submodule ℝ C(K × ln_Dc ρ, ℂ) where
  carrier := {f | ∀ k, DifferentiableOn ℂ (fun ζ => f (k, ln_in ρ hρ ζ)) (Metric.ball 0 ρ)}
  zero_mem' := fun _ => differentiableOn_const _
  add_mem' := fun {f g} hf hg k => (hf k).add (hg k)
  smul_mem' := fun c f hf k => (hf k).const_smul c

lemma ln_An_closed (hρ : 0 ≤ ρ) : IsClosed (ln_An K hρ : Set C(K × ln_Dc ρ, ℂ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  have h1 := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  intro k
  have h2 : TendstoUniformlyOn (fun n ζ => u n (k, ln_in ρ hρ ζ)) (fun ζ => f (k, ln_in ρ hρ ζ)) atTop (Metric.ball 0 ρ) :=
    (h1.comp fun ζ => (k, ln_in ρ hρ ζ)).tendstoUniformlyOn
  exact h2.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => hu n k) Metric.isOpen_ball

/-- A point of the circle of radius `ρ`. -/
noncomputable def ln_ci (hρ : 0 ≤ ρ) (θ : ℝ) : ln_Dc ρ := ⟨circleMap 0 ρ θ, circleMap_mem_closedBall 0 hρ θ⟩

lemma ln_ci_cont (hρ : 0 ≤ ρ) : Continuous (ln_ci hρ) := (continuous_circleMap 0 ρ).subtype_mk _

/-- The integrand of Cauchy's formula. -/
noncomputable def ln_sl (hρ : 0 ≤ ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) (θ : ℝ) : C(K, ℂ) :=
  ⟨fun k => (circleMap 0 ρ θ)⁻¹ ^ i * f (k, ln_ci hρ θ), by fun_prop⟩

lemma ln_sl_cont (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) : Continuous (ln_sl hρ.le i f) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun θ => (circleMap 0 ρ θ)⁻¹ := (continuous_circleMap 0 ρ).inv₀ fun θ => circleMap_ne_center hρ.ne'
  have h2 := ln_ci_cont hρ.le
  change Continuous fun x : ℝ × K => (circleMap 0 ρ x.1)⁻¹ ^ i * f (x.2, ln_ci hρ.le x.1)
  exact ((h1.comp continuous_fst).pow i).mul (f.continuous.comp (continuous_snd.prodMk (h2.comp continuous_fst)))

lemma ln_sl_norm (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) (θ : ℝ) : ‖ln_sl hρ.le i f θ‖ ≤ ρ⁻¹ ^ i * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
  change ‖(circleMap 0 ρ θ)⁻¹ ^ i * f (k, ln_ci hρ.le θ)‖ ≤ _
  rw [norm_mul, norm_pow, norm_inv, norm_circleMap_zero, abs_of_pos hρ]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

/-- The coefficient of order `i` in the last variable. -/
noncomputable def ln_co (K : Type*) [TopologicalSpace K] [CompactSpace K] (hρ : 0 < ρ) (i : ℕ) : C(K × ln_Dc ρ, ℂ) →L[ℝ] C(K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (2 * π)⁻¹ • ∫ θ in (0:ℝ)..2 * π, ln_sl hρ.le i f θ
      map_add' := fun f g => by
        rw [← smul_add, ← intervalIntegral.integral_add ((ln_sl_cont hρ i f).intervalIntegrable _ _) ((ln_sl_cont hρ i g).intervalIntegrable _ _)]
        congr 2; funext θ; ext k; exact mul_add _ _ _
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_comm c, ← intervalIntegral.integral_smul c]
        congr 2; funext θ; ext k; exact mul_smul_comm c _ _ } (ρ⁻¹ ^ i) fun f => by
    change ‖(2 * π)⁻¹ • ∫ θ in (0:ℝ)..2 * π, ln_sl hρ.le i f θ‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg Real.two_pi_pos.le, inv_mul_le_iff₀ Real.two_pi_pos]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ln_sl_norm hρ i f θ).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm]

lemma ln_co_def (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) : ln_co K hρ i f = (2 * π)⁻¹ • ∫ θ in (0:ℝ)..2 * π, ln_sl hρ.le i f θ := rfl

/-- **Cauchy's bound.** -/
lemma ln_co_le (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) : ‖ln_co K hρ i f‖ ≤ ρ⁻¹ ^ i * ‖f‖ :=
  ((ln_co K hρ i).le_opNorm f).trans (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))

/-- The coefficients stay in every closed subspace that contains the slices. -/
lemma ln_co_mem (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) (S : Submodule ℝ C(K, ℂ)) (hS : IsClosed (S : Set C(K, ℂ)))
    (h : ∀ θ, ln_sl hρ.le i f θ ∈ S) : ln_co K hρ i f ∈ S := by
  have h1 := Convex.set_average_mem (μ := volume) (t := Set.Ioc (0:ℝ) (2 * π)) (S.convex) hS (by simp [Real.pi_pos]) measure_Ioc_lt_top.ne
    (ae_of_all _ h) ((ln_sl_cont hρ i f).integrableOn_Ioc)
  rw [setAverage_eq, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at h1
  exact h1

lemma ln_co_apply (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) (k : K) :
    ln_co K hρ i f k = (2 * π)⁻¹ • ∫ θ in (0:ℝ)..2 * π, (circleMap 0 ρ θ)⁻¹ ^ i * f (k, ln_ci hρ.le θ) := by
  rw [ln_co_def, ContinuousMap.smul_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le, ContinuousMap.integral_apply (ln_sl_cont hρ i f).integrableOn_Ioc,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

lemma ln_An_dc (hρ : 0 < ρ) {f : C(K × ln_Dc ρ, ℂ)} (hf : f ∈ ln_An K hρ.le) (k : K) :
    DiffContOnCl ℂ (fun ζ => f (k, ln_in ρ hρ.le ζ)) (Metric.ball 0 ρ) := by
  refine ⟨hf k, ?_⟩
  rw [closure_ball _ hρ.ne', continuousOn_iff_continuous_domRestrict]
  have : (Metric.closedBall (0:ℂ) ρ).domRestrict (fun ζ => f (k, ln_in ρ hρ.le ζ)) = fun z : ln_Dc ρ => f (k, z) := by
    funext z; exact congrArg (fun y => f (k, y)) (ln_in_self hρ.le z)
  rw [this]; fun_prop

lemma ln_co_cauchy (hρ : 0 < ρ) (i : ℕ) (f : C(K × ln_Dc ρ, ℂ)) (k : K) :
    cauchyPowerSeries (fun ζ => f (k, ln_in ρ hρ.le ζ)) 0 ρ i (fun _ => 1) = ln_co K hρ i f k := by
  rw [cauchyPowerSeries_apply, ln_co_apply, circleIntegral, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
  have h2 : ln_in ρ hρ.le (circleMap 0 ρ θ) = ln_ci hρ.le θ := ln_in_self hρ.le (ln_ci hρ.le θ)
  simp only [deriv_circleMap, sub_zero, smul_eq_mul, h2, one_div, Complex.real_smul]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The coefficients are the Taylor coefficients. -/
theorem ln_co_deriv (hρ : 0 < ρ) (i : ℕ) {f : C(K × ln_Dc ρ, ℂ)} (hf : f ∈ ln_An K hρ.le) (k : K) :
    ln_co K hρ i f k = (i ! : ℂ)⁻¹ * iteratedDeriv i (fun ζ => f (k, ln_in ρ hρ.le ζ)) 0 := by
  have h1 := (ln_An_dc hρ hf k)
  lift ρ to NNReal using hρ.le
  have h2 := (h1.hasFPowerSeriesOnBall (by exact_mod_cast hρ)).factorial_smul 1 i
  rw [ln_co_cauchy hρ i f k] at h2
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h2, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast i.factorial_ne_zero), one_mul]

/-- The Taylor series. -/
theorem ln_co_sum (hρ : 0 < ρ) {f : C(K × ln_Dc ρ, ℂ)} (hf : f ∈ ln_An K hρ.le) (k : K) {ζ : ℂ} (hζ : ‖ζ‖ < ρ) :
    HasSum (fun i => ζ ^ i * ln_co K hρ i f k) (f (k, ln_in ρ hρ.le ζ)) := by
  have h1 := (ln_An_dc hρ hf k)
  lift ρ to NNReal using hρ.le
  have h2 := (h1.hasFPowerSeriesOnBall (by exact_mod_cast hρ)).hasSum (y := ζ) (by
    rw [Metric.eball_coe]; simpa using hζ)
  rw [zero_add] at h2
  refine h2.congr_fun fun i => ?_
  rw [← ln_co_cauchy hρ i f k]
  have := (cauchyPowerSeries (fun ζ => f (k, ln_in ρ hρ.le ζ)) 0 ρ i).map_smul_univ (fun _ => ζ) (fun _ => 1)
  simp only [smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin] at this
  exact this.symm

/-- **The remainder** after `n` terms, at the point `1`. -/
theorem ln_co_rem (hρ : 1 < ρ) (h0 : 0 < ρ) {f : C(K × ln_Dc ρ, ℂ)} (hf : f ∈ ln_An K h0.le) (k : K) (n : ℕ) :
    ‖f (k, ⟨1, by simpa using hρ.le⟩) - ∑ i ∈ range n, ln_co K h0 i f k‖ ≤ ρ⁻¹ ^ n / (1 - ρ⁻¹) * ‖f‖ := by
  have h1 := ln_co_sum h0 hf k (ζ := 1) (by simpa using hρ)
  have h2 : ln_in ρ h0.le 1 = ⟨1, by simpa using hρ.le⟩ := ln_in_self h0.le ⟨1, by simpa using hρ.le⟩
  simp only [one_pow, one_mul, h2] at h1
  have h3 := (hasSum_nat_add_iff' n).2 h1
  have hr : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hr0 : 0 ≤ ρ⁻¹ := by positivity
  have h4 : HasSum (fun i => ρ⁻¹ ^ (i + n) * ‖f‖) (ρ⁻¹ ^ n / (1 - ρ⁻¹) * ‖f‖) := by
    have := ((hasSum_geometric_of_lt_one hr0 hr).mul_right (ρ⁻¹ ^ n)).mul_right ‖f‖
    simpa [pow_add, div_eq_mul_inv, mul_comm, mul_left_comm] using this
  rw [← h3.tsum_eq]
  exact tsum_of_norm_bounded h4 fun i => ((ln_co K h0 (i + n) f).norm_coe_le_norm k).trans (ln_co_le h0 _ f)
end Rg
