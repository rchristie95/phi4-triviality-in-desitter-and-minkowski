import FixedCoupling.RgStE2
/-!
# Package 5, file 4: 5c
* `stE_smooth`: an integral with an integrable majorant `B(φ) W(o)` in ONE Taylor norm is smooth, and every weaker definite norm goes under the integral.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}

theorem stE_smooth (p : Seminorm ℝ E) (hp : Continuous p) {F : E → Ω → ℂ} (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    (hF : ∀ o, ContDiff ℝ ∞ fun x => F x o) {W : Ω → ℝ} (hW : Integrable W μ) (hW0 : ∀ o, 0 ≤ W o) {B : E → ℝ} (hB : Continuous B)
    (hb : ∀ o x, norm_T p (fun y => F y o) x ≤ ENNReal.ofReal (B x * W o)) :
    (∀ x, Integrable (F x) μ) ∧ ContDiff ℝ ∞ (fun x => ∫ o, F x o ∂μ) ∧
    ∀ p' : Seminorm ℝ E, Continuous p' → (∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p' x) → (∀ (G : E → ℂ) x, norm_T p' G x ≤ norm_T p G x) →
      ∀ φ, norm_T p' (fun x => ∫ o, F x o ∂μ) φ ≤ ∫⁻ o, norm_T p' (fun x => F x o) φ ∂μ := by
  obtain ⟨C, hC, hpC⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  have hK : ∀ (φ : E) (ρ : ℝ), ∃ K : ℝ, ∀ x ∈ Metric.closedBall φ ρ, B x ≤ K := fun φ ρ => by
    obtain ⟨K, hK⟩ := (isCompact_closedBall φ ρ).exists_bound_of_continuousOn hB.continuousOn
    exact ⟨K, fun x hx => (Real.le_norm_self _).trans (hK x hx)⟩
  refine ⟨fun x => ?_, ?_, fun p' hp' ⟨C', hC'⟩ hle φ => ?_⟩
  · refine (hW.const_mul |B x|).mono' (hm x) (Filter.Eventually.of_forall fun o => ?_)
    have h1 := (norm_enorm_le_T p (fun y => F y o) x).trans (hb o x)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff'] at h1
    rcases h1 with h1 | h1
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hW0 o))
    · exact h1.trans (mul_nonneg (abs_nonneg _) (hW0 o))
  · refine contDiff_of_differentiable_iteratedFDeriv fun n _ φ => ?_
    obtain ⟨K, hK⟩ := hK φ 1
    set bd : ℕ → Ω → ℝ := fun n o => C ^ n * ((n.factorial : ℝ) * ‖K * W o‖) with hbd
    have hbi : ∀ n, Integrable (bd n) μ := fun n => (((hW.const_mul K).norm.const_mul _).const_mul _)
    have hbb : ∀ n, ∀ o, ∀ x ∈ Metric.ball φ 1, ‖iteratedFDeriv ℝ n (fun y => F y o) x‖ ≤ bd n o := fun n o x hx => by
      have h1 := (hb o x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK x (Metric.ball_subset_closedBall hx)) (hW0 o)))
      refine (norm_op_le_T p hC.le hpC _ n x (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).trans ?_
      simp only [hbd]
      gcongr
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (h1.trans (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)))
    have hU : Metric.ball φ 1 ∈ 𝓝 φ := Metric.ball_mem_nhds φ one_pos
    have h2 := norm_iter_integral hm hF Metric.isOpen_ball hbi (fun n => Filter.Eventually.of_forall (hbb n)) n
    have hd : ∀ o, Differentiable ℝ (iteratedFDeriv ℝ n fun z => F z o) := fun o =>
      (hF o).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
    have ha := norm_aesm_iter hm hF n
    have h3 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (F := fun y o => iteratedFDeriv ℝ n (fun z => F z o) y)
      (F' := fun y o => fderiv ℝ (iteratedFDeriv ℝ n fun z => F z o) y) (bound := bd (n + 1)) (x₀ := φ) hU
      (Filter.Eventually.of_forall ha)
      ((hbi n).mono' (ha φ) (Filter.Eventually.of_forall fun o => hbb n o φ (Metric.mem_ball_self one_pos)))
      (norm_aesm_fderiv (G := fun y o => iteratedFDeriv ℝ n (fun z => F z o) y) ha hd φ)
      (Filter.Eventually.of_forall fun o y hy => (norm_fderiv_iteratedFDeriv (f := fun z => F z o)).trans_le (hbb (n + 1) o y hy))
      (hbi (n + 1)) (Filter.Eventually.of_forall fun o y _ => (hd o y).hasFDerivAt)
    exact (h3.congr_of_eventuallyEq (Filter.eventually_of_mem hU h2)).differentiableAt
  · obtain ⟨K, hK⟩ := hK φ (|C'|)
    refine norm_expect p' hp' hm hF φ one_pos (hW.const_mul K) (Filter.Eventually.of_forall fun o ψ hψ => ?_)
    refine (hle _ _).trans ((hb o _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK _ ?_) (hW0 o))))
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    refine (hC' ψ).trans ((mul_le_mul_of_nonneg_right (le_abs_self C') (apply_nonneg _ _)).trans ?_)
    exact mul_le_of_le_one_right (abs_nonneg _) hψ
end

theorem stE_sn_cont {M : ℕ} [NeZero M] (p : Seminorm ℝ (norm_Site 4 M → ℝ)) : Continuous p := p.convexOn.locallyLipschitz.continuous
theorem stE_RcG_cont {L N j : ℕ} [NeZero L] (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) :
    Continuous fun φ : st_Fld L N => st_RcG q g γ X φ := by
  have h : ∀ b : st_Blk L N j, Continuous fun φ : st_Fld L N => norm_avg (st_bl b) (st_h q.k₀ L j g) φ := fun b => by
    unfold norm_avg; fun_prop
  have h' : ∀ b : st_Blk L N j, Continuous fun φ : st_Fld L N =>
      norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ := fun b => stE_sn_cont _
  have h3 := Real.continuous_exp.comp (continuous_finsetSum X fun b _ =>
    (continuous_const.mul ((h' b).pow 2) : Continuous fun φ => γ / 2 * _).sub (continuous_const.mul (h b) : Continuous fun φ => q.κ / γ * _))
  exact h3.congr fun φ => (stE_RcG q g γ X φ).symm

/-- **5c.** -/
theorem st_5c : Spec5c := fun q r hq hr => stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨L₀, HW⟩ := stE_W_int P Nc hNc (show 0 ≤ 2 * q + 1 by linarith) hr
  obtain ⟨gs, hgs, Hg⟩ := stE_small k₀ (max κ 1) (by positivity)
  refine ⟨1, le_rfl, L₀, fun _ l => gs l, fun _ l => hgs l, ?_⟩
  intro E hE h1 h2 h3 h4 hL hg Y M H hM hM0 hH hb
  have hs := (Hg E hE h3 hg).1
  have hs1 : E.q.κ * ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1 := by
    rw [h4]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans hs
  have hs2 : ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right (le_max_right κ 1) (sq_nonneg ((E.H false : ℝ) / E.H true))).trans hs
    rwa [one_mul] at this
  have hle : ∀ s, E.H s ≤ E.H true := fun s => by
    cases s
    · have h5 := (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 hs2
      rw [div_le_one (stE_H_pos hE true)] at h5; exact h5
    · exact le_rfl
  have hc1 : ∀ ζ : E.Fld, ContDiff ℝ ∞ fun φ => H φ ζ := fun ζ => hH.comp (contDiff_id.prodMk contDiff_const)
  have hc2 : ∀ φ, AEStronglyMeasurable (fun ζ : EuclideanSpace ℝ E.Site => H φ (WithLp.ofLp ζ)) (st_P E.Γ) := fun φ =>
    (hH.continuous.comp (continuous_const.prodMk (PiLp.continuous_ofLp 2 _))).aestronglyMeasurable
  obtain ⟨a1, a2, a3⟩ := stE_smooth (st_Ph E.q E.N E.j (E.H true)) (stE_sn_cont _) (F := fun φ (ζ : EuclideanSpace ℝ E.Site) => H φ (WithLp.ofLp ζ))
    hc2 (fun ζ => hc1 _) (HW E hE h1 h2 hL Y) (fun ζ => stE_W_nn E _ r Y _) (B := fun φ => M φ * E.R true (2 * q) Y φ)
    (hM.mul (stE_RcG_cont E.q E.g (2 * q) Y)) fun ζ φ => by
      refine (hb φ _).trans ((mul_le_mul_right (stE_Sup_le hE hs1 r hq Y φ _) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (hM0 φ), mul_assoc]
  refine ⟨a1, a2, fun s φ => ⟨a3 _ (stE_sn_cont _) ⟨_, fun f => norm_sup_le_Phi (stE_H_ne hE s) _ f⟩ (fun G x => ?_) φ,
    a3 _ (stE_sn_cont _) ⟨_, fun f => norm_sup_le_Phi (stE_Hp_ne hE s) _ f⟩ (fun G x => ?_) φ⟩⟩
  · exact norm_T_mono_Phi (stE_H_ne hE _) (stE_H_ne hE _) (hle s) le_rfl _ G x
  · exact norm_T_mono_Phi (stE_H_ne hE _) (stE_Hp_ne hE _) ((stE_Hp_le hE s).trans (hle s)) (stE_R_le E) _ G x
end Rg
