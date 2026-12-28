import FixedCoupling.RgCrT12
/-!
# Continuity of one step, part 5: the covariances are continuous in `(σ, m², T)`
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
theorem crT_cut {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ t, ‖g t‖ ≤ B) {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (h0 : ∀ n, 0 ≤ a n) :
    Tendsto (fun n => ∫ t in Set.Ioc (a n) (b n), g t) atTop (𝓝 (∫ t in Set.Ioc a₀ b₀, g t)) := by
  obtain ⟨M, hM⟩ := hb.bddAbove_range
  have hM' : ∀ n, b n ≤ M := fun n => hM ⟨n, rfl⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  simp only [← integral_indicator measurableSet_Ioc]
  refine tendsto_integral_of_dominated_convergence ((Set.Ioc 0 M).indicator fun _ => B) (fun n => (hg.indicator measurableSet_Ioc).aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))) (fun n => ae_of_all _ fun t => ?_) ?_
  · by_cases ht : t ∈ Set.Ioc (a n) (b n)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Set.Ioc 0 M from ⟨(h0 n).trans_lt ht.1, ht.2.trans (hM' n)⟩)]; exact hB t
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact Set.indicator_nonneg (fun _ _ => B0) t
  · have h1 : ∀ᵐ t : ℝ, t ≠ a₀ := by simp [ae_iff]
    have h2 : ∀ᵐ t : ℝ, t ≠ b₀ := by simp [ae_iff]
    filter_upwards [h1, h2] with t h1 h2
    by_cases ht : t ∈ Set.Ioc a₀ b₀
    · rw [Set.indicator_of_mem ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha.eventually (gt_mem_nhds ht.1), hb.eventually (lt_mem_nhds (lt_of_le_of_ne ht.2 h2))] with n p q
      rw [Set.indicator_of_mem (show t ∈ Set.Ioc (a n) (b n) from ⟨p, q.le⟩)]
    · rw [Set.indicator_of_notMem ht]
      refine tendsto_const_nhds.congr' ?_
      by_cases h3 : a₀ < t
      · have h4 : b₀ < t := by by_contra h; exact ht ⟨h3, not_lt.1 h⟩
        filter_upwards [hb.eventually (gt_mem_nhds h4)] with n p
        rw [Set.indicator_of_notMem fun h : t ∈ Set.Ioc (a n) (b n) => absurd h.2 (not_le.2 p)]
      · filter_upwards [ha.eventually (lt_mem_nhds (lt_of_le_of_ne (not_lt.1 h3) h1))] with n p
        rw [Set.indicator_of_notMem fun h : t ∈ Set.Ioc (a n) (b n) => absurd h.1 (not_lt.2 p.le)]
section
variable {Nc L N j : ℕ} [NeZero L]
theorem crT_Tj (i : ℕ) : Continuous fun σ : ℝ => cov_Tj (L : ℝ) σ i := by
  unfold cov_Tj; split_ifs <;> fun_prop
theorem crT_Gam_lim (hNc : 2 ≤ Nc) {σ m T : ℕ → ℝ} {σ₀ m₀ T₀ : ℝ} (hσ : ∀ n, 0 ≤ σ n) (hσ0 : 0 ≤ σ₀) (h1 : Tendsto σ atTop (𝓝 σ₀)) (h2 : Tendsto m atTop (𝓝 m₀))
    (h3 : Tendsto T atTop (𝓝 T₀)) : crT_MC (fun n => st_Gam Nc L N j (σ n) 0 (m n) (T n)) (st_Gam Nc L N j σ₀ 0 m₀ T₀) := fun x y => by
  have H := cov_cut_f0 hNc
  obtain ⟨M, hM⟩ := h3.bddAbove_range
  have hM' : ∀ n, T n ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : T₀ ≤ M := le_of_tendsto' h3 hM'
  have key : ∀ (σ m T : ℝ), 0 ≤ σ → T ≤ M → st_Gam Nc L N j σ 0 m T x y = 1 * ((7 * cov_c (cov_f0 Nc) * (1 + 0))⁻¹ * ∑ i ∈ cov_S ⌈M⌉₊,
      (∫ t in Set.Ioc (cov_Tj L σ j) T, cov_conv (st_cuth Nc) (st_cuth Nc) (i / t)) * cov_ker (cov_unit (L ^ N)) (1/7) (m / (1 + 0)) (cov_T i) (y - x)) := fun σ m T hσ hT => by
    have h0 := mom_Tj_nonneg (L := (L : ℝ)) (Nat.cast_nonneg L) hσ j
    simp only [st_Gam, mom_cov]
    rw [cov_Gam]
    congr 2
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      cov_ker_P H _ (1/7) (m / (1 + 0)) (lt_of_le_of_lt h0 ht.1) ((ht.2.trans hT).trans (Nat.le_ceil M)) (y - x),
      integral_finsetSum _ fun i _ => (cov_conv_int H i).mul_const _]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  simp only [key _ _ _ (hσ _) (hM' _), key _ _ _ hσ0 hM0]
  refine ((tendsto_finsetSum _ fun i _ => ?_).const_mul _).const_mul _
  have hc := H.conv_cont
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hB' : ∀ s, ‖cov_conv (st_cuth Nc) (st_cuth Nc) s‖ ≤ max B 0 := fun s => by
    by_cases hs : |s| ≤ 1
    · exact (hB s (abs_le.1 hs)).trans (le_max_left _ _)
    · rw [H.conv_supp s (not_le.1 hs).le, norm_zero]; exact le_max_right _ _
  refine (crT_cut (hc.measurable.comp (measurable_const.div measurable_id)) (fun t => hB' _) (((crT_Tj j).tendsto _).comp h1) h3
    fun n => mom_Tj_nonneg (Nat.cast_nonneg L) (hσ n) j).mul ?_
  exact ((cov_ker_cont _ (1/7) (cov_T i) (y - x)).tendsto _).comp (h2.div_const _)
theorem crT_w_lim (hNc : 2 ≤ Nc) {σ m : ℕ → ℝ} {σ₀ m₀ : ℝ} (hσ : ∀ n, 0 ≤ σ n) (hσ0 : 0 ≤ σ₀) (h1 : Tendsto σ atTop (𝓝 σ₀)) (h2 : Tendsto m atTop (𝓝 m₀)) :
    crT_MC (fun n => st_wj Nc L N j (σ n) 0 (m n)) (st_wj Nc L N j σ₀ 0 m₀) := fun x y => by
  simp only [st_wj, Matrix.sum_apply]
  exact tendsto_finsetSum _ fun i _ => crT_Gam_lim hNc hσ hσ0 h1 h2 (((crT_Tj (i + 1)).tendsto _).comp h1) x y
end
end Rg
