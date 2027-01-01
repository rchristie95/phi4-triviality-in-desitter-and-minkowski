import RealTime.GapLen3

/-!
# The inverse correlation length is continuous, decreasing, infinite at `0` and zero at the critical coupling
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current FlatTriviality
open DSTriviality.Spin (Law gV gInf)
open DSTriviality.GS (LiebLaw Jin)

/-- Continuity from the left at every coupling. -/
lemma GJ_left {ρ : Measure ℝ} (hρ : Law ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (J : ℝ≥0) (x : Z4) : Tendsto (fun J => GJ ρ J x) (𝓝[≤] J) (𝓝 (GJ ρ J x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have l := gV_lim (J := J) hρ (fin _) (V := zb) (fun _ => subset_rfl) x 0
    rw [sub_zero] at l
    obtain ⟨m, hm⟩ := (l.eventually_const_lt ha).exists
    have c := ((gV_cont hρ (zb m) x 0).tendsto J).mono_left (nhdsWithin_le_nhds (s := Set.Iic J))
    filter_upwards [c.eventually_const_lt hm] with J hJ
    have := gV_le_lim hρ (fin J) (zb m) x 0
    rw [sub_zero] at this
    exact hJ.trans_le this
  · filter_upwards [self_mem_nhdsWithin] with J hJ
    exact (ENNReal.toReal_mono (fin _ _) (SS_le hρ hJ x)).trans_lt ha

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ')
include M

lemma Mod.pp {J : ℝ≥0} (J0 : 0 < J) (hJ : J ≤ Jc ρ') : ∀ x, 0 < GJ ρ' J x := (M.pd J J0 hJ).pos

lemma Mod.ml_anti {J J' : ℝ≥0} (J0 : 0 < J) (h : J ≤ J') (hJ : J' ≤ Jc ρ') : ml ρ' J' ≤ ml ρ' J := by
  have p := M.pp J0 (h.trans hJ)
  have p' := M.pp (J0.trans_le h) hJ
  refine le_of_tendsto_of_tendsto' (ml_lim M.law (M.fin _) p') (ml_lim M.law (M.fin _) p) fun n => ?_
  refine div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (p _) ?_)) (Nat.cast_nonneg _)
  exact ENNReal.toReal_mono (M.fin _ _) (SS_le M.law h _)

/-- **Positive below the critical coupling.** -/
lemma Mod.ml_pos {J : ℝ≥0} (J0 : 0 < J) (hJ : J < Jc ρ') : 0 < ml ρ' J := by
  have p := M.pp J0 hJ.le
  obtain ⟨r, hr⟩ := Y_zero M.law (lt_Jc M.law M.lieb M.fin M.bdd hJ) (ε := 1 / 2) (by norm_num)
  refine lt_of_lt_of_le ?_ (Y_le_ml M.law (M.fin _) p M.lieb r)
  refine div_pos (neg_pos.2 (Real.log_neg (Y_pos M.law (M.fin _) p M.lieb r) (by linarith))) (by positivity)

/-- **Zero at the critical coupling.** -/
lemma Mod.ml_zero : ml ρ' (Jc ρ') = 0 := by
  have J0 := Jc_pos M.law M.lieb M.fin M.bdd
  have p := M.pp J0 le_rfl
  refine le_antisymm (le_of_tendsto' (Y_lim M.law (M.fin _) p M.lieb) fun r => ?_) (ml_nonneg M.law (M.fin _) p)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.log_nonneg (one_le_Y M.law M.lieb M.fin M.bdd r))) (by positivity)

/-- **Continuity.** -/
theorem Mod.ml_cont : ContinuousOn (ml ρ') (Set.Ioc 0 (Jc ρ')) := fun J hJ => by
  have p := M.pp hJ.1 hJ.2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨r, hr⟩ := ((Y_lim M.law (M.fin _) p M.lieb).eventually_const_lt ha).exists
    have c : Tendsto (fun J => -Real.log (Yf ρ' J r) / (r + 1)) (𝓝 J) (𝓝 (-Real.log (Yf ρ' J r) / (r + 1))) :=
      (((Yf_cont M.law r).tendsto J).log (Y_pos M.law (M.fin _) p M.lieb r).ne').neg.div_const _
    filter_upwards [(c.mono_left nhdsWithin_le_nhds).eventually_const_lt hr, self_mem_nhdsWithin] with K hK h
    exact hK.trans_le (Y_le_ml M.law (M.fin _) (M.pp h.1 h.2) M.lieb r)
  · obtain ⟨n, hn⟩ := ((sl_lim M.law (M.fin _) p).eventually_lt_const ha).exists
    have c : Tendsto (fun J => sl ρ' J n) (𝓝[≤] J) (𝓝 (sl ρ' J n)) := by
      unfold sl
      exact (((GJ_left M.law M.fin J _).div (GJ_left M.law M.fin J _) (p _).ne').log (div_pos (p _) (p _)).ne').neg.div_const _
    have c' := eventually_nhdsWithin_iff.1 (c.eventually_lt_const hn)
    filter_upwards [nhdsWithin_le_nhds c', self_mem_nhdsWithin] with K hK h
    rcases le_total K J with k | k
    · exact (ml_le M.law (M.fin _) (M.pp h.1 h.2) n).trans_lt (hK k)
    · exact (M.ml_anti hJ.1 k h.2).trans_lt ha

/-- **Infinite at `J = 0`.** -/
theorem Mod.ml_top : Tendsto (ml ρ') (𝓝[>] 0) atTop := by
  obtain ⟨r⟩ : Nonempty ℕ := ⟨0⟩
  have Y0 : Yf ρ' 0 r = 0 := by unfold Yf; rw [NNReal.coe_zero, zero_mul]
  have J0 := Jc_pos M.law M.lieb M.fin M.bdd
  have c : Tendsto (fun J => Yf ρ' J r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((Yf_cont M.law r).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Y0] at this
    · filter_upwards [Ioc_mem_nhdsGT J0] with J hJ
      exact Y_pos M.law (M.fin _) (M.pp hJ.1 hJ.2) M.lieb r
  refine tendsto_atTop_mono' _ ?_ ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp c)).atTop_div_const (by positivity : (0 : ℝ) < r + 1))
  filter_upwards [Ioc_mem_nhdsGT J0] with J hJ
  exact Y_le_ml M.law (M.fin _) (M.pp hJ.1 hJ.2) M.lieb r

/-- **Every value is taken.** -/
theorem Mod.ml_surj {m : ℝ} (m0 : 0 < m) : ∃ J : ℝ≥0, 0 < J ∧ J < Jc ρ' ∧ ml ρ' J = m := by
  have J0 := Jc_pos M.law M.lieb M.fin M.bdd
  obtain ⟨K, hK, k0, k1⟩ := ((M.ml_top.eventually_ge_atTop m).and (Ioc_mem_nhdsGT J0)).exists
  have c : ContinuousOn (ml ρ') (Set.Icc K (Jc ρ')) := M.ml_cont.mono fun x hx => ⟨k0.trans_le hx.1, hx.2⟩
  obtain ⟨J, hJ, e⟩ := intermediate_value_Icc' k1 c ⟨by rw [M.ml_zero]; exact m0.le, hK⟩
  refine ⟨J, k0.trans_le hJ.1, lt_of_le_of_ne hJ.2 fun h => ?_, e⟩
  rw [h, M.ml_zero] at e; exact m0.ne e

/-- **Exponential decay holds exactly below the critical coupling.** -/
theorem Mod.dec_iff (J : ℝ≥0) : (∃ C m : ℝ, 0 < m ∧ ∀ x, GJ ρ' J x ≤ C * Real.exp (-(m * nrm x))) ↔ J < Jc ρ' := by
  have J0 := Jc_pos M.law M.lieb M.fin M.bdd
  constructor
  · rintro ⟨C, m, m0, h⟩
    by_contra k
    have p := M.pp J0 le_rfl
    have q : ∀ n : ℕ, GJ ρ' (Jc ρ') (onAxis n) ≤ C * Real.exp (-(m * n)) := fun n => by
      have := (ENNReal.toReal_mono (M.fin _ _) (SS_le M.law (not_lt.1 k) _)).trans (h (onAxis n))
      rwa [nrm_onAxis] at this
    have C0 : 0 < C := by
      have := (p _).trans_le (q 0)
      exact pos_of_mul_pos_left this (Real.exp_pos _).le
    have l : ∀ᶠ n : ℕ in atTop, m - Real.log C / n ≤ -Real.log (GJ ρ' (Jc ρ') (onAxis n)) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have := Real.log_le_log (p _) (q n)
      rw [Real.log_mul C0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [le_div_iff₀ n0, sub_mul, div_mul_cancel₀ _ n0.ne']; linarith
    have a := (tendsto_const_nhds (x := m)).sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log C))
    have := le_of_tendsto_of_tendsto a (ml_lim M.law (M.fin _) p) l
    rw [M.ml_zero, sub_zero] at this
    linarith
  · intro h
    obtain ⟨K, h1, h2⟩ := exists_between h
    have K0 : 0 < K := lt_of_le_of_lt zero_le h1
    have p := M.pp K0 h2.le
    exact ⟨GJ ρ' K 0, ml ρ' K, M.ml_pos K0 h2, fun x => (ENNReal.toReal_mono (M.fin _ _) (SS_le M.law h1.le _)).trans (dec_all M.law (M.fin _) p x)⟩

end RealTime.Gap
