import FixedCoupling.RgLsA40
import FixedCoupling.RgLsA33
/-!
Package S4b (first half), part 41: the moments of `∑ W_b` (M2), the bound of `d_□` (M3), the bound of `QW`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J}
/-- The hypotheses on the seminorm and the field. -/
structure lsA_At0 (E : fl_Par) (p : Seminorm ℝ E.Fld) (χ : E.Fld) : Prop where
  cont : Continuous p
  hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x
  hp2 : ∀ (F : st_Fn E.L E.N) x, norm_T p F x ≤ norm_T (lsA_pJ E) F x
  hχ : p χ ≤ 1
  hD : ∀ b : E.Blk E.J, E.D b χ ≤ 1
  hξ : ∀ b : E.Blk E.J, E.ξ b χ ≤ 1
/-- The moments of `1 + ξ_b(χ+ζ)`. -/
def lsA_Mξ (E : fl_Par) (m : ℕ) (M : ℝ) (n : ℕ) (χ : E.Fld) : Prop := ∀ b : E.Blk E.J, ∫⁻ ζ, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ n) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal M

variable {p : Seminorm ℝ E.Fld} {χ : E.Fld} (T : lsA_At0 E p χ) (H : lsA_Pr E m V K)
include T
lemma lsA_shT (F : st_Fn E.L E.N) (ζ : E.Fld) : norm_T p (fun χ => F (χ + ζ)) χ ≤ E.T E.J F (χ + ζ) := (stG_T_shift p F ζ χ).le.trans (T.hp2 _ _)
include H
/-- (M2). -/
theorem lsA_TW_N {C g : ℝ} (hC : 0 ≤ C) (hW : ∀ (b : E.Blk E.J) φ, E.T E.J (st_WB (E.w E.J) V b) φ ≤ ENNReal.ofReal (C * g ^ 2 * (1 + E.ξ b φ) ^ 6))
    {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) (hξ : lsA_Mξ E m M (6 * n) χ) (a : E.Blk (E.J + m)) :
    lsA_N (mom_ga (sh_Γ E m)) n (lsA_TW E m V p χ a) ≤ ENNReal.ofReal (C * g ^ 2 * M * (E.L : ℝ) ^ (4 * m)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine (lsA_N_sum hn' _ fun b => lsA_T_meas p (lsA_jW H b) χ).trans ?_
  have key : ∀ b ∈ lsA_pre (lsA_up m) {a}, lsA_N (mom_ga (sh_Γ E m)) n (fun ζ => norm_T p (fun χ => st_WB (E.w E.J) V b (χ + ζ)) χ) ≤ ENNReal.ofReal (C * g ^ 2 * M) := fun b _ => by
    have h1 : ∀ ζ, norm_T p (fun χ => st_WB (E.w E.J) V b (χ + ζ)) χ ≤ ENNReal.ofReal (C * g ^ 2) * ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 6) := fun ζ => by
      rw [← ENNReal.ofReal_mul (by positivity)]; exact (lsA_shT T _ ζ).trans (hW b _)
    refine (lsA_N_mono hn0.le h1).trans ?_
    rw [lsA_N_const_mul hn0 ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (p := C * g ^ 2) (by positivity)]
    refine mul_le_mul_right ?_ _
    unfold lsA_N
    have e : ∀ ζ, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 6) ^ (n:ℝ) = ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ (6 * n)) := fun ζ => by
      have := lsA_ξn b (χ + ζ)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hn0.le, Real.rpow_natCast, ← pow_mul]
    simp only [e]
    refine (ENNReal.rpow_le_rpow (hξ b) (by positivity)).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ (by rw [div_le_one hn0]; exact hn')).trans (le_of_eq (ENNReal.rpow_one _))
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hM
  refine (sum_le_card_nsmul _ _ _ key).trans (le_of_eq ?_)
  rw [lsA_card_pre H.hj, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; push_cast; congr 1; ring

/-- `T(E V_□) ≤ C g q²`. -/
theorem lsA_EV_T {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (hl : E.q.l₀ ≠ 0) (hV : ∀ (b : E.Blk E.J) φ, E.T E.J (st_Vb V b) φ ≤ ENNReal.ofReal (C * g * (1 + E.ξ b φ) ^ 4))
    {M : ℝ} (hM : 1 ≤ M) (hξ : lsA_Mξ E m M 4 χ) (a : E.Blk (E.J + m)) :
    norm_T p (st_E (sh_Γ E m) (st_VX V (st_bl a))) χ ≤ ENNReal.ofReal (C * g * M * (E.L : ℝ) ^ (4 * m)) := by
  have t := (lsA_VX_shift_tame (V := V) H lsA_pJ_cont (lsA_pJ_C hl) a).t1.ex lsA_pJ_cont
  rw [lsA_EV_eq H]
  refine (t.2.2 p T.cont T.hC T.hp2 χ).trans ?_
  have h1 : ∀ ζ, norm_T p (fun χ => st_VX V (st_bl a) (χ + ζ)) χ ≤ ∑ b ∈ lsA_pre (lsA_up m) {a}, ENNReal.ofReal (C * g) * ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 4) := fun ζ => by
    simp only [lsA_VXb H]
    refine (lsA_T_sum p _ (F := fun b χ => st_Vb V b (χ + ζ)) (fun b _ => (stD_VX_smooth V (st_bl b)).comp (contDiff_id.add contDiff_const)) χ).2.trans (sum_le_sum fun b _ => ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]; exact (lsA_shT T _ ζ).trans (hV b _)
  refine (lintegral_mono h1).trans ?_
  have mξ : ∀ b : E.Blk E.J, Measurable fun ζ => ENNReal.ofReal (C * g) * ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 4) := fun b => by
    have := ((lsA_ξ_cont b).comp (continuous_const.add continuous_id : Continuous fun ζ : E.Fld => χ + ζ)).measurable
    simp only [Function.comp_def, id] at this
    fun_prop
  rw [lintegral_finsetSum _ fun b _ => mξ b]
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal (C * g * M)) fun b _ => ?_).trans (le_of_eq ?_)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (p := C * g) (by positivity)]
    exact mul_le_mul_right (hξ b) _
  · rw [lsA_card_pre H.hj, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; push_cast; congr 1; ring

/-- The bound of `d_□`. -/
theorem lsA_mkAt {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (hl : E.q.l₀ ≠ 0) (hV : ∀ (b : E.Blk E.J) φ, E.T E.J (st_Vb V b) φ ≤ ENNReal.ofReal (C * g * (1 + E.ξ b φ) ^ 4))
    {M : ℝ} (hM : 1 ≤ M) (hξ : lsA_Mξ E m M 4 χ) (hs : C * g * M * (E.L : ℝ) ^ (4 * m) ≤ 1) : lsA_At E m V p χ (Real.exp 1) :=
  ⟨(Real.exp_pos _).le, T.hp2, fun a => lsA_exp_bd (lsA_EV_sm H a) zero_le_one ((lsA_EV_T T H hC hg hl hV hM hξ a).trans (ENNReal.ofReal_le_ofReal hs)), T.hD, T.hξ⟩

/-- The bound of `QW`. -/
theorem lsA_oW_T {B : ℝ} (hB : 0 ≤ B) (hl : E.q.l₀ ≠ 0) (h : ∀ a, lsA_N (mom_ga (sh_Γ E m)) 1 (lsA_TW E m V p χ a) ≤ ENNReal.ofReal B) (Y : Finset (E.Blk (E.J + m))) :
    norm_T p (lsA_oW E m V Y) χ ≤ ENNReal.ofReal (10 ^ 5 * B * (1 / 10) ^ (5 * Y.card)) := by
  classical
  set f : E.Blk (E.J + m) → E.Fld → ℝ := fun a χ => ∫ ζ, (lsA_vf E m V a χ ζ).re ∂(mom_ga (sh_Γ E m)) with hf
  have tv := fun a => (lsA_v_tame H lsA_pJ_cont (lsA_pJ_C hl) a).t1.ex lsA_pJ_cont
  have tv' := fun a => (lsA_v_tame H T.cont T.hC a).t1.ex T.cont
  have hmo : ∀ χ (U : Finset (E.Blk (E.J + m))), lsA_mo (mom_ga (sh_Γ E m)) (lsA_vf E m V) χ U 1 = ∑ a ∈ U, f a χ := fun χ U => by
    unfold lsA_mo; simp only [pow_one]
    have i1 : ∀ a ∈ U, Integrable (fun ζ => (lsA_vf E m V a χ ζ).re) (mom_ga (sh_Γ E m)) := fun a _ => ((tv a).1 χ).re
    rw [integral_finsetSum _ i1]
  have hQ : lsA_oW E m V Y = fun χ => ∑ U ∈ Y.powerset, (-1 : ℝ) ^ (Y \ U).card * ∑ a ∈ U, f a χ := by
    funext χ
    unfold lsA_oW lsA_QV lsA_mb
    refine sum_congr rfl fun U _ => ?_
    rw [sh_cum_one, hmo]; simp
  by_cases hY : ∃ a, Y = {a}
  · obtain ⟨a, rfl⟩ := hY
    have e : lsA_oW E m V {a} = fun χ => (∫ ζ, lsA_vf E m V a χ ζ ∂(mom_ga (sh_Γ E m))).re := by
      rw [hQ]; funext χ
      have : ({a} : Finset (E.Blk (E.J + m))).powerset = {∅, {a}} := by ext U; simp [subset_singleton_iff]
      rw [this, sum_pair (by simp [eq_comm])]
      simp only [sum_empty, mul_zero, zero_add, sdiff_self, bot_eq_empty, card_empty, pow_zero, one_mul, sum_singleton, hf]
      exact integral_re ((tv a).1 χ)
    rw [e]
    have h1 := con_T_clm p Complex.reCLM (fun a => by simpa using Complex.abs_re_le_norm a) (tv a).2.1 χ
    refine h1.trans (((tv' a).2.2 p T.cont T.hC (fun _ _ => le_rfl) χ).trans ?_)
    have h2 := h a
    unfold lsA_N at h2
    simp only [ENNReal.rpow_one, div_one] at h2
    refine (lintegral_mono fun ζ => lsA_Tv_le H a ζ).trans (h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    rw [card_singleton]; ring
  · have e : lsA_oW E m V Y = fun _ => 0 := by
      rw [hQ]; funext χ
      have h3 : ∀ U ∈ Y.powerset, (-1 : ℝ) ^ (Y \ U).card * ∑ a ∈ U, f a χ = ∑ a ∈ Y, if a ∈ U then (-1 : ℝ) ^ (Y \ U).card * f a χ else 0 := fun U hU => by
        rw [mul_sum, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext a; simp only [mem_filter]; exact ⟨fun h => ⟨mem_powerset.1 hU h, h⟩, fun h => h.2⟩
      rw [sum_congr rfl h3, sum_comm]
      refine sum_eq_zero fun a ha => ?_
      have hne : (Y.erase a).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro h4
        refine hY ⟨a, ?_⟩
        rw [← insert_erase ha, h4]; rfl
      have h4 : ∑ U ∈ Y.powerset, (if a ∈ U then (-1 : ℝ) ^ (Y \ U).card * f a χ else 0) = ∑ U ∈ (Y.erase a).powerset, (-1 : ℝ) ^ ((Y.erase a) \ U).card * f a χ := by
        rw [← sum_filter]
        refine sum_bij' (fun U _ => U.erase a) (fun U _ => insert a U) ?_ ?_ ?_ ?_ ?_
        · intro U hU; rw [mem_filter, mem_powerset] at hU; exact mem_powerset.2 (erase_subset_erase a hU.1)
        · intro U hU; rw [mem_powerset] at hU
          exact mem_filter.2 ⟨mem_powerset.2 (insert_subset ha (hU.trans (erase_subset _ _))), mem_insert_self _ _⟩
        · intro U hU; exact insert_erase (mem_filter.1 hU).2
        · intro U hU; exact erase_insert fun h => notMem_erase a Y (mem_powerset.1 hU h)
        · intro U hU; congr 3; ext x; simp only [mem_sdiff, mem_erase]
          have := (mem_filter.1 hU).2
          by_cases hx : x = a
          · subst hx; simp [this]
          · simp [hx]
      rw [h4, ← sum_mul]
      have h5 : ∑ U ∈ (Y.erase a).powerset, (-1 : ℝ) ^ ((Y.erase a) \ U).card = 0 := by
        have h6 := sum_powerset_neg_one_pow_card_of_nonempty hne
        have h7 : ∑ U ∈ (Y.erase a).powerset, (-1 : ℤ) ^ ((Y.erase a) \ U).card = ∑ U ∈ (Y.erase a).powerset, (-1 : ℤ) ^ U.card :=
          sum_bij' (fun U _ => (Y.erase a) \ U) (fun U _ => (Y.erase a) \ U) (fun U _ => mem_powerset.2 sdiff_subset) (fun U _ => mem_powerset.2 sdiff_subset)
            (fun U hU => by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU)]) (fun U hU => by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU)]) fun _ _ => rfl
        have h8 := h7.trans h6
        exact_mod_cast h8
      rw [h5, zero_mul]
    rw [e, norm_T_const]; simp
end Rg
