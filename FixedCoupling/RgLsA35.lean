import FixedCoupling.RgLsA34
import FixedCoupling.RgLsA31
/-!
Package S4b (first half), part 35: the bounds `h1`, `h2` of the gas theorem from the moments of `‖A_□‖`, `‖v_□‖`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J}
/-- `‖A_□(·,ζ)‖` at `χ`. -/
noncomputable def lsA_TA (E : fl_Par) (m : ℕ) (V : E.Pot) (p : Seminorm ℝ E.Fld) (χ : E.Fld) (a : E.Blk (E.J + m)) (ζ : E.Fld) : ℝ≥0∞ := norm_T p (fun χ => lsA_Af E m V a χ ζ) χ
noncomputable def lsA_Tv (E : fl_Par) (m : ℕ) (V : E.Pot) (p : Seminorm ℝ E.Fld) (χ : E.Fld) (a : E.Blk (E.J + m)) (ζ : E.Fld) : ℝ≥0∞ := norm_T p (fun χ => lsA_vf E m V a χ ζ) χ
/-- `∑_{b ⊂ □} ‖W_b(·+ζ)‖`. -/
noncomputable def lsA_TW (E : fl_Par) (m : ℕ) (V : E.Pot) (p : Seminorm ℝ E.Fld) (χ : E.Fld) (a : E.Blk (E.J + m)) (ζ : E.Fld) : ℝ≥0∞ :=
  ∑ b ∈ lsA_pre (lsA_up m) {a}, norm_T p (fun χ => st_WB (E.w E.J) V b (χ + ζ)) χ

variable (H : lsA_Pr E m V K) {p : Seminorm ℝ E.Fld} {χ : E.Fld}
include H
lemma lsA_TA_m (a : E.Blk (E.J + m)) : Measurable (lsA_TA E m V p χ a) := lsA_T_meas p (lsA_jA H a) χ
lemma lsA_Tv_m (a : E.Blk (E.J + m)) : Measurable (lsA_Tv E m V p χ a) := lsA_T_meas p (lsA_jv H a) χ
lemma lsA_TW_m (a : E.Blk (E.J + m)) : Measurable (lsA_TW E m V p χ a) := Finset.measurable_fun_sum _ fun b _ => lsA_T_meas p (lsA_jW H b) χ
lemma lsA_TA_d (a : E.Blk (E.J + m)) : norm_Dep (lsA_TA E m V p χ a) (lsA_Yf E m a) := fun ζ ζ' h => by
  unfold lsA_TA
  have : (fun χ => lsA_Af E m V a χ ζ) = fun χ => lsA_Af E m V a χ ζ' := funext fun χ => lsA_A_dep H a (fun _ _ => rfl) h
  rw [this]
lemma lsA_Tv_d (a : E.Blk (E.J + m)) : norm_Dep (lsA_Tv E m V p χ a) (lsA_Yf E m a) := fun ζ ζ' h => by
  unfold lsA_Tv
  have : (fun χ => lsA_vf E m V a χ ζ) = fun χ => lsA_vf E m V a χ ζ' := funext fun χ => lsA_v_dep H a (fun _ _ => rfl) h
  rw [this]
lemma lsA_Tv_le (a : E.Blk (E.J + m)) (ζ : E.Fld) : lsA_Tv E m V p χ a ζ ≤ lsA_TW E m V p χ a ζ :=
  (lsA_T_sum p _ (fun b _ => (lsA_slice (lsA_jW H b)).1 ζ) χ).2
omit H in
lemma lsA_nbG (a b : E.Blk (E.J + m)) (h : (st_G E.L E.N (E.J + m)).Adj a b) : b ∈ (ln_deg80 _ a).choose := (ln_deg80 _ a).choose_spec.2 b h
omit H in
lemma lsA_nbG_c (a : E.Blk (E.J + m)) : ((ln_deg80 _ a).choose).card ≤ 80 := (ln_deg80 _ a).choose_spec.1

/-- **The activities of the polynomial gas.** -/
theorem lsA_h12 (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) {ρ σ e w : ℝ} (ρ0 : 0 ≤ ρ) (σ0 : 0 ≤ σ)
    (hA : ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TA E m V p χ a) ≤ ENNReal.ofReal e) (hv : ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TW E m V p χ a) ≤ ENNReal.ofReal w)
    (h1 : ρ * e ≤ lsA_x0 / 144) (h2 : σ * w ≤ lsA_x0 / 144) (Y : Finset (E.Blk (E.J + m))) :
    ∑ x ∈ lsA_I (E.Blk (E.J + m)), ENNReal.ofReal (ρ ^ x.1 * σ ^ x.2) * norm_T p (lsA_c (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) x Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card) := by
  have hy := lsA_hyp H hp hC
  refine (lsA_c_bound hy.hA hy.hv hp hC Y ρ0 σ0 χ).trans ?_
  set X : E.Blk (E.J + m) → E.Fld → ℝ≥0∞ := fun a ζ => ∑ κ ∈ lsA_J, ENNReal.ofReal ρ ^ κ.1 * ENNReal.ofReal σ ^ κ.2 * (lsA_TA E m V p χ a ζ ^ κ.1 * lsA_Tv E m V p χ a ζ ^ κ.2) with hX
  have hle : ∀ ζ, ∏ a ∈ Y, ∑ κ ∈ lsA_J, ENNReal.ofReal (ρ ^ κ.1 * σ ^ κ.2) * norm_T p (fun χ => lsA_mon κ (lsA_Af E m V a χ ζ) (lsA_vf E m V a χ ζ)) χ ≤ ∏ a ∈ Y, X a ζ := fun ζ =>
    prod_le_prod fun a _ => sum_le_sum fun κ _ => by
      rw [ENNReal.ofReal_mul (pow_nonneg ρ0 _), ENNReal.ofReal_pow ρ0, ENNReal.ofReal_pow σ0]
      exact mul_le_mul_right (lsA_mon_T p κ ((lsA_slice (lsA_jA H a)).1 ζ) ((lsA_slice (lsA_jv H a)).1 ζ) χ) _
  refine (lintegral_mono hle).trans ?_
  have mX : ∀ a, Measurable (X a) := fun a => Finset.measurable_fun_sum _ fun κ _ => (((lsA_TA_m H a).pow_const _).mul ((lsA_Tv_m H a).pow_const _)).const_mul _
  refine (lsA_col_N H.psd (st_G E.L E.N (E.J + m)) (fun a => (ln_deg80 _ a).choose) lsA_nbG lsA_nbG_c (lsA_Yf E m) (fun a b hab hn => lsA_Y_far H hab hn) Y mX fun a ζ ζ' h => ?_).trans ?_
  · simp only [hX, lsA_TA_d H a ζ ζ' h, lsA_Tv_d H a ζ ζ' h]
  · rw [ENNReal.ofReal_pow (by unfold lsA_x0; positivity), ← prod_const]
    refine prod_le_prod fun a _ => ?_
    have x0 : (0:ℝ) ≤ lsA_x0 / 144 := by unfold lsA_x0; positivity
    refine (lsA_NJ (η := ENNReal.ofReal (lsA_x0 / 144)) (by norm_num) (by norm_num) (lsA_TA_m H a) (lsA_Tv_m H a) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ?_ ?_ ?_).trans ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by unfold lsA_x0; norm_num)
    · refine (mul_le_mul_right (hA a) _).trans ?_
      rw [← ENNReal.ofReal_mul ρ0]; exact ENNReal.ofReal_le_ofReal h1
    · refine (mul_le_mul_right ((lsA_N_mono (by norm_num) fun ζ => lsA_Tv_le H a ζ).trans (hv a)) _).trans ?_
      rw [← ENNReal.ofReal_mul σ0]; exact ENNReal.ofReal_le_ofReal h2
    · have : (144:ℝ≥0∞) = ENNReal.ofReal 144 := by norm_num
      rw [this, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
end Rg
