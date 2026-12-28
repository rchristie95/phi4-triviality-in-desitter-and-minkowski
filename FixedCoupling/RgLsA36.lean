import FixedCoupling.RgLsA35
import FixedCoupling.RgLsA28
/-!
Package S4b (first half), part 36: the remainder of one big block and its moments (M3).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a₀ s δ g G lam A₁ τ₀ : ℝ}
/-- The seminorm `p` and the field `χ`: `p` is weaker than the norm at `ℓ_J`, `χ` is small. -/
structure lsA_At (E : fl_Par) (m : ℕ) (V : E.Pot) (p : Seminorm ℝ E.Fld) (χ : E.Fld) (D₀ : ℝ) : Prop where
  D0 : 0 ≤ D₀
  hp2 : ∀ (F : st_Fn E.L E.N) x, norm_T p F x ≤ norm_T (lsA_pJ E) F x
  hd : ∀ a, norm_T p (lsA_df E m V a) χ ≤ ENNReal.ofReal D₀
  hD : ∀ b : E.Blk E.J, E.D b χ ≤ 1
  hξ : ∀ b : E.Blk E.J, E.ξ b χ ≤ 1
/-- The majorant `S`. -/
noncomputable def lsA_S (E : fl_Par) (m : ℕ) (a₀ δ g G D₀ : ℝ) (χ : E.Fld) (a : E.Blk (E.J + m)) (ζ : E.Fld) : ℝ≥0∞ :=
  ENNReal.ofReal D₀ * ∏ b ∈ lsA_pre (lsA_up m) {a}, ENNReal.ofReal (lsA_Ih E a₀ δ g G b (χ + ζ))

lemma lsA_Q_cont (b : E.Blk E.J) : Continuous (lsA_Q E δ g G b) := by
  unfold lsA_Q sh_Qb
  have h : Continuous (conv_q (sh_M E δ g)) := by unfold conv_q conv_cl; fun_prop
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => h.comp (continuous_apply x))
lemma lsA_Ih_cont (b : E.Blk E.J) : Continuous (lsA_Ih E a₀ δ g G b) := by
  have h1 := lsA_Q_cont (E := E) (δ := δ) (g := g) (G := G) b
  have h2 := lsA_D_cont (E := E) b
  unfold lsA_Ih; fun_prop
lemma lsA_S_m (D₀ : ℝ) (χ : E.Fld) (a : E.Blk (E.J + m)) : Measurable (lsA_S E m a₀ δ g G D₀ χ a) := by
  refine (Finset.measurable_fun_prod _ fun b _ => ?_).const_mul _
  exact ENNReal.measurable_ofReal.comp ((lsA_Ih_cont b).comp (continuous_const.add continuous_id)).measurable

variable (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ τ₀) {p : Seminorm ℝ E.Fld} {χ : E.Fld} {D₀ : ℝ} (T : lsA_At E m V p χ D₀)
include H
lemma lsA_exp_eq (a : E.Blk (E.J + m)) (ζ : E.Fld) : (fun χ => Complex.exp (lsA_Af E m V a χ ζ)) = fun χ => lsA_df E m V a χ * ∏ b ∈ lsA_pre (lsA_up m) {a}, Complex.exp (-st_Vb V b (χ + ζ)) := by
  funext χ
  rw [← Complex.exp_sum, sum_neg_distrib, ← lsA_VXb H.pr, lsA_df, ← Complex.exp_add, lsA_Af, sub_eq_add_neg]
include T
/-- `‖e^A‖ ∏ (1 + ‖W_b‖) ≤ S`. -/
lemma lsA_S_bd (a : E.Blk (E.J + m)) (ζ : E.Fld) :
    norm_T p (fun χ => Complex.exp (lsA_Af E m V a χ ζ)) χ * ∏ b ∈ lsA_pre (lsA_up m) {a}, (1 + norm_T p (fun χ => st_WB (E.w E.J) V b (χ + ζ)) χ) ≤ lsA_S E m a₀ δ g G D₀ χ a ζ := by
  have sV : ∀ b : E.Blk E.J, ContDiff ℝ ∞ fun ψ : E.Fld => Complex.exp (-st_Vb V b ψ) := fun b => Complex.contDiff_exp.comp (stD_VX_smooth V (st_bl b)).neg
  have sV' : ∀ b : E.Blk E.J, ContDiff ℝ ∞ fun χ : E.Fld => Complex.exp (-st_Vb V b (χ + ζ)) := fun b => (sV b).comp (contDiff_id.add contDiff_const)
  rw [lsA_exp_eq H]
  refine (mul_le_mul_left ((norm_T_mul_le p (lsA_d_sm H a) (contDiff_prod fun b _ => sV' b) χ).trans (mul_le_mul' (T.hd a) (norm_T_prod_le p _ (fun b _ => sV' b) χ))) _).trans ?_
  rw [mul_assoc, ← prod_mul_distrib, lsA_S]
  refine mul_le_mul_right (prod_le_prod fun b _ => ?_) _
  refine le_trans ?_ (H.bI b (χ + ζ))
  have e1 := stG_T_shift p (fun ψ => Complex.exp (-st_Vb V b ψ)) ζ χ
  have e2 := stG_T_shift p (st_WB (E.w E.J) V b) ζ χ
  rw [e1, e2]
  exact mul_le_mul' (T.hp2 _ _) (add_le_add_right (T.hp2 _ _) _)

/-- **One big block, pointwise.** -/
theorem lsA_δ_bd (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) (a : E.Blk (E.J + m)) (ζ : E.Fld) :
    norm_T p (fun χ => lsA_xf E m V a χ ζ - lsA_P (lsA_Af E m V a χ ζ) (lsA_vf E m V a χ ζ)) χ ≤
      lsA_TA E m V p χ a ζ ^ 12 * (15 + lsA_S E m a₀ δ g G D₀ χ a ζ) + lsA_TW E m V p χ a ζ * (lsA_TA E m V p χ a ζ ^ 11 * (14 + lsA_S E m a₀ δ g G D₀ χ a ζ)) +
        lsA_TW E m V p χ a ζ ^ 2 * lsA_S E m a₀ δ g G D₀ χ a ζ + 144 * (lsA_TW E m V p χ a ζ ^ 2 * (1 + lsA_TA E m V p χ a ζ + lsA_TW E m V p χ a ζ) ^ 9) := by
  obtain ⟨B, W, hB, B0, hW, b⟩ := (lsA_A_tame H.pr hp hC a).bd
  exact lsA_block p (lsA_pre (lsA_up m) {a}) (A := fun χ => lsA_Af E m V a χ ζ) (W := fun b χ => st_WB (E.w E.J) V b (χ + ζ)) ((lsA_slice (lsA_jA H.pr a)).1 ζ) (fun b => (lsA_slice (lsA_jW H.pr b)).1 ζ)
    (B := fun x => B x * W ζ) (hB.mul continuous_const) (fun x => mul_nonneg (B0 x) (hW.nn ζ)) (fun x => b ζ x) χ le_rfl (lsA_S_bd H T a ζ)

/-- The moments of `S`. -/
theorem lsA_S_mom (hτ : 16 * 8000 ≤ τ₀) (ha : (1 + Real.exp 9 + A₁) * a₀ * (E.L : ℝ) ^ (4 * m) ≤ 1) (a : E.Blk (E.J + m)) :
    lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_S E m a₀ δ g G D₀ χ a) ≤ ENNReal.ofReal (D₀ * Real.exp 1) := by
  unfold lsA_S
  rw [lsA_N_const_mul (by norm_num) ENNReal.ofReal_ne_top, ENNReal.ofReal_mul T.D0]
  refine mul_le_mul_right ?_ _
  have h1 : ∀ ζ, ∏ b ∈ lsA_pre (lsA_up m) {a}, ENNReal.ofReal (lsA_Ih E a₀ δ g G b (χ + ζ)) ≤ ENNReal.ofReal (lsA_M (st_G E.L E.N E.J) a₀ 1 (lsA_al E C lam) (lsA_pre (lsA_up m) {a}) fun b => E.D b ζ) := fun ζ => by
    refine le_trans ?_ (lsA_circ_bd H T.hD ζ _)
    unfold circ
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) (empty_mem_powerset _))
    rw [sdiff_empty, alg_ext_empty, mul_one]
  refine (lsA_N_mono (by norm_num) h1).trans ((lsA_M_bd H (by norm_num) hτ _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  rw [lsA_card_pre H.pr.hj]
  push_cast; exact ha
end Rg
