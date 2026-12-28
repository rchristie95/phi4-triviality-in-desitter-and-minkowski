import FixedCoupling.RgStD4
/-!
# Package 4, part 8: 4i
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

noncomputable def stD_Ci (k₀ κ : ℝ) : ℝ := Real.exp (20005 + 32 * (2 + 3 * max κ 0) ^ 2 / k₀ ^ 4)
theorem stD_Ci_ge (k₀ κ : ℝ) : Real.exp 7 ≤ stD_Ci k₀ κ := Real.exp_le_exp.2 (by
  have : 0 ≤ 32 * (2 + 3 * max κ 0) ^ 2 / k₀ ^ 4 := by positivity
  linarith)

set_option maxHeartbeats 800000 in
theorem st_4i (h2e : Spec2e) (h2f : Spec2f) : Spec4i := by
  refine stD_lvl10 (fun P Nc k₀ κ => stD_Ci k₀ κ) (fun P Nc k₀ κ => (Real.one_le_exp (by norm_num)).trans (stD_Ci_ge _ _)) (fun _ _ _ _ => 0)
    (fun C q _ _ c _ _ B => 2 * stD_KS q (c * (1 + B))) (st_4h' h2f) ?_
  intro E hE _ C₁ hC h4 hK γ A hA B S hS
  have hg := hE.g0
  have hg1 := hE.g1
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  have K0 := stD_KS_one hcB hE.k0
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE K0 hK
  have Sc := stD_sclp hE gp1
  have hj : E.j + 1 ≤ E.N := by have := hE.sc.hj; omega
  have hs := stD_sites_pre hj B hS
  set U := E.fU A with hU
  have g50 : 0 ≤ E.g ^ (1 / 50 : ℝ) := by positivity
  -- the exponential
  have T1 : ∀ φ, E.Tp true (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) φ ≤ ENNReal.ofReal (Real.exp (20004 + 32 * (2 + 3 * E.q.κ) ^ 2 / E.q.k₀ ^ 4) *
      Real.exp (-3 * E.q.κ * E.u2 S φ) * Real.exp (1 / 2 * E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2)) := fun φ => by
    have h1 := stD_expST Sc hcB hKS hA.up B hs φ (κ := 3 * E.q.κ)
    have e1 : (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) = fun ψ => Complex.exp (-st_VX U (st_sites S) ψ) := by
      funext ψ; rw [Finset.prod_apply, st_VX_sites (by omega), Finset.sum_apply, ← sum_neg_distrib, Complex.exp_sum]
    rw [e1]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e2 : (((E.L ^ (E.j + 1) : ℕ) : ℝ) ^ 4 * (st_h E.q.k₀ E.L (E.j + 1) E.gp : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_sites S, φ x ^ 2 = E.u2 S φ := by
      unfold st_Env.u2
      simp only [div_pow, ← sum_div]
      rw [show E.Hp true = st_h E.q.k₀ E.L (E.j + 1) E.gp from rfl]; push_cast; rw [mul_inv]; ring
    have e3 : 1 + norm_PhiY (st_h E.q.k₀ E.L (E.j + 1) E.gp) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 B) φ = E.PB B φ := rfl
    rw [e2, e3]
    have e4 : 144 * (E.c * (1 + E.B)) * E.gp ^ (1 / 2 : ℝ) ≤ 1 / 2 * E.g ^ (1 / 50 : ℝ) := by
      have p2 : E.gp ^ (1 / 2 : ℝ) ≤ 2 * E.g ^ (1 / 2 : ℝ) := by
        calc _ ≤ (2 * E.g) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (stD_gp hE).le hE.gp1 (by norm_num)
          _ = 2 ^ (1 / 2 : ℝ) * E.g ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hg.le
          _ ≤ 2 ^ (1 : ℝ) * E.g ^ (1 / 2 : ℝ) := by
            gcongr
            · norm_num
            · norm_num
          _ = _ := by rw [Real.rpow_one]
      have p3 := stD_gpow (a := 576 * (E.c * (1 + E.B))) (x := 1 / 2) (y := 1 / 50) hg hg1 hK (by
        unfold stD_KS
        have e8 := stD_e8_pos E.q.P
        have := hE.k0
        have : 0 ≤ 144 * (E.c * (1 + E.B)) / stD_e8 E.q.P := by positivity
        have : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
        have : 0 ≤ (E.q.l₀:ℝ) / E.q.k₀ := by positivity
        linarith) (by norm_num)
      calc _ ≤ 144 * (E.c * (1 + E.B)) * (2 * E.g ^ (1 / 2 : ℝ)) := by gcongr
        _ ≤ _ := by linarith
    have := mul_le_mul_of_nonneg_right e4 (sq_nonneg (E.PB B φ))
    linarith
  have F1 : E.Tp false (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) 0 ≤ ENNReal.ofReal (Real.exp 6) := by
    have e1 : (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) = fun ψ => Complex.exp (-st_VX U (st_sites S) ψ) := by
      funext ψ; rw [Finset.prod_apply, st_VX_sites (by omega), Finset.sum_apply, ← sum_neg_distrib, Complex.exp_sum]
    rw [e1]; exact stD_expSF Sc hcB hKS hA.up B hs
  -- the factors `1 + W`
  have hW : ∀ b : E.Bk, ContDiff ℝ ∞ (st_WB (E.w + E.Γ) U b) := fun b => stD_WB_smooth (fun x => (h2e E hE U U x).2.2.2.smooth) b
  have T2 : ∀ (s : Bool) φ, E.Tp s (∏ b ∈ S, E.fIt A b) φ ≤ E.Tp s (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) φ *
      ENNReal.ofReal (Real.exp (1 / 2 * E.g ^ (1 / 50 : ℝ) * (1 + E.php s (st_nb 15 B) φ))) := fun s φ => by
    have e1 : (∏ b ∈ S, E.fIt A b) = fun ψ => (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) ψ * ∏ b ∈ S, (1 + st_WB (E.w + E.Γ) U b ψ) := by
      funext ψ; rw [Finset.prod_apply, Finset.prod_apply, ← prod_mul_distrib]; rfl
    rw [e1]
    have sm : ContDiff ℝ ∞ (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) := by
      rw [show (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb U b ψ)) = fun ψ => ∏ b ∈ S, Complex.exp (-st_Vb U b ψ) from by funext ψ; rw [Finset.prod_apply]]
      exact contDiff_prod fun b _ => stD_exp_smooth (stD_VX_smooth _ _)
    refine (norm_T_mul_le _ sm (contDiff_prod fun b _ => contDiff_const.add (hW b)) φ).trans (mul_le_mul_right ?_ _)
    refine (norm_T_prod_le _ S (fun b _ => contDiff_const.add (hW b)) φ).trans ?_
    have h5 := h4 γ A hA B S ∅ hS (empty_subset _) (disjoint_empty_right _) s φ
    rw [prod_empty, mul_one, card_empty, pow_zero, one_mul] at h5
    refine le_trans (prod_le_prod fun b _ => ?_) h5
    refine (norm_T_add_le _ contDiff_const (hW b) φ).trans (add_le_add ?_ le_rfl)
    rw [norm_T_const, eNorm_one]
  have hCi : Real.exp (20004 + 32 * (2 + 3 * E.q.κ) ^ 2 / E.q.k₀ ^ 4) ≤ stD_Ci E.q.k₀ E.q.κ := by
    unfold stD_Ci; rw [max_eq_left hE.κ0.le]; exact Real.exp_le_exp.2 (by linarith)
  have PB1 : ∀ φ, 1 ≤ E.PB B φ := fun φ => le_add_of_nonneg_right (apply_nonneg _ _)
  refine ⟨fun φ => ?_, ?_, fun φ => (T1 φ).trans (ENNReal.ofReal_le_ofReal ?_), F1.trans (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (by norm_num)).trans (stD_Ci_ge _ _)))⟩
  · refine (T2 true φ).trans ((mul_le_mul_left (T1 φ) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← Real.exp_add (1 / 2 * E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2)]
    refine mul_le_mul (mul_le_mul_of_nonneg_right hCi (Real.exp_pos _).le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by unfold stD_Ci; positivity)
    have e : 1 + E.php true (st_nb 15 B) φ = E.PB B φ := rfl
    rw [e]
    have := PB1 φ
    have h6 : 1 / 2 * E.g ^ (1 / 50 : ℝ) * E.PB B φ ≤ 1 / 2 * E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  · refine (T2 false 0).trans ((mul_le_mul_left F1 _).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_) (stD_Ci_ge _ _))
    have : E.php false (st_nb 15 B) 0 = 0 := map_zero _
    rw [this]
    have : E.g ^ (1 / 50 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
    linarith
  · refine mul_le_mul (mul_le_mul_of_nonneg_right hCi (Real.exp_pos _).le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by unfold stD_Ci; positivity)
    have : 0 ≤ E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2 := by positivity
    linarith
end Rg
