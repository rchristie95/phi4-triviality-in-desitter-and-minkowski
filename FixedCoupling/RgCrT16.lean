import FixedCoupling.RgStFinal
import FixedCoupling.RgStComp
/-!
# Continuity of one step, part 7: a bound of the second moment of the terms of Map 3, uniform in the coupling and in the covariance

From 7p (pointwise majorant) and 5a (its integral); `crT_Mb` contains neither `g`, nor `σ`, `m²`, `T`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
noncomputable def crT_Mb (q : st_Prm) (L N j : ℕ) [NeZero L] (a C B : ℝ) (Y W : Finset (st_Blk L N j)) (φ : st_Fld L N) : ℝ :=
  ((C * (1 + B)) ^ (Y \ W).card * (∏ S ∈ comps (st_G L N j) W, C * st_A q (1 - 1 / 2500) S) *
    Real.exp (∑ B' ∈ Y.image st_up, (1 + norm_PhiY (st_h q.k₀ L (j + 1) 1) ((L ^ (j + 1) : ℕ) : ℝ≥0) q.P (st_nb 15 B') φ) ^ 2)) ^ 2 *
  (C ^ Y.card * Real.exp (∑ b ∈ Y, a / 2 * norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2))

theorem crT_PhiY_anti {M : ℕ} [NeZero M] {h h' : ℝ≥0} (h0 : 0 < h') (hh : h' ≤ h) (R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site 4 M)) (φ : norm_Site 4 M → ℝ) :
    norm_PhiY h R P Y φ ≤ norm_PhiY h' R P Y φ := by
  refine (stD_PhiY_scale (h0.trans_le hh).ne' h0.ne' R P Y φ).trans ?_
  have h1 : (0 : ℝ) < h := by exact_mod_cast h0.trans_le hh
  have h2 : (h' : ℝ) / h ≤ 1 := (div_le_one h1).2 (by exact_mod_cast hh)
  exact mul_le_of_le_one_left (apply_nonneg _ _) h2
theorem crT_RcG_le {L N j : ℕ} [NeZero L] {q : st_Prm} (hκ : 0 ≤ q.κ) (g : ℝ) {γ : ℝ} (h0 : 0 < γ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RcG q g γ X φ ≤ Real.exp (∑ b ∈ X, γ / 2 * norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2) := by
  rw [stG_RcG_eq]
  refine Real.exp_le_exp.2 (sum_le_sum fun b _ => sub_le_self _ ?_)
  have : 0 ≤ norm_avg (st_bl b) (st_h q.k₀ L j g) φ := by unfold norm_avg; positivity
  positivity
theorem crT_RcG_sq {L N j : ℕ} [NeZero L] {q : st_Prm} (hκ : 0 ≤ q.κ) (g : ℝ) {γ : ℝ} (h0 : 0 < γ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RcG q g γ X φ ^ 2 ≤ st_RcG q g (2 * γ) X φ := by
  rw [stG_RcG_eq, stG_RcG_eq, sq, ← Real.exp_add, ← sum_add_distrib]
  refine Real.exp_le_exp.2 (sum_le_sum fun b _ => ?_)
  have h1 : 0 ≤ norm_avg (st_bl b) (st_h q.k₀ L j g) φ := by unfold norm_avg; positivity
  have h2 : q.κ / (2 * γ) ≤ 2 * (q.κ / γ) := by
    rw [show 2 * (q.κ / γ) = 4 * (q.κ / (2 * γ)) by field_simp; ring]
    have : 0 ≤ q.κ / (2 * γ) := by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 h1
  linarith
/-- The square of the majorant is a majorant. -/
theorem crT_Sup_sq {E : st_Env} (hE : E.Ok) {a r : ℝ} (ha : 1 ≤ a) (Y : Finset E.Bk) (φ ζ : E.Fld) :
    E.Sup a r Y φ ζ ^ 2 ≤ E.Sup (2 * a) (2 * r) Y φ ζ := by
  have h : E.Sup a r Y φ ζ ≤ E.Sup (2 * a) (2 * r) Y φ ζ ^ (2 : ℝ)⁻¹ := by
    refine iSup_le fun t => ?_
    rw [ENNReal.le_rpow_inv_iff two_pos]
    refine le_trans ?_ (le_iSup _ t)
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (prod_nonneg fun b _ => ?_)]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [← prod_pow]
      refine prod_le_prod₀ (fun b _ => sq_nonneg _) fun b _ => ?_
      have n1 : 0 ≤ 1 + E.nz E.j b ζ := by linarith [stE_nz_nn E E.j b ζ]
      have n2 : 0 ≤ 1 + E.nz (E.j + 1) b ζ := by linarith [stE_nz_nn E (E.j + 1) b ζ]
      have R1 : E.R true a {b} (φ + (t b : ℝ) • ζ) ^ 2 ≤ E.R true (2 * a) {b} (φ + (t b : ℝ) • ζ) := crT_RcG_sq hE.κ0.le _ (by linarith) _ _
      have e1 : Real.exp (a * E.nz E.j b ζ ^ 2) ^ 2 = Real.exp (2 * a * E.nz E.j b ζ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : ∀ x : ℝ, 0 ≤ x → (x ^ r) ^ 2 = x ^ (2 * r) := fun x hx => by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, e1, e2 _ n1, e2 _ n2]
      gcongr
    · have n1 : 0 ≤ 1 + E.nz E.j b ζ := by linarith [stE_nz_nn E E.j b ζ]
      have n2 : 0 ≤ 1 + E.nz (E.j + 1) b ζ := by linarith [stE_nz_nn E (E.j + 1) b ζ]
      have : 0 ≤ E.R true a {b} (φ + (t b : ℝ) • ζ) := by
        change 0 ≤ st_RcG _ _ _ _ _; rw [stG_RcG_eq]; positivity
      positivity
  calc E.Sup a r Y φ ζ ^ 2 ≤ (E.Sup (2 * a) (2 * r) Y φ ζ ^ (2 : ℝ)⁻¹) ^ 2 := by gcongr
    _ = _ := by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

/-- The uniform bound of the second moments. -/
def crT_7s (a : ℝ) : Prop := st_lvl3 fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → E.gp = E.g →
  ∀ (Y W : Finset E.Bk), W ⊆ Y → ∀ φ : E.Fld, ∫⁻ ζ, ‖(∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ)‖ₑ ^ 2 ∂(st_P E.Γ) ≤
    ENNReal.ofReal (crT_Mb E.q E.L E.N E.j a C E.B Y W φ)
theorem crT_7s_ex (h7p : Spec7p) (h5a : Spec5a) : ∃ a, crT_7s a := by
  obtain ⟨q, r, hq, hr, h7p⟩ := h7p
  refine ⟨8 * (2 * q), st_lvl3_imp ?_ (st_lvl23 (st_lvl12 (st_lvl1_and h7p (st_lvl01 (h5a (2 * q) (2 * r) (by linarith) (by linarith))))))⟩
  rintro E hE C hC ⟨⟨C₁, c1, c1', F1⟩, C₂, c2, c2', F2⟩ l γ A k hA hk hg Y W hW φ
  have g0 := hE.g0; have g1 := hE.g1; have B1 := hE.B1
  have A0 : ∀ S : Finset E.Bk, 0 < st_A E.q (1 - 1 / 2500) S := fun S => stG_A_pos hE.ρ0 _ S
  have hep0 : 0 ≤ E.ep true := by simp only [st_Env.ep, ite_true]; positivity
  have hep : E.ep true ≤ 1 + E.B := by
    simp only [st_Env.ep, ite_true]
    have a1 : E.g ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one g0.le g1 (by norm_num)
    have a2 : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one g0.le g1 (by norm_num)
    calc E.g ^ (1 / 4 : ℝ) * (1 + E.B * E.g ^ (1 / 2 : ℝ)) ≤ 1 * (1 + E.B * 1) := by gcongr
      _ = _ := by ring
  have hl0 : 0 ≤ E.lam true l := by simp only [st_Env.lam, ite_true]; exact mul_nonneg (by positivity) hk.l0
  have hl : E.lam true l ≤ 1 := by
    simp only [st_Env.lam, ite_true]
    calc E.g ^ (-(9 / 4) : ℝ) * l ≤ E.g ^ (-(9 / 4) : ℝ) * (1 * E.g ^ (9 / 4 : ℝ)) := by
          gcongr; exact hk.l1.trans (by have := hE.e1; gcongr)
      _ = 1 := by rw [one_mul, ← Real.rpow_add g0]; norm_num
  have hPB : ∀ B, 0 ≤ E.PB B φ ∧ E.PB B φ ≤ 1 + norm_PhiY (st_h E.q.k₀ E.L (E.j + 1) 1) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 B) φ := fun B => by
    have k0 := hE.k0
    have L0 : (0 : ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
    refine ⟨by unfold st_Env.PB; have : 0 ≤ norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 B) φ := apply_nonneg _ _; linarith, ?_⟩
    unfold st_Env.PB
    refine add_le_add le_rfl (crT_PhiY_anti ?_ ?_ _ _ _ _)
    · unfold st_h; rw [Real.toNNReal_pos]; positivity
    · simp only [st_Env.Hp, ite_true, hg]
      unfold st_h
      refine Real.toNNReal_le_toNNReal ?_
      have : (1 : ℝ) ^ (-1 / 4 : ℝ) ≤ E.g ^ (-1 / 4 : ℝ) := by
        rw [Real.one_rpow]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos g0 g1 (by norm_num)
      gcongr
  have hex : E.g ^ (1 / 100 : ℝ) * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2 ≤
      ∑ B ∈ Y.image st_up, (1 + norm_PhiY (st_h E.q.k₀ E.L (E.j + 1) 1) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 B) φ) ^ 2 := by
    calc _ ≤ 1 * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2 := mul_le_mul_of_nonneg_right (Real.rpow_le_one g0.le g1 (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact sum_le_sum fun B _ => pow_le_pow_left₀ (hPB B).1 (hPB B).2 2
  set X : ℝ := (C * (1 + E.B)) ^ (Y \ W).card * (∏ S ∈ comps E.G W, C * st_A E.q (1 - 1 / 2500) S) *
    Real.exp (∑ B' ∈ Y.image st_up, (1 + norm_PhiY (st_h E.q.k₀ E.L (E.j + 1) 1) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 B') φ) ^ 2) with hX
  have X0 : 0 ≤ X := by
    have : 0 ≤ ∏ S ∈ comps E.G W, C * st_A E.q (1 - 1 / 2500) S := prod_nonneg fun S _ => mul_nonneg (by linarith) (A0 S).le
    positivity
  have pt : ∀ ζ : E.Fld, ‖(∏ b ∈ Y \ W, E.dI A b φ ζ) * ext E.G k W (φ + ζ)‖ₑ ^ 2 ≤ ENNReal.ofReal (X ^ 2) * E.Sup (2 * q) (2 * r) Y φ ζ := fun ζ => by
    have h1 := (norm_enorm_le_T (st_Ph E.q E.N (E.j + 1) (E.Hp true)) (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ ζ) * ext E.G k W (ψ + ζ)) φ).trans
      (((F1 l Y W hW).2 γ A k hA hk).1 φ ζ)
    have h2 : ENNReal.ofReal ((C₁ * E.ep true) ^ (Y \ W).card * (∏ S ∈ comps E.G W, (C₁ * E.lam true l * st_A E.q (1 - 1 / 2500) S)) *
          Real.exp (E.g ^ (1 / 100 : ℝ) * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2)) ≤ ENNReal.ofReal X := by
      refine ENNReal.ofReal_le_ofReal ?_
      have p1 : ∏ S ∈ comps E.G W, (C₁ * E.lam true l * st_A E.q (1 - 1 / 2500) S) ≤ ∏ S ∈ comps E.G W, C * st_A E.q (1 - 1 / 2500) S := by
        refine prod_le_prod₀ (fun S _ => mul_nonneg (mul_nonneg (by linarith) hl0) (A0 S).le) fun S _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (A0 S).le
        calc C₁ * E.lam true l ≤ C * 1 := by gcongr
          _ = C := mul_one _
      have p0 : 0 ≤ ∏ S ∈ comps E.G W, (C₁ * E.lam true l * st_A E.q (1 - 1 / 2500) S) :=
        prod_nonneg fun S _ => mul_nonneg (mul_nonneg (by linarith) hl0) (A0 S).le
      have p2 : (C₁ * E.ep true) ^ (Y \ W).card ≤ (C * (1 + E.B)) ^ (Y \ W).card :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hep0) (mul_le_mul c1' hep hep0 (by linarith)) _
      rw [hX]
      exact mul_le_mul (mul_le_mul p2 p1 p0 (by positivity)) (Real.exp_le_exp.2 hex) (Real.exp_pos _).le (mul_nonneg (by positivity) (p0.trans p1))
    calc _ ≤ (ENNReal.ofReal X * E.Sup q r Y φ ζ) ^ 2 := by
          refine pow_le_pow_left (h1.trans ?_) 2
          gcongr
      _ = ENNReal.ofReal (X ^ 2) * E.Sup q r Y φ ζ ^ 2 := by rw [mul_pow, ENNReal.ofReal_pow X0]
      _ ≤ _ := by gcongr; exact crT_Sup_sq hE hq Y φ ζ
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (X ^ 2) * E.Sup (2 * q) (2 * r) Y φ (WithLp.ofLp ζ) ∂(st_P E.Γ) := lintegral_mono fun ζ => pt _
    _ = ENNReal.ofReal (X ^ 2) * ∫⁻ ζ, E.Sup (2 * q) (2 * r) Y φ (WithLp.ofLp ζ) ∂(st_P E.Γ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (X ^ 2) * ENNReal.ofReal (C₂ ^ Y.card * E.R true (8 * (2 * q)) Y φ) := by gcongr; exact F2 Y φ
    _ ≤ ENNReal.ofReal (X ^ 2) * ENNReal.ofReal (C ^ Y.card *
        Real.exp (∑ b ∈ Y, 8 * (2 * q) / 2 * norm_PhiA (mom_l E.q.l₀ E.L E.j) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) φ ^ 2)) := by
        have h1 : E.R true (8 * (2 * q)) Y φ ≤ _ := crT_RcG_le hE.κ0.le E.g (show 0 < 8 * (2 * q) by linarith) Y φ
        have h0 : 0 ≤ E.R true (8 * (2 * q)) Y φ := by change 0 ≤ st_RcG _ _ _ _ _; rw [stG_RcG_eq]; positivity
        gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; rfl
end Rg
