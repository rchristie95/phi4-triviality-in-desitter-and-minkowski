import FixedCoupling.RgCrB5
import FixedCoupling.RgFlB14
import FixedCoupling.RgCrDef2
/-!
# Package C8, part 6: the weight at the last scale, `N = j + 2`, scale `j + 1`

`crB_Z`: `‖Z‖_{T_φ(𝔥)} ≤ B exp(½ ∑_b ‖φ‖²_{ℓ,Φ(b^{□,1})})` for all fields, `‖Z - 1‖_{T_0(ℓ)} ≤ B g`. `B` may depend on `L`: there are `L⁴` blocks.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx st_Env
section
variable {L N j : ℕ} [NeZero L]
/-- The regulator of a block without the last factor. -/
noncomputable def crB_D (q : st_Prm) (b : st_Blk L N j) (φ : st_Fld L N) : ℝ := norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ

theorem crB_RcG_le {q : st_Prm} (hκ : 0 ≤ q.κ) (g : ℝ) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RcG q g γ X φ ≤ ∏ b ∈ X, Real.exp (1 / 2 * crB_D q b φ ^ 2) := by
  rw [stG_RcG_eq, ← Real.exp_sum]
  refine Real.exp_le_exp.2 (sum_le_sum fun b _ => ?_)
  have a := norm_PhiA_le (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ
  have a0 : 0 ≤ norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ := apply_nonneg _ _
  have c := norm_avg_nonneg (st_bl b) (st_h q.k₀ L j g) φ
  have e : 0 ≤ q.κ / γ * norm_avg (st_bl b) (st_h q.k₀ L j g) φ := by positivity
  have f : γ / 2 * norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2 ≤ 1 / 2 * crB_D q b φ ^ 2 := by
    unfold crB_D; gcongr
  linarith

theorem crB_RG_zero (q : st_Prm) (X : Finset (st_Blk L N j)) : st_RG q X 0 = 1 := by
  unfold st_RG norm_G; simp

theorem crB_A_le {q : st_Prm} (h0 : 0 < q.ρ) (h1 : q.ρ ≤ 1) (X : Finset (st_Blk L N j)) : st_A q 1 X ≤ 1 := by
  unfold st_A wt
  rw [Real.rpow_one]
  exact prod_le_one₀ (fun Y _ => by positivity) fun Y _ => pow_le_one₀ h0.le h1

theorem crB_Vb_zero {V : st_Pot L N} (h : ∀ x, V x one = 0) (b : st_Blk L N j) : st_Vb V b 0 = 0 := by
  simp only [st_Vb, st_VX, st_Vx, Finset.sum_apply]
  refine sum_eq_zero fun x _ => sum_eq_zero fun S _ => ?_
  cases S with
  | one => rw [h]; simp
  | two => simp [st_mon]
  | four => simp [st_mon]
  | d1 μ => simp [st_mon]
  | dd p => simp [st_mon]
  | gg p => simp [st_mon, st_D]

/-- Good potentials from the domain. -/
theorem crB_good {q : st_Prm} {g Cp : ℝ} (hg : 0 < g) (hCp : 1 ≤ Cp) (hl : 1 ≤ q.l₀) {v : ℝ × ℝ × ℝ} (H : st_DB j g 1 Cp (crit_V v : st_Pot L N))
    (hs : (1 + Cp * (q.l₀ : ℝ) ^ 2) * g ≤ 1) :
    st_Good j (mom_l q.l₀ L j) g 1 (1 + Cp * (q.l₀ : ℝ) ^ 2 + 5 * (q.l₀ : ℝ) ^ 4) (crit_V v : st_Pot L N) := by
  have e : ∀ x, 4 * (crit_V v : st_Pot L N) x four = (v.1 : ℂ) := fun x => by simp [crit_V]; ring
  have lo : g / 4 ≤ v.1 := by have := H.g_lo 0; rw [e] at this; simpa using this
  have hi : v.1 ≤ 4 * g := by have := H.g_hi 0; rw [e] at this; simpa using this
  have v0 : 0 ≤ v.1 := by linarith
  have a := flB_VB_of (q := q) hg le_rfl hCp hl H (G := v.1) (C₀ := 1) zero_le_one (fun x => by rw [e, sub_self, norm_zero]; positivity)
  rw [one_mul] at a
  have b := flB_VB_nV (by have : 0 ≤ Cp * (q.l₀ : ℝ) ^ 2 := by positivity
                          linarith) hg hs v0 hi a
  have nn : ‖(v.1 : ℂ)‖ = v.1 := by rw [Complex.norm_real, Real.norm_of_nonneg v0]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, b.trans ?_⟩
  · rw [e, Complex.ofReal_re]; linarith
  · rw [e, nn, Complex.ofReal_re]; linarith
  · rw [e, nn]; linarith
  · have : 0 ≤ (1 + Cp * (q.l₀ : ℝ) ^ 2 + 5 * (q.l₀ : ℝ) ^ 4) * g := by positivity
    linarith
end

set_option maxHeartbeats 1600000 in
theorem crB_Z : ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
    ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∀ Cp : ℝ, 1 ≤ Cp → ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs →
    ∀ C : ℝ, 0 < C → ∃ B gs : ℝ, 1 ≤ B ∧ 0 < gs ∧ gs ≤ 1 ∧ ∀ (j : ℕ) (σ m2 g gp : ℝ), mom_Scale P L (j + 2) j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 →
    0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (v : ℝ × ℝ × ℝ) (K : st_Act L (j + 2) (j + 1)), let q : st_Prm := ⟨P, l₀, k₀, κ, ρ⟩
    st_DB (j + 1) gp 1 Cp (crit_V v : st_Pot L (j + 2)) → st_Adm K → st_nK q 1 gp K ≤ ENNReal.ofReal (C * gp ^ 3) →
    let Z : st_Fn L (j + 2) := st_Z (st_wj Nc L (j + 2) (j + 1) σ 0 m2) (crit_V v) K
    ContDiff ℝ ∞ Z ∧ (∀ φ, norm_T (st_Ph q (j + 2) (j + 1) (st_h k₀ L (j + 1) gp)) Z φ ≤
        ENNReal.ofReal (B * Real.exp (1 / 2 * ∑ b : st_Blk L (j + 2) (j + 1), crB_D q b φ ^ 2))) ∧
      norm_T (st_Ph q (j + 2) (j + 1) (mom_l l₀ L (j + 1))) (fun φ => Z φ - 1) 0 ≤ ENNReal.ofReal (B * gp) := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have h2i : Spec2i := st_2i st_1a st_1b st_1e st_1j st_3j
  have h2c : Spec2c := st_2c st_1a st_1b st_1d st_1j
  have h2d : Spec2d := st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h h2c h2i st_3f st_3j
  have h2f : Spec2f := st_2f st_1a st_1c st_1e h2d h2e
  have A := st_lvl1_and (st_lvl01 (st_4n h2e h2f 0)) (st_lvl1_and h2f (st_lvl01 st_1j))
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, a1, A⟩ := A P Nc k₀
  refine ⟨κs, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨Ls, A⟩ := A κ hκ'
  refine ⟨Ls, fun L _ hL l₀ hl₀ Cp hCp => ?_⟩
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have l1 : (1 : ℝ) ≤ l₀ := (one_le_pow₀ L1).trans hl₀
  set c : ℝ := 1 + Cp * (l₀ : ℝ) ^ 2 + 5 * (l₀ : ℝ) ^ 4 with hc
  have c1 : 1 ≤ c := by have : 0 ≤ Cp * (l₀ : ℝ) ^ 2 + 5 * (l₀ : ℝ) ^ 4 := by positivity
                        rw [hc]; linarith
  obtain ⟨C₁, hC₁, ρs, a2, A⟩ := A L hL l₀ Cp c
  refine ⟨min ρs (1 / 2), lt_min a2 (by norm_num), fun ρ hρ hρ' C hC => ?_⟩
  obtain ⟨es, a3, A⟩ := A ρ (hρ'.trans (min_le_left _ _))
  obtain ⟨gs, a4, A⟩ := A (min es 1) (min_le_left _ _) 1 1
  have hC0 : 0 < C₁ := by linarith
  set n : ℕ := (L ^ 1) ^ 4
  set M : ℝ := 3 * (C₁ * (c * 2) + C₁ * (c * 2) ^ 2) + C with hM
  have M0 : 0 < M := by positivity
  set a : ℝ := C₁ + C with ha
  have a0 : 1 ≤ a := by rw [ha]; linarith
  refine ⟨2 ^ n * a ^ n + 4 ^ n * M, min gs (min 1 (1 / (2 * (M + c)))), ?_, by positivity, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  · have x1 : (1:ℝ) ≤ 2 ^ n * a ^ n := by
      have := one_le_pow₀ (M₀ := ℝ) (n := n) (by norm_num : (1:ℝ) ≤ 2); have := one_le_pow₀ (n := n) a0; nlinarith
    have x2 : 0 ≤ 4 ^ n * M := by positivity
    linarith
  intro j σ m2 g gp hsc hg hgs hgp hgp2 v K q hV hK hKn Z
  have gp0 : 0 < gp := by linarith
  have gs1 : g ≤ gs := hgs.trans (min_le_left _ _)
  have gs2 : g ≤ 1 := hgs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have gs3 : (M + c) * gp ≤ 1 := by
    have := hgs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    calc _ ≤ (M + c) * (2 * g) := by gcongr
      _ = g * (2 * (M + c)) := by ring
      _ ≤ 1 := this
  have Mg : M * gp ≤ 1 := by nlinarith [mul_pos (lt_of_lt_of_le one_pos c1) gp0]
  have cg : c * gp ≤ 1 := by nlinarith [mul_pos M0 gp0]
  have gpl : gp ≤ 1 := by nlinarith
  let E : st_Env := ⟨Nc, L, j + 2, j, inferInstance, q, Cp, c, min es 1, 1, 1, g, gp, σ, 0, m2, cov_Tj L σ (j + 1)⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, c1, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num),
      lt_min a3 one_pos, min_le_right _ _, one_pos, le_rfl, hg, gs2, hgp, hgp2⟩
  obtain ⟨⟨D₁, d1, d1', F1⟩, D₂, d2, d2', ⟨D₃, d3, d3', F2⟩, D₄, d4, d4', F3⟩ :=
    A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, gs1⟩
  have hw : st_wj Nc L (j + 2) (j + 1) σ 0 m2 = E.w + E.Γ := st_wj_succ _ _ _ _ _ _ _
  have hG : E.Gdp E.c (crit_V v) := by
    refine crB_good (q := q) gp0 hCp (by exact_mod_cast l1) hV (le_trans ?_ cg)
    have : 0 ≤ 5 * (l₀ : ℝ) ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_right (by rw [hc]; linarith) gp0.le
  have ρ1 : ρ ≤ 1 := hρ'.trans ((min_le_right _ _).trans (by norm_num))
  have nv0 : 0 ≤ E.nvp false (crit_V v) := stD_nV_nonneg _ _ _
  have nv1 : E.nvp false (crit_V v) ≤ c * 2 * gp := hG.nrm.trans (le_of_eq (by change c * ((1 + 1) * gp) = _; ring))
  have sV : ∀ b : st_Blk L (j + 2) (j + 1), ContDiff ℝ ∞ (st_Vb (crit_V v : st_Pot L (j + 2)) b) := fun b => stG_Vb_smooth _ b
  have sW : ∀ b : st_Blk L (j + 2) (j + 1), ContDiff ℝ ∞ (st_WB (st_wj Nc L (j + 2) (j + 1) σ 0 m2) (crit_V v) b) := fun b => by
    rw [hw]; exact stD_WB_smooth (fun x => (h2e E hOk (crit_V v) (crit_V v) x).2.2.2.smooth) b
  have sI : ∀ b : st_Blk L (j + 2) (j + 1), ContDiff ℝ ∞ (st_I (st_wj Nc L (j + 2) (j + 1) σ 0 m2) (crit_V v) b) := fun b =>
    (sV b).neg.cexp.mul (contDiff_const.add (sW b))
  have card : (univ : Finset (st_Blk L (j + 2) (j + 1))).card = n := by
    have : j + 2 - (j + 1) = 1 := by omega
    simp [st_Blk, ZMod.card, this, n]
  refine ⟨crB_circ_smooth sI hK.smooth univ, fun φ => ?_, ?_⟩
  · set r : st_Blk L (j + 2) (j + 1) → ℝ := fun b => Real.exp (1 / 2 * crB_D q b φ ^ 2) with hr
    have r0 : ∀ b, 0 < r b := fun b => Real.exp_pos _
    have := crB_circ_le (st_Ph q (j + 2) (j + 1) (st_h k₀ L (j + 1) gp)) (G := st_G L (j + 2) (j + 1)) sI hK.smooth φ (f := fun b => ENNReal.ofReal (a * r b))
      (fun b => by
        have f := F1 (crit_V v) hG b true φ
        rw [pow_zero, ENNReal.ofReal_one, one_mul] at f
        rw [hw]
        refine (le_self_add.trans f).trans (ENNReal.ofReal_le_ofReal ?_)
        have x := crB_RcG_le (q := q) hκ.le gp (γ := 1 / 2) (by norm_num) (by norm_num) {b} φ
        rw [prod_singleton] at x
        calc D₁ * st_RcG q gp (1 / 2) {b} φ ≤ a * r b := mul_le_mul (by rw [ha]; linarith) x (stG_RcG_pos _ _ _ _ _).le (by linarith)
          _ = _ := rfl)
      (fun X hX => by
        refine (stH_nK_ge (q := q) hρ gp0 (by positivity) hKn hX φ).2.trans ?_
        rw [← ENNReal.ofReal_prod_of_nonneg (fun b _ => by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have x := crB_RcG_le (q := q) hκ.le gp (γ := 1) one_pos le_rfl X φ
        have y := crB_A_le (q := q) hρ ρ1 X
        have z : gp ^ (-(9 / 4) : ℝ) * (C * gp ^ 3) ≤ a := by
          have e : gp ^ (-(9 / 4) : ℝ) * gp ^ 3 = gp ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add gp0]; norm_num
          have e2 : gp ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one gp0.le gpl (by norm_num)
          calc _ = C * (gp ^ (-(9 / 4) : ℝ) * gp ^ 3) := by ring
            _ ≤ C * 1 := by rw [e]; gcongr
            _ ≤ a := by rw [ha]; linarith
        have w : a ≤ a ^ X.card := le_self_pow₀ a0 (Finset.card_ne_zero.2 (bnd_conn_nonempty hX))
        have R0 := stG_RcG_pos (L := L) q gp 1 X φ
        have A0 := stH_A_pos (q := q) hρ 1 X
        rw [prod_mul_distrib, prod_const]
        have P0 : 0 < ∏ b ∈ X, r b := prod_pos fun b _ => r0 b
        calc _ ≤ a * (1 * ∏ b ∈ X, r b) := by gcongr
          _ ≤ _ := by rw [one_mul]; gcongr
        ) univ
    refine this.trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg (fun b _ => by positivity), prod_mul_distrib, prod_const, card, ← Real.exp_sum, ← mul_sum,
      show (2 : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) by rw [ENNReal.ofReal_pow (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : 0 ≤ 4 ^ n * M := by positivity
    linarith
  · have nz : ∀ (B : E.Bp), E.php false (st_nb 15 B) 0 = 0 := fun B => map_zero _
    have := crB_circ_one (st_Ph q (j + 2) (j + 1) (mom_l l₀ L (j + 1))) (G := st_G L (j + 2) (j + 1)) sI hK.smooth 0 (δ := ENNReal.ofReal (M * gp))
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Mg)
      (fun b => by
        have v1 := (F3 false).2 (crit_V v) 0 |>.2.2.2.1 b
        have w1 := (F2 false (crit_V v) (crit_V v) 0).2.2 b
        rw [nz, add_zero, one_pow, mul_one] at v1 w1
        rw [stD_ra_false hOk, mul_one] at w1
        have x1 : C₁ * (c * 2 * gp) ≤ 1 := by
          refine le_trans ?_ Mg
          have : 0 ≤ (2 * (C₁ * (c * 2)) + 3 * (C₁ * (c * 2) ^ 2) + C) * gp := by positivity
          rw [hM]; linarith
        refine (crB_T_I _ (sV b) (sW b) ?_ (x := C₁ * (c * 2 * gp)) (y := C₁ * (c * 2 * gp) ^ 2) (by positivity) x1 (by positivity)
          (v1.trans (ENNReal.ofReal_le_ofReal ?_)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
        · exact crB_Vb_zero hV.u b
        · exact mul_le_mul (d4'.trans d2') nv1 nv0 hC0.le
        · rw [hw]
          refine le_trans (le_of_eq ?_) (w1.trans (ENNReal.ofReal_le_ofReal ?_))
          · rfl
          · rw [mul_assoc, ← sq]
            have : D₃ ≤ C₁ := d3'.trans d2'
            gcongr
        · have : gp ^ 2 ≤ gp := by nlinarith
          have h2 : C₁ * (c * 2) ^ 2 * gp ^ 2 ≤ C₁ * (c * 2) ^ 2 * gp := by gcongr
          have h3 : 0 ≤ C * gp := by positivity
          rw [hM]; nlinarith)
      (fun X hX => by
        refine (stH_nK_ge (q := q) hρ gp0 (by positivity) hKn hX 0).1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [crB_RG_zero, mul_one]
        have y := crB_A_le (q := q) hρ ρ1 X
        have A0 := stH_A_pos (q := q) hρ 1 X
        have h4 : gp ^ 3 ≤ gp := by calc gp ^ 3 = gp * gp ^ 2 := by ring
                                      _ ≤ gp * 1 := by gcongr; exact pow_le_one₀ gp0.le gpl
                                      _ = gp := mul_one _
        have h5 : 0 ≤ 3 * (C₁ * (c * 2) + C₁ * (c * 2) ^ 2) * gp := by positivity
        calc _ ≤ C * gp * 1 := by gcongr
          _ ≤ _ := by rw [hM]; linarith) univ
    refine this.trans ?_
    rw [card, show (4 : ℝ≥0∞) ^ n = ENNReal.ofReal (4 ^ n) by rw [ENNReal.ofReal_pow (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ gp0.le)
    have : 0 ≤ 2 ^ n * a ^ n := by positivity
    linarith
end Rg
