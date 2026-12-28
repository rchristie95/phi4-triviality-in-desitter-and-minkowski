import FixedCoupling.RgFlP2
import FixedCoupling.RgFlP3
import FixedCoupling.RgFlP10
import FixedCoupling.RgFlP13
import FixedCoupling.RgShDef2
/-! # Package PROD, part 14: **`sh_ProdThm`**. `p_j ≍ (g_j/g_0)^(1/3)` along every background -/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem flP_SK_zero {L N j : ℕ} [NeZero L] : flP_SK (0 : st_Act L N j) := fun _ _ _ _ _ => rfl
theorem flP_nK_zero {L N j : ℕ} [NeZero L] (q : st_Prm) (g : ℝ) : st_nK q 1 g (0 : st_Act L N j) = 0 := by
  have h : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
  simp [st_nK, st_nl, st_nh, h]
theorem flP_eR {L N j : ℕ} [NeZero L] {l₀ : ℝ≥0} (hl : 1 ≤ (l₀ : ℝ)) (v : st_Pot L N) : ‖v 0 four‖ ≤ st_nV j (mom_l l₀ L j) (flP_rest v) := by
  have h := stD_coef j (NNReal.coe_nonneg (mom_l l₀ L j)) (flP_rest v) 0 four
  have w4 : 1 ≤ st_w L j (mom_l l₀ L j) four := by
    rw [flP_w4]; have : 1 ≤ (l₀ : ℝ) ^ 4 := one_le_pow₀ hl
    linarith
  exact (le_mul_of_one_le_left (norm_nonneg _) w4).trans (by simpa [flP_rest] using h)

set_option maxHeartbeats 1600000 in
/-- The recursion of the numbers, along a background. -/
theorem flP_toSeq {Nc L N : ℕ} [NeZero L] {q : st_Prm} {Cp σ aD a CR Cb C A c gp0 : ℝ} (hNc : 5 ≤ Nc) (hl : 1 ≤ (q.l₀ : ℝ)) (hC : 1 ≤ C) (hA : 1 ≤ A) (hc : 0 < c) (hCb : 1 ≤ Cb)
    (hup : ∀ (P N j : ℕ) (σ aD a : ℝ), ∀ _ : NeZero L, mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 →
      |∑ z : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 z| ≤ A * ((L : ℝ) ^ 2) ^ j ∧
      |st_wj Nc L N (j + 1) σ aD a (0 : norm_Site 4 (L ^ N)) 0 - st_wj Nc L N j σ aD a (0 : norm_Site 4 (L ^ N)) 0| * ((L : ℝ) ^ 2) ^ j ≤ A ∧
      |∑ z : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 z ^ 2 - ∑ z : norm_Site 4 (L ^ N), st_wj Nc L N j σ aD a 0 z ^ 2| ≤ A)
    (hlow : ∀ (N j : ℕ) (σ aD a : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 → |aD| ≤ 1 / 2 → 0 ≤ a → 2 * a * ((L : ℝ) ^ (j + 1)) ^ 2 ≤ 1 / 81 → ∀ _ : NeZero L,
      c ≤ ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 x ^ 2 - ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N j σ aD a 0 x ^ 2)
    {n0 : ℕ} (hn0 : 162 * Cb ≤ (L : ℝ) ^ n0) {C0 : ℝ} (hC0 : L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) + 6 * A + C + C ^ 3 + Cb + c⁻¹ ≤ C0)
    (hN : 2 ≤ N) (hgp0 : gp0 ≤ 1)
    (Ok : (⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ : fl_Par).Ok) (hab : a * (L : ℝ) ^ (2 * N) ≤ Cb)
    {g : ℕ → ℝ} {Vb : ℕ → st_Pot L N} {Kb : ∀ j, st_Act L N j} {γ : ℕ → ℂ} (hg : g 0 ≤ gp0)
    (hb : fl_Bgd ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ CR Cb g Vb Kb γ)
    (hP : ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
      ∀ g gp : ℝ, 0 < g → g ≤ gp0 → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
      st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
      flP_Pk q g gp C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb) :
    let li := fun j => (⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ : fl_Par).lin γ Vb Kb j
    flP_Seq L C0 n0 (N - 2) g (fun j => (Vb j 0 four).re) (fun j => (Vb j 0 two).re) (fun j => ∑ z : norm_Site 4 (L ^ N), st_wj Nc L N j σ aD a 0 z)
      (fun j => st_wj Nc L N (j + 1) σ aD a (0 : norm_Site 4 (L ^ N)) 0 - st_wj Nc L N j σ aD a (0 : norm_Site 4 (L ^ N)) 0)
      (fun j => ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 x ^ 2 - ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N j σ aD a 0 x ^ 2)
      (fun j => st_nV j (mom_l q.l₀ L j) (flP_rest (li j).1)) (fun j => (st_nK q 1 (g j) (li j).2).toReal) (fun j => (li j).1 0 two) (fun j => (li j).1 0 four) := by
  intro li
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hL0 : (0:ℝ) < L := by linarith
  have sc : ∀ j ≤ N - 2, mom_Scale q.P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 := Ok.sc
  have g0 : ∀ j ≤ N - 2, 0 < g j := hb.g0
  have gr : ∀ j < N - 2, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j := hb.gr
  have ga : ∀ j ≤ N - 2, g j ≤ g 0 := fun j => by
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro h; exact ((gr j h).2).trans (ih (by omega))
  have bg : ∀ j ≤ N - 2, st_Bg q (g j) Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (Vb j) (Kb j) (γ j) := hb.bg
  have pk : ∀ j < N - 2, flP_Pk q (g j) (g (j + 1)) C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (γ j) (Vb j) (Kb j) :=
    fun j hj => hP N j σ aD a _ (sc j hj.le) _ _ (g0 j hj.le) ((ga j hj.le).trans hg) (gr j hj).1 (by linarith [(gr j hj).2, g0 j hj.le]) _ _ _ (bg j hj.le)
  have li1 : ∀ j, li (j + 1) = (flB_dV (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (γ j) (Vb j) (Kb j) (li j).1 (li j).2,
      flB_dK (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (γ j) (Vb j) (Kb j) (li j).1 (li j).2) := fun j => rfl
  have l01 : (li 0).1 = fun _ S => if S = two then 1 / 2 else 0 := rfl
  have l02 : (li 0).2 = 0 := rfl
  have inv : ∀ j ≤ N - 2, (∀ x, (li j).1 x = (li j).1 0) ∧ flB_P q (g j) (li j).2 ∧ flP_SK (li j).2 := fun j => by
    induction j with
    | zero => intro _; rw [l02]; exact ⟨fun x => rfl, flB_P_zero q _, flP_SK_zero⟩
    | succ j ih =>
      intro h
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have p := pk j h
      have q1 := p.cst _ _ i1 i2 i3
      rw [li1]
      exact ⟨q1.1, (p.DK _ _ i2).1, q1.2⟩
  have g1 : ∀ j ≤ N - 2, g j ≤ 1 := fun j hj => (ga j hj).trans (hg.trans hgp0)
  have re : ∀ j ≤ N - 2, ∀ S, Vb j 0 S = ((Vb j 0 S).re : ℂ) := fun j hj S => Complex.ext (by simp) (by simpa using (bg j hj).dom.real 0 S)
  have ci : 0 < c⁻¹ := inv_pos.2 hc
  have x1 : 0 ≤ L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) := by positivity
  have x2 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hA0 : A ≤ C0 := by linarith
  have hCb0 : Cb ≤ C0 := by linarith
  have C00 : 0 < C0 := by linarith
  have cv := fun j (hj : j ≤ N - 2) => flP_Cv_of (Nc := Nc) (by omega) (sc j hj)
  have S0 : ∀ z : norm_Site 4 (L ^ N), st_wj Nc L N 0 σ aD a 0 z = 0 := fun z => by simp [st_wj]
  choose! b hVb using fun j (hj : j ≤ N - 2) => flP_bgV (by omega) (bg j hj)
  have linS := fun j (hj : j < N - 2) =>
    flP_lin (C0 := C0) hl hC (g0 j hj.le) (g1 j hj.le) (pk j hj) (cv j hj.le) (hVb j hj.le) (hup _ _ _ _ _ _ inferInstance (sc j hj.le)).2.1
      (inv j hj.le).1 (inv j hj.le).2.1 (inv j hj.le).2.2 (by linarith)
  have eV : ∀ j < N - 2, Vb (j + 1) = st_oV (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (γ j) (Vb j) (Kb j) := hb.Vs
  have bgS := fun j (hj : j < N - 2) =>
    flP_bgst (a4' := (Vb (j + 1) 0 four).re) (a2' := (Vb (j + 1) 0 two).re) hl hC (g0 j hj.le) (g1 j hj.le) (pk j hj) (cv j hj.le) (hVb j hj.le)
      (by rw [← re (j + 1) hj, eV j hj]) (by rw [← re (j + 1) hj, eV j hj])
  refine ⟨g0, gr, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, by simp [S0], fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    by simp [l01], ?_, ?_, fun j _ => stD_nV_nonneg _ _ _, fun j _ => ENNReal.toReal_nonneg, fun j _ => flP_eR hl _, fun j hj => (linS j hj).lR,
    fun j hj => (linS j hj).ln, fun j hj => (linS j hj).l2, fun j hj => (linS j hj).m4, fun j hj => (linS j hj).m2⟩
  · have h : |(4 * Vb j 0 four).re - g j| ≤ Cb * g j ^ 2 * (1 + |Real.log (g j)|) := hb.gV j hj
    have e : (4 * Vb j 0 four).re = 4 * (Vb j 0 four).re := by simp
    rw [e] at h
    exact h.trans (by gcongr)
  · have h : ‖2 * Vb j 0 two‖ ≤ Cb * g j / (L : ℝ) ^ (2 * j) := hb.νV j hj
    have p := g0 j hj
    rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num, le_div_iff₀ (by positivity), pow_mul] at h
    have h3 : |(Vb j 0 two).re| ≤ ‖Vb j 0 two‖ := Complex.abs_re_le_norm _
    have h4 : 0 ≤ ‖Vb j 0 two‖ * ((L : ℝ) ^ 2) ^ j := by positivity
    calc _ ≤ ‖Vb j 0 two‖ * ((L : ℝ) ^ 2) ^ j := by gcongr
      _ ≤ Cb * g j := by linarith
      _ ≤ _ := by gcongr
  · cases j with
    | zero => simp only [S0, sum_const_zero, abs_zero]; positivity
    | succ j =>
      refine (hup _ _ _ _ _ _ inferInstance (sc j (by omega))).1.trans ?_
      have : ((L : ℝ) ^ 2) ^ j ≤ ((L : ℝ) ^ 2) ^ (j + 1) := pow_le_pow_right₀ (one_le_pow₀ hL1) (Nat.le_succ j)
      gcongr
  · exact (hup _ _ _ _ _ _ inferInstance (sc j hj.le)).2.1.trans hA0
  · exact (hup _ _ _ _ _ _ inferInstance (sc j hj.le)).2.2.trans hA0
  · have K := sc j (by omega)
    refine (inv_anti₀ ci (by linarith : c⁻¹ ≤ C0)).trans ((inv_inv c).le.trans (hlow N j σ aD a K.hj K.hσ K.hσ1 K.hD K.ha ?_ inferInstance))
    have e1 : ((L : ℝ) ^ (j + 1)) ^ 2 * (L : ℝ) ^ n0 ≤ (L : ℝ) ^ (2 * N) := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have e2 := mul_le_mul_of_nonneg_left e1 K.ha
    have pn : 0 < (L : ℝ) ^ n0 := by positivity
    refine le_of_mul_le_mul_right ?_ pn
    calc _ = 2 * (a * (((L : ℝ) ^ (j + 1)) ^ 2 * (L : ℝ) ^ n0)) := by ring
      _ ≤ 2 * Cb := by linarith
      _ ≤ _ := by linarith
  · have p := g0 j hj.le
    exact (bgS j hj).1.trans (by gcongr; linarith)
  · have p := g0 j hj.le
    exact (bgS j hj).2.trans (by gcongr; linarith)
  · have : flP_rest (li 0).1 = 0 := by
      funext x S; simp only [flP_rest, l01]; split_ifs <;> rfl
    show st_nV 0 _ (flP_rest (li 0).1) = 0
    rw [this]; simp [st_nV]; rfl
  · show (st_nK q 1 (g 0) (li 0).2).toReal = 0
    rw [l02, flP_nK_zero]; rfl

/-- **The product theorem.** -/
theorem flP_prod : sh_ProdThm := by
  refine fl_mono flP_pack ?_
  intro Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ H Cb hCb
  obtain ⟨⟨hNc, hl⟩, gs, C, hgs, hC, hP⟩ := H
  by_cases hL : 81 ≤ L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun N σ aD a hN Ok _ _ => absurd (Ok.sc 0 (Nat.zero_le _)).hL hL⟩
  obtain ⟨A, hA, hup⟩ := flP_up hNc hL
  obtain ⟨c, hc, hlow⟩ := flP_low (by omega : 2 ≤ Nc) hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (162 * Cb) (by linarith : (1:ℝ) < L)
  set C0 := L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) + 6 * A + C + C ^ 3 + Cb + c⁻¹ with hC0
  have ci : 0 < c⁻¹ := inv_pos.2 hc
  have x1 : 0 ≤ L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) := by positivity
  have x2 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  obtain ⟨gt, hgt, S⟩ := flP_seq (L := (L:ℝ)) (C0 := C0) (by linarith) (by linarith) n0
  refine ⟨8, min gt (min gs 1), by norm_num, lt_min hgt (lt_min hgs one_pos), ?_⟩
  intro N σ aD a hN E' Ok _ hab g Vb Kb γ hg hb j hj
  have T := flP_toSeq hNc hl hC hA hc hCb hup hlow hn0.le hC0.ge hN (min_le_right gs 1) Ok hab (hg.trans (min_le_right _ _)) hb
    (fun N j σ aD a T h g gp h1 h2 => hP N j σ aD a T h g gp h1 (h2.trans (min_le_left _ _)))
  have r := S T (hg.trans (min_le_left _ _)) j hj
  have pos : 0 ≤ (g j / g 0) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (div_nonneg (hb.g0 j hj).le (hb.g0 0 (Nat.zero_le _)).le) _
  refine ⟨le_trans (le_of_eq (by norm_num)) r.1, r.2.trans (by linarith)⟩
end Rg
