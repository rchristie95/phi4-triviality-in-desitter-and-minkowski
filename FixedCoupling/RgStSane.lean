import FixedCoupling.RgStSpec9
/-!
# PROVED sanity checks of the definitions
* `st_ok_inhab`: the conditions `Ok` can be met for every admissible choice of constants, with `g` as small as one likes.
* `st_DB_inhab`, `st_Bg_inhab`: `𝒟_B` and the background are not empty: `V = g/4 φ⁴`, `K = 0`.
* `st_dat_inhab`: the hypotheses of `st_PropStep` on the data can be met.
* `st_H_pos`: field scales are positive.
* `st_level_nonempty`: a false statement has no level, so the level statements are not empty.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
namespace Rg
open sY_Idx st_Env

theorem st_H_pos {E : st_Env} (hE : E.Ok) (s : Bool) : 0 < E.H s ∧ 0 < E.Hp s := by
  have hL : (0 : ℝ) < E.L := by have := hE.sc.hL; exact_mod_cast (by omega : 0 < E.L)
  have hg := hE.g0
  have hgp : 0 < E.gp := by linarith [hE.gp0]
  have hk := hE.k0
  have hl : 0 < E.q.l₀ := by
    have : (0 : ℝ) < E.q.l₀ := lt_of_lt_of_le (by positivity) hE.l0
    exact_mod_cast this
  have hL' : (0 : ℝ≥0) < E.L := by exact_mod_cast hL
  cases s
  · simp only [H, Hp, mom_l, Bool.false_eq_true, ite_false]; exact ⟨by positivity, by positivity⟩
  · simp only [H, Hp, st_h, ite_true, Real.toNNReal_pos]; exact ⟨by positivity, by positivity⟩

section
variable {L N j : ℕ} [NeZero L]
/-- `g/4 φ⁴`. -/
noncomputable def st_V4 (g : ℝ) : st_Pot L N := fun _ S => if S = four then ((g / 4 : ℝ) : ℂ) else 0
theorem st_DB_inhab {g B Cp : ℝ} (hg : 0 < g) (hB : 0 ≤ B) (hC : 0 ≤ Cp) : st_DB j g B Cp (st_V4 g : st_Pot L N) where
  real x S := by unfold st_V4; split_ifs <;> simp
  u x := by simp [st_V4]
  g_lo x := by simp only [st_V4, ite_true]; rw [show (4 : ℂ) * ((g / 4 : ℝ) : ℂ) = ((g : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]; linarith
  g_hi x := by simp only [st_V4, ite_true]; rw [show (4 : ℂ) * ((g / 4 : ℝ) : ℂ) = ((g : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]; linarith
  ν x := by simp only [st_V4, reduceCtorEq, ite_false, mul_zero, norm_zero]; positivity
  grad x S _ _ h := by simp only [st_V4, h, ite_false, norm_zero]; positivity
theorem st_adm_zero : st_Adm (0 : st_Act L N j) := ⟨fun _ _ => contDiff_const, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem st_nK_zero (q : st_Prm) (a g : ℝ) : st_nK q a g (0 : st_Act L N j) = 0 := by
  have h : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
  simp [st_nK, st_nl, st_nh, h]
/-- The assumptions on the background can be met; `γ̄` is then a definition. -/
theorem st_Bg_inhab (q : st_Prm) {g Cp r : ℝ} (hg : 0 < g) (hC : 0 ≤ Cp) (w Γ : st_Cov L N) :
    st_Bg q g Cp r w Γ (st_V4 g) (0 : st_Act L N j) (st_U w Γ (st_V4 g) (st_K0 (0 : st_Act L N j)) 0 (gg ⟨(0, 0), le_rfl⟩)) where
  dom := st_DB_inhab hg zero_le_one hC
  const _ _ := rfl
  no_gv _ _ := by simp [st_V4]
  symV T _ x S := by cases S <;> simp [st_V4, sY_Sym.lab, sY_Sym.sg]
  adm := st_adm_zero
  symK _ _ _ _ _ := rfl
  small := by rw [st_nK_zero]; exact zero_le
  gam := rfl
end

/-- `Ok` can be met for all admissible constants: `j = 0`, `N = 2`, any `L ≥ 81 + 2P`, and `g` below any bound. -/
theorem st_ok_inhab {P Nc L : ℕ} [NeZero L] {k₀ κ Cp c ρ e r B gs : ℝ} {l₀ : ℝ≥0} (hP : 3 ≤ P) (hNc : 2 * P + 15 ≤ 2 * Nc)
    (hk : 0 < k₀) (hk1 : k₀ ≤ 1) (hκ : 0 < κ) (hL : 81 + 2 * P ≤ L) (hl : (L : ℝ) ^ (2 * P + 9) ≤ l₀) (hCp : 1 ≤ Cp) (hc : 1 ≤ c)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (he : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) (hB : 1 ≤ B) (hg : 0 < gs) :
    ∃ E : st_Env, E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs := by
  have h81 : (81 : ℝ) ≤ L := by exact_mod_cast (by omega : 81 ≤ L)
  have hm : 0 < min gs 1 := lt_min hg one_pos
  refine ⟨⟨Nc, L, 2, 0, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, c, e, r, B, min gs 1, min gs 1, 1, 0, 0, 0⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    min_le_left _ _⟩
  exact {
    hP := hP, hNc := hNc, k0 := hk, k1 := hk1, κ0 := hκ
    sc := ⟨by show 81 ≤ L; omega, by show 80 + 2 * P < L; omega, by show 0 + 1 < 2; norm_num, inv_lt_one_of_one_lt₀ (by show (1:ℝ) < L; linarith),
      le_rfl, by simp, le_rfl, zero_le_one, fun h => absurd h (lt_irrefl _), by positivity, zero_le_one, by simp⟩
    l0 := hl, Cp1 := hCp, c1 := hc, ρ0 := hρ, ρ1 := hρ1, e0 := he, e1 := he1, r0 := hr, B1 := hB
    g0 := hm, g1 := min_le_right _ _, gp0 := by show min gs 1 / 2 ≤ min gs 1; linarith, gp1 := by show min gs 1 ≤ 2 * min gs 1; linarith }

/-- The levels are not empty statements: a false statement does not hold at the weakest level (so at no level). -/
theorem st_level_nonempty : ¬ st_lvl3 fun _ _ => False := fun h => by
  obtain ⟨κs, a, h⟩ := h 3 11 1
  obtain ⟨Ls, h⟩ := h κs le_rfl
  obtain ⟨ρs, b, h⟩ := h (max Ls 87) (le_max_left _ _) (((max Ls 87 : ℕ) : ℝ≥0) ^ (2 * 3 + 9)) 1 1
  obtain ⟨es, c, h⟩ := h (min ρs (1 / 2)) (min_le_left _ _)
  obtain ⟨C, -, gs, d, h⟩ := h (min es 1) (min_le_left _ _) 1 1
  have : NeZero (max Ls 87) := ⟨by have := le_max_right Ls 87; omega⟩
  obtain ⟨E, hE⟩ := st_ok_inhab (P := 3) (Nc := 11) (L := max Ls 87) (ρ := min ρs (1 / 2)) (e := min es 1) (l₀ := ((max Ls 87 : ℕ) : ℝ≥0) ^ (2 * 3 + 9)) le_rfl (by norm_num)
    one_pos le_rfl a (le_max_right _ _) (by push_cast; rfl) le_rfl le_rfl (lt_min b (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
    (lt_min c one_pos) (min_le_right _ _) one_pos le_rfl d
  exact h E hE

/-- The data of prop:step exist for every `Ok` environment. -/
theorem st_dat_inhab {E : st_Env} (hE : E.Ok) : ∃ γ Vb Kb V K, E.Dat γ Vb Kb V K :=
  ⟨_, _, _, st_V4 E.g, 0, st_Bg_inhab E.q hE.g0 (by linarith [hE.Cp1]) E.w E.Γ,
    st_DB_inhab hE.g0 (by linarith [hE.B1]) (by linarith [hE.Cp1]), st_adm_zero, by rw [st_nK_zero]; exact zero_le⟩
end Rg
