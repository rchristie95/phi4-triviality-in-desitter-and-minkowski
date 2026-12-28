import FixedCoupling.RgCrS1
/-!
# Second-order map, part 2: `F_C` of quartic and quadratic products; its fourth derivative and its second derivatives at zero

`crS_P4 l = l⁴`, `crS_P2 l k = l k`, `crS_T l m G = l m G`.
`stA_B F v w` is the second derivative at `0`, `st_flq 4 F` the coefficient of `t⁴` on the constant field `t`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
namespace Rg
open sY_Idx
section two
variable {L N : ℕ} [NeZero L]
noncomputable def crS_P4 (l : crS_Lf L N) : st_Fn L N := fun φ => l φ ^ 4
noncomputable def crS_P2 (l k : crS_Lf L N) : st_Fn L N := fun φ => l φ * k φ
lemma crS_P2_pol (l k : crS_Lf L N) : mom_pol 3 (crS_P2 l k) := stA_mul (a := 1) (b := 1) (by omega) (stA_pol_lin l) (stA_pol_lin k)
lemma crS_P2_pol5 (l k : crS_Lf L N) : mom_pol 5 (crS_P2 l k) := stA_pol_mono (by omega) (crS_P2_pol l k)
lemma crS_P4_pol (l : crS_Lf L N) : mom_pol 5 (crS_P4 l) := by
  have e : crS_P4 l = crS_P2 l l * crS_P2 l l := by funext φ; simp only [crS_P4, crS_P2, Pi.mul_apply]; ring
  rw [e]; exact stA_mul (a := 2) (b := 2) (by omega) (crS_P2_pol l l) (crS_P2_pol l l)
variable (C : st_Cov L N)
lemma crS_FC_z (A : st_Fn L N) (hA : mom_pol 5 A) : st_FC C A 0 = 0 := by
  have h0 : mom_pol 5 (0 : st_Fn L N) := stA_pol_z 5
  have := stA_FC_lin C 1 h0 h0 hA
  rw [smul_zero, add_zero, one_smul] at this
  rw [stA_FC_comm]; exact left_eq_add.1 this
/-- Linearity in the second argument, with two coefficients. -/
lemma crS_FC_l2 (a b : ℂ) {A F G : st_Fn L N} (hA : mom_pol 5 A) (hF : mom_pol 5 F) (hG : mom_pol 5 G) :
    st_FC C A (a • F + b • G) = a • st_FC C A F + b • st_FC C A G := by
  have h1 := stA_FC_lin C a hF (stA_pol_smul hG b) hA
  have h2 := stA_FC_lin C b hG (stA_pol_z 5) hA
  rw [add_zero, stA_FC_comm C 0, crS_FC_z C A hA, add_zero] at h2
  rw [stA_FC_comm, h1, h2, stA_FC_comm C F, stA_FC_comm C G]
lemma crS_FC_l1 (a b : ℂ) {A F G : st_Fn L N} (hA : mom_pol 5 A) (hF : mom_pol 5 F) (hG : mom_pol 5 G) :
    st_FC C (a • F + b • G) A = a • st_FC C F A + b • st_FC C G A := by
  rw [stA_FC_comm, crS_FC_l2 C a b hA hF hG, stA_FC_comm C A, stA_FC_comm C A]
lemma crS_pola (k h : crS_Lf L N) : crS_P2 k h = (1 / 4 : ℂ) • crS_P2 (k + h) (k + h) + (-(1 / 4) : ℂ) • crS_P2 (k - h) (k - h) := by
  funext φ; simp only [crS_P2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.add_apply, _root_.sub_apply]; ring
variable {C} (hC : ∀ x y, C y x = C x y) (l m k h : crS_Lf L N)
include hC
lemma crS_F44 (φ) : st_FC C (crS_P4 l) (crS_P4 k) φ =
    16 * crS_c C l k * l φ ^ 3 * k φ ^ 3 + 72 * crS_c C l k ^ 2 * l φ ^ 2 * k φ ^ 2 + 96 * crS_c C l k ^ 3 * l φ * k φ + 24 * crS_c C l k ^ 4 := by
  rw [← crS_FM44 l k hC φ, show crS_P4 l = crS_M l k 4 0 by funext φ; simp [crS_P4, crS_M_ap], show crS_P4 k = crS_M l k 0 4 by funext φ; simp [crS_P4, crS_M_ap]]
lemma crS_F42a (φ) : st_FC C (crS_P4 l) (crS_P2 k k) φ = 8 * crS_c C l k * l φ ^ 3 * k φ + 12 * crS_c C l k ^ 2 * l φ ^ 2 := by
  rw [← crS_FM42 l k hC φ, show crS_P4 l = crS_M l k 4 0 by funext φ; simp [crS_P4, crS_M_ap],
    show crS_P2 k k = crS_M l k 0 2 by funext φ; simp [crS_P2, crS_M_ap, pow_two]]
lemma crS_F22a (φ) : st_FC C (crS_P2 l l) (crS_P2 k k) φ = 4 * crS_c C l k * l φ * k φ + 2 * crS_c C l k ^ 2 := by
  rw [← crS_FM22 l k hC φ, show crS_P2 l l = crS_M l k 2 0 by funext φ; simp [crS_P2, crS_M_ap, pow_two],
    show crS_P2 k k = crS_M l k 0 2 by funext φ; simp [crS_P2, crS_M_ap, pow_two]]
lemma crS_F42 (φ) : st_FC C (crS_P4 l) (crS_P2 k h) φ =
    4 * l φ ^ 3 * (crS_c C l k * h φ + crS_c C l h * k φ) + 12 * crS_c C l k * crS_c C l h * l φ ^ 2 := by
  rw [crS_pola k h, crS_FC_l2 C _ _ (crS_P4_pol l) (crS_P2_pol5 _ _) (crS_P2_pol5 _ _)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_F42a hC, _root_.add_apply, _root_.sub_apply, crS_c_add2, crS_c_sub2]; ring
lemma crS_F22b (φ) : st_FC C (crS_P2 l l) (crS_P2 k h) φ =
    2 * l φ * (crS_c C l k * h φ + crS_c C l h * k φ) + 2 * crS_c C l k * crS_c C l h := by
  rw [crS_pola k h, crS_FC_l2 C _ _ (crS_P2_pol5 _ _) (crS_P2_pol5 _ _) (crS_P2_pol5 _ _)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_F22a hC, _root_.add_apply, _root_.sub_apply, crS_c_add2, crS_c_sub2]; ring
lemma crS_F22 (φ) : st_FC C (crS_P2 l m) (crS_P2 k h) φ =
    crS_c C l k * m φ * h φ + crS_c C l h * m φ * k φ + crS_c C m k * l φ * h φ + crS_c C m h * l φ * k φ +
      (crS_c C l k * crS_c C m h + crS_c C l h * crS_c C m k) := by
  rw [crS_pola l m, crS_FC_l1 C _ _ (crS_P2_pol5 _ _) (crS_P2_pol5 _ _) (crS_P2_pol5 _ _)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_F22b hC, _root_.add_apply, _root_.sub_apply, crS_c_add1, crS_c_sub1]; ring
omit hC

/-! ### The functionals -/
noncomputable def crS_T (l m : crS_Lf L N) (G : st_Fn L N) : st_Fn L N := (fun φ => l φ) * ((fun φ => m φ) * G)
lemma crS_T_sm {G : st_Fn L N} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (crS_T l m G) := l.contDiff.mul (m.contDiff.mul hG)
lemma crS_T_ap (G : st_Fn L N) (φ) : crS_T l m G φ = l φ * m φ * G φ := by simp only [crS_T, Pi.mul_apply]; ring
lemma crS_B_T {G : st_Fn L N} (hG : ContDiff ℝ ∞ G) (v w) : stA_B (crS_T l m G) v w = (l v * m w + l w * m v) * G 0 := by
  have hl : ContDiff ℝ ∞ fun φ => l φ := l.contDiff
  have hm : ContDiff ℝ ∞ fun φ => m φ := m.contDiff
  have c : ∀ a : ℂ, ContDiff ℝ ∞ fun _ : st_Fld L N => a := fun a => contDiff_const
  have hg := stA_dd_smooth hG w
  rw [stA_B, stA_two (crS_T_sm l m hG), crS_T, stA_dd_mul hl (stA_sm hm hG), stA_dd_mul hm hG, stA_dd_clm, stA_dd_clm,
    stA_dd_add (stA_sm (c _) (stA_sm hm hG)) (stA_sm hl (stA_sma (stA_sm (c _) hG) (stA_sm hm hg))), stA_dd_mul (c _) (stA_sm hm hG),
    stA_dd_mul hl (stA_sma (stA_sm (c _) hG) (stA_sm hm hg)), stA_dd_mul hm hG, stA_dd_clm, stA_dd_clm, stA_dd_const]
  simp only [Pi.add_apply, Pi.mul_apply, map_zero, Pi.zero_apply]; ring
lemma crS_B_lin (a : ℂ) {F G : st_Fn L N} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (v w) : stA_B (a • F + G) v w = a * stA_B F v w + stA_B G v w :=
  stA_iter_lin 2 a hF.contDiffAt hG.contDiffAt _
lemma crS_B_const (a : ℂ) (v w : st_Fld L N) : stA_B (fun _ => a : st_Fn L N) v w = 0 := by
  rw [stA_B, stA_two contDiff_const, stA_dd_const, show (0 : st_Fn L N) = fun _ => 0 from rfl, stA_dd_const]; rfl
/-- The coefficient of `t^d` of a function that is `c t^n` on constant fields. -/
lemma crS_q (d n : ℕ) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) (c : ℂ) (h : ∀ t : ℝ, F (t • (1 : st_Fld L N)) = c * (t : ℂ) ^ n) :
    st_flq d F = if n = d then c else 0 := by
  have z : ∀ G : st_Fn L N, ContDiff ℝ ∞ G → (∀ t : ℝ, G (t • (1 : st_Fld L N)) = 0) → st_flq d G = 0 := fun G hG h => by
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (1 : st_Fld L N)).iteratedFDeriv_comp_right (hG.of_le (mom_le d)) (0 : ℝ) (i := d) le_rfl
    have h2 := congrFun (congrArg DFunLike.coe h1) fun _ => 1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    have e : (G ∘ (ContinuousLinearMap.toSpanSingleton ℝ (1 : st_Fld L N))) = 0 := by
      ext t; simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]; exact h t
    rw [st_flq, ← h2, e]; simp
  have hB := st_flB_sm (0 : norm_Site 4 (L ^ N)) 0 n 0
  have h1 := z ((-c) • st_flB (0 : norm_Site 4 (L ^ N)) 0 n 0 + F) (stA_sma (st_fl_smul_sm _ hB) hF) fun t => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h t, st_flB, Pi.one_apply]; simp
  rw [st_flq_lin d _ hB hF, st_flq_B] at h1
  simp only [add_zero] at h1
  split_ifs at h1 ⊢ <;> linear_combination h1
lemma crS_q_T {G : st_Fn L N} (hG : ContDiff ℝ ∞ G) (n : ℕ) (g : ℂ) (h : ∀ t : ℝ, G (t • (1 : st_Fld L N)) = g * (t : ℂ) ^ n) :
    st_flq 4 (crS_T l m G) = if n = 2 then l 1 * m 1 * g else 0 := by
  rw [crS_q 4 (n + 2) (crS_T_sm l m hG) (l 1 * m 1 * g) fun t => by
    rw [crS_T_ap, h t, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; ring]
  simp only [show n + 2 = 4 ↔ n = 2 by omega]
lemma crS_q_const (a : ℂ) : st_flq 4 (fun _ => a : st_Fn L N) = 0 := by
  rw [crS_q 4 0 contDiff_const a fun t => by simp]; simp
end two
end Rg
