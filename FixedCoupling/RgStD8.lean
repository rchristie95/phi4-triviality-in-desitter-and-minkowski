import FixedCoupling.RgStD4b
import FixedCoupling.RgStD9
/-!
# Package 4, part 11: 4l
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-- `‖e^G - 1‖_T ≤ T e^T`. -/
theorem stD_T_exp_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Seminorm ℝ F) {G : F → ℂ} (hG : ContDiff ℝ ∞ G) (φ : F) {T : ℝ} (hT : 0 ≤ T)
    (h : norm_T p G φ ≤ ENNReal.ofReal T) : norm_T p (fun y => Complex.exp (G y) - 1) φ ≤ ENNReal.ofReal (T * Real.exp T) := by
  have hne : norm_T p G φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h1 := norm_T_exp p hG φ hne
  have hT' : (norm_T p G φ).toReal ≤ T := ENNReal.toReal_le_of_le_ofReal hT h
  have h0 : ‖G φ‖ ≤ (norm_T p G φ).toReal := by
    have : ‖G φ‖ₑ ≤ norm_T p G φ := by rw [norm_T_eq_add]; exact le_self_add
    rw [← toReal_eNorm]; exact ENNReal.toReal_mono hne this
  set t := (norm_T p G φ).toReal with ht
  set a := ‖G φ‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set E := fun y => Complex.exp (G y) with hE
  have hEn : ‖E φ‖ₑ = ENNReal.ofReal (Real.exp (G φ).re) := by rw [← ofReal_norm]; simp [hE, Complex.norm_exp]
  rw [norm_T_eq_add] at h1 ⊢
  have tail : ∀ n, norm_A p (fun y => Complex.exp (G y) - 1) (n + 1) φ = norm_A p E (n + 1) φ := fun n => by
    have : iteratedFDeriv ℝ (n + 1) (fun y => Complex.exp (G y) - 1) = iteratedFDeriv ℝ (n + 1) E := by
      funext y
      have : (fun y => Complex.exp (G y) - 1) = E - fun _ => (1:ℂ) := rfl
      have hs : ContDiff ℝ ∞ E := Complex.contDiff_exp.comp hG
      rw [this, iteratedFDeriv_sub_apply (hs.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
    unfold norm_A norm_D; rw [this]
  simp only [tail]
  set S := ∑' n, norm_A p E (n + 1) φ with hS
  have h2 : S ≤ ENNReal.ofReal (Real.exp ((G φ).re + t - a) - Real.exp (G φ).re) := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← hEn]
    refine ENNReal.le_sub_of_add_le_left ?_ h1
    exact eNorm_ne_top
  have h3 : ‖Complex.exp (G φ) - 1‖ ≤ Real.exp a - 1 := by
    have := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (G φ) 1
    simpa using this
  have h4 : 0 ≤ Real.exp ((G φ).re + t - a) - Real.exp (G φ).re := by
    have := Real.exp_le_exp.2 (by linarith : (G φ).re ≤ (G φ).re + t - a); linarith
  calc _ ≤ ENNReal.ofReal (Real.exp a - 1) + ENNReal.ofReal (Real.exp ((G φ).re + t - a) - Real.exp (G φ).re) := by
        refine add_le_add ?_ h2
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal (Real.exp a - 1 + (Real.exp ((G φ).re + t - a) - Real.exp (G φ).re)) :=
        (ENNReal.ofReal_add (by linarith [Real.one_le_exp ha0]) h4).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : Real.exp ((G φ).re + t - a) - Real.exp (G φ).re = Real.exp (G φ).re * (Real.exp (t - a) - 1) := by
          rw [show (G φ).re + t - a = (G φ).re + (t - a) by ring, Real.exp_add]; ring
        have e2 : Real.exp (G φ).re ≤ Real.exp a := Real.exp_le_exp.2 (Complex.re_le_norm _)
        have e3 : 0 ≤ Real.exp (t - a) - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ t - a)]
        have e4 : Real.exp a * Real.exp (t - a) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
        have e5 : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 hT'
        have e6 : Real.exp T - 1 ≤ T * Real.exp T := by
          have := Real.add_one_le_exp (-T)
          have h7 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos T]
        rw [e1]
        nlinarith [mul_le_mul_of_nonneg_right e2 e3]

/-- Lemma 5 with the average of the square. -/
theorem stD_lem5' {L N : ℕ} [NeZero L] {i : ℕ} (hL : 81 ≤ L) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (P : ℕ) (b : st_Blk L N i) {h : ℝ≥0} (hh : h ≠ 0) (φ : st_Fld L N) :
    norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 16 b) φ ^ 2 ≤
      2 * stD_C5 P ^ 2 * (norm_avg (st_bl b) h φ + norm_PhiA h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 16 b) (st_cht b) φ ^ 2) := by
  have h1 : 81 ≤ L ^ i := hL.trans (Nat.le_self_pow (by omega) L)
  have h2 : (2 * 16 + 2) * L ^ i ≤ L ^ N := by
    calc (2 * 16 + 2) * L ^ i ≤ L * L ^ i := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (i + 1) := by ring
      _ ≤ L ^ N := Nat.pow_le_pow_right (by omega) hiN
  have h3 := (sob_lemma5 4 P 16).choose_spec.2 (L ^ N) (L ^ i) (by omega) h2 (st_co b) h hh 2 (by norm_num) φ
  rw [← sob_Lq_two (st_bl b) h φ]
  refine (pow_le_pow_left₀ (apply_nonneg _ _) h3 2).trans ?_
  show (stD_C5 P * (sob_Lq (st_bl b) h 2 φ + norm_PhiA h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 16 b) (st_cht b) φ)) ^ 2 ≤ _
  set a := sob_Lq (st_bl b) h 2 φ
  set c := norm_PhiA h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 16 b) (st_cht b) φ
  have : (a + c) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
  calc _ = stD_C5 P ^ 2 * (a + c) ^ 2 := by ring
    _ ≤ stD_C5 P ^ 2 * (2 * (a ^ 2 + c ^ 2)) := by gcongr
    _ = _ := by ring

section
variable {E : st_Env}
/-- The exponent of Map 6 for one block. -/
theorem stD_Rp_true (γ : ℝ) (X : Finset E.Bp) (φ : E.Fld) : E.Rp true γ X φ = ∏ B ∈ X, Real.exp (-(E.q.κ / γ) * norm_avg (st_bl B) (E.Hp true) φ +
    γ / 2 * norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2) := by
  show st_RcG E.q E.gp γ X φ = _
  rw [st_RcG, norm_cG_eq, ← Real.exp_sum]
  congr 1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, neg_mul, neg_add_eq_sub]; rfl

/-- The potential in the exponent of Map 6 is small. -/
theorem stD_dN (hE : E.Ok) {C : ℝ} (hC : 0 ≤ C) {K : ℝ} (hK : K * E.g ^ (1 / 100 : ℝ) ≤ 1) (hK1 : C * (2 * E.c * (1 + E.B) + 2 * E.q.l₀ ^ 2 * E.c) ≤ K)
    {γ : ℂ} {A : E.Pot} (hA : E.Vok E.c γ A) (s : Bool) : C * E.nvp s (st_cst (E.fU A) + st_gN γ) ≤ E.g ^ (4 / 5 : ℝ) := by
  have hg := hE.g0
  have hg1 := hE.g1
  have hB := hE.B1
  have hc := hE.c1
  have hgp := stD_gp hE
  obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
  have hl2 : (1:ℝ) ≤ E.q.l₀ ^ 2 := one_le_pow₀ l1
  have a1 : E.nvp s (st_cst (E.fU A)) ≤ E.c * ((1 + E.B) * E.gp) := by
    refine le_trans ?_ hA.up.nrm
    refine stD_nV_le (NNReal.coe_nonneg _) (stD_nV_nonneg _ _ _) fun x S => ?_
    simp only [st_cst]; split_ifs with hS
    · subst hS
      have := stD_coef (E.j + 1) l4.le (E.fU A) x one
      simpa [st_w, sY_deg] using this
    · simp; exact stD_nV_nonneg _ _ _
  have a2 : E.nvp s (st_gN γ) ≤ 2 * E.q.l₀ ^ 2 * E.c * E.g := by
    refine (stD_nV_gN (NNReal.coe_nonneg _) γ).trans ?_
    have hγ := hA.γ
    cases s
    · rw [l5]
      calc _ ≤ (E.q.l₀:ℝ) ^ 2 * (E.c * E.g ^ 2) := by gcongr
        _ = E.q.l₀ ^ 2 * E.c * E.g * E.g := by ring
        _ ≤ E.q.l₀ ^ 2 * E.c * E.g * 2 := by gcongr; linarith
        _ = _ := by ring
    · have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
      have e : ((E.Hp true : ℝ) * (E.L:ℝ) ^ (E.j + 1)) ^ 2 ≤ 2 * E.g ^ (-1 : ℝ) := by
        have h0 := hE.k0
        have e2 : (E.Hp true : ℝ) = E.q.k₀ * E.gp ^ (-1 / 4 : ℝ) * ((E.L:ℝ) ^ (E.j + 1))⁻¹ := by
          show (st_h E.q.k₀ E.L (E.j + 1) E.gp : ℝ) = _
          rw [st_h, Real.coe_toNNReal _ (by positivity)]
        have e3 : (E.Hp true : ℝ) * (E.L:ℝ) ^ (E.j + 1) = E.q.k₀ * E.gp ^ (-1 / 4 : ℝ) := by rw [e2]; field_simp
        have hh : 0 < E.g / 2 := by linarith
        have e4 : E.gp ^ (-1 / 4 : ℝ) ≤ (E.g / 2) ^ (-1 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos hh hE.gp0 (by norm_num)
        have e5 : (E.g / 2) ^ (-1 / 4 : ℝ) ≤ (E.g / 2) ^ (-1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by norm_num)
        have e6 : ((E.g / 2) ^ (-1 / 2 : ℝ)) ^ 2 = 2 * E.g ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num [Real.rpow_neg_one]; field_simp
        rw [e3, ← e6]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc _ ≤ 1 * (E.g / 2) ^ (-1 / 2 : ℝ) := mul_le_mul hE.k1 (e4.trans e5) (by positivity) zero_le_one
          _ = _ := one_mul _
      have e7 : E.g ^ (-1 : ℝ) * E.g ^ 2 = E.g := by rw [Real.rpow_neg_one]; field_simp
      calc _ ≤ 2 * E.g ^ (-1 : ℝ) * (E.c * E.g ^ 2) := by gcongr
        _ = 2 * 1 * E.c * (E.g ^ (-1 : ℝ) * E.g ^ 2) := by ring
        _ ≤ 2 * E.q.l₀ ^ 2 * E.c * E.g := by rw [e7]; gcongr
  have a3 := stD_nV_add (E.j + 1) (E.Hp s) (st_cst (E.fU A)) (st_gN γ)
  have a4 := stD_gpow (x := 1) (y := 4 / 5) hg hg1 hK hK1 (by norm_num)
  rw [Real.rpow_one] at a4
  refine le_trans ?_ a4
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (a3.trans ?_) hC
  have : E.c * ((1 + E.B) * E.gp) ≤ E.c * ((1 + E.B) * (2 * E.g)) := by gcongr; exact hE.gp1
  linarith

/-- The room between the powers `1/2` and `1` of the regulator. -/
theorem stD_room (hE : E.Ok) {θ : ℝ} (hθ : θ ≤ 1 / 8) (hθ0 : 0 ≤ θ) (h1 : θ * (4 * stD_C5 E.q.P ^ 2) ≤ 1 / 4) (h2 : θ * (4 * stD_C5 E.q.P ^ 2) ≤ E.q.κ) (hgp : E.gp ≤ 1)
    (hl : E.Hp false ≤ E.Hp true) (B : E.Bp) (φ : E.Fld) :
    Real.exp (θ * (1 + E.php true (st_nb 15 B) φ) ^ 2) * Real.exp (-(E.q.κ / (1 / 2)) * norm_avg (st_bl B) (E.Hp true) φ +
      (1 / 2) / 2 * norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2) ≤
    2 * Real.exp (-(E.q.κ / 1) * norm_avg (st_bl B) (E.Hp true) φ +
      1 / 2 * norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2) := by
  have hj := hE.sc.hj
  have t0 : E.Hp true ≠ 0 := (st_H_pos hE true).2.ne'
  have f0 : E.Hp false ≠ 0 := (st_H_pos hE false).2.ne'
  have a0 : 0 ≤ norm_avg (st_bl B) (E.Hp true) φ := norm_avg_nonneg _ _ _
  have k5 := stD_lem5' hE.sc.hL (by omega) (by omega) E.q.P B t0 φ
  have v0 : 0 ≤ E.php true (st_nb 15 B) φ := apply_nonneg _ _
  have v1 : E.php true (st_nb 15 B) φ ≤ norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) φ := sob_PhiY_mono _ _ _ (stD_nb_mono B (by norm_num)) φ
  have v2 := pow_le_pow_left₀ v0 v1 2
  have a1 : norm_PhiA (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ≤
      norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ :=
    (stD_PhiA_scale t0 f0 _ _ _ _ _).trans (mul_le_of_le_one_left (apply_nonneg _ _) (div_le_one_of_le₀ (by exact_mod_cast hl) (NNReal.coe_nonneg _)))
  have a2 := pow_le_pow_left₀ (apply_nonneg _ _) a1 2
  set a := norm_avg (st_bl B) (E.Hp true) φ
  set c := norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ
  set v := E.php true (st_nb 15 B) φ
  have c2 : 0 ≤ stD_C5 E.q.P ^ 2 := sq_nonneg _
  have key : θ * (1 + v) ^ 2 ≤ 1 / 4 + E.q.κ * a + 1 / 4 * c ^ 2 := by
    have h3 : (1 + v) ^ 2 ≤ 2 + 4 * stD_C5 E.q.P ^ 2 * (a + c ^ 2) := by nlinarith [sq_nonneg (1 - v)]
    calc _ ≤ θ * (2 + 4 * stD_C5 E.q.P ^ 2 * (a + c ^ 2)) := by gcongr
      _ = 2 * θ + θ * (4 * stD_C5 E.q.P ^ 2) * a + θ * (4 * stD_C5 E.q.P ^ 2) * c ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have e2 : Real.exp (1 / 4) ≤ 2 := by
    have : Real.exp (1 / 4) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at this
  calc _ ≤ Real.exp (1 / 4) * Real.exp (-(E.q.κ / 1) * a + 1 / 2 * c ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have : E.q.κ / (1 / 2) = 2 * E.q.κ := by ring
        rw [this, div_one]; linarith
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
theorem st_4l (h1j : Spec1j) : Spec4l := by
  refine stD_lvl10 (fun P Nc k₀ κ => 1) (fun P Nc k₀ κ => le_rfl) (fun _ _ _ _ => 0)
    (fun C q _ _ c _ _ B => 2 * stD_KS q (c * (1 + B)) + C * (2 * c * (1 + B) + 2 * q.l₀ ^ 2 * c) + 16 + 32 * stD_C5 q.P ^ 2 + 8 * stD_C5 q.P ^ 2 / |q.κ|) (st_lvl01 h1j) ?_
  intro E hE _ C hC h1 hK γ A hA X F hF s M hM hB
  have hg := hE.g0
  have hg1 := hE.g1
  have hc := hE.c1
  have hκ := hE.κ0
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.B1; positivity
  have K0 := stD_KS_one hcB hE.k0
  have w1 : 0 ≤ C * (2 * E.c * (1 + E.B) + 2 * E.q.l₀ ^ 2 * E.c) := by have := hE.B1; positivity
  have w2 : 0 ≤ 32 * stD_C5 E.q.P ^ 2 := by positivity
  have w3 : 0 ≤ 8 * stD_C5 E.q.P ^ 2 / E.q.κ := by positivity
  rw [abs_of_pos hκ] at hK
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE K0 ((mul_le_mul_of_nonneg_right (by linarith) g0).trans hK)
  have hdN := stD_dN hE (by linarith : 0 ≤ C) hK (by linarith) hA s
  have hlk : (E.q.l₀:ℝ) / E.q.k₀ ≤ stD_KS E.q (E.c * (1 + E.B)) := by
    unfold stD_KS
    have e8 := stD_e8_pos E.q.P
    have : 0 ≤ 144 * (E.c * (1 + E.B)) / stD_e8 E.q.P := by positivity
    have : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
    linarith
  have hl : E.Hp false ≤ E.Hp true := (stD_h (L := E.L) (i := E.j + 1) hE.k0 hE.k1 (stD_l0 hE).1 (stD_gp hE) gp1 hKS hlk).2.1
  -- the potential
  set δ := st_cst (E.fU A) + st_gN γ with hδ
  set v : E.Bp → E.Fld → ℝ := fun B φ => E.php s (st_nb 15 B) φ with hv
  have v0 : ∀ B φ, 0 ≤ v B φ := fun B φ => apply_nonneg _ _
  have hVX : st_VX δ (st_sites X) = fun φ => ∑ B ∈ X, st_Vb δ B φ := by
    have := hE.sc.hj
    funext φ; rw [st_VX_sites (by omega), Finset.sum_apply]
  have sm : ContDiff ℝ ∞ (st_VX δ (st_sites X)) := stD_VX_smooth _ _
  have T1 : ∀ φ, E.Tp s (st_VX δ (st_sites X)) φ ≤ ENNReal.ofReal (∑ B ∈ X, E.g ^ (4 / 5 : ℝ) * (1 + v B φ) ^ 2) := fun φ => by
    rw [hVX]
    refine (stD_T_sum _ X (fun B _ => stD_VX_smooth δ (st_bl B)) φ).2.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun B _ => by positivity)]
    refine sum_le_sum fun B _ => ?_
    refine ((((h1 s).2 δ φ).2.2.2.2 (fun x => by simp [hδ, st_cst, st_gN])).2 B).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hdN (sq_nonneg _)
  set θ := 2 * E.g ^ (3 / 10 : ℝ) with hθ
  have g3 : 0 ≤ E.g ^ (3 / 10 : ℝ) := by positivity
  have g45 : E.g ^ (4 / 5 : ℝ) = E.g ^ (1 / 2 : ℝ) * E.g ^ (3 / 10 : ℝ) := by rw [← Real.rpow_add hg]; norm_num
  have g12 : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have g12' : 0 ≤ E.g ^ (1 / 2 : ℝ) := by positivity
  have g45' : E.g ^ (4 / 5 : ℝ) ≤ E.g ^ (3 / 10 : ℝ) := by rw [g45]; exact mul_le_of_le_one_left g3 g12
  set P : E.Fld → ℝ := fun φ => ∏ B ∈ X, Real.exp (θ * (1 + v B φ) ^ 2) with hP
  have P0 : ∀ φ, 0 ≤ P φ := fun φ => prod_nonneg fun B _ => (Real.exp_pos _).le
  have hPe : ∀ φ, P φ = Real.exp (∑ B ∈ X, θ * (1 + v B φ) ^ 2) := fun φ => (Real.exp_sum _ _).symm
  have S0 : ∀ φ, 0 ≤ ∑ B ∈ X, E.g ^ (4 / 5 : ℝ) * (1 + v B φ) ^ 2 := fun φ => sum_nonneg fun B _ => by positivity
  -- the two exponentials
  have G1 : ∀ φ, E.Tp s (fun φ => Complex.exp (st_VX δ (st_sites X) φ)) φ ≤ ENNReal.ofReal (P φ) := fun φ => by
    refine (norm_T_exp _ sm φ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (T1 φ))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hPe]; refine Real.exp_le_exp.2 ?_
    have e1 := Complex.re_le_norm (st_VX δ (st_sites X) φ)
    have e2 := ENNReal.toReal_le_of_le_ofReal (S0 φ) (T1 φ)
    have e3 : ∑ B ∈ X, E.g ^ (4 / 5 : ℝ) * (1 + v B φ) ^ 2 ≤ ∑ B ∈ X, θ * (1 + v B φ) ^ 2 := sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    unfold st_Env.Tp at e2
    linarith
  have G2 : ∀ φ, E.Tp s (fun φ => Complex.exp (st_VX δ (st_sites X) φ) - 1) φ ≤ ENNReal.ofReal (E.g ^ (1 / 2 : ℝ) * X.card * P φ) := fun φ => by
    refine (stD_T_exp_one _ sm φ (S0 φ) (T1 φ)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : ∑ B ∈ X, E.g ^ (4 / 5 : ℝ) * (1 + v B φ) ^ 2 ≤ E.g ^ (1 / 2 : ℝ) * X.card * Real.exp (∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2) := by
      calc _ ≤ ∑ B ∈ X, E.g ^ (1 / 2 : ℝ) * Real.exp (∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2) := by
            refine sum_le_sum fun B hB => ?_
            rw [g45, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ g12'
            have e2 : E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2 ≤ ∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2 :=
              single_le_sum (f := fun B => E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2) (fun B _ => by positivity) hB
            linarith [Real.add_one_le_exp (∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2)]
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have e3 : ∑ B ∈ X, E.g ^ (4 / 5 : ℝ) * (1 + v B φ) ^ 2 ≤ ∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2 := sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_right g45' (sq_nonneg _)
    calc _ ≤ E.g ^ (1 / 2 : ℝ) * X.card * Real.exp (∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2) * Real.exp (∑ B ∈ X, E.g ^ (3 / 10 : ℝ) * (1 + v B φ) ^ 2) := by
          refine mul_le_mul e1 (Real.exp_le_exp.2 e3) (Real.exp_pos _).le (by positivity)
      _ = _ := by
          rw [hPe, mul_assoc, ← Real.exp_add, ← sum_add_distrib]; congr 2; refine sum_congr rfl fun B _ => ?_; rw [hθ]; ring
  -- the regulator
  have t1 := stD_gpow (a := 16) (x := 3 / 10) (y := 0) hg hg1 hK (by linarith) (by norm_num)
  have t2 := stD_gpow (a := 32 * stD_C5 E.q.P ^ 2) (x := 3 / 10) (y := 0) hg hg1 hK (by linarith) (by norm_num)
  have t3 := stD_gpow (a := 8 * stD_C5 E.q.P ^ 2 / E.q.κ) (x := 3 / 10) (y := 0) hg hg1 hK (by linarith) (by norm_num)
  rw [Real.rpow_zero] at t1 t2 t3
  rw [div_mul_eq_mul_div, div_le_one hκ] at t3
  have hθ8 : θ ≤ 1 / 8 := by linarith
  have e2 : Real.exp (1 / 8) ≤ 2 := by
    have : Real.exp (1 / 8) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at this
  have main : ∀ (H : E.Fn), ContDiff ℝ ∞ H → ∀ a : ℝ, 0 ≤ a → (∀ φ, E.Tp s H φ ≤ ENNReal.ofReal (a * P φ)) →
      E.Bdp s (a * (M * 2 ^ X.card)) 1 X (fun φ => H φ * F φ) := by
    intro H hH a ha hHb
    have T3 : ∀ φ, E.Tp s (fun φ => H φ * F φ) φ ≤ ENNReal.ofReal (a * P φ) * E.Tp s F φ := fun φ =>
      (norm_T_mul_le _ hH hF φ).trans (mul_le_mul_left (hHb φ) _)
    cases s
    · simp only [st_Env.Bdp, Bool.false_eq_true, ite_false] at hB ⊢
      refine (T3 0).trans ((mul_le_mul_right hB _).trans ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg ha (P0 0))]
      refine ENNReal.ofReal_le_ofReal ?_
      have : P 0 ≤ 2 ^ X.card := by
        rw [← prod_const]
        refine prod_le_prod₀ (fun B _ => (Real.exp_pos _).le) fun B _ => ?_
        refine le_trans (Real.exp_le_exp.2 ?_) e2
        have : v B 0 = 0 := map_zero _
        rw [this]; linarith
      calc _ ≤ a * 2 ^ X.card * M := by gcongr
        _ = _ := by ring
    · simp only [st_Env.Bdp, ite_true, st_Env.Bap] at hB ⊢
      intro φ
      refine (T3 φ).trans ((mul_le_mul_right (hB φ) _).trans ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg ha (P0 φ))]
      refine ENNReal.ofReal_le_ofReal ?_
      have : P φ * E.Rp true (1 / 2) X φ ≤ 2 ^ X.card * E.Rp true 1 X φ := by
        rw [stD_Rp_true, stD_Rp_true, hP, ← prod_mul_distrib, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun B _ => by positivity) fun B _ => ?_
        exact stD_room hE hθ8 (by positivity) (by linarith) (by linarith) gp1 hl B φ
      calc _ = a * M * (P φ * E.Rp true (1 / 2) X φ) := by ring
        _ ≤ a * M * (2 ^ X.card * E.Rp true 1 X φ) := by gcongr
        _ = _ := by ring
  have r1 := main _ (Complex.contDiff_exp.comp sm) 1 zero_le_one (fun φ => by rw [one_mul]; exact G1 φ)
  have r2 := main _ ((Complex.contDiff_exp.comp sm).sub contDiff_const) (E.g ^ (1 / 2 : ℝ) * X.card) (by positivity) G2
  rw [one_mul] at r1
  refine ⟨r1, ?_⟩
  have e : C_e E * M * X.card * 2 ^ X.card = E.g ^ (1 / 2 : ℝ) * X.card * (M * 2 ^ X.card) := by unfold C_e; ring
  rw [e]; exact r2
end
end Rg
