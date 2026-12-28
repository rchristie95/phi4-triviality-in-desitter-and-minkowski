import FixedCoupling.RgFlB8
import FixedCoupling.RgConv
/-!
# Package F5c, part 1: large fields in the activities, (rbX)

`𝒱₀(b) = (G/4) ∑_{x∈b} q_M(φ_x)`, `M = δ g^{-1/4} L^{-j}`. From `‖K‖ ≤ C₁ g³` alone, for every connected `X` and every field:
* `flB_Kt`: `‖K(X)‖_ℓ(φ) ≤ C g³ A(X) (1+ξ_X)⁹ exp(½ ∑ D_b²)`;
* `flB_rbX`: `‖K(X)‖_ℓ(φ) e^{𝒱₀(X)} ≤ C e^{|X|} A(X) m(ξ_{b*}) exp(½ ∑ D_b²)`, `b*` the block of `X` with the largest `ξ_b`,
  `m(ξ) = min(g³(1+ξ)⁹, g^{3/4})`. The base of the exponential in `|X|` is `e`; it does not depend on any constant.
The condition on `δ` is `6 δ² k₀² ≤ κ₀`.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg

noncomputable def flB_Q {L N j : ℕ} [NeZero L] (G M : ℝ) (b : st_Blk L N j) (φ : st_Fld L N) : ℝ := G / 4 * ∑ x ∈ st_bl b, conv_q M (φ x)
noncomputable def flB_m (g ξ : ℝ) : ℝ := min (g ^ 3 * (1 + ξ) ^ 9) (g ^ (3 / 4 : ℝ))
noncomputable def flB_rr (c g ξ D : ℝ) : ℝ := min (g ^ 2 * (1 + ξ) ^ 6) (g ^ (1 / 2 : ℝ)) + flB_m g ξ * Real.exp (c * D ^ 2) + g ^ 2 * D ^ 6 +
  min (g * (1 + ξ ^ 2)) (g ^ (1 / 2 : ℝ))
/-- The point `M` where the quartic is replaced. -/
noncomputable def flB_M0 (δ g : ℝ) (L j : ℕ) : ℝ := δ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹

theorem flB_q_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : conv_q M x ≤ 6 * M ^ 2 * x ^ 2 := by
  rcases le_total |x| M with h | h
  · rw [conv_q_mid h]
    have : x ^ 2 ≤ M ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
    nlinarith [sq_nonneg x, sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg x)]
  · rw [conv_q_out hM h]
    nlinarith [mul_nonneg (pow_nonneg hM 3) (by linarith : 0 ≤ 8 * |x| - 3 * M)]

section
variable {L N j : ℕ} [NeZero L] {q : st_Prm} {g G δ : ℝ}
theorem flB_Q_nonneg (hG : 0 ≤ G) (M : ℝ) (b : st_Blk L N j) (φ : st_Fld L N) : 0 ≤ flB_Q G M b φ :=
  mul_nonneg (by linarith) (sum_nonneg fun x _ => conv_q_nonneg M (φ x))

theorem flB_h_eq (hk : 0 < q.k₀) (hg : 0 < g) : ((st_h q.k₀ L j g : ℝ≥0) : ℝ) = q.k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  exact Real.coe_toNNReal _ (by positivity)
theorem flB_l_eq : ((mom_l q.l₀ L j : ℝ≥0) : ℝ) = q.l₀ * ((L : ℝ) ^ j)⁻¹ := by simp [mom_l, div_eq_mul_inv]

theorem flB_g4 (hg : 0 < g) : (g ^ (-1 / 4 : ℝ)) ^ 4 = g⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num [Real.rpow_neg_one]

/-- `𝒱₀(b) ≤ 6 δ² k₀²` times the average of `(φ/𝔥)²`. -/
theorem flB_Q_avg (hj : j ≤ N) (hk : 0 < q.k₀) (hg : 0 < g) (hG0 : 0 ≤ G) (hG : G ≤ 4 * g) (hδ : 0 ≤ δ) (b : st_Blk L N j) (φ : st_Fld L N) :
    flB_Q G (flB_M0 δ g L j) b φ ≤ 6 * δ ^ 2 * q.k₀ ^ 2 * norm_avg (st_bl b) (st_h q.k₀ L j g) φ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hR : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hx : 0 < g ^ (-1 / 4 : ℝ) := by positivity
  have h4 := flB_g4 hg
  have hM : 0 ≤ flB_M0 δ g L j := by unfold flB_M0; positivity
  have hS : 0 ≤ ∑ x ∈ st_bl b, φ x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have e : norm_avg (st_bl b) (st_h q.k₀ L j g) φ = (∑ x ∈ st_bl b, φ x ^ 2) / (q.k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹) ^ 2 / ((L : ℝ) ^ j) ^ 4 := by
    rw [norm_avg, stD_card hj, flB_h_eq hk hg]; push_cast; simp only [div_pow, sum_div]
  calc flB_Q G (flB_M0 δ g L j) b φ ≤ G / 4 * ∑ x ∈ st_bl b, 6 * flB_M0 δ g L j ^ 2 * φ x ^ 2 := by
        unfold flB_Q; gcongr with x _; exact flB_q_le hM _
    _ = G * (3 / 2 * flB_M0 δ g L j ^ 2 * ∑ x ∈ st_bl b, φ x ^ 2) := by rw [← mul_sum]; ring
    _ ≤ 4 * g * (3 / 2 * flB_M0 δ g L j ^ 2 * ∑ x ∈ st_bl b, φ x ^ 2) := by gcongr
    _ = _ := by
        rw [e]; unfold flB_M0
        have hg' : g * (g ^ (-1 / 4 : ℝ)) ^ 4 = 1 := by rw [h4]; exact mul_inv_cancel₀ hg.ne'
        generalize g ^ (-1 / 4 : ℝ) = y at hx hg'
        generalize (L : ℝ) ^ j = R at hR
        generalize ∑ x ∈ st_bl b, φ x ^ 2 = s
        field_simp
        linear_combination 12 * δ ^ 2 * s * hg'

/-- `𝒱₀(b) ≤ 1` for a small field. -/
theorem flB_Q_small (hj : j ≤ N) (hg : 0 < g) (hG0 : 0 ≤ G) (hG : G ≤ 4 * g) (hδ : 0 ≤ δ) (hl : 0 < q.l₀) (b : st_Blk L N j) (φ : st_Fld L N) {ξ : ℝ}
    (h0 : 0 ≤ ξ) (hξ : (q.l₀ : ℝ) * ξ ≤ g ^ (-1 / 4 : ℝ)) (h : ∀ x ∈ st_bl b, |φ x| ≤ mom_l q.l₀ L j * ξ) : flB_Q G (flB_M0 δ g L j) b φ ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hR : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hM : 0 ≤ flB_M0 δ g L j := by unfold flB_M0; positivity
  have h4 := flB_g4 hg
  have h1 : ∀ x ∈ st_bl b, conv_q (flB_M0 δ g L j) (φ x) ≤ g⁻¹ / ((L : ℝ) ^ j) ^ 4 := fun x hx => by
    refine (conv_q_le_pow hM _).trans ?_
    rw [show φ x ^ 4 = |φ x| ^ 4 by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    have : |φ x| ≤ g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹ := (h x hx).trans (by
      rw [flB_l_eq, mul_right_comm]; gcongr)
    calc _ ≤ (g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹) ^ 4 := by gcongr
      _ = _ := by rw [mul_pow, h4, inv_pow]; rfl
  calc flB_Q G (flB_M0 δ g L j) b φ ≤ G / 4 * ((st_bl b).card • (g⁻¹ / ((L : ℝ) ^ j) ^ 4)) := by
        unfold flB_Q; gcongr; exact sum_le_card_nsmul _ _ _ h1
    _ = G / 4 * g⁻¹ := by rw [stD_card hj, nsmul_eq_mul]; push_cast; field_simp
    _ ≤ 4 * g / 4 * g⁻¹ := by gcongr
    _ = 1 := by field_simp

/-- `∑_{b∈X} D_b²`. -/
noncomputable def flB_DD (q : st_Prm) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : ℝ :=
  ∑ b ∈ X, norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2
noncomputable def flB_ξ (q : st_Prm) (b : st_Blk L N j) (φ : st_Fld L N) : ℝ := norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ
noncomputable def flB_ξX (q : st_Prm) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : ℝ := norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_sq X) φ

theorem flB_RcG (hκ : 0 ≤ q.κ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : st_RcG q g 1 X φ =
    Real.exp (1 / 2 * flB_DD q X φ - q.κ * ∑ b ∈ X, norm_avg (st_bl b) (st_h q.k₀ L j g) φ) := by
  rw [st_RcG, norm_cG_eq]; simp [flB_DD]

/-- **(typ) for `K`.** -/
theorem flB_Kt (hk : 0 < q.k₀) (hκ : 0 ≤ q.κ) (hl : 0 < q.l₀) (hρ : 0 < q.ρ) (hg : 0 < g) (hlh : mom_l q.l₀ L j ≤ st_h q.k₀ L j g) {X : Finset (st_Blk L N j)} {F : st_Fn L N} (hs' : ContDiff ℝ ∞ F)
    (hY : norm_Dep F (st_sq X)) {C₁ : ℝ} (hC : 0 ≤ C₁) (hB : flB_Bd q g (C₁ * g ^ 3) X F) (φ : st_Fld L N) :
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ ≤
      ENNReal.ofReal (C₁ * (1 + (q.l₀ / q.k₀) ^ 9) * g ^ 3 * st_A q 1 X * (1 + flB_ξX q X φ) ^ 9 * Real.exp (1 / 2 * flB_DD q X φ)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne hl.ne' (NeZero.ne L) j
  have hh0 : st_h q.k₀ L j g ≠ 0 := by
    intro h; have := flB_h_eq (L := L) (j := j) hk hg; rw [h] at this
    have : 0 < q.k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹ := by positivity
    simp_all
  have hA : 0 < st_A q 1 X := stH_A_pos hρ 1 X
  have hD : 0 ≤ flB_DD q X φ := sum_nonneg fun _ _ => sq_nonneg _
  have hξ : 0 ≤ flB_ξX q X φ := apply_nonneg _ _
  set M := C₁ * g ^ 3 with hM
  have M0 : 0 ≤ M := by positivity
  set e := Real.exp (1 / 2 * flB_DD q X φ) with he
  have e1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have t0 : norm_T (st_Ph q N j (mom_l q.l₀ L j)) F 0 ≤ ENNReal.ofReal (M * st_A q 1 X) := by
    refine (hB 0).1.trans (le_of_eq ?_)
    rw [st_RG, norm_G]; simp
  have t1 : ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (st_Ph q N j (st_h q.k₀ L j g)) F (t • φ) ≤ ENNReal.ofReal (g ^ (-(9 / 4) : ℝ) * M * (st_A q 1 X * e)) := by
    refine iSup₂_le fun t ht => (hB (t • φ)).2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [flB_RcG hκ]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le) (by positivity)
    have a1 : flB_DD q X (t • φ) ≤ flB_DD q X φ := sum_le_sum fun b _ => by
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht.1]
      have := apply_nonneg (norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b)) φ
      exact pow_le_pow_left₀ (mul_nonneg ht.1 this) (mul_le_of_le_one_left this ht.2) 2
    have a2 : 0 ≤ q.κ * ∑ b ∈ X, norm_avg (st_bl b) (st_h q.k₀ L j g) (t • φ) := mul_nonneg hκ (sum_nonneg fun b _ => norm_avg_nonneg _ _ _)
    linarith
  have r : ((mom_l q.l₀ L j / st_h q.k₀ L j g : ℝ≥0) : ℝ≥0∞) ^ 9 = ENNReal.ofReal ((q.l₀ / q.k₀) ^ 9 * g ^ (9 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [NNReal.coe_div, flB_h_eq hk hg, flB_l_eq]
    have e1 : g ^ (9 / 4 : ℝ) = ((g ^ (-1 / 4 : ℝ))⁻¹) ^ 9 := by
      rw [← Real.rpow_neg hg.le, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
    rw [e1, ← mul_pow]; congr 1; field_simp
  have hgg : g ^ (9 / 4 : ℝ) * g ^ (-(9 / 4) : ℝ) = 1 := by rw [← Real.rpow_add hg]; norm_num
  refine (norm_interp_Y hh0 hl0 hlh le_rfl q.P 9 hs' hY φ).trans ?_
  rw [r]
  have e3 : (1 + ENNReal.ofReal (norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_sq X) φ)) = ENNReal.ofReal (1 + flB_ξX q X φ) := by
    rw [ENNReal.ofReal_add zero_le_one hξ, ENNReal.ofReal_one]; rfl
  rw [e3]
  refine (mul_le_mul_right (add_le_add t0 (mul_le_mul_right t1 _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have s1 : M * st_A q 1 X ≤ M * st_A q 1 X * e := le_mul_of_one_le_right (by positivity) e1
  calc _ = (1 + flB_ξX q X φ) ^ 9 * (M * st_A q 1 X + (q.l₀ / q.k₀) ^ 9 * (g ^ (9 / 4 : ℝ) * g ^ (-(9 / 4) : ℝ)) * M * (st_A q 1 X * e)) := by ring
    _ ≤ (1 + flB_ξX q X φ) ^ 9 * (M * st_A q 1 X * e + (q.l₀ / q.k₀) ^ 9 * 1 * M * (st_A q 1 X * e)) := by rw [hgg]; gcongr
    _ = _ := by rw [hM]; ring

/-- The constant of (rbX). -/
noncomputable def flB_CX (q : st_Prm) (C₁ : ℝ) : ℝ := C₁ * (1 + (q.l₀ / q.k₀) ^ 9) * (1 + sob_C q.P) ^ 9 + C₁ * (1 + (q.l₀ : ℝ) ^ 9)

theorem flB_rbX_sum (hj : j ≤ N) (hk : 0 < q.k₀) (hκ : 6 * δ ^ 2 * q.k₀ ^ 2 ≤ q.κ) (hl : 0 < q.l₀) (hρ : 0 < q.ρ) (hδ : 0 ≤ δ) (hg : 0 < g) (hG0 : 0 ≤ G)
    (hG : G ≤ 4 * g) (hlh : mom_l q.l₀ L j ≤ st_h q.k₀ L j g) {X : Finset (st_Blk L N j)} {F : st_Fn L N} (hs' : ContDiff ℝ ∞ F)
    (hY : norm_Dep F (st_sq X)) {C₁ : ℝ} (hC : 0 ≤ C₁) (hB : flB_Bd q g (C₁ * g ^ 3) X F) (φ : st_Fld L N) {b : st_Blk L N j}
    (hbm : ∀ b' ∈ X, flB_ξ q b' φ ≤ flB_ξ q b φ) :
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, flB_Q G (flB_M0 δ g L j) b φ)) ≤
      ENNReal.ofReal (flB_CX q C₁ * Real.exp X.card * st_A q 1 X * flB_m g (flB_ξ q b φ) * Real.exp (1 / 2 * flB_DD q X φ)) := by
  have hκ0 : 0 ≤ q.κ := le_trans (by positivity) hκ
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne hl.ne' (NeZero.ne L) j
  have hh0 : st_h q.k₀ L j g ≠ 0 := fun h => hl0 (le_antisymm (h ▸ hlh) zero_le)
  have hA : 0 < st_A q 1 X := stH_A_pos hρ 1 X
  have hS : 0 < sob_C q.P := sob_C_pos q.P
  have hl' : (0 : ℝ) < q.l₀ := hl
  set ξ := flB_ξ q b φ with hξd
  have hξ : 0 ≤ ξ := apply_nonneg _ _
  set 𝒱 := ∑ b ∈ X, flB_Q G (flB_M0 δ g L j) b φ with h𝒱
  set e := Real.exp (1 / 2 * flB_DD q X φ) with he
  have g34 : g ^ (-(9 / 4) : ℝ) * g ^ 3 = g ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hg]; norm_num
  have X1 : 1 ≤ Real.exp (X.card : ℝ) := Real.one_le_exp (by positivity)
  -- the bound at `𝔥`
  have hb1 : norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ * ENNReal.ofReal (Real.exp 𝒱) ≤ ENNReal.ofReal (C₁ * g ^ (3 / 4 : ℝ) * st_A q 1 X * e) := by
    have hV : 𝒱 ≤ q.κ * ∑ b ∈ X, norm_avg (st_bl b) (st_h q.k₀ L j g) φ := by
      rw [h𝒱, mul_sum]
      exact sum_le_sum fun b _ => (flB_Q_avg hj hk hg hG0 hG hδ b φ).trans (mul_le_mul_of_nonneg_right hκ (norm_avg_nonneg _ _ _))
    refine (mul_le_mul_left ((norm_T_mono_Phi hh0 hl0 hlh le_rfl q.P F φ).trans (hB φ).2) _).trans ?_
    rw [← ENNReal.ofReal_mul (by have := (stH_RcG_pos (q := q) g 1 X φ).le; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [flB_RcG hκ0]
    calc _ = C₁ * (g ^ (-(9 / 4) : ℝ) * g ^ 3) * st_A q 1 X * (Real.exp (1 / 2 * flB_DD q X φ - q.κ * ∑ b ∈ X, norm_avg (st_bl b) (st_h q.k₀ L j g) φ) * Real.exp 𝒱) := by ring
      _ ≤ _ := by
        rw [g34, ← Real.exp_add, he]
        have : 0 ≤ g ^ (3 / 4 : ℝ) := by positivity
        gcongr; linarith
  by_cases hs : (q.l₀ : ℝ) * ξ ≤ g ^ (-1 / 4 : ℝ)
  · -- small field
    have hV : 𝒱 ≤ X.card := by
      have : ∀ b' ∈ X, flB_Q G (flB_M0 δ g L j) b' φ ≤ 1 := fun b' hb' => by
        have m := hbm b' hb'
        have m0 : 0 ≤ flB_ξ q b' φ := apply_nonneg _ _
        exact flB_Q_small hj hg hG0 hG hδ hl b' φ m0 ((mul_le_mul_of_nonneg_left m hl'.le).trans hs) fun x hx =>
          norm_abs_le_PhiY hl0 q.P φ (stD_bl_nb b' (k := 16) (by norm_num) hx)
      calc 𝒱 ≤ X.card • (1 : ℝ) := sum_le_card_nsmul _ _ _ this
        _ = _ := by simp
    have hgl : flB_ξX q X φ ≤ sob_C q.P * ξ :=
      sob_gluing (R := L ^ j) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j) q.P 15 st_co X hl0 φ hξ fun b' hb' => hbm b' hb'
    have hξX : 0 ≤ flB_ξX q X φ := apply_nonneg _ _
    have hb2 : norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ * ENNReal.ofReal (Real.exp 𝒱) ≤
        ENNReal.ofReal (C₁ * (1 + (q.l₀ / q.k₀) ^ 9) * (1 + sob_C q.P) ^ 9 * Real.exp X.card * st_A q 1 X * (g ^ 3 * (1 + ξ) ^ 9) * e) := by
      refine (mul_le_mul_left (flB_Kt hk hκ0 hl hρ hg hlh hs' hY hC hB φ) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 : 1 + flB_ξX q X φ ≤ (1 + sob_C q.P) * (1 + ξ) := by nlinarith [mul_nonneg hS.le hξ]
      have k2 : (1 + flB_ξX q X φ) ^ 9 ≤ (1 + sob_C q.P) ^ 9 * (1 + ξ) ^ 9 := by rw [← mul_pow]; gcongr
      calc _ ≤ C₁ * (1 + (q.l₀ / q.k₀) ^ 9) * g ^ 3 * st_A q 1 X * ((1 + sob_C q.P) ^ 9 * (1 + ξ) ^ 9) * e * Real.exp X.card := by gcongr
        _ = _ := by ring
    have a1 : 0 ≤ C₁ * (1 + (q.l₀ / q.k₀) ^ 9) * (1 + sob_C q.P) ^ 9 := by positivity
    have a2 : 0 ≤ C₁ * (1 + (q.l₀ : ℝ) ^ 9) := by positivity
    have a3 : 0 ≤ C₁ * (q.l₀ : ℝ) ^ 9 := by positivity
    unfold flB_m
    rcases min_cases (g ^ 3 * (1 + ξ) ^ 9) (g ^ (3 / 4 : ℝ)) with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
    · refine hb2.trans (ENNReal.ofReal_le_ofReal ?_)
      unfold flB_CX; gcongr; linarith
    · refine hb1.trans (ENNReal.ofReal_le_ofReal ?_)
      have : C₁ ≤ flB_CX q C₁ * Real.exp X.card := (by unfold flB_CX; linarith : C₁ ≤ flB_CX q C₁).trans
        (le_mul_of_one_le_right (by unfold flB_CX; positivity) X1)
      calc C₁ * g ^ (3 / 4 : ℝ) * st_A q 1 X * e = C₁ * (st_A q 1 X * g ^ (3 / 4 : ℝ) * e) := by ring
        _ ≤ flB_CX q C₁ * Real.exp X.card * (st_A q 1 X * g ^ (3 / 4 : ℝ) * e) := by gcongr
        _ = _ := by ring
  · -- large field
    push Not at hs
    have hgm : g ^ (3 / 4 : ℝ) ≤ (1 + (q.l₀ : ℝ) ^ 9) * flB_m g ξ := by
      have hg3 : 0 ≤ g ^ 3 * (1 + ξ) ^ 9 := by positivity
      have hl9 : 0 ≤ (q.l₀ : ℝ) ^ 9 := by positivity
      have h34 : 0 ≤ g ^ (3 / 4 : ℝ) := by positivity
      unfold flB_m
      rcases min_cases (g ^ 3 * (1 + ξ) ^ 9) (g ^ (3 / 4 : ℝ)) with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
      · have e1 : g ^ (-(9 / 4) : ℝ) = (g ^ (-1 / 4 : ℝ)) ^ 9 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
        rw [← g34, e1]
        have : (g ^ (-1 / 4 : ℝ)) ^ 9 ≤ ((q.l₀ : ℝ) * ξ) ^ 9 := by gcongr
        calc _ ≤ ((q.l₀ : ℝ) * ξ) ^ 9 * g ^ 3 := by gcongr
          _ = (q.l₀ : ℝ) ^ 9 * (g ^ 3 * ξ ^ 9) := by ring
          _ ≤ (q.l₀ : ℝ) ^ 9 * (g ^ 3 * (1 + ξ) ^ 9) := by gcongr; linarith
          _ ≤ _ := by nlinarith
      · nlinarith
    refine hb1.trans (ENNReal.ofReal_le_ofReal ?_)
    have m0 : 0 ≤ flB_m g ξ := by unfold flB_m; positivity
    have c0 : C₁ * (1 + (q.l₀ : ℝ) ^ 9) ≤ flB_CX q C₁ * Real.exp X.card := (by
      unfold flB_CX; have : 0 ≤ C₁ * (1 + (q.l₀ / q.k₀) ^ 9) * (1 + sob_C q.P) ^ 9 := by positivity
      linarith : C₁ * (1 + (q.l₀ : ℝ) ^ 9) ≤ flB_CX q C₁).trans (le_mul_of_one_le_right (by unfold flB_CX; positivity) X1)
    calc _ ≤ C₁ * ((1 + (q.l₀ : ℝ) ^ 9) * flB_m g ξ) * st_A q 1 X * e := by gcongr
      _ = C₁ * (1 + (q.l₀ : ℝ) ^ 9) * (st_A q 1 X * flB_m g ξ * e) := by ring
      _ ≤ flB_CX q C₁ * Real.exp X.card * (st_A q 1 X * flB_m g ξ * e) := by gcongr
      _ = _ := by ring

/-- **(rbX).** For an activity with the norm `C₁ g³` use `flB_Bd_of`. As only bounds at `X` enter, it holds for differences `K - K̄` too, with
their constants in the place of `C₁`; the constant `flB_CX q C₁` is linear in `C₁`. -/
theorem flB_rbX (hj : j ≤ N) (hk : 0 < q.k₀) (hκ : 6 * δ ^ 2 * q.k₀ ^ 2 ≤ q.κ) (hl : 0 < q.l₀) (hρ : 0 < q.ρ) (hδ : 0 ≤ δ) (hg : 0 < g) (hG0 : 0 ≤ G)
    (hG : G ≤ 4 * g) (hlh : mom_l q.l₀ L j ≤ st_h q.k₀ L j g) {X : Finset (st_Blk L N j)} (hX : X.Nonempty) {F : st_Fn L N} (hs' : ContDiff ℝ ∞ F)
    (hY : norm_Dep F (st_sq X)) {C₁ : ℝ} (hC : 0 ≤ C₁) (hB : flB_Bd q g (C₁ * g ^ 3) X F) (φ : st_Fld L N) :
    ∃ b ∈ X, (∀ b' ∈ X, flB_ξ q b' φ ≤ flB_ξ q b φ) ∧
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, flB_Q G (flB_M0 δ g L j) b φ)) ≤
      ENNReal.ofReal (flB_CX q C₁ * Real.exp X.card * st_A q 1 X * flB_m g (flB_ξ q b φ) * Real.exp (1 / 2 * flB_DD q X φ)) := by
  obtain ⟨b, hb, hm⟩ := X.exists_max_image (fun b => flB_ξ q b φ) hX
  exact ⟨b, hb, hm, flB_rbX_sum hj hk hκ hl hρ hδ hg hG0 hG hlh hs' hY hC hB φ hm⟩
end
end Rg
