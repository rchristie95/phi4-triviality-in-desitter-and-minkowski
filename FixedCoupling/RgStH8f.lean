import FixedCoupling.RgStH8e
/-!
# Package 8, file 8f: Maps 4 to 6 do not change the part of first order in `K⁽²⁾`, up to a power of `g` (`stH_err`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_K2ok_l (hE : E.Ok) {l l' : ℝ} {k : E.Act} (H : E.K2ok l k) (h : l ≤ l') (h' : l' ≤ E.e * E.g ^ (9 / 4 : ℝ)) : E.K2ok l' k := by
  refine ⟨H.adm, H.l0.trans h, h', fun X hX s φ => (H.bd X hX s φ).trans (ENNReal.ofReal_le_ofReal ?_), H.z⟩
  have a : 0 ≤ st_A E.q (1 - 1 / 2500) X := (stH_A_pos hE.ρ0 _ _).le
  have b : 0 ≤ E.R s 1 X φ := (stH_R_pos s 1 X φ).le
  have d := hE.c1
  have c : E.lam s l ≤ E.lam s l' := by
    rw [stH_lam_mul s l, stH_lam_mul s l']; exact mul_le_mul_of_nonneg_right h (stH_lam_nn hE s zero_le_one)
  gcongr
theorem stH_Lin_ok (hE : E.Ok) (hj : 1 ≤ E.j) {F : E.Act} (hF : st_Adm F) (hb : ∀ X, Conn E.G X → ∀ s, E.Ba s (E.c * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (F X))
    {z : ℂ} (h1 : ‖z‖ ≤ E.e * E.g ^ (9 / 4 : ℝ)) : E.K2ok ‖z‖ (z • F) := by
  refine ⟨stH_adm_smul _ hF, norm_nonneg _, h1, fun X hX s φ => ?_, fun h => by omega⟩
  refine (stH_T_cmul (hF.smooth X hX) z (hb X hX s φ)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [stH_lam_mul s ‖z‖]; ring
/-- The radius in `t`. -/
noncomputable def stH_r (E : st_Env) : ℝ := E.g ^ (11 / 4 : ℝ)
noncomputable def stH_dh (C : ℝ) (_ : st_Prm) (L : ℕ) (_ _ e _ B : ℝ) : ℝ :=
  min ((1 / (4 * (1 + |C|) * (1 + |B|) ^ 6 * (1 + (L:ℝ)))) ^ 4) (if 0 < e then e ^ 2 else 1)
theorem stH_dh_pos : ∀ (C : ℝ) (q : st_Prm) (L : ℕ) (Cp c e r B : ℝ), 0 < stH_dh C q L Cp c e r B := fun C _ L _ _ e _ B => by
  unfold stH_dh; refine lt_min (by positivity) ?_; split_ifs <;> positivity
theorem stH_dh_use (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (hg : E.g ≤ stH_dh C E.q E.L E.Cp E.c E.e E.r E.B) : stH_r E ≤ E.e * E.g ^ (9 / 4 : ℝ) ∧
    ∀ s : Bool, C * (E.ep s ^ 3 + E.ep s * E.lam s (stH_r E)) * (stH_r E)⁻¹ ≤ (E.L : ℝ)⁻¹ * E.lam s 1 ∧
      C * (E.ep s ^ 3 + E.lam s (stH_r E)) ^ (3 / 2 : ℝ) * (stH_r E)⁻¹ ≤ (E.L : ℝ)⁻¹ * E.lam s 1 := by
  have hB := hE.B1; have h0 := hE.g0; have g1 := hE.g1; have he := hE.e0
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  obtain ⟨hg1, hg2⟩ := le_min_iff.1 hg
  rw [ite_eq_left he] at hg2
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith : 0 < E.B)] at hg1
  have gg : ∀ x y : ℝ, E.g ^ x * E.g ^ y = E.g ^ (x + y) := fun x y => (Real.rpow_add h0 _ _).symm
  have r0 : 0 < stH_r E := by unfold stH_r; positivity
  set b := 1 + E.B with hb
  have b1 : 1 ≤ b := by linarith
  set y := E.g ^ (1 / 4 : ℝ) with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := Real.rpow_le_one h0.le g1 (by norm_num)
  have hy4 : y ≤ 1 / (4 * (1 + C) * b ^ 6 * (1 + (E.L:ℝ))) := by
    refine (Real.rpow_le_rpow h0.le hg1 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨?_, fun s => ?_⟩
  · have : E.g ^ (1 / 2 : ℝ) ≤ E.e := by
      calc E.g ^ (1 / 2 : ℝ) ≤ (E.e ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow h0.le hg2 (by norm_num)
        _ = E.e := by rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
    calc stH_r E = E.g ^ (1 / 2 : ℝ) * E.g ^ (9 / 4 : ℝ) := by rw [gg, stH_r]; norm_num
      _ ≤ _ := by gcongr
  · have hΛ := stH_lam_nn hE s zero_le_one
    have hl := stH_lam_mul (E := E) s (stH_r E)
    have ep0 := (stG_ep_pos hE s).le
    set Λ := E.lam s 1 with hΛ'
    have e1 : E.ep s ≤ b * y := stG_ep_le hE s
    have e3 : E.ep s ^ 3 ≤ b ^ 3 * y * (stH_r E * Λ) := by
      rw [hΛ']; unfold st_Env.ep st_Env.lam stH_r
      split_ifs
      · have p : 1 + E.B * E.g ^ (1 / 2 : ℝ) ≤ b := by
          have : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le g1 (by norm_num)
          rw [hb]; nlinarith
        have q : (E.g ^ (1 / 4 : ℝ)) ^ 3 = y * (E.g ^ (11 / 4 : ℝ) * (E.g ^ (-(9 / 4) : ℝ) * 1)) := by
          rw [mul_one, gg, hy, gg, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
        rw [mul_pow, q]
        calc _ ≤ y * (E.g ^ (11 / 4 : ℝ) * (E.g ^ (-(9 / 4) : ℝ) * 1)) * b ^ 3 := by gcongr
          _ = _ := by ring
      · have q : E.g ^ 3 = y * E.g ^ (11 / 4 : ℝ) := by rw [hy, gg, ← Real.rpow_natCast]; norm_num
        rw [mul_pow, q, mul_one]; exact le_of_eq (by ring)
    have l1 : stH_r E * Λ ≤ y ^ 2 := by
      have q : y ^ 2 = E.g ^ (1 / 2 : ℝ) := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
      rw [q, hΛ']; unfold st_Env.lam stH_r
      split_ifs
      · rw [mul_one, gg]; norm_num
      · rw [mul_one]; exact Real.rpow_le_rpow_of_exponent_ge h0 g1 (by norm_num)
    rw [hl]
    set z := stH_r E * Λ with hz
    have z0 : 0 ≤ z := by positivity
    have fin : ∀ M, M ≤ 4 * b ^ 6 * y * z → C * M * (stH_r E)⁻¹ ≤ (E.L : ℝ)⁻¹ * Λ := fun M hM => by
      have h5 : 4 * C * b ^ 6 * y ≤ (E.L : ℝ)⁻¹ := by
        rw [le_div_iff₀ (by positivity)] at hy4
        rw [← one_div, le_div_iff₀ hL]
        calc 4 * C * b ^ 6 * y * E.L ≤ 4 * (1 + C) * b ^ 6 * y * (1 + E.L) := by gcongr <;> linarith
          _ = y * (4 * (1 + C) * b ^ 6 * (1 + E.L)) := by ring
          _ ≤ _ := hy4
      calc C * M * (stH_r E)⁻¹ ≤ C * (4 * b ^ 6 * y * z) * (stH_r E)⁻¹ := by gcongr
        _ = 4 * C * b ^ 6 * y * Λ := by rw [hz]; field_simp
        _ ≤ _ := by gcongr
    have b36 : b ^ 3 ≤ b ^ 6 := pow_le_pow_right₀ b1 (by norm_num)
    have b16 : b ≤ b ^ 6 := le_self_pow₀ b1 (by norm_num)
    have b3 : 1 ≤ b ^ 3 := one_le_pow₀ b1
    have yz : 0 ≤ y * z := by positivity
    constructor
    · refine fin _ ?_
      calc E.ep s ^ 3 + E.ep s * z ≤ b ^ 3 * y * z + b * y * z := by gcongr
        _ = (b ^ 3 + b) * (y * z) := by ring
        _ ≤ (4 * b ^ 6) * (y * z) := by gcongr; linarith
        _ = _ := by ring
    · refine fin _ ?_
      have x1 : E.ep s ^ 3 + z ≤ 2 * b ^ 3 * z := by
        have : b ^ 3 * y * z ≤ b ^ 3 * 1 * z := by gcongr
        nlinarith
      have x0 : 0 ≤ E.ep s ^ 3 + z := by positivity
      have x2 : (E.ep s ^ 3 + z) ^ (1 / 2 : ℝ) ≤ 2 * b ^ 3 * y := by
        have : E.ep s ^ 3 + z ≤ (2 * b ^ 3 * y) ^ 2 := by
          calc _ ≤ 2 * b ^ 3 * y ^ 2 := x1.trans (by gcongr)
            _ ≤ (2 * b ^ 3) ^ 2 * y ^ 2 := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
            _ = _ := by ring
        refine (Real.rpow_le_rpow x0 this (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      calc (E.ep s ^ 3 + z) ^ (3 / 2 : ℝ) = (E.ep s ^ 3 + z) * (E.ep s ^ 3 + z) ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg x0 zero_le_one (by norm_num), Real.rpow_one]
        _ ≤ (2 * b ^ 3 * z) * (2 * b ^ 3 * y) := by gcongr
        _ = _ := by ring
end Rg
