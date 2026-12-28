import FixedCoupling.RgSmcC25
import FixedCoupling.RgSmbB6
/-!
# Prop. A, part C26: `χ_x` against `X^{2m+1}` may be replaced by its local average
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg

lemma smc_rep_ar {a s y Cs U R G g th K0 Ct4 M4 : ℝ} {n : ℕ} (a0 : 0 < a) (s1 : 1 ≤ s) (y1 : 1 ≤ y) (Cs0 : 0 ≤ Cs) (K1 : 1 ≤ K0) (G0 : 0 ≤ G) (g0 : 0 ≤ g) (t0 : 0 ≤ th) (R0 : 0 < R) (hU : U ^ n ≤ M4 * y) (U0 : 0 ≤ U) (M0 : 0 ≤ M4)
    (hR : R ^ 2 = 1 / y ^ 8) (hG : G ≤ 9 / y ^ 200) (hg : g ≤ 9 / y ^ 200) (ht : th ≤ 5) (li : (a * s)⁻¹ ≤ K0 * y ^ 51) :
    70000 * Cs ^ 4 * U ^ n / s * (G * (R / a) ^ 2 / s ^ 2 + g + (a * (R / a)) ^ 2 * (g + th)) ≤ 70000 * Cs ^ 4 * M4 * K0 * (9 * K0 ^ 2 + 23) * (a * y ^ 44) := by
  have y0 : 0 < y := by linarith
  have s0 : 0 < s := by linarith
  have li0 : 0 ≤ (a * s)⁻¹ := by positivity
  have e1 : G * (R / a) ^ 2 / s ^ 2 ≤ 9 * K0 ^ 2 * (1 / y ^ 8) := by
    calc _ = G * R ^ 2 * (a * s)⁻¹ ^ 2 := by field_simp
      _ ≤ 9 / y ^ 200 * (1 / y ^ 8) * (K0 * y ^ 51) ^ 2 := by rw [hR]; gcongr
      _ = 9 * K0 ^ 2 * (1 / y ^ 8) * (y ^ 102 / y ^ 200) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 9 * K0 ^ 2 * (1 / y ^ 8) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ y1 (by norm_num)
      _ = _ := by ring
  have g9 : g ≤ 9 * (1 / y ^ 8) := by
    refine hg.trans ?_
    rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ y1 (by norm_num))
  have g9' : g ≤ 9 := hg.trans (div_le_self (by norm_num) (one_le_pow₀ y1))
  have e3 : (a * (R / a)) ^ 2 * (g + th) ≤ 14 * (1 / y ^ 8) := by
    have : a * (R / a) = R := by field_simp
    rw [this, hR, mul_comm]; gcongr; linarith
  have e4 : 1 / s ≤ a * (K0 * y ^ 51) := by
    calc 1 / s = a * (a * s)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  calc _ = 70000 * Cs ^ 4 * U ^ n * (1 / s) * (G * (R / a) ^ 2 / s ^ 2 + g + (a * (R / a)) ^ 2 * (g + th)) := by ring
    _ ≤ 70000 * Cs ^ 4 * (M4 * y) * (a * (K0 * y ^ 51)) * (9 * K0 ^ 2 * (1 / y ^ 8) + 9 * (1 / y ^ 8) + 14 * (1 / y ^ 8)) := by gcongr
    _ = _ := by rw [show y ^ 51 = y ^ 8 * y ^ 43 by rw [← pow_add], show y ^ 44 = y * y ^ 43 by rw [← pow_succ']]; field_simp; ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_rep (F : sm_Fam) (K0 M C CΘ Cs : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {J u : F.Site a → F.Site a → ℝ}, smb_St F a t k (c' + 9) Cs M (sm_Rb a / a) J u Θ (fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x)) zb → ∀ x,
      |∫ χ, (χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ Cr * (a * smb_y a ^ 94) * (1 + F.S a t) ^ m := by
  set D := 2 * m + 1 with hD
  set cM := smc_cM D with hcM
  set cN := smc_cM (2 * m) with hcN
  have cM0 : 0 ≤ cM := by linarith [smc_cM1 D]
  have cN0 : 0 ≤ cN := by linarith [smc_cM1 (2 * m)]
  set d1 := √((1 + D + (1 + D) - 1)‼ : ℝ) with hd1
  have d10 : 0 ≤ d1 := Real.sqrt_nonneg _
  set M4 := (4 * |M|) ^ (c' + 9 + 3) with hM4
  have M40 : 0 ≤ M4 := by positivity
  set c1 := 70000 * |Cs| ^ 4 * M4 * |K0| * (9 * |K0| ^ 2 + 23) with hc1
  set c2 := 128000 * |Cs| ^ 3 with hc2
  refine ⟨|K0| ^ m * (c1 * cM * |K0| + D * c2 * cN * 2 + |K0| ^ 2 * (|CΘ| * |Cs| * cM + 3 * √|K0| * d1)), by positivity, ?_⟩
  intro a t Pl QW Q3 EY ωQ Ker ϖ zb Θ X J u W x
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1; have Cs1 := W.H.C1; have M1 := X.M1
  have s1' : 1 ≤ smb_s F a := Y.A.K.s1
  rw [abs_of_nonneg (by linarith : 0 ≤ K0), abs_of_nonneg X.T0, abs_of_nonneg (by linarith : 0 ≤ Cs)]
  rw [abs_of_nonneg (by linarith : 0 ≤ M)] at hM4
  rw [abs_of_nonneg (by linarith : 0 ≤ Cs), abs_of_nonneg (by linarith : 0 ≤ K0)] at hc1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cs)] at hc2
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  have b0 : 0 ≤ smc_β F K0 a t := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have Rb0 : 0 < sm_Rb a := by
    have h := W.ρs
    have : 0 < sm_Rb a / a := by linarith
    exact (div_pos_iff_of_pos_right a0).1 this
  have G0 : 0 ≤ F.G a := W.G0.le
  obtain ⟨t0, -, t5⟩ := Y.th x
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have li : (a * smb_s F a : ℝ)⁻¹ ≤ K0 * smb_y a ^ 51 := Y.li
  have s4 : 1 / (smb_s F a : ℝ) ≤ a * (K0 * smb_y a ^ 51) := by
    calc _ = a * (a * smb_s F a : ℝ)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  -- typical bound
  have r0b := smc_rep_ar (n := c' + 9 + 3) (Ct4 := 0) (M4 := M4) (U := sh_u (4 * M) (F.g a)) a0 s1 y1 (by linarith : 0 ≤ Cs) K1 G0 Y.Z.g0.le t0 Rb0 (by have := (X.u (n := c' + 9 + 3) (by have := X.hc; omega)).1; rw [← hM4] at this; exact this)
    (Real.sqrt_nonneg _) M40 i2 i3 i4 t5 li
  rw [← hc1] at r0b
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have sc := smc_sc Y.mm X.hK X.L X.T0 X.cΘ X.oΘ X.sΘ (h := fun y => (if y = x then 1 else 0) - J x y) (U := u x) (W.H.eq x) (r0 := c1 * (a * smb_y a ^ 44)) (P := fun _ => 0) (R := fun _ => 0) (by positivity) (smc_Po.const 0) measurable_const
    (fun χ hχ => by rw [add_zero, sub_zero]; exact (W.ℓle hχ x).trans r0b) m
  have e2 : ∀ χ : F.Fld a, (∑ y, ((if y = x then 1 else 0) - J x y) * χ y) + 0 = χ x - ∑ y, J x y * χ y := fun χ => by
    simp [sub_mul, sum_sub_distrib]
  simp only [e2, zero_mul, integral_zero, abs_zero, zero_add] at sc
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have βp := Y.βp m
  -- the pairing with X
  have hu : |∑ y, smb_hX F a y * u x y| ≤ c2 * (a * 1) := by
    calc _ ≤ ∑ y, 8 * a ^ 3 * |u x y| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          have o := smb_Om_pos y
          have h8 : F.O3 a y ≤ 8 := by unfold sm_Fam.O3; have := pow_le_pow_left₀ o.le (smb_Om2 y) 3; norm_num at this; exact this
          have hh : smb_hX F a y = a ^ 3 * F.O3 a y := rfl
          have := (smb_O3_pos y).le
          rw [abs_mul, hh, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc _ ≤ a ^ 3 * 8 := by gcongr
            _ = _ := by ring
      _ = 8 * a ^ 3 * ∑ y, |u x y| := by rw [mul_sum]
      _ ≤ 8 * a ^ 3 * (16000 * Cs ^ 3 * (sm_Rb a / a) ^ 2) := by gcongr; exact W.H.u_row s1' x
      _ = c2 * (a * sm_Rb a ^ 2) := by rw [hc2]; field_simp; norm_num
      _ ≤ _ := by
          rw [i2]; gcongr
          rw [div_le_one (by positivity)]; exact one_le_pow₀ y1
  have hp : sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (u x) ≤ Cs * (a * (K0 * smb_y a ^ 51)) := by
    have u1 := smb_u1 Y.Z M1
    rw [es]
    refine (W.H.u_ph s1' x (by linarith)).trans ?_
    calc _ ≤ Cs / (1 * smb_s F a) := by gcongr
      _ = Cs * (1 / smb_s F a) := by ring
      _ ≤ _ := by gcongr
  have hf : √(∫ χ, ((χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D) ^ 2 ∂F.law a t) ≤ 3 * √K0 * d1 * (a * (K0 * smb_y a ^ 51)) * smc_β F K0 a t ^ D := by
    have po : ∀ y : F.Site a, smc_Po fun χ : F.Fld a => χ y ^ 1 * smc_X F a χ ^ D := fun y => ((smc_Po.coord y).pow 1).mul (smc_X_Po.pow D)
    have h := smc_L2sum Y.A (fun y => (if y = x then 1 else 0) - J x y) po fun y => Y.pt 1 D y
    have e3 : ∀ χ : F.Fld a, ∑ y, ((if y = x then 1 else 0) - J x y) * (χ y ^ 1 * smc_X F a χ ^ D) = (χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D := fun χ => by
      rw [← e2 χ, add_zero, sum_mul]; exact sum_congr rfl fun y _ => by ring
    simp only [e3] at h
    have s3 : ∑ y, |(if y = x then (1 : ℝ) else 0) - J x y| ≤ 3 := by
      calc _ ≤ ∑ y, ((if y = x then (1 : ℝ) else 0) + J x y) := sum_le_sum fun y _ => by
            have := W.H.J0 x y
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg this]; split_ifs <;> simp
        _ ≤ _ := by rw [sum_add_distrib]; simp only [sum_ite_eq', mem_univ, ite_true]; linarith [W.H.J1 x]
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_sq (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
    calc _ ≤ 3 * (d1 * ((√K0 / smb_s F a) ^ 1 * smc_β F K0 a t ^ D)) := by gcongr
      _ = 3 * √K0 * d1 * (1 / smb_s F a) * smc_β F K0 a t ^ D := by ring
      _ ≤ _ := by gcongr
  have hE := (smc_XE1 Y.mm (2 * m))
  have hE' : |∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t| ≤ cN * smc_β F K0 a t ^ (2 * m) := (abs_integral_le_integral_abs).trans hE
  have bD : smc_β F K0 a t ^ D ≤ smc_β F K0 a t ^ (2 * m) * (K0 * smb_y a ^ 50) := by rw [hD, pow_succ]; exact mul_le_mul_of_nonneg_left Y.βy (by positivity)
  set b := smc_β F K0 a t with hb
  set z := smb_y a ^ 94 with hz
  have z1 : 1 ≤ z := one_le_pow₀ y1
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  have B0 : 0 ≤ b ^ (2 * m) := by positivity
  have qy : smb_y a ^ 101 * q ≤ 1 := X.yq (by norm_num)
  have T0 := X.T0
  have D0 : (0 : ℝ) ≤ 2 * m + 1 := by positivity
  have eD : (D : ℝ) = 2 * m + 1 := by rw [hD]; push_cast; ring
  have t1 : c1 * (a * smb_y a ^ 44) * (cM * b ^ D) ≤ b ^ (2 * m) * (c1 * cM * K0) * (a * z) := by
    calc _ ≤ c1 * (a * smb_y a ^ 44) * (cM * (b ^ (2 * m) * (K0 * smb_y a ^ 50))) := by gcongr
      _ = _ := by rw [hz, show 94 = 44 + 50 by norm_num, pow_add]; ring
  have t2 : (CΘ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (u x) * (cM * b ^ D) + √(∫ χ, ((χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D) ^ 2 ∂F.law a t) + (2 * m + 1) * |∑ y, smb_hX F a y * u x y| * (cN * b ^ (2 * m))) * q ≤
      b ^ (2 * m) * (K0 ^ 2 * (CΘ * Cs * cM + 3 * √K0 * d1) + D * c2 * cN) * (a * z) := by
    have q1 : q ≤ 1 := by
      have : 1 ≤ smb_y a ^ 101 := one_le_pow₀ y1
      nlinarith
    calc _ ≤ (CΘ * (Cs * (a * (K0 * smb_y a ^ 51))) * (cM * (b ^ (2 * m) * (K0 * smb_y a ^ 50))) + 3 * √K0 * d1 * (a * (K0 * smb_y a ^ 51)) * (b ^ (2 * m) * (K0 * smb_y a ^ 50)) + (2 * m + 1) * (c2 * (a * 1)) * (cN * b ^ (2 * m))) * q := by
          gcongr; exact hf.trans (by gcongr)
      _ = b ^ (2 * m) * K0 ^ 2 * (CΘ * Cs * cM + 3 * √K0 * d1) * a * (smb_y a ^ 101 * q) + b ^ (2 * m) * ((2 * m + 1) * c2 * cN) * a * q := by rw [show 101 = 51 + 50 by norm_num, pow_add]; ring
      _ ≤ b ^ (2 * m) * K0 ^ 2 * (CΘ * Cs * cM + 3 * √K0 * d1) * a * z + b ^ (2 * m) * ((2 * m + 1) * c2 * cN) * a * z := by
          gcongr; exacts [qy.trans z1, q1.trans z1]
      _ = _ := by rw [eD]; ring
  have t3 : |(2 * m + 1) * (∑ y, smb_hX F a y * u x y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t| ≤ b ^ (2 * m) * (D * c2 * cN) * (a * z) := by
    rw [abs_mul, abs_mul, abs_of_nonneg D0, eD]
    calc _ ≤ (2 * m + 1) * (c2 * (a * 1)) * (cN * b ^ (2 * m)) := by gcongr
      _ ≤ (2 * m + 1) * (c2 * (a * z)) * (cN * b ^ (2 * m)) := by gcongr
      _ = _ := by ring
  have fin := sc.trans (add_le_add t1 t2)
  have h9 := abs_add_le (∫ χ, (χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D ∂F.law a t - (2 * m + 1) * (∑ y, smb_hX F a y * u x y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t) ((2 * m + 1) * (∑ y, smb_hX F a y * u x y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t)
  rw [sub_add_cancel] at h9
  refine (h9.trans (add_le_add fin t3)).trans (le_of_eq ?_)
  rw [βp]; ring
end Rg
