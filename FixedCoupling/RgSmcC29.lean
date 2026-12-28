import FixedCoupling.RgSmcC28
/-!
# Prop. A, part C29: the cube of the local average near the origin, `nr x ≤ A`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- One row: `M = ψ + p X`. -/
lemma smc_row3 (A : smb_At F a t k) {ψ : F.Fld a → ℝ} (pψ : smc_Po ψ) (p : ℝ) (D : ℕ) {E1 E2 E3 : ℝ} (h1 : ∫ χ, |ψ χ * smc_X F a χ ^ (D + 2)| ∂F.law a t ≤ E1) (h2 : ∫ χ, |ψ χ ^ 2 * smc_X F a χ ^ (D + 1)| ∂F.law a t ≤ E2)
    (h3 : ∫ χ, |ψ χ ^ 3 * smc_X F a χ ^ D| ∂F.law a t ≤ E3) : |∫ χ, (ψ χ + p * smc_X F a χ) ^ 3 * smc_X F a χ ^ D ∂F.law a t - p ^ 3 * ∫ χ, smc_X F a χ ^ (D + 3) ∂F.law a t| ≤ 3 * p ^ 2 * E1 + 3 * |p| * E2 + E3 := by
  have pX : ∀ n, smc_Po fun χ : F.Fld a => smc_X F a χ ^ n := fun n => smc_X_Po.pow n
  have i0 := (pX (D + 3)).int A
  have i1 := (pψ.mul (pX (D + 2))).int A
  have i2 := ((pψ.pow 2).mul (pX (D + 1))).int A
  have i3 := ((pψ.pow 3).mul (pX D)).int A
  have e : ∀ χ : F.Fld a, (ψ χ + p * smc_X F a χ) ^ 3 * smc_X F a χ ^ D = p ^ 3 * smc_X F a χ ^ (D + 3) + (3 * p ^ 2 * (ψ χ * smc_X F a χ ^ (D + 2)) + (3 * p * (ψ χ ^ 2 * smc_X F a χ ^ (D + 1)) + ψ χ ^ 3 * smc_X F a χ ^ D)) := fun χ => by ring
  simp only [e]
  have j2 : Integrable (fun χ : F.Fld a => 3 * p * (ψ χ ^ 2 * smc_X F a χ ^ (D + 1)) + ψ χ ^ 3 * smc_X F a χ ^ D) (F.law a t) := (i2.const_mul _).add i3
  have j1 : Integrable (fun χ : F.Fld a => 3 * p ^ 2 * (ψ χ * smc_X F a χ ^ (D + 2)) + (3 * p * (ψ χ ^ 2 * smc_X F a χ ^ (D + 1)) + ψ χ ^ 3 * smc_X F a χ ^ D)) (F.law a t) := (i1.const_mul _).add j2
  rw [integral_add (i0.const_mul _) j1, integral_add (i1.const_mul _) j2, integral_add (i2.const_mul _) i3, integral_const_mul, integral_const_mul, integral_const_mul, add_sub_cancel_left]
  have a1 := abs_integral_le_integral_abs.trans h1
  have a2 := abs_integral_le_integral_abs.trans h2
  have a3 := abs_integral_le_integral_abs.trans h3
  refine (abs_add_le _ _).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ a3))
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * p ^ 2)]; gcongr
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; gcongr

set_option maxRecDepth 20000 in
/-- Near the origin `Ω v_x ≤ C Ω² y^130`. -/
lemma smc_Yy.Ov (Y : smc_Yy F K0 k Pl a t) {x : F.Site a} (hx : F.nr a x ≤ sm_A a) : F.Om a x * smc_vx F a x ≤ (1 + K0) * smb_y a ^ 130 * F.Om a x ^ 2 ∧ 0 < smc_vx F a x ∧ smc_vx F a x ≤ 2 * smb_y a ^ 51 := by
  have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have z1 := Y.z1
  have y0 : 0 < smb_y a := by linarith
  have o := smb_Om_pos x
  have r0 := smb_nr0 x
  obtain ⟨eA, A0, -⟩ := smc_A2 (a := a) l1
  have rA : F.nr a x ^ 2 ≤ smb_y a ^ 125 := by rw [← eA]; gcongr
  have y125 : 1 ≤ smb_y a ^ 125 := one_le_pow₀ y1
  have O1 : 1 ≤ smb_y a ^ 125 * F.Om a x := by
    rw [smb_Om_eq, mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  have mn0 : 0 ≤ min 1 (F.zs a / (1 + F.nr a x) ^ 2) := le_min zero_le_one (by positivity)
  have mO : min 1 (F.zs a / (1 + F.nr a x) ^ 2) ≤ K0 * smb_y a ^ 67 * F.Om a x := by
    refine (min_le_right _ _).trans ?_
    rw [smb_Om_eq, mul_div_assoc']
    refine div_le_div₀ (by positivity) (by nlinarith [Y.z2]) (by positivity) (by nlinarith)
  refine ⟨?_, by unfold smc_vx; positivity, ?_⟩
  · unfold smc_vx
    calc _ ≤ F.Om a x * (smb_y a ^ 5 * (smb_y a ^ 125 * F.Om a x) + smb_y a ^ 51 * (K0 * smb_y a ^ 67 * F.Om a x)) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) O1
      _ = (smb_y a ^ 130 + K0 * smb_y a ^ 118) * F.Om a x ^ 2 := by rw [show 130 = 5 + 125 by norm_num, show 118 = 51 + 67 by norm_num, pow_add, pow_add]; ring
      _ ≤ (smb_y a ^ 130 + K0 * smb_y a ^ 130) * F.Om a x ^ 2 := by gcongr <;> norm_num
      _ = _ := by ring
  · unfold smc_vx
    calc _ ≤ smb_y a ^ 51 + smb_y a ^ 51 * 1 := by gcongr; exacts [by norm_num, min_le_left _ _]
      _ = _ := by ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- One row near the origin, with all sizes. -/
theorem smc_row4 (F : sm_Fam) (K0 cψ : ℝ) (m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {k Pl : ℕ}, smc_Yy F K0 k Pl a t → ∀ {J : F.Site a → F.Site a → ℝ}, smc_Ψ F a t cψ J → ∀ x, F.nr a x ≤ sm_A a →
    F.Om a x * |∫ χ, ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - (smc_ΩJ F a J x / bx_vv) ^ 3 * ∫ χ, smc_X F a χ ^ (2 * m + 4) ∂F.law a t| ≤ Cr * (smb_y a ^ 190 * F.Om a x ^ 2) * (1 + F.S a t) ^ m := by
  set D := 2 * m + 1 with hD
  set c1 := smc_cM (D + 2) with hc1
  set c2 := smc_cP 1 (D + 1) with hc2
  set c3 := (2 * |cψ|) ^ 2 + smc_cP 53 (52 * D) ^ 2 * (2 * |cψ|) ^ 2 with hc3
  have c10 : 0 ≤ c1 := by linarith [smc_cM1 (D + 2)]
  have c20 : 0 ≤ c2 := smc_cP0 _ _
  set q := 1 + |cψ| with hq
  refine ⟨|K0| ^ m * (|K0| ^ 3 * (12 * q ^ 2 * c1 * |cψ|) + |K0| ^ 2 * (12 * q * c2 * |cψ| ^ 2) + |K0| * (c3 * |cψ| * (1 + |K0|))), by positivity, ?_⟩
  intro a t k Pl Y J P x hx
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1; have cc := P.c1; have S0 := Y.S0
  rw [abs_of_nonneg (by linarith : 0 ≤ cψ)] at hq hc3
  rw [abs_of_nonneg (by linarith : 0 ≤ cψ), abs_of_nonneg (by linarith : 0 ≤ K0)]
  have y0 : 0 < smb_y a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  have cψ0 : 0 ≤ cψ := by linarith
  have q0 : 0 ≤ q := by rw [hq]; linarith
  have o := smb_Om_pos x
  have o2 := smb_Om2 x
  obtain ⟨-, A0, A1⟩ := smc_A2 (a := a) l1
  have q1 : √(bx_LL a) ≤ bx_LL a := by have := Real.sq_sqrt (by linarith : 0 ≤ bx_LL a); have := Real.one_le_sqrt.2 (by linarith : 1 ≤ bx_LL a); nlinarith
  obtain ⟨v1, v2, v3⟩ := Y.Ov hx
  set v := smc_vx F a x with hv
  set b := smc_β F K0 a t with hb
  have b0 : 0 ≤ b := by linarith
  set p := smc_ΩJ F a J x / bx_vv with hp
  have vv := smc_vv24
  have p1 : |p| ≤ q * F.Om a x := by
    rw [hp, abs_div, abs_of_pos (by linarith : 0 < bx_vv)]
    rw [hq]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (P.O4 y1 (by linarith))
  have p2 : p ^ 2 ≤ q ^ 2 * F.Om a x ^ 2 := by rw [← sq_abs, ← mul_pow]; gcongr
  have hB : ∫ χ, (∑ z, smc_eψ F a J x z * χ z) ^ 2 ∂F.law a t ≤ (√(cψ ^ 2 * smb_y a ^ 9)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact P.v2 x hx
  have hB' : √(cψ ^ 2 * smb_y a ^ 9) ≤ cψ * smb_y a ^ 5 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul]; gcongr <;> norm_num
  have h1 := smc_ψ1 Y.mm (smc_eψ F a J x) (Real.sqrt_nonneg _) hB (D + 2)
  have h2 := smc_ψ2 Y.mm (smc_eψ F a J x) (Real.sqrt_nonneg _) hB (by positivity : 0 ≤ cψ * v) (P.kb x hx) (D + 1)
  have h3 := smc_ψ3 Y.mm (smc_eψ F a J x) (Real.sqrt_nonneg _) hB (by positivity : 0 ≤ cψ * v) (P.kb x hx) D (y := smb_y a) (c := 2 * cψ) y1 (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by positivity)]; gcongr; linarith) (by calc cψ * v ≤ cψ * (2 * smb_y a ^ 51) := by gcongr
                                                                _ = _ := by ring)
  rw [← hc3] at h3
  have bn : ∀ n, b ^ (2 * m + n) ≤ K0 ^ m * (1 + F.S a t) ^ m * (K0 * smb_y a ^ 50) ^ n := fun n => by
    rw [pow_add, ← Y.βp m]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 Y.βy n) (by positivity)
  have e : ∀ χ : F.Fld a, (∑ z, J x z * χ z) / a = ∑ z, smc_eψ F a J x z * χ z + p * smc_X F a χ := fun χ => by rw [smc_eψ_ap, ← hp]; ring
  simp only [e]
  have h := smc_row3 Y.A (smc_Po.lin (smc_eψ F a J x)) p D h1 h2 h3
  set s := (1 + F.S a t) ^ m with hs
  have s0 : 0 ≤ s := by positivity
  have t1 : F.Om a x * (3 * p ^ 2 * (c1 * (√(cψ ^ 2 * smb_y a ^ 9) * b ^ (D + 2)))) ≤ K0 ^ m * (K0 ^ 3 * (12 * q ^ 2 * c1 * cψ)) * (smb_y a ^ 190 * F.Om a x ^ 2) * s := by
    have o3 : F.Om a x * F.Om a x ^ 2 ≤ 2 * F.Om a x ^ 2 := by gcongr
    calc _ ≤ F.Om a x * (3 * (q ^ 2 * F.Om a x ^ 2) * (c1 * (cψ * smb_y a ^ 5 * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 3)))) := by gcongr; exact bn 3
      _ = K0 ^ m * (K0 ^ 3 * (3 * q ^ 2 * c1 * cψ)) * (smb_y a ^ 155 * (F.Om a x * F.Om a x ^ 2)) * s := by rw [mul_pow, ← pow_mul, show 155 = 5 + 50 * 3 by norm_num, pow_add]; ring
      _ ≤ K0 ^ m * (K0 ^ 3 * (3 * q ^ 2 * c1 * cψ)) * (smb_y a ^ 190 * (2 * F.Om a x ^ 2)) * s := by gcongr <;> norm_num
      _ ≤ K0 ^ m * (K0 ^ 3 * (3 * q ^ 2 * c1 * cψ)) * (smb_y a ^ 190 * (4 * F.Om a x ^ 2)) * s := by gcongr; norm_num
      _ = _ := by ring
  have t2 : F.Om a x * (3 * |p| * (c2 * (√(cψ ^ 2 * smb_y a ^ 9) * (cψ * v) * b ^ (D + 1)))) ≤ K0 ^ m * (K0 ^ 2 * (12 * q * c2 * cψ ^ 2)) * (smb_y a ^ 190 * F.Om a x ^ 2) * s := by
    calc _ ≤ F.Om a x * (3 * (q * F.Om a x) * (c2 * (cψ * smb_y a ^ 5 * (cψ * (2 * smb_y a ^ 51)) * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 2)))) := by gcongr; exact bn 2
      _ = K0 ^ m * (K0 ^ 2 * (6 * q * c2 * cψ ^ 2)) * (smb_y a ^ 156 * F.Om a x ^ 2) * s := by rw [mul_pow, ← pow_mul, show 156 = 5 + 51 + 50 * 2 by norm_num, pow_add, pow_add]; ring
      _ ≤ K0 ^ m * (K0 ^ 2 * (12 * q * c2 * cψ ^ 2)) * (smb_y a ^ 190 * F.Om a x ^ 2) * s := by gcongr <;> norm_num
  have c30 : 0 ≤ c3 := by positivity
  have t3 : F.Om a x * (c3 * (smb_y a ^ 10 * (cψ * v) * b ^ D)) ≤ K0 ^ m * (K0 * (c3 * cψ * (1 + K0))) * (smb_y a ^ 190 * F.Om a x ^ 2) * s := by
    calc _ = c3 * cψ * smb_y a ^ 10 * (F.Om a x * v) * b ^ D := by ring
      _ ≤ c3 * cψ * smb_y a ^ 10 * ((1 + K0) * smb_y a ^ 130 * F.Om a x ^ 2) * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 1) := by gcongr; exact bn 1
      _ = _ := by rw [show 190 = 10 + 130 + 50 by norm_num, pow_add, pow_add]; ring
  calc _ ≤ F.Om a x * (3 * p ^ 2 * (c1 * (√(cψ ^ 2 * smb_y a ^ 9) * b ^ (D + 2))) + 3 * |p| * (c2 * (√(cψ ^ 2 * smb_y a ^ 9) * (cψ * v) * b ^ (D + 1))) + c3 * (smb_y a ^ 10 * (cψ * v) * b ^ D)) := mul_le_mul_of_nonneg_left h o.le
    _ ≤ _ := by rw [mul_add, mul_add]; refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq (by ring))
end Rg
