import FixedCoupling.RgSmcC12
import FixedCoupling.RgSmcC11
/-!
# Prop. A, part C13: the row of `Q`: `|⟨∂_U Q X^{2m+1}Θ⟩| ≤ C y⁻¹ β^{2m}`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_Yy.th (Y : smc_Yy F K0 k Pl a t) (x : F.Site a) : 0 ≤ F.th a x ∧ F.th a x ≤ F.Om a x ^ 2 + 2 / bx_LL a ∧ F.th a x ≤ 5 := by
  have l1 := Y.Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have h1 : (bx_LL a ^ (2 * F.pw))⁻¹ ≤ (bx_LL a)⁻¹ := inv_anti₀ l0 (le_self_pow₀ (by linarith) (by have := Y.B.pw; omega))
  have h2 : bx_LL a ^ 3 / F.side a ^ 2 ≤ (bx_LL a)⁻¹ := by
    have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) Y.sd
    calc _ ≤ bx_LL a ^ 3 / (bx_LL a ^ 2) ^ 2 := by gcongr
      _ = _ := by field_simp
  have n0 := smb_nr0 x
  have h3 : (min 1 (F.nr a x / bx_LL a ^ F.pw)) ^ 4 ≤ 1 := pow_le_one₀ (le_min zero_le_one (by positivity)) (min_le_left _ _)
  have h4 : (bx_LL a ^ (2 * F.pw))⁻¹ * (min 1 (F.nr a x / bx_LL a ^ F.pw)) ^ 4 ≤ (bx_LL a)⁻¹ := (mul_le_of_le_one_right (by positivity) h3).trans h1
  have h5 : F.th a x ≤ F.Om a x ^ 2 + 2 / bx_LL a := by
    have e : 2 / bx_LL a = 2 * (bx_LL a)⁻¹ := div_eq_mul_inv _ _
    rw [e]; unfold sm_Fam.th; linarith
  have h6 : 2 / bx_LL a ≤ 1 := by rw [div_le_one l0]; linarith
  have := smb_Om2 x; have := smb_Om_pos x
  exact ⟨by unfold sm_Fam.th; positivity, h5, by nlinarith⟩

/-- `ζ ≤ 𝖫 Ω`. -/
lemma smc_ζO (l1 : 1 ≤ bx_LL a) (x : F.Site a) : smc_ζz F a x ≤ bx_LL a * F.Om a x := by
  have l0 : 0 < bx_LL a := by linarith
  have w : 0 ≤ F.nr a x ^ 2 / bx_LL a := by positivity
  have h1 : smc_ζz F a x ≤ (1 + F.nr a x ^ 2 / bx_LL a)⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  refine h1.trans ?_
  rw [smb_Om_eq, inv_le_iff_one_le_mul₀ (by positivity)]
  have e : bx_LL a * (2 / (1 + F.nr a x ^ 2)) * (1 + F.nr a x ^ 2 / bx_LL a) = 2 * (bx_LL a + F.nr a x ^ 2) / (1 + F.nr a x ^ 2) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (F.nr a x)]

/-- The bound of `ω_Q H`. -/
noncomputable def smc_wQ (F : sm_Fam) (a B : ℝ) (x : F.Site a) : ℝ := a ^ 3 * (B * smb_y a * (F.Om a x * smc_ζz F a x / smb_y a ^ 200 + F.O3 a x / smb_y a ^ 102))

lemma smc_wQ_slow (Y : smc_Yy F K0 k Pl a t) (hy : 10 ^ 4 ≤ smb_y a) {B : ℝ} (B0 : 0 ≤ B) (x z : F.Site a) : smc_wQ F a B x ≤ smc_wQ F a B z * Real.exp (cov_len (z - x) / (100 * smb_s F a)) := by
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1
  have as : 1000 * (a * smb_s F a) ≤ 1 := by
    have h := Y.ls
    have h2 : K0 / smb_y a ^ 51 ≤ 1 / smb_y a := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have := pow_le_pow_right₀ y1 (show 2 ≤ 51 by norm_num)
      nlinarith [Y.yb]
    have h3 : 1 / smb_y a ≤ 1 / 10 ^ 4 := one_div_le_one_div_of_le (by norm_num) hy
    linarith
  obtain ⟨h1, h2⟩ := smc_slowW (F := F) a0 (by linarith) x z
  have h3 : Real.exp (10 * F.dst a x z) ≤ Real.exp ((cov_len (z - x) : ℝ) / (100 * smb_s F a)) := by
    refine Real.exp_le_exp.2 ?_
    unfold sm_Fam.dst
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right as (Nat.cast_nonneg (cov_len (z - x)) : (0 : ℝ) ≤ _)
    linarith
  set E := Real.exp ((cov_len (z - x) : ℝ) / (100 * smb_s F a))
  have w0 : 0 ≤ F.Om a z * smc_ζz F a z := mul_nonneg (smb_Om_pos z).le (smc_ζz0 (by linarith) z).1.le
  have h1' := h1.trans (mul_le_mul_of_nonneg_right h3 w0)
  have h2' := h2.trans (mul_le_mul_of_nonneg_right h3 (smb_O3_pos z).le)
  unfold smc_wQ
  calc _ ≤ a ^ 3 * (B * smb_y a * (E * (F.Om a z * smc_ζz F a z) / smb_y a ^ 200 + E * F.O3 a z / smb_y a ^ 102)) := by gcongr
    _ = _ := by ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- `ω_Q H ≤ W_q`. -/
theorem smc_wQ_le (Y : smc_Yy F K0 k Pl a t) {C M cH p : ℝ} {c' : ℕ} (hc : c' ≤ Pl) (M1 : 1 ≤ M) (C0 : 0 ≤ C) (cH0 : 0 ≤ cH) {ωQ : F.Site a → ℝ}
    (hω : ∀ x, ωQ x ≤ C * sh_u M (F.g a) ^ c' * (F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) + F.g a * (F.p a * F.om a x) + (smb_s F a : ℝ) ^ 2 * (F.p a * F.om a x) ^ 2)) (x : F.Site a) :
    ωQ x * (a * cH * (F.Om a x * smc_ζz F a x)) ≤ smc_wQ F a (C * M ^ c' * cH * (18 * F.L ^ 2 + 45 * |F.Ct| + 16 * |F.Ct| ^ 2 * K0 ^ 2)) x := by
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have g0 := Y.Z.g0; have K1 := Y.K1
  have l0 : 0 < bx_LL a := by linarith
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  obtain ⟨t0, t1, t2⟩ := Y.th x
  have L1 : (1 : ℝ) ≤ F.L := by have := Y.B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have o := smb_Om_pos x; have o2 := smb_Om2 x
  have z0 := smc_ζz0 (F := F) l0 x
  have uu : sh_u M (F.g a) ^ c' ≤ M ^ c' * smb_y a := (smb_upl Y.Z M1 c').trans (by gcongr; exact Y.pl c' hc)
  have u0 : 0 ≤ sh_u M (F.g a) ^ c' := pow_nonneg (Real.sqrt_nonneg _) _
  set T := |F.Ct| with hT
  have T0 : 0 ≤ T := abs_nonneg _
  have pb : |F.p a * F.om a x| ≤ T * a ^ 2 * F.th a x := by rw [Y.pom, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sq_nonneg a)]
  have e1 : F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) ≤ a ^ 2 * (18 * F.L ^ 2 / smb_y a ^ 200) := by
    have LJ : 0 < (F.L : ℝ) ^ (2 * F.J a) := by positivity
    rw [div_le_iff₀ LJ]
    calc F.g a ^ 2 = F.g a * F.g a := sq _
      _ ≤ (2 * F.L ^ 2 * (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a))) * (9 / smb_y a ^ 200) := mul_le_mul Y.Z.J2 i4 g0.le (by positivity)
      _ = _ := by ring
  have e2 : F.g a * (F.p a * F.om a x) ≤ a ^ 2 * (45 * T / smb_y a ^ 200) := by
    calc _ ≤ F.g a * (T * a ^ 2 * F.th a x) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans pb) g0.le
      _ ≤ (9 / smb_y a ^ 200) * (T * a ^ 2 * 5) := by gcongr
      _ = _ := by ring
  have e3 : (smb_s F a : ℝ) ^ 2 * (F.p a * F.om a x) ^ 2 ≤ a ^ 2 * (T ^ 2 * K0 ^ 2 * (2 * F.Om a x ^ 4 / smb_y a ^ 102 + 8 / smb_y a ^ 200)) := by
    have h1 : (F.p a * F.om a x) ^ 2 ≤ (T * a ^ 2 * F.th a x) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) pb 2
    have h2 : F.th a x ^ 2 ≤ 2 * F.Om a x ^ 4 + 8 / smb_y a ^ 200 := by
      have h3 : F.th a x ^ 2 ≤ (F.Om a x ^ 2 + 2 / bx_LL a) ^ 2 := pow_le_pow_left₀ t0 t1 2
      have h4 : (2 / bx_LL a) ^ 2 ≤ 4 / bx_LL a := by
        rw [div_pow]; norm_num; exact div_le_div_of_nonneg_left (by norm_num) l0 (by nlinarith)
      rw [smb_y200 l1]
      have : 8 / bx_LL a = 2 * (4 / bx_LL a) := by ring
      nlinarith [sq_nonneg (F.Om a x ^ 2 - 2 / bx_LL a)]
    have h5 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
      refine (pow_le_pow_left₀ (by positivity) Y.ls 2).trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul]
    calc _ ≤ (smb_s F a : ℝ) ^ 2 * (T * a ^ 2 * F.th a x) ^ 2 := by gcongr
      _ = a ^ 2 * (T ^ 2 * ((a * smb_s F a) ^ 2 * F.th a x ^ 2)) := by ring
      _ ≤ a ^ 2 * (T ^ 2 * (K0 ^ 2 / smb_y a ^ 102 * (2 * F.Om a x ^ 4 + 8 / smb_y a ^ 200))) := by gcongr
      _ = a ^ 2 * (T ^ 2 * K0 ^ 2 * (2 * F.Om a x ^ 4 / smb_y a ^ 102 + 1 / smb_y a ^ 102 * (8 / smb_y a ^ 200))) := by ring
      _ ≤ _ := by
          gcongr
          refine mul_le_of_le_one_left (by positivity) ?_
          rw [div_le_one (by positivity)]; exact one_le_pow₀ y1
  set w := F.Om a x * smc_ζz F a x with hw
  have w0 : 0 ≤ w := mul_nonneg o.le z0.1.le
  have w4 : F.Om a x ^ 4 * w ≤ 4 * F.O3 a x := by
    unfold sm_Fam.O3
    calc _ = F.Om a x ^ 3 * (F.Om a x * F.Om a x) * smc_ζz F a x := by rw [hw]; ring
      _ ≤ F.Om a x ^ 3 * (2 * 2) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul o2 o2 o.le (by norm_num)) (by positivity)) z0.2 z0.1.le (by positivity)
      _ = _ := by ring
  have big : 0 ≤ C * sh_u M (F.g a) ^ c' := by positivity
  have O30 := (smb_O3_pos x).le
  set yy := smb_y a ^ 200 with hyy
  set yz := smb_y a ^ 102 with hyz
  have yy0 : 0 < yy := by positivity
  have yz0 : 0 < yz := by positivity
  calc _ ≤ C * sh_u M (F.g a) ^ c' * (a ^ 2 * (18 * F.L ^ 2 / yy) + a ^ 2 * (45 * T / yy) + a ^ 2 * (T ^ 2 * K0 ^ 2 * (2 * F.Om a x ^ 4 / yz + 8 / yy))) * (a * cH * w) :=
        mul_le_mul_of_nonneg_right ((hω x).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) big)) (by positivity)
    _ = C * sh_u M (F.g a) ^ c' * (a ^ 3 * cH * ((18 * F.L ^ 2 + 45 * T + 8 * T ^ 2 * K0 ^ 2) * (w / yy) + 2 * T ^ 2 * K0 ^ 2 * ((F.Om a x ^ 4 * w) / yz))) := by ring
    _ ≤ C * (M ^ c' * smb_y a) * (a ^ 3 * cH * ((18 * F.L ^ 2 + 45 * T + 8 * T ^ 2 * K0 ^ 2) * (w / yy) + 2 * T ^ 2 * K0 ^ 2 * ((4 * F.O3 a x) / yz))) := by gcongr
    _ ≤ C * (M ^ c' * smb_y a) * (a ^ 3 * cH * ((18 * F.L ^ 2 + 45 * T + 16 * T ^ 2 * K0 ^ 2) * (w / yy) + (18 * F.L ^ 2 + 45 * T + 16 * T ^ 2 * K0 ^ 2) * (F.O3 a x / yz))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) (by positivity)
        · gcongr; norm_num
        · have e : 2 * T ^ 2 * K0 ^ 2 * (4 * F.O3 a x / yz) = 8 * T ^ 2 * K0 ^ 2 * (F.O3 a x / yz) := by ring
          rw [e]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [sq_nonneg (F.L : ℝ), mul_nonneg (sq_nonneg T) (sq_nonneg K0)]
    _ = _ := by unfold smc_wQ; rw [← hyy, ← hyz, ← hw]; ring
end Rg
