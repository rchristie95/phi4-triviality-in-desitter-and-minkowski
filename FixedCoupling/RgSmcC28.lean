import FixedCoupling.RgSmcC27
/-!
# Prop. A, part C28: the cube of the local average far out, `A < nr x ≤ 4 √𝖫`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_ζ4 (l0 : 0 < bx_LL a) {x : F.Site a} (hx : F.nr a x ≤ 4 * √(bx_LL a)) : 1 ≤ 17 ^ 4 * smc_ζz F a x := by
  have r0 := smb_nr0 x
  have h : F.nr a x ^ 2 / bx_LL a ≤ 16 := by
    rw [div_le_iff₀ l0]
    calc _ ≤ (4 * √(bx_LL a)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt l0.le]; norm_num
  unfold smc_ζz
  rw [← mul_pow]
  refine one_le_pow₀ ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith

lemma smc_Cx_κ (Y : smc_Yy F K0 k Pl a t) {Cs ρ : ℝ} {J u : F.Site a → F.Site a → ℝ} (H : smb_Lq F a Cs ρ J u) (hJ : ∀ x z, J x z ≠ 0 → F.dst a x z ≤ 1) :
    a ^ 3 * ∑ x, (if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) * ∑ z, J x z * F.GGk a t (smb_dl z) (smb_hX F a) ≤ 2 * 17 ^ 4 * Real.exp 10 * (smc_cL k k K0 k * smb_y a ^ 168) := by
  have a0 := Y.a0; have l1 := Y.Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have s2 := (smc_sums Y (Nat.cast_nonneg k) (by omega) (smc_Le_dl Y.A.K Y.hD)).2.1
  have κ0 : ∀ z, 0 ≤ F.GGk a t (smb_dl z) (smb_hX F a) := fun z => smb_GGk_nn Y.B Y.mm.r0 _ _
  have tm : ∀ x z, (if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) * (J x z * F.GGk a t (smb_dl z) (smb_hX F a)) ≤ J x z * (17 ^ 4 * Real.exp 10 * (F.Om a z * smc_ζz F a z * F.GGk a t (smb_dl z) (smb_hX F a))) := fun x z => by
    have j0 := H.J0 x z
    have o := smb_Om_pos z
    have z0 := (smc_ζz0 (F := F) l0 z).1
    by_cases e : J x z = 0
    · rw [e]; simp
    split_ifs with hx
    · have h1 := (smc_slowW a0 (by linarith : 1 ≤ bx_LL a) x z).1
      have h2 : Real.exp (10 * F.dst a x z) ≤ Real.exp 10 := Real.exp_le_exp.2 (by linarith [hJ x z e])
      have h3 := smc_ζ4 l0 hx
      have ox := smb_Om_pos x
      have h4 : F.Om a x ≤ 17 ^ 4 * Real.exp 10 * (F.Om a z * smc_ζz F a z) := by
        calc F.Om a x = F.Om a x * 1 := (mul_one _).symm
          _ ≤ F.Om a x * (17 ^ 4 * smc_ζz F a x) := by gcongr
          _ = 17 ^ 4 * (F.Om a x * smc_ζz F a x) := by ring
          _ ≤ 17 ^ 4 * (Real.exp (10 * F.dst a x z) * (F.Om a z * smc_ζz F a z)) := by gcongr
          _ ≤ 17 ^ 4 * (Real.exp 10 * (F.Om a z * smc_ζz F a z)) := by gcongr
          _ = _ := by ring
      calc _ ≤ 17 ^ 4 * Real.exp 10 * (F.Om a z * smc_ζz F a z) * (J x z * F.GGk a t (smb_dl z) (smb_hX F a)) := mul_le_mul_of_nonneg_right h4 (mul_nonneg j0 (κ0 z))
        _ = _ := by ring
    · rw [zero_mul]; have := κ0 z; positivity
  calc _ ≤ a ^ 3 * ∑ x, ∑ z, J x z * (17 ^ 4 * Real.exp 10 * (F.Om a z * smc_ζz F a z * F.GGk a t (smb_dl z) (smb_hX F a))) := by
        simp only [mul_sum (s := univ) (f := fun z => J _ z * _)]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun z _ => tm x z) (by positivity)
    _ = a ^ 3 * ∑ z, (∑ x, J x z) * (17 ^ 4 * Real.exp 10 * (F.Om a z * smc_ζz F a z * F.GGk a t (smb_dl z) (smb_hX F a))) := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ a ^ 3 * ∑ z, 2 * (17 ^ 4 * Real.exp 10 * (F.Om a z * smc_ζz F a z * F.GGk a t (smb_dl z) (smb_hX F a))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        have o := smb_Om_pos z
        have z0 := (smc_ζz0 (F := F) l0 z).1
        have := κ0 z
        exact mul_le_mul_of_nonneg_right (H.J_colm z) (by positivity)
    _ = 2 * 17 ^ 4 * Real.exp 10 * (a ^ 3 * ∑ z, F.Om a z * smc_ζz F a z * F.GGk a t (smb_dl z) (smb_hX F a)) := by rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ ≤ _ := by gcongr

theorem smc_far (F : sm_Fam) (K0 Cd cψ : ℝ) (k m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → 0 ≤ F.G a → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g →
    ∀ {Cs ρ : ℝ} {J u : F.Site a → F.Site a → ℝ}, smb_Lq F a Cs ρ J u → (∀ x z, J x z ≠ 0 → F.dst a x z ≤ 1) → smc_Ψ F a t cψ J →
      F.G a * a ^ 3 * ∑ x, |if F.nr a x ≤ sm_A a then 0 else smc_U F a g x| * |∫ χ, ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  refine ⟨9 * |Cd| * smc_c9 (2 * m + 1) * |cψ| * |K0| ^ m * (2 * 17 ^ 4 * Real.exp 10 * |smc_cL k k K0 k|), by have := smc_c9_1 (2 * m + 1); positivity, ?_⟩
  intro a t Pl Y G0 g R Cs ρ J u H hJ P
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1; have c1 := P.c1; have d1 := R.C1; have S0 := Y.S0
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg (by linarith : 0 ≤ cψ), abs_of_nonneg (by linarith : 0 ≤ K0)]
  have y0 : 0 < smb_y a := by linarith
  have c9 := smc_c9_1 (2 * m + 1)
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have κ0 : ∀ z, 0 ≤ F.GGk a t (smb_dl z) (smb_hX F a) := fun z => smb_GGk_nn Y.B Y.mm.r0 _ _
  set b := smc_β F K0 a t with hb
  set κ := fun x => ∑ z, J x z * F.GGk a t (smb_dl z) (smb_hX F a) with hκ
  have κn : ∀ x, 0 ≤ κ x := fun x => sum_nonneg fun z _ => mul_nonneg (H.J0 x z) (κ0 z)
  set q := smc_c9 (2 * m + 1) * (cψ * smb_y a ^ 9) * b ^ (2 * m) with hq
  have q0 : 0 ≤ q := by positivity
  have tm : ∀ x, |if F.nr a x ≤ sm_A a then 0 else smc_U F a g x| * |∫ χ, ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ Cd * q * ((if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) * κ x) := fun x => by
    have k0 := κn x
    have o := smb_Om_pos x
    split_ifs with h1 h2 h2
    · rw [abs_zero, zero_mul]; positivity
    · simp
    · have e : ∀ χ : F.Fld a, (∑ z, J x z * χ z) / a = ∑ z, J x z / a * χ z := fun χ => by rw [sum_div]; exact sum_congr rfl fun z _ => by ring
      simp only [e]
      have h := smc_cube Y.mm (fun z => J x z / a) m
      have gs : F.GGk a t (fun z => J x z / a) (smb_hX F a) ≤ a⁻¹ * κ x := by
        have h3 := smb_GGk_sup (t := t) Y.B Y.mm.r0 (fun z => J x z / a) smb_dl (smb_hX F a)
        rw [smb_dl_sup] at h3
        refine h3.trans (le_of_eq ?_)
        rw [hκ, mul_sum]; refine sum_congr rfl fun z _ => ?_
        rw [abs_of_nonneg (div_nonneg (H.J0 x z) a0.le)]; ring
      have gf := P.far x h2 (not_le.1 h1)
      have g0 := smb_GGk_nn (t := t) Y.B Y.mm.r0 (fun z => J x z / a) (smb_hX F a)
      calc _ ≤ a * (Cd * F.Om a x) * (smc_c9 (2 * m + 1) * (cψ * smb_y a ^ 9) * b ^ (2 * m) * (a⁻¹ * κ x)) := by
            refine mul_le_mul (R.Ub x) (h.trans ?_) (abs_nonneg _) (by positivity)
            gcongr
        _ = _ := by rw [hq]; field_simp
    · have : smc_U F a g x = 0 := by by_contra h; exact h2 (R.Us x h)
      rw [this, abs_zero, zero_mul, zero_mul, mul_zero]
  have M := smc_Cx_κ Y H hJ
  have cl : smc_cL k k K0 k ≤ |smc_cL k k K0 k| := le_abs_self _
  calc _ ≤ F.G a * a ^ 3 * ∑ x, Cd * q * ((if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) * κ x) := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => tm x) (by positivity)
    _ = F.G a * (Cd * q) * (a ^ 3 * ∑ x, (if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) * κ x) := by rw [← mul_sum]; ring
    _ ≤ 9 / smb_y a ^ 200 * (Cd * q) * (2 * 17 ^ 4 * Real.exp 10 * (|smc_cL k k K0 k| * smb_y a ^ 168)) := by
        have : 0 ≤ a ^ 3 * ∑ x, (if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) * κ x := mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (by split_ifs; exacts [(smb_Om_pos x).le, le_rfl]) (κn x))
        exact mul_le_mul (mul_le_mul_of_nonneg_right i3 (by positivity)) (M.trans (by gcongr)) this (by positivity)
    _ = 9 * Cd * smc_c9 (2 * m + 1) * cψ * K0 ^ m * (2 * 17 ^ 4 * Real.exp 10 * |smc_cL k k K0 k|) * (smb_y a ^ 177 / smb_y a ^ 200) * (1 + F.S a t) ^ m := by rw [hq, hb, Y.βp m, show 177 = 9 + 168 by norm_num, pow_add]; ring
    _ ≤ _ := by
        gcongr
        rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ y0, ← pow_succ]; exact pow_le_pow_right₀ y1 (by norm_num)
end Rg
