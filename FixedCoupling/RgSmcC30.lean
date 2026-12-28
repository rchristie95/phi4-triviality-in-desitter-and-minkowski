import FixedCoupling.RgSmcC29
/-!
# Prop. A, part C30: the cubic row is `G/v̄² E X^(2m+4)`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_nearO (F : sm_Fam) (K0 Cd cψ : ℝ) (m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {k Pl : ℕ}, smc_Yy F K0 k Pl a t → 0 ≤ F.G a → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g →
    ∀ {J : F.Site a → F.Site a → ℝ}, smc_Ψ F a t cψ J →
      |F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * ∫ χ, ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - F.G a / bx_vv ^ 2 * ∫ χ, smc_X F a χ ^ (2 * m + 4) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨C1, C10, h1⟩ := smc_row4 F K0 cψ m
  obtain ⟨C3, C30, h3⟩ := smc_ΩJ3 F K0 Cd cψ
  set cM := smc_cM (2 * m + 4) with hcM
  have cM0 : 0 ≤ cM := by linarith [smc_cM1 (2 * m + 4)]
  refine ⟨9 * |Cd| * C1 * |K0| + 9 * C3 * cM * |K0| ^ m * |K0| ^ 4, by positivity, ?_⟩
  intro a t k Pl Y G0 g R J P
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1; have cc := P.c1; have S0 := Y.S0; have d1 := R.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg (by linarith : 0 ≤ K0)]
  have y0 : 0 < smb_y a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  obtain ⟨-, A0, A1⟩ := smc_A2 (a := a) l1
  have q1 : √(bx_LL a) ≤ bx_LL a := by have := Real.sq_sqrt (by linarith : 0 ≤ bx_LL a); have := Real.one_le_sqrt.2 (by linarith : 1 ≤ bx_LL a); nlinarith
  have vv := smc_vv24
  have h3' := h3 Y R (by linarith) (smc_ΩJ F a J) fun x hx => P.ΩJ x (by linarith)
  set E := ∫ χ, smc_X F a χ ^ (2 * m + 4) ∂F.law a t with hE
  set I := fun x => ∫ χ, ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ (2 * m + 1) ∂F.law a t with hI
  set W := a ^ 4 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x / a * smc_ΩJ F a J x ^ 3 else 0) with hW
  set s := (1 + F.S a t) ^ m with hs
  have s0 : 0 ≤ s := by positivity
  have hEb : |E| ≤ cM * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 4) := by
    refine (abs_integral_le_integral_abs.trans (smc_XE1 Y.mm (2 * m + 4))).trans ?_
    rw [pow_add, Y.βp m]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) Y.βy 4) (by positivity)) cM0
  have key : F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * I x - F.G a / bx_vv ^ 2 * E =
      F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * (I x - (smc_ΩJ F a J x / bx_vv) ^ 3 * E) + F.G a / bx_vv ^ 3 * (W - bx_vv) * E := by
    have e : F.G a / bx_vv ^ 3 * W * E = F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * ((smc_ΩJ F a J x / bx_vv) ^ 3 * E) := by
      rw [hW, mul_sum, mul_sum, sum_mul, mul_sum]; refine sum_congr rfl fun x _ => ?_
      split_ifs
      · field_simp
      · simp
    have e2 : F.G a / bx_vv ^ 3 * (W - bx_vv) * E = F.G a / bx_vv ^ 3 * W * E - F.G a / bx_vv ^ 2 * E := by field_simp
    rw [e2, e]; simp only [mul_sub, sum_sub_distrib]; ring
  change |F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * I x - _| ≤ _
  rw [key]
  have p : ∀ n l : ℕ, n + 1 ≤ l → smb_y a ^ n / smb_y a ^ l ≤ (smb_y a)⁻¹ := fun n l hn => by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ y0, ← pow_succ]; exact pow_le_pow_right₀ y1 hn
  have tm : ∀ x, |(if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * (I x - (smc_ΩJ F a J x / bx_vv) ^ 3 * E)| ≤ a * Cd * C1 * smb_y a ^ 190 * s * F.Om a x ^ 2 := fun x => by
    have o := smb_Om_pos x
    split_ifs with hx
    · rw [abs_mul]
      calc _ ≤ a * (Cd * F.Om a x) * |I x - (smc_ΩJ F a J x / bx_vv) ^ 3 * E| := mul_le_mul_of_nonneg_right (R.Ub x) (abs_nonneg _)
        _ = a * Cd * (F.Om a x * |I x - (smc_ΩJ F a J x / bx_vv) ^ 3 * E|) := by ring
        _ ≤ a * Cd * (C1 * (smb_y a ^ 190 * F.Om a x ^ 2) * s) := mul_le_mul_of_nonneg_left (h1 Y P x hx) (by positivity)
        _ = _ := by ring
    · rw [zero_mul, abs_zero]; positivity
  have T1 : |F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * (I x - (smc_ΩJ F a J x / bx_vv) ^ 3 * E)| ≤ 9 * Cd * C1 * K0 * (smb_y a)⁻¹ * s := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ F.G a * a ^ 3 * ∑ x, a * Cd * C1 * smb_y a ^ 190 * s * F.Om a x ^ 2 := by gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => tm x)
      _ = F.G a * (Cd * C1 * smb_y a ^ 190 * s) * (a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2) := by rw [← mul_sum]; ring
      _ ≤ 9 / smb_y a ^ 200 * (Cd * C1 * smb_y a ^ 190 * s) * (K0 * smb_y a) := mul_le_mul (mul_le_mul_of_nonneg_right i3 (by positivity)) Y.O2 (by positivity) (by positivity)
      _ = 9 * Cd * C1 * K0 * (smb_y a ^ 191 / smb_y a ^ 200) * s := by rw [show 191 = 190 + 1 by norm_num, pow_add]; ring
      _ ≤ _ := by gcongr; exact p 191 200 (by norm_num)
  have T2 : |F.G a / bx_vv ^ 3 * (W - bx_vv) * E| ≤ 9 * C3 * cM * K0 ^ m * K0 ^ 4 * (smb_y a)⁻¹ * s := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ F.G a / bx_vv ^ 3)]
    calc _ ≤ 9 / smb_y a ^ 200 * (C3 / smb_y a ^ 8) * (cM * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 4)) := by
          exact mul_le_mul (mul_le_mul ((div_le_self G0 (one_le_pow₀ (by linarith : (1 : ℝ) ≤ bx_vv))).trans i3) h3' (abs_nonneg _) (by positivity)) hEb (abs_nonneg _) (by positivity)
      _ = 9 * C3 * cM * K0 ^ m * K0 ^ 4 * (smb_y a ^ 0 / smb_y a ^ 8) * s := by rw [mul_pow, ← pow_mul, show 50 * 4 = 200 by norm_num]; field_simp
      _ ≤ _ := by gcongr; exact p 0 8 (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add T1 T2).trans (le_of_eq (by ring)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The cubic row; `hq` is the conclusion of the expansion `sm_Lx` for the direction `U / (a Cd)`. -/
theorem smc_cubic (F : sm_Fam) (K0 Cd cψ Cx : ℝ) (k m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → 0 ≤ F.G a → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g →
    ∀ {Cs ρ : ℝ} {J u : F.Site a → F.Site a → ℝ}, smb_Lq F a Cs ρ J u → (∀ x z, J x z ≠ 0 → F.dst a x z ≤ 1) → smc_Ψ F a t cψ J →
    |F.I a fun x => smc_U F a g x / (a * Cd) * (F.G a * ∫ χ, sm_q3 J x χ * F.lin a (F.O3 a) χ ^ (2 * m + 1) ∂F.law a t)| ≤ Cx * bx_LL a ^ (-2 * sh_e) * (1 + F.S a t) ^ m →
      |∫ χ, smc_cu F a g χ * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - F.G a / bx_vv ^ 2 * ∫ χ, smc_X F a χ ^ (2 * m + 4) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨C1, C10, h1⟩ := smc_nearO F K0 Cd cψ m
  obtain ⟨C2, C20, h2⟩ := smc_far F K0 Cd cψ k m
  refine ⟨|Cd| * |Cx| + C1 + C2, by positivity, ?_⟩
  intro a t Pl Y G0 g R Cs ρ J u H hJ P hq
  have a0 := Y.a0; have y1 := Y.y1; have d1 := R.C1; have S0 := Y.S0
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd)]
  have y0 : 0 < smb_y a := by linarith
  have Cd0 : 0 < Cd := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have h1' := h1 Y G0 R P
  have h2' := h2 Y G0 R H hJ P
  set D := 2 * m + 1 with hD
  set s := (1 + F.S a t) ^ m with hs
  have s0 : 0 ≤ s := by positivity
  set E := ∫ χ, smc_X F a χ ^ (2 * m + 4) ∂F.law a t with hE
  set I := fun x => ∫ χ, ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ D ∂F.law a t with hI
  have eX : ∀ χ : F.Fld a, F.lin a (F.O3 a) χ = smc_X F a χ := fun χ => smb_hX_lin χ
  simp only [eX] at hq
  have pM : ∀ x, smc_Po fun χ : F.Fld a => (∑ z, J x z * χ z) / a := fun x => by
    have := (smc_Po.lin (J x)).mul (smc_Po.const a⁻¹)
    refine (congrArg smc_Po (funext fun χ => ?_)).mp this
    rw [div_eq_mul_inv]
  have pc : ∀ x, smc_Po fun χ : F.Fld a => χ x / a := fun x => by
    have := (smc_Po.coord x).mul (smc_Po.const a⁻¹)
    refine (congrArg smc_Po (funext fun χ => ?_)).mp this
    rw [div_eq_mul_inv]
  have pq : ∀ x, smc_Po fun χ : F.Fld a => sm_q3 J x χ := fun x => by
    have := (((pc x).pow 3).add ((smc_Po.const (-(3 * F.cc a))).mul (pc x))).add ((smc_Po.const (-1)).mul ((pM x).pow 3))
    refine (congrArg smc_Po (funext fun χ => ?_)).mp this
    unfold sm_q3 sm_Mx; ring
  have iq : ∀ x, Integrable (fun χ : F.Fld a => sm_q3 J x χ * smc_X F a χ ^ D) (F.law a t) := fun x => ((pq x).mul (smc_X_Po.pow D)).int Y.A
  have iM : ∀ x, Integrable (fun χ : F.Fld a => ((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ D) (F.law a t) := fun x => (((pM x).pow 3).mul (smc_X_Po.pow D)).int Y.A
  have dec : ∀ χ : F.Fld a, smc_cu F a g χ * smc_X F a χ ^ D = ∑ x, (F.G a * a ^ 3 * smc_U F a g x * (sm_q3 J x χ * smc_X F a χ ^ D) + F.G a * a ^ 3 * smc_U F a g x * (((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ D)) := fun χ => by
    unfold smc_cu; rw [mul_sum, sum_mul]; refine sum_congr rfl fun x _ => ?_
    unfold sm_q3 sm_Mx sm_Fam.cc; field_simp; ring
  have eI : ∫ χ, smc_cu F a g χ * smc_X F a χ ^ D ∂F.law a t = Cd * (F.I a fun x => smc_U F a g x / (a * Cd) * (F.G a * ∫ χ, sm_q3 J x χ * smc_X F a χ ^ D ∂F.law a t)) + F.G a * a ^ 3 * ∑ x, smc_U F a g x * I x := by
    simp only [dec]
    have ig : ∀ x, Integrable (fun χ : F.Fld a => F.G a * a ^ 3 * smc_U F a g x * (sm_q3 J x χ * smc_X F a χ ^ D) + F.G a * a ^ 3 * smc_U F a g x * (((∑ z, J x z * χ z) / a) ^ 3 * smc_X F a χ ^ D)) (F.law a t) := fun x => ((iq x).const_mul _).add ((iM x).const_mul _)
    rw [integral_finsetSum _ fun x _ => ig x]
    unfold sm_Fam.I
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_add ((iq x).const_mul _) ((iM x).const_mul _), integral_const_mul, integral_const_mul]
    change _ + F.G a * a ^ 3 * smc_U F a g x * I x = _
    field_simp
  have spl : F.G a * a ^ 3 * ∑ x, smc_U F a g x * I x = F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * I x + F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then 0 else smc_U F a g x) * I x := by
    rw [← mul_add, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have f1 : |F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then 0 else smc_U F a g x) * I x| ≤ C2 * (smb_y a)⁻¹ * s := by
    refine le_trans ?_ h2'
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (by positivity)
    rw [abs_mul]
  have f2 : |Cd * (F.I a fun x => smc_U F a g x / (a * Cd) * (F.G a * ∫ χ, sm_q3 J x χ * smc_X F a χ ^ D ∂F.law a t))| ≤ Cd * |Cx| * (smb_y a)⁻¹ * s := by
    rw [abs_mul, abs_of_pos Cd0]
    have e4 : bx_LL a ^ (-2 * sh_e) ≤ (smb_y a)⁻¹ := by
      rw [i5, one_div]; exact inv_anti₀ y0 (le_self_pow₀ y1 (by norm_num))
    calc _ ≤ Cd * (Cx * bx_LL a ^ (-2 * sh_e) * s) := by gcongr
      _ ≤ Cd * (|Cx| * (smb_y a)⁻¹ * s) := by
          have : 0 ≤ bx_LL a ^ (-2 * sh_e) := by rw [i5]; positivity
          gcongr; exact le_abs_self _
      _ = _ := by ring
  rw [eI, spl]
  set A1 := Cd * (F.I a fun x => smc_U F a g x / (a * Cd) * (F.G a * ∫ χ, sm_q3 J x χ * smc_X F a χ ^ D ∂F.law a t))
  set A2 := F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x else 0) * I x
  set A3 := F.G a * a ^ 3 * ∑ x, (if F.nr a x ≤ sm_A a then 0 else smc_U F a g x) * I x
  have h1'' : |A2 - F.G a / bx_vv ^ 2 * E| ≤ C1 * (smb_y a)⁻¹ * s := h1'
  rw [abs_le] at f1 f2 h1'' ⊢
  constructor <;> nlinarith [f1.1, f1.2, f2.1, f2.2, h1''.1, h1''.2]
end Rg
