import FixedCoupling.RgSmcC26
/-!
# Prop. A, part C27: the row `ϖ`: it only shifts the number `c`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- The shift of `c`. -/
noncomputable def smc_cϖ (F : sm_Fam) (a c : ℝ) (ϖ g : F.Site a → ℝ) (J : F.Site a → F.Site a → ℝ) : ℝ := a * ∑ x, smc_ϖ2 F a c ϖ x * smc_U F a g x * (smc_ΩJ F a J x / bx_vv)

lemma smc_Yy.sw (Y : smc_Yy F K0 k Pl a t) {Cd c : ℝ} (c0 : 0 ≤ c) {g : F.Site a → ℝ} (R : smc_Dir F a √(bx_LL a) Cd g) (ϖ : F.Site a → ℝ) :
    ∑ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x| ≤ c * Cd * 40000 / (a * smb_y a ^ 100) := by
  have a0 := Y.a0; have y1 := Y.y1
  have y0 : 0 < smb_y a := by linarith
  have Cd0 : 0 ≤ Cd := by linarith [R.C1]
  have h := Y.O34
  have e : ∀ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x| ≤ c * Cd * a ^ 3 / smb_y a ^ 100 * F.O3 a x := fun x => by
    have o := smb_Om_pos x
    rw [abs_mul]
    refine (mul_le_mul (smc_ϖ2_b c0 y0 ϖ x) (R.Ub x) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    unfold sm_Fam.O3; ring
  refine (sum_le_sum fun x _ => e x).trans ?_
  rw [← mul_sum]
  calc _ = c * Cd / (a * smb_y a ^ 100) * (a ^ 4 * ∑ x : F.Site a, F.O3 a x) := by field_simp
    _ ≤ c * Cd / (a * smb_y a ^ 100) * 40000 := by gcongr
    _ = _ := by ring

lemma smc_Ψ.O4 {cψ : ℝ} {J : F.Site a → F.Site a → ℝ} (P : smc_Ψ F a t cψ J) (y1 : 1 ≤ smb_y a) {x : F.Site a} (hx : F.nr a x ≤ bx_LL a) : |smc_ΩJ F a J x| ≤ (1 + cψ) * F.Om a x := by
  have o := smb_Om_pos x
  have c1 := P.c1
  have h3 := (P.ΩJ x hx).trans (mul_le_mul_of_nonneg_right (div_le_self (by linarith) (one_le_pow₀ y1)) o.le)
  rw [abs_le] at h3 ⊢; constructor <;> nlinarith [h3.1, h3.2]

theorem smc_cϖ_b (F : sm_Fam) (K0 c Cd cψ : ℝ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {k Pl : ℕ}, smc_Yy F K0 k Pl a t → 0 ≤ c → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → ∀ {J : F.Site a → F.Site a → ℝ}, smc_Ψ F a t cψ J → ∀ ϖ,
    |smc_cϖ F a c ϖ g J| ≤ Cr / smb_y a ^ 100 := by
  refine ⟨|c| * |Cd| * 40000 * (2 * (1 + |cψ|)), by positivity, fun {a t k Pl} Y c0 {g} R {J} P ϖ => ?_⟩
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have c1 := P.c1; have d1 := R.C1
  rw [abs_of_nonneg c0, abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg (by linarith : 0 ≤ cψ)]
  have y0 : 0 < smb_y a := by linarith
  obtain ⟨-, A0, A1⟩ := smc_A2 (a := a) l1
  have q1 : √(bx_LL a) ≤ bx_LL a := by have := Real.sq_sqrt (by linarith : 0 ≤ bx_LL a); have := Real.one_le_sqrt.2 (by linarith : 1 ≤ bx_LL a); nlinarith
  have vv := smc_vv24
  unfold smc_cϖ
  rw [abs_mul, abs_of_pos a0]
  have e : ∀ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x * (smc_ΩJ F a J x / bx_vv)| ≤ |smc_ϖ2 F a c ϖ x * smc_U F a g x| * (2 * (1 + cψ)) := fun x => by
    rw [abs_mul]
    by_cases h : F.nr a x ≤ sm_A a
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have o := smb_Om2 x
      rw [abs_div, abs_of_pos (by linarith : 0 < bx_vv)]
      refine (div_le_self (abs_nonneg _) (by linarith)).trans ((P.O4 y1 (by linarith)).trans ?_)
      nlinarith
    · have : smc_ϖ2 F a c ϖ x = 0 := by unfold smc_ϖ2; rw [ite_eq_right h]
      rw [this]; simp
  calc _ ≤ a * ∑ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x| * (2 * (1 + cψ)) := by gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => e x)
    _ ≤ a * (c * Cd * 40000 / (a * smb_y a ^ 100) * (2 * (1 + cψ))) := by rw [← sum_mul]; gcongr; exact Y.sw c0 R ϖ
    _ = _ := by field_simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_row (F : sm_Fam) (K0 M C CΘ Cs c Cd cψ : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ → 0 ≤ c →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g →
    ∀ {J u : F.Site a → F.Site a → ℝ}, smb_St F a t k (c' + 9) Cs M (sm_Rb a / a) J u Θ (fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x)) zb → smc_Ψ F a t cψ J →
      |∫ χ, (∑ x, smc_ϖ2 F a c ϖ x * smc_U F a g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - smc_cϖ F a c ϖ g J * ∫ χ, smc_X F a χ ^ (2 * m + 2) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨Cp, Cp0, hr⟩ := smc_rep F K0 M C CΘ Cs k c' m
  set D := 2 * m + 1 with hD
  set cM := smc_cM D with hcM
  have cM0 : 0 ≤ cM := by linarith [smc_cM1 D]
  refine ⟨|c| * |Cd| * 40000 * (Cp + |cψ| * cM * |K0| ^ m * |K0|), by positivity, ?_⟩
  intro a t Pl QW Q3 EY ωQ Ker ϖ zb Θ X c0 g R J u W P
  have Y := X.Y
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1; have c1 := P.c1; have d1 := R.C1
  rw [abs_of_nonneg c0, abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg (by linarith : 0 ≤ cψ), abs_of_nonneg (by linarith : 0 ≤ K0)]
  have K00 : 0 ≤ K0 := by linarith
  have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  set w := fun x => smc_ϖ2 F a c ϖ x * smc_U F a g x with hw
  set b := smc_β F K0 a t with hb
  have b0 : 0 ≤ b := by linarith
  have pX : ∀ n, smc_Po fun χ : F.Fld a => smc_X F a χ ^ n := fun n => smc_X_Po.pow n
  have i1 : ∀ x, Integrable (fun χ : F.Fld a => (χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D) (F.law a t) := fun x => by
    have : smc_Po fun χ : F.Fld a => χ x - ∑ y, J x y * χ y := by
      have := (smc_Po.coord x).add ((smc_Po.const (-1)).mul (smc_Po.lin (J x)))
      refine (congrArg smc_Po (funext fun χ => ?_)).mp this
      ring
    exact (this.mul (pX D)).int Y.A
  have i2 : ∀ x, Integrable (fun χ : F.Fld a => (∑ z, smc_eψ F a J x z * χ z) * smc_X F a χ ^ D) (F.law a t) := fun x => ((smc_Po.lin _).mul (pX D)).int Y.A
  have i3 : Integrable (fun χ : F.Fld a => smc_X F a χ ^ (2 * m + 2)) (F.law a t) := (pX _).int Y.A
  -- the decomposition
  have dec : ∀ χ : F.Fld a, (∑ x, w x * χ x) * smc_X F a χ ^ D = ∑ x, (w x * ((χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D) + w x * a * ((∑ z, smc_eψ F a J x z * χ z) * smc_X F a χ ^ D)) + smc_cϖ F a c ϖ g J * smc_X F a χ ^ (2 * m + 2) := fun χ => by
    have e1 : ∀ x, χ x = (χ x - ∑ y, J x y * χ y) + a * (∑ z, smc_eψ F a J x z * χ z) + a * (smc_ΩJ F a J x / bx_vv) * smc_X F a χ := fun x => by
      rw [smc_eψ_ap]; field_simp; ring
    have e2 : smc_cϖ F a c ϖ g J * smc_X F a χ ^ (2 * m + 2) = ∑ x, w x * (a * (smc_ΩJ F a J x / bx_vv) * smc_X F a χ) * smc_X F a χ ^ D := by
      unfold smc_cϖ; rw [mul_sum, sum_mul]; refine sum_congr rfl fun x _ => ?_
      rw [hw, hD]; ring
    rw [e2, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [e1 x]
    ring
  have ig : ∀ x, Integrable (fun χ : F.Fld a => w x * ((χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D) + w x * a * ((∑ z, smc_eψ F a J x z * χ z) * smc_X F a χ ^ D)) (F.law a t) := fun x => ((i1 x).const_mul _).add ((i2 x).const_mul _)
  have eI : ∫ χ, (∑ x, w x * χ x) * smc_X F a χ ^ D ∂F.law a t - smc_cϖ F a c ϖ g J * ∫ χ, smc_X F a χ ^ (2 * m + 2) ∂F.law a t =
      ∑ x, (w x * ∫ χ, (χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D ∂F.law a t + w x * a * ∫ χ, (∑ z, smc_eψ F a J x z * χ z) * smc_X F a χ ^ D ∂F.law a t) := by
    simp only [dec]
    rw [integral_add (integrable_finsetSum _ fun x _ => ig x) (i3.const_mul _), integral_const_mul, add_sub_cancel_right, integral_finsetSum _ fun x _ => ig x]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_add ((i1 x).const_mul _) ((i2 x).const_mul _), integral_const_mul, integral_const_mul]
  change |∫ χ, (∑ x, w x * χ x) * smc_X F a χ ^ D ∂F.law a t - _| ≤ _
  rw [eI]
  have hψ : ∀ x, F.nr a x ≤ sm_A a → |∫ χ, (∑ z, smc_eψ F a J x z * χ z) * smc_X F a χ ^ D ∂F.law a t| ≤ cM * (cψ * smb_y a ^ 5 * b ^ D) := fun x hx => by
    refine abs_integral_le_integral_abs.trans (smc_ψ1 Y.mm (smc_eψ F a J x) (by positivity) ((P.v2 x hx).trans ?_) D)
    rw [mul_pow, ← pow_mul]; gcongr <;> norm_num
  have bD : b ^ D ≤ K0 ^ m * (1 + F.S a t) ^ m * (K0 * smb_y a ^ 50) := by
    rw [hD, pow_succ, ← Y.βp m]; exact mul_le_mul_of_nonneg_left Y.βy (by positivity)
  set s := (1 + F.S a t) ^ m with hs
  have s0 : 0 ≤ s := by positivity
  set Q := Cp * (a * smb_y a ^ 94) * s + a * (cM * (cψ * smb_y a ^ 5 * (K0 ^ m * s * (K0 * smb_y a ^ 50)))) with hQ
  have Q0 : 0 ≤ Q := by positivity
  have tm : ∀ x, |w x * ∫ χ, (χ x - ∑ y, J x y * χ y) * smc_X F a χ ^ D ∂F.law a t + w x * a * ∫ χ, (∑ z, smc_eψ F a J x z * χ z) * smc_X F a χ ^ D ∂F.law a t| ≤ |w x| * Q := fun x => by
    by_cases h : F.nr a x ≤ sm_A a
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul (w x), abs_mul (w x * a), abs_mul (w x) a, abs_of_pos a0, hQ, mul_add, mul_assoc |w x| a]
      gcongr
      · exact hr X W x
      · exact (hψ x h).trans (by gcongr)
    · have : w x = 0 := by rw [hw]; dsimp only; unfold smc_ϖ2; rw [ite_eq_right h, zero_mul]
      rw [this]; simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => tm x).trans ?_)
  rw [← sum_mul]
  have p : ∀ n : ℕ, n + 1 ≤ 100 → smb_y a ^ n / smb_y a ^ 100 ≤ (smb_y a)⁻¹ := fun n hn => by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ y0, ← pow_succ]; exact pow_le_pow_right₀ y1 hn
  calc _ ≤ c * Cd * 40000 / (a * smb_y a ^ 100) * Q := by gcongr; exact Y.sw c0 R ϖ
    _ = c * Cd * 40000 * (Cp * s * (smb_y a ^ 94 / smb_y a ^ 100) + cψ * cM * K0 ^ m * K0 * s * (smb_y a ^ 55 / smb_y a ^ 100)) := by rw [hQ, show smb_y a ^ 55 = smb_y a ^ 5 * smb_y a ^ 50 by rw [← pow_add]]; field_simp
    _ ≤ c * Cd * 40000 * (Cp * s * (smb_y a)⁻¹ + cψ * cM * K0 ^ m * K0 * s * (smb_y a)⁻¹) := by gcongr <;> exact p _ (by norm_num)
    _ = _ := by ring
end Rg
