import FixedCoupling.RgSmcC21
import FixedCoupling.RgSmcA8
/-!
# Prop. A, part C22: the linear row integrated; `∑ hX U = 𝗏 + O(y⁻¹)`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_A2 (l1 : 100 ≤ bx_LL a) : sm_A a ^ 2 = smb_y a ^ 125 ∧ 0 < sm_A a ∧ sm_A a ≤ √(bx_LL a) := by
  have l0 : 0 < bx_LL a := by linarith
  have e : sm_A a ^ 2 = smb_y a ^ 125 := by
    rw [smb_y_pow l1, smc_A_eq (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul l0.le]; norm_num
  refine ⟨e, by rw [smc_A_eq (by linarith)]; positivity, ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [e, ← smb_y200 l1]; exact pow_le_pow_right₀ (smb_y1 l1) (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_lin (F : sm_Fam) (K0 M C Cd : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
      |∫ χ, (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - 2 * (1 - F.tau a t) * ∫ χ, smc_X F a χ ^ (2 * m + 2) ∂F.law a t
        - ∫ χ, (∑ x, smc_ϖ2 F a (C * (18 * F.L ^ 2 + 24 * F.Ct)) ϖ x * smc_U F a g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨Ce, Ce0, he⟩ := smc_er F K0 M C Cd k c'
  set cl := smc_cL k k K0 k with hcl
  refine ⟨smc_c9 (2 * m + 1) * |K0| ^ m * (Ce * |cl| * (3 + |K0|)), by have := smc_c9_1 (2 * m + 1); positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3
  have Y := X.Y
  have he := he X R g3
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1
  have y0 : 0 < smb_y a := by linarith
  have l0 : 0 < bx_LL a := by linarith
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have cl0 : 0 ≤ cl := by
    rw [hcl]; unfold smc_cL
    have := smb_c10_1 Y.A.K.k1
    have : 0 ≤ K0 := by linarith
    positivity
  rw [abs_of_nonneg (by linarith : 0 ≤ K0), abs_of_nonneg cl0]
  have A := Y.A
  have pX := (smc_X_Po (F := F) (a := a)).pow (2 * m + 1)
  set v2 : F.Site a → ℝ := fun x => smc_ϖ2 F a (C * (18 * F.L ^ 2 + 24 * F.Ct)) ϖ x * smc_U F a g x with hv2
  set e : F.Site a → ℝ := fun x => smc_lc F a t ϖ zb g x - 2 * (1 - F.tau a t) * smb_hX F a x - v2 x with he'
  have i1 := ((smc_Po.lin (smc_lc F a t ϖ zb g)).mul pX).int A
  have i2 := (((smc_X_Po (F := F) (a := a)).pow (2 * m + 2)).int A).const_mul (2 * (1 - F.tau a t))
  have i3 := ((smc_Po.lin v2).mul pX).int A
  have eq : ∫ χ, (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - 2 * (1 - F.tau a t) * ∫ χ, smc_X F a χ ^ (2 * m + 2) ∂F.law a t - ∫ χ, (∑ x, v2 x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t =
      ∫ χ, (∑ x, e x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t := by
    have i12 : Integrable (fun χ => (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) - 2 * (1 - F.tau a t) * smc_X F a χ ^ (2 * m + 2)) (F.law a t) := i1.sub i2
    rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    have h : ∑ x, e x * χ x = ∑ x, smc_lc F a t ϖ zb g x * χ x - 2 * (1 - F.tau a t) * smc_X F a χ - ∑ x, v2 x * χ x := by
      simp only [he', smc_X, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    dsimp only
    rw [h]; ring
  rw [eq]
  refine (smc_lin1 Y.mm e m).trans ?_
  have κ0 : ∀ y, 0 ≤ smb_κ F a t y := fun y => smb_GGk_nn Y.B Y.mm.r0 _ _
  obtain ⟨s1, s2, s3⟩ := smc_sums Y (Nat.cast_nonneg k) (by omega) (smc_Le_dl Y.A.K Y.hD)
  have s3a := s3 (2 * √(bx_LL a)) (by linarith)
  obtain ⟨eA, A0, -⟩ := smc_A2 (a := a) l1
  have s3b := s3 (sm_A a) A0
  rw [← hcl] at s1 s2 s3a s3b
  rw [eA] at s3b
  rw [show (2 * √(bx_LL a)) ^ 2 = 2 ^ 2 * smb_y a ^ 200 by rw [mul_pow, q2, smb_y200 l1]] at s3a
  have K00 : 0 ≤ K0 := by linarith
  have S1 := Y.S1
  have key : ∑ y, |e y| * smb_κ F a t y ≤ Ce * cl * (3 + K0) * (smb_y a)⁻¹ := by
    have pn : ∀ n : ℕ, 1 ≤ n → 1 / smb_y a ^ n ≤ (smb_y a)⁻¹ := fun n hn => by rw [one_div]; exact inv_anti₀ y0 (le_self_pow₀ y1 (by omega))
    calc _ ≤ ∑ y, (Ce / smb_y a ^ 200 * (a ^ 3 * (F.Om a y * smc_ζz F a y * smb_κ F a t y)) + Ce / smb_y a ^ 102 * (a ^ 3 * (F.O3 a y * smb_κ F a t y)) + Ce * (a ^ 3 * ((if 2 * √(bx_LL a) < F.nr a y then F.O3 a y else 0) * smb_κ F a t y)) + Ce / smb_y a ^ 100 * (a ^ 3 * ((if sm_A a < F.nr a y then F.O3 a y else 0) * smb_κ F a t y))) :=
          sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (he y) (κ0 y)).trans (le_of_eq (by ring))
      _ = Ce / smb_y a ^ 200 * (a ^ 3 * ∑ y, F.Om a y * smc_ζz F a y * smb_κ F a t y) + Ce / smb_y a ^ 102 * (a ^ 3 * ∑ y, F.O3 a y * smb_κ F a t y) + Ce * (a ^ 3 * ∑ y, (if 2 * √(bx_LL a) < F.nr a y then F.O3 a y else 0) * smb_κ F a t y) + Ce / smb_y a ^ 100 * (a ^ 3 * ∑ y, (if sm_A a < F.nr a y then F.O3 a y else 0) * smb_κ F a t y) := by
          simp only [sum_add_distrib, ← mul_sum]
      _ ≤ Ce / smb_y a ^ 200 * (cl * smb_y a ^ 168) + Ce / smb_y a ^ 102 * (cl * (K0 * smb_y a ^ 100)) + Ce * (cl * (smb_y a ^ 102 / (2 ^ 2 * smb_y a ^ 200))) + Ce / smb_y a ^ 100 * (cl * (smb_y a ^ 102 / smb_y a ^ 125)) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left s2 (by positivity)
          · exact mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left S1 cl0)) (by positivity)
          · exact mul_le_mul_of_nonneg_left s3a Ce0
          · exact mul_le_mul_of_nonneg_left s3b (by positivity)
      _ = Ce * cl * (1 / smb_y a ^ 32 + K0 * (1 / smb_y a ^ 2) + 1 / 4 * (1 / smb_y a ^ 98) + 1 / smb_y a ^ 123) := by
          rw [show 200 = 168 + 32 by norm_num, show 102 = 100 + 2 by norm_num, pow_add _ 168, pow_add _ 100 2]
          have e1 : smb_y a ^ 168 * smb_y a ^ 32 = smb_y a ^ 100 * smb_y a ^ 2 * smb_y a ^ 98 := by rw [← pow_add, ← pow_add, ← pow_add]
          have e2 : smb_y a ^ 125 = smb_y a ^ 2 * smb_y a ^ 123 := by rw [← pow_add]
          have t1 : Ce / (smb_y a ^ 168 * smb_y a ^ 32) * (cl * smb_y a ^ 168) = Ce * cl * (1 / smb_y a ^ 32) := by field_simp
          have t3 : Ce * (cl * (smb_y a ^ 100 * smb_y a ^ 2 / (2 ^ 2 * (smb_y a ^ 168 * smb_y a ^ 32)))) = Ce * cl * (1 / 4 * (1 / smb_y a ^ 98)) := by rw [e1]; field_simp; norm_num
          have t2 : Ce / (smb_y a ^ 100 * smb_y a ^ 2) * (cl * (K0 * smb_y a ^ 100)) = Ce * cl * (K0 * (1 / smb_y a ^ 2)) := by field_simp
          have t4 : Ce / smb_y a ^ 100 * (cl * (smb_y a ^ 100 * smb_y a ^ 2 / smb_y a ^ 125)) = Ce * cl * (1 / smb_y a ^ 123) := by rw [e2]; field_simp
          rw [t1, t2, t3, t4]; ring
      _ ≤ Ce * cl * ((smb_y a)⁻¹ + K0 * (smb_y a)⁻¹ + 1 / 4 * (smb_y a)⁻¹ + (smb_y a)⁻¹) := by
          gcongr Ce * cl * (?_ + K0 * ?_ + 1 / 4 * ?_ + ?_)
          · exact pn 32 (by norm_num)
          · exact pn 2 (by norm_num)
          · exact pn 98 (by norm_num)
          · exact pn 123 (by norm_num)
      _ ≤ _ := by
          have : 0 ≤ Ce * cl * (smb_y a)⁻¹ := by positivity
          nlinarith
  have c90 : 0 ≤ smc_c9 (2 * m + 1) := by linarith [smc_c9_1 (2 * m + 1)]
  have b0 : 0 ≤ smc_β F K0 a t ^ (2 * m) := by have := Y.β1; positivity
  refine (mul_le_mul_of_nonneg_left key (mul_nonneg c90 b0)).trans (le_of_eq ?_)
  rw [Y.βp m]; ring
end Rg
