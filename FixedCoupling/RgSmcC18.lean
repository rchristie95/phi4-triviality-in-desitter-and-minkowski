import FixedCoupling.RgSmcC17
/-!
# Prop. A, part C18: `smc_main`: the equation of `X^{2m+1}` with the linear and the cubic part explicit
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_main (F : sm_Fam) (K0 M C CΘ Cd : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
      |∫ χ, ((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - (2 * m + 1) * (∑ y, smb_hX F a y * smc_U F a g y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨CQ, hQ⟩ := smc_rowQ F K0 M C k c' m
  obtain ⟨C0r, C0r0, hr⟩ := smc_r0 F K0 M C k c'
  obtain ⟨Cf, Cf0, hF⟩ := smc_f2 F K0 M C Cd k c' (2 * m + 1)
  obtain ⟨Cp, Cp0, hp⟩ := smc_Ph F K0 M C Cd k c'
  set cM := smc_cM (2 * m + 1) with hcM
  set cN := smc_cM (2 * m) with hcN
  have cM0 : 0 ≤ cM := by linarith [smc_cM1 (2 * m + 1)]
  have cN0 : 0 ≤ cN := by linarith [smc_cM1 (2 * m)]
  refine ⟨|K0| ^ m * |K0| * (C0r * cM + (|CΘ| * Cp * cM + Cf + (2 * m + 1) * Cf * cN)) + |CQ|, by positivity, ?_⟩
  intro a t Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1
  rw [abs_of_nonneg (by linarith : 0 ≤ K0), abs_of_nonneg X.T0]
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  have b0 : 0 ≤ smc_β F K0 a t := by linarith
  have gb : ∀ y, |g y| ≤ F.Om a y := fun y => by rw [abs_of_nonneg (R.g0 y).1]; exact (R.g0 y).2
  have hQ := hQ X g gb g3
  have hr := hr X
  obtain ⟨hF, hx⟩ := hF X R
  have hp := hp X R g3
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have hU := smc_U_sm Y X.y4 gb g3
  have pc : smc_Po (smc_cu F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  set P : F.Fld a → ℝ := fun χ => (∑ x, ((F.p a * F.tl a t x + ϖ x) * smc_U F a g x - zb * ∑ μ, st_L μ (smc_U F a g) x) * χ x) + smc_cu F a g χ with hP
  have pP : smc_Po P := (smc_Po.lin _).add pc
  have mR : Measurable fun χ : F.Fld a => fderiv ℝ (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) χ (smc_U F a g) := measurable_fderiv_apply_const ℝ _ _
  have sc := smc_sc Y.mm X.hK X.L X.T0 X.cΘ X.oΘ X.sΘ (h := fun y => a * smc_H g y) (U := smc_U F a g) (smc_Uinv Y.B Y.ok g) (r0 := C0r / smb_y a ^ 60) (by positivity) pP mR (fun χ hχ => by
    have h := smc_force3 (show 2 ≤ F.q.P by have := Y.B.P8; omega) X.L X.T X.Co X.C0 Y.Z.g0.le a0.le (w := 5 * F.Ct * a ^ 2) (fun x => ⟨(Y.pw x).1, (Y.pw x).2.2⟩) (by linarith [smb_u1 Y.Z (M := 4 * M) (by linarith [X.M1])]) (by rw [es]; exact s1) hχ hU
    rw [es] at h
    refine le_trans (le_of_eq ?_) (h.trans hr)
    congr 1
    have e : P χ = (∑ x, (F.p a * F.tl a t x + ϖ x) * χ x * smc_U F a g x) - zb * (∑ x, χ x * ∑ μ, st_L μ (smc_U F a g) x) + F.G a * ∑ x, (χ x ^ 3 - 3 * F.C1 a 0 0 * χ x) * smc_U F a g x := by
      simp only [hP, smc_cu]; congr 1
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    have ec : sh_c1 (F.par a) (F.m a) = F.C1 a 0 0 := rfl
    rw [e, ec]
    change _ + (_ - _ + _) - _ = _ + _ + _ - _ - _
    ring) m
  have e2 : ∀ χ : F.Fld a, (∑ x, (a * smc_H g x) * χ x) + P χ = (∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ := fun χ => by
    simp only [hP]; rw [← add_assoc, ← sum_add_distrib]; congr 1
    exact sum_congr rfl fun x _ => by unfold smc_lc; ring
  simp only [e2] at sc
  refine sc.trans ?_
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have βp := Y.βp m
  set b := smc_β F K0 a t with hb
  have bD : b ^ (2 * m + 1) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 50) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left Y.βy (by positivity)
  have B0 : 0 ≤ b ^ (2 * m) := by positivity
  have t1 : C0r / smb_y a ^ 60 * (cM * b ^ (2 * m + 1)) ≤ b ^ (2 * m) * (K0 * (C0r * cM)) * (smb_y a)⁻¹ := by
    calc _ ≤ C0r / smb_y a ^ 60 * (cM * (b ^ (2 * m) * (K0 * smb_y a ^ 50))) := by gcongr
      _ = b ^ (2 * m) * (K0 * (C0r * cM)) * (1 / smb_y a ^ 10) := by rw [show 60 = 50 + 10 by norm_num, pow_add]; field_simp
      _ ≤ _ := by
          rw [one_div]; gcongr; exact le_self_pow₀ y1 (by norm_num)
  have t2 : (CΘ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) * (cM * b ^ (2 * m + 1)) + √(∫ χ, (((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ (2 * m + 1)) ^ 2 ∂F.law a t)
      + (2 * m + 1) * |∑ y, smb_hX F a y * smc_U F a g y| * (cN * b ^ (2 * m))) * q ≤ b ^ (2 * m) * (K0 * (CΘ * Cp * cM + Cf + (2 * m + 1) * Cf * cN)) * (smb_y a)⁻¹ := by
    have hy604 : smb_y a ^ 604 * q ≤ (smb_y a)⁻¹ := by
      have := X.yq (n := 605) (by norm_num)
      rw [pow_succ] at this
      rw [← one_div, le_div_iff₀ y0]
      calc _ = smb_y a ^ 604 * smb_y a * q := by ring
        _ ≤ 1 := this
    have T0 := X.T0
    have yy : 1 ≤ K0 * smb_y a ^ 604 := one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ y1)
    have h1 : CΘ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) * (cM * b ^ (2 * m + 1)) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 604) * (CΘ * Cp * cM) := by
      calc _ ≤ CΘ * (Cp * smb_y a ^ 554) * (cM * (b ^ (2 * m) * (K0 * smb_y a ^ 50))) := by gcongr
        _ = _ := by rw [show 604 = 554 + 50 by norm_num, pow_add]; ring
    have h2 : Cf * smb_y a ^ 554 * b ^ (2 * m + 1) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 604) * Cf := by
      calc _ ≤ Cf * smb_y a ^ 554 * (b ^ (2 * m) * (K0 * smb_y a ^ 50)) := by gcongr
        _ = _ := by rw [show 604 = 554 + 50 by norm_num, pow_add]; ring
    have h3 : (2 * m + 1) * |∑ y, smb_hX F a y * smc_U F a g y| * (cN * b ^ (2 * m)) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 604) * ((2 * m + 1) * Cf * cN) := by
      calc _ ≤ (2 * m + 1) * Cf * (cN * b ^ (2 * m)) := by gcongr
        _ = b ^ (2 * m) * 1 * ((2 * m + 1) * Cf * cN) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (b ^ (2 * m) * (K0 * smb_y a ^ 604) * (CΘ * Cp * cM) + b ^ (2 * m) * (K0 * smb_y a ^ 604) * Cf + b ^ (2 * m) * (K0 * smb_y a ^ 604) * ((2 * m + 1) * Cf * cN)) * q := mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 (hF.trans h2)) h3) q0
      _ = b ^ (2 * m) * (K0 * (CΘ * Cp * cM + Cf + (2 * m + 1) * Cf * cN)) * (smb_y a ^ 604 * q) := by ring
      _ ≤ _ := by gcongr
  have t0 : CQ * (smb_y a)⁻¹ * (1 + F.S a t) ^ m ≤ |CQ| * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by have := Y.S0; gcongr; exact le_abs_self _
  refine (add_le_add (add_le_add (hQ.trans t0) t1) t2).trans (le_of_eq ?_)
  rw [βp]; ring
end Rg
