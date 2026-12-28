import FixedCoupling.RgSmcC34
/-!
# Prop. A, part C35: `E X^(2j+2)` against `Mo (j+1)`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_EX_j (B : sm_Base F) (Lw : smb_Law F a t) (n : ℕ) : smc_EX F a t n = ∫ o, smc_jl F a (F.kf a (smb_hX F a)) (smb_hX F a) o ^ n ∂smc_jP F a t := by
  have mg : Measurable fun o : F.Fld a × EuclideanSpace ℝ (F.Site a) => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 := by unfold Matrix.mulVec dotProduct; fun_prop
  have co : Continuous fun χ : F.Fld a => smc_X F a χ ^ n := (smb_lin_c (smb_hX F a)).pow n
  unfold smc_EX
  rw [Lw, integral_map mg.aemeasurable co.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  congr 1
  unfold smc_X smc_jl sm_Fam.kf
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring

lemma smc_Mo_j (B : sm_Base F) (r0 : 0 < F.ra a) (j : ℕ) : F.Mo a t j = ∫ o, smc_jl F a (smb_hX F a) (fun _ => 0) o ^ (2 * j) ∂smc_jP F a t := by
  have p1 := (sm_mu_new B a t).prob
  have p2 : IsProbabilityMeasure (st_P (F.DD a)) := (nw_wick_gauss (F.DD a)).prob
  have e : ∀ o : F.Fld a × EuclideanSpace ℝ (F.Site a), smc_jl F a (smb_hX F a) (fun _ => 0) o ^ (2 * j) = (∑ x, (a ^ 3 * F.O3 a x) * o.1 x) ^ (2 * j) / F.ra a ^ j * (1 : ℝ) := fun o => by
    have e1 : smc_jl F a (smb_hX F a) (fun _ => 0) o = (√(F.ra a))⁻¹ * ∑ x, (a ^ 3 * F.O3 a x) * o.1 x := by
      unfold smc_jl; simp only [zero_mul, sum_const_zero, add_zero]
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [show smb_hX F a x = a ^ 3 * F.O3 a x from rfl]; ring
    rw [e1, mul_pow, inv_pow, pow_mul (√_), Real.sq_sqrt r0.le]; ring
  simp only [e]
  unfold smc_jP
  have h := integral_prod_mul (μ := F.mu a t) (ν := st_P (F.DD a)) (fun f : F.Fld a => (∑ x, (a ^ 3 * F.O3 a x) * f x) ^ (2 * j) / F.ra a ^ j) (fun _ => (1 : ℝ))
  rw [h, integral_const, probReal_univ, one_smul, mul_one, integral_div]
  unfold sm_Fam.Mo
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun f => ?_)
  exact congrArg (· ^ (2 * j)) (bx_tfld_one (a := a) f)

lemma smc_jl_sub (c c' h : F.Site a → ℝ) (o : F.Fld a × EuclideanSpace ℝ (F.Site a)) : smc_jl F a c h o - smc_jl F a c' (fun _ => 0) o = smc_jl F a (fun u => c u - c' u) h o := by
  unfold smc_jl; simp only [zero_mul, sum_const_zero, add_zero, mul_sub, sub_mul, sum_sub_distrib]; ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The moments agree up to `y^-51 β^(2j+1)`.** -/
theorem smc_tr (F : sm_Fam) (K0 : ℝ) (k j : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → smb_Law F a t → |smc_EX F a t (2 * j + 2) - F.Mo a t (j + 1)| ≤ Cr / smb_y a ^ 51 * smc_β F K0 a t ^ (2 * j + 1) := by
  obtain ⟨Cz, Cz0, hz⟩ := smc_ZV F K0 k
  set n := 2 * j + 1 with hn
  set T0 := √(((2 * n - 1)‼ : ℝ) * 4 ^ n) with hT0
  refine ⟨(n + 1) * (√Cz * (2 * T0)), by positivity, ?_⟩
  intro a t Pl Y Lw
  have a0 := Y.a0; have y1 := Y.y1; have K1 := Y.K1; have b1 := Y.β1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have r1 := Y.A.O.r1
  have r0 : 0 < F.ra a := by linarith
  have := smc_jP_prob (F := F) (a := a) (t := t) Y.B
  set b := smc_β F K0 a t with hb
  have b0 : 0 ≤ b := by linarith
  have V1 : smc_JV F a t (F.kf a (smb_hX F a)) (smb_hX F a) ≤ 4 * b ^ 2 := by
    have h := Y.mm.hX
    change smc_JV F a t (F.kf a (smb_hX F a)) (smb_hX F a) ≤ b ^ 2 at h
    nlinarith [sq_nonneg b]
  have g0 : 0 ≤ F.GG a t (F.O3 a) (F.O3 a) := by
    unfold sm_Fam.GG
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn Y.B r0.le x y)) (abs_nonneg _))
  have V2 : smc_JV F a t (smb_hX F a) (fun _ => 0) ≤ 4 * b ^ 2 := by
    have e : smc_JV F a t (smb_hX F a) (fun _ => 0) = F.GG a t (F.O3 a) (F.O3 a) := by
      have := smc_GG_JV (F := F) (t := t) a0 (F.O3 a) fun _ => 0
      simp only [zero_mul, mul_zero, sum_const_zero, abs_zero, add_zero] at this
      exact this
    rw [e, Y.β2]
    have h := smb_S_GG (t := t) Y.B Y.A.O
    nlinarith [mul_le_mul_of_nonneg_right r1 g0, mul_nonneg (sub_nonneg.2 K1) (by linarith : 0 ≤ 1 + F.S a t)]
  have jv0 : ∀ c h : F.Site a → ℝ, 0 ≤ smc_JV F a t c h := fun c h => by
    unfold smc_JV
    exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn Y.B r0.le x y)) (abs_nonneg _))) (abs_nonneg _)
  have T2 : (T0 * b ^ n) ^ 2 = ((2 * n - 1)‼ : ℝ) * (4 * b ^ 2) ^ n := by
    rw [mul_pow, hT0, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_assoc]
  have bd : ∀ c h : F.Site a → ℝ, smc_JV F a t c h ≤ 4 * b ^ 2 → ∫ o, smc_jl F a c h o ^ (2 * n) ∂smc_jP F a t ≤ (T0 * b ^ n) ^ 2 := fun c h H => by
    rw [T2]; exact (smc_jm Y.B r0 a0 Y.hD c h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (jv0 c h) H n) (by positivity))
  have es : (√Cz / smb_y a ^ 51) ^ 2 = Cz / smb_y a ^ 102 := by rw [div_pow, Real.sq_sqrt Cz0, ← pow_mul]
  have hZ : ∫ o, (smc_jl F a (F.kf a (smb_hX F a)) (smb_hX F a) o - smc_jl F a (smb_hX F a) (fun _ => 0) o) ^ 2 ∂smc_jP F a t ≤ (√Cz / smb_y a ^ 51) ^ 2 := by
    simp only [smc_jl_sub]
    have h := smc_jm (t := t) Y.B r0 a0 Y.hD (fun u => F.kf a (smb_hX F a) u - smb_hX F a u) (smb_hX F a) 1
    rw [es]
    simp only [mul_one, pow_one] at h
    norm_num at h
    exact h.trans (hz Y)
  have iZ : Integrable (fun o => (smc_jl F a (F.kf a (smb_hX F a)) (smb_hX F a) o - smc_jl F a (smb_hX F a) (fun _ => 0) o) ^ 2) (smc_jP F a t) := by
    simp only [smc_jl_sub]; exact smc_jint Y.B _ _ 2
  have h := smc_pcmp (smc_jc _ _) (smc_jc _ _) (fun n => smc_jint Y.B _ _ n) (fun n => smc_jint Y.B _ _ n) iZ (by positivity) (T := T0 * b ^ n) (by positivity) hZ (bd _ _ V1) (bd _ _ V2)
  rw [smc_EX_j Y.B Lw, smc_Mo_j Y.B r0, show 2 * (j + 1) = n + 1 by omega, show 2 * j + 2 = n + 1 by omega]
  refine h.trans (le_of_eq ?_)
  ring
lemma smc_tr0 (Y : smc_Yy F K0 k Pl a t) (Lw : smb_Law F a t) : smc_EX F a t 0 = F.Mo a t 0 := by
  have r0 : 0 < F.ra a := by linarith [Y.A.O.r1]
  rw [smc_EX_j Y.B Lw, smc_Mo_j Y.B r0]; simp
end Rg
