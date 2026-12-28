import FixedCoupling.RgBxDef
import DSTriviality.RefSph
import DSTriviality.SphRot
import DSTriviality.SphLight

/-!
# Prop. S, part 6: Riemann sums of `Ω⁴`, `Ω⁵` with a rate
`smc_I5` : `∫Ω⁵ = ∫Ω⁴ = 8π²/3` (reflection of the sphere); `smc_ballZ` : sums over sets that contain the ball of radius `ρ` have error `C(a+ρ⁻²)`.
-/
open MeasureTheory Finset Filter Topology FlatTriviality
open DSTriviality DSTriviality.Current DSTriviality.Weak4
open DSTriviality.S4 (W W_pos W_cont W_den W_two area_chart area_int st_0 sp sp_cont)
set_option linter.unusedVariables false
namespace Rg

lemma smc_Wint {p : ℕ} (hp : 3 ≤ p) : Integrable fun x : Fin 4 → ℝ => W x ^ p :=
  g_int (W_cont.pow p) (r := ((2 * p : ℕ) : ℝ)) (by exact_mod_cast (by omega : 4 < 2 * p)) (W_dec' p)

lemma smc_I4 : ∫ x, W x ^ 4 = bx_vv := vol_val
theorem smc_I5 : ∫ x, W x ^ 5 = bx_vv := by
  set R : DSTriviality.S4.E5 ≃ₗᵢ[ℝ] DSTriviality.S4.E5 := LinearIsometryEquiv.neg ℝ with hR
  set h : S4 → ℝ := fun p => (p : R5) 0 with hh
  have m : Measurable h := by have : Continuous h := by fun_prop
                              exact this.measurable
  have z : ∫ p, h p ∂area = 0 := by
    have k := area_int R h
    have : ∀ p, h (DSTriviality.S4.tm R p) = - h p := fun p => by simp [hh, DSTriviality.S4.tm, hR]
    simp only [this, integral_neg] at k
    linarith
  rw [area_chart m] at z
  have e : ∀ y, W y ^ 4 * h (sp y) = W y ^ 5 - W y ^ 4 := fun y => by
    have : h (sp y) = W y - 1 := st_0 y
    rw [this]; ring
  simp only [e] at z
  rw [integral_sub (smc_Wint (by norm_num)) (smc_Wint (by norm_num)), smc_I4] at z
  linarith

lemma smc_Wq (x y : Fin 4 → ℝ) {δ : ℝ} (δ0 : 0 ≤ δ) (h : ∀ i, |x i - y i| ≤ δ) : W x ≤ (1 + 4 * δ + 4 * δ ^ 2) * W y := by
  have k : 1 + ∑ i, y i ^ 2 ≤ (1 + 4 * δ + 4 * δ ^ 2) * (1 + ∑ i, x i ^ 2) := by
    have t : ∀ i, y i ^ 2 ≤ x i ^ 2 + δ * (1 + x i ^ 2) + δ ^ 2 := fun i => by
      have h1 := abs_le.1 (h i)
      have : (y i - x i) * x i ≤ δ * |x i| := (le_abs_self _).trans (by rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))
      have a1 : 2 * |x i| ≤ 1 + x i ^ 2 := by nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]
      nlinarith [mul_le_mul_of_nonneg_left a1 δ0]
    have s := sum_le_sum fun i (_ : i ∈ univ) => t i
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    push_cast at s
    have X0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_nonneg δ0 X0, mul_nonneg (sq_nonneg δ) X0]
  have p : 0 < 1 + ∑ i, y i ^ 2 := by have : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
                                      linarith
  have q : 0 < 1 + ∑ i, x i ^ 2 := by have : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
                                      linarith
  unfold DSTriviality.S4.W
  rw [← mul_div_assoc, div_le_div_iff₀ q p]; linarith

lemma smc_Wp (p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x : Fin 4 → ℝ, |W (pt a (fl a x)) ^ p - W x ^ p| ≤ C * a * W x ^ p := by
  refine ⟨9 ^ p * (p * 8), by positivity, fun a a0 a1 x => ?_⟩
  set y := pt a (fl a x)
  have hn : ∀ i, |y i - x i| ≤ a := fun i => by have := (norm_le_pi_norm (y - x) i).trans (fl_near a0 x); simpa using this
  have h1 := smc_Wq y x a0.le hn
  have h2 := smc_Wq x y a0.le fun i => by rw [abs_sub_comm]; exact hn i
  have q : 1 + 4 * a + 4 * a ^ 2 ≤ 1 + 8 * a := by nlinarith
  have q9 : 1 + 8 * a ≤ 9 := by linarith
  have wx := W_pos x; have wy := W_pos y
  have h1 : W y ≤ (1 + 8 * a) * W x := h1.trans (by gcongr)
  have h2 : W x ≤ (1 + 8 * a) * W y := h2.trans (by gcongr)
  have P1 : (1 + 8 * a) ^ p ≤ 1 + 9 ^ p * (p * 8) * a := by
    have := one_add_mul_le_pow (a := -(8 * a / (1 + 8 * a))) (by rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith) p
    have e : 1 + -(8 * a / (1 + 8 * a)) = (1 + 8 * a)⁻¹ := by field_simp; ring
    rw [e, inv_pow] at this
    have p0 : 0 < (1 + 8 * a) ^ p := by positivity
    have k : (1 + 8 * a) ^ p * (1 + p * -(8 * a / (1 + 8 * a))) ≤ 1 := by
      calc _ ≤ (1 + 8 * a) ^ p * ((1 + 8 * a) ^ p)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ p0.ne'
    have k2 : 8 * a / (1 + 8 * a) ≤ 8 * a := div_le_self (by positivity) (by linarith)
    have k3 : (1 + 8 * a) ^ p * (p * (8 * a / (1 + 8 * a))) ≤ 9 ^ p * (p * (8 * a)) := by gcongr
    linarith
  have u1 : W y ^ p ≤ (1 + 9 ^ p * (p * 8) * a) * W x ^ p := by
    calc _ ≤ ((1 + 8 * a) * W x) ^ p := by gcongr
      _ = (1 + 8 * a) ^ p * W x ^ p := by rw [mul_pow]
      _ ≤ _ := by gcongr
  have u2 : W x ^ p ≤ (1 + 9 ^ p * (p * 8) * a) * W y ^ p := by
    calc _ ≤ ((1 + 8 * a) * W y) ^ p := by gcongr
      _ = (1 + 8 * a) ^ p * W y ^ p := by rw [mul_pow]
      _ ≤ _ := by gcongr
  rw [abs_le]
  constructor
  · by_cases c : W y ^ p ≤ W x ^ p
    · have : 9 ^ p * (p * 8) * a * W y ^ p ≤ 9 ^ p * (p * 8) * a * W x ^ p := by gcongr
      linarith
    · have : 0 ≤ 9 ^ p * (p * 8) * a * W x ^ p := by positivity
      linarith [not_le.1 c]
  · linarith

theorem smc_rate {p : ℕ} (hp : 3 ≤ p) : ∃ C, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → (Summable fun k : Z4 => W (pt a k) ^ p) ∧ |a ^ 4 * ∑' k : Z4, W (pt a k) ^ p - ∫ x, W x ^ p| ≤ C * a := by
  obtain ⟨C, C0, h⟩ := smc_Wp p
  have I0 : 0 ≤ ∫ x : Fin 4 → ℝ, W x ^ p := integral_nonneg fun x => (pow_pos (W_pos x) p).le
  refine ⟨C * ∫ x : Fin 4 → ℝ, W x ^ p, by positivity, fun a a0 a1 => ?_⟩
  have r4 : (4 : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < 2 * p)
  refine ⟨riem_sum (g := fun x => W x ^ p) (W_cont.pow p) r4 (W_dec' p) a0 a1, ?_⟩
  have i := smc_Wint hp
  have j : Integrable fun x : Fin 4 → ℝ => W (pt a (fl a x)) ^ p - W x ^ p := by
    refine (i.const_mul (C * a)).mono' ?_ (ae_of_all _ fun x => ?_)
    · refine AEStronglyMeasurable.sub ?_ i.1
      exact ((measurable_of_countable fun k : Z4 => W (pt a k) ^ p).comp (fl_meas a)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact h a a0 a1 x
  have j2 : Integrable fun x : Fin 4 → ℝ => W (pt a (fl a x)) ^ p := (j.add i).congr (ae_of_all _ fun x => by simp)
  have e := int_fib (F := fun k : Z4 => W (pt a k) ^ p) (fl_meas a) (pow_pos a0 4).le (fl_vol a0) j2
  rw [← e, ← integral_sub j2 i]
  calc _ ≤ ∫ x : Fin 4 → ℝ, |W (pt a (fl a x)) ^ p - W x ^ p| := abs_integral_le_integral_abs
    _ ≤ ∫ x : Fin 4 → ℝ, C * a * W x ^ p := integral_mono j.abs (i.const_mul _) (h a a0 a1)
    _ = _ := by rw [integral_const_mul]; ring

theorem smc_ballZ {p : ℕ} (hp : p = 4 ∨ p = 5) : ∃ C, 0 ≤ C ∧ ∀ a ρ : ℝ, 0 < a → a ≤ 1 → 1 ≤ ρ → ∀ s : Finset Z4, (∀ k : Z4, ∑ i, (pt a k i) ^ 2 ≤ ρ ^ 2 → k ∈ s) →
    |a ^ 4 * ∑ k ∈ s, W (pt a k) ^ p - bx_vv| ≤ C * (a + (ρ ^ 2)⁻¹) := by
  obtain ⟨C, C0, h⟩ := smc_rate (p := p) (by omega)
  obtain ⟨C3, C30, h3⟩ := smc_rate (p := 3) le_rfl
  have I3 : 0 ≤ ∫ x : Fin 4 → ℝ, W x ^ 3 := integral_nonneg fun x => (pow_pos (W_pos x) 3).le
  set M := ∫ x : Fin 4 → ℝ, W x ^ 3 with hM
  have Ip : ∫ x : Fin 4 → ℝ, W x ^ p = bx_vv := by rcases hp with rfl | rfl; exacts [smc_I4, smc_I5]
  refine ⟨C + 4 * (M + C3), by positivity, fun a ρ a0 a1 ρ1 s hs => ?_⟩
  obtain ⟨S, hr⟩ := h a a0 a1
  obtain ⟨S3, hr3⟩ := h3 a a0 a1
  rw [Ip] at hr
  have a4 : 0 < a ^ 4 := by positivity
  have t1 : a ^ 4 * ∑' k : Z4, W (pt a k) ^ p - a ^ 4 * ∑ k ∈ s, W (pt a k) ^ p = a ^ 4 * ∑' k : {k // k ∉ s}, W (pt a k) ^ p := by
    rw [← S.sum_add_tsum_subtype_compl s]; ring
  have t2 : ∑' k : {k // k ∉ s}, W (pt a k) ^ p ≤ 4 * (ρ ^ 2)⁻¹ * ∑' k : Z4, W (pt a k) ^ 3 := by
    calc _ ≤ ∑' k : {k // k ∉ s}, 4 * (ρ ^ 2)⁻¹ * W (pt a k) ^ 3 := by
          refine Summable.tsum_le_tsum (fun k => ?_) (S.subtype _) ((S3.subtype _).mul_left _)
          have k1 : ρ ^ 2 < ∑ i, (pt a k i) ^ 2 := by by_contra hc; exact k.2 (hs _ (not_lt.1 hc))
          have wp := W_pos (pt a k); have w2 := W_two (pt a k)
          have w1 : W (pt a k) ≤ 2 * (ρ ^ 2)⁻¹ := by
            unfold DSTriviality.S4.W; rw [div_eq_mul_inv]; gcongr; linarith
          rcases hp with rfl | rfl
          · calc _ = W (pt a k) * W (pt a k) ^ 3 := by ring
              _ ≤ 4 * (ρ ^ 2)⁻¹ * W (pt a k) ^ 3 := by gcongr; have : 0 < (ρ ^ 2)⁻¹ := by positivity
                                                       linarith
          · calc _ = W (pt a k) * W (pt a k) * W (pt a k) ^ 3 := by ring
              _ ≤ 2 * (2 * (ρ ^ 2)⁻¹) * W (pt a k) ^ 3 := by gcongr
              _ = _ := by ring
      _ = 4 * (ρ ^ 2)⁻¹ * ∑' k : {k // k ∉ s}, W (pt a k) ^ 3 := tsum_mul_left
      _ ≤ _ := by
          gcongr
          exact Summable.tsum_subtype_le (fun k : Z4 => W (pt a k) ^ 3) {k | k ∉ s} (fun k => (pow_pos (W_pos _) 3).le) S3
  have t3 : a ^ 4 * ∑' k : Z4, W (pt a k) ^ 3 ≤ M + C3 := by have := (abs_le.1 hr3).2; nlinarith
  have t4 : 0 ≤ ∑' k : {k // k ∉ s}, W (pt a k) ^ p := tsum_nonneg fun k => (pow_pos (W_pos _) p).le
  have t5 : a ^ 4 * ∑' k : {k // k ∉ s}, W (pt a k) ^ p ≤ 4 * (ρ ^ 2)⁻¹ * (M + C3) := by
    calc _ ≤ a ^ 4 * (4 * (ρ ^ 2)⁻¹ * ∑' k : Z4, W (pt a k) ^ 3) := by gcongr
      _ = 4 * (ρ ^ 2)⁻¹ * (a ^ 4 * ∑' k : Z4, W (pt a k) ^ 3) := by ring
      _ ≤ _ := by gcongr
  have r0 : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
  have e : (C + 4 * (M + C3)) * (a + (ρ ^ 2)⁻¹) = C * a + 4 * (ρ ^ 2)⁻¹ * (M + C3) + (C * (ρ ^ 2)⁻¹ + 4 * (M + C3) * a) := by ring
  have e0 : 0 ≤ C * (ρ ^ 2)⁻¹ + 4 * (M + C3) * a := by positivity
  have := mul_nonneg a4.le t4
  rw [e]
  have h' := abs_le.1 hr
  rw [abs_le]; constructor <;> linarith
end Rg
