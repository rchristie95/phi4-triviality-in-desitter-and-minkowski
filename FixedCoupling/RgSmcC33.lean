import FixedCoupling.RgSmcC32
import FixedCoupling.RgSmcC22
import FixedCoupling.RgSmcC2
/-!
# Prop. A, part C33: the kernels of `X` seen through `𝔨`, and the noise
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- A slowly varying weight of small mass has small variance: `GG f f ≤ C (a⁴ ∑ w')² S`. -/
lemma smc_GGw (B : sm_Base F) (O : smb_Ok F a t) (a1 : a ≤ 1) (sd : ∀ r : ℕ, a * r ≤ 8 → 2 * r < F.L ^ F.N a) {f w w' : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (w0 : ∀ x, 0 ≤ w' x) (hf : ∀ y, |f y| ≤ w y)
    (hw : ∀ (r : ℕ) y z, a * r ≤ 2 → z ∈ smb_cu y r → w y ≤ c * w' z) : F.GG a t f f ≤ 1024 * (2049 / 2) ^ 6 * (c * (a ^ 4 * ∑ x, w' x)) ^ 2 * F.S a t := by
  classical
  have a0 := O.a0
  obtain ⟨r, r1, h1, h2⟩ := smb_unit a0 a1 (le_refl (1 : ℝ))
  have h8 : a * r ≤ 8 := by linarith
  have r0 : (0 : ℝ) < r + 1 := by positivity
  have key := smb_cov B O (f := f) (p := fun x => c / (r + 1) ^ 4 * w' x) (fun x => mul_nonneg (by positivity) (w0 x)) (r := r) (fun y => by
    have h1 : ∑ z ∈ smb_cu y r, |f y| / ((r : ℝ) + 1) ^ 4 ≤ ∑ z, c / ((r : ℝ) + 1) ^ 4 * w' z * if y ∈ smb_cu z r then 1 else 0 := by
      refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (smb_cu y r)) fun z _ _ => mul_nonneg (mul_nonneg (by positivity) (w0 z)) (by split_ifs <;> norm_num))
      rw [ite_eq_left (smb_cu_symm.1 hz), mul_one]
      calc _ ≤ c * w' z / ((r : ℝ) + 1) ^ 4 := div_le_div_of_nonneg_right ((hf y).trans (hw r y z (by linarith) hz)) (by positivity)
        _ = _ := by ring
    refine le_trans ?_ h1
    rw [sum_const, nsmul_eq_mul]
    have := smb_cu_card_ge y (sd r h8)
    calc |f y| = (r + 1 : ℝ) ^ 4 * (|f y| / (r + 1) ^ 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this (div_nonneg (abs_nonneg _) (by positivity)))
  have W0 : 0 ≤ ∑ x, w' x := sum_nonneg fun x _ => w0 x
  have s : ∑ x : F.Site a, c / ((r : ℝ) + 1) ^ 4 * w' x ≤ c * (a ^ 4 * ∑ x, w' x) := by
    rw [← mul_sum]
    calc _ = c * (a ^ 4 * ∑ x, w' x) * (1 / (a * (r + 1)) ^ 4) := by field_simp
      _ ≤ c * (a ^ 4 * ∑ x, w' x) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
      _ = _ := mul_one _
  have s0 : 0 ≤ ∑ x : F.Site a, c / ((r : ℝ) + 1) ^ 4 * w' x := sum_nonneg fun x _ => mul_nonneg (by positivity) (w0 x)
  have Q0 := smb_Q_nn B (t := t) (by linarith [O.r1]) r
  have QS := smb_Q_le_S B O h8
  calc _ ≤ 256 * a ^ 8 * (c * (a ^ 4 * ∑ x, w' x)) ^ 2 * smb_Q F a t r := key.trans (by gcongr)
    _ = 256 * (c * (a ^ 4 * ∑ x, w' x)) ^ 2 * (a ^ 8 * smb_Q F a t r) := by ring
    _ ≤ 256 * (c * (a ^ 4 * ∑ x, w' x)) ^ 2 * (4 * (2049 / 2) ^ 6 * F.S a t) := by gcongr
    _ = _ := by ring

lemma smc_GG_JV (a0 : 0 < a) (f h : F.Site a → ℝ) : smc_JV F a t (fun x => a ^ 3 * f x) h = F.GG a t f f + |∑ x, ∑ y, h x * F.DD a x y * h y| := by
  unfold smc_JV sm_Fam.GG
  congr 1
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun y _ => ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]; ring

/-- The noise. -/
lemma smc_ns (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) : |∑ x, ∑ y, smb_hX F a x * F.DD a x y * smb_hX F a y| ≤ 81 * k ^ 5 * 2049 ^ 3 * 8 * 40000 * (a * smb_s F a) ^ 2 := by
  have a0 := A.O.a0
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have hh : ∀ x, 0 ≤ smb_hX F a x := fun x => mul_nonneg (by positivity) (smb_O3_pos x).le
  have O8 : ∀ x : F.Site a, F.O3 a x ≤ 8 := fun x => by unfold sm_Fam.O3; have := pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om2 x) 3; norm_num at this; exact this
  have row : ∀ x, ∑ y, |F.DD a x y| * smb_hX F a y ≤ 81 * k ^ 5 * (smb_s F a) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x)) := fun x => by
    classical
    have h1 : ∀ y, |F.DD a x y| * smb_hX F a y ≤ if y ∈ smb_cu x (k * smb_s F a) then k / (smb_s F a : ℝ) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x)) else 0 := fun y => by
      split_ifs with h
      · refine mul_le_mul (A.K.db x y) ?_ (hh y) (by positivity)
        have h2 := pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow a0 (by push_cast; exact hr) (smb_cu_symm.1 h)) 3
        rw [mul_pow] at h2
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      · have : F.DD a x y = 0 := by by_contra e; exact h (A.K.ds x y e)
        rw [this, abs_zero, zero_mul]
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    have o := (smb_O3_pos (F := F) x).le
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    calc _ ≤ 81 * k ^ 4 * (smb_s F a : ℝ) ^ 4 * (k / (smb_s F a : ℝ) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x))) := by
          refine mul_le_mul_of_nonneg_right (smb_near x A.K.k1 A.K.s1) (by positivity)
      _ = _ := by field_simp
  have O34 := smb_O3_sum (F := F) a0 A.a1
  calc _ ≤ ∑ x, smb_hX F a x * ∑ y, |F.DD a x y| * smb_hX F a y := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_)
        rw [mul_sum]; refine sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hh x), abs_of_nonneg (hh y), mul_assoc]
    _ ≤ ∑ x, a ^ 3 * 8 * (81 * k ^ 5 * (smb_s F a) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x))) := sum_le_sum fun x _ => by
        have o := (smb_O3_pos (F := F) x).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (O8 x) (by positivity)) (row x) (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hh y)) (by positivity)
    _ = 81 * k ^ 5 * 2049 ^ 3 * 8 * (a ^ 6 * (smb_s F a) ^ 2) * ∑ x : F.Site a, F.O3 a x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 81 * k ^ 5 * 2049 ^ 3 * 8 * (a ^ 6 * (smb_s F a) ^ 2) * (40000 / a ^ 4) := by gcongr
    _ = _ := by field_simp
end Rg
