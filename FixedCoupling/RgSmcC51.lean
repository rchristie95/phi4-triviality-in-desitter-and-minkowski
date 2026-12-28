import FixedCoupling.RgSmcC43
import FixedCoupling.RgSmcC48
import FixedCoupling.RgSmcC49
import FixedCoupling.RgSmcC50
/-!
# The other modes, part C51: the equation of motion for `Xⁿ` against a direction: `smc_cen`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The cubic term in its two parts, for any polynomial. -/
lemma smc_splitX (A : smb_At F a t k) (a0 : 0 < a) (G0 : 0 ≤ F.G a) (J : F.Site a → F.Site a → ℝ) {X : F.Fld a → ℝ} (pX : smc_Po X) (g : F.Site a → ℝ) :
    |∫ χ, X χ * smc_Pq F a g χ ∂F.law a t| ≤ a ^ 3 * ∑ y, |smc_U F a g y| * |F.G a * ∫ χ, sm_q3 J y χ * X χ ∂F.law a t|
      + F.G a * (a ^ 3 * ∑ y, |smc_U F a g y| * |∫ χ, sm_Mx J y χ ^ 3 * X χ ∂F.law a t|) := by
  have pM : ∀ y, smc_Po fun χ : F.Fld a => sm_Mx J y χ := fun y => by
    have e : (fun χ : F.Fld a => sm_Mx J y χ) = fun χ => ∑ z, (J y z / a) * χ z := by funext χ; unfold sm_Mx; rw [sum_div]; exact sum_congr rfl fun z _ => by ring
    rw [e]; exact smc_Po.lin _
  have pM3 := fun y => (((pM y).pow 3).mul pX).int A
  have pq : ∀ y, Integrable (fun χ => sm_q3 J y χ * X χ) (F.law a t) := fun y => by
    have e : (fun χ : F.Fld a => sm_q3 J y χ * X χ) = fun χ => ((a⁻¹ * χ y) ^ 3 - (3 * F.cc a * a⁻¹) * χ y - sm_Mx J y χ ^ 3) * X χ := by
      funext χ; unfold sm_q3; ring
    rw [e]
    exact ((((((smc_Po.coord y).cmul a⁻¹).pow 3).sub ((smc_Po.coord y).cmul (3 * F.cc a * a⁻¹))).sub ((pM y).pow 3)).mul pX).int A
  have e : ∀ χ : F.Fld a, X χ * smc_Pq F a g χ = ∑ y, F.G a * a ^ 3 * smc_U F a g y * (sm_q3 J y χ * X χ + sm_Mx J y χ ^ 3 * X χ) := fun χ => by
    unfold smc_Pq
    generalize X χ = X
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold sm_q3 sm_Fam.cc; field_simp; ring
  have e2 : ∫ χ, X χ * smc_Pq F a g χ ∂F.law a t = ∑ y, F.G a * a ^ 3 * smc_U F a g y * (∫ χ, sm_q3 J y χ * X χ ∂F.law a t + ∫ χ, sm_Mx J y χ ^ 3 * X χ ∂F.law a t) := by
    simp only [e]
    rw [integral_finsetSum _ fun y _ => show Integrable (fun χ => F.G a * a ^ 3 * smc_U F a g y * (sm_q3 J y χ * X χ + sm_Mx J y χ ^ 3 * X χ)) (F.law a t) from ((pq y).add (pM3 y)).const_mul _]
    exact sum_congr rfl fun y _ => by rw [integral_const_mul, ← integral_add (pq y) (pM3 y)]
  rw [e2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have a3 : |a ^ 3| = a ^ 3 := abs_of_pos (by positivity)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg G0, a3]
  have := abs_add_le (∫ χ, sm_q3 J y χ * X χ ∂F.law a t) (∫ χ, sm_Mx J y χ ^ 3 * X χ ∂F.law a t)
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))

lemma smc_fdn {V : Type*} [Fintype V] (h U : V → ℝ) (n : ℕ) (χ : V → ℝ) : fderiv ℝ (fun χ : V → ℝ => (∑ x, h x * χ x) ^ n) χ U = n * (∑ x, h x * χ x) ^ (n - 1) * ∑ x, h x * U x := by
  have e : ∀ χ : V → ℝ, ∑ x, h x * χ x = (∑ x, h x • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x)) χ := fun χ => by simp [_root_.sum_apply]
  simp only [e]
  rw [((∑ x, h x • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x)).hasFDerivAt.pow n).fderiv]
  simp [mul_assoc]

lemma smc_cdn {V : Type*} [Fintype V] (h : V → ℝ) (n : ℕ) : ContDiff ℝ 1 (fun χ : V → ℝ => (∑ x, h x * χ x) ^ n) := by fun_prop

/-- `U ≈ a g` against `f`. -/
lemma smc_IU (a0 : 0 < a) (s1 : 1 ≤ smb_s F a) (as : a * smb_s F a ≤ 1) {Kw : ℝ} (K0 : 0 ≤ Kw)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then Kw * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0)
    {f g : F.Site a → ℝ} {Cf κ : ℝ} (Cf0 : 0 ≤ Cf) (hf : ∀ y, |f y| ≤ Cf * F.O3 a y) (Hg : a ^ 2 * ∑ y, |smc_H g y| ≤ κ) :
    |∑ y, a ^ 3 * f y * smc_U F a g y - F.I a fun y => f y * g y| ≤ 512000 * Cf * Kw * κ * (a * smb_s F a) ^ 2 := by
  have op := fun y : F.Site a => smc_O_pos (a := a) y
  have o2 := fun y : F.Site a => smc_O_le (a := a) y
  have h := smc_Ug_O2 a0 s1 as K0 hW g
  have e : ∑ y, a ^ 3 * f y * smc_U F a g y - (F.I a fun y => f y * g y) = ∑ y, a ^ 3 * f y * (smc_U F a g y - a * g y) := by
    unfold sm_Fam.I; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [e]
  have h2 : ∑ z, F.Om a z ^ 2 * |smc_H g z| ≤ 4 * ∑ z, |smc_H g z| := by
    rw [mul_sum]; refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := op z; have := o2 z; change smc_O a z ^ 2 ≤ 4; nlinarith
  calc _ ≤ ∑ y, a ^ 3 * (2 * Cf) * (F.Om a y ^ 2 * |smc_U F a g y - a * g y|) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ((hf y).trans ?_) (by positivity)
        have := op y; have := o2 y
        have : F.O3 a y ≤ 2 * F.Om a y ^ 2 := by change smc_O a y ^ 3 ≤ 2 * smc_O a y ^ 2; nlinarith [sq_nonneg (smc_O a y)]
        calc _ ≤ Cf * (2 * F.Om a y ^ 2) := mul_le_mul_of_nonneg_left this Cf0
          _ = _ := by ring)
    _ = a ^ 3 * (2 * Cf) * ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y| := (mul_sum _ _ _).symm
    _ ≤ a ^ 3 * (2 * Cf) * (a * (64000 * Kw * (smb_s F a : ℝ) ^ 2) * (4 * ∑ z, |smc_H g z|)) := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
    _ = 512000 * Cf * Kw * (a * smb_s F a) ^ 2 * (a ^ 2 * ∑ z, |smc_H g z|) := by ring
    _ ≤ 512000 * Cf * Kw * (a * smb_s F a) ^ 2 * κ := mul_le_mul_of_nonneg_left Hg (by positivity)
    _ = _ := by ring

lemma smc_at {c W Y m1 m2 m3 m4 q φ : ℝ} {m : ℕ} (c0 : 0 ≤ c) (Y1 : 1 ≤ Y) (h1 : m1 ≤ c * Y ^ m) (h2 : m2 ≤ c * Y ^ m) (h3 : m3 ≤ c * Y ^ m) (h4 : m4 ≤ c * Y ^ m) (m40 : 0 ≤ m4) (q0 : 0 ≤ q) (hq : q ≤ (Y ^ (m + 3))⁻¹) (φ0 : 0 ≤ φ) (hφ : φ ≤ W * Y ^ 2) :
    (m1 + m2 + m3 + φ * m4) * q ≤ (3 * c + W * c) * Y⁻¹ := by
  have W0 : 0 ≤ W := by by_contra h; nlinarith [pow_pos (by linarith : 0 < Y) 2]
  have Y0 : 0 < Y := by linarith
  have e1 : φ * m4 ≤ W * Y ^ 2 * (c * Y ^ m) := mul_le_mul hφ h4 m40 (by positivity)
  have e2 : c * Y ^ m ≤ c * Y ^ (m + 2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Y1 (by omega)) c0
  calc _ ≤ ((3 * c + W * c) * Y ^ (m + 2)) * q := mul_le_mul_of_nonneg_right (by
        have : W * Y ^ 2 * (c * Y ^ m) = W * c * Y ^ (m + 2) := by ring
        rw [add_mul]; linarith) q0
    _ ≤ ((3 * c + W * c) * Y ^ (m + 2)) * (Y ^ (m + 3))⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by field_simp; ring
end Rg
