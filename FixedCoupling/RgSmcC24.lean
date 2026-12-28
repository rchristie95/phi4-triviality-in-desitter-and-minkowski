import FixedCoupling.RgSmcC23
/-!
# Prop. A, part C24: moments of a linear form `ψ` with a small variance and a crude kernel bound, against powers of `X`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {β : ℝ}

lemma smc_cs2 (A : smb_At F a t k) {f g : F.Fld a → ℝ} (hf : smc_Po f) (hg : smc_Po g) {b c : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h1 : ∫ χ, f χ ^ 2 ∂F.law a t ≤ b ^ 2) (h2 : ∫ χ, g χ ^ 2 ∂F.law a t ≤ c ^ 2) :
    ∫ χ, |f χ * g χ| ∂F.law a t ≤ b * c := by
  have := A.pr
  refine (smb_cs hf.1.aestronglyMeasurable hg.1.aestronglyMeasurable ((hf.pow 2).int A) ((hg.pow 2).int A)).trans ?_
  exact mul_le_mul (Real.sqrt_le_iff.2 ⟨b0, h1⟩) (Real.sqrt_le_iff.2 ⟨c0, h2⟩) (Real.sqrt_nonneg _) b0

/-- The constant of `E (ψ^p X^D)²`. -/
noncomputable def smc_cP (p D : ℕ) : ℝ := √((p + D + (p + D) - 1)‼ : ℝ)
lemma smc_cP0 (p D : ℕ) : 0 ≤ smc_cP p D := Real.sqrt_nonneg _
lemma smc_mom' (W : smc_Mm F a t k β) (e : F.Site a → ℝ) {v : ℝ} (v0 : 0 ≤ v) (hv : F.GGk a t e e ≤ v ^ 2) (p D : ℕ) :
    ∫ χ, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ (smc_cP p D * (v ^ p * β ^ D)) ^ 2 := by
  refine (smc_mom W e v0 hv p D).trans (le_of_eq ?_)
  unfold smc_cP; rw [mul_pow (√_), Real.sq_sqrt (by positivity)]

set_option maxRecDepth 20000 in
lemma smc_trunc0 {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ X : α → ℝ} {T : ℝ} (T0 : 0 < T) (i : Integrable (fun χ => |ψ χ ^ 3 * X χ|) μ) (i0 : Integrable (fun χ => ψ χ ^ 2) μ) (i1 : Integrable (fun χ => (ψ χ ^ 53 * X χ ^ 52) ^ 2) μ) :
    ∫ χ, |ψ χ ^ 3 * X χ| ∂μ ≤ T * ∫ χ, ψ χ ^ 2 ∂μ + (T ^ 103)⁻¹ * ∫ χ, (ψ χ ^ 53 * X χ ^ 52) ^ 2 ∂μ := by
  have key : ∀ w : ℝ, 0 ≤ w → w ≤ T + w ^ 104 / T ^ 103 := fun w w0 => by
    rcases le_total w T with h | h
    · have : 0 ≤ w ^ 104 / T ^ 103 := by positivity
      linarith
    · have : w ≤ w ^ 104 / T ^ 103 := by
        rw [le_div_iff₀ (by positivity)]
        calc w * T ^ 103 ≤ w * w ^ 103 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le h 103) w0
          _ = _ := by rw [← pow_succ']
      linarith
  have pt : ∀ χ, |ψ χ ^ 3 * X χ| ≤ T * ψ χ ^ 2 + (T ^ 103)⁻¹ * (ψ χ ^ 53 * X χ ^ 52) ^ 2 := fun χ => by
    have h := key (|ψ χ * X χ|) (abs_nonneg _)
    have e1 : |ψ χ ^ 3 * X χ| = ψ χ ^ 2 * |ψ χ * X χ| := by
      rw [show ψ χ ^ 3 * X χ = ψ χ ^ 2 * (ψ χ * X χ) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have e2 : |ψ χ * X χ| ^ 104 = (ψ χ * X χ) ^ 104 := Even.pow_abs ⟨52, by norm_num⟩ _
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq ?_)
    rw [e2]
    have e3 : (ψ χ ^ 53 * X χ ^ 52) ^ 2 = ψ χ ^ 2 * (ψ χ * X χ) ^ 104 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← mul_assoc, ← pow_add]
    rw [e3]; ring
  calc _ ≤ ∫ χ, (T * ψ χ ^ 2 + (T ^ 103)⁻¹ * (ψ χ ^ 53 * X χ ^ 52) ^ 2) ∂μ := integral_mono i ((i0.const_mul T).add (i1.const_mul _)) pt
    _ = _ := by rw [integral_add (i0.const_mul T) (i1.const_mul _), integral_const_mul, integral_const_mul]
lemma smc_tr_ar {v b y c P T : ℝ} (v0 : 0 < v) (b0 : 0 < b) (y1 : 1 ≤ y) (c0 : 0 ≤ c) (hT : T = y * v * b) (hvy : v ≤ c * y ^ 51) : T * (c ^ 2 * y ^ 9) + (T ^ 103)⁻¹ * (P * (v ^ 53 * b ^ 52)) ^ 2 ≤ (c ^ 2 + P ^ 2 * c ^ 2) * (y ^ 10 * v * b) := by
  have y0 : 0 < y := by linarith
  have e : (T ^ 103)⁻¹ * (P * (v ^ 53 * b ^ 52)) ^ 2 = P ^ 2 * (v ^ 2 / y ^ 103) * (v * b) := by rw [hT]; field_simp
  have h3 : v ^ 2 / y ^ 103 ≤ c ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc v ^ 2 ≤ (c * y ^ 51) ^ 2 := pow_le_pow_left₀ v0.le hvy 2
      _ = c ^ 2 * y ^ 102 := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := by gcongr <;> norm_num
  have h4 : v * b ≤ y ^ 10 * v * b := by
    have : 1 ≤ y ^ 10 := one_le_pow₀ y1
    have h5 : 0 ≤ v * b := by positivity
    calc _ = 1 * (v * b) := (one_mul _).symm
      _ ≤ y ^ 10 * (v * b) := mul_le_mul_of_nonneg_right this h5
      _ = _ := by ring
  rw [e]
  calc _ ≤ T * (c ^ 2 * y ^ 9) + P ^ 2 * c ^ 2 * (y ^ 10 * v * b) := by gcongr
    _ = _ := by rw [hT]; ring
section
variable (W : smc_Mm F a t k β) (e : F.Site a → ℝ) {B v : ℝ} (B0 : 0 ≤ B) (hB : ∫ χ, (∑ x, e x * χ x) ^ 2 ∂F.law a t ≤ B ^ 2) (v0 : 0 ≤ v) (hv : F.GGk a t e e ≤ v ^ 2)
include W B0 hB
theorem smc_ψ1 (p : ℕ) : ∫ χ, |(∑ x, e x * χ x) * smc_X F a χ ^ p| ∂F.law a t ≤ smc_cM p * (B * β ^ p) := by
  have b0 : 0 < β := by linarith [W.β1]
  have c := smc_cM1 p
  have h := Real.sqrt_le_iff.1 (smc_XE2 W p)
  refine (smc_cs2 W.A (smc_Po.lin e) (smc_X_Po.pow p) B0 h.1 hB h.2).trans (le_of_eq (by ring))
include v0 hv
theorem smc_ψ2 (p : ℕ) : ∫ χ, |(∑ x, e x * χ x) ^ 2 * smc_X F a χ ^ p| ∂F.law a t ≤ smc_cP 1 p * (B * v * β ^ p) := by
  have b0 : 0 < β := by linarith [W.β1]
  have h := smc_mom' W e v0 hv 1 p
  simp only [pow_one] at h
  have := smc_cP0 1 p
  have h2 := smc_cs2 W.A (smc_Po.lin e) ((smc_Po.lin e).mul (smc_X_Po.pow p)) B0 (by positivity) hB h
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun χ => ?_))) (h2.trans (le_of_eq (by ring)))
  dsimp only; congr 1; ring

/-- Truncation at `y v β^D`: `E |ψ|³ |X|^D ≤ C y^10 v β^D` if `E ψ² ≤ c² y^9` and `v ≤ c y^51`. -/
theorem smc_ψ3 (D : ℕ) {y c : ℝ} (y1 : 1 ≤ y) (v1 : 0 < v) (c0 : 0 ≤ c) (hBy : B ^ 2 ≤ c ^ 2 * y ^ 9) (hvy : v ≤ c * y ^ 51) :
    ∫ χ, |(∑ x, e x * χ x) ^ 3 * smc_X F a χ ^ D| ∂F.law a t ≤ (c ^ 2 + smc_cP 53 (52 * D) ^ 2 * c ^ 2) * (y ^ 10 * v * β ^ D) := by
  have b0 : 0 < β := by linarith [W.β1]
  have A := W.A
  have h1 := smc_mom' W e v0 hv 53 (52 * D)
  have pψ : smc_Po fun χ : F.Fld a => ∑ x, e x * χ x := smc_Po.lin e
  have pX := (smc_X_Po (F := F) (a := a)).pow D
  have e0 : ∀ χ : F.Fld a, smc_X F a χ ^ (52 * D) = (smc_X F a χ ^ D) ^ 52 := fun χ => by rw [← pow_mul, mul_comm]
  simp only [e0] at h1
  rw [mul_comm 52 D, pow_mul β] at h1
  have T0 : 0 < y * v * β ^ D := by have : 0 < y := by linarith
                                    positivity
  refine (smc_trunc0 T0 (((pψ.pow 3).mul pX).abs.int A) ((pψ.pow 2).int A) ((((pψ.pow 53).mul (pX.pow 52)).pow 2).int A)).trans ?_
  rw [mul_comm 52 D]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hB.trans hBy) T0.le) (mul_le_mul_of_nonneg_left h1 (by positivity))) (smc_tr_ar v1 (by positivity) y1 c0 rfl hvy)
end
end Rg
