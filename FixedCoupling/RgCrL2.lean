import FixedCoupling.RgCrDef
import DSTriviality.LyLaw
/-!
# Package C14, part 2: the two-point function at a momentum, compared at two site masses

`crL_grif`: for `ν ≤ ν'` the difference of `Ĝ(k)` is at most the difference of the susceptibilities (Griffiths' second inequality).
-/
open Finset MeasureTheory
open DSTriviality DSTriviality.Spin
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {M : ℕ} [NeZero M]
/-- Nearest-neighbour coupling and a diagonal term `s`. -/
noncomputable def crL_J (M : ℕ) (s : ℝ) : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ := fun x y =>
  (∑ μ : Fin 4, if y = x + Pi.single μ 1 then 2 else 0) + if y = x then s else 0

theorem crL_pair (lam nu s : ℝ) (φ : norm_Site 4 M → ℝ) :
    -crit_H lam nu φ = ∑ i, -(lam / 4 * φ i ^ 4 + 1 / 2 * (nu + s + 8) * φ i ^ 2) + PhiFour.pair (crL_J M s) φ := by
  have e1 : PhiFour.pair (crL_J M s) φ = ∑ x, (∑ μ : Fin 4, φ x * φ (x + Pi.single μ 1) + s / 2 * φ x ^ 2) := by
    unfold PhiFour.pair crL_J
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun μ _ => by ring
    · ring
  have e2 : ∀ μ : Fin 4, ∑ x : norm_Site 4 M, φ (x + Pi.single μ 1) ^ 2 = ∑ x, φ x ^ 2 := fun μ =>
    Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 M)) fun x => φ x ^ 2
  have e3 : ∑ x : norm_Site 4 M, ∑ μ : Fin 4, φ (x + Pi.single μ 1) ^ 2 = 4 * ∑ x, φ x ^ 2 := by
    rw [sum_comm]; simp only [e2]; simp
  have e4 : crit_H lam nu φ = ∑ x, (lam / 4 * φ x ^ 4 + nu / 2 * φ x ^ 2 + 2 * φ x ^ 2 - ∑ μ : Fin 4, φ x * φ (x + Pi.single μ 1)) + 1 / 2 * (4 * ∑ x, φ x ^ 2) := by
    rw [← e3, mul_sum, ← sum_add_distrib]
    unfold crit_H
    refine sum_congr rfl fun x _ => ?_
    have : ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 = ∑ μ : Fin 4, φ (x + Pi.single μ 1) ^ 2 - 2 * ∑ μ : Fin 4, φ x * φ (x + Pi.single μ 1) + 4 * φ x ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, show (4 : ℝ) * φ x ^ 2 = ∑ _μ : Fin 4, φ x ^ 2 by simp, ← sum_add_distrib]
      exact sum_congr rfl fun μ _ => by ring
    rw [this]; ring
  rw [e4, e1, ← sum_add_distrib, ← mul_assoc, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem crL_conv {lam : ℝ} (hl : 0 < lam) (nu s : ℝ) (f : (norm_Site 4 M → ℝ) → ℝ) :
    ∫ φ : norm_Site 4 M → ℝ, f φ * Real.exp (-crit_H lam nu φ) =
      ∫ φ, f φ * Real.exp (PhiFour.pair (crL_J M s) φ) ∂free (norm_Site 4 M) (phi4 (lam / 4) (nu + s + 8)) := by
  rw [DSTriviality.Src.free_phi4 (by positivity) _, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, crL_pair lam nu s, Real.exp_add]; ring

theorem crL_S {lam : ℝ} (hl : 0 < lam) (nu s : ℝ) (k : Fin 4 → ℤ) :
    crit_S M lam nu k = (∑ x, ∑ y, Real.cos (crit_ph k x - crit_ph k y) * G (phi4 (lam / 4) (nu + s + 8)) (crL_J M s) x y) / (M : ℝ) ^ 4 := by
  have L := phi4_law (l := lam / 4) (by positivity) (nu + s + 8)
  unfold crit_S
  have h1 := crL_conv (M := M) hl nu s fun φ => (∑ x, Real.cos (crit_ph k x) * φ x) ^ 2 + (∑ x, Real.sin (crit_ph k x) * φ x) ^ 2
  have h2 := crL_conv (M := M) hl nu s fun _ => 1
  simp only [one_mul] at h2
  rw [h1, h2]
  congr 1
  have I : ∀ x y : norm_Site 4 M, Integrable (fun φ : norm_Site 4 M → ℝ => φ x * φ y * Real.exp (PhiFour.pair (crL_J M s) φ))
      (free (norm_Site 4 M) (phi4 (lam / 4) (nu + s + 8))) := fun x y => ev_int L _ ((tm_coord x).mul (tm_coord y))
  have e : ∀ φ : norm_Site 4 M → ℝ, ((∑ x, Real.cos (crit_ph k x) * φ x) ^ 2 + (∑ x, Real.sin (crit_ph k x) * φ x) ^ 2) * Real.exp (PhiFour.pair (crL_J M s) φ) =
      ∑ x, ∑ y, Real.cos (crit_ph k x - crit_ph k y) * (φ x * φ y * Real.exp (PhiFour.pair (crL_J M s) φ)) := fun φ => by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Real.cos_sub]; ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (I x y).const_mul _, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (I x y).const_mul _, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, mul_div_assoc]; rfl

/-- **Griffiths' inequality for the two-point function at a momentum.** -/
theorem crL_grif {lam nu nu' : ℝ} (hl : 0 < lam) (h : nu ≤ nu') (k : Fin 4 → ℤ) :
    |crit_S M lam nu k - crit_S M lam nu' k| ≤ crit_S M lam nu 0 - crit_S M lam nu' 0 := by
  have L := phi4_law (l := lam / 4) (by positivity) (nu' + 0 + 8)
  have e : nu + (nu' - nu) + 8 = nu' + 0 + 8 := by ring
  have gr : ∀ x y, G (phi4 (lam / 4) (nu' + 0 + 8)) (crL_J M 0) x y ≤ G (phi4 (lam / 4) (nu' + 0 + 8)) (crL_J M (nu' - nu)) x y := fun x y =>
    griffiths2 L (fun x y => by unfold crL_J; refine add_nonneg (sum_nonneg fun μ _ => ?_) ?_ <;> split_ifs <;> norm_num)
      (fun x y => by unfold crL_J; gcongr; split_ifs <;> linarith) x y
  rw [crL_S hl nu (nu' - nu) k, crL_S hl nu (nu' - nu) 0, crL_S hl nu' 0 k, crL_S hl nu' 0 0, e, ← sub_div, ← sub_div, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 4)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
  have p := sub_nonneg.2 (gr x y)
  have z : ∀ x : norm_Site 4 M, crit_ph 0 x = 0 := fun x => by simp [crit_ph]
  rw [abs_mul, abs_of_nonneg p, z, z, sub_zero, Real.cos_zero]
  exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) p
end
end Rg
