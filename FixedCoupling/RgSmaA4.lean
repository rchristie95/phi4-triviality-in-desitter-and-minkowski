import FixedCoupling.RgSmaA2
import FixedCoupling.RgCrA5

/-!
# Package P1, part 4: the kernels `𝔨 = C₁(-Δ+m²)` and `𝔇 = C₁ - 𝔨C₁` with differences

Kernels as functions of `z = y - x` : `g` for `C₁`, `sma_kg` for `𝔨`, `sma_dg` for `𝔇`.
-/
open Finset MeasureTheory Filter Topology Matrix Polynomial
namespace Rg
variable {M : ℕ} [NeZero M]

/-- The kernel of `𝔨`. -/
noncomputable def sma_kg (m2 : ℝ) (g : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : ℝ :=
  ∑ i, (2 * g z - g (z + cov_unit M i) - g (z - cov_unit M i)) + m2 * g z
/-- The kernel of `𝔇`. -/
noncomputable def sma_dg (m2 : ℝ) (g : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : ℝ := g z - ∑ u, sma_kg m2 g u * g (z - u)

section lin
variable {G : Type*} [AddCommGroup G]
lemma sma_diffs_sum {ι : Type*} (s : Finset ι) (g : ι → G → ℝ) (as : List G) (z : G) : cov_diffs as (fun z => ∑ i ∈ s, g i z) z = ∑ i ∈ s, cov_diffs as (g i) z := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih => rw [cov_diffs, cov_diff, ih, ih, ← sum_sub_distrib]; rfl

lemma sma_diffs_shift (g : G → ℝ) (u : G) (as : List G) (z : G) : cov_diffs as (fun z => g (z - u)) z = cov_diffs as g (z - u) := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih => rw [cov_diffs, cov_diff, ih, ih, cov_diffs, cov_diff, add_sub_right_comm]

lemma sma_diffs_sub (g g' : G → ℝ) (as : List G) (z : G) : cov_diffs as (fun z => g z - g' z) z = cov_diffs as g z - cov_diffs as g' z := by
  have := sma_diffs_add g (fun z => -1 * g' z) as z
  rw [cov_diffs_mul] at this
  rw [sub_eq_add_neg, ← neg_one_mul, ← this]
  congr 1; funext z; ring
end lin

lemma sma_kg_diffs (m2 : ℝ) (g : (Fin 4 → ZMod M) → ℝ) (as : List (Fin 4 → ℤ)) (z : Fin 4 → ZMod M) : cov_diffs (as.map (mom_pr M)) (sma_kg m2 g) z =
    ∑ i, cov_diffs ((as ++ [cov_unitZ i, -cov_unitZ i]).map (mom_pr M)) g z + m2 * cov_diffs (as.map (mom_pr M)) g z := by
  have e : sma_kg m2 g = fun z => ∑ i, cov_diffs ([cov_unitZ i, -cov_unitZ i].map (mom_pr M)) g z + m2 * g z := by
    funext z
    unfold sma_kg
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [List.map_cons, List.map_nil, cov_diffs, cov_diff, map_neg, crB_pr_unit, add_neg_cancel_right, ← sub_eq_add_neg]
    ring
  rw [e, sma_diffs_add, sma_diffs_sum, cov_diffs_mul]
  simp only [List.map_append, mom_diffs_append]

lemma sma_steps {as : List (Fin 4 → ℤ)} (has : ∀ b ∈ as, cov_IsStep b) (i : Fin 4) : ∀ b ∈ as ++ [cov_unitZ i, -cov_unitZ i], cov_IsStep b := by
  intro b hb
  rcases List.mem_append.1 hb with h | h
  · exact has b h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨i, h⟩

/-- **Bounds of all kernels**, if `g` has the bounds of `C₁` and `𝔨` has range `R S`. -/
theorem sma_kernels (K R : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ C', 0 ≤ C' ∧ ∀ (M : ℕ) [NeZero M] (m2 S : ℝ) (g : (Fin 4 → ZMod M) → ℝ), 1 ≤ S → 0 ≤ m2 → m2 * S ^ 2 ≤ 1 →
    (∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K + 2 → ∀ z, |cov_diffs (as.map (mom_pr M)) g z| ≤ C / S ^ (as.length + 2)) →
    (∀ z, sma_kg m2 g z ≠ 0 → (cov_len z : ℝ) ≤ R * S) →
    ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K → ∀ z,
      |cov_diffs (as.map (mom_pr M)) (sma_kg m2 g) z| ≤ C' / S ^ (4 + as.length) ∧ |cov_diffs (as.map (mom_pr M)) (sma_dg m2 g) z| ≤ C' / S ^ (2 + as.length) := by
  set D : ℝ := 5 * C + C * (5 * C * (2 * R + 3) ^ 4) with hD
  refine ⟨D, by positivity, fun M _ m2 S g hS hm hmS hg hr => ?_⟩
  have S0 : 0 < S := by linarith
  have hk : ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K → ∀ z, |cov_diffs (as.map (mom_pr M)) (sma_kg m2 g) z| ≤ 5 * C / S ^ (4 + as.length) := by
    intro as has hl z
    rw [sma_kg_diffs]
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ i, cov_diffs ((as ++ [cov_unitZ i, -cov_unitZ i]).map (mom_pr M)) g z| ≤ 4 * (C / S ^ (4 + as.length)) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun i _ => hg _ (sma_steps has i) (by simp; omega) z).trans (le_of_eq ?_)
      simp only [List.length_append, List.length_cons, List.length_nil, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show as.length + (0 + 1 + 1) + 2 = 4 + as.length by omega]; norm_num
    have h2 : |m2 * cov_diffs (as.map (mom_pr M)) g z| ≤ C / S ^ (4 + as.length) := by
      rw [abs_mul, abs_of_nonneg hm]
      calc _ ≤ m2 * (C / S ^ (as.length + 2)) := by gcongr; exact hg as has (by omega) z
        _ = (m2 * S ^ 2) * (C / S ^ (4 + as.length)) := by rw [show 4 + as.length = as.length + 2 + 2 by omega, pow_add S (as.length + 2)]; field_simp
        _ ≤ 1 * (C / S ^ (4 + as.length)) := by gcongr
        _ = _ := one_mul _
    calc _ ≤ 4 * (C / S ^ (4 + as.length)) + C / S ^ (4 + as.length) := add_le_add h1 h2
      _ = _ := by ring
  have hs : ∑ u, |sma_kg m2 g u| ≤ 5 * C * (2 * R + 3) ^ 4 := by
    have h1 : ∀ u, |sma_kg m2 g u| ≤ if cov_len u ≤ ⌊R * S⌋₊ then 5 * C / S ^ 4 else 0 := fun u => by
      split_ifs with h
      · simpa [cov_diffs] using hk [] (by simp) (Nat.zero_le _) u
      · refine le_of_eq ?_
        rw [abs_eq_zero]
        by_contra hc
        exact h (Nat.le_floor (hr u hc))
    refine (sum_le_sum fun u _ => h1 u).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (2 * (⌊R * S⌋₊ : ℝ) + 1) ≤ (2 * R + 3) * S := by
      have := Nat.floor_le (show (0:ℝ) ≤ R * S by positivity)
      nlinarith
    calc _ ≤ (2 * (⌊R * S⌋₊ : ℝ) + 1) ^ 4 * (5 * C / S ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact crA_card _ _
      _ ≤ ((2 * R + 3) * S) ^ 4 * (5 * C / S ^ 4) := by gcongr
      _ = _ := by field_simp
  intro as has hl z
  refine ⟨(hk as has hl z).trans (by gcongr; rw [hD]; exact le_add_of_nonneg_right (by positivity)), ?_⟩
  have e : cov_diffs (as.map (mom_pr M)) (sma_dg m2 g) z = cov_diffs (as.map (mom_pr M)) g z - ∑ u, sma_kg m2 g u * cov_diffs (as.map (mom_pr M)) g (z - u) := by
    unfold sma_dg
    rw [sma_diffs_sub, sma_diffs_sum]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [cov_diffs_mul, sma_diffs_shift]
  have b0 : 0 ≤ C / S ^ (2 + as.length) := by positivity
  have hg' : ∀ z, |cov_diffs (as.map (mom_pr M)) g z| ≤ C / S ^ (2 + as.length) := fun z => by rw [add_comm]; exact hg as has (by omega) z
  rw [e]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ C / S ^ (2 + as.length) + (5 * C * (2 * R + 3) ^ 4) * (C / S ^ (2 + as.length)) := by
        refine add_le_add (hg' z) ((abs_sum_le_sum_abs _ _).trans ?_)
        refine (sum_le_sum fun u _ => ?_).trans ((sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hs b0))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg' _) (abs_nonneg _)
    _ ≤ _ := by
        rw [hD, div_eq_mul_inv, div_eq_mul_inv]
        have : 0 ≤ C * (S ^ (2 + as.length))⁻¹ := by positivity
        nlinarith
end Rg
