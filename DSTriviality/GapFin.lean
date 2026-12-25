module

public import DSTriviality.Propagator

/-!
# A gap in `L¹` from a lower bound

A symmetric kernel `2G` whose rows sum to about one, and that is bounded below on a set `A` of almost full mass, contracts functions of mean zero in `L¹`.
-/

@[expose] public section

open Finset

namespace FlatTriviality

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rows outside of `A` may have sums up to `1 + e + q`. -/
theorem gap_finQ {m : ι → ℝ} {G : ι → ι → ℝ} {ρ : ι → ℝ} {A : Finset ι} {e c v V2 q : ℝ} (q0 : 0 ≤ q) (m0 : ∀ x, 0 < m x) (g0 : ∀ x y, 0 ≤ G x y) (gs : ∀ x y, G x y = G y x) (c0 : 0 < c) (v0 : 0 < v) (e0 : 0 ≤ e)
    (up : ∀ x, 2 * ∑ z, m z * G x z ≤ 1 + e + if x ∈ A then 0 else q) (row : ∀ x, |2 * ∑ z, m z * G x z - 1| ≤ ρ x) (small : ∑ x, m x * ρ x ≤ e * ∑ x, m x) (r1 : ∀ x, e ≤ 2 * ρ x) (r2 : ∀ x, x ∉ A → 1 ≤ ρ x)
    (low : ∀ x ∈ A, ∀ z ∈ A, c ≤ 2 * G x z) (hv : v ≤ ∑ x ∈ A, m x) (hV : ∑ x, m x ≤ V2) (he : e ≤ c * v / 2) (f : ι → ℝ) :
    ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z| ≤ 2 * (2 + 6 * c * V2 + 3 * q) / (c * v) * (∑ x, m x * |f x - 2 * ∑ z, m z * (G x z * f z)| + ∑ x, m x * (ρ x * |f x|)) := by
  set M := ∑ x, m x with hM
  set v' := ∑ x ∈ A, m x with hv'
  have vM : v' ≤ M := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (m0 x).le
  have M0 : 0 < M := v0.trans_le (hv.trans vM)
  set b := (∑ z, m z * f z) / M with hb
  set u : ι → ℝ := fun x => f x - b with hu
  have u0 : ∑ x, m x * u x = 0 := by
    simp only [hu, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [← hM, hb]; field_simp; ring
  have ρ0 : ∀ x, 0 ≤ ρ x := fun x => (abs_nonneg _).trans (row x)
  set F := ∑ x, m x * (ρ x * |f x|) with hF
  have F0 : 0 ≤ F := sum_nonneg fun x _ => mul_nonneg (m0 x).le (mul_nonneg (ρ0 x) (abs_nonneg _))
  set E := ∑ x, m x * |f x - 2 * ∑ z, m z * (G x z * f z)| with hE
  have E0 : 0 ≤ E := sum_nonneg fun x _ => mul_nonneg (m0 x).le (abs_nonneg _)
  -- the mean against the defect
  have bF : |b| * ∑ x, m x * ρ x ≤ 2 * F := by
    have h1 : |b| * M ≤ ∑ x, m x * |f x| := by
      rw [hb, abs_div, abs_of_pos M0, div_mul_cancel₀ _ M0.ne']
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_of_pos (m0 x)]
    calc _ ≤ |b| * (e * M) := mul_le_mul_of_nonneg_left small (abs_nonneg _)
      _ = e * (|b| * M) := by ring
      _ ≤ e * ∑ x, m x * |f x| := mul_le_mul_of_nonneg_left h1 e0
      _ ≤ _ := by
        rw [mul_sum, hF, mul_sum]
        refine sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_right (r1 x) (mul_nonneg (m0 x).le (abs_nonneg (f x)))
        linarith
  set Uo := ∑ x ∈ univ.filter (· ∉ A), m x * |u x| with hUo
  have oF : Uo ≤ 3 * F := by
    have h : Uo ≤ ∑ x, (m x * (ρ x * |f x|) + |b| * (m x * ρ x)) := by
      refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => add_nonneg (mul_nonneg (m0 x).le (mul_nonneg (ρ0 x) (abs_nonneg _))) (mul_nonneg (abs_nonneg _) (mul_nonneg (m0 x).le (ρ0 x))))
      have r := r2 x (mem_filter.1 hx).2
      have a := abs_sub (f x) b
      have p := m0 x
      calc m x * |u x| ≤ m x * (|f x| + |b|) := mul_le_mul_of_nonneg_left a p.le
        _ ≤ m x * (ρ x * (|f x| + |b|)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) r) p.le
        _ = _ := by ring
    rw [sum_add_distrib, ← mul_sum] at h
    linarith
  set U := ∑ x, m x * |u x| with hU
  have U0 : 0 ≤ U := sum_nonneg fun x _ => mul_nonneg (m0 x).le (abs_nonneg _)
  -- the contraction
  set P : ι → ι → ℝ := fun x z => 2 * G x z - if x ∈ A then c else 0 with hP
  have Tu : ∀ x, 2 * ∑ z, m z * (G x z * u z) = ∑ z, m z * (P x z * u z) := fun x => by
    have : ∑ z, m z * (P x z * u z) = 2 * ∑ z, m z * (G x z * u z) - (if x ∈ A then c else 0) * ∑ z, m z * u z := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by simp only [hP]; ring
    rw [this, u0]; ring
  have col : ∀ z, ∑ x, m x * |P x z| ≤ (1 + e - c * v') + if z ∈ A then 0 else 2 * (c * v') + q := fun z => by
    have s : 2 * ∑ x, m x * G x z ≤ 1 + e + if z ∈ A then 0 else q := by
      refine le_trans (le_of_eq ?_) (up z)
      congr 1; exact sum_congr rfl fun x _ => by rw [gs]
    have ind : ∑ x, m x * (if x ∈ A then c else 0) = c * v' := by
      rw [hv', mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ A), sum_eq_zero (s := univ.filter (¬ · ∈ A)) fun x hx => by rw [ite_eq_right (mem_filter.1 hx).2, mul_zero], add_zero]
      rw [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun x hx => by rw [ite_eq_left hx, mul_comm]
    by_cases h : z ∈ A
    · rw [ite_eq_left h, add_zero] at s ⊢
      calc _ = ∑ x, (2 * (m x * G x z) - m x * if x ∈ A then c else 0) := sum_congr rfl fun x _ => by
            have : 0 ≤ P x z := by
              simp only [hP]; split_ifs with k
              · linarith [low x k z h]
              · linarith [g0 x z]
            rw [abs_of_nonneg this]; simp only [hP]; ring
        _ ≤ _ := by rw [sum_sub_distrib, ← mul_sum, ind]; linarith
    · rw [ite_eq_right h] at s ⊢
      calc _ ≤ ∑ x, (2 * (m x * G x z) + m x * if x ∈ A then c else 0) := sum_le_sum fun x _ => by
            have : |P x z| ≤ 2 * G x z + if x ∈ A then c else 0 := by
              have := g0 x z
              simp only [hP]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
            have := mul_le_mul_of_nonneg_left this (m0 x).le
            linarith
        _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ind]; linarith
  have con : ∑ x, m x * |2 * ∑ z, m z * (G x z * u z)| ≤ (1 + e - c * v') * U + (2 * (c * v') + q) * Uo := by
    calc _ ≤ ∑ x, ∑ z, m x * (m z * (|P x z| * |u z|)) := sum_le_sum fun x _ => by
          rw [Tu, ← mul_sum]
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))) (m0 x).le
          rw [abs_mul, abs_mul, abs_of_pos (m0 z)]
      _ = ∑ z, (m z * |u z|) * ∑ x, m x * |P x z| := by
          rw [sum_comm]; exact sum_congr rfl fun z _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ ∑ z, (m z * |u z|) * ((1 + e - c * v') + if z ∈ A then 0 else 2 * (c * v') + q) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (col z) (mul_nonneg (m0 z).le (abs_nonneg _))
      _ = _ := by
          have k : ∑ z, m z * |u z| * (if z ∈ A then 0 else 2 * (c * v') + q) = (2 * (c * v') + q) * Uo := by
            rw [hUo, sum_filter]
            generalize 2 * (c * v') + q = q
            rw [mul_sum]
            refine sum_congr rfl fun z _ => ?_
            by_cases h : z ∈ A
            · rw [ite_eq_left h, ite_eq_right (not_not.2 h), mul_zero, mul_zero]
            · rw [ite_eq_right h, ite_eq_left h]; ring
          have k2 : ∑ z, m z * |u z| * (1 + e - c * v') = (1 + e - c * v') * U := by rw [← sum_mul, mul_comm]
          rw [← k, ← k2, ← sum_add_distrib]
          exact sum_congr rfl fun z _ => mul_add _ _ _
  have pt : ∀ x, |u x| ≤ |f x - 2 * ∑ z, m z * (G x z * f z)| + |2 * ∑ z, m z * (G x z * u z)| + |b| * ρ x := fun x => by
    have e1 : ∑ z, m z * (G x z * f z) = ∑ z, m z * (G x z * u z) + b * ∑ z, m z * G x z := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by simp only [hu]; ring
    have e2 : u x = (f x - 2 * ∑ z, m z * (G x z * f z)) + 2 * ∑ z, m z * (G x z * u z) + b * (2 * ∑ z, m z * G x z - 1) := by rw [e1]; simp only [hu]; ring
    calc |u x| = _ := congrArg _ e2
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (row x) (abs_nonneg _)))
  have tot : U ≤ E + ((1 + e - c * v') * U + (2 * (c * v') + q) * Uo) + 2 * F := by
    calc U ≤ ∑ x, (m x * |f x - 2 * ∑ z, m z * (G x z * f z)| + m x * |2 * ∑ z, m z * (G x z * u z)| + |b| * (m x * ρ x)) := sum_le_sum fun x _ => by
          have := mul_le_mul_of_nonneg_left (pt x) (m0 x).le; linarith
      _ = E + ∑ x, m x * |2 * ∑ z, m z * (G x z * u z)| + |b| * ∑ x, m x * ρ x := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      _ ≤ _ := by linarith
  have cv : c * v ≤ c * v' := mul_le_mul_of_nonneg_left hv c0.le
  have cV : c * v' ≤ c * V2 := mul_le_mul_of_nonneg_left (vM.trans hV) c0.le
  have cv0 : 0 < c * v := mul_pos c0 v0
  have h1 : (2 * (c * v') + q) * Uo ≤ (6 * (c * V2) + 3 * q) * F := by
    calc _ ≤ (2 * (c * v') + q) * (3 * F) := mul_le_mul_of_nonneg_left oF (by linarith)
      _ = (6 * (c * v') + 3 * q) * F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) F0
  have h2 : c * v / 2 * U ≤ (c * v' - e) * U := mul_le_mul_of_nonneg_right (by linarith) U0
  have V20 : 0 ≤ c * V2 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ cv0]
  have h3 : 0 ≤ c * V2 * E := mul_nonneg V20 E0
  have h4 : 0 ≤ q * E := mul_nonneg q0 E0
  change U * (c * v) ≤ _
  linarith

theorem gap_fin {m : ι → ℝ} {G : ι → ι → ℝ} {ρ : ι → ℝ} {A : Finset ι} {e c v V2 : ℝ} (m0 : ∀ x, 0 < m x) (g0 : ∀ x y, 0 ≤ G x y) (gs : ∀ x y, G x y = G y x) (c0 : 0 < c) (v0 : 0 < v) (e0 : 0 ≤ e)
    (up : ∀ x, 2 * ∑ z, m z * G x z ≤ 1 + e) (row : ∀ x, |2 * ∑ z, m z * G x z - 1| ≤ ρ x) (small : ∑ x, m x * ρ x ≤ e * ∑ x, m x) (r1 : ∀ x, e ≤ 2 * ρ x) (r2 : ∀ x, x ∉ A → 1 ≤ ρ x)
    (low : ∀ x ∈ A, ∀ z ∈ A, c ≤ 2 * G x z) (hv : v ≤ ∑ x ∈ A, m x) (hV : ∑ x, m x ≤ V2) (he : e ≤ c * v / 2) (f : ι → ℝ) :
    ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z| ≤ 2 * (2 + 6 * c * V2) / (c * v) * (∑ x, m x * |f x - 2 * ∑ z, m z * (G x z * f z)| + ∑ x, m x * (ρ x * |f x|)) := by
  have := gap_finQ (q := 0) le_rfl m0 g0 gs c0 v0 e0 (fun x => by simpa using up x) row small r1 r2 low hv hV he f
  simpa using this

end FlatTriviality
