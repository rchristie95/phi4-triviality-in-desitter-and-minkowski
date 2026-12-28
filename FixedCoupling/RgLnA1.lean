import FixedCoupling.RgMom3
/-!
Package S4a, Lemma 3 of `laststep.md`: summation by parts in a cube of side `S`,
`|∑_{x ∈ [0,S)⁴} g(z+x) N(x)| ≤ A ∑_y w(y) |∑_{x ≥ y} N(x)|`, `w(y) = ∏_i (1 if y_i = 0, else ρ)`, if `|D^l g| ≤ A ρ^|l|` for `|l| ≤ 4`.
-/
open Finset
namespace Rg

/-- One dimension. -/
lemma ln_abel_one (u v : ℕ → ℝ) (S : ℕ) :
    ∑ k ∈ range S, u k * v k = ∑ p ∈ range S, (if p = 0 then u 0 else u p - u (p - 1)) * ∑ k ∈ Ico p S, v k := by
  have h0 : ∀ S, ∑ p ∈ range (S + 1), (if p = 0 then u 0 else u p - u (p - 1)) = u S := by
    intro S
    induction S with
    | zero => simp
    | succ S ih => rw [sum_range_succ, ih]; simp
  induction S with
  | zero => simp
  | succ S ih =>
    have h1 : ∀ p ∈ range (S + 1), (if p = 0 then u 0 else u p - u (p - 1)) * ∑ k ∈ Ico p (S + 1), v k =
        (if p = 0 then u 0 else u p - u (p - 1)) * ∑ k ∈ Ico p S, v k + (if p = 0 then u 0 else u p - u (p - 1)) * v S := fun p hp => by
      rw [sum_Ico_succ_top (by have := mem_range.1 hp; omega)]; ring
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul, h0, sum_range_succ (fun k => u k * v k), ih,
      sum_range_succ (fun p => (if p = 0 then u 0 else u p - u (p - 1)) * ∑ k ∈ Ico p S, v k)]
    simp

section
variable {d : ℕ}

/-- The cube `[0,S)^d`. -/
def ln_cube (d S : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => range S

lemma ln_mem_cube {S : ℕ} {x : Fin d → ℕ} : x ∈ ln_cube d S ↔ ∀ i, x i < S := by simp [ln_cube]

/-- Fubini in the coordinate `i`. -/
lemma ln_fub (S : ℕ) (i : Fin d) (G : (Fin d → ℕ) → ℝ) :
    ∑ x ∈ ln_cube d S, G x = ∑ x ∈ (ln_cube d S).filter (fun x => x i = 0), ∑ k ∈ range S, G (Function.update x i k) := by
  rw [← sum_product']
  refine sum_nbij' (fun x => (Function.update x i 0, x i)) (fun p => Function.update p.1 i p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := ln_mem_cube.1 hx
    refine mem_product.2 ⟨mem_filter.2 ⟨ln_mem_cube.2 fun j => ?_, by simp⟩, mem_range.2 (h i)⟩
    by_cases hj : j = i
    · subst hj; simpa using (Nat.zero_le _).trans_lt (h j)
    · simpa [hj] using h j
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    refine ln_mem_cube.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using h2
    · simpa [hj] using ln_mem_cube.1 (mem_filter.1 h1).1 j
  · intro x _; simp
  · intro p hp
    have h1 := (mem_filter.1 (mem_product.1 hp).1).2
    refine Prod.ext ?_ (by simp)
    simp only [Function.update_idem, ← h1, Function.update_eq_self]
  · intro x _; simp

/-- The backward difference with boundary term. -/
def ln_del (i : Fin d) (f : (Fin d → ℕ) → ℝ) (y : Fin d → ℕ) : ℝ :=
  if y i = 0 then f y else f y - f (Function.update y i (y i - 1))

lemma ln_abel_step (S : ℕ) (i : Fin d) (f N : (Fin d → ℕ) → ℝ) :
    ∑ x ∈ ln_cube d S, f x * N x = ∑ y ∈ ln_cube d S, ln_del i f y * ∑ k ∈ Ico (y i) S, N (Function.update y i k) := by
  rw [ln_fub S i, ln_fub S i (fun y => ln_del i f y * _)]
  refine sum_congr rfl fun x _ => ?_
  rw [ln_abel_one (fun k => f (Function.update x i k)) (fun k => N (Function.update x i k))]
  refine sum_congr rfl fun p _ => ?_
  simp only [ln_del, Function.update_self, Function.update_idem]
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp]

/-- Partial sums over the coordinates in `J`. -/
noncomputable def ln_tail (S : ℕ) (J : Finset (Fin d)) (N : (Fin d → ℕ) → ℝ) (y : Fin d → ℕ) : ℝ :=
  ∑ x ∈ (ln_cube d S).filter (fun x => ∀ j, (j ∈ J → y j ≤ x j) ∧ (j ∉ J → x j = y j)), N x

lemma ln_tail_step (S : ℕ) (J : Finset (Fin d)) {i : Fin d} (hi : i ∉ J) (N : (Fin d → ℕ) → ℝ) (y : Fin d → ℕ) :
    ∑ k ∈ Ico (y i) S, ln_tail S J N (Function.update y i k) = ln_tail S (insert i J) N y := by
  unfold ln_tail
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_biUnion, mem_Ico, mem_filter, mem_insert]
    constructor
    · rintro ⟨k, hk, hx, h⟩
      refine ⟨hx, fun j => ?_⟩
      have h1 := h j
      by_cases hj : j = i
      · subst hj
        have := h1.2 hi
        rw [Function.update_self] at this
        exact ⟨fun _ => by omega, fun h => absurd (Or.inl rfl) h⟩
      · rw [Function.update_of_ne hj] at h1
        exact ⟨fun h2 => h1.1 (h2.resolve_left hj), fun h2 => h1.2 fun h3 => h2 (Or.inr h3)⟩
    · rintro ⟨hx, h⟩
      refine ⟨x i, ⟨(h i).1 (Or.inl rfl), ln_mem_cube.1 hx i⟩, hx, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ⟨fun _ => le_rfl, fun _ => rfl⟩
      · rw [Function.update_of_ne hj]
        exact ⟨fun h2 => (h j).1 (Or.inr h2), fun h2 => (h j).2 fun h3 => h3.elim hj h2⟩
  · intro k _ k' _ hkk
    refine disjoint_left.2 fun x h1 h2 => hkk ?_
    have e1 := ((mem_filter.1 h1).2 i).2 hi
    have e2 := ((mem_filter.1 h2).2 i).2 hi
    rw [Function.update_self] at e1 e2
    exact e1.symm.trans e2

lemma ln_abel_list (S : ℕ) (f N : (Fin d → ℕ) → ℝ) : ∀ is : List (Fin d), is.Nodup →
    ∑ x ∈ ln_cube d S, f x * N x = ∑ y ∈ ln_cube d S, (is.foldr ln_del f) y * ln_tail S is.toFinset N y
  | [], _ => by
    refine sum_congr rfl fun x hx => ?_
    have : (ln_cube d S).filter (fun z => ∀ j, (j ∈ (∅ : Finset (Fin d)) → x j ≤ z j) ∧ (j ∉ (∅ : Finset (Fin d)) → z j = x j)) = {x} := by
      ext z; simp only [mem_filter, mem_singleton, notMem_empty, false_imp_iff, true_and, not_false_iff, true_imp_iff]
      exact ⟨fun h => funext h.2, fun h => by subst h; exact ⟨hx, fun _ => rfl⟩⟩
    rw [List.foldr_nil, List.toFinset_nil, ln_tail, this, sum_singleton]
  | i :: is, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [ln_abel_list S f N is h2, ln_abel_step S i]
    refine sum_congr rfl fun y _ => ?_
    rw [ln_tail_step S _ (by simpa using h1), List.toFinset_cons]; rfl

variable {M : ℕ}

/-- The point `z + y` of the torus. -/
def ln_pt (z : norm_Site d M) (y : Fin d → ℕ) : norm_Site d M := z + fun i => (y i : ZMod M)

/-- The directions in which `y` is not on the lower boundary. -/
def ln_dirs (is : List (Fin d)) (y : Fin d → ℕ) : List (Fin d × Bool) := (is.filter fun i => y i ≠ 0).map fun i => (i, false)

lemma ln_del_torus (g : norm_Site d M → ℝ) (z : norm_Site d M) : ∀ (is : List (Fin d)), is.Nodup → ∀ y,
    (is.foldr ln_del fun x => g (ln_pt z x)) y = (-1) ^ (ln_dirs is y).length * mom_D (ln_dirs is y) g (ln_pt z y)
  | [], _, y => by simp [ln_dirs]
  | i :: is, h, y => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.foldr_cons, ln_del, ln_del_torus g z is h2, ln_del_torus g z is h2]
    by_cases hy : y i = 0
    · have : ln_dirs (i :: is) y = ln_dirs is y := by simp [ln_dirs, hy]
      rw [if_pos hy, this]
    · have e1 : ln_dirs (i :: is) y = (i, false) :: ln_dirs is y := by simp [ln_dirs, hy]
      have e2 : ln_dirs is (Function.update y i (y i - 1)) = ln_dirs is y := by
        unfold ln_dirs
        congr 1
        refine List.filter_congr fun j hj => ?_
        rw [Function.update_of_ne (fun h => h1 (by rw [← h]; exact hj))]
      have e3 : ln_pt z (Function.update y i (y i - 1)) = ln_pt z y + Pi.single i (-1) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [ln_pt, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        · simp [ln_pt, hj]
      have e4 : ∀ (F : norm_Site d M → ℝ) x, norm_diff (i, false) F x = F (x + Pi.single i (-1)) - F x := fun F x => rfl
      rw [if_neg hy, e1, e2, e3, mom_D_cons, e4, List.length_cons, pow_succ]
      ring

/-- The weight of `y`. -/
def ln_w (ρ : ℝ) (y : Fin d → ℕ) : ℝ := ∏ i, if y i = 0 then 1 else ρ

lemma ln_w_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (y : Fin d → ℕ) : 0 ≤ ln_w ρ y := prod_nonneg fun i _ => by split_ifs <;> positivity

lemma ln_w_sum {ρ : ℝ} (hρ : 0 ≤ ρ) {S : ℕ} (hS : S * ρ ≤ 1) : ∑ y ∈ ln_cube d S, ln_w ρ y ≤ 2 ^ d := by
  unfold ln_w ln_cube
  rw [← prod_univ_sum (fun _ => range S) (fun _ k => if k = 0 then (1:ℝ) else ρ)]
  refine (prod_le_prod₀ (g := fun _ => (2:ℝ)) (fun i _ => sum_nonneg fun k _ => by split_ifs <;> positivity) fun i _ => ?_).trans (by simp)
  have : ∀ k ∈ range S, (if k = 0 then (1:ℝ) else ρ) ≤ (if k = 0 then (1:ℝ) else 0) + ρ := fun k _ => by split_ifs <;> linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ k ∈ range S, (if k = 0 then (1:ℝ) else 0) ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> norm_num
  linarith

/-- **Lemma 3.** The right side does not depend on `g`. -/
theorem ln_abel {A ρ : ℝ} {g : norm_Site d M → ℝ} (hg : mom_cl d A ρ g) (z : norm_Site d M) (S : ℕ) (N : (Fin d → ℕ) → ℝ) :
    |∑ x ∈ ln_cube d S, g (ln_pt z x) * N x| ≤
      A * ∑ y ∈ ln_cube d S, ln_w ρ y * |∑ x ∈ (ln_cube d S).filter (fun x => ∀ j, y j ≤ x j), N x| := by
  rw [ln_abel_list S _ N (List.finRange d) (List.nodup_finRange d), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have h1 : ln_tail S (List.finRange d).toFinset N y = ∑ x ∈ (ln_cube d S).filter (fun x => ∀ j, y j ≤ x j), N x := by
    simp [ln_tail]
  have h2 : (ln_dirs (List.finRange d) y).length ≤ d := by
    rw [ln_dirs, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have h3 : ρ ^ (ln_dirs (List.finRange d) y).length = ln_w ρ y := by
    rw [ln_dirs, List.length_map, ln_w, prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
  rw [ln_del_torus g z _ (List.nodup_finRange d), h1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← mul_assoc, ← h3]
  exact mul_le_mul_of_nonneg_right (hg _ h2 _) (abs_nonneg _)
end
end Rg
