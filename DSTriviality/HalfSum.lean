module

public import Mathlib

/-!
# A sum over the half-space

`half_sum`: `∑ 1/(max(|u - q|, m)⁴ u₃²) ≤ 729/(m h)` for the sites `u` of `ℤ⁴` with `u₃ > h`, where `|·|` is the maximum norm.
Each of the three directions parallel to the boundary takes the power `4/3` of the distance.
-/

@[expose] public section

open Finset

namespace DSTriviality.Half

/-- The cube root. -/
noncomputable def cb (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

lemma cb_pos {x : ℝ} (h : 0 < x) : 0 < cb x := Real.rpow_pos_of_pos h _
lemma cb_cube {x : ℝ} (h : 0 ≤ x) : cb x ^ 3 = x := by
  unfold cb; rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
lemma cb_mono {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) : cb x ≤ cb y := Real.rpow_le_rpow h k (by norm_num)

/-- `x^{-4/3}` with a cutoff. -/
noncomputable def gg (m : ℕ) (j : ℤ) : ℝ := (cb (max |(j : ℝ)| m) ^ 4)⁻¹

lemma gg_nonneg (m : ℕ) (j : ℤ) : 0 ≤ gg m j := by
  have : (0 : ℝ) ≤ max |(j : ℝ)| m := (abs_nonneg _).trans (le_max_left _ _)
  unfold gg cb; positivity

lemma step {n : ℕ} (hn : 1 ≤ n) : (cb (n + 1 : ℝ) ^ 4)⁻¹ ≤ 3 * ((cb n)⁻¹ - (cb (n + 1 : ℝ))⁻¹) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set s := cb n with hs
  set t := cb (n + 1 : ℝ) with ht
  have s0 : 0 < s := cb_pos n0
  have t0 : 0 < t := cb_pos (by linarith)
  have st : s ≤ t := cb_mono n0.le (by linarith)
  have e : t ^ 3 = s ^ 3 + 1 := by rw [hs, ht, cb_cube n0.le, cb_cube (by linarith)]
  have f : (t - s) * (t ^ 2 + t * s + s ^ 2) = 1 := by nlinarith
  have g : 1 ≤ (t - s) * (3 * t ^ 2) := by
    rw [← f]; refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 st); nlinarith
  have k : 3 * (s⁻¹ - t⁻¹) = 3 * (t - s) / (s * t) := by field_simp
  rw [k, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : s * t ≤ t * t := mul_le_mul_of_nonneg_right st t0.le
  have b := mul_le_mul_of_nonneg_right g (sq_nonneg t)
  nlinarith

lemma box_sum {m : ℕ} (hm : 1 ≤ m) (N : ℕ) : ∑ j ∈ Icc (-(m + N : ℕ) : ℤ) (m + N : ℕ), gg m j ≤ (2 * m + 1) * (cb m ^ 4)⁻¹ + 6 * ((cb m)⁻¹ - (cb (m + N : ℕ))⁻¹) := by
  induction N with
  | zero =>
    have : ∀ j ∈ Icc (-(m + 0 : ℕ) : ℤ) (m + 0 : ℕ), gg m j ≤ (cb m ^ 4)⁻¹ := fun j hj => by
      have m0 : (0 : ℝ) < m := by exact_mod_cast hm
      have := pow_le_pow_left₀ (cb_pos m0).le (cb_mono m0.le (le_max_right |(j : ℝ)| m)) 4
      exact inv_anti₀ (pow_pos (cb_pos m0) 4) this
    refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [Int.card_Icc, nsmul_eq_mul]
    have : ((m + 0 : ℕ) + 1 - -((m + 0 : ℕ) : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]; push_cast; ring_nf
  | succ N ih =>
    have e : Icc (-(m + (N + 1) : ℕ) : ℤ) (m + (N + 1) : ℕ) = insert (-(m + (N + 1) : ℕ) : ℤ) (insert ((m + (N + 1) : ℕ) : ℤ) (Icc (-(m + N : ℕ) : ℤ) (m + N : ℕ))) := by
      ext j; simp only [mem_insert, mem_Icc]; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
    have v : ∀ j : ℤ, |(j : ℝ)| = (m + N : ℕ) + 1 → gg m j = (cb ((m + N : ℕ) + 1 : ℝ) ^ 4)⁻¹ := fun j hj => by
      unfold gg; rw [hj, max_eq_left]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have p : (0 : ℝ) ≤ (m + N : ℕ) + 1 := by positivity
    rw [v _ (by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring), v _ (by push_cast; rw [abs_of_nonneg (by positivity)]; ring)]
    have := step (n := m + N) (by omega)
    have c : ((m + (N + 1) : ℕ) : ℝ) = (m + N : ℕ) + 1 := by push_cast; ring
    rw [c]
    linarith

lemma line_sum {m : ℕ} (hm : 1 ≤ m) (s : Finset ℤ) (a : ℤ) : ∑ j ∈ s, gg m (j - a) ≤ 9 * (cb m)⁻¹ := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have c0 := cb_pos m0
  rw [← sum_image (s := s) (g := fun j => j - a) (f := gg m) fun x _ y _ h => by simpa using h]
  set N := (s.image fun j => j - a).sup Int.natAbs with hN
  refine (sum_le_sum_of_subset_of_nonneg (t := Icc (-(m + N : ℕ) : ℤ) (m + N : ℕ)) (fun j hj => ?_) fun _ _ _ => gg_nonneg _ _).trans ((box_sum hm N).trans ?_)
  · have := le_sup (f := Int.natAbs) hj
    rw [mem_Icc]; omega
  · have p : 0 < (cb (m + N : ℕ))⁻¹ := inv_pos.2 (cb_pos (by push_cast; positivity))
    have q : (2 * m + 1) * (cb m ^ 4)⁻¹ ≤ 3 * (cb m)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos c0 4) c0]
      have : cb m ^ 4 = m * cb m := by rw [pow_succ, cb_cube m0.le]
      rw [this]; nlinarith
    linarith

lemma sq_sum {h : ℕ} (hh : 1 ≤ h) (s : Finset ℤ) (hs : ∀ j ∈ s, (h : ℤ) < j) : ∑ j ∈ s, ((j : ℝ) ^ 2)⁻¹ ≤ (h : ℝ)⁻¹ := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have F : ∀ N : ℕ, ∑ j ∈ Ioc (h : ℤ) (h + N : ℕ), ((j : ℝ) ^ 2)⁻¹ ≤ (h : ℝ)⁻¹ - ((h + N : ℕ) : ℝ)⁻¹ := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have e : Ioc (h : ℤ) (h + (N + 1) : ℕ) = insert ((h + (N + 1) : ℕ) : ℤ) (Ioc (h : ℤ) (h + N : ℕ)) := by
        ext j; simp only [mem_insert, mem_Ioc]; omega
      rw [e, sum_insert (by simp only [mem_Ioc]; omega)]
      have p : (0 : ℝ) < (h + N : ℕ) := by push_cast; positivity
      have : (((((h + (N + 1) : ℕ) : ℤ) : ℝ)) ^ 2)⁻¹ ≤ ((h + N : ℕ) : ℝ)⁻¹ - ((h + (N + 1) : ℕ) : ℝ)⁻¹ := by
        have c : ((h + (N + 1) : ℕ) : ℝ) = (h + N : ℕ) + 1 := by push_cast; ring
        rw [Int.cast_natCast, c]
        generalize ((h + N : ℕ) : ℝ) = x at p
        have : x⁻¹ - (x + 1)⁻¹ = 1 / (x * (x + 1)) := by field_simp; ring
        rw [this, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  set N := s.sup Int.natAbs with hN
  refine (sum_le_sum_of_subset_of_nonneg (t := Ioc (h : ℤ) (h + N : ℕ)) (fun j hj => ?_) fun _ _ _ => by positivity).trans ((F N).trans ?_)
  · have := le_sup (f := Int.natAbs) hj
    have := hs j hj
    rw [mem_Ioc]; omega
  · have : 0 ≤ ((h + N : ℕ) : ℝ)⁻¹ := by positivity
    linarith

/-- **The sum over the half-space.** -/
theorem half_sum {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) (W : Finset (Fin 4 → ℤ)) (hW : ∀ u ∈ W, (h : ℤ) < u 3) (q : Fin 4 → ℤ) {D : (Fin 4 → ℤ) → ℝ}
    (D1 : ∀ u i, |((u i - q i : ℤ) : ℝ)| ≤ D u) (D2 : ∀ u, (m : ℝ) ≤ D u) : ∑ u ∈ W, (D u ^ 4 * (u 3 : ℝ) ^ 2)⁻¹ ≤ 729 / (m * h) := by
  classical
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  set f : Fin 4 → ℤ → ℝ := fun i j => if i = 3 then ((j : ℝ) ^ 2)⁻¹ else gg m (j - q i) with hf
  have f0 : ∀ i j, 0 ≤ f i j := fun i j => by rw [hf]; dsimp only; split_ifs; exacts [by positivity, gg_nonneg _ _]
  have pt : ∀ u, (D u ^ 4 * (u 3 : ℝ) ^ 2)⁻¹ ≤ ∏ i, f i (u i) := fun u => by
    have d0 : 0 < D u := m0.trans_le (D2 u)
    have k : ∀ i, (cb (D u) ^ 4)⁻¹ ≤ gg m (u i - q i) := fun i => by
      have a : 0 < max |((u i - q i : ℤ) : ℝ)| m := lt_max_of_lt_right m0
      exact inv_anti₀ (pow_pos (cb_pos a) 4) (pow_le_pow_left₀ (cb_pos a).le (cb_mono a.le (max_le (D1 u i) (D2 u))) 4)
    have p : 0 ≤ (cb (D u) ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg (cb_pos d0).le 4)
    have e : D u ^ 4 = cb (D u) ^ 4 * cb (D u) ^ 4 * cb (D u) ^ 4 := by
      nth_rewrite 1 [← cb_cube d0.le]; ring
    rw [Fin.prod_univ_four, mul_inv, e, mul_inv, mul_inv]
    have : f 0 (u 0) = gg m (u 0 - q 0) ∧ f 1 (u 1) = gg m (u 1 - q 1) ∧ f 2 (u 2) = gg m (u 2 - q 2) ∧ f 3 (u 3) = ((u 3 : ℝ) ^ 2)⁻¹ := by simp [hf]
    obtain ⟨h1, h2, h3, h4⟩ := this
    rw [h1, h2, h3, h4]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul (k 0) (k 1) p (gg_nonneg _ _)) (k 2) p (mul_nonneg (gg_nonneg _ _) (gg_nonneg _ _))
  calc _ ≤ ∑ u ∈ W, ∏ i, f i (u i) := sum_le_sum fun u _ => pt u
    _ ≤ ∑ u ∈ Fintype.piFinset fun i => W.image fun u => u i, ∏ i, f i (u i) :=
        sum_le_sum_of_subset_of_nonneg (fun u hu => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hu) fun _ _ _ => prod_nonneg fun _ _ => f0 _ _
    _ = ∏ i, ∑ j ∈ W.image fun u => u i, f i j := (prod_univ_sum _ _).symm
    _ ≤ 9 * (cb m)⁻¹ * (9 * (cb m)⁻¹) * (9 * (cb m)⁻¹) * (h : ℝ)⁻¹ := by
        have l : ∀ i, i ≠ 3 → ∑ j ∈ W.image fun u => u i, f i j ≤ 9 * (cb m)⁻¹ := fun i hi => by
          simp only [hf, hi, ite_false]; exact line_sum hm _ _
        have z : ∑ j ∈ W.image fun u => u 3, f 3 j ≤ (h : ℝ)⁻¹ := by
          simp only [hf, ite_true]
          exact sq_sum hh _ fun j hj => by obtain ⟨u, hu, rfl⟩ := mem_image.1 hj; exact hW u hu
        have n : ∀ i, 0 ≤ ∑ j ∈ W.image fun u => u i, f i j := fun i => sum_nonneg fun _ _ => f0 _ _
        have c : 0 ≤ 9 * (cb m)⁻¹ := by have := cb_pos m0; positivity
        rw [Fin.prod_univ_four]
        exact mul_le_mul (mul_le_mul (mul_le_mul (l 0 (by decide)) (l 1 (by decide)) (n _) c) (l 2 (by decide)) (n _) (mul_nonneg c c)) z (n _) (mul_nonneg (mul_nonneg c c) c)
    _ = _ := by
        have : (cb m)⁻¹ * (cb m)⁻¹ * (cb m)⁻¹ = (m : ℝ)⁻¹ := by
          nth_rewrite 4 [← cb_cube m0.le]; rw [← mul_inv, ← mul_inv]; congr 1; ring
        calc _ = 729 * ((cb m)⁻¹ * (cb m)⁻¹ * (cb m)⁻¹) * (h : ℝ)⁻¹ := by ring
          _ = _ := by rw [this, div_eq_mul_inv, mul_inv]; ring

end DSTriviality.Half
