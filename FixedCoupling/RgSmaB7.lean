import FixedCoupling.RgSmaB6

/-!
# Package P2, part 6: powers of the factor `j` under convolution

With `k+1` factors `J` has `k` differences, one on each factor. `V = G - J ∗ G` has finite range and `(-Δ+m²) V = δ - J`.
-/
open Finset
namespace Rg
variable {M : ℕ} [NeZero M]

/-- Convolution. -/
noncomputable def sma_cv (f g : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : ℝ := ∑ w, f w * g (z - w)

lemma sma_cv_assoc (f g h : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : sma_cv (sma_cv f g) h z = sma_cv f (sma_cv g h) z := by
  unfold sma_cv
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addRight x) _).symm.trans (sum_congr rfl fun y _ => ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_assoc]; congr 3; abel

lemma sma_cv_diffs (f g : (Fin 4 → ZMod M) → ℝ) (as : List (Fin 4 → ZMod M)) (z : Fin 4 → ZMod M) : cov_diffs as (sma_cv f g) z = ∑ w, f w * cov_diffs as g (z - w) := by
  unfold sma_cv
  rw [sma_diffs_sum]
  exact sum_congr rfl fun w _ => by rw [cov_diffs_mul, sma_diffs_shift]

lemma sma_cv_diffs1 (f g : (Fin 4 → ZMod M) → ℝ) (b : Fin 4 → ZMod M) (as : List (Fin 4 → ZMod M)) (z : Fin 4 → ZMod M) :
    cov_diffs (b :: as) (sma_cv f g) z = ∑ w, (f (w + b) - f w) * cov_diffs as g (z - w) := by
  rw [cov_diffs, cov_diff, sma_cv_diffs, sma_cv_diffs]
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  refine (Equiv.sum_comp (Equiv.addRight b) _).symm.trans (sum_congr rfl fun w _ => ?_)
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]

lemma sma_cv_sum (f g : (Fin 4 → ZMod M) → ℝ) : ∑ z, sma_cv f g z = (∑ z, f z) * ∑ z, g z := by
  unfold sma_cv
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum]; congr 1
  exact Equiv.sum_comp (Equiv.subRight w) g

lemma sma_cv_ne {f g : (Fin 4 → ZMod M) → ℝ} {r s : ℝ} (hf : ∀ z, f z ≠ 0 → (cov_len z : ℝ) ≤ r) (hg : ∀ z, g z ≠ 0 → (cov_len z : ℝ) ≤ s) (z : Fin 4 → ZMod M) (h : sma_cv f g z ≠ 0) : (cov_len z : ℝ) ≤ r + s := by
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := hf w (left_ne_zero_of_mul hw)
  have h2 := hg _ (right_ne_zero_of_mul hw)
  have h3 := cov_len_ok.add w (z - w)
  rw [add_sub_cancel] at h3
  have : (cov_len z : ℝ) ≤ cov_len w + cov_len (z - w) := by exact_mod_cast h3
  linarith

lemma sma_kg_cv (m2 : ℝ) (f g : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : sma_kg m2 (sma_cv f g) z = sma_cv f (sma_kg m2 g) z := by
  unfold sma_kg sma_cv
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [add_sub_right_comm, sub_right_comm z]; ring
  · exact sum_congr rfl fun w _ => by ring

/-- Summation by parts. -/
lemma sma_kg_parts (m2 : ℝ) (f g : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : sma_cv (sma_kg m2 f) g z = sma_cv f (sma_kg m2 g) z := by
  unfold sma_kg sma_cv
  simp only [mul_add, add_mul, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  · rw [sum_comm, sum_comm (s := univ (α := Fin 4 → ZMod M))]
    refine sum_congr rfl fun i _ => ?_
    simp only [sub_mul, mul_sub, sum_sub_distrib]
    have a := Equiv.sum_comp (Equiv.addRight (cov_unit M i)) fun w => f w * g (z - w + cov_unit M i)
    have b := Equiv.sum_comp (Equiv.subRight (cov_unit M i)) fun w => f w * g (z - w - cov_unit M i)
    simp only [Equiv.coe_addRight, Equiv.subRight_apply] at a b
    have a' : ∀ w, z - (w + cov_unit M i) + cov_unit M i = z - w := fun w => by abel
    have b' : ∀ w, z - (w - cov_unit M i) - cov_unit M i = z - w := fun w => by abel
    simp only [a'] at a
    simp only [b'] at b
    rw [a, b]
    congr 2
    exact sum_congr rfl fun w _ => by ring
  · exact sum_congr rfl fun w _ => by ring

lemma sma_cv_delta (f : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : sma_cv f (fun z => if z = 0 then 1 else 0) z = f z := by
  unfold sma_cv
  rw [sum_eq_single z (fun w _ h => by beta_reduce; rw [ite_eq_right (sub_ne_zero.2 h.symm), mul_zero]) (by simp)]
  beta_reduce; rw [sub_self, ite_eq_left rfl, mul_one]

lemma sma_kg_sum (m2 : ℝ) (f : (Fin 4 → ZMod M) → ℝ) : ∑ z, sma_kg m2 f z = m2 * ∑ z, f z := by
  unfold sma_kg
  rw [sum_add_distrib, sum_comm, ← mul_sum, add_eq_right]
  refine sum_eq_zero fun i _ => ?_
  have a := Equiv.sum_comp (Equiv.addRight (cov_unit M i)) f
  have b := Equiv.sum_comp (Equiv.subRight (cov_unit M i)) f
  simp only [Equiv.coe_addRight, Equiv.subRight_apply] at a b
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, a, b]; ring

noncomputable def sma_Jk (j : (Fin 4 → ZMod M) → ℝ) : ℕ → (Fin 4 → ZMod M) → ℝ
  | 0 => j
  | k + 1 => sma_cv j (sma_Jk j k)
noncomputable def sma_Vk (j v : (Fin 4 → ZMod M) → ℝ) : ℕ → (Fin 4 → ZMod M) → ℝ
  | 0 => v
  | k + 1 => fun z => v z + sma_cv j (sma_Vk j v k) z

section
variable {j v G : (Fin 4 → ZMod M) → ℝ} {m2 r : ℝ}

lemma sma_Jk_nn (hj : ∀ z, 0 ≤ j z) (k : ℕ) : ∀ z, 0 ≤ sma_Jk j k z := by
  induction k with
  | zero => exact hj
  | succ k ih => exact fun z => sum_nonneg fun w _ => mul_nonneg (hj _) (ih _)

lemma sma_Vk_nn (hj : ∀ z, 0 ≤ j z) (hv : ∀ z, 0 ≤ v z) (k : ℕ) : ∀ z, 0 ≤ sma_Vk j v k z := by
  induction k with
  | zero => exact hv
  | succ k ih => exact fun z => add_nonneg (hv z) (sum_nonneg fun w _ => mul_nonneg (hj _) (ih _))

lemma sma_Jk_rng (hj : ∀ z, j z ≠ 0 → (cov_len z : ℝ) ≤ r) (k : ℕ) : ∀ z, sma_Jk j k z ≠ 0 → (cov_len z : ℝ) ≤ (k + 1) * r := by
  induction k with
  | zero => simpa [sma_Jk] using hj
  | succ k ih => exact fun z hz => (sma_cv_ne hj ih z hz).trans (le_of_eq (by push_cast; ring))

lemma sma_Vk_rng (r0 : 0 ≤ r) (hj : ∀ z, j z ≠ 0 → (cov_len z : ℝ) ≤ r) (hv : ∀ z, v z ≠ 0 → (cov_len z : ℝ) ≤ r) (k : ℕ) : ∀ z, sma_Vk j v k z ≠ 0 → (cov_len z : ℝ) ≤ (k + 1) * r := by
  induction k with
  | zero => simpa [sma_Vk] using hv
  | succ k ih =>
    intro z hz
    push_cast
    have k0 : 0 ≤ ((k:ℝ) + 1) * r := by positivity
    by_cases h : v z = 0
    · have : sma_cv j (sma_Vk j v k) z ≠ 0 := fun q => hz (by change v z + _ = 0; rw [h, q, add_zero])
      exact (sma_cv_ne hj ih z this).trans (le_of_eq (by ring))
    · linarith [hv z h]

/-- `J ∗ G = G - V`. -/
lemma sma_JkG (h : ∀ z, sma_cv j G z = G z - v z) (k : ℕ) : ∀ z, sma_cv (sma_Jk j k) G z = G z - sma_Vk j v k z := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro z
    rw [sma_Jk, sma_cv_assoc, funext ih, sma_Vk]
    have : sma_cv j (fun z => G z - sma_Vk j v k z) z = sma_cv j G z - sma_cv j (sma_Vk j v k) z := by
      unfold sma_cv; rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
    rw [this, h]; ring

lemma sma_kgV (hG : ∀ z, sma_kg m2 G z = if z = 0 then 1 else 0) (h : ∀ z, sma_cv j G z = G z - v z) (k : ℕ) (z : Fin 4 → ZMod M) :
    sma_kg m2 (sma_Vk j v k) z = (if z = 0 then 1 else 0) - sma_Jk j k z := by
  have a := sma_kg_cv m2 (sma_Jk j k) G z
  rw [funext hG, sma_cv_delta, funext (sma_JkG h k)] at a
  have b : sma_kg m2 (fun z => G z - sma_Vk j v k z) z = sma_kg m2 G z - sma_kg m2 (sma_Vk j v k) z := by
    unfold sma_kg; simp only [Fin.sum_univ_four]; ring
  rw [b, hG] at a; linarith

lemma sma_Jk_sum (hj : ∀ z, 0 ≤ j z) (h1 : ∑ z, j z ≤ 1) (k : ℕ) : ∑ z, sma_Jk j k z ≤ 1 := by
  induction k with
  | zero => exact h1
  | succ k ih => rw [sma_Jk, sma_cv_sum]; exact mul_le_one₀ h1 (sum_nonneg fun z _ => sma_Jk_nn hj k z) ih

lemma sma_Vk_sum (hj : ∀ z, 0 ≤ j z) (hv : ∀ z, 0 ≤ v z) (h1 : ∑ z, j z ≤ 1) (k : ℕ) : ∑ z, sma_Vk j v k z ≤ (k + 1) * ∑ z, v z := by
  induction k with
  | zero => simp [sma_Vk]
  | succ k ih =>
    simp only [sma_Vk]
    rw [sum_add_distrib, sma_cv_sum]
    have := mul_le_mul_of_nonneg_right h1 (sum_nonneg fun z (_ : z ∈ univ) => sma_Vk_nn hj hv k z)
    push_cast; linarith

/-- One difference on each factor. -/
lemma sma_Jk_diffs {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hj : ∀ z, 0 ≤ j z) (h1 : ∑ z, j z ≤ 1) (hA : ∀ z, j z ≤ A) (hB : ∀ b, sma_St b → ∑ w, |j (w + b) - j w| ≤ B) (k : ℕ) :
    ∀ as : List (Fin 4 → ZMod M), (∀ b ∈ as, sma_St b) → as.length ≤ k → ∀ z, |cov_diffs as (sma_Jk j k) z| ≤ A * B ^ as.length := by
  induction k with
  | zero =>
    intro as _ hl z
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simpa [cov_diffs, sma_Jk, abs_of_nonneg (hj z)] using hA z
  | succ k ih =>
    intro as has hl z
    cases as with
    | nil =>
      rw [sma_Jk, sma_cv_diffs]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => ?_).trans ((sum_mul univ j (A * B ^ 0)).symm.le.trans ?_))
      · rw [abs_mul, abs_of_nonneg (hj w)]; exact mul_le_mul_of_nonneg_left (ih [] (by simp) (Nat.zero_le _) _) (hj w)
      · exact mul_le_of_le_one_left (by positivity) h1
    | cons b as =>
      rw [sma_Jk, sma_cv_diffs1]
      have l : as.length ≤ k := by simpa using hl
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => ?_).trans ((sum_mul univ (fun w => |j (w + b) - j w|) (A * B ^ as.length)).symm.le.trans ?_))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih as (fun c hc => has c (List.mem_cons_of_mem _ hc)) l _) (abs_nonneg _)
      · refine (mul_le_mul_of_nonneg_right (hB b (has b List.mem_cons_self)) (by positivity)).trans (le_of_eq ?_)
        rw [List.length_cons, pow_succ]; ring
end

/-! ### Sums over balls -/
lemma sma_ball {f : (Fin 4 → ZMod M) → ℝ} {A r : ℝ} (A0 : 0 ≤ A) (r0 : 0 ≤ r) (h : ∀ z, |f z| ≤ A) (hr : ∀ z, f z ≠ 0 → (cov_len z : ℝ) ≤ r) : ∑ z, |f z| ≤ (2 * r + 1) ^ 4 * A := by
  have h1 : ∀ z, |f z| ≤ if cov_len z ≤ ⌊r⌋₊ then A else 0 := fun z => by
    split_ifs with q
    · exact h z
    · exact le_of_eq (abs_eq_zero.2 (by by_contra hc; exact q (Nat.le_floor (hr z hc))))
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((crA_card M _).trans ?_) A0
  have := Nat.floor_le r0
  gcongr

lemma sma_dy (k : ℕ) : ∑ z : Fin 4 → ZMod M with cov_len z ≤ 2 ^ k, ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ ≤ 625 * 4 ^ k := by
  have c := fun R => crA_card M R
  induction k with
  | zero =>
    refine (sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans ?_
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [(Nat.cast_nonneg (cov_len z) : (0:ℝ) ≤ _)]))
    · have := c (2 ^ 0)
      rw [nsmul_eq_mul, mul_one]; refine this.trans ?_; norm_num
  | succ k ih =>
    rw [← sum_filter_add_sum_filter_not _ (fun z => cov_len z ≤ 2 ^ k), filter_filter, filter_filter]
    have e1 : ∑ z : Fin 4 → ZMod M with cov_len z ≤ 2 ^ (k + 1) ∧ cov_len z ≤ 2 ^ k, ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ ≤ 625 * 4 ^ k := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) ih
      simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2
    have e2 : ∑ z : Fin 4 → ZMod M with cov_len z ≤ 2 ^ (k + 1) ∧ ¬ cov_len z ≤ 2 ^ k, ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ ≤ 625 * 4 ^ k := by
      refine (sum_le_card_nsmul _ _ (((2:ℝ) ^ k) ^ 2)⁻¹ fun z hz => ?_).trans ?_
      · simp only [mem_filter, mem_univ, true_and, not_le] at hz
        have : ((2:ℝ) ^ k) ≤ cov_len z := by exact_mod_cast hz.2.le
        gcongr; linarith
      · have h3 : ((univ.filter fun z : Fin 4 → ZMod M => cov_len z ≤ 2 ^ (k + 1) ∧ ¬ cov_len z ≤ 2 ^ k).card : ℝ) ≤ (5 * 2 ^ k) ^ 4 := by
          refine le_trans ?_ ((c (2 ^ (k + 1))).trans ?_)
          · exact_mod_cast card_le_card fun z hz => by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1
          · have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
            push_cast; refine pow_le_pow_left₀ (by positivity) ?_ 4; rw [pow_succ]; linarith
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
        rw [show (4:ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp; norm_num
    have p4 : (0:ℝ) < 4 ^ k := by positivity
    rw [pow_succ (4:ℝ)]; linarith

lemma sma_W2 {r : ℝ} (hr : 1 ≤ r) : ∑ z : Fin 4 → ZMod M with (cov_len z : ℝ) ≤ r, ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ ≤ 2500 * r ^ 2 := by
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near hr one_lt_two
  refine (sum_le_sum_of_subset_of_nonneg (t := univ.filter fun z => cov_len z ≤ 2 ^ (k + 1)) (fun z hz => ?_) fun _ _ _ => by positivity).trans ((sma_dy (k + 1)).trans ?_)
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have : (cov_len z : ℝ) ≤ 2 ^ (k + 1) := hz.trans h2.le
    exact_mod_cast this
  · have : (4:ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ, this]
    have := pow_le_pow_left₀ (by positivity) h1 2
    linarith
end Rg
