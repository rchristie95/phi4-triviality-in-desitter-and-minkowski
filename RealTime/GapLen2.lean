import RealTime.GapLen

/-!
# The inverse correlation length

`ml ρ J` is the rate of the exponential decay of the two-point function along an axis.  It is the infimum of `-log(S(n e₀)/S(0))/n` by reflection positivity, and the supremum of `-log Y_r/(r + 1)` by the inequality
of Simon and Lieb.  So it is continuous in `J`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current FlatTriviality
open DSTriviality.Spin (Law gV gInf)
open DSTriviality.GS (LiebLaw Jin)

/-! ### Sequences with `w(n+1)² ≤ w(n) w(n+2)` -/

/-- The secant slopes from `0` of a log-convex sequence. -/
lemma slope_anti {w : ℕ → ℝ} (w0 : ∀ n, 0 < w n) (lc : ∀ n, w (n + 1) ^ 2 ≤ w n * w (n + 2)) :
    Antitone fun n : ℕ => -Real.log (w (n + 1) / w 0) / ((n + 1 : ℕ) : ℝ) := by
  set L : ℕ → ℝ := fun n => Real.log (w n) with hL
  have cv : ∀ n, 2 * L (n + 1) ≤ L n + L (n + 2) := fun n => by
    have := Real.log_le_log (pow_pos (w0 _) 2) (lc n)
    rw [Real.log_pow, Real.log_mul (w0 _).ne' (w0 _).ne'] at this
    exact_mod_cast this
  have st : ∀ n : ℕ, (L (n + 1) - L 0) ≤ (n + 1) * (L (n + 2) - L (n + 1)) := fun n => by
    induction n with
    | zero => have := cv 0; simp only [Nat.cast_zero, zero_add, one_mul] at this ⊢; linarith
    | succ n ih =>
      have := mul_le_mul_of_nonneg_left (cv (n + 1)) (by positivity : (0 : ℝ) ≤ n + 1 + 1)
      push_cast at ih ⊢
      simp only [add_assoc] at ih this ⊢
      norm_num at ih this ⊢
      nlinarith
  refine antitone_nat_of_succ_le fun n => ?_
  rw [Real.log_div (w0 _).ne' (w0 _).ne', Real.log_div (w0 _).ne' (w0 _).ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have := st n
  change -(L (n + 1 + 1) - L 0) * ((n + 1 : ℕ) : ℝ) ≤ -(L (n + 1) - L 0) * ((n + 1 + 1 : ℕ) : ℝ)
  push_cast
  nlinarith

section
variable {ρ : Measure ℝ} {J : ℝ≥0}

lemma nrm_onAxis (n : ℕ) : nrm (onAxis n) = n := by
  refine le_antisymm (nrm_le.2 fun i => ?_) ?_
  · unfold onAxis; split_ifs <;> simp
  · have := le_nrm (onAxis n) 0
    simpa [onAxis] using this

/-- The value on the axis is the largest one at the same distance. -/
lemma axis_ge (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (x : Z4) : GJ ρ J x ≤ GJ ρ J (onAxis (nrm x)) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) ⟨0, mem_univ _⟩ fun i => (x i).natAbs
  have hi : nrm x = (x i).natAbs := hi
  refine ENNReal.toReal_mono (fin _) ?_
  rw [← SS_perm hρ (Equiv.swap 0 i) (onAxis (nrm x))]
  refine S_mono hρ _ _ fun j => ?_
  by_cases h : j = i
  · subst h; rw [Equiv.swap_apply_right]; simp [onAxis, hi]
  · have : Equiv.swap 0 i j ≠ 0 := fun k => h (by
      have := congrArg (Equiv.swap 0 i) k
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this)
    simp [onAxis, this]

lemma Y_up (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (r : ℕ) : Yf ρ J r ≤ 8 * (2 * r + 1 : ℝ) ^ 3 * (J * GJ ρ J (onAxis r)) := by
  unfold Yf
  have : ∑ q ∈ edges r, gV ρ (fl J) (zb r) 0 q.1 ≤ #(edges r) • GJ ρ J (onAxis r) := sum_le_card_nsmul _ _ _ fun q hq => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hq
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
    have hu := Fintype.mem_piFinset.1 hu
    have ur : nrm u = r := by
      refine le_antisymm (nrm_le.2 fun j => ?_) ?_
      · have := hu j
        split_ifs at this
        · rw [mem_singleton] at this; omega
        · rw [mem_singleton] at this; omega
        · rw [mem_Icc] at this; omega
      · have := hu i.1
        simp only [ite_true, mem_singleton] at this
        refine le_trans ?_ (le_nrm u i.1)
        rw [this]; split_ifs <;> simp
    refine (gV_SS fin _ _).trans ?_
    have := axis_ge hρ fin u
    rwa [ur] at this
  refine (mul_le_mul_of_nonneg_left this (NNReal.coe_nonneg _)).trans ?_
  rw [nsmul_eq_mul]
  have c : (#(edges r) : ℝ) ≤ 8 * (2 * r + 1) ^ 3 := by exact_mod_cast edges_card r
  have s0 : 0 ≤ (J : ℝ) * GJ ρ J (onAxis r) := mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
  calc _ = #(edges r) * ((J : ℝ) * GJ ρ J (onAxis r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c s0

/-- Log-convexity along the axis. -/
lemma axis_lc (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (n : ℕ) : GJ ρ J (onAxis (n + 1)) ^ 2 ≤ GJ ρ J (onAxis n) * GJ ρ J (onAxis (n + 2)) := by
  have ax : ∀ m : ℕ, (Fin.cons (m : ℤ) (0 : Fin 3 → ℤ) : Z4) = onAxis m := fun m => by
    ext i; refine Fin.cases (by simp [onAxis]) (fun l => by simp [onAxis, Fin.succ_ne_zero]) i
  have q : ∀ s t : ℝ, 0 ≤ s ^ 2 * GJ ρ J (onAxis n) + 2 * (s * t) * GJ ρ J (onAxis (n + 1)) + t ^ 2 * GJ ρ J (onAxis (n + 2)) := fun s t => by
    have k := rp_ax hρ (fin_two hρ fin) (ι := Fin 2) (fun a => n / 2 + a) (fun _ => 0) ![s, t] (ε := n % 2) (by omega)
    have e0 : n / 2 + 0 + (n / 2 + 0) + n % 2 = n := by omega
    have e1 : n / 2 + 0 + (n / 2 + 1) + n % 2 = n + 1 := by omega
    have e2 : n / 2 + 1 + (n / 2 + 0) + n % 2 = n + 1 := by omega
    have e3 : n / 2 + 1 + (n / 2 + 1) + n % 2 = n + 2 := by omega
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, e0, e1, e2, e3, sub_self, ax, Matrix.cons_val_zero, Matrix.cons_val_one] at k
    refine k.trans_eq ?_
    unfold GJ; ring
  have a0 : 0 ≤ GJ ρ J (onAxis n) := ENNReal.toReal_nonneg
  have b0 : 0 ≤ GJ ρ J (onAxis (n + 1)) := ENNReal.toReal_nonneg
  have c0 : 0 ≤ GJ ρ J (onAxis (n + 2)) := ENNReal.toReal_nonneg
  have h := q (GJ ρ J (onAxis (n + 2))) (-GJ ρ J (onAxis (n + 1)))
  rcases c0.eq_or_lt with e | e
  · rw [← e, mul_zero]
    by_contra k
    have b1 : 0 < GJ ρ J (onAxis (n + 1)) := lt_of_le_of_ne b0 fun e => k (by rw [← e]; simp)
    have := q (-1) ((GJ ρ J (onAxis n) + 1) / GJ ρ J (onAxis (n + 1)))
    rw [← e, mul_zero, add_zero] at this
    have e2 : 2 * (-1 * ((GJ ρ J (onAxis n) + 1) / GJ ρ J (onAxis (n + 1)))) * GJ ρ J (onAxis (n + 1)) = -2 * (GJ ρ J (onAxis n) + 1) := by field_simp
    rw [e2] at this
    linarith
  · have h2 : 0 ≤ GJ ρ J (onAxis (n + 2)) * (GJ ρ J (onAxis n) * GJ ρ J (onAxis (n + 2)) - GJ ρ J (onAxis (n + 1)) ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right h2 e]

end
end RealTime.Gap
