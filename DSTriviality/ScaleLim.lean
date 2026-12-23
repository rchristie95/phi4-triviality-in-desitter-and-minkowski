module

public import DSTriviality.Theta

/-!
# Blocks of side `L/m`

If `θ` varies slowly near `1/L_n`, the block averages for blocks of side `L_n/m`, divided by `θ(1/L_n) L_n⁶`, converge to `m⁻⁶ IK` (`scale_lim`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

namespace DSTriviality.Flat

open Current Hankel

/-- The normalisation at scale `L`. -/
noncomputable def nrmL (S : Z4 → ℝ) (L : ℕ) : ℝ := Th S (L : ℝ)⁻¹ * L ^ 6

theorem scale_lim {S : ℕ → Z4 → ℝ} (hS : ∀ n, Fld (S n)) (s0 : ∀ n, 0 < S n 0) {L : ℕ → ℕ} (L1 : ∀ n, 1 ≤ L n) (hL : Tendsto L atTop atTop)
    (tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * k) / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1))
    (te : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 2 / Th (S n) (L n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0)) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (S n) (L n / m) k / nrmL (S n) (L n)) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := by
  have pi0 := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have Li : ∀ n, (L n : ℝ)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)
  have tL : ∀ n, 0 < Th (S n) (L n : ℝ)⁻¹ := fun n => Th_pos (hS n) (s0 n) (inv_pos.2 (L0 n)) (by linarith [Li n])
  set M : ℕ → ℕ := fun n => max 1 (L n / m) with hMd
  have M1 : ∀ n, 1 ≤ M n := fun n => le_max_left _ _
  have M0 : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast M1 n
  have Mi : ∀ n, (M n : ℝ)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast M1 n)
  have tM : ∀ n, 0 < Th (S n) (M n : ℝ)⁻¹ := fun n => Th_pos (hS n) (s0 n) (inv_pos.2 (M0 n)) (by linarith [Mi n])
  have ev : ∀ᶠ n in atTop, M n = L n / m ∧ (M n : ℝ) * m ≤ L n ∧ (L n : ℝ) ≤ M n * (2 * m) ∧ (L n : ℝ) ≤ M n * m + m := by
    filter_upwards [hL.eventually_ge_atTop (2 * m)] with n hn
    have a : 1 ≤ L n / m := by rw [Nat.one_le_div_iff hm]; omega
    have e : M n = L n / m := max_eq_right a
    have b := Nat.lt_div_mul_add (a := L n) (b := m) hm
    have c := Nat.div_mul_le_self (L n) m
    rw [e]
    refine ⟨rfl, by exact_mod_cast c, ?_, by exact_mod_cast b.le⟩
    have : L n ≤ L n / m * (2 * m) := by nlinarith
    exact_mod_cast this
  have hM : Tendsto M atTop atTop := by
    refine (Nat.tendsto_div_const_atTop (by omega : m ≠ 0)).comp hL |>.congr' ?_
    filter_upwards [ev] with n hn using hn.1.symm
  have Lk : ∀ c : ℝ, ∀ᶠ n in atTop, (L n : ℝ)⁻¹ * c ≤ Real.pi := fun c => by
    have : Tendsto (fun n => (L n : ℝ)⁻¹ * c) atTop (𝓝 (0 * c)) := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)).mul_const c
    rw [zero_mul] at this
    exact (this.eventually_lt_const pi0).mono fun n h => h.le
  -- ratios between the two scales
  have rat : ∀ κ : ℝ, 0 < κ → Tendsto (fun n => Th (S n) ((M n : ℝ)⁻¹ * κ) / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := fun κ κ0 => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tk (m * κ) (by positivity)) (tk (2 * m * κ) (by positivity)) ?_ ?_
    · filter_upwards [ev, Lk (2 * m * κ)] with n hn h2
      have a : (L n : ℝ)⁻¹ * m ≤ (M n : ℝ)⁻¹ := by rw [inv_mul_eq_div, div_le_iff₀ (L0 n), inv_mul_eq_div, le_div_iff₀ (M0 n)]; linarith [hn.2.1]
      have b : (M n : ℝ)⁻¹ ≤ (L n : ℝ)⁻¹ * (2 * m) := by rw [inv_mul_eq_div, le_div_iff₀ (L0 n), inv_mul_eq_div, div_le_iff₀ (M0 n)]; linarith [hn.2.2.1]
      refine div_le_div_of_nonneg_right (Th_mono (hS n) (by have := L0 n; positivity) ?_ ?_) (tL n).le
      · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a κ0.le
      · refine (mul_le_mul_of_nonneg_right b κ0.le).trans ?_; rwa [mul_assoc]
    · filter_upwards [ev, Lk (2 * m * κ)] with n hn h2
      have b : (M n : ℝ)⁻¹ ≤ (L n : ℝ)⁻¹ * (2 * m) := by rw [inv_mul_eq_div, le_div_iff₀ (L0 n), inv_mul_eq_div, div_le_iff₀ (M0 n)]; linarith [hn.2.2.1]
      refine div_le_div_of_nonneg_right (Th_mono (hS n) (by have := M0 n; positivity) ?_ h2) (tL n).le
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b κ0.le
  have rat1 : Tendsto (fun n => Th (S n) (M n : ℝ)⁻¹ / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := by simpa only [mul_one] using rat 1 one_pos
  have B := box_lim hS M1 hM tM (fun κ κ0 => by
      have := (rat κ κ0).div rat1 one_ne_zero
      rw [div_one] at this
      refine this.congr fun n => ?_
      rw [Pi.div_apply, div_div_div_cancel_right₀ (tL n).ne']) (by
      have := te.const_mul (4 * (m : ℝ) ^ 2)
      rw [mul_zero] at this
      refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by have := tM n; positivity) (Fh_nonneg (hS n) _)) ?_ this
      filter_upwards [ev] with n hn
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Fh_nonneg (hS n) _)
      have b : (M n : ℝ)⁻¹ ≤ (L n : ℝ)⁻¹ * (2 * m) := by rw [inv_mul_eq_div, le_div_iff₀ (L0 n), inv_mul_eq_div, div_le_iff₀ (M0 n)]; linarith [hn.2.2.1]
      have c : (L n : ℝ)⁻¹ ≤ (M n : ℝ)⁻¹ := inv_anti₀ (M0 n) (by nlinarith [hn.2.1, M0 n, (by exact_mod_cast hm : (1 : ℝ) ≤ m)])
      have d := Th_mono (hS n) (inv_pos.2 (L0 n)).le c (by linarith [Mi n])
      calc (M n : ℝ)⁻¹ ^ 2 / Th (S n) (M n : ℝ)⁻¹ ≤ ((L n : ℝ)⁻¹ * (2 * m)) ^ 2 / Th (S n) (L n : ℝ)⁻¹ :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (inv_pos.2 (M0 n)).le b 2) (tL n) d
        _ = _ := by ring) k
  have q : Tendsto (fun n => (M n : ℝ) / L n) atTop (𝓝 (m : ℝ)⁻¹) := by
    have a : Tendsto (fun n => (m : ℝ)⁻¹ - (L n : ℝ)⁻¹) atTop (𝓝 ((m : ℝ)⁻¹ - 0)) := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)).const_sub _
    rw [sub_zero] at a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
    · filter_upwards [ev] with n hn
      rw [le_div_iff₀ (L0 n), sub_mul, inv_mul_cancel₀ (L0 n).ne', inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ m0]; linarith [hn.2.2.2]
    · filter_upwards [ev] with n hn
      rw [div_le_iff₀ (L0 n), inv_mul_eq_div, le_div_iff₀ m0]; exact hn.2.1
  have F := (B.mul rat1).mul (q.pow 6)
  rw [mul_one, mul_comm (IK _), inv_pow] at F
  refine F.congr' ?_
  filter_upwards [ev] with n hn
  rw [hn.1]
  have a := (tM n).ne'
  have b := (tL n).ne'
  have c := (M0 n).ne'
  have d := (L0 n).ne'
  rw [hn.1] at a c
  unfold nrmL
  generalize Th (S n) ((L n / m : ℕ) : ℝ)⁻¹ = x at a ⊢
  generalize Th (S n) (L n : ℝ)⁻¹ = y at b ⊢
  field_simp

end DSTriviality.Flat
