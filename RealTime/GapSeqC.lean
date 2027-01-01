import RealTime.GapReal
import DSTriviality.BadUnif

/-!
# Critical models that change with the spacing: the exceptional scales in terms of `ζ`
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)

lemma zeta_mono {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') {k k' : ℝ} (k0 : 0 < k) (h : k ≤ k') (k1 : k' < Real.pi) : zeta ρ (Jc ρ') k ≤ zeta ρ (Jc ρ') k' := by
  rw [zeta_eq, zeta_eq]; exact mul_le_mul_of_nonneg_left (zc_mono M.law M.lieb M.fin M.bdd M.hat.1 k0 h k1) M.Jpos.le

lemma zeta_pos {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') {k : ℝ} (k0 : 0 < k) (k1 : k < Real.pi) : 0 < zeta ρ (Jc ρ') k := by
  rw [zeta_eq]; exact mul_pos M.Jpos (M.zp k0 k1)

/-- `-log ζ(2⁻ʲ)`. -/
noncomputable def zw (ρ : Measure ℝ) (J : ℝ) (j : ℕ) : ℝ := -Real.log (zeta ρ J ((2 : ℝ) ^ j)⁻¹)

lemma two0 (j : ℕ) : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
lemma two1 (j : ℕ) : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
lemma two1' (j : ℕ) : ((2 : ℝ) ^ j)⁻¹ < Real.pi := (two1 j).trans_lt (by linarith [Real.pi_gt_three])

lemma zw_mono {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') : Monotone (zw ρ (Jc ρ')) := fun i j h =>
  neg_le_neg (Real.log_le_log (zeta_pos M (two0 j) (two1' j)) (zeta_mono M (two0 j) (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)) (two1' i)))

/-- **The exceptional scales are few**, uniformly in the model. -/
theorem zw_card : ∃ C : ℝ, ∀ {ρ ρ' : Measure ℝ}, Mod ρ ρ' → ∀ N : ℕ, 1 ≤ N → ((bad (zw ρ (Jc ρ')) ∩ Set.Iio N).ncard : ℝ) ≤ C * (1 + Real.log N) ^ 3 := by
  obtain ⟨c, c0, low⟩ := zeta_low
  set C := |Real.log (131072 * cIR)| + |Real.log c| with hC
  refine ⟨32 * (C + 4), fun {ρ ρ'} M N hN => bad_card (zw_mono M) (by positivity) (fun j => ?_) hN⟩
  have p := fun j => zeta_pos M (two0 j) (two1' j)
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have a := low M (two0 j) (two1 j)
  rw [one_div, inv_inv, Real.log_pow] at a
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have a := (div_le_div_of_nonneg_left c0.le (by positivity) (by nlinarith : 1 + (j : ℝ) * Real.log 2 ≤ 1 + j)).trans a
  have a := Real.log_le_log (by positivity) a
  rw [Real.log_div c0.ne' (by positivity)] at a
  have b := Real.log_le_log (p 0) (zeta_up M (two0 0) (two1 0))
  have := le_abs_self (Real.log (131072 * cIR))
  have := neg_abs_le (Real.log c)
  unfold zw
  linarith

/-- **The criterion holds outside the exceptional scales.** -/
theorem slow_seq {ρ ρ' : ℕ → Measure ℝ} (M : ∀ n, Mod (ρ n) (ρ' n)) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (hE : ∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ bad (zw (ρ n) (Jc (ρ' n))))
    {k : ℝ} (k0 : 0 < k) : Tendsto (fun n => zeta (ρ n) (Jc (ρ' n)) (a n * k) / zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 1) := by
  have pi3 := Real.pi_gt_three
  set Tc : ℕ → ℕ → ℝ := fun n j => zeta (ρ n) (Jc (ρ' n)) ((2 : ℝ) ^ j)⁻¹ with hTc
  have i0 := two0
  have i1 := two1'
  have Tp : ∀ n j, 0 < Tc n j := fun n j => zeta_pos (M n) (two0 j) (two1' j)
  set j : ℕ → ℕ := fun n => Nat.log 2 ⌊1 / a n⌋₊ with hj
  have ft : Tendsto (fun n => ⌊1 / a n⌋₊) atTop atTop := S4.fl_top a0 ap
  have jt : Tendsto j atTop atTop := tendsto_atTop.2 fun b => (ft.eventually_ge_atTop (2 ^ b)).mono fun n hn => Nat.le_log_of_pow_le one_lt_two hn
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max k k⁻¹) (one_lt_two (α := ℝ))
  have k1 : k ≤ 2 ^ r := (le_max_left _ _).trans hr.le
  have k2 : k⁻¹ ≤ 2 ^ r := (le_max_right _ _).trans hr.le
  have D := bad_slow (w := fun n => zw (ρ n) (Jc (ρ' n))) (fun n => zw_mono (M n)) jt hE (r + 1)
  have e1 : Tendsto (fun n => Real.exp (-(-Real.log (Tc n (j n + (r + 1))) - -Real.log (Tc n (j n - (r + 1)))))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp D.neg
    rwa [neg_zero, Real.exp_zero] at this
  have e2 : Tendsto (fun n => Real.exp (-Real.log (Tc n (j n + (r + 1))) - -Real.log (Tc n (j n - (r + 1))))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp D
    rwa [Real.exp_zero] at this
  have bd : ∀ᶠ n in atTop, (Tc n (j n + (r + 1)) ≤ zeta (ρ n) (Jc (ρ' n)) (a n) ∧ zeta (ρ n) (Jc (ρ' n)) (a n) ≤ Tc n (j n - (r + 1))) ∧
      Tc n (j n + (r + 1)) ≤ zeta (ρ n) (Jc (ρ' n)) (a n * k) ∧ zeta (ρ n) (Jc (ρ' n)) (a n * k) ≤ Tc n (j n - (r + 1)) := by
    filter_upwards [jt.eventually_ge_atTop (r + 1), ft.eventually_ge_atTop 1] with n h1 h2
    have a1 := ap n
    have two1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ one_le_two
    -- `2^j ≤ 1/a < 2^(j+1)`
    have b1 : (2 : ℝ) ^ j n * a n ≤ 1 := by
      have h : 2 ^ j n ≤ ⌊1 / a n⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have h' : (2 : ℝ) ^ j n ≤ 1 / a n := (by exact_mod_cast h : (2 : ℝ) ^ j n ≤ (⌊1 / a n⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      rwa [le_div_iff₀ a1] at h'
    have b2 : 1 ≤ (2 : ℝ) ^ (j n + 1) * a n := by
      have h : ⌊1 / a n⌋₊ + 1 ≤ 2 ^ (j n + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have h' : 1 / a n ≤ (2 : ℝ) ^ (j n + 1) := (Nat.lt_floor_add_one (1 / a n)).le.trans (by exact_mod_cast h)
      rwa [div_le_iff₀ a1] at h'
    have up : ∀ q : ℝ, 0 < q → q ≤ 2 ^ r → a n * q ≤ ((2 : ℝ) ^ (j n - (r + 1)))⁻¹ := fun q q0 hq => by
      rw [← one_div, le_div_iff₀ (by positivity)]
      have s : (2 : ℝ) ^ j n = 2 ^ (j n - (r + 1)) * (2 ^ r * 2) := by rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [s] at b1
      have p := pow_pos (two_pos (α := ℝ)) (j n - (r + 1))
      calc a n * q * 2 ^ (j n - (r + 1)) ≤ a n * 2 ^ r * 2 ^ (j n - (r + 1)) := by gcongr
        _ ≤ 2 ^ (j n - (r + 1)) * (2 ^ r * 2) * a n := by nlinarith [mul_pos (mul_pos a1 p) (two1.trans_lt' one_pos)]
        _ ≤ 1 := b1
    have dn : ∀ q : ℝ, 0 < q → q⁻¹ ≤ 2 ^ r → ((2 : ℝ) ^ (j n + (r + 1)))⁻¹ ≤ a n * q := fun q q0 hq => by
      rw [← one_div, div_le_iff₀ (by positivity)]
      have s : (2 : ℝ) ^ (j n + (r + 1)) = 2 ^ (j n + 1) * 2 ^ r := by rw [← pow_add]; congr 1; omega
      have t : 1 ≤ q * 2 ^ r := by
        have := mul_le_mul_of_nonneg_left hq q0.le
        rwa [mul_inv_cancel₀ q0.ne'] at this
      rw [s]
      calc (1 : ℝ) ≤ (2 ^ (j n + 1) * a n) * (q * 2 ^ r) := one_le_mul_of_one_le_of_one_le b2 t
        _ = _ := by ring
    have zm : ∀ q : ℝ, 0 < q → q ≤ 2 ^ r → q⁻¹ ≤ 2 ^ r → Tc n (j n + (r + 1)) ≤ zeta (ρ n) (Jc (ρ' n)) (a n * q) ∧ zeta (ρ n) (Jc (ρ' n)) (a n * q) ≤ Tc n (j n - (r + 1)) := fun q q0 h h' => by
      exact ⟨zeta_mono (M n) (i0 _) (dn q q0 h') ((up q q0 h).trans_lt (i1 _)), zeta_mono (M n) (mul_pos a1 q0) (up q q0 h) (i1 _)⟩
    have z1 := zm 1 one_pos two1 (by rw [inv_one]; exact two1)
    rw [mul_one] at z1
    exact ⟨z1, zm k k0 k1 k2⟩
  have ex : ∀ n i l, Real.exp (-Real.log (Tc n i) - -Real.log (Tc n l)) = Tc n l / Tc n i := fun n i l => by
    rw [neg_sub_neg, Real.exp_sub, Real.exp_log (Tp n l), Real.exp_log (Tp n i)]
  have ex' : ∀ n i l, Real.exp (-(-Real.log (Tc n i) - -Real.log (Tc n l))) = Tc n i / Tc n l := fun n i l => by rw [neg_sub, ex]
  simp only [ex'] at e1
  simp only [ex] at e2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e1 e2 (bd.mono fun n ⟨⟨h1, h2⟩, h3, h4⟩ => ?_) (bd.mono fun n ⟨⟨h1, h2⟩, h3, h4⟩ => ?_)
  · exact div_le_div₀ ((Tp _ _).le.trans h3) h3 ((Tp _ _).trans_le h1) h2
  · exact div_le_div₀ (Tp _ _).le h4 (Tp _ _) h1

end RealTime.Gap
