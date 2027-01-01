import RealTime.GapBridge1

/-!
# The criterion holds at most scales
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ')
include M

/-- **The criterion holds at most scales**, and at all scales if `ζ` has a positive limit. -/
theorem critScales_of : CritScales ρ := fun J hJ => by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  obtain rfl := (M.crit J).1 hJ
  have Jp := M.Jpos
  have pi3 := Real.pi_gt_three
  constructor
  · obtain ⟨U, Tc, c, hU, hT, anti, c0, lo⟩ := crit_theta M.law M.lieb M.fin M.bdd M.dcp
    have i0 : ∀ j : ℕ, 0 < ((2 : ℝ) ^ j)⁻¹ := fun j => by positivity
    have i1 : ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ < Real.pi := fun j => (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans_lt (by linarith)
    have eT : ∀ j, Tc j = zc (critHat ρ (Jc ρ')) ((2 : ℝ) ^ j)⁻¹ := fun j => tendsto_nhds_unique (hT j) ((Th_lim gl (i0 j) (i1 j)).mono_left hU)
    have Tp : ∀ j, 0 < Tc j := fun j => (by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo j)
    obtain ⟨E, thin, sl⟩ := slow (w := fun j => -Real.log (Tc j)) (fun i j h => neg_le_neg (Real.log_le_log (Tp j) (anti h))) (C := -Real.log c) fun j => by
      have := Real.log_le_log (by positivity) (lo j)
      rw [Real.log_div c0.ne' (by positivity)] at this
      linarith
    refine ⟨E, thin, fun a ap a0 hE => M.slow_iff.2 fun k k0 => ?_⟩
    set j : ℕ → ℕ := fun n => Nat.log 2 ⌊1 / a n⌋₊ with hj
    have ft : Tendsto (fun n => ⌊1 / a n⌋₊) atTop atTop := S4.fl_top a0 ap
    have jt : Tendsto j atTop atTop := tendsto_atTop.2 fun b => (ft.eventually_ge_atTop (2 ^ b)).mono fun n hn => Nat.le_log_of_pow_le one_lt_two hn
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max k k⁻¹) (one_lt_two (α := ℝ))
    have k1 : k ≤ 2 ^ r := (le_max_left _ _).trans hr.le
    have k2 : k⁻¹ ≤ 2 ^ r := (le_max_right _ _).trans hr.le
    have D := sl j jt hE (r + 1)
    have e1 : Tendsto (fun n => Real.exp (-(-Real.log (Tc (j n + (r + 1))) - -Real.log (Tc (j n - (r + 1)))))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp D.neg
      rwa [neg_zero, Real.exp_zero] at this
    have e2 : Tendsto (fun n => Real.exp (-Real.log (Tc (j n + (r + 1))) - -Real.log (Tc (j n - (r + 1))))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp D
      rwa [Real.exp_zero] at this
    have bd : ∀ᶠ n in atTop, (Tc (j n + (r + 1)) ≤ zc (critHat ρ (Jc ρ')) (a n) ∧ zc (critHat ρ (Jc ρ')) (a n) ≤ Tc (j n - (r + 1))) ∧
        Tc (j n + (r + 1)) ≤ zc (critHat ρ (Jc ρ')) (a n * k) ∧ zc (critHat ρ (Jc ρ')) (a n * k) ≤ Tc (j n - (r + 1)) := by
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
      have zm : ∀ q : ℝ, 0 < q → q ≤ 2 ^ r → q⁻¹ ≤ 2 ^ r → Tc (j n + (r + 1)) ≤ zc (critHat ρ (Jc ρ')) (a n * q) ∧ zc (critHat ρ (Jc ρ')) (a n * q) ≤ Tc (j n - (r + 1)) := fun q q0 h h' => by
        rw [eT, eT]
        exact ⟨zc_mono M.law M.lieb M.fin M.bdd gl (i0 _) (dn q q0 h') ((up q q0 h).trans_lt (i1 _)), zc_mono M.law M.lieb M.fin M.bdd gl (mul_pos a1 q0) (up q q0 h) (i1 _)⟩
      have z1 := zm 1 one_pos two1 (by rw [inv_one]; exact two1)
      rw [mul_one] at z1
      exact ⟨z1, zm k k0 k1 k2⟩
    have ex : ∀ i l, Real.exp (-Real.log (Tc i) - -Real.log (Tc l)) = Tc l / Tc i := fun i l => by
      rw [neg_sub_neg, Real.exp_sub, Real.exp_log (Tp l), Real.exp_log (Tp i)]
    have ex' : ∀ i l, Real.exp (-(-Real.log (Tc i) - -Real.log (Tc l))) = Tc i / Tc l := fun i l => by rw [neg_sub, ex]
    simp only [ex'] at e1
    simp only [ex] at e2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e1 e2 (bd.mono fun n ⟨⟨h1, h2⟩, h3, h4⟩ => ?_) (bd.mono fun n ⟨⟨h1, h2⟩, h3, h4⟩ => ?_)
    · exact div_le_div₀ ((Tp _).le.trans h3) h3 ((Tp _).trans_le h1) h2
    · exact div_le_div₀ (Tp _).le h4 (Tp _) h1
  · intro z z0 hz a ap a0 k k0
    have t : ∀ q : ℝ, 0 < q → Tendsto (fun n => zeta ρ (Jc ρ') (q * a n)) atTop (𝓝 z) := fun q q0 =>
      hz.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using a0.const_mul q, Eventually.of_forall fun n => mul_pos q0 (ap n)⟩)
    have := (t k k0).div (t 1 one_pos) z0.ne'
    simp only [one_mul, div_self z0.ne'] at this
    exact this

end RealTime.Gap
