import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Real.Basic

/-!
# Reflection positivity of Gaussian lattice fields

`mat_rp`: if a symmetric matrix `M ≥ 0` is invariant under an involution `e`, and the only entries between the two sides `N` and `e N` are `M x (e x) ≤ 0`, then the inverse `G` of `M` satisfies
`∑ c_x c_y G(e x, y) ≥ 0` for all `c` that vanish on the side `e N`.
-/

open Finset

namespace RealTime.AdsT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The inverse of a matrix `≥ 0` is `≥ 0`. -/
theorem mat_psd {M G : V → V → ℝ} (psd : ∀ z : V → ℝ, 0 ≤ ∑ x, ∑ y, M x y * z x * z y) (inv : ∀ x z, ∑ y, M x y * G y z = if x = z then 1 else 0) (c : V → ℝ) : 0 ≤ ∑ x, ∑ y, c x * c y * G x y := by
  have Mu : ∀ x, ∑ y, M x y * ∑ z, G y z * c z = c x := fun x => by
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ z, ∑ y, M x y * (G y z * c z) = (if x = z then 1 else 0) * c z := fun z => by
      rw [← inv x z, sum_mul]; exact sum_congr rfl fun y _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  refine (psd fun x => ∑ z, G x z * c z).trans_eq (sum_congr rfl fun x _ => ?_)
  have : ∑ y, M x y * (∑ z, G x z * c z) * (∑ z, G y z * c z) = (∑ z, G x z * c z) * ∑ y, M x y * ∑ z, G y z * c z := by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [this, Mu, sum_mul]
  exact sum_congr rfl fun y _ => by ring

theorem mat_rp {M G : V → V → ℝ} (sM : ∀ x y, M x y = M y x) (psd : ∀ z : V → ℝ, 0 ≤ ∑ x, ∑ y, M x y * z x * z y) (inv : ∀ x z, ∑ y, M x y * G y z = if x = z then 1 else 0)
    (e : V ≃ V) (ee : ∀ x, e (e x) = x) (Me : ∀ x y, M (e x) (e y) = M x y) (N : V → Prop) (fix : ∀ x, ¬ N x → ¬ N (e x) → e x = x)
    (off : ∀ x y, N x → N y → x ≠ y → M x (e y) = 0) (neg : ∀ x, N x → M x (e x) ≤ 0) {c : V → ℝ} (hc : ∀ x, N (e x) → c x = 0) :
    0 ≤ ∑ x, ∑ y, c x * c y * G (e x) y := by
  classical
  set u : V → ℝ := fun x => ∑ y, G x y * c y with hu
  have Mu : ∀ x, ∑ y, M x y * u y = c x := fun x => by
    simp only [hu, mul_sum]
    rw [sum_comm]
    have : ∀ z, ∑ y, M x y * (G y z * c z) = (if x = z then 1 else 0) * c z := fun z => by
      rw [← inv x z, sum_mul]; exact sum_congr rfl fun y _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have Mv : ∀ x, ∑ y, M x y * u (e y) = c (e x) := fun x => by
    rw [← Mu (e x), ← Equiv.sum_comp e]
    exact sum_congr rfl fun y _ => by rw [ee, ← Me x (e y), ee]
  set w : V → ℝ := fun x => u x - u (e x) with hw
  set w' : V → ℝ := fun x => if N x then w x else if N (e x) then -w x else 0 with hw'
  have Q : ∀ (a b : V → ℝ), ∑ x, ∑ y, M x y * a x * b y = ∑ x, a x * ∑ y, M x y * b y := fun a b => sum_congr rfl fun x _ => by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have we : ∀ x, w (e x) = -w x := fun x => by simp only [hw, ee]; ring
  have ex : ∀ (a b : V → ℝ), ∑ x, ∑ y, M x y * (a x - b x) * (a y - b y) = ∑ x, ∑ y, M x y * a x * a y - ∑ x, ∑ y, M x y * b x * a y - ∑ x, ∑ y, M x y * a x * b y + ∑ x, ∑ y, M x y * b x * b y := fun a b => by
    simp only [mul_sub, sub_mul, sum_sub_distrib]; ring
  -- comparison of the two extensions
  have le : ∑ x, ∑ y, M x y * w' x * w' y ≤ ∑ x, ∑ y, M x y * w x * w y := by
    have cr : ∀ x y, N x → N (e y) → 0 ≤ M x y * w x * w y := fun x y hx hy => by
      by_cases h : x = e y
      · subst h
        have k := neg _ hx
        rw [ee] at k
        rw [we]; nlinarith [mul_self_nonneg (w y), mul_nonneg (neg_nonneg.2 k) (mul_self_nonneg (w y))]
      · have := off x (e y) hx hy h
        rw [ee] at this; rw [this]; simp
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hx : N x
    · by_cases hy : N y
      · simp only [hw', ite_eq_left hx, ite_eq_left hy]; exact le_rfl
      · by_cases hy' : N (e y)
        · simp only [hw', ite_eq_left hx, ite_eq_right hy, ite_eq_left hy']
          have := cr x y hx hy'; nlinarith
        · have : w y = 0 := by simp only [hw, fix y hy hy', sub_self]
          simp only [hw', ite_eq_right hy, ite_eq_right hy', this]; simp
    · by_cases hx' : N (e x)
      · by_cases hy : N y
        · simp only [hw', ite_eq_right hx, ite_eq_left hx', ite_eq_left hy]
          have := cr y x hy hx'
          rw [sM y x] at this; nlinarith
        · by_cases hy' : N (e y)
          · simp only [hw', ite_eq_right hx, ite_eq_left hx', ite_eq_right hy, ite_eq_left hy']
            exact le_of_eq (by ring)
          · have : w y = 0 := by simp only [hw, fix y hy hy', sub_self]
            simp only [hw', ite_eq_right hy, ite_eq_right hy', this]; simp
      · have : w x = 0 := by simp only [hw, fix x hx hx', sub_self]
        simp only [hw', ite_eq_right hx, ite_eq_right hx', this]; simp
  have Ms : ∀ x, ∑ y, M x y * (u y + u (e y)) = c x + c (e x) := fun x => by simp only [mul_add, sum_add_distrib, Mu, Mv]
  have Mw : ∀ x, ∑ y, M x y * w y = c x - c (e x) := fun x => by simp only [hw, mul_sub, sum_sub_distrib, Mu, Mv]
  have pt : ∀ x, w' x * (c x + c (e x)) = w x * (c x - c (e x)) := fun x => by
    by_cases hx : N x
    · have : c (e x) = 0 := hc _ (by rwa [ee])
      simp only [hw', ite_eq_left hx, this]; ring
    · by_cases hx' : N (e x)
      · simp only [hw', ite_eq_right hx, ite_eq_left hx', hc x hx']; ring
      · have : w x = 0 := by simp only [hw, fix x hx hx', sub_self]
        simp only [hw', ite_eq_right hx, ite_eq_right hx', this]; ring
  have key := psd fun x => (u x + u (e x)) - w' x
  have e1 : ∑ x, ∑ y, M x y * ((u x + u (e x)) - w' x) * ((u y + u (e y)) - w' y)
      = ∑ x, (u x + u (e x)) * (c x + c (e x)) - 2 * ∑ x, w x * (c x - c (e x)) + ∑ x, ∑ y, M x y * w' x * w' y := by
    have s1 : ∑ x, ∑ y, M x y * (u x + u (e x)) * (u y + u (e y)) = ∑ x, (u x + u (e x)) * (c x + c (e x)) := by rw [Q]; simp only [Ms]
    have s2 : ∑ x, ∑ y, M x y * w' x * (u y + u (e y)) = ∑ x, w x * (c x - c (e x)) := by rw [Q]; simp only [Ms, pt]
    have s3 : ∑ x, ∑ y, M x y * (u x + u (e x)) * w' y = ∑ x, w x * (c x - c (e x)) := by
      rw [← s2, sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sM]; ring
    rw [ex (fun x => u x + u (e x)) w']
    linarith
  have e2 : ∑ x, ∑ y, M x y * w x * w y = ∑ x, w x * (c x - c (e x)) := by rw [Q]; simp only [Mw]
  rw [e2] at le
  rw [e1] at key
  have sh : ∀ a : V → ℝ, ∑ x, a (e x) = ∑ x, a x := fun a => Equiv.sum_comp e a
  have t1 := sh fun x => u x * c x
  have t2 := sh fun x => u (e x) * c x
  simp only [ee] at t1 t2
  have e3 : ∑ x, (u x + u (e x)) * (c x + c (e x)) - ∑ x, w x * (c x - c (e x)) = 4 * ∑ x, u (e x) * c x := by
    rw [← sum_sub_distrib]
    have : ∀ x, (u x + u (e x)) * (c x + c (e x)) - w x * (c x - c (e x)) = 2 * (u x * c (e x)) + 2 * (u (e x) * c x) := fun x => by simp only [hw]; ring
    simp only [this]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, t2]; ring
  have : 0 ≤ ∑ x, u (e x) * c x := by linarith
  refine this.trans_eq (sum_congr rfl fun x _ => ?_)
  simp only [hu, sum_mul]
  exact sum_congr rfl fun y _ => by ring

end RealTime.AdsT
