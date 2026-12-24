module

public import Mathlib

/-!
# Taylor expansions with unit steps

`pw n q t = (t² + n)^(-q)` and its first four derivatives.  `pw_step`: the third-order expansion with a step of size at most one, with an error of the order of the fourth derivative.
-/

@[expose] public section

open Filter Topology

namespace Light

/-- A function with derivative at most `M` that vanishes at `0`. -/
lemma lip {g g' : ℝ → ℝ} {M : ℝ} (h : ∀ s, |s| ≤ 1 → HasDerivAt g (g' s) s) (hM : ∀ s, |s| ≤ 1 → |g' s| ≤ M) (h0 : g 0 = 0) {s : ℝ} (hs : |s| ≤ 1) : |g s| ≤ M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  have := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := M) (x := 0) (y := s) (fun x hx => (h x (abs_le.2 hx)).hasDerivWithinAt)
    (fun x hx => hM x (abs_le.2 hx)) (by constructor <;> norm_num) (abs_le.1 hs)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans (mul_le_of_le_one_right M0 hs)

/-- Taylor's formula to third order. -/
lemma tay {f f1 f2 f3 f4 : ℝ → ℝ} {M : ℝ} (h0 : ∀ s, |s| ≤ 1 → HasDerivAt f (f1 s) s) (h1 : ∀ s, |s| ≤ 1 → HasDerivAt f1 (f2 s) s) (h2 : ∀ s, |s| ≤ 1 → HasDerivAt f2 (f3 s) s) (h3 : ∀ s, |s| ≤ 1 → HasDerivAt f3 (f4 s) s)
    (hM : ∀ s, |s| ≤ 1 → |f4 s| ≤ M) {s : ℝ} (hs : |s| ≤ 1) : |f s - (f 0 + s * f1 0 + s ^ 2 / 2 * f2 0 + s ^ 3 / 6 * f3 0)| ≤ M := by
  have i := fun s : ℝ => hasDerivAt_id' s
  have e3 : ∀ s, |s| ≤ 1 → |f3 s - f3 0| ≤ M := fun s hs => lip (g := fun s => f3 s - f3 0) (fun s k => (h3 s k).sub_const _) hM (by simp) hs
  have e2 : ∀ s, |s| ≤ 1 → |f2 s - f2 0 - s * f3 0| ≤ M := fun s hs => lip (g := fun s => f2 s - f2 0 - s * f3 0) (g' := fun s => f3 s - f3 0)
    (fun s k => (((h2 s k).sub_const _).sub ((i s).mul_const (f3 0))).congr_deriv (by ring)) e3 (by simp) hs
  have e1 : ∀ s, |s| ≤ 1 → |f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * f3 0| ≤ M := fun s hs => lip (g := fun s => f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * f3 0) (g' := fun s => f2 s - f2 0 - s * f3 0)
    (fun s k => ((((h1 s k).sub_const _).sub ((i s).mul_const (f2 0))).sub ((((i s).pow 2).div_const 2).mul_const (f3 0))).congr_deriv (by push_cast; ring)) e2 (by simp) hs
  have := lip (g := fun s => f s - (f 0 + s * f1 0 + s ^ 2 / 2 * f2 0 + s ^ 3 / 6 * f3 0)) (g' := fun s => f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * f3 0)
    (fun s k => ((h0 s k).sub (((((i s).mul_const (f1 0)).const_add (f 0)).add ((((i s).pow 2).div_const 2).mul_const (f2 0))).add ((((i s).pow 3).div_const 6).mul_const (f3 0)))).congr_deriv (by push_cast; ring)) e1 (by simp) hs
  exact this

/-- `(t² + n)^(-q)`. -/
noncomputable def pw (n q t : ℝ) : ℝ := (t ^ 2 + n) ^ (-q)

lemma pw_der {n : ℝ} (hn : 0 < n) (q t : ℝ) : HasDerivAt (pw n q) (-(2 * q) * (t * pw n (q + 1) t)) t := by
  have p : 0 < t ^ 2 + n := by positivity
  have := (((hasDerivAt_id' t).pow 2).add_const n).rpow_const (p := -q) (Or.inl p.ne')
  refine this.congr_deriv ?_
  unfold pw
  rw [show -(q + 1) = -q - 1 by ring]; simp only [Pi.pow_apply]; push_cast; ring

lemma pw_pos {n : ℝ} (hn : 0 < n) (q t : ℝ) : 0 < pw n q t := Real.rpow_pos_of_pos (by positivity) _

/-- One power less. -/
lemma pw_mul {n : ℝ} (hn : 0 < n) (q t : ℝ) : (t ^ 2 + n) * pw n (q + 1) t = pw n q t := by
  have p : 0 < t ^ 2 + n := by positivity
  unfold pw
  rw [show -q = 1 + -(q + 1) by ring, Real.rpow_add p, Real.rpow_one]

lemma pw_t2 {n : ℝ} (hn : 0 < n) (q t : ℝ) : t ^ 2 * pw n (q + 1) t ≤ pw n q t := by
  rw [← pw_mul hn q t]; have := pw_pos hn (q + 1) t; nlinarith

/-- The derivatives. -/
noncomputable def p1 (n q t : ℝ) : ℝ := -(2 * q) * (t * pw n (q + 1) t)
noncomputable def p2 (n q t : ℝ) : ℝ := -(2 * q) * pw n (q + 1) t + 4 * q * (q + 1) * (t ^ 2 * pw n (q + 2) t)
noncomputable def p3 (n q t : ℝ) : ℝ := 12 * q * (q + 1) * (t * pw n (q + 2) t) - 8 * q * (q + 1) * (q + 2) * (t ^ 3 * pw n (q + 3) t)
noncomputable def p4 (n q t : ℝ) : ℝ := 12 * q * (q + 1) * pw n (q + 2) t - 48 * q * (q + 1) * (q + 2) * (t ^ 2 * pw n (q + 3) t) + 16 * q * (q + 1) * (q + 2) * (q + 3) * (t ^ 4 * pw n (q + 4) t)

lemma d1 {n : ℝ} (hn : 0 < n) (q t : ℝ) : HasDerivAt (p1 n q) (p2 n q t) t := by
  have := ((hasDerivAt_id' t).mul (pw_der hn (q + 1) t)).const_mul (-(2 * q))
  refine this.congr_deriv ?_
  unfold p2; rw [show q + 1 + 1 = q + 2 by ring]; ring

lemma d2 {n : ℝ} (hn : 0 < n) (q t : ℝ) : HasDerivAt (p2 n q) (p3 n q t) t := by
  have := ((pw_der hn (q + 1) t).const_mul (-(2 * q))).add ((((hasDerivAt_id' t).pow 2).mul (pw_der hn (q + 2) t)).const_mul (4 * q * (q + 1)))
  refine this.congr_deriv ?_
  unfold p3; rw [show q + 1 + 1 = q + 2 by ring, show q + 2 + 1 = q + 3 by ring]; simp only [Pi.pow_apply]; push_cast; ring

lemma d3 {n : ℝ} (hn : 0 < n) (q t : ℝ) : HasDerivAt (p3 n q) (p4 n q t) t := by
  have := (((hasDerivAt_id' t).mul (pw_der hn (q + 2) t)).const_mul (12 * q * (q + 1))).sub ((((hasDerivAt_id' t).pow 3).mul (pw_der hn (q + 3) t)).const_mul (8 * q * (q + 1) * (q + 2)))
  refine this.congr_deriv ?_
  unfold p4; rw [show q + 2 + 1 = q + 3 by ring, show q + 3 + 1 = q + 4 by ring]; simp only [Pi.pow_apply]; push_cast; ring

/-- The constant in the bounds. -/
def cq (q : ℝ) : ℝ := 100 * (q + 3) ^ 4

lemma cq_pos {q : ℝ} (hq : 0 < q) : 0 < cq q := by unfold cq; positivity

lemma cq_ge {q : ℝ} (hq : 0 < q) : 2 * q ≤ cq q ∧ 2 * q + 4 * q * (q + 1) ≤ cq q ∧ 12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2) ≤ cq q ∧
    12 * q * (q + 1) + 48 * q * (q + 1) * (q + 2) + 16 * q * (q + 1) * (q + 2) * (q + 3) ≤ cq q := by
  unfold cq
  have h2 := pow_pos hq 2; have h3 := pow_pos hq 3; have h4 := pow_pos hq 4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma pw_t4 {n : ℝ} (hn : 0 < n) (q t : ℝ) : t ^ 4 * pw n (q + 2) t ≤ pw n q t := by
  have a := pw_t2 hn q t
  have b := mul_le_mul_of_nonneg_left (pw_t2 hn (q + 1) t) (sq_nonneg t)
  rw [show q + 1 + 1 = q + 2 by ring] at b
  calc _ = t ^ 2 * (t ^ 2 * pw n (q + 2) t) := by ring
    _ ≤ _ := b.trans a

lemma p2_bd {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (t : ℝ) : |p2 n q t| ≤ cq q * pw n (q + 1) t := by
  have h := pw_t2 hn (q + 1) t
  rw [show q + 1 + 1 = q + 2 by ring] at h
  have p := pw_pos hn (q + 1) t
  have p' := pw_pos hn (q + 2) t
  have c := (cq_ge hq).2.1
  have k : 0 ≤ t ^ 2 * pw n (q + 2) t := by positivity
  unfold p2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * q), abs_of_pos p, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 * q * pw n (q + 1) t + 4 * q * (q + 1) * pw n (q + 1) t := by gcongr
    _ = (2 * q + 4 * q * (q + 1)) * pw n (q + 1) t := by ring
    _ ≤ _ := by gcongr

lemma p4_bd {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (t : ℝ) : |p4 n q t| ≤ cq q * pw n (q + 2) t := by
  have h := pw_t2 hn (q + 2) t
  have h' := pw_t4 hn (q + 2) t
  rw [show q + 2 + 1 = q + 3 by ring] at h
  rw [show q + 2 + 2 = q + 4 by ring] at h'
  have p := pw_pos hn (q + 2) t
  have p' := pw_pos hn (q + 3) t
  have p'' := pw_pos hn (q + 4) t
  have c := (cq_ge hq).2.2.2
  unfold p4
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc _ ≤ 12 * q * (q + 1) * pw n (q + 2) t + 48 * q * (q + 1) * (q + 2) * pw n (q + 2) t + 16 * q * (q + 1) * (q + 2) * (q + 3) * pw n (q + 2) t := by gcongr
    _ = (12 * q * (q + 1) + 48 * q * (q + 1) * (q + 2) + 16 * q * (q + 1) * (q + 2) * (q + 3)) * pw n (q + 2) t := by ring
    _ ≤ _ := by gcongr

/-- Near a point the function changes by a bounded factor. -/
lemma pw_near {n q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) : pw n q (t + s) ≤ 2 ^ q * pw n q t := by
  have p : 0 < t ^ 2 + n := by positivity
  have h : (t ^ 2 + n) / 2 ≤ (t + s) ^ 2 + n := by
    have := abs_le.1 hs
    nlinarith [sq_nonneg (t + 2 * s), mul_self_nonneg s]
  unfold pw
  calc _ ≤ ((t ^ 2 + n) / 2) ^ (-q) := Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
    _ = _ := by rw [Real.div_rpow p.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]

/-- **The expansion with a step `s`, `|s| ≤ 1`.** -/
lemma pw_step {n q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |pw n q (t + s) - (pw n q t + s * p1 n q t + s ^ 2 / 2 * p2 n q t + s ^ 3 / 6 * p3 n q t)| ≤ cq q * 2 ^ (q + 2) * pw n (q + 2) t := by
  have n0 : 0 < n := by linarith
  have := tay (f := fun s => pw n q (t + s)) (f1 := fun s => p1 n q (t + s)) (f2 := fun s => p2 n q (t + s)) (f3 := fun s => p3 n q (t + s)) (f4 := fun s => p4 n q (t + s)) (M := cq q * 2 ^ (q + 2) * pw n (q + 2) t)
    (fun s _ => (pw_der n0 q (t + s)).comp_const_add t s) (fun s _ => (d1 n0 q (t + s)).comp_const_add t s) (fun s _ => (d2 n0 q (t + s)).comp_const_add t s) (fun s _ => (d3 n0 q (t + s)).comp_const_add t s)
    (fun s hs => (p4_bd n0 hq _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (pw_near hn (by linarith) t hs) (cq_pos hq).le)) hs
  simpa only [add_zero] using this

end Light
