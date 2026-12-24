module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Taylor bounds for `(1 + t)^p (1 + s)^{-q}`

Used for the supersolution `z^{q-1} (1 + |y|²)^{-q}` near the boundary of the half-space.
-/

@[expose] public section

open Real Set

namespace DSTriviality.Exit

lemma bern_neg {a t : ℝ} (a0 : 0 ≤ a) (ht : -1 < t) : 1 - a * t ≤ (1 + t) ^ (-a) := by
  have p : 0 < 1 + t := by linarith
  rw [rpow_def_of_pos p]
  have h1 := add_one_le_exp (log (1 + t) * -a)
  have h2 := log_le_sub_one_of_pos p
  nlinarith [mul_le_mul_of_nonneg_left h2 a0]

/-- The third Taylor polynomial of `(1 + t)^p`, `0 < p < 1`, is an upper bound. -/
lemma pow_up {p t : ℝ} (p0 : 0 < p) (p1 : p < 1) (ht : -1 ≤ t) : (1 + t) ^ p ≤ 1 + p * t - p * (1 - p) / 2 * t ^ 2 + p * (1 - p) * (2 - p) / 6 * t ^ 3 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_rpow p0.ne']
    have : 1 + p * -1 - p * (1 - p) / 2 * (-1) ^ 2 + p * (1 - p) * (2 - p) / 6 * (-1) ^ 3 = (1 - p) * (2 - p) * (3 - p) / 6 := by ring
    rw [this]
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < 2 - p := by linarith
    have h3 : 0 < 3 - p := by linarith
    positivity
  have dpow : ∀ a : ℝ, ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun t : ℝ => (1 + t) ^ a) (a * (1 + t) ^ (a - 1)) t := fun a t ht => by
    have p : (1 + t) ≠ 0 := by have := mem_Ioi.1 ht; linarith
    have := ((hasDerivAt_id t).const_add 1).rpow_const (p := a) (Or.inl p)
    exact this.congr_deriv (by simp)
  set G : ℝ → ℝ := fun t => 1 - (1 - p) * t + (1 - p) * (2 - p) / 2 * t ^ 2 - (1 + t) ^ (p - 1) with hG
  have dG : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt G ((1 - p) * (-1 + (2 - p) * t + (1 + t) ^ (p - 1 - 1))) t := fun t ht => by
    have := (((((hasDerivAt_id t).const_mul (1 - p)).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul ((1 - p) * (2 - p) / 2)))).sub (dpow (p - 1) t ht)
    exact this.congr_deriv (by push_cast; ring)
  have mG : MonotoneOn G (Ioi (-1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun t ht => (dG t ht).continuousAt.continuousWithinAt) (fun t ht => (dG t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ioi] at ht
    rw [(dG t ht).deriv]
    have := bern_neg (a := 2 - p) (by linarith) (mem_Ioi.1 ht)
    rw [show p - 1 - 1 = -(2 - p) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  have G0 : G 0 = 0 := by simp [hG]
  have z : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  set F : ℝ → ℝ := fun t => 1 + p * t - p * (1 - p) / 2 * t ^ 2 + p * (1 - p) * (2 - p) / 6 * t ^ 3 - (1 + t) ^ p with hF
  have dF : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt F (p * G t) t := fun t ht => by
    have := (((((hasDerivAt_id t).const_mul p).const_add 1).sub ((hasDerivAt_pow 2 t).const_mul (p * (1 - p) / 2))).add ((hasDerivAt_pow 3 t).const_mul (p * (1 - p) * (2 - p) / 6))).sub (dpow p t ht)
    exact this.congr_deriv (by simp only [hG]; push_cast; ring)
  have F0 : F 0 = 0 := by simp [hF]
  suffices 0 ≤ F t by simp only [hF] at this; linarith
  rcases le_total 0 t with h | h
  · have m : MonotoneOn F (Icc 0 t) := by
      have s : ∀ x ∈ Icc 0 t, x ∈ Ioi (-1 : ℝ) := fun x hx => mem_Ioi.2 (by linarith [hx.1])
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (dF x (s x hx)).continuousAt.continuousWithinAt) (fun x hx => (dF x (s x (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx := interior_subset hx
      rw [(dF x (s x hx)).deriv]
      exact mul_nonneg p0.le (by have := mG z (s x hx) hx.1; rwa [G0] at this)
    have := m (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    rwa [F0] at this
  · have m : AntitoneOn F (Icc t 0) := by
      have s : ∀ x ∈ Icc t 0, x ∈ Ioi (-1 : ℝ) := fun x hx => mem_Ioi.2 (by linarith [hx.1])
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (dF x (s x hx)).continuousAt.continuousWithinAt) (fun x hx => (dF x (s x (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx := interior_subset hx
      rw [(dF x (s x hx)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos p0.le (by have := mG (s x hx) z hx.2; rwa [G0] at this)
    have := m (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    rwa [F0] at this

lemma inv_up {q s : ℝ} (q1 : 1 < q) (q2 : q < 2) (hs : |s| ≤ 1 / 2) : (1 + s) ^ (-q) ≤ 1 - q * s + q * (q + 1) / 2 * s ^ 2 + 40 * |s| ^ 3 := by
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have p : 0 < 1 + s := by linarith
  set a := 2 - q with ha
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have e : (1 + s) ^ (-q) = (1 + s) ^ a * ((1 + s) ^ 2)⁻¹ := by
    rw [show -q = a - (2 : ℕ) by rw [ha]; push_cast; ring, rpow_sub_natCast p.ne', div_eq_mul_inv]
  have A := pow_up a0 a1 (by linarith : -1 ≤ s)
  set u := |s| with hu
  have u0 : 0 ≤ u := abs_nonneg s
  have su : s ≤ u := le_abs_self s
  have su' : -u ≤ s := neg_abs_le s
  have c3 : |s ^ 3| = u ^ 3 := by rw [abs_pow]
  have c3a := le_abs_self (s ^ 3)
  have c3b := neg_abs_le (s ^ 3)
  rw [c3] at c3a c3b
  have s22 : s ^ 2 = u ^ 2 := (sq_abs s).symm
  have B : ((1 + s) ^ 2)⁻¹ ≤ 1 - 2 * s + 3 * s ^ 2 + 16 * u ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    have : (1 / 4 : ℝ) ≤ (1 + s) ^ 2 := by nlinarith
    have h16 : 4 * u ^ 3 ≤ 16 * u ^ 3 * (1 + s) ^ 2 := by nlinarith [pow_nonneg u0 3]
    have : (1 - 2 * s + 3 * s ^ 2) * (1 + s) ^ 2 = 1 + 4 * s ^ 3 + 3 * s ^ 4 := by ring
    nlinarith [sq_nonneg (s ^ 2)]
  have A0 : 0 ≤ (1 + s) ^ a := rpow_nonneg p.le _
  have B0 : 0 ≤ ((1 + s) ^ 2)⁻¹ := by positivity
  rw [e]
  refine (mul_le_mul A B B0 (A0.trans A)).trans ?_
  set c := a * (1 - a) / 2 with hc
  set b := a * (1 - a) * (2 - a) / 6 with hb
  have a1' : 0 < 1 - a := by linarith
  have a2' : 0 < 2 - a := by linarith
  have c0 : 0 ≤ c := by positivity
  have b0 : 0 ≤ b := by positivity
  have aa : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have c1 : c ≤ 1 / 8 := by rw [hc]; linarith
  have b1 : b ≤ 1 / 12 := by rw [hb]; nlinarith [mul_nonneg a0.le a1'.le]
  have P2 : 1 + a * s - c * s ^ 2 + b * s ^ 3 ≤ 2 := by
    have : u ^ 3 ≤ 1 / 8 := by calc u ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ u0 hs 3
                                _ = _ := by norm_num
    have t1 : a * s ≤ 1 / 2 := by nlinarith
    have t2 : 0 ≤ c * s ^ 2 := by positivity
    have t3 : b * s ^ 3 ≤ b * u ^ 3 := mul_le_mul_of_nonneg_left c3a b0
    have t4 : b * u ^ 3 ≤ 1 / 12 * (1 / 8) := mul_le_mul b1 this (by positivity) (by norm_num)
    linarith
  have q' : q = 2 - a := by rw [ha]; ring
  have ex : (1 + a * s - c * s ^ 2 + b * s ^ 3) * (1 - 2 * s + 3 * s ^ 2 + 16 * u ^ 3)
      = 1 - q * s + q * (q + 1) / 2 * s ^ 2 + ((3 * a + 2 * c + b) * s ^ 3 - (3 * c + 2 * b) * s ^ 4 + 3 * b * (s ^ 2 * s ^ 3)) + 16 * u ^ 3 * (1 + a * s - c * s ^ 2 + b * s ^ 3) := by
    rw [q', hc]; ring
  rw [ex]
  have u30 : 0 ≤ u ^ 3 := by positivity
  have k1 : (3 * a + 2 * c + b) * s ^ 3 ≤ 4 * u ^ 3 := by
    calc _ ≤ (3 * a + 2 * c + b) * u ^ 3 := mul_le_mul_of_nonneg_left c3a (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) u30
  have k2 : 0 ≤ (3 * c + 2 * b) * s ^ 4 := by positivity
  have k3 : 3 * b * (s ^ 2 * s ^ 3) ≤ 1 * u ^ 3 := by
    have : s ^ 2 ≤ 1 / 4 := by rw [s22]; nlinarith
    calc _ = 3 * b * s ^ 2 * s ^ 3 := by ring
      _ ≤ 3 * b * s ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_left c3a (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) u30
  have k4 : 16 * u ^ 3 * (1 + a * s - c * s ^ 2 + b * s ^ 3) ≤ 16 * u ^ 3 * 2 := mul_le_mul_of_nonneg_left P2 (by positivity)
  linarith

section err
variable {γ s1 s2 κ u q p a2 a1 s t : ℝ}

lemma err1 (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 32) (γ0 : 0 ≤ γ) (γ3 : γ ≤ 3) (hs1 : |s1| ≤ 4 * κ) (s20 : 0 ≤ s2) (hs2 : s2 ≤ 4 * κ ^ 2) : γ * (2 * s1 * s2 + s2 ^ 2) ≤ 99 * κ ^ 3 := by
  have h1 : s1 * s2 ≤ 4 * κ * (4 * κ ^ 2) := (mul_le_mul_of_nonneg_right ((le_abs_self s1).trans hs1) s20).trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
  have h2 : s2 ^ 2 ≤ (4 * κ ^ 2) ^ 2 := pow_le_pow_left₀ s20 hs2 2
  have k3 : 0 ≤ κ ^ 3 := by positivity
  have h3 : (4 * κ ^ 2) ^ 2 ≤ κ ^ 3 := by
    have : (4 * κ ^ 2) ^ 2 = 16 * κ * κ ^ 3 := by ring
    rw [this]; exact mul_le_of_le_one_left k3 (by linarith)
  have h4 : 2 * s1 * s2 + s2 ^ 2 ≤ 33 * κ ^ 3 := by linarith
  calc _ ≤ γ * (33 * κ ^ 3) := mul_le_mul_of_nonneg_left h4 γ0
    _ ≤ 3 * (33 * κ ^ 3) := mul_le_mul_of_nonneg_right γ3 (by positivity)
    _ = _ := by ring

lemma err2 (κ0 : 0 ≤ κ) (u0 : 0 ≤ u) (k : κ ^ 2 * u ≤ κ * u ^ 2) (q0 : 0 ≤ q) (q2 : q ≤ 2) (p0 : 0 < p) (p1 : p < 1) (A2 : |a2| ≤ u ^ 2) (sb : |s| ≤ 5 * κ) (ht : |t| ≤ u) (s20 : 0 ≤ s2) (hs2 : s2 ≤ 4 * κ ^ 2) :
    -(q * (a2 * s + p * (t * s2))) ≤ 18 * (κ * u ^ 2) := by
  have h1 : |a2 * s| ≤ u ^ 2 * (5 * κ) := by rw [abs_mul]; exact mul_le_mul A2 sb (abs_nonneg _) (sq_nonneg _)
  have h2 : |p * (t * s2)| ≤ 1 * (u * (4 * κ ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos p0, abs_of_nonneg s20]
    exact mul_le_mul p1.le (mul_le_mul ht hs2 s20 u0) (by positivity) zero_le_one
  have h3 : -(a2 * s + p * (t * s2)) ≤ 9 * (κ * u ^ 2) := by
    have := neg_abs_le (a2 * s); have := neg_abs_le (p * (t * s2)); linarith
  calc _ = q * -(a2 * s + p * (t * s2)) := by ring
    _ ≤ q * (9 * (κ * u ^ 2)) := mul_le_mul_of_nonneg_left h3 q0
    _ ≤ 2 * (9 * (κ * u ^ 2)) := mul_le_mul_of_nonneg_right q2 (by positivity)
    _ = _ := by ring

lemma err3 (u0 : 0 ≤ u) (γ0 : 0 ≤ γ) (γ3 : γ ≤ 3) (A1 : |a1| ≤ 2 * u) (sb : |s| ≤ 5 * κ) : a1 * γ * s ^ 2 ≤ 150 * (κ ^ 2 * u) := by
  have s2' : s ^ 2 ≤ (5 * κ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) sb 2
  calc a1 * γ * s ^ 2 ≤ 2 * u * 3 * (5 * κ) ^ 2 := by
        refine mul_le_mul ?_ s2' (sq_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_right ((le_abs_self a1).trans A1) γ0).trans (mul_le_mul_of_nonneg_left γ3 (by positivity))
    _ = _ := by ring

lemma err4 (κ0 : 0 ≤ κ) (u1 : u ≤ 1) (A1 : |a1| ≤ 2 * u) (sb : |s| ≤ 5 * κ) : 40 * |s| ^ 3 * (1 + a1) ≤ 15000 * κ ^ 3 := by
  have h1 : |s| ^ 3 ≤ (5 * κ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) sb 3
  have h2 : 1 + a1 ≤ 3 := by have := le_abs_self a1; linarith
  calc _ ≤ 40 * |s| ^ 3 * 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 40 * (5 * κ) ^ 3 * 3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
    _ = _ := by ring

lemma err_sum {α β : ℝ} (κ0 : 0 ≤ κ) (κu : κ ≤ u) (u1 : u ≤ 1) (κ1 : κ ≤ 1 / 32) (p0 : 0 < p) (p1 : p < 1) (hq : q = p + 1) (α0 : 0 ≤ α) (α1 : α ≤ 1 / 8) (β0 : 0 ≤ β) (β1 : β ≤ 1 / 12) (γ0 : 0 ≤ γ) (γ3 : γ ≤ 3)
    (ht : |t| ≤ u) (hs1 : |s1| ≤ 4 * κ) (s20 : 0 ≤ s2) (hs2 : s2 ≤ 4 * κ ^ 2) (sb : |s1 + s2| ≤ 5 * κ) :
    (1 + p * t - α * t ^ 2 + β * t ^ 3) * (1 - q * (s1 + s2) + γ * (s1 + s2) ^ 2 + 40 * |s1 + s2| ^ 3)
      ≤ 1 + p * t - α * t ^ 2 + β * t ^ 3 - q * s1 - q * s2 + γ * s1 ^ 2 - p * q * (t * s1) + 16000 * κ * u ^ 2 := by
  have u0 : 0 ≤ u := κ0.trans κu
  obtain ⟨ta, tb⟩ := abs_le.1 (ht.trans u1)
  have t2 : t ^ 2 ≤ u ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have A2 : |-α * t ^ 2 + β * t ^ 3| ≤ u ^ 2 := by
    have : -α * t ^ 2 + β * t ^ 3 = t ^ 2 * (-α + β * t) := by ring
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg t)]
    have : |-α + β * t| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ u ^ 2 * 1 := mul_le_mul t2 this (abs_nonneg _) (sq_nonneg _)
      _ = _ := mul_one _
  have A1 : |p * t + (-α * t ^ 2 + β * t ^ 3)| ≤ 2 * u := by
    calc _ ≤ |p * t| + |-α * t ^ 2 + β * t ^ 3| := abs_add_le _ _
      _ ≤ 1 * u + u ^ 2 := by rw [abs_mul, abs_of_pos p0]; exact add_le_add (mul_le_mul p1.le ht (abs_nonneg _) zero_le_one) A2
      _ ≤ _ := by nlinarith
  have κ3 : κ ^ 3 ≤ κ * u ^ 2 := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ κ0 κu 2) κ0
  have κ2u : κ ^ 2 * u ≤ κ * u ^ 2 := by
    have := mul_le_mul_of_nonneg_left κu (mul_nonneg κ0 u0); linarith
  have e1 := err1 κ0 κ1 γ0 γ3 hs1 s20 hs2
  have e2 := err2 (q := q) κ0 u0 κ2u (by linarith) (by linarith) p0 p1 A2 sb ht s20 hs2
  have e3 := err3 (γ := γ) u0 γ0 γ3 A1 sb
  have e4 := err4 κ0 u1 A1 sb
  have n : 0 ≤ κ * u ^ 2 := by positivity
  have ex : (1 + p * t - α * t ^ 2 + β * t ^ 3) * (1 - q * (s1 + s2) + γ * (s1 + s2) ^ 2 + 40 * |s1 + s2| ^ 3)
      = 1 + p * t - α * t ^ 2 + β * t ^ 3 - q * s1 - q * s2 + γ * s1 ^ 2 - p * q * (t * s1) + (γ * (2 * s1 * s2 + s2 ^ 2) + -(q * ((-α * t ^ 2 + β * t ^ 3) * (s1 + s2) + p * (t * s2)))
        + (p * t + (-α * t ^ 2 + β * t ^ 3)) * γ * (s1 + s2) ^ 2 + 40 * |s1 + s2| ^ 3 * (1 + (p * t + (-α * t ^ 2 + β * t ^ 3)))) := by
    ring
  rw [ex]
  have := add_le_add (add_le_add (add_le_add e1 e2) e3) e4
  have : 99 * κ ^ 3 + 18 * (κ * u ^ 2) + 150 * (κ ^ 2 * u) + 15000 * κ ^ 3 ≤ 16000 * κ * u ^ 2 := by linarith
  linarith

end err

/-- The product, to second order, with an error `κ u²`. -/
lemma pq_up {p q t s1 s2 u κ : ℝ} (hq : q = p + 1) (p0 : 0 < p) (p1 : p < 1) (ht : |t| ≤ u) (u1 : u ≤ 1) (hs1 : |s1| ≤ 4 * κ) (s20 : 0 ≤ s2) (hs2 : s2 ≤ 4 * κ ^ 2) (κ0 : 0 ≤ κ) (κu : κ ≤ u) (κ1 : κ ≤ 1 / 32) :
    (1 + t) ^ p * (1 + (s1 + s2)) ^ (-q) ≤ 1 + p * t - p * (1 - p) / 2 * t ^ 2 + p * (1 - p) * (2 - p) / 6 * t ^ 3 - q * s1 - q * s2 + q * (q + 1) / 2 * s1 ^ 2 - p * q * (t * s1) + 16000 * κ * u ^ 2 := by
  obtain ⟨ta, tb⟩ := abs_le.1 (ht.trans u1)
  have sb : |s1 + s2| ≤ 5 * κ := by
    calc _ ≤ |s1| + |s2| := abs_add_le _ _
      _ ≤ 4 * κ + 4 * κ ^ 2 := by rw [abs_of_nonneg s20]; linarith
      _ ≤ _ := by nlinarith
  have A := pow_up p0 p1 ta
  have B := inv_up (q := q) (by linarith) (by linarith) (by linarith : |s1 + s2| ≤ 1 / 2)
  obtain ⟨sa, sb'⟩ := abs_le.1 (by linarith : |s1 + s2| ≤ 1 / 2)
  have A0 : 0 ≤ (1 + t) ^ p := rpow_nonneg (by linarith) _
  have B0 : 0 ≤ (1 + (s1 + s2)) ^ (-q) := rpow_nonneg (by linarith) _
  refine (mul_le_mul A B B0 (A0.trans A)).trans ?_
  have p1' : 0 < 1 - p := by linarith
  have p2' : 0 < 2 - p := by linarith
  have pp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have pn : 0 ≤ p * (1 - p) := by positivity
  exact err_sum κ0 κu u1 κ1 p0 p1 hq (by positivity) (by linarith) (by positivity) (by nlinarith) (by rw [hq]; positivity) (by rw [hq]; nlinarith) ht hs1 s20 hs2 sb

end DSTriviality.Exit
