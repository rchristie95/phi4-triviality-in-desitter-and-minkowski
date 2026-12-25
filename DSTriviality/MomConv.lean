module

public import DSTriviality.WalkTree
public import DSTriviality.WalkPerturb

/-!
# Sums against a character on a finite commutative group

`c` is the real part of a character, given by `c(u + z) + c(u - z) = 2 c(u) c(z)`.  `Tr c f = ∑ f c` turns the convolution with an even function into a product (`Tr_cv`).
`mom_err`: from an upper bound `W ≤ L` and a lower bound `L - W ≤ E`, where `L` is a multiple of `g * g` and `E` consists of the one-bubble terms, a bound for `Tr c W / (Tr c g)² - Tr 1 W / (Tr 1 g)²`.
The leading term `L` drops out, because its quotient does not depend on `c`.
-/

@[expose] public section

open Finset

namespace DSTriviality.Mom

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The convolution. -/
def cv (f h : A → ℝ) (y : A) : ℝ := ∑ u, f u * h (y - u)

/-- The sum against `c`. -/
def Tr (c f : A → ℝ) : ℝ := ∑ y, f y * c y

/-- The real part of a character. -/
structure Ch (c : A → ℝ) : Prop where
  one : c 0 = 1
  le : ∀ x, c x ≤ 1
  add : ∀ u z, c (u + z) + c (u - z) = 2 * c u * c z

lemma ch_one : Ch (fun _ : A => (1 : ℝ)) := ⟨rfl, fun _ => le_rfl, fun _ _ => by norm_num⟩

lemma cv_nonneg {f h : A → ℝ} (f0 : ∀ x, 0 ≤ f x) (h0 : ∀ x, 0 ≤ h x) (y : A) : 0 ≤ cv f h y := sum_nonneg fun _ _ => mul_nonneg (f0 _) (h0 _)

lemma cv_even {f h : A → ℝ} (fe : ∀ x, f (-x) = f x) (he : ∀ x, h (-x) = h x) (y : A) : cv f h (-y) = cv f h y := by
  unfold cv
  rw [← Equiv.sum_comp (Equiv.neg A)]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.neg_apply]
  rw [fe, ← he, neg_sub, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]

lemma Tr_cv {c : A → ℝ} (hc : Ch c) (f : A → ℝ) {h : A → ℝ} (he : ∀ x, h (-x) = h x) : Tr c (cv f h) = Tr c f * Tr c h := by
  have k : ∀ u, ∑ z, h z * c (u + z) = c u * Tr c h := fun u => by
    have e : ∑ z, h z * c (u + z) = ∑ z, h z * c (u - z) := by
      rw [← Equiv.sum_comp (Equiv.neg A)]
      exact sum_congr rfl fun z _ => by simp only [Equiv.neg_apply]; rw [he, ← sub_eq_add_neg]
    have s : ∑ z, h z * c (u + z) + ∑ z, h z * c (u - z) = 2 * (c u * Tr c h) := by
      unfold Tr
      rw [← sum_add_distrib, mul_sum, mul_sum]
      exact sum_congr rfl fun z _ => by rw [← mul_add, hc.add]; ring
    linarith
  unfold cv
  calc Tr c (fun y => ∑ u, f u * h (y - u)) = ∑ u, f u * ∑ y, h (y - u) * c y := by
        unfold Tr; simp only [sum_mul, mul_sum]
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ u, f u * (c u * Tr c h) := by
        refine sum_congr rfl fun u _ => ?_
        rw [← k, ← Equiv.sum_comp (Equiv.addLeft u)]
        congr 1
        exact sum_congr rfl fun z _ => by simp
    _ = _ := by unfold Tr; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring

lemma Tr_mul (c f : A → ℝ) (r : ℝ) : Tr c (fun y => r * f y) = r * Tr c f := by unfold Tr; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma Tr_add (c f h : A → ℝ) : Tr c (fun y => f y + h y) = Tr c f + Tr c h := by unfold Tr; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
lemma Tr_sub (c f h : A → ℝ) : Tr c (fun y => f y - h y) = Tr c f - Tr c h := by unfold Tr; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- The difference to the sum over all sites increases with the function. -/
lemma Tr_gap {c : A → ℝ} (hc : Ch c) {f h : A → ℝ} (fh : ∀ x, f x ≤ h x) : Tr (fun _ => 1) f - Tr c f ≤ Tr (fun _ => 1) h - Tr c h := by
  unfold Tr
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_right (fh x) (sub_nonneg.2 (hc.le x))
  linarith

/-- The data: the two-point function `g`, the couplings `a`, and minus the four-point function with two ends summed against `a`. -/
structure Dat (lam : ℝ) (g a W : A → ℝ) : Prop where
  l0 : 0 ≤ lam
  g0 : ∀ x, 0 ≤ g x
  ge : ∀ x, g (-x) = g x
  a0 : ∀ x, 0 ≤ a x
  ae : ∀ x, a (-x) = a x
  W0 : ∀ x, 0 ≤ W x
  up : ∀ x, W x ≤ 6 * lam * cv g (cv a g) 0 * cv g g x
  low : ∀ x, 6 * lam * cv g (cv a g) 0 * cv g g x - W x ≤ 18 * lam ^ 2 * (cv g (cv a g) 0 * (∑ y, g y ^ 2) * cv g g x + 2 * cv g (cv (fun y => g y ^ 2 * cv g (cv a g) y) g) x)

variable {lam : ℝ} {g a W : A → ℝ}

/-- `∑ a(v - u) g(u) g(x - v) ≤ (∑ a) ∑ g²`. -/
lemma Dat.beta (D : Dat lam g a W) (x : A) : cv g (cv a g) x ≤ (∑ y, a y) * ∑ y, g y ^ 2 := by
  have k : ∀ z, ∑ u, g u * g (x - u - z) ≤ ∑ y, g y ^ 2 := fun z => by
    have e : ∑ u, g (x - u - z) ^ 2 = ∑ y, g y ^ 2 := by
      rw [← Equiv.sum_comp (Equiv.subLeft (x - z)) fun y => g y ^ 2]
      exact sum_congr rfl fun u _ => by simp only [Equiv.subLeft_apply]; congr 2; abel
    have : ∑ u, g u * g (x - u - z) ≤ ∑ u, (g u ^ 2 + g (x - u - z) ^ 2) / 2 := sum_le_sum fun u _ => by nlinarith [sq_nonneg (g u - g (x - u - z))]
    refine this.trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, e]; ring
  unfold cv
  calc ∑ u, g u * ∑ z, a z * g (x - u - z) = ∑ z, a z * ∑ u, g u * g (x - u - z) := by
        simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, a z * ∑ y, g y ^ 2 := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (k z) (D.a0 z)
    _ = _ := by rw [sum_mul]

/-- **The four-point term at two momenta.**  `X`, `Y` are the sums of `g` against `1` and `c`. -/
theorem Dat.err (D : Dat lam g a W) {c : A → ℝ} (hc : Ch c) {X Y B m : ℝ} (hX : Tr (fun _ => 1) g = X) (hY : Tr c g = Y) (Y0 : 0 < Y) (YX : Y ≤ X) (hB : ∑ y, g y ^ 2 ≤ B) (m0 : ∀ x, g x * (1 - c x) ≤ m) :
    Tr c W / Y ^ 2 - Tr (fun _ => 1) W / X ^ 2 ≤ 18 * lam ^ 2 * (∑ y, a y) * (3 * B ^ 2 * ((X / Y) ^ 2 - 1) + 2 * B * m * X) := by
  have X0 : 0 < X := Y0.trans_le YX
  set α := ∑ y, a y with hα
  have α0 : 0 ≤ α := sum_nonneg fun y _ => D.a0 y
  set b := ∑ y, g y ^ 2 with hb
  have b0 : 0 ≤ b := sum_nonneg fun y _ => sq_nonneg _
  have B0 : 0 ≤ B := b0.trans hB
  set H := cv g (cv a g) with hH
  have H0 : ∀ x, 0 ≤ H x := cv_nonneg D.g0 (cv_nonneg D.a0 D.g0)
  have H1 : ∀ x, H x ≤ α * B := fun x => (D.beta x).trans (mul_le_mul_of_nonneg_left hB α0)
  have He : ∀ x, H (-x) = H x := cv_even D.ge (cv_even D.ae D.ge)
  set q : A → ℝ := fun y => g y ^ 2 * H y with hq
  have q0 : ∀ x, 0 ≤ q x := fun x => mul_nonneg (sq_nonneg _) (H0 x)
  have qe : ∀ x, q (-x) = q x := fun x => by simp only [hq, D.ge, He]
  set L : A → ℝ := fun x => 6 * lam * H 0 * cv g g x with hL
  set E : A → ℝ := fun x => 18 * lam ^ 2 * (H 0 * b * cv g g x + 2 * cv g (cv q g) x) with hE
  have TL : ∀ {c : A → ℝ}, Ch c → Tr c L = 6 * lam * H 0 * Tr c g ^ 2 := fun {c} hc => by rw [hL, Tr_mul, Tr_cv hc _ D.ge]; ring
  have TE : ∀ {c : A → ℝ}, Ch c → Tr c E = 18 * lam ^ 2 * (H 0 * b * Tr c g ^ 2 + 2 * (Tr c g ^ 2 * Tr c q)) := fun {c} hc => by
    rw [hE, Tr_mul, Tr_add, Tr_mul, Tr_mul, Tr_cv hc _ D.ge, Tr_cv hc _ (cv_even qe D.ge), Tr_cv hc _ D.ge]; ring
  -- the defect
  set e : A → ℝ := fun x => L x - W x with he
  have e0 : 0 ≤ Tr (fun _ => 1) e := sum_nonneg fun x _ => mul_nonneg (sub_nonneg.2 (D.up x)) zero_le_one
  have s1 := Tr_gap hc (f := e) (h := E) D.low
  have s0 : 0 ≤ Tr (fun _ => 1) e - Tr c e := by
    have := Tr_gap hc (f := fun _ => 0) (h := e) fun x => sub_nonneg.2 (D.up x)
    simpa [Tr] using this
  rw [TE hc, TE ch_one, hX, hY] at s1
  have w1 : Tr c W = 6 * lam * H 0 * Y ^ 2 - Tr c e := by rw [he, Tr_sub, TL hc, hY]; ring
  have w0 : Tr (fun _ => 1) W = 6 * lam * H 0 * X ^ 2 - Tr (fun _ => 1) e := by rw [he, Tr_sub, TL ch_one, hX]; ring
  set s := Tr (fun _ => 1) e - Tr c e with hs
  have Q0 : 0 ≤ Tr (fun _ => 1) q := sum_nonneg fun x _ => mul_nonneg (q0 x) zero_le_one
  have Q1 : Tr (fun _ => 1) q ≤ α * B * B := by
    calc _ ≤ ∑ y, g y ^ 2 * (α * B) := sum_le_sum fun y _ => by rw [mul_one]; exact mul_le_mul_of_nonneg_left (H1 y) (sq_nonneg _)
      _ = α * B * b := by rw [← sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  have Q2 : Tr (fun _ => 1) q - Tr c q ≤ α * B * (m * X) := by
    unfold Tr
    rw [← sum_sub_distrib, ← hX]
    unfold Tr
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have a1 : 0 ≤ g y * (1 - c y) := mul_nonneg (D.g0 y) (sub_nonneg.2 (hc.le y))
    calc q y * 1 - q y * c y = H y * (g y * (g y * (1 - c y))) := by simp only [hq]; ring
      _ ≤ α * B * (g y * (g y * (1 - c y))) := mul_le_mul_of_nonneg_right (H1 y) (mul_nonneg (D.g0 y) a1)
      _ ≤ α * B * (g y * m) := by gcongr; exacts [D.g0 y, m0 y]
      _ = _ := by ring
  have r1 : 1 ≤ (X / Y) ^ 2 := one_le_pow₀ ((one_le_div Y0).2 YX)
  have ident : Tr c W / Y ^ 2 - Tr (fun _ => 1) W / X ^ 2 = s / Y ^ 2 - Tr (fun _ => 1) e * (1 / Y ^ 2 - 1 / X ^ 2) := by
    rw [w1, w0, hs]; field_simp; ring
  have r2 : 0 ≤ 1 / Y ^ 2 - 1 / X ^ 2 := sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ Y0.le YX 2))
  have a1 := mul_nonneg e0 r2
  have a2 : s / Y ^ 2 ≤ (18 * lam ^ 2 * (H 0 * b * X ^ 2 + 2 * (X ^ 2 * Tr (fun _ => 1) q)) - 18 * lam ^ 2 * (H 0 * b * Y ^ 2 + 2 * (Y ^ 2 * Tr c q))) / Y ^ 2 := div_le_div_of_nonneg_right s1 (by positivity)
  have a3 : (18 * lam ^ 2 * (H 0 * b * X ^ 2 + 2 * (X ^ 2 * Tr (fun _ => 1) q)) - 18 * lam ^ 2 * (H 0 * b * Y ^ 2 + 2 * (Y ^ 2 * Tr c q))) / Y ^ 2
      = 18 * lam ^ 2 * ((H 0 * b + 2 * Tr (fun _ => 1) q) * ((X / Y) ^ 2 - 1) + 2 * (Tr (fun _ => 1) q - Tr c q)) := by field_simp; ring
  have b1 : H 0 * b ≤ α * B * B := mul_le_mul (H1 0) hB b0 (by positivity)
  rw [ident]
  calc _ ≤ s / Y ^ 2 := by linarith
    _ ≤ _ := a2.trans_eq a3
    _ ≤ 18 * lam ^ 2 * ((α * B * B + 2 * (α * B * B)) * ((X / Y) ^ 2 - 1) + 2 * (α * B * (m * X))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)) (by positivity)
    _ = _ := by ring

end DSTriviality.Mom
