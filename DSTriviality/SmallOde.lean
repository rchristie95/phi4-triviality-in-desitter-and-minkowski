module

public import DSTriviality.Cjn

/-!
# A differential inequality in the mass

`ode_bound`: if `D' ≤ B w D + D w B + D w D + e` for nonnegative symmetric kernels, where `w` has a bounded operator norm against `B`, then the Hilbert-Schmidt norm of `D` stays small if `D(0)` and `e` are small.
`mass_ode`: this inequality for the two-point functions `A_t` of a finite `φ⁴` system with the masses `b_x - t w_x`, for `D = A_t - B`, `B = A_{-1}`, `e = A_0 - B`.  It follows from the monotonicity of `|U₄|` in the masses.
-/

@[expose] public section

open Finset

namespace DSTriviality.Small

variable {ι : Type} [Fintype ι]

/-- The square of the Hilbert-Schmidt norm. -/
noncomputable def hs (w : ι → ℝ) (D : ι → ι → ℝ) : ℝ := ∑ x, ∑ y, w x * w y * D x y ^ 2

lemma hs_nn {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) (D : ι → ι → ℝ) : 0 ≤ hs w D :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (sq_nonneg _)

variable {w p : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) (p0 : ∀ x, 0 < p x)

include w0 p0 in
/-- Schur's test. -/
lemma schur {B : ι → ι → ℝ} (B0 : ∀ x y, 0 ≤ B x y) (Bs : ∀ x y, B x y = B y x) {β : ℝ} (hβ : ∀ x, ∑ z, B x z * (w z * p z) ≤ β * p x) (f : ι → ℝ) :
    ∑ x, ∑ z, w x * w z * B x z * (f x * f z) ≤ β * ∑ x, w x * f x ^ 2 := by
  have one : ∑ x, ∑ z, w x * w z * B x z * (f x ^ 2 * (p z / p x)) ≤ β * ∑ x, w x * f x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := mul_le_mul_of_nonneg_left (hβ x) (by have := w0 x; have := p0 x; positivity : 0 ≤ w x * f x ^ 2 / p x)
    have e : w x * f x ^ 2 / p x * (β * p x) = β * (w x * f x ^ 2) := by have := (p0 x).ne'; field_simp
    rw [e, mul_sum] at h
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) h
    ring
  have two : ∑ x, ∑ z, w x * w z * B x z * (f z ^ 2 * (p x / p z)) = ∑ x, ∑ z, w x * w z * B x z * (f x ^ 2 * (p z / p x)) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [Bs z x]; ring
  have three : ∑ x, ∑ z, w x * w z * B x z * (f x * f z) ≤ (∑ x, ∑ z, w x * w z * B x z * (f x ^ 2 * (p z / p x)) + ∑ x, ∑ z, w x * w z * B x z * (f z ^ 2 * (p x / p z))) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun z _ => ?_
    have a := p0 x; have b := p0 z
    have : f x * f z ≤ (f x ^ 2 * (p z / p x) + f z ^ 2 * (p x / p z)) / 2 := by
      have e : f x ^ 2 * (p z / p x) + f z ^ 2 * (p x / p z) - 2 * (f x * f z) = (f x * p z - f z * p x) ^ 2 / (p x * p z) := by field_simp; ring
      have : 0 ≤ (f x * p z - f z * p x) ^ 2 / (p x * p z) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg (w0 x) (w0 z)) (B0 x z))
    linarith
  linarith

include w0 in
/-- The Hilbert-Schmidt norm of a product. -/
lemma hs_mul {D : ι → ι → ℝ} (Ds : ∀ x y, D x y = D y x) : hs w (fun x y => ∑ z, w z * (D x z * D z y)) ≤ hs w D ^ 2 := by
  have cs : ∀ x y, (∑ z, w z * (D x z * D z y)) ^ 2 ≤ (∑ z, w z * D x z ^ 2) * ∑ z, w z * D y z ^ 2 := fun x y => by
    have := sum_mul_sq_le_sq_mul_sq univ (fun z => √(w z) * D x z) fun z => √(w z) * D z y
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; refine sum_congr rfl fun z _ => ?_
      have := Real.mul_self_sqrt (w0 z)
      linear_combination (D x z * D z y) * (-this)
    · congr 1 <;> refine sum_congr rfl fun z _ => ?_
      · rw [mul_pow, Real.sq_sqrt (w0 z)]
      · rw [mul_pow, Real.sq_sqrt (w0 z), Ds z y]
  unfold hs
  calc _ ≤ ∑ x, ∑ y, w x * w y * ((∑ z, w z * D x z ^ 2) * ∑ z, w z * D y z ^ 2) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (cs x y) (mul_nonneg (w0 x) (w0 y))
    _ = _ := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring

include w0 p0 in
/-- **The differential inequality.** -/
theorem ode_bound {B e : ι → ι → ℝ} (B0 : ∀ x y, 0 ≤ B x y) (Bs : ∀ x y, B x y = B y x) {β : ℝ} (β0 : 0 ≤ β) (hβ : ∀ x, ∑ z, B x z * (w z * p z) ≤ β * p x)
    {D D' : ℝ → ι → ι → ℝ} (hd : ∀ t x y, HasDerivAt (fun t => D t x y) (D' t x y) t) (D0 : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ D t x y) (Ds : ∀ t x y, D t x y = D t y x)
    (hD : ∀ t, 0 ≤ t → ∀ x y, D' t x y ≤ ∑ z, w z * (B x z * D t z y + D t x z * B z y + D t x z * D t z y) + e x y) {δ T : ℝ}
    (h0 : hs w (D 0) ≤ δ) (hε : hs w e < δ) (hT : δ * Real.exp ((4 * β + 4) * T) ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : hs w (D t) ≤ δ * Real.exp ((4 * β + 4) * t) := by
  have δ0 : 0 < δ := (hs_nn w0 e).trans_lt hε
  set F' : ℝ → ℝ := fun t => ∑ x, ∑ y, w x * w y * (2 * D t x y * D' t x y) with hF
  have dF : ∀ t, HasDerivAt (fun t => hs w (D t)) (F' t) t := fun t => by
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
    have := ((hd t x y).pow 2).const_mul (w x * w y)
    refine this.congr_deriv ?_
    push_cast; ring
  have dB : ∀ t, HasDerivAt (fun t => δ * Real.exp ((4 * β + 4) * t)) (δ * (Real.exp ((4 * β + 4) * t) * (4 * β + 4))) t := fun t => by
    have := ((hasDerivAt_id t).const_mul (4 * β + 4)).exp.const_mul δ
    simpa using this
  refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T) (f := fun t => hs w (D t)) (f' := F') (fun t _ => (dF t).continuousAt.continuousWithinAt) (fun t _ => (dF t).hasDerivWithinAt)
    (B := fun t => δ * Real.exp ((4 * β + 4) * t)) (B' := fun t => δ * (Real.exp ((4 * β + 4) * t) * (4 * β + 4))) (by simpa using h0) dB (fun t ht eq => ?_) ⟨t0, tT⟩
  obtain ⟨s0, s1⟩ := ht
  set f := hs w (D t) with hf
  have f1 : f ≤ 1 := by
    rw [eq]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left s1.le (by linarith))) δ0.le).trans hT
  have fδ : δ ≤ f := by
    rw [eq]; exact le_mul_of_one_le_right δ0.le (Real.one_le_exp (mul_nonneg (by linarith) s0))
  have f0 : 0 ≤ f := δ0.le.trans fδ
  set P : ι → ι → ℝ := fun x y => ∑ z, w z * (D t x z * D t z y) with hP
  have T1 : ∑ x, ∑ y, w x * w y * (D t x y * ∑ z, w z * (B x z * D t z y)) ≤ β * f := by
    have h := sum_le_sum fun y (_ : y ∈ univ) => mul_le_mul_of_nonneg_left (schur w0 p0 B0 Bs hβ fun x => D t x y) (w0 y)
    have e1 : ∑ y, w y * (β * ∑ x, w x * D t x y ^ 2) = β * f := by
      rw [hf, hs, sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [e1] at h
    refine le_trans (le_of_eq ?_) h
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
  have T2 : ∑ x, ∑ y, w x * w y * (D t x y * ∑ z, w z * (D t x z * B z y)) ≤ β * f := by
    refine le_trans (le_of_eq ?_) T1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Ds t y x, mul_comm (w y)]
    congr 2
    exact sum_congr rfl fun z _ => by rw [Ds t y z, Bs z x]; ring
  have T3 : ∑ x, ∑ y, w x * w y * (2 * D t x y * P x y) ≤ 2 * f := by
    have a := hs_mul w0 (Ds t)
    have b : f ^ 2 ≤ f := by nlinarith
    calc _ ≤ ∑ x, ∑ y, (w x * w y * D t x y ^ 2 + w x * w y * P x y ^ 2) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (D t x y - P x y)]) (mul_nonneg (w0 x) (w0 y))
      _ = f + hs w P := by simp only [sum_add_distrib]; rfl
      _ ≤ _ := by linarith
  have T4 : ∑ x, ∑ y, w x * w y * (2 * D t x y * e x y) ≤ f + hs w e := by
    calc _ ≤ ∑ x, ∑ y, (w x * w y * D t x y ^ 2 + w x * w y * e x y ^ 2) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (D t x y - e x y)]) (mul_nonneg (w0 x) (w0 y))
      _ = _ := by simp only [sum_add_distrib]; rfl
  have key : F' t ≤ 2 * (β * f) + 2 * (β * f) + 2 * f + (f + hs w e) := by
    have : F' t ≤ ∑ x, ∑ y, w x * w y * (2 * D t x y * (∑ z, w z * (B x z * D t z y + D t x z * B z y + D t x z * D t z y) + e x y)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD t s0 x y) (by have := D0 t s0 x y; positivity)) (mul_nonneg (w0 x) (w0 y))
    refine this.trans ?_
    have e1 : ∀ x y, w x * w y * (2 * D t x y * (∑ z, w z * (B x z * D t z y + D t x z * B z y + D t x z * D t z y) + e x y))
        = 2 * (w x * w y * (D t x y * ∑ z, w z * (B x z * D t z y))) + 2 * (w x * w y * (D t x y * ∑ z, w z * (D t x z * B z y))) + w x * w y * (2 * D t x y * P x y) + w x * w y * (2 * D t x y * e x y) := fun x y => by
      simp only [hP, mul_add, sum_add_distrib]; ring
    simp only [e1, sum_add_distrib, ← mul_sum]
    linarith
  have E := (Real.exp_pos ((4 * β + 4) * t))
  have : δ * (Real.exp ((4 * β + 4) * t) * (4 * β + 4)) = (4 * β + 4) * f := by rw [eq]; ring
  change F' t < _
  rw [this]
  linarith

section phi4
open PhiFour
variable [DecidableEq ι] {lam : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hsy : J.IsSymm)

/-- The two-point function with the masses `b - t w`. -/
noncomputable def At (lam b w : ι → ℝ) (J : Matrix ι ι ℝ) (t : ℝ) (x y : ι) : ℝ := S2 lam (fun i => b i - t * w i) J x y

include hl hJ hsy

lemma At_shb (b w : ι → ℝ) (c t : ℝ) : (fun i => b i - t * w i) = shb lam (fun i => b i - c * w i) ((c - t) • fun i => w i / (2 * lam i)) := by
  ext i
  have := (hl i).ne'
  simp only [shb, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

lemma At_nn (b w : ι → ℝ) (t : ℝ) (x y : ι) : 0 ≤ At lam b w J t x y := S2_nonneg hl hJ x y

lemma At_symm (b w : ι → ℝ) (t : ℝ) (x y : ι) : At lam b w J t x y = At lam b w J t y x := by
  unfold At S2; congr 1; ext φ; ring

/-- The derivative. -/
lemma At_deriv (b w : ι → ℝ) (t : ℝ) (x y : ι) :
    HasDerivAt (fun t => At lam b w J t x y) (∑ u, w u * (At lam b w J t x u * At lam b w J t u y) + 1 / 2 * ∑ u, w u * U4 lam (fun i => b i - t * w i) J x y u u) t := by
  have h := S2_time_deriv hl hJ hsy (fun i => b i - (0 : ℝ) * w i) (fun i => w i / (2 * lam i)) (0 - t) x y
  have g := h.scomp t ((hasDerivAt_id t).const_sub 0)
  have e : (fun r => S2 lam (shb lam (fun i => b i - (0 : ℝ) * w i) (r • fun i => w i / (2 * lam i))) J x y) ∘ (HSub.hSub (0 : ℝ)) = fun t => At lam b w J t x y := by
    ext s
    unfold At
    rw [At_shb hl hJ hsy b w 0 s]; rfl
  rw [e] at g
  refine g.congr_deriv ?_
  rw [← At_shb hl hJ hsy b w 0 t, mul_sum, ← sum_add_distrib]
  simp only [smul_eq_mul, neg_mul, one_mul, neg_neg]
  refine sum_congr rfl fun u _ => ?_
  rw [tr_eq hl hJ hsy, At_symm hl hJ hsy b w t u y]
  unfold At
  have := (hl u).ne'
  field_simp

lemma At_mono (b : ι → ℝ) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) {s t : ℝ} (h : s ≤ t) (x y : ι) : At lam b w J s x y ≤ At lam b w J t x y := by
  unfold At
  rw [At_shb hl hJ hsy b w t s]
  refine S2_shb_le hl hJ hsy _ (fun i => ?_) x y
  have := w0 i; have := hl i; have := sub_nonneg.2 h
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  positivity

/-- **The inequality**: `A_t' ≤ A_t w A_t - B w B + (A_0 - B)` with `B = A_{-1}`. -/
theorem mass_ode (b : ι → ℝ) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) {t : ℝ} (t0 : 0 ≤ t) (x y : ι) :
    ∑ u, w u * (At lam b w J t x u * At lam b w J t u y) + 1 / 2 * ∑ u, w u * U4 lam (fun i => b i - t * w i) J x y u u
      ≤ ∑ z, w z * (At lam b w J (-1) x z * (At lam b w J t z y - At lam b w J (-1) z y) + (At lam b w J t x z - At lam b w J (-1) x z) * At lam b w J (-1) z y
          + (At lam b w J t x z - At lam b w J (-1) x z) * (At lam b w J t z y - At lam b w J (-1) z y)) + (At lam b w J 0 x y - At lam b w J (-1) x y) := by
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ := exists_hasDerivAt_eq_slope (fun t => At lam b w J t x y) (fun t => ∑ u, w u * (At lam b w J t x u * At lam b w J t u y) + 1 / 2 * ∑ u, w u * U4 lam (fun i => b i - t * w i) J x y u u)
    (by norm_num : (-1 : ℝ) < 0) (fun s _ => (At_deriv hl hJ hsy b w s x y).continuousAt.continuousWithinAt) fun s _ => At_deriv hl hJ hsy b w s x y
  rw [show (0 : ℝ) - -1 = 1 by norm_num, div_one] at hr
  have mono : ∑ u, w u * U4 lam (fun i => b i - t * w i) J x y u u ≤ ∑ u, w u * U4 lam (fun i => b i - r * w i) J x y u u := sum_le_sum fun u _ => by
    refine mul_le_mul_of_nonneg_left ?_ (w0 u)
    rw [At_shb hl hJ hsy b w t r]
    have := cjn hl (fun i => b i - t * w i) hJ hsy ((t - r) • fun i => w i / (2 * lam i)) (fun i => by
      have := w0 i; have := hl i; have : 0 ≤ t - r := by linarith
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      positivity) x y u u
    linarith
  have low : ∑ u, w u * (At lam b w J (-1) x u * At lam b w J (-1) u y) ≤ ∑ u, w u * (At lam b w J r x u * At lam b w J r u y) := sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul (At_mono hl hJ hsy b w0 r1.le _ _) (At_mono hl hJ hsy b w0 r1.le _ _) (At_nn hl hJ hsy b w _ _ _) (At_nn hl hJ hsy b w _ _ _)) (w0 u)
  have e : ∑ z, w z * (At lam b w J (-1) x z * (At lam b w J t z y - At lam b w J (-1) z y) + (At lam b w J t x z - At lam b w J (-1) x z) * At lam b w J (-1) z y
          + (At lam b w J t x z - At lam b w J (-1) x z) * (At lam b w J t z y - At lam b w J (-1) z y))
      = ∑ u, w u * (At lam b w J t x u * At lam b w J t u y) - ∑ u, w u * (At lam b w J (-1) x u * At lam b w J (-1) u y) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
  rw [e]
  linarith

/-- **The Hilbert-Schmidt norm of `A_t - A_{-1}`** stays small if that of `A_0 - A_{-1}` is small. -/
theorem mass_hs (b : ι → ℝ) {w p : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) (p0 : ∀ x, 0 < p x) {β : ℝ} (β0 : 0 ≤ β) (hβ : ∀ x, ∑ z, At lam b w J (-1) x z * (w z * p z) ≤ β * p x) {δ T : ℝ}
    (hε : hs w (fun x y => At lam b w J 0 x y - At lam b w J (-1) x y) < δ) (hT : δ * Real.exp ((4 * β + 4) * T) ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    hs w (fun x y => At lam b w J t x y - At lam b w J (-1) x y) ≤ δ * Real.exp ((4 * β + 4) * t) :=
  ode_bound w0 p0 (At_nn hl hJ hsy b w (-1)) (At_symm hl hJ hsy b w (-1)) β0 hβ (D := fun t x y => At lam b w J t x y - At lam b w J (-1) x y)
    (fun t x y => (At_deriv hl hJ hsy b w t x y).sub_const _) (fun t h x y => sub_nonneg.2 (At_mono hl hJ hsy b w0 (by linarith) x y))
    (fun t x y => by rw [At_symm hl hJ hsy b w t x y, At_symm hl hJ hsy b w (-1) x y]) (fun t h x y => mass_ode hl hJ hsy b w0 h x y) hε.le hε hT t0 tT

end phi4

end DSTriviality.Small
