module

public import DSTriviality.StatementCurved
public import DSTriviality.CurvKernel

/-!
# The complex domains of de Sitter and anti-de Sitter space

Both spaces are conformal to parts of Minkowski space.  The map `ch` takes the complex domain `Tube` into the forward tube `Tb` of Minkowski space (`ch_tube`), and
`Qc (ch Z - conj (ch V))` is `(Z - conj V)²` up to the factors `lc Z`, `conj (lc V)` (`ch_ker`).  Isometries preserve `Tube` (`iso_tube`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

/-- `1/(4π²(X - Y)²)` as a function of `b = X·Y`. -/
noncomputable def wight (S : Space) (b : ℂ) : ℂ := 1 / (8 * Real.pi ^ 2 * (S.sgn - b))

/-- The light-cone coordinate. -/
def lc (S : Space) (Z : Fin 5 → ℂ) : ℂ := match S with
  | .dS => Z 0 + Z 4
  | .adS => Z 3 + Z 4

/-- The point of Minkowski space. -/
noncomputable def ch (S : Space) (Z : Fin 5 → ℂ) : Fin 4 → ℂ := match S with
  | .dS => ![-1 / lc .dS Z, Z 1 / lc .dS Z, Z 2 / lc .dS Z, Z 3 / lc .dS Z]
  | .adS => ![Z 0 / lc .adS Z, Z 1 / lc .adS Z, Z 2 / lc .adS Z, 1 / lc .adS Z]

/-- The conjugate point. -/
noncomputable def cj {n : ℕ} (Z : Fin n → ℂ) : Fin n → ℂ := fun i => conj (Z i)

lemma sgn_conj (S : Space) : conj (S.sgn : ℂ) = S.sgn := Complex.conj_ofReal _

lemma lc_cj (S : Space) (Z) : lc S (cj Z) = conj (lc S Z) := by cases S <;> simp [lc, cj]
lemma ch_cj (S : Space) (Z) : ch S (cj Z) = cj (ch S Z) := by
  funext i; cases S <;> fin_cases i <;> simp [ch, cj, lc]
lemma formC_cj (S : Space) (Z W) : formC S (cj Z) (cj W) = conj (formC S Z W) := by simp [formC, cj]

/-- The two squared distances. -/
theorem ch_ker (S : Space) {Z V : Fin 5 → ℂ} (hZ : formC S Z Z = S.sgn) (hV : formC S V V = S.sgn) (uZ : lc S Z ≠ 0) (uV : lc S V ≠ 0) :
    lc S Z * lc S V * Qc (fun i => ch S Z i - ch S V i) = 2 * (formC S Z V - S.sgn) := by
  cases S
  · simp only [formC, Space.sgn, lc, Complex.ofReal_one, one_mul] at *
    simp only [Qc, ch, lc, Matrix.cons_val]
    field_simp
    linear_combination (-(V 0 + V 4) ^ 2) * hZ - (Z 0 + Z 4) ^ 2 * hV
  · simp only [formC, Space.sgn, lc, Complex.ofReal_neg, Complex.ofReal_one] at *
    simp only [Qc, ch, lc, Matrix.cons_val]
    field_simp
    linear_combination (-(V 3 + V 4) ^ 2) * hZ - (Z 3 + Z 4) ^ 2 * hV

/-- Real and imaginary part. -/
def rp {n : ℕ} (Z : Fin n → ℂ) : Fin n → ℝ := fun i => (Z i).re
def ip {n : ℕ} (Z : Fin n → ℂ) : Fin n → ℝ := fun i => (Z i).im

lemma form_parts (S : Space) {Z : Fin 5 → ℂ} (h : formC S Z Z = S.sgn) : form S (rp Z) (rp Z) - form S (ip Z) (ip Z) = S.sgn ∧ form S (rp Z) (ip Z) = 0 := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [formC] at a b
  simp only [form, rp, ip]
  exact ⟨by linarith, by linarith⟩

/-- In anti-de Sitter space the plane of `X` and `Y` is negative definite. -/
lemma plane_neg {Z : Fin 5 → ℂ} (h1 : formC .adS Z Z = Space.adS.sgn) (y : form .adS (ip Z) (ip Z) < 0) {a b : ℝ} (n : a ≠ 0 ∨ b ≠ 0) :
    form .adS (fun i => a * rp Z i + b * ip Z i) (fun i => a * rp Z i + b * ip Z i) < 0 := by
  obtain ⟨p, q⟩ := form_parts _ h1
  have e : form .adS (fun i => a * rp Z i + b * ip Z i) (fun i => a * rp Z i + b * ip Z i) = a ^ 2 * form .adS (rp Z) (rp Z) + 2 * a * b * form .adS (rp Z) (ip Z) + b ^ 2 * form .adS (ip Z) (ip Z) := by
    simp only [form]; ring
  rw [e, q]
  simp only [Space.sgn] at p
  have x : form .adS (rp Z) (rp Z) < 0 := by linarith
  rcases n with n | n
  · nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero n) x, mul_nonneg (sq_nonneg b) (neg_nonneg.2 y.le)]
  · nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero n) y, mul_nonneg (sq_nonneg a) (neg_nonneg.2 x.le)]

lemma im_mul_conj (z w : ℂ) : (z * conj w).im = z.im * w.re - z.re * w.im := by simp [Complex.mul_im]; ring

/-- `Im (Z₀ conj u) > 0`, or `Im u > 0` for de Sitter space. -/
lemma lc_pos {S : Space} {Z : Fin 5 → ℂ} (h : Tube S Z) : match S with
    | .dS => 0 < (lc .dS Z).im
    | .adS => 0 < (Z 0 * conj (lc .adS Z)).im := by
  cases S
  · obtain ⟨-, b, c⟩ := h
    simp only [form, Space.sgn, one_mul] at b
    simp only [lc, Complex.add_im]
    have : |(Z 4).im| < (Z 0).im := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (Z 1).im, sq_nonneg (Z 2).im, sq_nonneg (Z 3).im]) (le_of_lt c)
    linarith [(abs_lt.1 this).1]
  · have c : 0 < (Z 0 * conj (Z 4)).im := h.2.2
    have n : (Z 0).re ≠ 0 ∨ (Z 0).im ≠ 0 := by
      by_contra k; push Not at k
      have : Z 0 = 0 := Complex.ext k.1 k.2
      rw [this] at c; simp at c
    have k := plane_neg h.1 h.2.1 (a := -(Z 0).im) (b := (Z 0).re) (by rcases n with n | n; exacts [Or.inr n, Or.inl (neg_ne_zero.2 n)])
    simp only [form, rp, ip, Space.sgn] at k
    rw [im_mul_conj] at c
    simp only [lc, map_add, mul_add, Complex.add_im, im_mul_conj]
    set c4 := (Z 0).im * (Z 4).re - (Z 0).re * (Z 4).im with h4
    set c3 := (Z 0).im * (Z 3).re - (Z 0).re * (Z 3).im with h3
    have q : c3 ^ 2 < c4 ^ 2 := by
      rw [h3, h4]
      nlinarith [sq_nonneg (-(Z 0).im * (Z 1).re + (Z 0).re * (Z 1).im), sq_nonneg (-(Z 0).im * (Z 2).re + (Z 0).re * (Z 2).im)]
    linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq q c.le)).1]

lemma lc_ne {S : Space} {Z : Fin 5 → ℂ} (h : Tube S Z) : lc S Z ≠ 0 := fun k => by
  have := lc_pos h
  cases S <;> simp [k] at this

theorem ch_tube {S : Space} {Z : Fin 5 → ℂ} (h : Tube S Z) : Tb (ch S Z) := by
  have u := lc_ne h
  have u' : lc S (cj Z) ≠ 0 := by rw [lc_cj]; exact (map_ne_zero _).2 u
  have k := ch_ker S h.1 (by rw [formC_cj, h.1, sgn_conj]) u u'
  have nu : 0 < Complex.normSq (lc S Z) := Complex.normSq_pos.2 u
  rw [lc_cj, Complex.mul_conj, ch_cj] at k
  have e1 : Qc (fun i => ch S Z i - cj (ch S Z) i) = ((-4 * ((ch S Z 0).im ^ 2 - ‖spi (ch S Z)‖ ^ 2) : ℝ) : ℂ) := by
    unfold spi; rw [sp_norm]
    have : ∀ i, ch S Z i - cj (ch S Z) i = 2 * (ch S Z i).im * Complex.I := fun i => by apply Complex.ext <;> simp [cj]; ring
    simp only [this, Qc]; push_cast
    linear_combination (4 * (ch S Z 0).im ^ 2 - 4 * (ch S Z 1).im ^ 2 - 4 * (ch S Z 2).im ^ 2 - 4 * (ch S Z 3).im ^ 2 : ℂ) * Complex.I_sq
  have e2 : formC S Z (cj Z) = ((form S (rp Z) (rp Z) + form S (ip Z) (ip Z) : ℝ) : ℂ) := by
    have : ∀ i, Z i * cj Z i = ((rp Z i ^ 2 + ip Z i ^ 2 : ℝ) : ℂ) := fun i => by
      simp only [cj, rp, ip]; rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    simp only [formC, this, form]; push_cast; ring
  rw [e1, e2] at k
  have k : Complex.normSq (lc S Z) * (-4 * ((ch S Z 0).im ^ 2 - ‖spi (ch S Z)‖ ^ 2)) = 2 * (form S (rp Z) (rp Z) + form S (ip Z) (ip Z) - S.sgn) := by exact_mod_cast k
  have p := (form_parts S h.1).1
  have y : form S (ip Z) (ip Z) < 0 := h.2.1
  have t : ‖spi (ch S Z)‖ ^ 2 < (ch S Z 0).im ^ 2 := by
    by_contra q
    have := mul_nonneg nu.le (sub_nonneg.2 (not_lt.1 q))
    nlinarith
  have s : 0 < (ch S Z 0).im := by
    have := lc_pos h
    cases S
    · simp only [ch, Matrix.cons_val_zero]
      rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]; exact div_pos this nu
    · simp only [ch, Matrix.cons_val_zero]
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal]
      exact mul_pos this (inv_pos.2 nu)
  exact lt_of_pow_lt_pow_left₀ 2 s.le t

/-! ### The inverse map -/

/-- The inverse of `lc`, on Minkowski space. -/
def el (S : Space) (w : Fin 4 → ℂ) : ℂ := match S with
  | .dS => -w 0
  | .adS => w 3

/-- The inverse of `ch`. -/
noncomputable def hc (S : Space) (w : Fin 4 → ℂ) : Fin 5 → ℂ := match S with
  | .dS => ![(-1 / w 0 - (-w 0 + (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) / w 0)) / 2, -w 1 / w 0, -w 2 / w 0, -w 3 / w 0, (-1 / w 0 + (-w 0 + (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) / w 0)) / 2]
  | .adS => ![w 0 / w 3, w 1 / w 3, w 2 / w 3, (1 / w 3 + (-w 3 + (w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2) / w 3)) / 2, (1 / w 3 - (-w 3 + (w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2) / w 3)) / 2]

lemma hc_form {S : Space} {w : Fin 4 → ℂ} (h : el S w ≠ 0) : formC S (hc S w) (hc S w) = S.sgn := by
  cases S
  · have h : w 0 ≠ 0 := fun k => h (by simp [el, k])
    simp only [formC, hc, Space.sgn, Matrix.cons_val]; push_cast; field_simp; ring
  · have h : w 3 ≠ 0 := h
    simp only [formC, hc, Space.sgn, Matrix.cons_val]; push_cast; field_simp; ring

lemma lc_hc {S : Space} {w : Fin 4 → ℂ} : lc S (hc S w) = (el S w)⁻¹ := by
  cases S
  · simp only [lc, hc, el, Matrix.cons_val]; rw [inv_neg, ← one_div]; ring
  · simp only [lc, hc, el, Matrix.cons_val]; rw [← one_div]; ring

lemma ch_hc {S : Space} {w : Fin 4 → ℂ} (h : el S w ≠ 0) : ch S (hc S w) = w := by
  cases S
  · have h : w 0 ≠ 0 := fun k => h (by simp [el, k])
    funext i; fin_cases i <;> simp only [ch, lc_hc] <;> simp [hc, el] <;> field_simp
  · have h : w 3 ≠ 0 := h
    funext i; fin_cases i <;> simp only [ch, lc_hc] <;> simp [hc, el] <;> field_simp

/-- `|lc Z|² (Im ch Z)²` is `-(Im Z)²`. -/
lemma ch_im {S : Space} {Z : Fin 5 → ℂ} (h : formC S Z Z = S.sgn) (u : lc S Z ≠ 0) :
    Complex.normSq (lc S Z) * ((ch S Z 0).im ^ 2 - ‖spi (ch S Z)‖ ^ 2) = -form S (ip Z) (ip Z) := by
  have u' : lc S (cj Z) ≠ 0 := by rw [lc_cj]; exact (map_ne_zero _).2 u
  have k := ch_ker S h (by rw [formC_cj, h, sgn_conj]) u u'
  rw [lc_cj, Complex.mul_conj, ch_cj] at k
  have e1 : Qc (fun i => ch S Z i - cj (ch S Z) i) = ((-4 * ((ch S Z 0).im ^ 2 - ‖spi (ch S Z)‖ ^ 2) : ℝ) : ℂ) := by
    unfold spi; rw [sp_norm]
    have : ∀ i, ch S Z i - cj (ch S Z) i = 2 * (ch S Z i).im * Complex.I := fun i => by apply Complex.ext <;> simp [cj]; ring
    simp only [this, Qc]; push_cast
    linear_combination (4 * (ch S Z 0).im ^ 2 - 4 * (ch S Z 1).im ^ 2 - 4 * (ch S Z 2).im ^ 2 - 4 * (ch S Z 3).im ^ 2 : ℂ) * Complex.I_sq
  have e2 : formC S Z (cj Z) = ((form S (rp Z) (rp Z) + form S (ip Z) (ip Z) : ℝ) : ℂ) := by
    have : ∀ i, Z i * cj Z i = ((rp Z i ^ 2 + ip Z i ^ 2 : ℝ) : ℂ) := fun i => by
      simp only [cj, rp, ip]; rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    simp only [formC, this, form]; push_cast; ring
  rw [e1, e2] at k
  have k : Complex.normSq (lc S Z) * (-4 * ((ch S Z 0).im ^ 2 - ‖spi (ch S Z)‖ ^ 2)) = 2 * (form S (rp Z) (rp Z) + form S (ip Z) (ip Z) - S.sgn) := by exact_mod_cast k
  linarith [(form_parts S h).1]

theorem hc_tube {S : Space} {w : Fin 4 → ℂ} (t : Tb w) (h : el S w ≠ 0) : Tube S (hc S w) := by
  have f := hc_form h
  have u : lc S (hc S w) ≠ 0 := by rw [lc_hc]; exact inv_ne_zero h
  have nu : 0 < Complex.normSq (lc S (hc S w)) := Complex.normSq_pos.2 u
  have k := ch_im f u
  rw [ch_hc h] at k
  have w0 : 0 < (w 0).im := (norm_nonneg _).trans_lt t
  have y : form S (ip (hc S w)) (ip (hc S w)) < 0 := by
    have : 0 < (w 0).im ^ 2 - ‖spi w‖ ^ 2 := by unfold Tb at t; nlinarith [norm_nonneg (spi w)]
    linarith [mul_pos nu this]
  refine ⟨f, y, ?_⟩
  cases S
  · change 0 < (hc .dS w 0).im
    have a : 0 < (lc .dS (hc .dS w)).im := by
      rw [lc_hc]; simp only [el]
      rw [Complex.inv_im, Complex.neg_im, neg_neg]; exact div_pos w0 (Complex.normSq_pos.2 h)
    set Z := hc .dS w
    simp only [form, ip, Space.sgn, one_mul] at y
    simp only [lc, Complex.add_im] at a
    by_contra q
    have q := not_lt.1 q
    nlinarith [sq_nonneg (Z 1).im, sq_nonneg (Z 2).im, sq_nonneg (Z 3).im]
  · change 0 < (hc .adS w 0 * conj (hc .adS w 4)).im
    have a : 0 < (hc .adS w 0 * conj (lc .adS (hc .adS w))).im := by
      have : hc .adS w 0 = w 0 * lc .adS (hc .adS w) := by rw [lc_hc]; simp [hc, el, div_eq_mul_inv]
      rw [this, mul_assoc, Complex.mul_conj, Complex.im_mul_ofReal]; exact mul_pos w0 nu
    set Z := hc .adS w
    have n : (Z 0).re ≠ 0 ∨ (Z 0).im ≠ 0 := by
      by_contra k; push Not at k
      have : Z 0 = 0 := Complex.ext k.1 k.2
      rw [this] at a; simp at a
    have k := plane_neg f y (a := -(Z 0).im) (b := (Z 0).re) (by rcases n with n | n; exacts [Or.inr n, Or.inl (neg_ne_zero.2 n)])
    simp only [form, rp, ip, Space.sgn] at k
    simp only [lc, map_add, mul_add, Complex.add_im, im_mul_conj] at a
    rw [im_mul_conj]
    set c4 := (Z 0).im * (Z 4).re - (Z 0).re * (Z 4).im with h4
    set c3 := (Z 0).im * (Z 3).re - (Z 0).re * (Z 3).im with h3
    have q : c3 ^ 2 < c4 ^ 2 := by
      rw [h3, h4]
      nlinarith [sq_nonneg (-(Z 0).im * (Z 1).re + (Z 0).re * (Z 1).im), sq_nonneg (-(Z 0).im * (Z 2).re + (Z 0).re * (Z 2).im)]
    by_contra r
    have r := not_lt.1 r
    nlinarith

/-! ### Isometries -/

lemma form_eq (S : Space) (X Y : Fin 5 → ℝ) : form S X Y = X ⬝ᵥ (gm S *ᵥ Y) := by
  simp [form, gm, dotProduct, Fin.sum_univ_five, Matrix.mulVec_diagonal]; ring

lemma formC_eq (S : Space) (X Y : Fin 5 → ℂ) : formC S X Y = X ⬝ᵥ ((gm S).map (fun x : ℝ => (x : ℂ)) *ᵥ Y) := by
  have : (gm S).map (fun x : ℝ => (x : ℂ)) = Matrix.diagonal ![-1, 1, 1, 1, (S.sgn : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gm]
  rw [this]
  simp [formC, dotProduct, Fin.sum_univ_five, Matrix.mulVec_diagonal]; ring

variable {S : Space} {Λ M : Matrix (Fin 5) (Fin 5) ℝ}

lemma iso_form (h : Isom S Λ) (X Y : Fin 5 → ℝ) : form S (Λ *ᵥ X) (Λ *ᵥ Y) = form S X Y := by
  rw [form_eq, form_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, h.1]

lemma iso_formC (h : Isom S Λ) (X Y : Fin 5 → ℂ) : formC S (mv Λ X) (mv Λ Y) = formC S X Y := by
  have k := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℝ => A.map (Complex.ofRealHom : ℝ →+* ℂ)) h.1
  simp only [Matrix.map_mul, ← Matrix.transpose_map] at k
  unfold mv
  rw [formC_eq, formC_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc]
  congr 2

lemma mv_ip (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Z) : ip (mv Λ Z) = Λ *ᵥ ip Z := by
  funext i; simp [ip, mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
lemma mv_rp (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Z) : rp (mv Λ Z) = Λ *ᵥ rp Z := by
  funext i; simp [rp, mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

lemma mv_mul (Λ M : Matrix (Fin 5) (Fin 5) ℝ) (Z) : mv (Λ * M) Z = mv Λ (mv M Z) := by
  unfold mv
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := (Complex.ofRealHom : ℝ →+* ℂ))

lemma mv_one (Z) : mv 1 Z = Z := by
  unfold mv
  have : (1 : Matrix (Fin 5) (Fin 5) ℝ).map (fun x : ℝ => (x : ℂ)) = 1 := Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  rw [this, Matrix.one_mulVec]

/-- A continuous function on `[0,1]` without zeros keeps its sign. -/
lemma keep_sign {f : ℝ → ℝ} (c : Continuous f) (h0 : 0 < f 0) (n : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) : 0 < f 1 := by
  by_contra k
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one c.continuousOn ⟨not_lt.1 k, h0.le⟩
  exact n t ht e

theorem iso_tube (h : Isom S Λ) {Z : Fin 5 → ℂ} (z : Tube S Z) : Tube S (mv Λ Z) := by
  refine ⟨by rw [iso_formC h, z.1], ?_, ?_⟩
  · have := iso_form h (ip Z) (ip Z)
    rw [← mv_ip] at this
    exact this.trans_lt z.2.1
  · cases S
    · change 0 < (mv Λ Z 0).im
      have e : (mv Λ Z 0).im = (Λ *ᵥ ip Z) 0 := congrFun (mv_ip Λ Z) 0
      rw [e]
      have z0 : 0 < ip Z 0 := z.2.2
      have zn : form .dS (ip Z) (ip Z) < 0 := z.2.1
      have l0 : 0 < Λ 0 0 := h.2
      set Y : ℝ → Fin 5 → ℝ := fun t => ![ip Z 0, t * ip Z 1, t * ip Z 2, t * ip Z 3, t * ip Z 4] with hY
      have c : Continuous fun t => (Λ *ᵥ Y t) 0 := by
        simp only [hY, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val]; fun_prop
      have k := keep_sign c ?_ fun t ht e => ?_
      · have : Y 1 = ip Z := by funext i; fin_cases i <;> simp [hY]
        rwa [this] at k
      · simp [hY, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; positivity
      · have a := iso_form h (Y t) (Y t)
        have b : form .dS (Y t) (Y t) < 0 := by
          simp only [form, Space.sgn, hY, Matrix.cons_val, one_mul] at zn ⊢
          have t2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          nlinarith [mul_le_mul_of_nonneg_right t2 (sq_nonneg (ip Z 1)), mul_le_mul_of_nonneg_right t2 (sq_nonneg (ip Z 2)), mul_le_mul_of_nonneg_right t2 (sq_nonneg (ip Z 3)), mul_le_mul_of_nonneg_right t2 (sq_nonneg (ip Z 4))]
        rw [← a] at b
        simp only [form, Space.sgn, e, one_mul] at b
        nlinarith [mul_self_nonneg ((Λ *ᵥ Y t) 1), mul_self_nonneg ((Λ *ᵥ Y t) 2), mul_self_nonneg ((Λ *ᵥ Y t) 3), mul_self_nonneg ((Λ *ᵥ Y t) 4)]
    · change 0 < (mv Λ Z 0 * conj (mv Λ Z 4)).im
      have z0 : 0 < (Z 0 * conj (Z 4)).im := z.2.2
      have l0 : 0 < Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0 := h.2
      rw [im_mul_conj] at z0 ⊢
      set A : ℝ → Fin 5 → ℝ := fun t => ![rp Z 0, t * rp Z 1, t * rp Z 2, t * rp Z 3, rp Z 4] with hA
      set B : ℝ → Fin 5 → ℝ := fun t => ![ip Z 0, t * ip Z 1, t * ip Z 2, t * ip Z 3, ip Z 4] with hB
      have c : Continuous fun t => (Λ *ᵥ B t) 0 * (Λ *ᵥ A t) 4 - (Λ *ᵥ A t) 0 * (Λ *ᵥ B t) 4 := by
        simp only [hA, hB, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val]; fun_prop
      have k := keep_sign c ?_ fun t ht e => ?_
      · have a1 : A 1 = rp Z := by funext i; fin_cases i <;> simp [hA]
        have b1 : B 1 = ip Z := by funext i; fin_cases i <;> simp [hB]
        rw [a1, b1, ← mv_ip, ← mv_rp] at k
        exact k
      · simp only [hA, hB, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val, rp, ip]
        have := mul_pos l0 z0
        refine this.trans_eq ?_; ring
      · have neg : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a * (Λ *ᵥ A t) 0 + b * (Λ *ᵥ B t) 0 = 0 → a * (Λ *ᵥ A t) 4 + b * (Λ *ᵥ B t) 4 = 0 → False := fun a b n e0 e4 => by
          have p := plane_neg z.1 z.2.1 n
          have q : form .adS (a • A t + b • B t) (a • A t + b • B t) < 0 := by
            refine lt_of_le_of_lt ?_ p
            simp only [form, Space.sgn, hA, hB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
            have t2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
            nlinarith [mul_le_mul_of_nonneg_right t2 (sq_nonneg (a * rp Z 1 + b * ip Z 1)), mul_le_mul_of_nonneg_right t2 (sq_nonneg (a * rp Z 2 + b * ip Z 2)), mul_le_mul_of_nonneg_right t2 (sq_nonneg (a * rp Z 3 + b * ip Z 3))]
          rw [← iso_form h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at q
          simp only [form, Space.sgn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e4] at q
          nlinarith [mul_self_nonneg (a * (Λ *ᵥ A t) 1 + b * (Λ *ᵥ B t) 1), mul_self_nonneg (a * (Λ *ᵥ A t) 2 + b * (Λ *ᵥ B t) 2), mul_self_nonneg (a * (Λ *ᵥ A t) 3 + b * (Λ *ᵥ B t) 3)]
        by_cases n0 : (Λ *ᵥ B t) 0 ≠ 0 ∨ -(Λ *ᵥ A t) 0 ≠ 0
        · exact neg _ _ n0 (by ring) (by linarith)
        · push Not at n0
          by_cases n4 : (Λ *ᵥ B t) 4 ≠ 0 ∨ -(Λ *ᵥ A t) 4 ≠ 0
          · exact neg _ _ n4 (by linarith) (by ring)
          · push Not at n4
            exact neg 1 0 (Or.inl one_ne_zero) (by linarith [n0.2]) (by linarith [n4.2])

end DSTriviality.Mink
