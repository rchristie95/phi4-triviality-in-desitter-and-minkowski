module

public import DSTriviality.CurvPart

/-!
# Positive energy in anti-de Sitter space

`U(clock t)` is `2π`-periodic, and the two-point function is `q^Δ h(q)` with `q = e^{it}` and `h` holomorphic in the unit disc.  So its Fourier coefficients of order less than `Δ` vanish (`energy_ker`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

/-- The two rotating coordinates. -/
def up (Z : Fin 5 → ℂ) : ℂ := Z 0 + Complex.I * Z 4
def um (Z : Fin 5 → ℂ) : ℂ := Z 0 - Complex.I * Z 4

lemma up_sq (Z : Fin 5 → ℂ) : Complex.normSq (up Z) = Complex.normSq (Z 0) + Complex.normSq (Z 4) + 2 * (Z 0 * conj (Z 4)).im := by
  simp [up, Complex.normSq_apply]; ring
lemma um_sq (Z : Fin 5 → ℂ) : Complex.normSq (um Z) = Complex.normSq (Z 0) + Complex.normSq (Z 4) - 2 * (Z 0 * conj (Z 4)).im := by
  simp [um, Complex.normSq_apply]; ring

/-- The domain in these coordinates. -/
lemma tube_iff (Z : Fin 5 → ℂ) : Tube .adS Z ↔ formC .adS Z Z = Space.adS.sgn ∧ 1 + (Complex.normSq (Z 1) + Complex.normSq (Z 2) + Complex.normSq (Z 3)) < (Complex.normSq (up Z) + Complex.normSq (um Z)) / 2 ∧
    Complex.normSq (um Z) < Complex.normSq (up Z) := by
  unfold Tube
  refine and_congr_right fun h => ?_
  have h' := congrArg Complex.re h
  rw [up_sq, um_sq]
  simp only [formC, Space.sgn, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h'
  refine and_congr ?_ ?_
  · simp only [form, Space.sgn, Complex.normSq_apply]
    constructor <;> intro k <;> linarith
  · change 0 < (Z 0 * conj (Z 4)).im ↔ _
    constructor <;> intro k <;> linarith

/-- The point `Z` moved by the complex angle with `e^{it} = q`. -/
noncomputable def mq (q : ℂ) (Z : Fin 5 → ℂ) : Fin 5 → ℂ := ![(q⁻¹ * up Z + q * um Z) / 2, Z 1, Z 2, Z 3, (q⁻¹ * up Z - q * um Z) / (2 * Complex.I)]

lemma mq_up (q : ℂ) (Z) : up (mq q Z) = q⁻¹ * up Z := by
  simp only [up, mq, Matrix.cons_val]; generalize q⁻¹ = p; field_simp [Complex.I_ne_zero]; ring
lemma mq_um (q : ℂ) (Z) : um (mq q Z) = q * um Z := by
  simp only [um, mq, Matrix.cons_val]; generalize q⁻¹ = p; field_simp [Complex.I_ne_zero]; ring

lemma mq_form {q : ℂ} (q0 : q ≠ 0) (Z) : formC .adS (mq q Z) (mq q Z) = formC .adS Z Z := by
  simp only [formC, mq, Matrix.cons_val, up, um, Space.sgn]
  have := Complex.I_sq
  field_simp
  push_cast
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

lemma mq_tube {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ ≤ 1) {Z : Fin 5 → ℂ} (h : Tube .adS Z) : Tube .adS (mq q Z) := by
  rw [tube_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  set u := Complex.normSq (up Z)
  set v := Complex.normSq (um Z) with hv
  set r := Complex.normSq q with hr
  have r0 : 0 < r := Complex.normSq_pos.2 q0
  have r1 : r ≤ 1 := by rw [hr, Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) q1
  have v0 : 0 ≤ v := Complex.normSq_nonneg _
  rw [mq_form q0, mq_up, mq_um, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv]
  have e : 1 ≤ r⁻¹ := (one_le_inv₀ r0).2 r1
  have re : r * r⁻¹ = 1 := mul_inv_cancel₀ r0.ne'
  have k : u + v ≤ r⁻¹ * u + r * v := by nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 h3.le), mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 h3.le), mul_nonneg (mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 e)) v0]
  refine ⟨h1, ?_, ?_⟩
  · change 1 + (Complex.normSq (Z 1) + Complex.normSq (Z 2) + Complex.normSq (Z 3)) < _; linarith
  · change r * v < r⁻¹ * u; nlinarith

lemma mq_clock (t : ℝ) (Z) : mv (clock t) Z = mq (Complex.exp (Complex.I * t)) Z := by
  have a : Complex.exp (Complex.I * t) = Complex.cos t + Complex.sin t * Complex.I := by rw [mul_comm, Complex.exp_mul_I]
  have b : (Complex.exp (Complex.I * t))⁻¹ = Complex.cos t - Complex.sin t * Complex.I := by
    rw [← Complex.exp_neg, show -(Complex.I * t) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have I2 := Complex.I_sq
  have mm : mq (Complex.exp (Complex.I * t)) Z = ![((Complex.cos t - Complex.sin t * Complex.I) * up Z + (Complex.cos t + Complex.sin t * Complex.I) * um Z) / 2, Z 1, Z 2, Z 3,
      ((Complex.cos t - Complex.sin t * Complex.I) * up Z - (Complex.cos t + Complex.sin t * Complex.I) * um Z) / (2 * Complex.I)] := by
    unfold mq; rw [b, a]
  rw [mm]
  funext i
  fin_cases i
  · simp [mv, clock, up, um, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    linear_combination (Complex.sin t * Z 4) * I2
  · simp [mv, clock, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · simp [mv, clock, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · simp [mv, clock, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · simp [mv, clock, up, um, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    field_simp [Complex.I_ne_zero]
    ring

/-- The numerators of `1 + b` and `b - 1`. -/
noncomputable def pq (V Z : Fin 5 → ℂ) (s q : ℂ) : ℂ := -(up Z * conj (up V)) / 2 + (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3) + s) * q - um Z * conj (um V) / 2 * q ^ 2

lemma pq_eq (V Z : Fin 5 → ℂ) (s : ℂ) {q : ℂ} (q0 : q ≠ 0) : pq V Z s q = q * (formC .adS (mq q Z) (bar V) + s) := by
  simp only [pq, formC, mq, bar, Matrix.cons_val, Space.sgn, up, um, map_add, map_sub, map_mul, Complex.conj_I]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

lemma pq_ne {V Z : Fin 5 → ℂ} (hV : Tube .adS V) (hZ : Tube .adS Z) {q : ℂ} (q1 : ‖q‖ ≤ 1) : pq V Z 1 q ≠ 0 ∧ pq V Z (-1) q ≠ 0 := by
  by_cases q0 : q = 0
  · have z : ∀ {Z}, Tube .adS Z → up Z ≠ 0 := fun {Z} h k => by
      have := ((tube_iff Z).1 h).2.2
      rw [k, map_zero] at this; exact absurd this (not_lt.2 (Complex.normSq_nonneg _))
    have : up Z * conj (up V) ≠ 0 := mul_ne_zero (z hZ) ((map_ne_zero _).2 (z hV))
    subst q0
    constructor <;> simpa [pq] using this
  · have T := mq_tube q0 q1 hZ
    have a := ker_ne hV T
    have b := ker_ne hV (iso_tube neg_isom T)
    rw [mv_neg] at b
    rw [pq_eq V Z _ q0, pq_eq V Z _ q0]
    refine ⟨mul_ne_zero q0 fun h => a ?_, mul_ne_zero q0 fun h => b ?_⟩
    · change _ - formC .adS _ (bar V) = 0
      simp only [Space.sgn]; push_cast; linear_combination -h
    · have : formC .adS (fun i => -mq q Z i) (cj V) = -formC .adS (mq q Z) (bar V) := by simp only [formC, cj, bar]; ring
      rw [this]; simp only [Space.sgn]; push_cast; linear_combination h

/-- Fourier coefficients of a power series. -/
lemma fourier_zero {h : ℂ → ℂ} (c : ∀ q, ‖q‖ ≤ 1 → ContinuousAt h q ∧ DifferentiableAt ℂ h q) {Δ n : ℤ} (hn : n < Δ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * (Complex.exp (Complex.I * t) ^ Δ * h (Complex.exp (Complex.I * t))) = 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Δ - n - 1 by omega)
  have z : (∮ q in C(0, 1), q ^ m * h q) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one Set.countable_empty (fun q hq => ?_) fun q hq => ?_
    · exact ((continuousAt_id.pow m).mul (c q (by simpa using hq)).1).continuousWithinAt
    · exact (differentiableAt_id.pow m).mul (c q (by have := hq.1; simp at this; exact this.le)).2
  have : ∀ t : ℝ, Complex.exp (-(Complex.I * n * t)) * (Complex.exp (Complex.I * t) ^ Δ * h (Complex.exp (Complex.I * t))) = (-Complex.I) * (deriv (circleMap 0 1) t • ((circleMap 0 1 t) ^ m * h (circleMap 0 1 t))) := fun t => by
    have e : circleMap 0 1 t = Complex.exp (Complex.I * t) := by simp [circleMap, mul_comm]
    have p : Complex.exp (-(Complex.I * n * t)) * Complex.exp (Complex.I * t) ^ Δ = Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t) ^ m := by
      rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have : (Δ : ℂ) = m + n + 1 := by exact_mod_cast (by omega : Δ = m + n + 1)
      rw [this]; ring
    rw [deriv_circleMap, e, smul_eq_mul, ← mul_assoc (Complex.exp (-_)), p]
    linear_combination (Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t) ^ m * h (Complex.exp (Complex.I * t))) * Complex.I_sq
  simp only [this]
  rw [intervalIntegral.integral_const_mul]
  rw [circleIntegral] at z
  rw [z, mul_zero]

variable {N σ : ℝ}

/-- **The energies.**  `Δ = 1` in general, `Δ = 2` for `σ = 1`. -/
theorem energy_ker {V Z : Fin 5 → ℂ} (hV : Tube .adS V) (hZ : Tube .adS Z) {Δ n : ℤ} (hΔ : Δ = 1 ∨ (Δ = 2 ∧ σ = 1)) (hn : n < Δ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * ws N σ .adS (formC .adS (mv (clock t) Z) (bar V)) = 0 := by
  have en : ∀ t : ℝ, ‖Complex.exp (Complex.I * t)‖ = 1 := fun t => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have pc : ∀ s : ℂ, Differentiable ℂ (pq V Z s) := fun s => by unfold pq; fun_prop
  have key : ∀ t : ℝ, ws N σ .adS (formC .adS (mv (clock t) Z) (bar V)) = Complex.exp (Complex.I * t) * ((σ / pq V Z (-1) (Complex.exp (Complex.I * t)) - 1 / pq V Z 1 (Complex.exp (Complex.I * t))) / (8 * Real.pi ^ 2 * N)) := fun t => by
    have q0 := Complex.exp_ne_zero (Complex.I * t)
    have n := pq_ne hV hZ (en t).le
    rw [pq_eq V Z _ q0, pq_eq V Z _ q0] at n ⊢
    rw [mq_clock]
    set b := formC .adS (mq (Complex.exp (Complex.I * t)) Z) (bar V)
    have n1 := right_ne_zero_of_mul n.1
    have n2 := right_ne_zero_of_mul n.2
    simp only [ws, wight, Space.sgn]; push_cast
    rw [show (-1 - b : ℂ) = -(b + 1) by ring, show (-1 - -b : ℂ) = b + -1 by ring]
    by_cases N0 : N = 0
    · simp [N0]
    have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast N0
    have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
    ring
  rcases hΔ with rfl | ⟨rfl, rfl⟩
  · rw [← fourier_zero (h := fun q => (σ / pq V Z (-1) q - 1 / pq V Z 1 q) / (8 * Real.pi ^ 2 * N)) (fun q hq => ?_) hn]
    · simp only [key, zpow_one]
    · have n := pq_ne hV hZ hq
      have d : DifferentiableAt ℂ (fun q => (σ / pq V Z (-1) q - 1 / pq V Z 1 q) / (8 * Real.pi ^ 2 * N)) q := (((differentiableAt_const _).div (pc _ q) n.2).sub ((differentiableAt_const _).div (pc _ q) n.1)).div_const _
      exact ⟨d.continuousAt, d⟩
  · rw [← fourier_zero (h := fun q => 2 / (pq V Z (-1) q * pq V Z 1 q) / (8 * Real.pi ^ 2 * N)) (fun q hq => ?_) hn]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [key t]
      have n := pq_ne hV hZ (en t).le
      have d : pq V Z 1 (Complex.exp (Complex.I * t)) - pq V Z (-1) (Complex.exp (Complex.I * t)) = 2 * Complex.exp (Complex.I * t) := by unfold pq; ring
      generalize Complex.exp (Complex.I * t) = q at n d ⊢
      generalize pq V Z 1 q = A at n d ⊢
      generalize pq V Z (-1) q = B at n d ⊢
      have f : ((1 : ℝ) : ℂ) / B - 1 / A = 2 * q / (B * A) := by rw [Complex.ofReal_one, div_sub_div _ _ n.2 n.1, one_mul, mul_one, d]
      rw [f, show (q : ℂ) ^ (2 : ℤ) = q ^ 2 from zpow_ofNat q 2]; ring
    · have n := pq_ne hV hZ hq
      have d : DifferentiableAt ℂ (fun q => 2 / (pq V Z (-1) q * pq V Z 1 q) / (8 * Real.pi ^ 2 * N)) q := ((differentiableAt_const _).div ((pc _ q).mul (pc _ q)) (mul_ne_zero n.2 n.1)).div_const _
      exact ⟨d.continuousAt, d⟩

end DSTriviality.Mink
