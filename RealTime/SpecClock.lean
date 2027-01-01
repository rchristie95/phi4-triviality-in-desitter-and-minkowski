import RealTime.SpecStatement
import RealTime.SpecFock
import RealTime.SpecEnergy

/-!
# Time translations of anti-de Sitter space

`part_circ`, `part_ge`: on the one-particle space `t ↦ U (clock t)` is a unitary representation of the circle with energies `≥ Δ`.
`hit`: every integer `≥ Δ` is an energy of the one-particle space.  At the point `Z₀ = (3/2, i, 0, 0, -3i/2)` the two-point function is a power series with coefficients that are not zero.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality

lemma clock_zero : clock 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clock]

lemma clock_add (s t : ℝ) : clock (s + t) = clock s * clock t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clock, Matrix.mul_apply, Fin.sum_univ_five, Real.cos_add, Real.sin_add] <;> ring

lemma clock_per : clock (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clock]

lemma clock_cont' : Continuous clock := continuous_matrix fun i j => by
  fin_cases i <;> fin_cases j <;> simp [clock] <;> fun_prop

variable {W : ℂ → ℂ} {Δ : ℕ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}

section
variable (P : Particle .adS W Δ E k w U q)
include P

lemma part_isom (t : ℝ) : Isom .adS (clock t) := (P.energy rfl).1 t

lemma part_circ : Circ fun t => U (clock t) where
  one := by rw [clock_zero, P.U_one]
  add s t := by rw [clock_add]; exact ((P.U_mul _ _ (part_isom P s) (part_isom P t)).2).symm
  iso t := P.U_unitary _ (part_isom P t)
  per := by rw [clock_per, P.U_one]
  cont x := (P.U_cont x).comp (Continuous.subtype_mk clock_cont' (part_isom P))

lemma part_ge [CompleteSpace K] : Ge (fun t => U (clock t)) Δ := fun n hn x => by
  refine ext_inner_left ℂ fun y => ?_
  rw [(part_circ P).inner_Pr, inner_zero_right]
  have h := (P.energy rfl).2 y x n hn
  have e : ∀ t : ℝ, ex (-n) t = Complex.exp (-(Complex.I * n * t)) := fun t => by unfold ex; congr 1; push_cast; ring
  simp only [e]
  rw [h, mul_zero]
end

/-- Fourier coefficients of a power series. -/
lemma co_of_sum {a : ℕ → ℂ} (s : Summable fun m => ‖a m‖) {f : ℝ → ℂ} (h : ∀ t, HasSum (fun m => a m * ec t ^ m) (f t)) (n : ℕ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t * f t = ((2 * Real.pi : ℝ) : ℂ) * a n := by
  have pi0 := Real.pi_pos
  have H := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 2 * Real.pi) (f := fun m => (⟨fun t => ex (-n) t * (a m * ec t ^ m), (ex_cont _).mul (continuous_const.mul (ec_cont.pow _))⟩ : C(ℝ, ℂ))) (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) s
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, norm_mul, ex_norm, norm_pow, ec_norm, one_pow, one_mul, mul_one, le_refl])
  simp only [ContinuousMap.coe_mk] at H
  have e1 : ∀ m : ℕ, ∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t * (a m * ec t ^ m) = if m = n then ((2 * Real.pi : ℝ) : ℂ) * a m else 0 := fun m => by
    have : ∀ t, ex (-n) t * (a m * ec t ^ m) = a m * ex (-n + m) t := fun t => by rw [ec_pow, ← ex_mul]; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, ex_int]
    by_cases h : m = n
    · rw [ite_eq_left h, ite_eq_left (by omega), mul_comm]
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
  have e2 : ∀ t, ∑' m, ex (-n) t * (a m * ec t ^ m) = ex (-n) t * f t := fun t => ((h t).mul_left _).tsum_eq
  simp only [e1, e2] at H
  have := hasSum_ite_eq n (((2 * Real.pi : ℝ) : ℂ) * a n)
  refine H.unique ?_
  convert this using 2 with m
  split_ifs with h
  · rw [h]
  · rfl

/-- The point. -/
noncomputable def z0 : Fin 5 → ℂ := ![((3 / 2 : ℝ) : ℂ), Complex.I, 0, 0, ((-(3 / 2) : ℝ) : ℂ) * Complex.I]

lemma z0_tube : Tube .adS z0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [formC, z0, Matrix.cons_val, Space.sgn]; push_cast; linear_combination (1 - 9 / 4 : ℂ) * Complex.I_sq
  · simp only [form, z0, Matrix.cons_val, Space.sgn, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, Complex.zero_im]; norm_num
  · simp only [z0, Matrix.cons_val, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.im_ofReal_mul, mul_neg, Complex.neg_im, Complex.I_im]; norm_num

lemma z0_form (t : ℝ) : formC .adS (mv (clock t) z0) (bar z0) = 1 - 9 / 2 * (ec t)⁻¹ := by
  have b : (ec t)⁻¹ = Complex.cos t - Complex.sin t * Complex.I := by
    rw [ec, ← Complex.exp_neg, show -(Complex.I * t) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have I2 := Complex.I_sq
  rw [b]
  have c0 : mv (clock t) z0 0 = Complex.cos t * ((3 / 2 : ℝ) : ℂ) + Complex.sin t * (((-(3 / 2) : ℝ) : ℂ) * Complex.I) := by simp [mv, clock, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have c1 : mv (clock t) z0 1 = Complex.I := by simp [mv, clock, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have c4 : mv (clock t) z0 4 = -Complex.sin t * ((3 / 2 : ℝ) : ℂ) + Complex.cos t * (((-(3 / 2) : ℝ) : ℂ) * Complex.I) := by simp [mv, clock, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  rw [formC, c0, c1, c4]
  simp only [bar, z0, Matrix.cons_val, map_mul, Complex.conj_ofReal, Complex.conj_I, map_zero, mul_zero, add_zero, Space.sgn]
  push_cast
  linear_combination (Complex.cos t * (9 / 4) - 1) * I2

/-- The coefficients: `α` belongs to `w1` and `β` to `w2`. -/
noncomputable def acof (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 9 / 2 * α
  | m + 2 => (4 / 9) ^ m * (α + β)

lemma acof_sum (α β : ℝ) : Summable fun m => ‖(acof α β m : ℂ)‖ := by
  refine (summable_nat_add_iff 2).1 ?_
  simp only [acof, Complex.norm_real, norm_mul, norm_pow]
  refine Summable.mul_right _ (summable_geometric_of_lt_one (norm_nonneg _) ?_)
  rw [Real.norm_of_nonneg (by norm_num)]; norm_num

lemma acof_hs (α β : ℝ) {q : ℂ} (hq : ‖q‖ ≤ 1) : HasSum (fun m => (acof α β m : ℂ) * q ^ m) ((α * (9 / 2 * q - q ^ 2) + β * q ^ 2) / (1 - 4 / 9 * q)) := by
  have l : ‖4 / 9 * q‖ < 1 := by
    rw [norm_mul]; have : ‖(4 / 9 : ℂ)‖ = 4 / 9 := by norm_num
    rw [this]; linarith
  have n : 1 - 4 / 9 * q ≠ 0 := fun h => by rw [sub_eq_zero.1 h |>.symm, norm_one] at l; exact lt_irrefl _ l
  refine (hasSum_nat_add_iff' 2).1 ?_
  have := ((hasSum_geometric_of_norm_lt_one l).mul_left (q ^ 2 * (α + β)))
  convert this using 1
  · funext m; simp only [acof]; push_cast; ring
  · have d : ∀ A B : ℂ, A / (1 - 4 / 9 * q) - B = (A - B * (1 - 4 / 9 * q)) * (1 - 4 / 9 * q)⁻¹ := fun A B => by rw [sub_mul, mul_assoc, mul_inv_cancel₀ n, mul_one, div_eq_mul_inv]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, acof]; rw [d]; push_cast; ring

/-- `α w1 + β w2`. -/
lemma w_series (hu : 0 < FlatTriviality.unit) (α β : ℝ) (t : ℝ) : α * w1 (1 - 9 / 2 * (ec t)⁻¹) + β * w2 (1 - 9 / 2 * (ec t)⁻¹)
    = (4 / 81 / (4 * Real.pi ^ 2 * FlatTriviality.unit) : ℝ) * ((α * (9 / 2 * ec t - ec t ^ 2) + β * ec t ^ 2) / (1 - 4 / 9 * ec t)) := by
  have q0 : ec t ≠ 0 := fun h => by have := ec_norm t; rw [h, norm_zero] at this; exact zero_ne_one this
  have n : 1 - 4 / 9 * ec t ≠ 0 := fun h => by
    have := congrArg norm (sub_eq_zero.1 h); rw [norm_mul, ec_norm] at this; norm_num at this
  have u0 : (FlatTriviality.unit : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  generalize ec t = q at *
  have b1 : (1 - 9 / 2 * q⁻¹) ^ 2 - 1 = 81 / 4 * (1 - 4 / 9 * q) / q ^ 2 := by field_simp; ring
  unfold w1 w2
  rw [b1]; push_cast; field_simp; ring

/-- **Every integer `≥ Δ` is an energy.** -/
theorem hit [CompleteSpace K] (P : Particle .adS W Δ E k w U q) (hu : 0 < FlatTriviality.unit) {α β : ℝ} (hW : ∀ b, W b = α * w1 b + β * w2 b) {n : ℕ} (hn : acof α β n ≠ 0) : Pr (fun t => U (clock t)) n (k z0) ≠ 0 := fun h => by
  have C := part_circ P
  have e := C.inner_Pr n (k z0) (k z0)
  rw [h, inner_zero_right] at e
  have pi0 := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 / 81 / (4 * Real.pi ^ 2 * FlatTriviality.unit) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  have f : ∀ t, HasSum (fun m => ((c : ℂ) * acof α β m) * ec t ^ m) (inner ℂ (k z0) (U (clock t) (k z0))) := fun t => by
    obtain ⟨T, u⟩ := P.U_k _ _ (part_isom P t) z0_tube
    rw [u, P.k_inner _ _ z0_tube T, z0_form, hW, w_series hu, ← hc]
    simpa only [mul_assoc] using (acof_hs α β (ec_norm t).le).mul_left (c : ℂ)
  have s : Summable fun m => ‖(c : ℂ) * acof α β m‖ := by simp only [norm_mul]; exact (acof_sum α β).mul_left _
  rw [co_of_sum s f] at e
  refine hn ?_
  have : ((2 * Real.pi)⁻¹ : ℝ) * (((2 * Real.pi : ℝ) : ℂ) * ((c : ℂ) * acof α β n)) = ((c * acof α β n : ℝ) : ℂ) := by
    push_cast; have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
    field_simp
  rw [this] at e
  exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 e.symm)).resolve_left c0

end RealTime.Spec
