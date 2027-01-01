import DSTriviality.Fock

/-!
# Unitary representations of the circle on a Hilbert space

`Circ V`: a strongly continuous unitary group `V t` with period `2π`.  `Pr V n` is the projection onto the vectors with `V t x = e^{int} x`, given by the Fourier coefficient
`(2π)⁻¹ ∫ e^{-int} V t dt`.  These projections are orthogonal and sum to one (`Circ.hasSum`), and `Dg V a = ∑ a n • Pr V n` is the operator with the eigenvalues `a n`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A strongly continuous unitary group with period `2π`. -/
structure Circ (V : ℝ → H →L[ℂ] H) : Prop where
  one : V 0 = 1
  add : ∀ s t, V (s + t) = V s * V t
  iso : ∀ t x y, inner ℂ (V t x) (V t y) = inner ℂ x y
  per : V (2 * Real.pi) = 1
  cont : ∀ x, Continuous fun t => V t x

/-- `e^{int}`. -/
noncomputable def ex (n : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * n * t)

lemma ex_cont (n : ℤ) : Continuous (ex n) := by unfold ex; fun_prop
lemma ex_norm (n : ℤ) (t : ℝ) : ‖ex n t‖ = 1 := by
  rw [ex, show Complex.I * n * t = ((n * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
lemma ex_add (n : ℤ) (s t : ℝ) : ex n (s + t) = ex n s * ex n t := by simp only [ex, ← Complex.exp_add]; congr 1; push_cast; ring
lemma ex_zero (n : ℤ) : ex n 0 = 1 := by simp [ex]
lemma ex_mul (n m : ℤ) (t : ℝ) : ex n t * ex m t = ex (n + m) t := by simp only [ex, ← Complex.exp_add]; congr 1; push_cast; ring
lemma ex_zl (t : ℝ) : ex 0 t = 1 := by simp [ex]
lemma ex_per (n : ℤ) : ex n (2 * Real.pi) = 1 := by
  rw [ex, show Complex.I * n * ((2 * Real.pi : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I n
lemma ex_conj (n : ℤ) (t : ℝ) : conj (ex n t) = ex n (-t) := by
  rw [ex, ex, ← Complex.exp_conj]; congr 1; simp
lemma ex_neg (n : ℤ) (t : ℝ) : ex n (-t) = ex (-n) t := by unfold ex; congr 1; push_cast; ring
lemma ex_periodic (n : ℤ) : Function.Periodic (ex n) (2 * Real.pi) := fun t => by rw [ex_add, ex_per, mul_one]

lemma ex_int (n : ℤ) : ∫ t in (0 : ℝ)..2 * Real.pi, ex n t = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [ex]
  · have c : (Complex.I * n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) c
    simp only [ex]
    rw [this]
    have e := ex_per n
    unfold ex at e
    rw [e]; simp

/-- The Fourier coefficient, as a vector. -/
noncomputable def fo (V : ℝ → H →L[ℂ] H) (n : ℤ) (x : H) : H := ((2 * Real.pi)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t • V t x

/-- The projection onto the vectors with `V t x = e^{int} x`. -/
noncomputable def Pr (V : ℝ → H →L[ℂ] H) (n : ℤ) : H →L[ℂ] H := open Classical in
  if h : ∃ A : H →L[ℂ] H, ∀ x, A x = fo V n x then h.choose else 0

variable {V : ℝ → H →L[ℂ] H} (C : Circ V)
include C

lemma Circ.norm (t : ℝ) (x : H) : ‖V t x‖ = ‖x‖ := by
  have := C.iso t x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast this)

lemma Circ.ii (n : ℤ) (x : H) (a b : ℝ) : IntervalIntegrable (fun t => ex (-n) t • V t x) volume a b := ((ex_cont _).smul (C.cont x)).intervalIntegrable _ _

lemma Circ.Pr_ap (n : ℤ) (x : H) : Pr V n x = fo V n x := by
  have h : ∃ A : H →L[ℂ] H, ∀ x, A x = fo V n x := by
    refine ⟨LinearMap.mkContinuous { toFun := fo V n, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ } 1 fun x => ?_, fun x => rfl⟩
    · simp only [fo, map_add, smul_add]
      rw [intervalIntegral.integral_add (C.ii n x _ _) (C.ii n y _ _), smul_add]
    · simp only [fo, map_smul, RingHom.id_apply]
      rw [smul_comm r]
      congr 1
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun t _ => smul_comm (ex (-n) t) r (V t x)
    · have pi0 := Real.pi_pos
      have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (f := fun t : ℝ => ex (-n) t • V t x) (C := ‖x‖) fun t _ => by
        rw [norm_smul, ex_norm, one_mul, C.norm]
      rw [sub_zero, abs_of_pos (by positivity)] at b
      change ‖fo V n x‖ ≤ _
      rw [fo, norm_smul, Real.norm_of_nonneg (by positivity), one_mul, inv_mul_le_iff₀ (by positivity), mul_comm (2 * Real.pi)]
      exact b
  unfold Pr
  rw [dite_eq_left h]; exact h.choose_spec x

lemma Circ.inner_Pr (n : ℤ) (x y : H) [CompleteSpace H] : inner ℂ y (Pr V n x) = ((2 * Real.pi)⁻¹ : ℝ) * ∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t * inner ℂ y (V t x) := by
  have := (innerSL ℂ y).intervalIntegral_comp_comm (C.ii n x 0 (2 * Real.pi))
  simp only [innerSL_apply_apply, inner_smul_right] at this
  rw [C.Pr_ap, fo, ← Complex.coe_smul, inner_smul_right, ← this]

lemma Circ.periodic (x : H) : ∀ t, V (t + 2 * Real.pi) x = V t x := fun t => by
  rw [C.add, C.per, mul_one]

lemma Circ.V_Pr [CompleteSpace H] (n : ℤ) (s : ℝ) (x : H) : V s (Pr V n x) = ex n s • Pr V n x := by
  rw [C.Pr_ap, fo, (V s).map_smul_of_tower, smul_comm (ex n s)]
  congr 1
  rw [← (V s).intervalIntegral_comp_comm (C.ii n x _ _), ← intervalIntegral.integral_smul]
  set g : ℝ → H := fun t => ex n s • ex (-n) t • V t x with hg
  have gp : Function.Periodic g (2 * Real.pi) := fun t => by simp only [hg]; rw [ex_periodic, C.periodic x t]
  have e : ∀ t, V s (ex (-n) t • V t x) = g (t + s) := fun t => by
    have : V (t + s) x = V s (V t x) := by rw [add_comm, C.add]; rfl
    simp only [hg, this, map_smul, smul_smul]
    congr 1
    rw [ex_add, ← ex_neg n s, mul_comm (ex (-n) t), ← mul_assoc, ← ex_add, add_neg_cancel, ex_zero, one_mul]
  simp only [e]
  rw [intervalIntegral.integral_comp_add_right]
  have := gp.intervalIntegral_add_eq (0 + s) 0
  rw [zero_add] at this ⊢
  rw [add_comm (2 * Real.pi) s, this, zero_add]

lemma Circ.Pr_eig {n : ℤ} {x : H} (h : ∀ t, V t x = ex n t • x) (m : ℤ) [CompleteSpace H] : Pr V m x = if n = m then x else 0 := by
  have pi0 := Real.pi_pos
  rw [C.Pr_ap, fo]
  simp only [h, smul_smul, ex_mul]
  rw [intervalIntegral.integral_smul_const, ex_int]
  by_cases k : n = m
  · subst k
    rw [ite_eq_left (by ring), ite_eq_left rfl, Complex.coe_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · rw [ite_eq_right (by omega), ite_eq_right k, zero_smul, smul_zero]

lemma Circ.Pr_Pr [CompleteSpace H] (n m : ℤ) (x : H) : Pr V m (Pr V n x) = if n = m then Pr V n x else 0 := C.Pr_eig (fun t => C.V_Pr n t x) m

lemma Circ.adj (t : ℝ) (x y : H) : inner ℂ (V t x) y = inner ℂ x (V (-t) y) := by
  rw [← C.iso t x (V (-t) y)]
  change _ = inner ℂ _ ((V t * V (-t)) y)
  rw [← C.add, add_neg_cancel, C.one]; rfl

lemma Circ.Pr_symm [CompleteSpace H] (n : ℤ) (x y : H) : inner ℂ (Pr V n x) y = inner ℂ x (Pr V n y) := by
  rw [← inner_conj_symm, C.inner_Pr, C.inner_Pr, map_mul, Complex.conj_ofReal]
  congr 1
  have a : conj (∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t * inner ℂ y (V t x)) = ∫ t in (0 : ℝ)..2 * Real.pi, conj (ex (-n) t * inner ℂ y (V t x)) := by
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity), integral_conj]
  rw [a]
  set g : ℝ → ℂ := fun t => ex (-n) t * inner ℂ x (V t y) with hg
  have gp : Function.Periodic g (2 * Real.pi) := fun t => by simp only [hg]; rw [ex_periodic, C.periodic y t]
  have e : ∀ t, conj (ex (-n) t * inner ℂ y (V t x)) = g (-t) := fun t => by
    simp only [hg]
    rw [map_mul, ex_conj, inner_conj_symm, C.adj]
  simp only [e]
  rw [intervalIntegral.integral_comp_neg]
  have := gp.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_add_cancel, zero_add] at this
  rw [neg_zero, this]

lemma Circ.orth [CompleteSpace H] {n m : ℤ} (h : n ≠ m) (x y : H) : inner ℂ (Pr V n x) (Pr V m y) = 0 := by
  rw [C.Pr_symm, C.Pr_Pr, ite_eq_right (Ne.symm h), inner_zero_right]

/-- A vector with vanishing Fourier coefficients is zero. -/
lemma Circ.uniq [CompleteSpace H] {x : H} (h : ∀ n, Pr V n x = 0) : x = 0 := by
  have pi0 := Real.pi_pos
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have gp : Function.Periodic (fun t => inner ℂ x (V t x)) (2 * Real.pi) := fun t => by simp only [C.periodic x t]
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨gp.lift, continuous_coinduced_dom.2 (continuous_const.inner (C.cont x))⟩
  have Fc : ∀ t : ℝ, F (t : AddCircle (2 * Real.pi)) = inner ℂ x (V t x) := fun t => gp.lift_coe t
  have piC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
  have z : ∀ n, AddCircle.fourierCoeff F n = 0 := fun n => by
    have a := C.inner_Pr n x x
    rw [h, inner_zero_right] at a
    have b : ∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t * inner ℂ x (V t x) = 0 := (mul_eq_zero.1 a.symm).resolve_left (by exact_mod_cast (by positivity : (2 * Real.pi)⁻¹ ≠ 0))
    have c : ∫ t in (0 : ℝ)..0 + 2 * Real.pi, AddCircle.fourier (-n) (t : AddCircle (2 * Real.pi)) • F t = 0 := by
      rw [← b, zero_add]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have d : AddCircle.fourier (-n) (t : AddCircle (2 * Real.pi)) = ex (-n) t := by
        rw [AddCircle.fourier_coe_apply, ex]; congr 1
        push_cast; field_simp
      simp only [Fc, d, smul_eq_mul]
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, c, smul_zero]
  have s := AddCircle.hasSum_fourier_series_apply_of_summable (f := F) (by rw [show AddCircle.fourierCoeff F = fun _ => 0 from funext z]; exact summable_zero) ((0 : ℝ) : AddCircle (2 * Real.pi))
  simp only [z, zero_smul] at s
  rw [Fc, C.one] at s
  exact inner_self_eq_zero.1 (s.unique hasSum_zero)

lemma Circ.ext [CompleteSpace H] {x y : H} (h : ∀ n, Pr V n x = Pr V n y) : x = y := sub_eq_zero.1 (C.uniq fun n => by rw [map_sub, h, sub_self])

/-- The eigenspaces. -/
def Eg (V : ℝ → H →L[ℂ] H) (n : ℤ) : Submodule ℂ H where
  carrier := {x | ∀ t, V t x = ex n t • x}
  add_mem' h k t := by rw [map_add, h t, k t, smul_add]
  zero_mem' t := by rw [map_zero, smul_zero]
  smul_mem' c x h t := by rw [map_smul, h t, smul_comm]

lemma Circ.mem_Eg [CompleteSpace H] {n : ℤ} {x : H} : x ∈ Eg V n ↔ Pr V n x = x :=
  ⟨fun h => by rw [C.Pr_eig h, ite_eq_left rfl], fun h t => by rw [← h]; exact C.V_Pr n t x⟩

lemma Circ.fam [CompleteSpace H] : OrthogonalFamily ℂ (fun n => Eg V n) fun n => (Eg V n).subtypeₗᵢ := fun n m h x y => by
  have a := C.mem_Eg.1 x.2
  have b := C.mem_Eg.1 y.2
  change inner ℂ (x : H) (y : H) = 0
  rw [← a, ← b]; exact C.orth h _ _

/-- The component in the eigenspace. -/
noncomputable def Circ.cp [CompleteSpace H] (n : ℤ) (x : H) : Eg V n := ⟨Pr V n x, fun t => C.V_Pr n t x⟩

/-- **Bessel's inequality.** -/
lemma Circ.bessel [CompleteSpace H] (x : H) (s : Finset ℤ) : ∑ n ∈ s, ‖Pr V n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have a : ‖∑ n ∈ s, Pr V n x‖ ^ 2 = ∑ n ∈ s, ‖Pr V n x‖ ^ 2 := C.fam.norm_sum (fun n => C.cp n x) s
  set z := ∑ n ∈ s, Pr V n x with hz
  have b : inner ℂ x z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [a, hz, inner_sum]; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have := C.Pr_symm n x (Pr V n x)
    rw [C.Pr_Pr, ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at this
    exact this.symm
  have c := norm_inner_le_norm (𝕜 := ℂ) x z
  rw [b, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at c
  rw [← a]
  by_cases h : ‖z‖ = 0
  · rw [h, zero_pow two_ne_zero]; positivity
  · have h : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    exact pow_le_pow_left₀ h.le (le_of_mul_le_mul_right (by rw [← pow_two]; exact c) h) 2

lemma Circ.sq_sum [CompleteSpace H] (x : H) : Summable fun n => ‖Pr V n x‖ ^ 2 := summable_of_sum_le (fun _ => by positivity) (C.bessel x)

/-! ### Diagonal operators -/

lemma Circ.dg_sum [CompleteSpace H] {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (x : H) : Summable fun n => a n • Pr V n x := by
  refine (C.fam.summable_iff_norm_sq_summable fun n => a n • C.cp n x).2 ((C.sq_sum x).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_)
  rw [norm_smul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (ha n))

/-- The operator with the eigenvalues `a n`. -/
noncomputable def Dg (V : ℝ → H →L[ℂ] H) (a : ℤ → ℂ) : H →L[ℂ] H := open Classical in
  if h : ∃ A : H →L[ℂ] H, ∀ x, HasSum (fun n => a n • Pr V n x) (A x) then h.choose else 0

/-- `Σ |P_n x|² = |x|²` in the form of a bound for diagonal operators. -/
lemma Circ.dg_le [CompleteSpace H] {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (x : H) : ‖∑' n, a n • Pr V n x‖ ≤ ‖x‖ := by
  refine le_of_tendsto' (C.dg_sum ha x).hasSum.norm fun s => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have := C.fam.norm_sum (fun n => a n • C.cp n x) s
  change ‖∑ n ∈ s, a n • Pr V n x‖ ^ 2 = _ at this
  rw [this]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (C.bessel x s)
  rw [norm_smul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (ha n))

lemma Circ.Dg_hs [CompleteSpace H] {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (x : H) : HasSum (fun n => a n • Pr V n x) (Dg V a x) := by
  have h : ∃ A : H →L[ℂ] H, ∀ x, HasSum (fun n => a n • Pr V n x) (A x) := by
    refine ⟨LinearMap.mkContinuous { toFun := fun x => ∑' n, a n • Pr V n x, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ } 1 fun x => ?_, fun x => (C.dg_sum ha x).hasSum⟩
    · simp only [map_add, smul_add]; exact (C.dg_sum ha x).tsum_add (C.dg_sum ha y)
    · simp only [map_smul, RingHom.id_apply, smul_comm _ r]; exact (C.dg_sum ha x).tsum_const_smul r
    · rw [one_mul]; exact C.dg_le ha x
  unfold Dg
  rw [dite_eq_left h]; exact h.choose_spec x

lemma Circ.Dg_le [CompleteSpace H] {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (x : H) : ‖Dg V a x‖ ≤ ‖x‖ := by rw [← (C.Dg_hs ha x).tsum_eq]; exact C.dg_le ha x

lemma Circ.Pr_Dg [CompleteSpace H] {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (m : ℤ) (x : H) : Pr V m (Dg V a x) = a m • Pr V m x := by
  have := (C.Dg_hs ha x).mapL (Pr V m)
  refine this.unique ?_
  have e : ∀ n, Pr V m (a n • Pr V n x) = if n = m then a m • Pr V m x else 0 := fun n => by
    rw [map_smul, C.Pr_Pr]
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  simp only [e]
  exact hasSum_ite_eq m _

/-- **The vectors are the sums of their components.** -/
lemma Circ.hasSum [CompleteSpace H] (x : H) : HasSum (fun n => Pr V n x) x := by
  have a1 : ∀ n : ℤ, ‖(1 : ℂ)‖ ≤ 1 := fun _ => by simp
  have h := C.Dg_hs (a := fun _ => 1) a1 x
  simp only [one_smul] at h
  have : Dg V (fun _ => 1) x = x := C.ext fun m => by rw [C.Pr_Dg a1, one_smul]
  rwa [this] at h

lemma Circ.V_hs [CompleteSpace H] (t : ℝ) (x : H) : HasSum (fun n => ex n t • Pr V n x) (V t x) := by
  have := (C.hasSum x).mapL (V t)
  simpa only [C.V_Pr] using this

lemma Circ.hilbert [CompleteSpace H] (x : H) : HasSum (fun n => ‖Pr V n x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := ((C.hasSum x).mapL (innerSL ℂ x)).mapL Complex.reCLM
  have e : ∀ n, Complex.reCLM (innerSL ℂ x (Pr V n x)) = ‖Pr V n x‖ ^ 2 := fun n => by
    have := C.Pr_symm n x (Pr V n x)
    rw [C.Pr_Pr, ite_eq_left rfl] at this
    rw [innerSL_apply_apply, ← this]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [e] at h
  have e : Complex.reCLM (innerSL ℂ x x) = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rwa [e] at h

/-- The span of the eigenvectors is dense. -/
lemma Circ.eig_dense [CompleteSpace H] : Dense (Submodule.span ℂ {y | ∃ n x, y = Pr V n x} : Set H) := fun x => by
  refine mem_closure_of_tendsto (C.hasSum x) (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨n, x, rfl⟩

/-- Diagonal operators converge strongly if the eigenvalues converge. -/
lemma Circ.Dg_tendsto [CompleteSpace H] {Y : Type*} {l : Filter Y} {a : Y → ℤ → ℂ} {b : ℤ → ℂ} (ha : ∀ y n, ‖a y n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (h : ∀ n x, Pr V n x ≠ 0 → Tendsto (fun y => a y n) l (𝓝 (b n))) (x : H) : Tendsto (fun y => Dg V (a y) x) l (𝓝 (Dg V b x)) := by
  refine DSTriviality.Mink.strong_tot C.eig_dense (fun y => C.Dg_le (ha y)) (C.Dg_le hb) ?_ x
  rintro _ ⟨n, x, rfl⟩
  have e : ∀ c : ℤ → ℂ, (∀ n, ‖c n‖ ≤ 1) → Dg V c (Pr V n x) = c n • Pr V n x := fun c hc => C.ext fun m => by
    rw [C.Pr_Dg hc, C.Pr_Pr, map_smul, C.Pr_Pr]
    split_ifs with h
    · rw [h]
    · rw [smul_zero, smul_zero]
  simp only [e _ (ha _), e _ hb]
  by_cases z : Pr V n x = 0
  · simp only [z, smul_zero]; exact tendsto_const_nhds
  · exact (h n x z).smul_const _

end RealTime.Spec
