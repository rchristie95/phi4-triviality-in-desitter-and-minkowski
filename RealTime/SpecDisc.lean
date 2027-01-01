import RealTime.SpecCircle
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Representations of the circle with positive energy extend to the disc

If the eigenvalues `e^{int}` of `V t` have `n ≥ Δ ≥ 0`, then `Sm V q = ∑ q^n Pr V n` is a contraction for `|q| ≤ 1`, equal to `V t` for `q = e^{it}`, and its matrix elements are `q^Δ` times
functions that are holomorphic in the disc and continuous on the closed disc.  On the Fock space the eigenvalues are `0`, with the vacuum as the only eigenvector, and `n ≥ Δ`.
-/

open Filter Topology MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- No eigenvalue `e^{int}` with `n < Δ`. -/
def Ge (V : ℝ → H →L[ℂ] H) (Δ : ℕ) : Prop := ∀ n : ℤ, n < Δ → ∀ x, Pr V n x = 0

/-- Holomorphic in the open disc and continuous on the closed disc. -/
def Hol (h : ℂ → ℂ) : Prop := DifferentiableOn ℂ h (ball 0 1) ∧ ContinuousOn h (closedBall 0 1)

/-- `e^{it}`. -/
noncomputable def ec (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

lemma ec_norm (t : ℝ) : ‖ec t‖ = 1 := by rw [ec, mul_comm, Complex.norm_exp_ofReal_mul_I]
lemma ec_mem (t : ℝ) : ec t ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right, ec_norm]
lemma ec_pow (n : ℕ) (t : ℝ) : ec t ^ n = ex n t := by rw [ec, ex, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
lemma ec_cont : Continuous ec := by unfold ec; fun_prop
lemma ec_zero : ec 0 = 1 := by simp [ec]
lemma ec_add (s t : ℝ) : ec (s + t) = ec s * ec t := by simp only [ec, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Fourier coefficients of boundary values. -/
lemma Hol.fourier {h : ℂ → ℂ} (c : Hol h) {Δ : ℕ} {n : ℤ} (hn : n < Δ) : ∫ t in (0 : ℝ)..2 * Real.pi, ex (-n) t * (ec t ^ Δ * h (ec t)) = 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (Δ : ℤ) - n - 1 by omega)
  have z : (∮ q in C(0, 1), q ^ m * h q) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one Set.countable_empty ?_ fun q hq => ?_
    · exact (continuousOn_id.pow m).mul c.2
    · exact (differentiableAt_id.pow m).mul (c.1.differentiableAt (isOpen_ball.mem_nhds hq.1))
  have : ∀ t : ℝ, ex (-n) t * (ec t ^ Δ * h (ec t)) = (-Complex.I) * (deriv (circleMap 0 1) t • ((circleMap 0 1 t) ^ m * h (circleMap 0 1 t))) := fun t => by
    have e : circleMap 0 1 t = ec t := by simp [circleMap, ec, mul_comm]
    have p : ex (-n) t * ec t ^ Δ = ec t * ec t ^ m := by
      rw [← pow_succ', ec_pow, ec_pow, ex_mul]; congr 1; push_cast; omega
    rw [deriv_circleMap, e, smul_eq_mul, ← mul_assoc (ex _ _), p]
    linear_combination (ec t * ec t ^ m * h (ec t)) * Complex.I_sq
  simp only [this]
  rw [intervalIntegral.integral_const_mul]
  rw [circleIntegral] at z
  rw [z, mul_zero]

/-- The eigenvalues `q^n`. -/
noncomputable def ev (q : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then q ^ n.toNat else 0

lemma ev_le {q : ℂ} (h : ‖q‖ ≤ 1) (n : ℤ) : ‖ev q n‖ ≤ 1 := by
  unfold ev; split_ifs
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  · simp

lemma ev_nat (q : ℂ) (n : ℕ) : ev q n = q ^ n := by simp [ev]

/-- The semigroup `q ↦ ∑ q^n Pr V n`. -/
noncomputable def Sm (V : ℝ → H →L[ℂ] H) (q : ℂ) : H →L[ℂ] H := Dg V (ev q)

variable {V : ℝ → H →L[ℂ] H} (C : Circ V)
include C

/-- The coefficients are absolutely summable. -/
lemma Circ.co_sum (x y : H) : Summable fun n => ‖inner ℂ y (Pr V n x)‖ := by
  refine (((C.sq_sum x).add (C.sq_sum y)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
  have := C.Pr_symm n y (Pr V n x)
  rw [C.Pr_Pr, ite_eq_left rfl] at this
  rw [← this]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖Pr V n x‖ - ‖Pr V n y‖), sq_nonneg ‖Pr V n x‖, sq_nonneg ‖Pr V n y‖]

lemma Circ.Sm_hs {q : ℂ} (hq : ‖q‖ ≤ 1) (x y : H) : HasSum (fun n => ev q n * inner ℂ y (Pr V n x)) (inner ℂ y (Sm V q x)) := by
  have := (C.Dg_hs (ev_le hq) x).mapL (innerSL ℂ y)
  simp only [innerSL_apply_apply, inner_smul_right] at this
  exact this

/-- **Matrix elements are `q^Δ` times a holomorphic function.** -/
lemma Circ.holo {Δ : ℕ} (g : Ge V Δ) (x y : H) : ∃ h, Hol h ∧ (∀ q, ‖q‖ ≤ 1 → inner ℂ y (Sm V q x) = q ^ Δ * h q) ∧ h 0 = inner ℂ y (Pr V Δ x) := by
  set c : ℕ → ℂ := fun m => inner ℂ y (Pr V ((Δ + m : ℕ) : ℤ) x) with hc
  have inj : Function.Injective fun m : ℕ => ((Δ + m : ℕ) : ℤ) := fun a b h => by simp only at h; omega
  have cs : Summable fun m => ‖c m‖ := (C.co_sum x y).comp_injective inj
  have bd : ∀ m : ℕ, ∀ q ∈ closedBall (0 : ℂ) 1, ‖q ^ m * c m‖ ≤ ‖c m‖ := fun m q hq => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by simpa using hq))
  refine ⟨fun q => ∑' m, q ^ m * c m, ⟨?_, ?_⟩, fun q hq => ?_, ?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm cs (fun m => by fun_prop) isOpen_ball fun m q hq => bd m q (ball_subset_closedBall hq)
  · exact continuousOn_tsum (fun m => by fun_prop) cs bd
  · refine (C.Sm_hs hq x y).unique ?_
    have s : HasSum (fun m : ℕ => q ^ Δ * (q ^ m * c m)) (q ^ Δ * ∑' m, q ^ m * c m) :=
      ((Summable.of_norm_bounded cs fun m => bd m q (by simpa using hq)).hasSum).mul_left _
    refine (inj.hasSum_iff fun n hn => ?_).1 (s.congr_fun fun m => ?_)
    · have : n < Δ := by
        by_contra k
        refine hn ⟨(n - Δ).toNat, ?_⟩
        simp only; omega
      rw [g n this, inner_zero_right, mul_zero]
    · simp only [Function.comp, ev_nat, hc]; rw [pow_add]; ring
  · simp only
    rw [tsum_eq_single 0 fun m hm => by rw [zero_pow hm, zero_mul]]
    simp [hc]

lemma Circ.Sm_ec (g : Ge V 0) (t : ℝ) (x : H) : Sm V (ec t) x = V t x := by
  refine (C.Dg_hs (ev_le (ec_norm t).le) x).unique ?_
  refine (C.V_hs t x).congr_fun fun n => ?_
  by_cases h : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ev_nat, ec_pow]
  · rw [g n (by push_cast; omega)]; simp

/-- **Uniqueness of the continuation to the disc.** -/
lemma Circ.Sm_eq (g : Ge V 0) {x y : H} {G : ℂ → ℂ} (hG : Hol G) (e : ∀ t, G (ec t) = inner ℂ y (V t x)) {q : ℂ} (hq : ‖q‖ ≤ 1) : inner ℂ y (Sm V q x) = G q := by
  obtain ⟨h, hh, k, -⟩ := C.holo g x y
  simp only [pow_zero, one_mul] at k
  rw [k q hq]
  have cl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have fr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  refine Complex.eqOn_closure_of_eqOn_frontier (U := ball 0 1) isBounded_ball ⟨hh.1, by rw [cl]; exact hh.2⟩ ⟨hG.1, by rw [cl]; exact hG.2⟩ (fun z hz => ?_) (by rw [cl]; simpa using hq)
  rw [fr, mem_sphere, dist_zero_right] at hz
  obtain ⟨t, ht⟩ : ∃ t : ℝ, z = ec t := ⟨z.arg, by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; rw [ec, mul_comm]; simpa using this.symm⟩
  rw [ht, ← k _ (ec_norm t).le, e, C.Sm_ec g]

/-- Strong continuity at `q = 1`. -/
lemma Circ.Sm_one (g : Ge V 0) {Y : Type*} {l : Filter Y} {q : Y → ℂ} (hq : ∀ y, ‖q y‖ ≤ 1) (h : Tendsto q l (𝓝 1)) (x : H) : Tendsto (fun y => Sm V (q y) x) l (𝓝 x) := by
  have e : Dg V (ev 1) x = x := by
    have := C.Sm_ec g 0 x
    rw [ec_zero, C.one] at this; exact this
  have := C.Dg_tendsto (a := fun y => ev (q y)) (b := ev 1) (l := l) (fun y => ev_le (hq y)) (ev_le (by simp)) (fun n x _ => by
    unfold ev; split_ifs
    · exact h.pow _
    · exact tendsto_const_nhds) x
  rwa [e] at this

omit C [CompleteSpace H] in
lemma Ge.mono {Δ Δ' : ℕ} (g : Ge V Δ) (h : Δ' ≤ Δ) : Ge V Δ' := fun n hn => g n (by omega)

end RealTime.Spec
