import RealTime.SpecDs4
import RealTime.SpecClock
import DSTriviality.CurvEnergy

/-!
# Boundary values in anti-de Sitter space

The shifted points are `mq r X` with `r = e^{-ε}`: the time `t` is moved by `iε`.  The time translations have positive energy, and the semigroup `∑ r^n Pr U n` maps `w g` to `∫ g(X) k(mq r X) dX`.
-/

open Filter Topology MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

lemma pq_diff (V Z s) : Differentiable ℂ (pq V Z s) := by
  have : ∀ a b c : ℂ, Differentiable ℂ fun q : ℂ => a + b * q - c * q ^ 2 := fun a b c => by fun_prop
  exact this _ _ _

/-- The matrix elements as a function of `q = e^{it}`. -/
noncomputable def gA (α β : ℝ) (V Z : Fin 5 → ℂ) (q : ℂ) : ℂ :=
  (-(α * (q * (pq V Z 1 q + pq V Z (-1) q))) / 2 + β * q ^ 2) * (pq V Z 1 q * pq V Z (-1) q)⁻¹ * ((4 * (Real.pi : ℂ) ^ 2)⁻¹ * ((FlatTriviality.unit : ℝ) : ℂ)⁻¹)

lemma gA_hol {V Z : Fin 5 → ℂ} (hV : Tube .adS V) (hZ : Tube .adS Z) (α β : ℝ) : Hol (gA α β V Z) := by
  have d : ∀ q : ℂ, ‖q‖ ≤ 1 → DifferentiableAt ℂ (gA α β V Z) q := fun q h => by
    obtain ⟨n1, n2⟩ := pq_ne hV hZ h
    have a := pq_diff V Z 1 q
    have b := pq_diff V Z (-1) q
    have c : DifferentiableAt ℂ (fun q => (pq V Z 1 q * pq V Z (-1) q)⁻¹) q := (a.mul b).inv (mul_ne_zero n1 n2)
    have e : DifferentiableAt ℂ (fun q => -(α * (q * (pq V Z 1 q + pq V Z (-1) q))) / 2 + β * q ^ 2) q :=
      (((differentiableAt_id.mul (a.add b)).const_mul _).neg.div_const _).add ((differentiableAt_id.pow 2).const_mul _)
    have f := (e.mul c).mul_const ((4 * (Real.pi : ℂ) ^ 2)⁻¹ * ((FlatTriviality.unit : ℝ) : ℂ)⁻¹)
    exact f
  exact ⟨fun q hq => (d q (by simpa using ball_subset_closedBall hq)).differentiableWithinAt, fun q hq => (d q (by simpa using hq)).continuousAt.continuousWithinAt⟩

lemma gA_eq {V Z : Fin 5 → ℂ} (hV : Tube .adS V) (hZ : Tube .adS Z) {W : ℂ → ℂ} {α β : ℝ} (hW : ∀ b, W b = α * w1 b + β * w2 b) {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ ≤ 1) : W (formC .adS (mq q Z) (bar V)) = gA α β V Z q := by
  obtain ⟨n1, n2⟩ := pq_ne hV hZ q1
  rw [pq_eq V Z _ q0] at n1 n2
  rw [hW, gA, pq_eq V Z _ q0, pq_eq V Z _ q0, w1, w2]
  generalize formC .adS (mq q Z) (bar V) = b at *
  have m1 := right_ne_zero_of_mul n1
  have m2 := right_ne_zero_of_mul n2
  have e : b ^ 2 - 1 = (b + 1) * (b + -1) := by ring
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [e, div_eq_mul_inv _ ((FlatTriviality.unit : ℝ) : ℂ), div_eq_mul_inv _ ((FlatTriviality.unit : ℝ) : ℂ)]
  generalize ((FlatTriviality.unit : ℝ) : ℂ)⁻¹ = u
  field_simp
  ring

/-- Real points are moved into the domain. -/
lemma mq_real {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ < 1) {X : Fin 5 → ℝ} (h : Pt .adS X) : Tube .adS (mq q (real X)) := by
  have h' : -(X 0 * X 0) + X 1 * X 1 + X 2 * X 2 + X 3 * X 3 - X 4 * X 4 = -1 := by
    have := h; simp only [Pt, form, Space.sgn] at this; linarith
  have f : formC .adS (real X) (real X) = (Space.adS.sgn : ℝ) := by
    rw [← h]; simp only [form, formC, real]; push_cast; rfl
  have u : Complex.normSq (up (real X)) = X 0 ^ 2 + X 4 ^ 2 := by simp [up, real, Complex.normSq_apply]; ring
  have v : Complex.normSq (um (real X)) = X 0 ^ 2 + X 4 ^ 2 := by simp [um, real, Complex.normSq_apply]; ring
  have r0 : 0 < Complex.normSq q := Complex.normSq_pos.2 q0
  have r1 : Complex.normSq q < 1 := by rw [Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) q1 two_ne_zero
  have e : 1 < (Complex.normSq q)⁻¹ := (one_lt_inv₀ r0).2 r1
  have re := mul_inv_cancel₀ r0.ne'
  rw [tube_iff, mq_form q0, mq_up, mq_um, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv, u, v]
  have m : (mq q (real X) 1 = X 1) ∧ mq q (real X) 2 = X 2 ∧ mq q (real X) 3 = X 3 := ⟨rfl, rfl, rfl⟩
  rw [m.1, m.2.1, m.2.2]
  simp only [Complex.normSq_ofReal]
  generalize Complex.normSq q = r at *
  have p : 0 < X 0 ^ 2 + X 4 ^ 2 := by nlinarith [mul_self_nonneg (X 1), mul_self_nonneg (X 2), mul_self_nonneg (X 3)]
  refine ⟨f, ?_, by nlinarith⟩
  have : 2 < r⁻¹ + r := by nlinarith [mul_pos (sub_pos.2 r1) (sub_pos.2 e)]
  nlinarith

lemma mq_symm (V Z : Fin 5 → ℂ) (r : ℝ) : formC .adS Z (bar (mq r V)) = formC .adS (mq r Z) (bar V) := by
  simp only [formC, mq, bar, Matrix.cons_val, up, um, map_add, map_sub, map_mul, map_div₀, map_inv₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  generalize ((r : ℂ))⁻¹ = p
  field_simp
  simp only [Space.sgn]; push_cast; linear_combination ((Z 0 * conj (V 4) + Z 4 * conj (V 0)) * (p - r)) * Complex.I_sq

lemma shift_adS (ε : ℝ) (X : Fin 5 → ℝ) : shiftT .adS ε X = mq (re ε) (real X) := by
  obtain ⟨a, b⟩ := re_inv ε
  have c0 : (X 0 * Real.cosh ε + Complex.I * X 4 * Real.sinh ε : ℂ) = ((re ε : ℂ)⁻¹ * up (real X) + re ε * um (real X)) / 2 := by rw [a, b, up, um]; simp only [real]; push_cast; ring
  have c4 : (X 4 * Real.cosh ε - Complex.I * X 0 * Real.sinh ε : ℂ) = ((re ε : ℂ)⁻¹ * up (real X) - re ε * um (real X)) / (2 * Complex.I) := by
    rw [a, b, up, um]; simp only [real]; push_cast; field_simp [Complex.I_ne_zero]; linear_combination (-(X 0 : ℂ) * Complex.sinh ε * 2) * Complex.I_sq
  rw [shiftT, c0, c4]; rfl

lemma shift_cont_adS (ε : ℝ) : Continuous (shiftT .adS ε) := by
  have c : ∀ (a b : ℂ) (i j : Fin 5), Continuous fun X : Fin 5 → ℝ => (X i * a + b * X j : ℂ) := fun a b i j => by fun_prop
  have d : ∀ i, Continuous fun X : Fin 5 → ℝ => (X i : ℂ) := fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (c (Real.cosh ε) (Complex.I * Real.sinh ε) 0 4).congr fun X => by simp [shiftT]; ring
  · exact d 1
  · exact d 2
  · exact d 3
  · exact (c (Real.cosh ε) (-Complex.I * Real.sinh ε) 4 0).congr fun X => by simp [shiftT]; ring

lemma shift_lim_adS (X : Fin 5 → ℝ) : Tendsto (fun ε => shiftT .adS ε X) (𝓝[>] 0) (𝓝 (real X)) := by
  have c : Continuous fun ε => shiftT .adS ε X := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (ch_cont (X 0) (Complex.I * X 4)).congr fun ε => by simp [shiftT]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (ch_cont (X 4) (-Complex.I * X 0)).congr fun ε => by simp [shiftT]; ring
  have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : shiftT .adS 0 X = real X := funext fun i => by fin_cases i <;> simp [shiftT, real]
  rwa [e] at h

theorem bdry_adS {W : ℂ → ℂ} {α β : ℝ} (hW : ∀ b, W b = α * w1 b + β * w2 b) {Δ : ℕ} {E : Euclid} : BoundaryValue .adS W Δ E := by
  have t : ∀ ε, 0 < ε → ∀ X, Pt .adS X → Tube .adS (shiftT .adS ε X) := fun ε e X hX => by rw [shift_adS]; exact mq_real (re_ne ε) (re_lt e) hX
  have O := wok_adS hW
  refine ⟨t, shift_lim_adS, fun K _ _ _ k w U q P => ?_⟩
  refine (fun h => ⟨h, bv_of P O (fun ε _ => shift_cont_adS ε) t h⟩) fun g => ?_
  have C := part_circ P
  have gR := (part_ge P).mono (Nat.zero_le _)
  have hk : ∀ {q : ℂ}, q ≠ 0 → ‖q‖ ≤ 1 → ∀ Z, Tube .adS Z → Sm (fun t => U (clock t)) q (k Z) = k (mq q Z) := fun {q} q0 q1 Z hZ => by
    refine vec_ext P.k_dense ?_
    rintro _ ⟨V, hV, rfl⟩
    rw [C.Sm_eq gR (gA_hol hV hZ α β) (fun t => ?_) q1, P.k_inner _ _ hV (mq_tube q0 q1 hZ), gA_eq hV hZ hW q0 q1]
    obtain ⟨T, u⟩ := P.U_k _ _ (part_isom P t) hZ
    rw [u, P.k_inner _ _ hV T, mq_clock]; exact (gA_eq hV hZ hW (ec_ne t) (ec_norm t).le).symm
  refine (Sm_lim C gR (w g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε e
  have A := act_w P O (shift_cont_adS ε) (t ε e) (A := Sm (fun t => U (clock t)) (re ε)) (C.Sm_symm (re_lt e).le) (c := fun _ => 1) (z' := mq (re ε))
    (fun V hV => ⟨mq_tube (re_ne ε) (re_lt e).le hV, by rw [hk (re_ne ε) (re_lt e).le V hV, one_smul]⟩) (φ := fun _ => 1) continuous_const (fun V hV X hX => by rw [shift_adS, mq_symm, map_one]) g
  rw [A]; simp only [mul_one]

/-- **Boundary values at two real points.** -/
theorem boundary_values : BoundaryValues :=
  ⟨bdry_dS, bdry_adS (Δ := 1) (α := 1 / 2) (β := 1 / 2) fun b => by rw [wHalf]; push_cast; ring,
    bdry_adS (Δ := 1) (α := 1) (β := 0) fun b => by push_cast; ring, bdry_adS (Δ := 2) (α := 0) (β := 1) fun b => by push_cast; ring⟩

end RealTime.Spec
