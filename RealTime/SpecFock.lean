import RealTime.SpecDisc

/-!
# The energies on a Fock space

If the energies of one particle are integers `≥ Δ ≥ 1`, then the energies on the Fock space are `0`, with multiples of the vacuum as the only eigenvectors (`fock_vac`), and integers
`≥ Δ` (`fock_gap`).  Every energy of one particle is an energy on the Fock space (`fock_hit`).
-/

open Filter Topology MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open DSTriviality.Mink

/-- `(e^z - 1)/z`. -/
noncomputable def qE (z : ℂ) : ℂ := dslope Complex.exp 0 z

lemma qE_eq (z : ℂ) : Complex.exp z = 1 + z * qE z := by
  have := sub_smul_dslope Complex.exp 0 z
  rw [Complex.exp_zero, sub_zero, smul_eq_mul] at this
  rw [qE, this]; ring

lemma qE_diff : Differentiable ℂ qE := by
  have := (Complex.differentiableOn_dslope (f := Complex.exp) (c := 0) (s := Set.univ) univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact differentiableOn_univ.1 this

lemma qE_zero : qE 0 = 1 := by rw [qE, dslope_same, Complex.deriv_exp, Complex.exp_zero]

lemma Hol.mul {f g : ℂ → ℂ} (hf : Hol f) (hg : Hol g) : Hol fun z => f z * g z := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
lemma Hol.comp {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Hol g) : Hol fun z => f (g z) := ⟨hf.comp_differentiableOn hg.1, hf.continuous.comp_continuousOn hg.2⟩
lemma Hol.ent {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Hol f := ⟨hf.differentiableOn, hf.continuous.continuousOn⟩

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : K → H} (F : Fock e) {U : ℝ → K →L[ℂ] K} (C : Circ U) {Δ : ℕ}
include F C

omit [CompleteSpace K] in
/-- The second quantisation of a representation of the circle. -/
lemma fock_circ : Circ fun t => Gam e (U t) where
  one := by rw [C.one]; exact Gam_one F
  add s t := by rw [C.add, ← Gam_mul F (C.iso s) (C.iso t)]
  iso t := Gam_iso F (C.iso t)
  per := by rw [C.per]; exact Gam_one F
  cont x := Gam_cont F C.iso C.cont x

/-- Fourier coefficients of the matrix elements of exponential vectors. -/
lemma fock_co (g : Ge U Δ) (χ φ : K) {n : ℤ} (hn : n < Δ) : inner ℂ (e χ) (Pr (fun t => Gam e (U t)) n (e φ)) = if n = 0 then 1 else 0 := by
  have pi0 := Real.pi_pos
  obtain ⟨h, hh, k, -⟩ := C.holo g φ χ
  have W := fock_circ F C
  rw [W.inner_Pr]
  have a : ∀ t, ex (-n) t * inner ℂ (e χ) (Gam e (U t) (e φ)) = ex (-n) t + ex (-n) t * (ec t ^ Δ * (h (ec t) * qE (ec t ^ Δ * h (ec t)))) := fun t => by
    rw [Gam_e F (C.iso t), F.ip, ← C.Sm_ec (g.mono (Nat.zero_le _)), k _ (ec_norm t).le, qE_eq]; ring
  have hq : Hol fun q => h q * qE (q ^ Δ * h q) := hh.mul (Hol.comp qE_diff ((Hol.ent (by fun_prop)).mul hh))
  have cc : Continuous fun t => h (ec t) := hh.2.comp_continuous ec_cont ec_mem
  have c2 : Continuous fun t => qE (ec t ^ Δ * h (ec t)) := qE_diff.continuous.comp ((ec_cont.pow _).mul cc)
  have c3 : Continuous fun t => ex (-n) t * (ec t ^ Δ * (h (ec t) * qE (ec t ^ Δ * h (ec t)))) := (ex_cont _).mul ((ec_cont.pow _).mul (cc.mul c2))
  simp only [a]
  rw [intervalIntegral.integral_add ((ex_cont _).intervalIntegrable _ _) (c3.intervalIntegrable _ _), hq.fourier hn, add_zero, ex_int]
  by_cases z : n = 0
  · rw [ite_eq_left (by omega), ite_eq_left z, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  · rw [ite_eq_right (by omega), ite_eq_right z, mul_zero]

/-- **The gap.** -/
theorem fock_gap (g : Ge U Δ) {n : ℤ} (n0 : n ≠ 0) (hn : n < Δ) (x : H) : Pr (fun t => Gam e (U t)) n x = 0 := by
  have : Pr (fun t => Gam e (U t)) n = 0 := F.ext fun φ => by
    refine F.dense.eq_zero_of_inner_right ℂ fun y hy => ?_
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨χ, rfl⟩ := hy; rw [fock_co F C g χ φ hn, ite_eq_right n0]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [this]; rfl

omit C [CompleteSpace K] [CompleteSpace H] in
lemma vac_ip (φ : K) : inner ℂ (e 0) (e φ) = 1 := by rw [F.ip, inner_zero_left, Complex.exp_zero]

/-- **The vacuum is the only vector of energy zero.** -/
theorem fock_vac (g : Ge U Δ) (hΔ : 0 < Δ) (x : H) : Pr (fun t => Gam e (U t)) 0 x = inner ℂ (e 0) x • e 0 := by
  have : Pr (fun t => Gam e (U t)) 0 = (innerSL ℂ (e 0)).smulRight (e 0) := F.ext fun φ => by
    change _ = inner ℂ (e 0) (e φ) • e 0
    rw [vac_ip F, one_smul, ← sub_eq_zero]
    refine F.dense.eq_zero_of_inner_right ℂ fun y hy => ?_
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨χ, rfl⟩ := hy
      rw [inner_sub_right, fock_co F C g χ φ (by exact_mod_cast hΔ), ite_eq_left rfl, F.ip, inner_zero_right, Complex.exp_zero, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [this]; rfl

omit [CompleteSpace K] in
/-- **Every energy of one particle occurs on the Fock space.** -/
theorem fock_hit {n : ℕ} (n0 : 0 < n) {φ : K} (h : ∀ t, U t φ = ex n t • φ) (φ0 : φ ≠ 0) : Pr (fun t => Gam e (U t)) n (e φ) ≠ 0 := fun z => by
  have pi0 := Real.pi_pos
  have W := fock_circ F C
  have i := W.inner_Pr n (e φ) (e φ)
  rw [z, inner_zero_right] at i
  set c : ℂ := inner ℂ φ φ with hc
  have c0 : c ≠ 0 := inner_self_ne_zero.2 φ0
  -- `exp w = 1 + w + w² r(w)`
  set r : ℂ → ℂ := fun z => dslope qE 0 z with hr
  have rd : Differentiable ℂ r := differentiableOn_univ.1 ((Complex.differentiableOn_dslope (f := qE) (c := 0) (s := Set.univ) univ_mem).2 qE_diff.differentiableOn)
  have re : ∀ w, Complex.exp w = 1 + w + w * w * r w := fun w => by
    have := sub_smul_dslope qE 0 w
    rw [qE_zero, sub_zero, smul_eq_mul] at this
    rw [qE_eq, hr]; linear_combination (-w) * this
  have a : ∀ t, ex (-n) t * inner ℂ (e φ) (Gam e (U t) (e φ)) = (ex (-n) t + c) + ex (-n) t * (ec t ^ (2 * n) * (c * c * r (c * ec t ^ n))) := fun t => by
    rw [Gam_e F (C.iso t), F.ip, h, inner_smul_right, ← ec_pow, ← hc, mul_comm _ c, re]
    have : ex (-n) t * ec t ^ n = 1 := by rw [ec_pow, ex_mul, neg_add_cancel, ex_zl]
    linear_combination (c : ℂ) * this
  simp only [a] at i
  have hq : Hol fun q => c * c * r (c * q ^ n) := Hol.ent (by fun_prop)
  have cc := rd.continuous
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by have := ex_cont (-n); fun_prop) _ _) (Continuous.intervalIntegrable (by
      have := ex_cont (-n); have := ec_cont; fun_prop) _ _), hq.fourier (by push_cast; omega), add_zero,
    intervalIntegral.integral_add ((ex_cont _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), ex_int, ite_eq_right (by omega), zero_add, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul] at i
  exact c0 i.symm

end RealTime.Spec
