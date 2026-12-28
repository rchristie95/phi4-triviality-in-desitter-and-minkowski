import FixedCoupling.RgNorm2

/-!
`notes/t2_t4_norms.md`, Lemma 2 (a) for honest polynomials: if `P` is a polynomial of total degree
at most `k` with complex coefficients in the finitely many field variables `φᵢ`, then
`‖P‖_(T(φ)) ≤ ‖P‖_(T(0)) (1 + ‖φ‖)^k` (`norm_poly_bound`). The norm of the field is any seminorm on
`ι → ℝ`. No difference from the text otherwise. `norm_poly_deriv` shows that the hypothesis
`D^(k+1) F = 0` of `norm_T_poly` holds.
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg


section poly
variable {ι : Type*} [Fintype ι]

/-- The function of the field given by a polynomial with complex coefficients. -/
noncomputable def norm_poly (P : MvPolynomial ι ℂ) (φ : ι → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (φ i : ℂ)) P

/-- The derivative of `φ ↦ φᵢ` as a complex function. -/
noncomputable def norm_coord (i : ι) : (ι → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

open Classical in
theorem norm_poly_hasFDeriv (P : MvPolynomial ι ℂ) (φ : ι → ℝ) :
    HasFDerivAt (norm_poly P) (∑ i, norm_poly (MvPolynomial.pderiv i P) φ • norm_coord i) φ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : norm_poly (MvPolynomial.C c : MvPolynomial ι ℂ) = fun _ => c := by
      funext ψ; simp [norm_poly]
    rw [this]
    convert hasFDerivAt_const (𝕜 := ℝ) c φ using 1
    ext v; simp [norm_poly]
  | add P Q hP hQ =>
    have : norm_poly (P + Q) = fun ψ => norm_poly P ψ + norm_poly Q ψ := by
      funext ψ; simp [norm_poly]
    rw [this]
    convert hP.add hQ using 1
    ext v; simp [norm_poly, add_mul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have : norm_poly (P * MvPolynomial.X j) = fun ψ => norm_poly P ψ * norm_coord j ψ := by
      funext ψ; simp [norm_poly, norm_coord]
    rw [this]
    convert hP.mul (norm_coord j).hasFDerivAt using 1
    have h1 : ∀ i, norm_poly (MvPolynomial.pderiv i (P * MvPolynomial.X j)) φ
        = norm_coord j φ * norm_poly (MvPolynomial.pderiv i P) φ
          + (if i = j then norm_poly P φ else 0) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hij : i = j
      · subst hij; simp [norm_poly, norm_coord]; ring
      · simp [norm_poly, norm_coord, hij, Ne.symm hij]
    simp_rw [h1]
    ext v
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [add_comm]

theorem norm_poly_contDiff (P : MvPolynomial ι ℂ) : ContDiff ℝ ∞ (norm_poly P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : norm_poly (MvPolynomial.C c : MvPolynomial ι ℂ) = fun _ => c := by
      funext ψ; simp [norm_poly]
    rw [this]; exact contDiff_const
  | add P Q hP hQ =>
    have : norm_poly (P + Q) = fun ψ => norm_poly P ψ + norm_poly Q ψ := by
      funext ψ; simp [norm_poly]
    rw [this]; exact hP.add hQ
  | mul_X P j hP =>
    have : norm_poly (P * MvPolynomial.X j) = fun ψ => norm_poly P ψ * norm_coord j ψ := by
      funext ψ; simp [norm_poly, norm_coord]
    rw [this]; exact hP.mul (norm_coord j).contDiff

omit [Fintype ι] in
theorem norm_pderiv_degree (P : MvPolynomial ι ℂ) (i : ι) {k : ℕ} (h : P.totalDegree ≤ k + 1) :
    (MvPolynomial.pderiv i P).totalDegree ≤ k := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h1
  omega

theorem norm_poly_deriv : ∀ (k : ℕ) (P : MvPolynomial ι ℂ), P.totalDegree ≤ k →
    ∀ φ, iteratedFDeriv ℝ (k + 1) (norm_poly P) φ = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro P hP φ
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)]
    have : norm_poly (MvPolynomial.C (P.coeff 0) : MvPolynomial ι ℂ)
        = fun _ => P.coeff 0 := by funext ψ; simp [norm_poly]
    rw [this, iteratedFDeriv_const_of_ne (by simp)]; rfl
  | succ k ih =>
    intro P hP φ
    have hfd : fderiv ℝ (norm_poly P)
        = fun ψ => ∑ i, norm_poly (MvPolynomial.pderiv i P) ψ • (norm_coord i : (ι → ℝ) →L[ℝ] ℂ) :=
      funext fun ψ => (norm_poly_hasFDeriv P ψ).fderiv
    have hcd : ∀ i ∈ (Finset.univ : Finset ι), ContDiff ℝ (k + 1 : ℕ) fun ψ : ι → ℝ =>
        norm_poly (MvPolynomial.pderiv i P) ψ • (norm_coord i : (ι → ℝ) →L[ℝ] ℂ) := fun i _ =>
      ContDiff.smul ((norm_poly_contDiff _).of_le (by exact_mod_cast le_top)) contDiff_const
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, hfd, norm_eq_zero,
      iteratedFDeriv_sum hcd, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := ih _ (norm_pderiv_degree P i hP) φ
    have h1 := ((ContinuousLinearMap.lsmul ℝ ℂ).flip
      (norm_coord i : (ι → ℝ) →L[ℝ] ℂ)).iteratedFDeriv_comp_left (x := φ) (n := ∞)
      (norm_poly_contDiff (MvPolynomial.pderiv i P)).contDiffAt (i := k + 1)
      (by exact_mod_cast le_top)
    rw [h0] at h1
    refine Eq.trans h1 ?_
    exact ContinuousMultilinearMap.ext fun m => ContinuousLinearMap.map_zero _

/-- **Lemma 2 (a)** for polynomials in the field variables. -/
theorem norm_poly_bound (p : Seminorm ℝ (ι → ℝ)) (P : MvPolynomial ι ℂ) {k : ℕ}
    (hP : P.totalDegree ≤ k) (φ : ι → ℝ) :
    norm_T p (norm_poly P) φ ≤ norm_T p (norm_poly P) 0 * (1 + ENNReal.ofReal (p φ)) ^ k :=
  norm_T_poly p ((norm_poly_contDiff P).of_le (by exact_mod_cast le_top)) (norm_poly_deriv k P hP) φ

end poly

end Rg
