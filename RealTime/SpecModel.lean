import DSTriviality.Fock
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Fock space over `L²(μ)` as a space of square-integrable functions of finitely many particles

`exists_iso`: two families of vectors with the same inner products, the first of them total, are related by an isometry.
`fock_model`: the Fock space over `L²(X, μ)` is isometric to a subspace of `L²` of the space `Conf X` of all finite sequences of points of `X`, with the measure `∑ μⁿ/n!`; the exponential vector
of `φ` is the function `(p₁, …, pₙ) ↦ φ(p₁) ⋯ φ(pₙ)`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace RealTime.Spec

open DSTriviality.Mink

/-- **Equal inner products give an isometry.** -/
theorem exists_iso {ι H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] {a : ι → H} {b : ι → L}
    (d : Dense (Submodule.span ℂ (Set.range a) : Set H)) (h : ∀ i j, inner ℂ (b i) (b j) = inner ℂ (a i) (a j)) : ∃ J : H →ₗᵢ[ℂ] L, ∀ i, J (a i) = b i := by
  have n : ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ b c‖ = ‖Finsupp.linearCombination ℂ a c‖ := fun c => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have e : inner ℂ (Finsupp.linearCombination ℂ b c) (Finsupp.linearCombination ℂ b c) = inner ℂ (Finsupp.linearCombination ℂ a c) (Finsupp.linearCombination ℂ a c) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    exact_mod_cast e
  have d' : DenseRange (Finsupp.linearCombination ℂ a) := by
    rw [← Finsupp.range_linearCombination, LinearMap.coe_range] at d; exact d
  set A := (Finsupp.linearCombination ℂ b).extendOfNorm (Finsupp.linearCombination ℂ a) with hA
  have e : ∀ c, A (Finsupp.linearCombination ℂ a c) = Finsupp.linearCombination ℂ b c := fun c => LinearMap.extendOfNorm_eq d' ⟨1, fun x => by rw [one_mul]; exact (n x).le⟩ c
  have iso : ∀ x, ‖A x‖ = ‖x‖ := fun x => by
    refine d'.induction_on (p := fun x => ‖A x‖ = ‖x‖) x (isClosed_eq A.continuous.norm continuous_norm) fun c => ?_
    rw [e, n]
  refine ⟨⟨A.toLinearMap, iso⟩, fun i => ?_⟩
  have := e (Finsupp.single i 1)
  simpa using this

/-- Finite sequences of points: the configurations of any number of particles. -/
abbrev Conf (X : Type*) := Σ n : ℕ, (Fin n → X)

variable {X : Type*} [MeasurableSpace X]

lemma conf_meas {Y : Type*} [MeasurableSpace Y] {f : Conf X → Y} (h : ∀ n, Measurable fun p : Fin n → X => f ⟨n, p⟩) : Measurable f := fun s hs => by
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  exact h n hs

lemma mk_meas (n : ℕ) : Measurable (fun p : Fin n → X => (⟨n, p⟩ : Conf X)) := fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs n

/-- The part with `n` particles of the measure `∑ μⁿ/n!`. -/
noncomputable def cmn (μ : Measure X) (n : ℕ) : Measure (Conf X) := ((n.factorial : ℝ≥0∞)⁻¹) • (Measure.pi fun _ : Fin n => μ).map fun p => ⟨n, p⟩

/-- The measure `∑ μⁿ/n!`. -/
noncomputable def cm (μ : Measure X) : Measure (Conf X) := Measure.sum (cmn μ)

variable (μ : Measure X) [SigmaFinite μ]

/-- The function `φ(p₁) ⋯ φ(pₙ)`. -/
def pr (φ : X → ℂ) (w : Conf X) : ℂ := ∏ i, φ (w.2 i)

omit [MeasurableSpace X] in
lemma pr_mul (φ ψ : X → ℂ) (w : Conf X) : pr (fun p => φ p * ψ p) w = pr φ w * pr ψ w := by simp only [pr, Finset.prod_mul_distrib]

lemma pr_meas {φ : X → ℂ} (h : Measurable φ) : Measurable (pr φ) := conf_meas fun n => by
  change Measurable fun p : Fin n → X => ∏ i : Fin n, φ (p i)
  fun_prop

lemma fac_ne (n : ℕ) : ((n.factorial : ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.2 (by exact_mod_cast n.factorial_ne_zero)

lemma pr_int_n {f : X → ℂ} (m : Measurable f) (h : Integrable f μ) (n : ℕ) : Integrable (pr f) (cmn μ n) := by
  refine Integrable.smul_measure ?_ (fac_ne n)
  refine (integrable_map_measure (pr_meas m).aestronglyMeasurable (mk_meas n).aemeasurable).2 ?_
  exact Integrable.fintype_prod fun _ => h

lemma pr_integral_n {f : X → ℂ} (m : Measurable f) (n : ℕ) : ∫ w, pr f w ∂cmn μ n = (∫ x, f x ∂μ) ^ n / n.factorial := by
  rw [cmn, integral_smul_measure, integral_map (mk_meas n).aemeasurable (pr_meas m).aestronglyMeasurable]
  simp only [pr]
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast; rw [div_eq_inv_mul]

/-- Integrals over all configurations. -/
theorem pr_integral {f : X → ℂ} (m : Measurable f) (h : Integrable f μ) : Integrable (pr f) (cm μ) ∧ ∫ w, pr f w ∂cm μ = Complex.exp (∫ x, f x ∂μ) := by
  have I : Integrable (pr f) (cm μ) := by
    refine integrable_sum_measure (fun n => pr_int_n μ m h n) ?_
    have e : ∀ n, ∫ w, ‖pr f w‖ ∂cmn μ n = (∫ x, ‖f x‖ ∂μ) ^ n / n.factorial := fun n => by
      have a := pr_integral_n μ (f := fun x => (‖f x‖ : ℂ)) (by fun_prop) n
      have b : ∀ w : Conf X, pr (fun x => (‖f x‖ : ℂ)) w = ((‖pr f w‖ : ℝ) : ℂ) := fun w => by simp only [pr, norm_prod]; push_cast; rfl
      simp only [b] at a
      rw [integral_complex_ofReal, integral_complex_ofReal] at a
      exact_mod_cast a
    simp only [e]
    exact Real.summable_pow_div_factorial _
  refine ⟨I, ?_⟩
  have s := hasSum_integral_measure I
  simp only [pr_integral_n μ m] at s
  refine s.unique ?_
  have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (∫ x, f x ∂μ)
  rwa [← Complex.exp_eq_exp_ℂ] at this

lemma pr_mem (φ : Lp ℂ 2 μ) : MemLp (pr φ) 2 (cm μ) := by
  have m := (Lp.stronglyMeasurable φ).measurable
  refine (memLp_two_iff_integrable_sq_norm (pr_meas m).aestronglyMeasurable).2 ?_
  have i : Integrable (fun x => conj (φ x) * φ x) μ := L2.integrable_inner (𝕜 := ℂ) φ φ |>.congr (ae_of_all _ fun x => by simp only [RCLike.inner_apply]; rw [mul_comm])
  have := (pr_integral μ (by fun_prop) i).1.norm
  refine this.congr (ae_of_all _ fun w => ?_)
  simp only [pr_mul, norm_mul]
  have e : pr (fun p => conj (φ p)) w = conj (pr φ w) := by simp only [pr, map_prod]
  rw [e, Complex.norm_conj, sq]

/-- The function of the exponential vector of `φ`. -/
noncomputable def jv (φ : Lp ℂ 2 μ) : Lp ℂ 2 (cm μ) := (pr_mem μ φ).toLp (pr φ)

lemma jv_ae (φ : Lp ℂ 2 μ) : jv μ φ =ᵐ[cm μ] pr φ := (pr_mem μ φ).coeFn_toLp

lemma jv_ip (χ φ : Lp ℂ 2 μ) : inner ℂ (jv μ χ) (jv μ φ) = Complex.exp (inner ℂ χ φ) := by
  have m := (Lp.stronglyMeasurable φ).measurable
  have m' := (Lp.stronglyMeasurable χ).measurable
  have i : Integrable (fun x => conj (χ x) * φ x) μ := L2.integrable_inner (𝕜 := ℂ) χ φ |>.congr (ae_of_all _ fun x => by simp [mul_comm])
  have := (pr_integral μ (by fun_prop) i).2
  rw [L2.inner_def, L2.inner_def]
  have a : ∫ x, inner ℂ (χ x) (φ x) ∂μ = ∫ x, conj (χ x) * φ x ∂μ := integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  rw [a, ← this]
  refine integral_congr_ae ?_
  filter_upwards [jv_ae μ χ, jv_ae μ φ] with w h1 h2
  rw [h1, h2, pr_mul, RCLike.inner_apply, mul_comm]
  congr 1
  simp only [pr, map_prod]

/-- **The Fock space over `L²(μ)` as a space of functions.** -/
theorem fock_model {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : Lp ℂ 2 μ → H} (F : Fock e) : ∃ J : H →ₗᵢ[ℂ] Lp ℂ 2 (cm μ), ∀ φ, J (e φ) = jv μ φ :=
  exists_iso F.dense fun φ ψ => by rw [jv_ip, F.ip]

end RealTime.Spec
