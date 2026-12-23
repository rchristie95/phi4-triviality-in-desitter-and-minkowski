module

public import DSTriviality.ConeEvol

/-!
# The measure `d³p/2|p|` is invariant under Lorentz transformations

`bst Λ` is the action of a Lorentz matrix `Λ` (preserving the direction of time) on the forward light cone, in the coordinate `p ∈ ℝ³`.
The invariance follows from the Laplace transform: `2π/(τ² - |w|²)` is a function of a Lorentz square.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

/-- The metric `diag(1, -1, -1, -1)`. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- Lorentz transformations that preserve the direction of time. -/
def Lor (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * eta * Λ = eta ∧ 0 < Λ 0 0

/-- The Lorentz square. -/
def Q (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2

lemma Q_eq (v : Fin 4 → ℝ) : Q v = v ⬝ᵥ (eta *ᵥ v) := by
  simp [Q, eta, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]; ring

lemma eta_sq : eta * eta = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp

variable {Λ M : Matrix (Fin 4) (Fin 4) ℝ}

lemma Lor.Q (h : Lor Λ) (v : Fin 4 → ℝ) : Q (Λ *ᵥ v) = Q v := by
  rw [Q_eq, Q_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, h.1]

lemma Lor.tr (h : Lor Λ) : Lor Λᵀ := by
  refine ⟨?_, h.2⟩
  have a : (eta * Λᵀ * eta) * Λ = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, h.1, eta_sq]
  have b := mul_eq_one_comm.1 a
  rw [Matrix.transpose_transpose]
  calc Λ * eta * Λᵀ = Λ * (eta * Λᵀ * eta) * eta := by simp only [Matrix.mul_assoc, eta_sq, Matrix.mul_one]
    _ = eta := by rw [b, Matrix.one_mul]

lemma Lor.row (h : Lor Λ) : Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2 = Λ 0 0 ^ 2 - 1 := by
  have := congrFun (congrFun h.tr.1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four, eta, Matrix.diagonal] at this
  linarith

/-- The direction of time is preserved. -/
lemma Lor.time (h : Lor Λ) {v : Fin 4 → ℝ} (v0 : 0 < v 0) (q : 0 ≤ Mink.Q v) : 0 < (Λ *ᵥ v) 0 := by
  have r := h.row
  have p := h.2
  unfold Mink.Q at q
  have e : (Λ *ᵥ v) 0 = Λ 0 0 * v 0 + (Λ 0 1 * v 1 + Λ 0 2 * v 2 + Λ 0 3 * v 3) := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have cs : (Λ 0 1 * v 1 + Λ 0 2 * v 2 + Λ 0 3 * v 3) ^ 2 ≤ (Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (Λ 0 1 * v 2 - Λ 0 2 * v 1), sq_nonneg (Λ 0 1 * v 3 - Λ 0 3 * v 1), sq_nonneg (Λ 0 2 * v 3 - Λ 0 3 * v 2)]
  have l : (Λ 0 1 * v 1 + Λ 0 2 * v 2 + Λ 0 3 * v 3) ^ 2 < (Λ 0 0 * v 0) ^ 2 := by
    refine cs.trans_lt ?_
    rw [r]
    have a : 0 ≤ Λ 0 0 ^ 2 - 1 := by rw [← r]; positivity
    calc (Λ 0 0 ^ 2 - 1) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ (Λ 0 0 ^ 2 - 1) * v 0 ^ 2 := mul_le_mul_of_nonneg_left (by linarith) a
      _ < _ := by nlinarith [pow_pos v0 2]
  rw [e]
  linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq l (by positivity))).1]

lemma lor_one : Lor 1 := ⟨by simp, by simp⟩

lemma Lor.mul (h : Lor Λ) (k : Lor M) : Lor (Λ * M) := by
  refine ⟨?_, ?_⟩
  · calc (Λ * M)ᵀ * eta * (Λ * M) = Mᵀ * (Λᵀ * eta * Λ) * M := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = eta := by rw [h.1, k.1]
  · have := h.time (v := fun i => M i 0) k.2 (by
      have := k.tr.row
      simp only [Matrix.transpose_apply] at this
      unfold Mink.Q; linarith)
    exact this

lemma Lor.det (h : Lor Λ) : IsUnit Λ.det := by
  have a : (eta * Λᵀ * eta) * Λ = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, h.1, eta_sq]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 a))

lemma Lor.inv_eq (h : Lor Λ) : Λ⁻¹ = eta * Λᵀ * eta :=
  Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, h.1, eta_sq])

lemma Lor.inv (h : Lor Λ) : Lor Λ⁻¹ := by
  have a := h.tr.1
  rw [Matrix.transpose_transpose] at a
  rw [h.inv_eq]
  refine ⟨?_, ?_⟩
  · have t : etaᵀ = eta := Matrix.diagonal_transpose _
    calc (eta * Λᵀ * eta)ᵀ * eta * (eta * Λᵀ * eta) = eta * Λ * eta * (eta * eta) * Λᵀ * eta := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, t, Matrix.mul_assoc]
      _ = eta * (Λ * eta * Λᵀ) * eta := by rw [eta_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = eta := by rw [a, eta_sq, Matrix.one_mul]
  · simpa [eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] using h.2

/-! ### The light cone -/

/-- The point `(|p|, p)` of the forward light cone. -/
noncomputable def sh (p : P) : Fin 4 → ℝ := ![‖p‖, p 0, p 1, p 2]

/-- The action of a matrix on the light cone. -/
noncomputable def bst (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : P) : P := sp (Λ *ᵥ sh p)

lemma sh_cont : Continuous sh := by unfold sh; fun_prop

lemma bst_cont (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Continuous (bst Λ) := by
  have := sh_cont
  exact sp_cont.comp (by fun_prop)

lemma sh_Q (p : P) : Q (sh p) = 0 := by
  have := EuclideanSpace.norm_sq_eq p
  rw [Fin.sum_univ_three] at this
  simp only [Real.norm_eq_abs, sq_abs] at this
  simp [Q, sh]; linarith

lemma sh_sp {v : Fin 4 → ℝ} (v0 : 0 ≤ v 0) (q : Q v = 0) : sh (sp v) = v := by
  have n : ‖sp v‖ = v 0 := by
    rw [← abs_of_nonneg v0, ← abs_of_nonneg (norm_nonneg (sp v)), ← sq_eq_sq_iff_abs_eq_abs, sp_norm]; unfold Q at q; linarith
  ext i; fin_cases i <;> simp [sh, n] <;> simp [sp]

lemma sp_sh (p : P) : sp (sh p) = p := by ext i; fin_cases i <;> simp [sp, sh]

lemma sh_zero : sh 0 = 0 := by ext i; fin_cases i <;> simp [sh]

lemma sh_bst (h : Lor Λ) (p : P) : sh (bst Λ p) = Λ *ᵥ sh p := by
  refine sh_sp ?_ (by rw [h.Q, sh_Q])
  by_cases k : p = 0
  · rw [k, sh_zero, Matrix.mulVec_zero]; rfl
  · exact (h.time (by simpa [sh] using k) (sh_Q p).ge).le

lemma bst_mul (_ : Lor Λ) (k : Lor M) (p : P) : bst (Λ * M) p = bst Λ (bst M p) := by
  rw [bst, bst, sh_bst k, Matrix.mulVec_mulVec]

lemma bst_one (p : P) : bst 1 p = p := by rw [bst, Matrix.one_mulVec, sp_sh]

/-! ### Invariance -/

/-- Two finite measures with the same exponential moments in a neighbourhood of zero are equal. -/
lemma mgf_ext {μ ν : Measure P} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : ℝ → P → ℝ}
    (hμ : ∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂μ = ENNReal.ofReal (F s x))
    (hν : ∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂ν = ENNReal.ofReal (F s x)) : μ = ν := by
  refine Measure.ext_of_charFun ?_
  funext x
  set X : P → ℝ := fun p => ⟪x, p⟫ with hX
  set δ : ℝ := 1 / (‖x‖ + 1) with hδ
  have d0 : 0 < δ := by positivity
  have sm : ∀ s : ℝ, |s| < δ → |s| * ‖x‖ < 1 := fun s hs => by
    have := (lt_div_iff₀ (by positivity)).1 hs
    nlinarith [abs_nonneg s]
  have m : ∀ (ρ : Measure P) (s : ℝ), AEStronglyMeasurable (fun p => Real.exp (s * X p)) ρ := fun ρ s => (by simp only [hX]; fun_prop : Continuous _).aestronglyMeasurable
  have int : ∀ ρ : Measure P, (∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂ρ = ENNReal.ofReal (F s x)) → ∀ s : ℝ, |s| < δ → Integrable (fun p => Real.exp (s * X p)) ρ := fun ρ h s hs => by
    refine ⟨m ρ s, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => (Real.exp_pos _).le), h s x (sm s hs)]
    exact ENNReal.ofReal_lt_top
  have sub : ∀ ρ : Measure P, (∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂ρ = ENNReal.ofReal (F s x)) →
      Set.Ioo (-δ) δ ⊆ interior (ProbabilityTheory.integrableExpSet X ρ) := fun ρ h => isOpen_Ioo.subset_interior_iff.2 fun s hs => int ρ h s (abs_lt.2 hs)
  set S : Set ℂ := {z | z.re ∈ Set.Ioo (-δ) δ} with hS
  have So : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have Sc : IsPreconnected S := ((convex_Ioo (-δ) δ).is_linear_preimage (f := Complex.re) Complex.reLm.isLinear).isPreconnected
  have A : ∀ ρ : Measure P, (∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂ρ = ENNReal.ofReal (F s x)) → AnalyticOnNhd ℂ (ProbabilityTheory.complexMGF X ρ) S := fun ρ h =>
    DifferentiableOn.analyticOnNhd (fun z hz => (ProbabilityTheory.hasDerivAt_complexMGF (sub ρ h hz)).differentiableAt.differentiableWithinAt) So
  have fr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ProbabilityTheory.complexMGF X μ z = ProbabilityTheory.complexMGF X ν z := by
    have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) d0)] with s hs
    have hs : |s| < δ := by simpa using hs
    rw [ProbabilityTheory.complexMGF_ofReal, ProbabilityTheory.complexMGF_ofReal, ProbabilityTheory.mgf, ProbabilityTheory.mgf,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (Real.exp_pos _).le) (m μ s), integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (Real.exp_pos _).le) (m ν s),
      hμ s x (sm s hs), hν s x (sm s hs)]
  have at0 : (0 : ℂ) ∈ S := by simp [hS, d0]
  have atI : Complex.I ∈ S := by simp [hS, d0]
  have E := (A μ hμ).eqOn_of_preconnected_of_frequently_eq (A ν hν) Sc at0 fr atI
  have c : ∀ ρ : Measure P, charFun ρ x = ProbabilityTheory.complexMGF X ρ Complex.I := fun ρ => by
    rw [charFun_apply, ProbabilityTheory.complexMGF]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hX]; rw [real_inner_comm, mul_comm]
  rw [c, c]; exact E

lemma inner_sp (w : P) (v : Fin 4 → ℝ) : ⟪w, sp v⟫ = w 0 * v 1 + w 1 * v 2 + w 2 * v 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, sp]; ring

/-- **Lorentz invariance of `d³p/2|p|`.** -/
theorem cone_inv (h : Lor Λ) : MeasurePreserving (bst Λ) cone cone := by
  have mb : Measurable (bst Λ) := (bst_cont Λ).measurable
  refine ⟨mb, ?_⟩
  set d : P → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-‖p‖)) with hd
  have md : Measurable d := by simp only [hd]; fun_prop
  set F : ℝ → P → ℝ := fun s x => 2 * Real.pi / (1 - ‖s • x‖ ^ 2) with hF
  have pull : ∀ s x p, d p * ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) = ENNReal.ofReal (Real.exp (-1 * ‖p‖ + ⟪s • x, p⟫)) := fun s x p => by
    simp only [hd]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, real_inner_smul_left]; congr 2; ring
  have L1 : ∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂(cone.withDensity d) = ENNReal.ofReal (F s x) := fun s x hs => by
    rw [lintegral_withDensity_eq_lintegral_mul _ md (by fun_prop)]
    simp only [Pi.mul_apply, pull]
    rw [cone_exp (by rwa [norm_smul, Real.norm_eq_abs]), one_pow]
  have L2 : ∀ s x, |s| * ‖x‖ < 1 → ∫⁻ p, ENNReal.ofReal (Real.exp (s * ⟪x, p⟫)) ∂((cone.map (bst Λ)).withDensity d) = ENNReal.ofReal (F s x) := fun s x hs => by
    rw [lintegral_withDensity_eq_lintegral_mul _ md (by fun_prop)]
    simp only [Pi.mul_apply, pull]
    rw [lintegral_map (by fun_prop) mb]
    set w : P := s • x with hw
    have w1 : ‖w‖ < 1 := by rwa [hw, norm_smul, Real.norm_eq_abs]
    set c : Fin 4 → ℝ := ![1, -w 0, -w 1, -w 2] with hc
    have wn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
    have cQ : Q c = 1 - ‖w‖ ^ 2 := by rw [wn]; simp [Q, hc]; ring
    have cp : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set b : Fin 4 → ℝ := Λᵀ *ᵥ c with hb
    have bQ : Q b = 1 - ‖w‖ ^ 2 := by rw [hb, h.tr.Q, cQ]
    have b0 : 0 < b 0 := h.tr.time (by simp [hc]) (by rw [cQ]; exact cp.le)
    have bn : ‖-sp b‖ ^ 2 = b 0 ^ 2 - (1 - ‖w‖ ^ 2) := by rw [norm_neg, sp_norm, ← bQ]; unfold Q; ring
    have e : ∀ p, -1 * ‖bst Λ p‖ + ⟪w, bst Λ p⟫ = -b 0 * ‖p‖ + ⟪-sp b, p⟫ := fun p => by
      have a1 : ‖bst Λ p‖ = (Λ *ᵥ sh p) 0 := by rw [← sh_bst h]; rfl
      have a2 : ⟪w, bst Λ p⟫ = w 0 * (Λ *ᵥ sh p) 1 + w 1 * (Λ *ᵥ sh p) 2 + w 2 * (Λ *ᵥ sh p) 3 := inner_sp _ _
      have a3 : -1 * ‖bst Λ p‖ + ⟪w, bst Λ p⟫ = -(c ⬝ᵥ (Λ *ᵥ sh p)) := by
        rw [a1, a2]; simp [hc, dotProduct, Fin.sum_univ_four]; ring
      have a4 : ⟪-sp b, p⟫ = -(b 1 * p 0 + b 2 * p 1 + b 3 * p 2) := by
        rw [inner_neg_left, real_inner_comm, inner_sp]; ring
      rw [a3, a4, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hb]
      simp [dotProduct, Fin.sum_univ_four, sh]; ring
    simp only [e]
    rw [cone_exp (by rw [← abs_of_pos b0, ← abs_of_nonneg (norm_nonneg (-sp b))]; exact sq_lt_sq.1 (by rw [bn]; linarith)), bn]
    congr 2; ring
  have f1 : IsFiniteMeasure (cone.withDensity d) := ⟨by
    have := L1 0 0 (by simp); simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_one] at this
    rw [this]; exact ENNReal.ofReal_lt_top⟩
  have f2 : IsFiniteMeasure ((cone.map (bst Λ)).withDensity d) := ⟨by
    have := L2 0 0 (by simp); simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_one] at this
    rw [this]; exact ENNReal.ofReal_lt_top⟩
  have k := mgf_ext L2 L1
  have nz : ∀ ρ : Measure P, (ρ.withDensity d).withDensity (fun p => (d p)⁻¹) = ρ := fun ρ =>
    withDensity_inv_same md (ae_of_all _ fun p => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (ae_of_all _ fun p => ENNReal.ofReal_ne_top)
  rw [← nz (cone.map (bst Λ)), k, nz]

end DSTriviality.Mink
