import Mathlib

/-!
# Gaussian limits from exponential moments in a quadrant

`diff_gauss`: let `(A_n, B_n)` be pairs of random variables, symmetric under `(A, B) ↦ (-A, -B)`, with
`E exp(p A_n + q B_n) - exp(½(α_n p² + 2 β_n p q + γ_n q²)) → 0` for all `p, q ≥ 0`, and `α_n, β_n, γ_n` bounded.  Then
`E exp(i t (A_n - B_n)) - exp(-½ t² (α_n - 2 β_n + γ_n)) → 0` for all real `t`.
This is how test functions of both signs are treated: `A` and `B` belong to the positive and the negative part.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.GaussLimit

/-- The quadratic form. -/
noncomputable def qf (α β γ p q : ℝ) : ℝ := (α * p ^ 2 + 2 * β * p * q + γ * q ^ 2) / 2

/-- Weak convergence and bounded second moments give convergence of the integrals of a nonnegative continuous function. -/
lemma tendsto_int {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] {ν : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 μ)) {f : E → ℝ} (fc : Continuous f) (f0 : ∀ x, 0 ≤ f x) {K : ℝ}
    (i2 : ∀ n, Integrable (fun x => f x ^ 2) (ν n : Measure E)) (hK : ∀ n, ∫ x, f x ^ 2 ∂(ν n : Measure E) ≤ K) :
    Integrable f (μ : Measure E) ∧ Tendsto (fun n => ∫ x, f x ∂(ν n : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  have K0 : 0 ≤ K := (integral_nonneg fun x => sq_nonneg _).trans (hK 0)
  have i1 : ∀ n, Integrable f (ν n : Measure E) := fun n => by
    refine ((integrable_const (1 : ℝ)).add (i2 n)).mono' fc.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (f0 x), Pi.add_apply]; nlinarith [sq_nonneg (f x - 1), f0 x]
  -- truncation
  let g : ℕ → BoundedContinuousFunction E ℝ := fun M => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) M) (by fun_prop) M fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (f0 x) (Nat.cast_nonneg M))]; exact min_le_right _ _
  have gv : ∀ M x, g M x = min (f x) M := fun _ _ => rfl
  have gl : ∀ M, Tendsto (fun n => ∫ x, g M x ∂(ν n : Measure E)) atTop (𝓝 (∫ x, g M x ∂(μ : Measure E))) := fun M =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (g M)
  have cut : ∀ (M : ℕ) (n : ℕ), 0 < M → ∫ x, g M x ∂(ν n : Measure E) ≤ ∫ x, f x ∂(ν n : Measure E) ∧
      ∫ x, f x ∂(ν n : Measure E) ≤ ∫ x, g M x ∂(ν n : Measure E) + K / M := fun M n hM => by
    have M0 : (0 : ℝ) < M := by exact_mod_cast hM
    refine ⟨integral_mono ((g M).integrable _) (i1 n) fun x => min_le_left _ _, ?_⟩
    have : ∫ x, f x ∂(ν n : Measure E) ≤ ∫ x, (g M x + f x ^ 2 / M) ∂(ν n : Measure E) := by
      refine integral_mono (i1 n) (((g M).integrable _).add ((i2 n).div_const _)) fun x => ?_
      dsimp only
      rw [gv]
      rcases le_total (f x) M with k | k
      · rw [min_eq_left k]; have : 0 ≤ f x ^ 2 / M := by positivity
        linarith
      · rw [min_eq_right k]
        have : f x ≤ f x ^ 2 / M := by rw [le_div_iff₀ M0]; nlinarith [f0 x]
        linarith
    refine this.trans ?_
    rw [integral_add ((g M).integrable _) ((i2 n).div_const _), integral_div]
    gcongr
    exact hK n
  have K1 : ∀ n, ∫ x, f x ∂(ν n : Measure E) ≤ 1 + K := fun n => by
    have : ∫ x, f x ∂(ν n : Measure E) ≤ ∫ x, (1 + f x ^ 2) ∂(ν n : Measure E) :=
      integral_mono (i1 n) ((integrable_const (1 : ℝ)).add (i2 n)) fun x => by dsimp only; nlinarith [sq_nonneg (f x - 1), f0 x]
    refine this.trans ?_
    rw [integral_add (integrable_const _) (i2 n)]
    simpa using hK n
  have gb : ∀ M : ℕ, 0 < M → ∫ x, g M x ∂(μ : Measure E) ≤ 1 + K := fun M hM =>
    le_of_tendsto (gl M) (Eventually.of_forall fun n => (cut M n hM).1.trans (K1 n))
  -- monotone convergence
  have li : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure E) ≤ ENNReal.ofReal (1 + K) := by
    have e : ∀ x, ENNReal.ofReal (f x) = ⨆ M : ℕ, ENNReal.ofReal (g M x) := fun x => by
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨M, hM⟩ := exists_nat_ge (f x)
      refine le_trans (le_of_eq ?_) (le_iSup _ M)
      rw [gv, min_eq_left hM]
    simp only [e]
    rw [lintegral_iSup (fun M => ((g M).continuous.measurable).ennreal_ofReal) fun M N hMN x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hMN))]
    refine iSup_le fun M => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((g M).integrable _) (ae_of_all _ fun x => le_min (f0 x) (Nat.cast_nonneg M))]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (integral_mono ((g M).integrable _) ((g (M + 1)).integrable _) fun x => ?_) (gb (M + 1) M.succ_pos)
    exact min_le_min_left _ (by push_cast; linarith)
  have im : Integrable f (μ : Measure E) := by
    refine ⟨fc.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ f0)]
    exact li.trans_lt ENNReal.ofReal_lt_top
  refine ⟨im, ?_⟩
  have gm : Tendsto (fun M : ℕ => ∫ x, g M x ∂(μ : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence f (fun M => (g M).continuous.measurable.aestronglyMeasurable) im (fun M => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, gv, abs_of_nonneg (le_min (f0 x) (Nat.cast_nonneg M))]; exact min_le_left _ _
    · obtain ⟨M, hM⟩ := exists_nat_ge (f x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with N hN
      rw [gv, min_eq_left (hM.trans (by exact_mod_cast hN))]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have kM : Tendsto (fun M : ℕ => K / M) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat K
  obtain ⟨M, h1, h2, h3⟩ := ((Metric.tendsto_nhds.1 gm (ε / 3) (by positivity)).and
    ((kM.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 3))).and (eventually_gt_atTop 0))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (gl M) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  obtain ⟨b1, b2⟩ := cut M n h3
  rw [Real.dist_eq] at h1 a ⊢
  rw [abs_lt] at h1 a ⊢
  constructor <;> linarith [h1.1, h1.2, a.1, a.2]

/-- A law on `ℝ` with a Gaussian moment generating function. -/
lemma gauss_of_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ} (h : ∀ p : ℝ, ∫ x, Real.exp (p * x) ∂μ = Real.exp (v * p ^ 2 / 2))
    : 0 ≤ v ∧ μ = gaussianReal 0 v.toNNReal := by
  have ii : ∀ p : ℝ, Integrable (fun x => Real.exp (p * x)) μ := fun p => by
    by_contra k
    have := h p
    rw [integral_undef k] at this
    exact (Real.exp_pos _).ne this
  have hv : 0 ≤ v := by
    have a : (2 : ℝ) ≤ ∫ x, (Real.exp (1 * x) + Real.exp (-1 * x)) ∂μ := by
      have : ∫ _x : ℝ, (2 : ℝ) ∂μ = 2 := by simp
      rw [← this]
      refine integral_mono (integrable_const _) ((ii 1).add (ii (-1))) fun x => ?_
      dsimp only
      linarith [Real.add_one_le_exp (1 * x), Real.add_one_le_exp (-1 * x)]
    rw [integral_add (ii 1) (ii (-1)), h, h] at a
    norm_num at a
    have : 1 ≤ Real.exp (v / 2) := by linarith
    linarith [Real.one_le_exp_iff.1 this]
  refine ⟨hv, Measure.ext_of_complexMGF_id_eq ?_⟩
  have e : mgf id μ = mgf id (gaussianReal 0 v.toNNReal) := by
    rw [mgf_id_gaussianReal]
    ext p
    unfold mgf
    simp only [id, zero_mul, zero_add, Real.coe_toNNReal v hv]
    exact h p
  have s : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall fun p => ii p
  have := eqOn_complexMGF_of_mgf e
  rw [s, interior_univ] at this
  ext z
  exact this (Set.mem_univ z.re)

variable {ν : ℕ → ProbabilityMeasure (ℝ × ℝ)} {α β γ : ℕ → ℝ} {H : ℝ}

lemma int_neg (sym : ∀ n, (ν n : Measure (ℝ × ℝ)).map Neg.neg = ν n) (n : ℕ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    ∫ x, f (-x) ∂(ν n : Measure (ℝ × ℝ)) = ∫ x, f x ∂(ν n : Measure (ℝ × ℝ)) := by
  conv_rhs => rw [← sym n]
  rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]

/-- The exponential moments are bounded for all real `p`, `q`. -/
lemma mom_bound (int : ∀ n p q, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (ν n : Measure (ℝ × ℝ)))
    (sym : ∀ n, (ν n : Measure (ℝ × ℝ)).map Neg.neg = ν n) (bd : ∀ n, |α n| ≤ H ∧ |β n| ≤ H ∧ |γ n| ≤ H)
    (h : ∀ p q, 0 ≤ p → 0 ≤ q → Tendsto (fun n => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) - Real.exp (qf (α n) (β n) (γ n) p q)) atTop (𝓝 0))
    (p q : ℝ) : ∃ K : ℝ, ∀ n, ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) ≤ K := by
  have quad : ∀ p q, 0 ≤ p → 0 ≤ q → ∃ K : ℝ, ∀ n, ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) ≤ K := fun p q hp hq => by
    obtain ⟨B, hB⟩ := (h p q hp hq).bddAbove_range
    refine ⟨B + Real.exp (qf H H H p q), fun n => ?_⟩
    have b := hB (Set.mem_range_self n)
    have : qf (α n) (β n) (γ n) p q ≤ qf H H H p q := by
      obtain ⟨b1, b2, b3⟩ := bd n
      have := (abs_le.1 b1).2
      have := (abs_le.1 b2).2
      have := (abs_le.1 b3).2
      unfold qf; gcongr
    linarith [Real.exp_le_exp.2 this]
  have one : ∀ p, ∃ K : ℝ, ∀ n, ∫ x : ℝ × ℝ, Real.exp (p * x.1 + 0 * x.2) ∂(ν n : Measure (ℝ × ℝ)) ≤ K := fun p => by
    rcases le_total 0 p with hp | hp
    · exact quad p 0 hp le_rfl
    · obtain ⟨K, hK⟩ := quad (-p) 0 (by linarith) le_rfl
      refine ⟨K, fun n => le_trans (le_of_eq ?_) (hK n)⟩
      rw [← int_neg sym n _ (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp
  have two : ∀ q, ∃ K : ℝ, ∀ n, ∫ x : ℝ × ℝ, Real.exp (0 * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) ≤ K := fun p => by
    rcases le_total 0 p with hp | hp
    · exact quad 0 p le_rfl hp
    · obtain ⟨K, hK⟩ := quad 0 (-p) le_rfl (by linarith)
      refine ⟨K, fun n => le_trans (le_of_eq ?_) (hK n)⟩
      rw [← int_neg sym n _ (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp
  obtain ⟨K₁, h₁⟩ := one (2 * p)
  obtain ⟨K₂, h₂⟩ := two (2 * q)
  refine ⟨K₁ + K₂, fun n => le_trans ?_ (add_le_add (h₁ n) (h₂ n))⟩
  rw [← integral_add (int n _ _) (int n _ _)]
  refine integral_mono (int n p q) ((int n _ _).add (int n _ _)) fun x => ?_
  dsimp only
  have e1 : Real.exp (2 * p * x.1 + 0 * x.2) = Real.exp (p * x.1) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (0 * x.1 + 2 * q * x.2) = Real.exp (q * x.2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e1, e2, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (p * x.1) - Real.exp (q * x.2)), sq_nonneg (Real.exp (p * x.1)), sq_nonneg (Real.exp (q * x.2))]

lemma tight (K : ℝ) (int : ∀ n p q, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (ν n : Measure (ℝ × ℝ)))
    (hK : ∀ n, ∫ x : ℝ × ℝ, Real.exp (1 * x.1 + 0 * x.2) ∂(ν n : Measure (ℝ × ℝ)) + ∫ x : ℝ × ℝ, Real.exp (-1 * x.1 + 0 * x.2) ∂(ν n : Measure (ℝ × ℝ))
      + (∫ x : ℝ × ℝ, Real.exp (0 * x.1 + 1 * x.2) ∂(ν n : Measure (ℝ × ℝ)) + ∫ x : ℝ × ℝ, Real.exp (0 * x.1 + -1 * x.2) ∂(ν n : Measure (ℝ × ℝ))) ≤ K) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ Set.range ν} := by
  have K0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have up : Tendsto (fun r : ℝ => ENNReal.ofReal (K * Real.exp (-r))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun _ => zero_le) fun r => ?_
  refine iSup₂_le fun μ hμ => ?_
  obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ
  set F : ℝ × ℝ → ℝ := fun x => Real.exp (1 * x.1 + 0 * x.2) + Real.exp (-1 * x.1 + 0 * x.2) + (Real.exp (0 * x.1 + 1 * x.2) + Real.exp (0 * x.1 + -1 * x.2)) with hF
  have iF : Integrable F (ν n : Measure (ℝ × ℝ)) := ((int n _ _).add (int n _ _)).add ((int n _ _).add (int n _ _))
  have eF : ∫ x, F x ∂(ν n : Measure (ℝ × ℝ)) ≤ K := by
    refine le_trans (le_of_eq ?_) (hK n)
    simp only [hF]
    rw [integral_add (f := fun x : ℝ × ℝ => Real.exp (1 * x.1 + 0 * x.2) + Real.exp (-1 * x.1 + 0 * x.2))
      (g := fun x : ℝ × ℝ => Real.exp (0 * x.1 + 1 * x.2) + Real.exp (0 * x.1 + -1 * x.2)) ((int n _ _).add (int n _ _)) ((int n _ _).add (int n _ _)), integral_add (int n _ _) (int n _ _), integral_add (int n _ _) (int n _ _)]
  have F0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ F0) iF (Real.exp r)
  have sub : {x : ℝ × ℝ | r < ‖x‖} ⊆ {x | Real.exp r ≤ F x} := fun x hx => by
    have hx : r < ‖x‖ := hx
    change Real.exp r ≤ F x
    rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs, lt_abs, lt_abs] at hx
    have a1 := Real.exp_pos (1 * x.1 + 0 * x.2)
    have a2 := Real.exp_pos (-1 * x.1 + 0 * x.2)
    have a3 := Real.exp_pos (0 * x.1 + 1 * x.2)
    have a4 := Real.exp_pos (0 * x.1 + -1 * x.2)
    rw [hF]; dsimp only
    rcases hx with (k | k) | (k | k)
    · have := Real.exp_le_exp.2 (show r ≤ 1 * x.1 + 0 * x.2 by linarith); linarith
    · have := Real.exp_le_exp.2 (show r ≤ -1 * x.1 + 0 * x.2 by linarith); linarith
    · have := Real.exp_le_exp.2 (show r ≤ 0 * x.1 + 1 * x.2 by linarith); linarith
    · have := Real.exp_le_exp.2 (show r ≤ 0 * x.1 + -1 * x.2 by linarith); linarith
  refine (measure_mono sub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact M.trans eF

/-- **Gaussian limits for differences.** -/
theorem diff_gauss (int : ∀ n p q, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (ν n : Measure (ℝ × ℝ)))
    (sym : ∀ n, (ν n : Measure (ℝ × ℝ)).map Neg.neg = ν n) (bd : ∀ n, |α n| ≤ H ∧ |β n| ≤ H ∧ |γ n| ≤ H)
    (h : ∀ p q, 0 ≤ p → 0 ≤ q → Tendsto (fun n => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) - Real.exp (qf (α n) (β n) (γ n) p q)) atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun n => ∫ x : ℝ × ℝ, Complex.exp ((t * (x.1 - x.2) : ℝ) * Complex.I) ∂(ν n : Measure (ℝ × ℝ))
      - (Real.exp (-(α n - 2 * β n + γ n) * t ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have MB := mom_bound int sym bd h
  have T : IsTightMeasureSet {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ Set.range ν} := by
    obtain ⟨K₁, h₁⟩ := MB 1 0
    obtain ⟨K₂, h₂⟩ := MB (-1) 0
    obtain ⟨K₃, h₃⟩ := MB 0 1
    obtain ⟨K₄, h₄⟩ := MB 0 (-1)
    exact tight (K₁ + K₂ + (K₃ + K₄)) int fun n => add_le_add (add_le_add (h₁ n) (h₂ n)) (add_le_add (h₃ n) (h₄ n))
  have C := isCompact_closure_of_isTightMeasureSet T
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a convergent subsequence
  have C2 : IsCompact (closure (Set.range ν) ×ˢ (Set.Icc (-H) H ×ˢ (Set.Icc (-H) H ×ˢ Set.Icc (-H) H))) :=
    C.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨⟨μ, A, B, G⟩, -, φ, hφ, L⟩ := C2.tendsto_subseq (x := fun k => (ν (ns k), α (ns k), β (ns k), γ (ns k))) fun k =>
    ⟨subset_closure ⟨_, rfl⟩, abs_le.1 (bd _).1, abs_le.1 (bd _).2.1, abs_le.1 (bd _).2.2⟩
  refine ⟨φ, ?_⟩
  have m : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have Lν : Tendsto (fun k => ν (ns (φ k))) atTop (𝓝 μ) := (continuous_fst.tendsto _).comp L
  have LA : Tendsto (fun k => α (ns (φ k))) atTop (𝓝 A) := ((continuous_fst.comp continuous_snd).tendsto _).comp L
  have LB : Tendsto (fun k => β (ns (φ k))) atTop (𝓝 B) := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp L
  have LG : Tendsto (fun k => γ (ns (φ k))) atTop (𝓝 G) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp L
  -- exponential moments of the limit
  have E : ∀ p q : ℝ, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (μ : Measure (ℝ × ℝ)) ∧
      Tendsto (fun k => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν (ns (φ k)) : Measure (ℝ × ℝ))) atTop (𝓝 (∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(μ : Measure (ℝ × ℝ)))) := fun p q => by
    obtain ⟨K, hK⟩ := MB (2 * p) (2 * q)
    have e : (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2) ^ 2) = fun x => Real.exp (2 * p * x.1 + 2 * q * x.2) := by
      ext x; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    refine tendsto_int Lν (by fun_prop) (fun _ => (Real.exp_pos _).le) (K := K) (fun k => ?_) fun k => ?_
    · rw [e]; exact int _ _ _
    · rw [e]; exact hK _
  set M : ℝ → ℝ → ℝ := fun p q => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(μ : Measure (ℝ × ℝ)) with hM
  have M1 : ∀ p q, 0 ≤ p → 0 ≤ q → M p q = Real.exp (qf A B G p q) := fun p q hp hq => by
    have l1 := (E p q).2
    have l2 : Tendsto (fun k => Real.exp (qf (α (ns (φ k))) (β (ns (φ k))) (γ (ns (φ k))) p q)) atTop (𝓝 (Real.exp (qf A B G p q))) := by
      refine (Real.continuous_exp.tendsto _).comp ?_
      unfold qf
      exact ((((LA.mul_const _).add (((LB.const_mul 2).mul_const p).mul_const q)).add (LG.mul_const _)).div_const 2)
    have l3 := (h p q hp hq).comp m
    have := l3.add l2
    simp only [Function.comp_def, sub_add_cancel, zero_add] at this
    exact tendsto_nhds_unique l1 this
  have Msym : ∀ p q, M (-p) (-q) = M p q := fun p q => by
    refine tendsto_nhds_unique (E (-p) (-q)).2 ((E p q).2.congr fun k => ?_)
    rw [← int_neg sym _ _ (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  -- analytic continuation in `q`
  have M2 : ∀ p q, 0 ≤ p → M p q = Real.exp (qf A B G p q) := fun p q hp => by
    set μp : Measure (ℝ × ℝ) := (μ : Measure (ℝ × ℝ)).withDensity fun x => ENNReal.ofReal (Real.exp (p * x.1)) with hμp
    have md : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (Real.exp (p * x.1)) := by fun_prop
    have e : ∀ q (x : ℝ × ℝ), (ENNReal.ofReal (Real.exp (p * x.1))).toReal • Real.exp (q * x.2) = Real.exp (p * x.1 + q * x.2) := fun q x => by
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.exp_add]
    have g : ∀ q, mgf (fun x : ℝ × ℝ => x.2) μp q = M p q := fun q => by
      unfold mgf
      rw [hμp, integral_withDensity_eq_integral_toReal_smul md (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]
      rfl
    have iu : integrableExpSet (fun x : ℝ × ℝ => x.2) μp = Set.univ := Set.eq_univ_of_forall fun q => by
      change Integrable _ μp
      rw [hμp, integrable_withDensity_iff_integrable_smul' md (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]
      exact (E p q).1
    have an : AnalyticOnNhd ℝ (mgf (fun x : ℝ × ℝ => x.2) μp) Set.univ := by
      have := analyticOnNhd_mgf (X := fun x : ℝ × ℝ => x.2) (μ := μp)
      rwa [iu, interior_univ] at this
    have an2 : AnalyticOnNhd ℝ (fun q => Real.exp (qf A B G p q)) Set.univ := fun q _ => by
      unfold qf; fun_prop
    have := an.eqOn_of_preconnected_of_eventuallyEq an2 isPreconnected_univ (Set.mem_univ (1 : ℝ)) (by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with q hq
      rw [g]; exact M1 p q hp hq.le)
    rw [← g]; exact this (Set.mem_univ q)
  have M3 : ∀ p, M p (-p) = Real.exp ((A - 2 * B + G) * p ^ 2 / 2) := fun p => by
    rcases le_total 0 p with hp | hp
    · rw [M2 p _ hp]; congr 1; unfold qf; ring
    · have := Msym (-p) p
      rw [neg_neg] at this
      rw [this, M2 (-p) _ (by linarith)]; congr 1; unfold qf; ring
  -- the law of the difference
  have md : Measurable fun x : ℝ × ℝ => x.1 - x.2 := by fun_prop
  have : IsProbabilityMeasure ((μ : Measure (ℝ × ℝ)).map fun x => x.1 - x.2) := (Measure.isProbabilityMeasure_map_iff md.aemeasurable).2 inferInstance
  obtain ⟨hv, gs⟩ := gauss_of_mgf (μ := (μ : Measure (ℝ × ℝ)).map fun x => x.1 - x.2) (v := A - 2 * B + G) fun p => by
    rw [integral_map md.aemeasurable (by fun_prop), ← M3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; congr 1; ring
  have cf : ∫ x : ℝ × ℝ, Complex.exp ((t * (x.1 - x.2) : ℝ) * Complex.I) ∂(μ : Measure (ℝ × ℝ)) = (Real.exp (-(A - 2 * B + G) * t ^ 2 / 2) : ℂ) := by
    have c := charFun_gaussianReal (μ := 0) (v := (A - 2 * B + G).toNNReal) t
    rw [← gs, charFun_apply_real, integral_map md.aemeasurable (by fun_prop)] at c
    push_cast at c ⊢
    rw [c]
    congr 1
    rw [Real.coe_toNNReal _ hv]
    push_cast; ring
  -- convergence
  have w : Tendsto (fun k => ∫ x : ℝ × ℝ, Complex.exp ((t * (x.1 - x.2) : ℝ) * Complex.I) ∂(ν (ns (φ k)) : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ x : ℝ × ℝ, Complex.exp ((t * (x.1 - x.2) : ℝ) * Complex.I) ∂(μ : Measure (ℝ × ℝ)))) := by
    let F : BoundedContinuousFunction (ℝ × ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ × ℝ => Complex.exp ((t * (x.1 - x.2) : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 Lν F
  have r : Tendsto (fun k => (Real.exp (-(α (ns (φ k)) - 2 * β (ns (φ k)) + γ (ns (φ k))) * t ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-(A - 2 * B + G) * t ^ 2 / 2) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact (((LA.sub (LB.const_mul 2)).add LG).neg.mul_const _).div_const 2
  have := w.sub r
  rwa [cf, sub_self] at this

end DSTriviality.GaussLimit
