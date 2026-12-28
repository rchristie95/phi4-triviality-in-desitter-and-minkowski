import FixedCoupling.RgNorm3

/-!
`notes/t2_t4_norms.md`, Lemma 2 (c): the Taylor norm of an expectation is at most the expectation of
the Taylor norm.

`norm_expect`: `(Ω, μ)` is the space of the noise and of the random parameters `(ζ, s)`, and
`F φ o` the integrand, smooth in `φ`, measurable in `o`. The assumption of the text, that
`sup_(p ψ ≤ r) ‖F(·; o)‖_(T(φ + ψ))` has finite expectation for some `r > 0`, is written as a bound
by an integrable function `g` (so the measurability of the supremum is not needed). `norm_expect_shift`
is the special case `F(φ + ζ)`.

Differences: nothing about Gaussian measures is used, `μ` is any measure. `E` is finite-dimensional and
`p` a continuous seminorm, which is automatic there. `F` is smooth for every `o`, the bound holds for
almost every `o`. The values are in a real Banach space.
-/

open scoped NNReal ContDiff Topology
open Finset MeasureTheory Filter
local notation:10000 n "!" => Nat.factorial n
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The operator norm is bounded by the norm with the test functions of `p`. -/
theorem norm_op_le_T (p : Seminorm ℝ E) {C : ℝ} (hC : 0 ≤ C) (hp : ∀ x, p x ≤ C * ‖x‖) (F : E → A)
    (n : ℕ) (φ : E) (hT : norm_T p F φ ≠ ⊤) :
    ‖iteratedFDeriv ℝ n F φ‖ ≤ C ^ n * (n ! * (norm_T p F φ).toReal) := by
  have hA : norm_A p F n φ ≠ ⊤ := ne_top_of_le_ne_top hT (norm_A_le_T p F n φ)
  have hD : norm_D p F n φ ≠ ⊤ := by
    rw [norm_D_eq]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hA
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  refine (norm_apply_le p F φ hD m (fun i => C * ‖m i‖) fun i => hp _).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_D_eq,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have := ENNReal.toReal_mono hT (norm_A_le_T p F n φ)
  calc _ = C ^ n * (n ! * (norm_A p F n φ).toReal) * ∏ i, ‖m i‖ := by ring
    _ ≤ _ := by gcongr

/-- Measurability of a derivative in a parameter. -/
theorem norm_aesm_fderiv [FiniteDimensional ℝ E] {G : E → Ω → A}
    (hm : ∀ x, AEStronglyMeasurable (G x) μ) (hd : ∀ o, Differentiable ℝ fun x => G x o) (x : E) :
    AEStronglyMeasurable (fun o => fderiv ℝ (fun y => G y o) x) μ := by
  classical
  let b := Module.finBasis ℝ E
  have h1 : ∀ v : E, AEStronglyMeasurable (fun o => fderiv ℝ (fun y => G y o) x v) μ := by
    intro v
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (k : ℕ) o => ((k : ℝ) + 1) • (G (x + ((k : ℝ) + 1)⁻¹ • v) o - G x o))
      (fun k => ((hm _).sub (hm _)).const_smul _) (Eventually.of_forall fun o => ?_)
    have h2 : HasDerivAt (fun t : ℝ => G (x + t • v) o) (fderiv ℝ (fun y => G y o) x v) 0 :=
      ((hd o) x).hasFDerivAt.hasLineDerivAt v
    have h5 := h2.tendsto_slope
    have h6 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact inv_ne_zero this.ne'
    refine (h5.comp h6).congr fun k => ?_
    simp [slope_def_module]
  have h7 : ∀ T : E →L[ℝ] A, T = ∑ i, ContinuousLinearMap.smulRightL (𝕜 := ℝ) (𝕜₂ := ℝ) (S := ℝ) (E := E) (F := A)
      (LinearMap.toContinuousLinearMap (b.coord i)) (T (b i)) := by
    intro T
    ext v
    have h9 : T v = ∑ i, b.repr v i • T (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    simpa using h9
  have h8 : (fun o => fderiv ℝ (fun y => G y o) x) = fun o => ∑ i,
      ContinuousLinearMap.smulRightL (𝕜 := ℝ) (𝕜₂ := ℝ) (S := ℝ) (E := E) (F := A) (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv ℝ (fun y => G y o) x (b i)) := funext fun o => h7 _
  rw [h8]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (h1 _)

theorem norm_aesm_iter [FiniteDimensional ℝ E] {F : E → Ω → A}
    (hm : ∀ x, AEStronglyMeasurable (F x) μ) (hF : ∀ o, ContDiff ℝ ∞ fun x => F x o) (n : ℕ) :
    ∀ x, AEStronglyMeasurable (fun o => iteratedFDeriv ℝ n (fun y => F y o) x) μ := by
  induction n with
  | zero =>
    intro x
    exact ((continuousMultilinearCurryFin0 ℝ E A).symm.continuous).comp_aestronglyMeasurable (hm x)
  | succ n ih =>
    intro x
    have h1 := norm_aesm_fderiv (G := fun y o => iteratedFDeriv ℝ n (fun z => F z o) y) ih
      (fun o => (hF o).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)) x
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
      A).symm.continuous).comp_aestronglyMeasurable h1

variable [CompleteSpace A]

omit [CompleteSpace A] in
/-- Differentiation under the expectation, one step. -/
theorem norm_int_step [FiniteDimensional ℝ E] {G : E → Ω → A} {U : Set E} {x : E} (hx : U ∈ 𝓝 x)
    (hm : ∀ y, AEStronglyMeasurable (G y) μ) (hi : Integrable (G x) μ)
    (hd : ∀ o, Differentiable ℝ fun y => G y o) {bd : Ω → ℝ} (hbi : Integrable bd μ)
    (hb : ∀ᵐ o ∂μ, ∀ y ∈ U, ‖fderiv ℝ (fun z => G z o) y‖ ≤ bd o) (v : E) :
    fderiv ℝ (fun y => ∫ o, G y o ∂μ) x v = ∫ o, fderiv ℝ (fun z => G z o) x v ∂μ := by
  have h0 := norm_aesm_fderiv hm hd x
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le hx (Eventually.of_forall hm) hi h0 hb hbi
    (Eventually.of_forall fun o y _ => (hd o y).hasFDerivAt)
  rw [h1.fderiv]
  refine ContinuousLinearMap.integral_apply (hbi.mono' h0 (hb.mono fun o ho => ho x ?_)) v
  exact mem_of_mem_nhds hx

/-- Differentiation under the expectation, to every order, near `φ`. -/
theorem norm_iter_integral [FiniteDimensional ℝ E] {F : E → Ω → A}
    (hm : ∀ x, AEStronglyMeasurable (F x) μ) (hF : ∀ o, ContDiff ℝ ∞ fun x => F x o) {U : Set E}
    (hU : IsOpen U) {bd : ℕ → Ω → ℝ} (hbi : ∀ n, Integrable (bd n) μ)
    (hb : ∀ n, ∀ᵐ o ∂μ, ∀ x ∈ U, ‖iteratedFDeriv ℝ n (fun y => F y o) x‖ ≤ bd n o) (n : ℕ) :
    ∀ x ∈ U, iteratedFDeriv ℝ n (fun y => ∫ o, F y o ∂μ) x
      = ∫ o, iteratedFDeriv ℝ n (fun y => F y o) x ∂μ := by
  have hint : ∀ n, ∀ x ∈ U, Integrable (fun o => iteratedFDeriv ℝ n (fun y => F y o) x) μ :=
    fun n x hx => (hbi n).mono' (norm_aesm_iter hm hF n x) ((hb n).mono fun o h => h x hx)
  induction n with
  | zero =>
    intro x _
    exact ((continuousMultilinearCurryFin0 ℝ E A).symm.toContinuousLinearEquiv.integral_comp_comm
      (fun o => F x o)).symm
  | succ n ih =>
    intro x hx
    have hxn : U ∈ 𝓝 x := hU.mem_nhds hx
    have hd : ∀ o, Differentiable ℝ (iteratedFDeriv ℝ n fun z => F z o) := fun o =>
      (hF o).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
    ext m
    have h1 := norm_int_step (G := fun y o => iteratedFDeriv ℝ n (fun z => F z o) y) hxn
      (norm_aesm_iter hm hF n) (hint n x hx) hd (hbi (n + 1)) (by
        filter_upwards [hb (n + 1)] with o ho y hy
        exact (norm_fderiv_iteratedFDeriv (f := fun z => F z o)).trans_le (ho y hy)) (m 0)
    have h2 : Integrable (fun o => fderiv ℝ (iteratedFDeriv ℝ n fun z => F z o) x (m 0)) μ := by
      have h3 := (hint (n + 1) x hx).norm.mul_const ‖m 0‖
      refine h3.mono' ?_ (Eventually.of_forall fun o => ?_)
      · exact (ContinuousLinearMap.apply ℝ _ (m 0)).continuous.comp_aestronglyMeasurable
          (norm_aesm_fderiv (G := fun y o => iteratedFDeriv ℝ n (fun z => F z o) y)
            (norm_aesm_iter hm hF n) hd x)
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_fderiv_iteratedFDeriv]
    rw [iteratedFDeriv_succ_apply_left, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hxn ih),
      h1]
    have h4 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) A
      (Fin.tail m)).integral_comp_comm h2)
    have h5 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => E) A
      m).integral_comp_comm (hint (n + 1) x hx))
    exact h4.symm.trans h5

theorem norm_sum_lintegral_le (f : ℕ → Ω → ℝ≥0∞) :
    ∑' n, ∫⁻ o, f n o ∂μ ≤ ∫⁻ o, ∑' n, f n o ∂μ := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  refine le_trans ?_ (lintegral_mono fun o => sum_le_tsum (range N))
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add_left ih _).trans (le_lintegral_add _ _)

/-- **Lemma 2 (c).** -/
theorem norm_expect [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : Continuous p)
    {F : E → Ω → A} (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    (hF : ∀ o, ContDiff ℝ ∞ fun x => F x o) (φ : E) {r : ℝ} (hr : 0 < r) {g : Ω → ℝ}
    (hg : Integrable g μ) (hb : ∀ᵐ o ∂μ, ∀ ψ, p ψ ≤ r →
      norm_T p (fun x => F x o) (φ + ψ) ≤ ENNReal.ofReal (g o)) :
    norm_T p (fun x => ∫ o, F x o ∂μ) φ ≤ ∫⁻ o, norm_T p (fun x => F x o) φ ∂μ := by
  obtain ⟨C, hC, hpC⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  set U : Set E := {x | p (x - φ) < r} with hUdef
  have hU : IsOpen U := isOpen_lt (hp.comp (continuous_id.sub continuous_const)) continuous_const
  have hφ : φ ∈ U := by simpa [hUdef] using hr
  have hkey := norm_iter_integral hm hF hU (bd := fun n o => C ^ n * (n ! * ‖g o‖))
    (fun n => ((hg.norm.const_mul _).const_mul _)) (fun n => by
      filter_upwards [hb] with o ho x hx
      have h1 := ho (x - φ) (le_of_lt hx)
      rw [add_sub_cancel] at h1
      refine (norm_op_le_T p hC.le hpC _ n x
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).trans ?_
      gcongr
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (h1.trans ?_)
      exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _))
  have hint : ∀ n, Integrable (fun o => iteratedFDeriv ℝ n (fun y => F y o) φ) μ := fun n =>
    (((hg.norm.const_mul (n ! : ℝ)).const_mul (C ^ n))).mono' (norm_aesm_iter hm hF n φ) (by
      filter_upwards [hb] with o ho
      have h1 := ho 0 (by simpa using hr.le)
      rw [add_zero] at h1
      refine (norm_op_le_T p hC.le hpC _ n φ
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).trans ?_
      gcongr
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (h1.trans ?_)
      exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _))
  refine le_trans (tsum_le_tsum fun n => ?_)
    (norm_sum_lintegral_le fun n o => norm_A p (fun x => F x o) n φ)
  have h2 : norm_D p (fun x => ∫ o, F x o ∂μ) n φ ≤ ∫⁻ o, norm_D p (fun x => F x o) n φ ∂μ := by
    refine norm_D_le fun f hf => ?_
    have h3 : (∫ o, iteratedFDeriv ℝ n (fun y => F y o) φ ∂μ) f
        = ∫ o, iteratedFDeriv ℝ n (fun y => F y o) φ f ∂μ :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) A f).integral_comp_comm (hint n)).symm
    rw [hkey n φ hφ, h3]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun o => ?_)
    exact norm_le_D p _ φ f hf
  rw [norm_A]
  refine (mul_le_mul_right h2 _).trans ?_
  exact lintegral_const_mul_le _ _

/-- The special case `F(φ + ζ)`, `ζ` a random field: `‖𝔼₊ θF‖_(T(φ)) ≤ 𝔼 ‖F‖_(T(φ + ζ))`. -/
theorem norm_expect_shift [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : Continuous p)
    {F : E → A} (hF : ContDiff ℝ ∞ F) {ζ : Ω → E} (hζ : AEStronglyMeasurable ζ μ) (φ : E) {r : ℝ}
    (hr : 0 < r) {g : Ω → ℝ} (hg : Integrable g μ) (hb : ∀ᵐ o ∂μ, ∀ ψ, p ψ ≤ r →
      norm_T p F (φ + ψ + ζ o) ≤ ENNReal.ofReal (g o)) :
    norm_T p (fun x => ∫ o, F (x + ζ o) ∂μ) φ ≤ ∫⁻ o, norm_T p F (φ + ζ o) ∂μ := by
  have hs : ∀ o x, norm_T p (fun y => F (y + ζ o)) x = norm_T p F (x + ζ o) := fun o x =>
    tsum_congr fun n => by simp only [norm_A, norm_D, iteratedFDeriv_comp_add_right]
  have := norm_expect p hp (F := fun x o => F (x + ζ o))
    (fun x => hF.continuous.comp_aestronglyMeasurable (hζ.const_add x))
    (fun o => by fun_prop) φ hr hg (by simpa only [hs] using hb)
  simpa only [hs] using this

end Rg
