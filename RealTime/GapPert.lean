import RealTime.GapCont2

/-!
# Gaussian limits are stable under small perturbations

`near_pert`: if the characteristic functions of `T_n` approach those of normal laws and `E (X_n - T_n)² → 0`, the same holds for `X_n`.
`exist_law`: bounded second moments give limits in law along subsequences.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality.Phi4 (Cfg)
open FlatTriviality (Site)

lemma cs_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D T : Ω → ℝ} (hD : MemLp D 2 P) (hT : MemLp T 2 P) : |∫ ω, D ω * T ω ∂P| ≤ √(∫ ω, D ω ^ 2 ∂P) * √(∫ ω, T ω ^ 2 ∂P) := by
  have i1 := hD.integrable_sq
  have i2 := hT.integrable_sq
  have i3 : Integrable (fun ω => D ω * T ω) P := hD.integrable_mul hT
  have q : ∀ t : ℝ, 0 ≤ (∫ ω, D ω ^ 2 ∂P) * (t * t) + (2 * ∫ ω, D ω * T ω ∂P) * t + ∫ ω, T ω ^ 2 ∂P := fun t => by
    have : ∫ ω, (t * D ω + T ω) ^ 2 ∂P = (∫ ω, D ω ^ 2 ∂P) * (t * t) + (2 * ∫ ω, D ω * T ω ∂P) * t + ∫ ω, T ω ^ 2 ∂P := by
      have e : ∀ ω, (t * D ω + T ω) ^ 2 = (t * t) * D ω ^ 2 + (2 * t) * (D ω * T ω) + T ω ^ 2 := fun ω => by ring
      simp only [e]
      have j : Integrable (fun ω => t * t * D ω ^ 2 + 2 * t * (D ω * T ω)) P := (i1.const_mul _).add (i3.const_mul _)
      rw [integral_add j i2, integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← this]
    exact integral_nonneg fun _ => sq_nonneg _
  have d := discrim_le_zero q
  unfold discrim at d
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (by linarith)

lemma cexp_lip (A B : ℝ) : ‖Complex.exp ((A : ℂ) * Complex.I) - Complex.exp ((B : ℂ) * Complex.I)‖ ≤ |A - B| := by
  have e : Complex.exp ((A : ℂ) * Complex.I) - Complex.exp ((B : ℂ) * Complex.I) = Complex.exp ((B : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((A - B : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

theorem near_pert {P : ℕ → ProbabilityMeasure Cfg} {X T : ℕ → Cfg → ℝ} (mX : ∀ᶠ n in atTop, MemLp (X n) 2 (P n : Measure Cfg)) (mT : ∀ᶠ n in atTop, MemLp (T n) 2 (P n : Measure Cfg)) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ φ, T n φ ^ 2 ∂(P n : Measure Cfg) ≤ C)
    (b : ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * T n φ : ℝ) * Complex.I) ∂(P n : Measure Cfg) - (Real.exp (-(∫ φ, T n φ ^ 2 ∂(P n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0))
    (D : Tendsto (fun n => ∫ φ, (X n φ - T n φ) ^ 2 ∂(P n : Measure Cfg)) atTop (𝓝 0)) :
    (∃ C, ∀ᶠ n in atTop, ∫ φ, X n φ ^ 2 ∂(P n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * X n φ : ℝ) * Complex.I) ∂(P n : Measure Cfg) - (Real.exp (-(∫ φ, X n φ ^ 2 ∂(P n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  set d : ℕ → ℝ := fun n => ∫ φ, (X n φ - T n φ) ^ 2 ∂(P n : Measure Cfg) with hd
  set V : ℕ → ℝ := fun n => ∫ φ, X n φ ^ 2 ∂(P n : Measure Cfg) with hV
  set W : ℕ → ℝ := fun n => ∫ φ, T n φ ^ 2 ∂(P n : Measure Cfg) with hW
  have sd : Tendsto (fun n => √(d n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp D
    rwa [Real.sqrt_zero] at this
  have VW : ∀ᶠ n in atTop, |V n - W n| ≤ d n + 2 * (√(d n) * √C) := by
    filter_upwards [mX, mT, hC] with n h1 h2 h3
    have h := h1.sub h2
    have i3 : Integrable (fun φ => (X n φ - T n φ) * T n φ) (P n : Measure Cfg) := h.integrable_mul h2
    have i4 : Integrable (fun φ => (X n φ - T n φ) ^ 2) (P n : Measure Cfg) := h.integrable_sq
    have e : V n - W n = d n + 2 * ∫ φ, (X n φ - T n φ) * T n φ ∂(P n : Measure Cfg) := by
      simp only [hV, hW, hd]
      rw [← integral_sub h1.integrable_sq h2.integrable_sq, ← integral_const_mul, ← integral_add i4 (i3.const_mul 2)]
      exact integral_congr_ae (ae_of_all _ fun φ => by ring)
    have c : |∫ φ, (X n φ - T n φ) * T n φ ∂(P n : Measure Cfg)| ≤ √(d n) * √(W n) := cs_sq h h2
    have d0 : 0 ≤ d n := integral_nonneg fun _ => sq_nonneg _
    have := c.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _))
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg d0, abs_mul, abs_two]
    linarith
  have up : Tendsto (fun n => d n + 2 * (√(d n) * √C)) atTop (𝓝 0) := by
    have := D.add ((sd.mul_const (√C)).const_mul 2)
    simpa using this
  have L : Tendsto (fun n => V n - W n) atTop (𝓝 0) := squeeze_zero_norm' VW up
  refine ⟨⟨C + 1, ?_⟩, fun u => ?_⟩
  · filter_upwards [hC, L.eventually_lt_const one_pos] with n h1 h2
    change V n ≤ _
    have h1 : W n ≤ C := h1
    linarith
  · have a1 : Tendsto (fun n => ∫ φ, Complex.exp ((u * X n φ : ℝ) * Complex.I) ∂(P n : Measure Cfg) - ∫ φ, Complex.exp ((u * T n φ : ℝ) * Complex.I) ∂(P n : Measure Cfg)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using sd.const_mul |u|)
      filter_upwards [mX, mT] with n h1 h2
      have ex : ∀ {Y : Cfg → ℝ}, MemLp Y 2 (P n : Measure Cfg) → Integrable (fun φ => Complex.exp ((u * Y φ : ℝ) * Complex.I)) (P n : Measure Cfg) := fun {Y} h => by
        refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun φ => (Complex.norm_exp_ofReal_mul_I _).le)
        exact (by fun_prop : Continuous fun y : ℝ => Complex.exp ((u * y : ℝ) * Complex.I)).comp_aestronglyMeasurable h.aestronglyMeasurable
      have h := h1.sub h2
      have c := cs_sq (h.norm) (memLp_const (1 : ℝ) (μ := (P n : Measure Cfg)) (p := 2))
      simp only [Pi.sub_apply, mul_one, Real.norm_eq_abs, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at c
      rw [← integral_sub (ex h1) (ex h2)]
      calc _ ≤ ∫ φ, |u| * |X n φ - T n φ| ∂(P n : Measure Cfg) := by
            refine norm_integral_le_of_norm_le ((h.integrable one_le_two).abs.const_mul _) (ae_of_all _ fun φ => ?_)
            refine (cexp_lip _ _).trans_eq ?_
            rw [← mul_sub, abs_mul]
        _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans c) (abs_nonneg _)
    have a2 : Tendsto (fun n => (Real.exp (-W n * u ^ 2 / 2) : ℂ) - (Real.exp (-V n * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
      have L2 : Tendsto (fun n => |V n - W n| * (u ^ 2 / 2)) atTop (𝓝 0) := by simpa using L.abs.mul_const (u ^ 2 / 2)
      refine squeeze_zero_norm (fun n => ?_) L2
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have V0 : 0 ≤ V n := integral_nonneg fun _ => sq_nonneg _
      have W0 : 0 ≤ W n := integral_nonneg fun _ => sq_nonneg _
      have lip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := fun x y hx hy => by
        have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := fun x y hx h => by
          have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
          rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
          have h3 := Real.add_one_le_exp (x - y)
          have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have h5 := Real.exp_pos (-x)
          rw [h2]
          nlinarith
        rcases le_total x y with h | h
        · exact key x y hx h
        · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy h
      have := lip (W n * (u ^ 2 / 2)) (V n * (u ^ 2 / 2)) (by positivity) (by positivity)
      rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2), abs_sub_comm (W n)] at this
      rw [show -W n * u ^ 2 / 2 = -(W n * (u ^ 2 / 2)) by ring, show -V n * u ^ 2 / 2 = -(V n * (u ^ 2 / 2)) by ring]
      exact this
    have := (a1.add (b u)).add a2
    simp only [add_zero] at this
    refine this.congr fun n => ?_
    simp only [hV, hW]; ring

/-- **Limits along subsequences exist** if the second moments are bounded. -/
theorem exist_law {P : ℕ → ProbabilityMeasure Cfg} {k : ℕ} {X : ℕ → Cfg → Fin k → ℝ} (Xm : ∀ n, Measurable (X n)) (Xi : ∀ n i, Integrable (fun φ => X n φ i ^ 2) (P n : Measure Cfg))
    (bd : ∀ i, ∃ C, ∀ᶠ n in atTop, ∫ φ, X n φ i ^ 2 ∂(P n : Measure Cfg) ≤ C) :
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (X (s n) φ) ∂(P (s n) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))) := by
  choose C hC using bd
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_all.2 hC)
  have G := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  let Q : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun n => ⟨(P (n + n₀) : Measure Cfg).map (X (n + n₀)), (Measure.isProbabilityMeasure_map_iff (Xm _).aemeasurable).2 inferInstance⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) | μ ∈ Set.range Q} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal ((∑ i, C i) / r ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (∑ i, C i : ℝ)) |>.div_atTop (tendsto_pow_atTop (two_ne_zero)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    set q : Cfg → ℝ := fun φ => ∑ i, X (n + n₀) φ i ^ 2 with hQ
    have q0 : ∀ φ, 0 ≤ q φ := fun φ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have QI : Integrable q (P (n + n₀) : Measure Cfg) := integrable_finsetSum _ fun i _ => Xi _ i
    have qi : ∫ φ, q φ ∂(P (n + n₀) : Measure Cfg) ≤ ∑ i, C i := by
      rw [hQ, integral_finsetSum _ fun i _ => Xi _ i]
      exact Finset.sum_le_sum fun i _ => G n i
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) QI (r ^ 2)
    change (P (n + n₀) : Measure Cfg).map (X (n + n₀)) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply (Xm _) (measurableSet_lt measurable_const measurable_norm)]
    have sub : X (n + n₀) ⁻¹' {x | r < ‖x‖} ⊆ {φ | r ^ 2 ≤ q φ} := fun φ hφ => by
      have hφ : r < ‖X (n + n₀) φ‖ := hφ
      change r ^ 2 ≤ q φ
      by_contra k'
      rw [not_le] at k'
      refine absurd hφ (not_lt.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_))
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hr.le
      exact (Finset.single_le_sum (f := fun i => X (n + n₀) φ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans k'.le
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans qi
  obtain ⟨ν, -, ψ, hψ, Lm⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := Q) fun m => subset_closure ⟨m, rfl⟩
  refine ⟨fun m => ψ m + n₀, ν, fun x y h => Nat.add_lt_add_right (hψ h) n₀, fun F => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 Lm F).congr fun m => ?_
  exact integral_map (Xm _).aemeasurable F.continuous.aestronglyMeasurable

end RealTime.Gap
