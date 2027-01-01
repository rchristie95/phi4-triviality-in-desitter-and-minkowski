import RealTime.WickLim
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bounds for the moments from Newman's inequalities

A random variable is `Nice` if `⟨exp(c Y)⟩ ≤ exp(c²⟨Y²⟩/2)` and `⟨Y⁴⟩ ≤ 3⟨Y²⟩²`.  For nice variables `Y_n` whose characteristic functions converge the variances are bounded (`var_bdd`).
Hence the moments of a sequence of fields converge if the characteristic functions converge and the fields of nonnegative test functions are nice (`nice_moments`).
-/

open Filter Topology MeasureTheory ProbabilityTheory

namespace RealTime.Wick

/-- The bounds for the moments that follow from Newman's inequalities. -/
structure Nice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Prop where
  meas : AEStronglyMeasurable Y μ
  exp : ∀ c : ℝ, Integrable (fun ω => Real.exp (c * Y ω)) μ ∧ ∫ ω, Real.exp (c * Y ω) ∂μ ≤ Real.exp (c ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2)
  four : ∫ ω, Y ω ^ 4 ∂μ ≤ 3 * (∫ ω, Y ω ^ 2 ∂μ) ^ 2

variable {Ω : Type*} [MeasurableSpace Ω]

lemma Nice.pow_int {μ : Measure Ω} {Y : Ω → ℝ} (h : Nice μ Y) (k : ℕ) : Integrable (fun ω => Y ω ^ k) μ := by
  have i := (((h.exp 1).1.add (h.exp (-1)).1).const_mul (k.factorial : ℝ))
  refine i.mono' (h.meas.pow k) (ae_of_all _ fun ω => ?_)
  have a := Real.pow_div_factorial_le_exp (|Y ω|) (abs_nonneg _) k
  rw [div_le_iff₀ (by positivity)] at a
  rw [Real.norm_eq_abs, abs_pow]
  refine a.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change _ ≤ Real.exp (1 * Y ω) + Real.exp (-1 * Y ω)
  rcases abs_choice (Y ω) with e | e <;> rw [e]
  · rw [one_mul]; linarith [Real.exp_pos (-1 * Y ω)]
  · rw [neg_one_mul]; linarith [Real.exp_pos (1 * Y ω)]

lemma min_low {x M V : ℝ} (M0 : 0 < M) (h : M ≤ 3 / 2 * V) : (M / (3 / 2 * V)) * (x ^ 2 - x ^ 4 / (6 * V)) ≤ min (x ^ 2) M := by
  have V0 : 0 < V := by linarith
  have r0 : 0 ≤ M / (3 / 2 * V) := by positivity
  have r1 : M / (3 / 2 * V) ≤ 1 := (div_le_one (by positivity)).2 h
  refine le_min ?_ ?_
  · have : x ^ 2 - x ^ 4 / (6 * V) ≤ x ^ 2 := sub_le_self _ (by positivity)
    calc _ ≤ M / (3 / 2 * V) * x ^ 2 := mul_le_mul_of_nonneg_left this r0
      _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right r1 (sq_nonneg _)
      _ = _ := one_mul _
  · have : x ^ 2 - x ^ 4 / (6 * V) ≤ 3 / 2 * V := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x ^ 2 - 3 * V)]
    calc _ ≤ M / (3 / 2 * V) * (3 / 2 * V) := mul_le_mul_of_nonneg_left this r0
      _ = M := div_mul_cancel₀ _ (by positivity)

/-- **The variances are bounded.** -/
theorem var_bdd {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {Y : ℕ → Ω → ℝ} (h : ∀ n, Nice (μ n) (Y n)) {c : ℝ} (c0 : 0 ≤ c)
    (ch : ∀ s : ℝ, Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (s * Y n ω : ℝ)) ∂μ n) atTop (𝓝 (Real.exp (-(s ^ 2 * c) / 2)))) : ∃ B : ℝ, ∀ n, ∫ ω, Y n ω ^ 2 ∂μ n ≤ B := by
  have pr : ∀ n, IsProbabilityMeasure ((μ n).map (Y n)) := fun n => (Measure.isProbabilityMeasure_map_iff (h n).meas.aemeasurable).2 inferInstance
  let ν : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(μ n).map (Y n), pr n⟩
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 c.toNNReal, inferInstance⟩
  have L : Tendsto ν atTop (𝓝 G) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun s => ?_
    have e1 : ∀ n, charFun (ν n : Measure ℝ) s = ∫ ω, Complex.exp (Complex.I * (s * Y n ω : ℝ)) ∂μ n := fun n => by
      rw [charFun_apply_real]
      change ∫ x, _ ∂((μ n).map (Y n)) = _
      rw [integral_map (h n).meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    have e2 : charFun (G : Measure ℝ) s = (Real.exp (-(s ^ 2 * c) / 2) : ℂ) := by
      change charFun (gaussianReal 0 c.toNNReal) s = _
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      have : ((c.toNNReal : ℝ) : ℂ) = (c : ℂ) := by rw [Real.coe_toNNReal _ c0]
      push_cast at this ⊢
      rw [this]; ring
    simp only [e1, e2]
    exact ch s
  set M : ℝ := 3 * (c + 1) with hM
  have M0 : 0 < M := by positivity
  let F : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (x ^ 2) M) (by fun_prop) M fun x => by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) M0.le)]; exact min_le_right _ _
  have LF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 L F
  have GF : ∫ x, F x ∂(G : Measure ℝ) ≤ c := by
    have m := (memLp_id_gaussianReal (μ := 0) (v := c.toNNReal) 2).integrable_sq
    have v := variance_id_gaussianReal (μ := 0) (v := c.toNNReal)
    rw [variance_eq_integral (by fun_prop)] at v
    simp only [id, integral_id_gaussianReal, sub_zero, Real.coe_toNNReal _ c0] at v
    calc _ ≤ ∫ x, x ^ 2 ∂(gaussianReal 0 c.toNNReal) := integral_mono (F.integrable _) m fun x => min_le_left _ _
      _ = c := v
  have ev : ∀ᶠ n in atTop, ∫ ω, Y n ω ^ 2 ∂μ n ≤ M := by
    filter_upwards [LF.eventually (gt_mem_nhds (GF.trans_lt (lt_add_one c)))] with n hn
    by_contra k
    push Not at k
    set V := ∫ ω, Y n ω ^ 2 ∂μ n with hV
    have V0 : 0 < V := M0.trans k
    have i2 := (h n).pow_int 2
    have i4 := (h n).pow_int 4
    have e : ∫ x, F x ∂(ν n : Measure ℝ) = ∫ ω, min (Y n ω ^ 2) M ∂μ n := by
      change ∫ x, F x ∂((μ n).map (Y n)) = _
      rw [integral_map (h n).meas.aemeasurable F.continuous.aestronglyMeasurable]; rfl
    have im : Integrable (fun ω => min (Y n ω ^ 2) M) (μ n) := i2.mono' (((h n).meas.pow 2).inf aestronglyMeasurable_const) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) M0.le)]; exact min_le_left _ _)
    have lo : M / (3 / 2 * V) * (V - (∫ ω, Y n ω ^ 4 ∂μ n) / (6 * V)) ≤ ∫ ω, min (Y n ω ^ 2) M ∂μ n := by
      rw [← integral_div, hV, ← integral_sub i2 (i4.div_const _), ← integral_const_mul]
      exact integral_mono ((i2.sub (i4.div_const _)).const_mul _) im fun ω => min_low M0 (by linarith)
    have lo2 : M / 3 ≤ M / (3 / 2 * V) * (V - (∫ ω, Y n ω ^ 4 ∂μ n) / (6 * V)) := by
      have a : (∫ ω, Y n ω ^ 4 ∂μ n) / (6 * V) ≤ V / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := (h n).four
        rw [← hV] at this
        nlinarith
      calc M / 3 = M / (3 / 2 * V) * (V / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [e] at hn
    have : M / 3 = c + 1 := by rw [hM]; ring
    linarith
  obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le ev).bddAbove_range
  exact ⟨B, fun n => hB ⟨n, rfl⟩⟩

/-- **Convergence of all moments** for a sequence of fields, if the fields of the test functions in a set `P` are nice, and if every test function is a difference of functions in `P`. -/
theorem nice_moments {V : Type} [AddCommGroup V] [Module ℝ V] {C : V → V → ℝ} (hC : Form C) {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {X : ℕ → V → Ω → ℝ} {P : Set V}
    (hP : ∀ f, ∃ p ∈ P, ∃ q ∈ P, f = p - q) (ms : ∀ n f, AEStronglyMeasurable (X n f) (μ n)) (lin : ∀ n h (s : ℝ) a ω, X n (h + s • a) ω = X n h ω + s * X n a ω) (ni : ∀ n, ∀ p ∈ P, Nice (μ n) (X n p))
    (ch : ∀ f, Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * X n f ω) ∂μ n) atTop (𝓝 (Real.exp (-(C f f) / 2)))) {ι : Type*} [LinearOrder ι] (f : ι → V) (s : Finset ι) :
    (∀ n, Integrable (fun ω => ∏ i ∈ s, X n (f i) ω) (μ n)) ∧ Tendsto (fun n => ((∫ ω, ∏ i ∈ s, X n (f i) ω ∂μ n : ℝ) : ℂ)) atTop (𝓝 (pairSum (fun i j => (C (f i) (f j) : ℂ)) s)) := by
  have x0 : ∀ n ω, X n 0 ω = 0 := fun n ω => by have := lin n 0 1 0 ω; simpa using this
  have xs : ∀ n (c : ℝ) f ω, X n (c • f) ω = c * X n f ω := fun n c f ω => by have := lin n 0 c f ω; rwa [zero_add, x0, zero_add] at this
  have vb : ∀ p ∈ P, ∃ B : ℝ, ∀ n, ∫ ω, X n p ω ^ 2 ∂μ n ≤ B := fun p hp => by
    refine var_bdd (fun n => ni n p hp) (hC.nonneg p) fun s => ?_
    have := ch (s • p)
    simp only [xs] at this
    rw [hC.smul, hC.symm, hC.smul, ← mul_assoc, ← sq] at this
    exact this
  refine moments ms lin (fun f => ?_) hC ch f s
  obtain ⟨p, hp, q, hq, rfl⟩ := hP f
  obtain ⟨B1, h1⟩ := vb p hp
  obtain ⟨B2, h2⟩ := vb q hq
  have sb : ∀ n ω, X n (p - q) ω = X n p ω - X n q ω := fun n ω => by
    have := lin n p (-1) q ω
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    rw [this]; ring
  have le : ∀ n ω, Real.exp |X n (p - q) ω| ≤ (Real.exp (2 * X n p ω) + Real.exp (-2 * X n p ω)) + (Real.exp (2 * X n q ω) + Real.exp (-2 * X n q ω)) := fun n ω => by
    rw [sb]
    have a : ∀ x y : ℝ, x ≤ y → Real.exp x ≤ Real.exp y := fun x y => Real.exp_le_exp.2
    have e1 := Real.exp_pos (2 * X n p ω); have e2 := Real.exp_pos (-2 * X n p ω); have e3 := Real.exp_pos (2 * X n q ω); have e4 := Real.exp_pos (-2 * X n q ω)
    rcases le_total 0 (X n p ω - X n q ω) with k | k
    · rw [abs_of_nonneg k]
      rcases le_total 0 (X n p ω + X n q ω) with l | l
      · linarith [a (X n p ω - X n q ω) (2 * X n p ω) (by linarith)]
      · linarith [a (X n p ω - X n q ω) (-2 * X n q ω) (by linarith)]
    · rw [abs_of_nonpos k]
      rcases le_total 0 (X n p ω + X n q ω) with l | l
      · linarith [a (-(X n p ω - X n q ω)) (2 * X n q ω) (by linarith)]
      · linarith [a (-(X n p ω - X n q ω)) (-2 * X n p ω) (by linarith)]
  refine ⟨2 * Real.exp (2 * B1) + 2 * Real.exp (2 * B2), fun n => ?_⟩
  have N1 := (ni n p hp).exp; have N2 := (ni n q hq).exp
  have i1 := (N1 2).1.add (N1 (-2)).1
  have i2 := (N2 2).1.add (N2 (-2)).1
  have i : Integrable (fun ω => (Real.exp (2 * X n p ω) + Real.exp (-2 * X n p ω)) + (Real.exp (2 * X n q ω) + Real.exp (-2 * X n q ω))) (μ n) := i1.add i2
  have i' : Integrable (fun ω => Real.exp |X n (p - q) ω|) (μ n) := i.mono' (Real.continuous_exp.comp_aestronglyMeasurable (ms n _).norm) (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact le n ω)
  refine ⟨i', (integral_mono i' i (le n)).trans ?_⟩
  have e : ∫ ω, ((Real.exp (2 * X n p ω) + Real.exp (-2 * X n p ω)) + (Real.exp (2 * X n q ω) + Real.exp (-2 * X n q ω))) ∂μ n
      = (∫ ω, Real.exp (2 * X n p ω) ∂μ n + ∫ ω, Real.exp (-2 * X n p ω) ∂μ n) + (∫ ω, Real.exp (2 * X n q ω) ∂μ n + ∫ ω, Real.exp (-2 * X n q ω) ∂μ n) := by
    rw [← integral_add (N1 2).1 (N1 (-2)).1, ← integral_add (N2 2).1 (N2 (-2)).1]
    exact integral_add i1 i2
  rw [e]
  have b : ∀ {v B : ℝ}, v ≤ B → ∀ c : ℝ, c ^ 2 = 4 → Real.exp (c ^ 2 * v / 2) ≤ Real.exp (2 * B) := fun h c hc => Real.exp_le_exp.2 (by rw [hc]; linarith)
  linarith [(N1 2).2.trans (b (h1 n) 2 (by norm_num)), (N1 (-2)).2.trans (b (h1 n) (-2) (by norm_num)), (N2 2).2.trans (b (h2 n) 2 (by norm_num)), (N2 (-2)).2.trans (b (h2 n) (-2) (by norm_num))]

end RealTime.Wick
