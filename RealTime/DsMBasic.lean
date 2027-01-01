import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tools for the free field of mass `M` in de Sitter space

`cM m` is `cosh (ν t)` with `ν² = 9/4 - m`, as a real function for every real `m`.  `holo_int`: integrals of holomorphic functions are holomorphic.
-/

open MeasureTheory Filter Topology

namespace RealTime.DsM

/-- `cosh (ν t)` with `ν² = 9/4 - m`; for `m > 9/4` this is a cosine. -/
noncomputable def cM (m t : ℝ) : ℝ := if m ≤ 9 / 4 then Real.cosh (√(9 / 4 - m) * t) else Real.cos (√(m - 9 / 4) * t)

/-- Its derivative. -/
noncomputable def sM (m t : ℝ) : ℝ := if m ≤ 9 / 4 then √(9 / 4 - m) * Real.sinh (√(9 / 4 - m) * t) else -√(m - 9 / 4) * Real.sin (√(m - 9 / 4) * t)

/-- The rate of growth: the real part of `ν`. -/
noncomputable def kap (m : ℝ) : ℝ := √(9 / 4 - m)

lemma kap_nonneg (m : ℝ) : 0 ≤ kap m := Real.sqrt_nonneg _

lemma kap_lt {m : ℝ} (h : 0 < m) : kap m < 3 / 2 := by
  unfold kap; rw [Real.sqrt_lt' (by norm_num)]; linarith

lemma cM_zero (m : ℝ) : cM m 0 = 1 := by unfold cM; split_ifs <;> simp
lemma sM_zero (m : ℝ) : sM m 0 = 0 := by unfold sM; split_ifs <;> simp
lemma cM_neg (m t : ℝ) : cM m (-t) = cM m t := by unfold cM; split_ifs <;> simp

lemma cM_mul (m s t : ℝ) : cM m s * cM m t = (cM m (s + t) + cM m (s - t)) / 2 := by
  unfold cM; split_ifs
  · rw [mul_add, mul_sub, Real.cosh_add, Real.cosh_sub]; ring
  · rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]; ring

lemma cM_der (m t : ℝ) : HasDerivAt (cM m) (sM m t) t := by
  have l : ∀ a : ℝ, HasDerivAt (fun t : ℝ => a * t) a t := fun a => by simpa using (hasDerivAt_id t).const_mul a
  unfold cM sM
  split_ifs with h
  · exact ((l _).cosh).congr_deriv (by ring)
  · exact ((l _).cos).congr_deriv (by ring)

lemma sM_der (m t : ℝ) : HasDerivAt (sM m) ((9 / 4 - m) * cM m t) t := by
  have l : ∀ a : ℝ, HasDerivAt (fun t : ℝ => a * t) a t := fun a => by simpa using (hasDerivAt_id t).const_mul a
  unfold cM sM
  split_ifs with h
  · refine (((l _).sinh).const_mul _).congr_deriv ?_
    have := Real.mul_self_sqrt (show 0 ≤ 9 / 4 - m by linarith)
    linear_combination Real.cosh (√(9 / 4 - m) * t) * this
  · refine (((l _).sin).const_mul _).congr_deriv ?_
    have := Real.mul_self_sqrt (show 0 ≤ m - 9 / 4 by linarith)
    linear_combination -Real.cos (√(m - 9 / 4) * t) * this

lemma cM_cont (m : ℝ) : Continuous (cM m) := continuous_iff_continuousAt.2 fun t => (cM_der m t).continuousAt
lemma sM_cont (m : ℝ) : Continuous (sM m) := continuous_iff_continuousAt.2 fun t => (sM_der m t).continuousAt

lemma cM_le (m t : ℝ) : |cM m t| ≤ Real.cosh (kap m * t) := by
  unfold cM kap; split_ifs
  · rw [abs_of_pos (Real.cosh_pos _)]
  · exact (Real.abs_cos_le_one _).trans (Real.one_le_cosh _)

lemma sM_le (m t : ℝ) : |sM m t| ≤ √|9 / 4 - m| * Real.cosh (kap m * t) := by
  unfold sM kap; split_ifs with h
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (show 0 ≤ 9 / 4 - m by linarith)]
    exact mul_le_mul_of_nonneg_left (by rw [← Real.cosh_abs, Real.abs_sinh]; exact (Real.sinh_lt_cosh _).le) (Real.sqrt_nonneg _)
  · rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonpos (show 9 / 4 - m ≤ 0 by linarith), neg_sub]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one _).trans (Real.one_le_cosh _)) (Real.sqrt_nonneg _)

lemma cosh_le_exp (k t : ℝ) (hk : 0 ≤ k) : Real.cosh (k * t) ≤ Real.exp (k * |t|) := by
  rw [← Real.cosh_abs, abs_mul, abs_of_nonneg hk, Real.cosh_eq]
  have : Real.exp (-(k * |t|)) ≤ Real.exp (k * |t|) := Real.exp_le_exp.2 (by have := mul_nonneg hk (abs_nonneg t); linarith)
  linarith

lemma exp_le_cosh (t : ℝ) : Real.exp |t| ≤ 2 * Real.cosh t := by
  rw [← Real.cosh_abs, Real.cosh_eq]; have := Real.exp_pos (-|t|); linarith

lemma exp_abs_int {c : ℝ} (h : 0 < c) : Integrable fun t : ℝ => Real.exp (-c * |t|) := by
  have a : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have b : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Iic 0) := (integrableOn_exp_mul_Iic h 0).congr_fun (fun t ht => by simp only; rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
  have := b.union a
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

lemma cosh_rpow_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : Real.cosh t ^ (-a) ≤ 2 ^ a * Real.exp (-a * |t|) := by
  have h : Real.exp |t| / 2 ≤ Real.cosh t := by linarith [exp_le_cosh t]
  have h0 : 0 < Real.exp |t| / 2 := by positivity
  calc Real.cosh t ^ (-a) ≤ (Real.exp |t| / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos h0 h (by linarith)
    _ = _ := by
      rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]; congr 2; ring

/-- The basic integral over the rapidity. -/
lemma rap_int {k a : ℝ} (hk : 0 ≤ k) (h : k < a) : Integrable fun t : ℝ => Real.cosh (k * t) * Real.cosh t ^ (-a) := by
  refine ((exp_abs_int (sub_pos.2 h)).const_mul (2 ^ a)).mono' ?_ (ae_of_all _ fun t => ?_)
  · refine (Continuous.mul (by fun_prop) (Real.continuous_cosh.rpow_const fun t => Or.inl (Real.cosh_pos t).ne')).aestronglyMeasurable
  · have c := Real.cosh_pos t
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ Real.exp (k * |t|) * (2 ^ a * Real.exp (-a * |t|)) := mul_le_mul (cosh_le_exp k t hk) (cosh_rpow_le (by linarith) t) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Integrals of holomorphic functions are holomorphic.** -/
theorem holo_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω : Set ℂ} {f : ℂ → α → ℂ} (m : ∀ z ∈ Ω, AEStronglyMeasurable (f z) μ)
    (d : ∀ a, DifferentiableOn ℂ (fun z => f z a) Ω) (b : ∀ z0 ∈ Ω, ∃ R > 0, ∃ g : α → ℝ, Integrable g μ ∧ Metric.ball z0 R ⊆ Ω ∧ ∀ z ∈ Metric.ball z0 R, ∀ a, ‖f z a‖ ≤ g a) :
    DifferentiableOn ℂ (fun z => ∫ a, f z a ∂μ) Ω := fun z0 h0 => by
  obtain ⟨R, R0, g, gi, sub, hg⟩ := b z0 h0
  have hd : ∀ a, ∀ z ∈ Metric.ball z0 R, HasDerivAt (fun z => f z a) (deriv (fun z => f z a) z) z := fun a z hz =>
    (((d a).mono sub).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have near : ∀ᶠ z in 𝓝 z0, z ∈ Metric.ball z0 R := Metric.ball_mem_nhds z0 R0
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun a => g a / (R / 2)) (F' := fun z a => deriv (fun z => f z a) z) (Metric.ball_mem_nhds z0 (half_pos R0))
    (near.mono fun z hz => m z (sub hz)) (gi.mono' (m z0 h0) (ae_of_all _ fun a => hg z0 (Metric.mem_ball_self R0) a)) ?_ (ae_of_all _ fun a z hz => ?_) (gi.div_const _)
    (ae_of_all _ fun a z hz => hd a z (Metric.ball_subset_ball (by linarith) hz))).2.differentiableAt.differentiableWithinAt
  · set u : ℕ → ℂ := fun n => z0 + ((R / (n + 2) : ℝ) : ℂ) with hu
    have un : ∀ n : ℕ, 0 < R / ((n : ℝ) + 2) ∧ R / ((n : ℝ) + 2) < R := fun n => by
      refine ⟨by positivity, div_lt_self R0 ?_⟩
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    have ub : ∀ n, u n ∈ Metric.ball z0 R := fun n => by
      simp only [hu, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (un n).1.le]; exact (un n).2
    have ul : Tendsto u atTop (𝓝[≠] z0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have a : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have := (Complex.continuous_ofReal.tendsto 0).comp a
        simpa [hu] using this.const_add z0
      · simp only [hu, Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
        exact_mod_cast (un n).1.ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n a => slope (fun z => f z a) z0 (u n)) (fun n => ?_) (ae_of_all _ fun a => ?_)
    · simp only [slope, vsub_eq_sub]
      exact ((m _ (sub (ub n))).sub (m _ h0)).const_smul (u n - z0)⁻¹
    · exact (hasDerivAt_iff_tendsto_slope.1 (hd a z0 (Metric.mem_ball_self R0))).comp ul
  · refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos R0) ⟨((d a).mono sub).mono fun w hw => ?_, ((d a).mono sub).continuousOn.mono fun w hw => ?_⟩ fun w hw => hg w ?_ a
    · rw [Metric.mem_ball] at *; linarith [dist_triangle w z z0]
    · have := Metric.closure_ball_subset_closedBall hw
      rw [Metric.mem_ball, Metric.mem_closedBall] at *; linarith [dist_triangle w z z0]
    · rw [Metric.mem_ball, Metric.mem_sphere] at *; linarith [dist_triangle w z z0]

end RealTime.DsM
