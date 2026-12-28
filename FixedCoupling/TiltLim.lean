import FixedCoupling.TiltReg

/-! The limit law, and the limits of the parameters. -/

open MeasureTheory ProbabilityTheory Filter Topology
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The law with the density `exp θ`, normalised, in the variable `π`. -/
lemma tilt_law {Z X : Type*} [MeasurableSpace Z] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure Z) {θ : Z → ℝ} (i : Integrable (fun z => Real.exp (θ z)) (ν : Measure Z)) {p : Z → X} (mp : Measurable p) :
    ∃ ν' : ProbabilityMeasure X, ∀ G : X → ℝ, Measurable G → ∫ x, G x ∂(ν' : Measure X) = (∫ z, G (p z) * Real.exp (θ z) ∂(ν : Measure Z)) / ∫ z, Real.exp (θ z) ∂(ν : Measure Z) := by
  have P := isProbabilityMeasure_tilted i
  refine ⟨⟨((ν : Measure Z).tilted θ).map p, (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 P⟩, fun G hG => ?_⟩
  change ∫ x, G x ∂((ν : Measure Z).tilted θ).map p = _
  rw [integral_map mp.aemeasurable hG.aestronglyMeasurable, integral_tilted, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)

lemma tilt_int (κ h : ℝ) : Integrable (fun y => Real.exp (h * (I4 * y))) (quartP κ) := by
  refine (muL_exp κ (|h| * I4)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans (le_of_eq ?_))
  rw [abs_mul, abs_mul, abs_of_pos I4_pos]; ring

lemma quart_pos (κ : ℝ) : 0 < ∫ y, quartL κ y := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => (Real.exp_pos _).le) fun h => ?_
  have P := quartP_prob κ
  have e : quartP κ = 0 := by
    unfold quartP; rw [← h]; simp
  rw [e] at P
  exact absurd P.measure_univ (by simp)

/-- The tilted law is the quartic law with the density `exp(h V y)`. -/
lemma tiltP_eq (κ h : ℝ) : tiltP κ h = (quartP κ).tilted fun y => h * (I4 * y) := by
  have q0 := quart_pos κ
  have w : ∀ y, Real.exp (-(8 * Real.pi ^ 2 / 3 * well κ h y)) = quartL κ y * Real.exp (h * (I4 * y)) := fun y => by
    unfold quartL well; rw [vol_val, ← Real.exp_add]; congr 1; ring
  have z : ∫ y, Real.exp (h * (I4 * y)) ∂quartP κ = (∫ y, Real.exp (-(8 * Real.pi ^ 2 / 3 * well κ h y))) / ∫ y, quartL κ y := by
    change ∫ y, Real.exp (h * (I4 * y)) ∂muL κ = _
    rw [muL_int]; unfold meanL; simp only [w]; congr 1; exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  unfold Measure.tilted
  rw [z]
  unfold quartP tiltP
  rw [← withDensity_mul _ (by unfold quartL; fun_prop) (by fun_prop)]
  congr 1
  ext1 y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg (by unfold quartL; positivity) q0.le), w]
  congr 1
  generalize (∫ y, Real.exp (-(8 * Real.pi ^ 2 / 3 * well κ h y))) = Z
  rcases eq_or_ne Z 0 with rfl | Z0
  · simp
  · field_simp

instance tiltP_prob (κ h : ℝ) : IsProbabilityMeasure (tiltP κ h) := by rw [tiltP_eq]; exact isProbabilityMeasure_tilted (tilt_int κ h)

instance limitT_prob (κ h : ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) : IsProbabilityMeasure (limitT κ h f) := by unfold limitT; infer_instance

/-- The exponential moment of the limit law without a source. -/
lemma limP_exp (κ h : ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) : ∫ x : RE k, Real.exp (h * (I4 * x.1)) ∂limitP κ f = ∫ y, Real.exp (h * (I4 * y)) ∂quartP κ := by
  unfold limitP
  have := integral_fun_fst (μ := quartP κ) (ν := multivariateGaussian 0 (covL f)) fun y => Real.exp (h * (I4 * y))
  rw [this]; simp

/-- The limit law with a source is the one without, with the density `exp(h V y)`. -/
lemma limitT_int (κ h : ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) (G : RE k → ℝ) :
    ∫ x, G x ∂limitT κ h f = (∫ x, G x * Real.exp (h * (I4 * x.1)) ∂limitP κ f) / ∫ x : RE k, Real.exp (h * (I4 * x.1)) ∂limitP κ f := by
  have e : limitT κ h f = (limitP κ f).tilted fun x => h * (I4 * x.1) := by
    unfold limitT
    rw [tiltP_eq]
    unfold Measure.tilted
    rw [limP_exp]
    unfold limitP
    exact prod_withDensity_left (by fun_prop)
  rw [e, integral_tilted, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)

/-! ### The volume -/

lemma vS_nn {a : ℝ} (a0 : 0 < a) (x : Site) : 0 ≤ vS a x := by rw [vS_ms]; exact (ms_pos a0 x).le

/-- The volumes of regions that contain the cubes tend to the volume of the sphere. -/
lemma volL_lim {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (at0 : Tendsto a atTop (𝓝 0)) {N : ℕ → ℕ} (size : Tendsto (fun n => a n * N n) atTop atTop) {Λ : ℕ → Finset Site} (sub : ∀ n, cube (N n) ⊆ Λ n) :
    Tendsto (fun n => volL (a n) (Λ n)) atTop (𝓝 I4) := by
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨R, a₁, R0, a10, -, h⟩ := vol_ev (half_pos ε0)
  filter_upwards [at0.eventually_le_const a10, size.eventually_ge_atTop R] with n h1 h2
  have ve : volL (a n) (Λ n) = ∑ x ∈ Λ n, ms (a n) x := by unfold volL; simp only [ms_cf]
  have k := h (a n) (a0 n) h1 (Λ n)
  have k2 := k.2 fun x hx => sub n (mem_zb.2 (by
    have : a n * nrm x ≤ a n * N n := hx.trans h2
    exact_mod_cast le_of_mul_le_mul_left this (a0 n)))
  rw [Real.dist_eq, ve, abs_lt]; constructor <;> linarith [k.1]

/-- The mean of the lowest mode tends to one. -/
lemma cU_lim {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) {u : ℕ → Site → ℝ} (sm : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) (one : Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0))
    {Λ : ℕ → Finset Site} (v : Tendsto (fun n => volL (a n) (Λ n)) atTop (𝓝 I4)) : Tendsto (fun n => cU (a n) (Λ n) (u n)) atTop (𝓝 1) := by
  have I0 := I4_pos
  have q : Tendsto (fun n => √((∑' x, vS (a n) x * (u n x - 1) ^ 2) / volL (a n) (Λ n))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (one.div v I0.ne'); rw [zero_div, Real.sqrt_zero] at this; exact this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ q)
  filter_upwards [sm, v.eventually_const_lt I0] with n h1 h2
  have m0 := vS_nn (a0 n)
  set v := volL (a n) (Λ n) with hv
  have ve : v = ∑ x ∈ Λ n, vS (a n) x := rfl
  have e : cU (a n) (Λ n) (u n) - 1 = (∑ x ∈ Λ n, vS (a n) x * (u n x - 1)) / v := by
    have : ∑ x ∈ Λ n, vS (a n) x * (u n x - 1) = ∑ x ∈ Λ n, vS (a n) x * u n x - v := by
      rw [ve, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]; unfold cU; rw [← hv]; field_simp
  rw [Real.norm_eq_abs, e]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, div_pow, div_le_div_iff₀ (by positivity) h2]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Λ n) (fun x => √(vS (a n) x)) fun x => √(vS (a n) x) * (u n x - 1)
  have c1 : ∀ x, √(vS (a n) x) * (√(vS (a n) x) * (u n x - 1)) = vS (a n) x * (u n x - 1) := fun x => by rw [← mul_assoc, Real.mul_self_sqrt (m0 x)]
  have c2 : ∀ x, (√(vS (a n) x) * (u n x - 1)) ^ 2 = vS (a n) x * (u n x - 1) ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt (m0 x)]
  simp only [c1, c2, Real.sq_sqrt (m0 _)] at cs
  rw [← ve] at cs
  have T := h1.sum_le_tsum (Λ n) fun x _ => mul_nonneg (m0 x) (sq_nonneg (u n x - 1))
  have := mul_le_mul_of_nonneg_right (cs.trans (mul_le_mul_of_nonneg_left T h2.le)) h2.le
  linarith

/-- **The parameters in the limit** `n → ∞`. -/
lemma par_lim {l J a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (at0 : Tendsto a atTop (𝓝 0)) (L0 : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0)) {N : ℕ → ℕ} (size : Tendsto (fun n => a n * N n) atTop atTop)
    {u : ℕ → Site → ℝ} (sm : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) (one : Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0))
    {Λ : ℕ → Finset Site} (sub : ∀ n, cube (N n) ⊆ Λ n) (A : Avg) (S : Src) : Tendsto (fun n => par A S (l n) (J n) (a n) (Λ n) (u n)) atTop (𝓝 ((1, 0), I4, 0)) := by
  have v := volL_lim a0 at0 size sub
  have c := cU_lim a0 sm one v
  have q : Tendsto (fun n => √√(lamL (l n) (J n))) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto _).comp L0
    simpa only [Function.comp_def, Real.sqrt_zero] using this
  have d : Tendsto (fun n => √√(lamL (l n) (J n)) / volL (a n) (Λ n)) atTop (𝓝 0) := by have := q.div v I4_pos.ne'; rw [zero_div] at this; exact this
  have pA : Tendsto (fun n => parA A (l n) (J n) (a n) (Λ n) (u n)) atTop (𝓝 (1, 0)) := by
    cases A with
    | low => exact tendsto_const_nhds
    | plain => exact c.prodMk_nhds d
  have pS : Tendsto (fun n => parS S (l n) (J n) (a n) (Λ n) (u n)) atTop (𝓝 (I4, 0)) := by
    cases S with
    | low => exact tendsto_const_nhds
    | plain => have := (c.const_mul I4).prodMk_nhds (d.const_mul I4); rw [mul_one, mul_zero] at this; exact this
    | field => have := (v.mul c).prodMk_nhds q; rw [mul_one] at this; exact this
  exact pA.prodMk_nhds pS

/-- **The parameters on the infinite lattice**, at a fixed `n`. -/
lemma par_inf {l b J a τ : ℝ} (a0 : 0 < a) {u : Site → ℝ} (I : IsLowInf l b J a u τ) {Λ₀ : Finset Site} (v0 : 0 < volL a Λ₀) (A : Avg) (S : Src) : ∃ p : PS, Tendsto (fun Λ => par A S l J a Λ u) atTop (𝓝 p) := by
  have m0 := vS_nn a0
  have v : Tendsto (volL a) atTop (𝓝 (∑' x, vS a x)) := I.vol.hasSum
  have vp : (∑' x, vS a x) ≠ 0 := (v0.trans_le (I.vol.sum_le_tsum Λ₀ fun x _ => m0 x)).ne'
  have s : Summable fun x => vS a x * u x := by
    refine (I.vol.add I.norm.summable).of_nonneg_of_le (fun x => mul_nonneg (m0 x) (I.nonneg x)) fun x => ?_
    have := mul_nonneg (m0 x) (by nlinarith [sq_nonneg (u x - 1), I.nonneg x] : 0 ≤ 1 + u x ^ 2 - u x)
    linarith
  have c : Tendsto (fun Λ => cU a Λ u) atTop (𝓝 ((∑' x, vS a x * u x) / ∑' x, vS a x)) := s.hasSum.div v vp
  have d := (tendsto_const_nhds (x := √√(lamL l J))).div v vp
  have pA : ∃ p, Tendsto (fun Λ => parA A l J a Λ u) atTop (𝓝 p) := by
    cases A with
    | low => exact ⟨_, tendsto_const_nhds⟩
    | plain => exact ⟨_, c.prodMk_nhds d⟩
  have pS : ∃ p, Tendsto (fun Λ => parS S l J a Λ u) atTop (𝓝 p) := by
    cases S with
    | low => exact ⟨_, tendsto_const_nhds⟩
    | plain => exact ⟨_, (c.const_mul I4).prodMk_nhds (d.const_mul I4)⟩
    | field => exact ⟨_, (v.mul c).prodMk_nhds tendsto_const_nhds⟩
  obtain ⟨p, hp⟩ := pA; obtain ⟨q, hq⟩ := pS
  exact ⟨_, hp.prodMk_nhds hq⟩

end FlatTriviality
