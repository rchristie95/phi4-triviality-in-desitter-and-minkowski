import FixedCoupling.RgCov13
/-!
# Package COEF, part 3: radial integrals over `ℝ⁴`

`crA_rad`: `∫ g(|p|) dp = 2π² ∫₀^∞ r³ g(r) dr`. `crA_radU`, `crA_radV`: an upper and a lower radial function whose integrals are
`2π² log(b/a)` up to constants.
-/
open MeasureTheory Filter Topology
open scoped Real
namespace Rg

/-- The Euclidean length on `ℝ⁴`. -/
noncomputable def crA_rho (p : Fin 4 → ℝ) : ℝ := √(∑ i, p i ^ 2)
lemma crA_rho_nonneg (p : Fin 4 → ℝ) : 0 ≤ crA_rho p := Real.sqrt_nonneg _
lemma crA_rho_sq (p : Fin 4 → ℝ) : crA_rho p ^ 2 = ∑ i, p i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
lemma crA_rho_norm (x : EuclideanSpace ℝ (Fin 4)) : crA_rho (WithLp.ofLp x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, crA_rho]; simp

theorem crA_rad (g : ℝ → ℝ) :
    (IntegrableOn (fun r : ℝ => r ^ 3 * g r) (Set.Ioi 0) → Integrable fun p : Fin 4 → ℝ => g (crA_rho p)) ∧
      ∫ p : Fin 4 → ℝ, g (crA_rho p) = 2 * π ^ 2 * ∫ r in Set.Ioi (0:ℝ), r ^ 3 * g r := by
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have hm := PiLp.volume_preserving_ofLp (Fin 4)
  have he : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin 4) → (Fin 4 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) = π ^ 2 / 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by rw [hf]) 0 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  constructor
  · intro h
    rw [← hm.integrable_comp_emb he]
    have := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 4))) (f := g)).2 (by
      rw [hf]; simpa only [smul_eq_mul] using h)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp]; rw [crA_rho_norm]
  · rw [← hm.integral_comp he]
    simp only [crA_rho_norm]
    rw [integral_fun_norm_addHaar volume g, hf, hv]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast; ring

/-- The upper radial function. -/
noncomputable def crA_U (K c a b r : ℝ) : ℝ := if r ≤ a then K else if r ≤ b then (r ^ 4)⁻¹ + 2 * c * (r ^ 2)⁻¹ else 0
/-- The lower radial function. -/
noncomputable def crA_V (M a b r : ℝ) : ℝ := if a < r ∧ r ≤ b then (r ^ 4)⁻¹ - M * (r ^ 6)⁻¹ else 0

lemma crA_ftc {F f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : ∀ r, 0 < r → HasDerivAt F (f r) r)
    (hc : ContinuousOn f (Set.Ioi 0)) : IntegrableOn f (Set.Ioc a b) ∧ ∫ r in Set.Ioc a b, f r = F b - F a := by
  have h1 : IntervalIntegrable f volume a b := (hc.mono fun r hr => by
    rw [Set.uIcc_of_le hab] at hr; exact lt_of_lt_of_le ha hr.1).intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 h1, ?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hd r ?_) h1
  rw [Set.uIcc_of_le hab] at hr; exact lt_of_lt_of_le ha hr.1

theorem crA_radU {K c a b : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun p : Fin 4 → ℝ => crA_U K c a b (crA_rho p)) ∧
      ∫ p : Fin 4 → ℝ, crA_U K c a b (crA_rho p) ≤ 2 * π ^ 2 * (K * a ^ 4 + Real.log (b / a) + c * b ^ 2) := by
  have hb : 0 < b := ha.trans_le hab
  have e : ∀ r ∈ Set.Ioi (0:ℝ), r ^ 3 * crA_U K c a b r =
      (Set.Ioc 0 a).indicator (fun r => K * r ^ 3) r + (Set.Ioc a b).indicator (fun r => r⁻¹ + c * (2 * r)) r := fun r hr => by
    have hr : 0 < r := hr
    unfold crA_U
    by_cases h1 : r ≤ a
    · rw [ite_eq_left h1, Set.indicator_of_mem (show r ∈ Set.Ioc 0 a from ⟨hr, h1⟩), Set.indicator_of_notMem fun h : r ∈ Set.Ioc a b => absurd h.1 (not_lt.2 h1)]
      ring
    · rw [ite_eq_right h1, Set.indicator_of_notMem fun h : r ∈ Set.Ioc 0 a => h1 h.2]
      by_cases h2 : r ≤ b
      · rw [ite_eq_left h2, Set.indicator_of_mem (show r ∈ Set.Ioc a b from ⟨not_le.1 h1, h2⟩)]; field_simp; ring
      · rw [ite_eq_right h2, Set.indicator_of_notMem fun h : r ∈ Set.Ioc a b => h2 h.2]; ring
  obtain ⟨i2, v2⟩ := crA_ftc (F := fun r => Real.log r + c * r ^ 2) (f := fun r => r⁻¹ + c * (2 * r)) ha hab
    (fun r hr => by
      have := (Real.hasDerivAt_log hr.ne').add ((hasDerivAt_pow 2 r).const_mul c)
      exact this.congr_deriv (by norm_num))
    (((continuousOn_id.inv₀ fun r hr => (Set.mem_Ioi.1 hr).ne')).add (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn)
  have i1 : IntegrableOn (fun r : ℝ => K * r ^ 3) (Set.Ioc 0 a) :=
    ((by fun_prop : Continuous fun r : ℝ => K * r ^ 3).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have v1 : ∫ r in Set.Ioc 0 a, K * r ^ 3 = K * a ^ 4 / 4 := by
    rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have j1 : IntegrableOn ((Set.Ioc 0 a).indicator fun r => K * r ^ 3) (Set.Ioi 0) := (i1.integrable_indicator measurableSet_Ioc).integrableOn
  have j2 : IntegrableOn ((Set.Ioc a b).indicator fun r => r⁻¹ + c * (2 * r)) (Set.Ioi 0) := (i2.integrable_indicator measurableSet_Ioc).integrableOn
  obtain ⟨r1, r2⟩ := crA_rad (crA_U K c a b)
  refine ⟨r1 ((j1.add j2).congr_fun (fun r hr => (e r hr).symm) measurableSet_Ioi), ?_⟩
  rw [r2, setIntegral_congr_fun measurableSet_Ioi e, integral_add j1 j2, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha.le)), v1, v2, Real.log_div hb.ne' ha.ne']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ K * a ^ 4 := by positivity
  have : 0 ≤ c * a ^ 2 := by positivity
  linarith

theorem crA_radV {M a b : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun p : Fin 4 → ℝ => crA_V M a b (crA_rho p)) ∧
      2 * π ^ 2 * (Real.log (b / a) - M / a ^ 2) ≤ ∫ p : Fin 4 → ℝ, crA_V M a b (crA_rho p) := by
  have hb : 0 < b := ha.trans_le hab
  have e : ∀ r ∈ Set.Ioi (0:ℝ), r ^ 3 * crA_V M a b r = (Set.Ioc a b).indicator (fun r => r⁻¹ - M * (r ^ 3)⁻¹) r := fun r hr => by
    have hr : 0 < r := hr
    unfold crA_V
    by_cases h2 : a < r ∧ r ≤ b
    · rw [ite_eq_left h2, Set.indicator_of_mem (show r ∈ Set.Ioc a b from h2)]; field_simp
    · rw [ite_eq_right h2, Set.indicator_of_notMem fun h : r ∈ Set.Ioc a b => h2 h]; ring
  obtain ⟨i2, v2⟩ := crA_ftc (F := fun r => Real.log r + M / 2 * (r ^ 2)⁻¹) (f := fun r => r⁻¹ - M * (r ^ 3)⁻¹) ha hab
    (fun r hr => by
      have := (Real.hasDerivAt_log hr.ne').add (((hasDerivAt_pow 2 r).fun_inv (by positivity)).const_mul (M / 2))
      refine this.congr_deriv ?_
      have := hr.ne'
      norm_num
      field_simp
      ring)
    (((continuousOn_id.inv₀ fun r hr => (Set.mem_Ioi.1 hr).ne')).sub
      (((continuousOn_id.pow 3).inv₀ fun r hr => pow_ne_zero 3 (Set.mem_Ioi.1 hr).ne').const_mul M |>.congr fun _ _ => rfl))
  have j2 : IntegrableOn ((Set.Ioc a b).indicator fun r => r⁻¹ - M * (r ^ 3)⁻¹) (Set.Ioi 0) := (i2.integrable_indicator measurableSet_Ioc).integrableOn
  obtain ⟨r1, r2⟩ := crA_rad (crA_V M a b)
  refine ⟨r1 (j2.congr_fun (fun r hr => (e r hr).symm) measurableSet_Ioi), ?_⟩
  rw [r2, setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha.le)), v2, Real.log_div hb.ne' ha.ne']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : 0 ≤ M / 2 * (b ^ 2)⁻¹ := by positivity
  have h2 : M / 2 * (a ^ 2)⁻¹ ≤ M / a ^ 2 := by
    rw [div_eq_mul_inv M (a ^ 2)]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-! ### The symbol against the Euclidean length -/
lemma crA_sym {p : Fin 4 → ℝ} (hp : p ∈ cov_box4) :
    2/5 * crA_rho p ^ 2 ≤ ∑ i, (2 - 2 * Real.cos (p i)) ∧ crA_rho p ^ 2 - crA_rho p ^ 4 / 12 ≤ ∑ i, (2 - 2 * Real.cos (p i)) ∧
      crA_rho p ≤ 7 := by
  have hpi := Real.pi_pos
  have h3 := Real.pi_lt_d2
  have hb : ∀ i, |p i| ≤ π := fun i => by
    have := hp i (Set.mem_univ i); exact abs_le.2 ⟨this.1.le, this.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [crA_rho_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := Real.cos_le_one_sub_mul_cos_sq (x := p i) (hb i)
    have h5 : (1/5) * p i ^ 2 ≤ (2 / π ^ 2) * p i ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 : ∑ i, p i ^ 4 ≤ crA_rho p ^ 4 := by
      rw [show crA_rho p ^ 4 = (crA_rho p ^ 2) ^ 2 by ring, crA_rho_sq]
      have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => p i ^ 2) (fun i _ => sq_nonneg _)
      simpa [← pow_mul] using this
    have h2 : ∑ i, (p i ^ 2 - p i ^ 4 / 12) ≤ ∑ i, (2 - 2 * Real.cos (p i)) := Finset.sum_le_sum fun i _ => by
      have := Real.cos_le_one_sub_sq_div_two_add_pow_four (p i); linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← crA_rho_sq] at h2
    linarith
  · rw [crA_rho, Real.sqrt_le_left (by norm_num)]
    have : ∑ i, p i ^ 2 ≤ ∑ _i : Fin 4, (12:ℝ) := Finset.sum_le_sum fun i _ => by
      have := hb i
      rw [← sq_abs]; nlinarith [abs_nonneg (p i)]
    simp at this; linarith

lemma crA_sym_le (p : Fin 4 → ℝ) : ∑ i, (2 - 2 * Real.cos (p i)) ≤ crA_rho p ^ 2 := by
  rw [crA_rho_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Real.one_sub_sq_div_two_le_cos (x := p i); linarith

lemma crA_box {p : Fin 4 → ℝ} (hp : crA_rho p ≤ 3) : p ∈ cov_box4 := fun i _ => by
  have h1 : p i ^ 2 ≤ crA_rho p ^ 2 := by
    rw [crA_rho_sq]; exact Finset.single_le_sum (f := fun i => p i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := abs_le.1 ((abs_le_of_sq_le_sq h1 (crA_rho_nonneg p)))
  constructor <;> linarith [Real.pi_gt_three]

end Rg
