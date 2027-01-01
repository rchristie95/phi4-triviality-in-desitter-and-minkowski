import RealTime.MassTau
import RealTime.MassSph
/-!
# Renormalised masses on the sphere, part 3: all continuous functions on the sphere, `t ≥ 0`

`l2_le`: `⟨(∫ hφ)²⟩ ≤ ‖h‖² ⟨(∫ φ)²⟩`.  `chf_cont`: Case 1 with `M² = 2` gives the characteristic functions for all continuous `h`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped NNReal ENNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

section
variable {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)}

/-- The second moment of an average as a limit over cubes. -/
lemma sec_lim (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) (g : C(S4, ℝ)) (g1 : ∀ p, |g p| ≤ 1) :
    Tendsto (fun R => ∑ x ∈ zb R, ∑ y ∈ zb R, bxS_w a x * g (stereo fun i => a * x i) * (bxS_w a y * g (stereo fun i => a * y i)) * (Phi4.phG (l / 4) (2 * b) 1 (0, t) a x y).toReal) atTop
      (𝓝 (∫ φ, (bx_latSys a σ).fld g φ ^ 2 ∂(σ : Measure (Site → ℝ)))) := by
  have aw : ∀ x, |bxS_w a x * g (stereo fun i => a * x i)| ≤ bxS_w a x := fun x => by
    rw [abs_mul, abs_of_nonneg (bxS_w_nn a0 x)]; exact mul_le_of_le_one_right (bxS_w_nn a0 x) (g1 _)
  have L := bxS_R_lim hl a0 a1 t0 h (k := 2) (g := fun _ x => bxS_w a x * g (stereo fun i => a * x i)) fun _ => aw
  have e : ∀ φ : Site → ℝ, ∏ _i : Fin 2, ∑' x : Site, bxS_w a x * g (stereo fun i => a * x i) * φ x = (bx_latSys a σ).fld g φ ^ 2 := fun φ => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, bxS_fld]
  simp only [e] at L
  refine L.congr fun R => ?_
  have two : ∀ φ : Site → ℝ, ∏ _i : Fin 2, ∑ x ∈ zb R, bxS_w a x * g (stereo fun i => a * x i) * φ x
      = (∑ x ∈ zb R, bxS_w a x * g (stereo fun i => a * x i) * φ x) * ∑ x ∈ zb R, bxS_w a x * g (stereo fun i => a * x i) * φ x := fun φ => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq]
  simp only [two]
  exact Phi4.two_fin (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩) (bxS_isSt hl h) _ _ _

/-- **Averages against bounded functions are at most the average of the field**, in `L²`. -/
lemma l2_le (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) (g : C(S4, ℝ)) :
    ∫ φ, (bx_latSys a σ).fld g φ ^ 2 ∂(σ : Measure (Site → ℝ)) ≤ ‖g‖ ^ 2 * (bx_latSys a σ).S := by
  rcases eq_or_lt_of_le (norm_nonneg g) with z | z
  · have g0 : g = 0 := norm_eq_zero.1 z.symm
    have : ∀ φ : Site → ℝ, (bx_latSys a σ).fld (0 : C(S4, ℝ)) φ = 0 := fun φ => by rw [bxS_fld]; simp
    rw [g0]; simp [this]
  have b1 : ∀ p, |(‖g‖⁻¹ • g) p| ≤ 1 := fun p => by
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 z), inv_mul_le_iff₀ z, mul_one]
    exact g.norm_coe_le_norm p
  have key : ∫ φ, (bx_latSys a σ).fld (‖g‖⁻¹ • g) φ ^ 2 ∂(σ : Measure (Site → ℝ)) ≤ (bx_latSys a σ).S := by
    refine le_of_tendsto_of_tendsto' (sec_lim hl a0 a1 t0 h _ b1) (sec_lim hl a0 a1 t0 h 1 fun p => by simp) fun R => ?_
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have wx := bxS_w_nn a0 x; have wy := bxS_w_nn a0 y
    simp only [one_apply, mul_one]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg wx, abs_of_nonneg wy]
    exact mul_le_mul (mul_le_of_le_one_right wx (b1 _)) (mul_le_of_le_one_right wy (b1 _)) (by positivity) wx
  have e : ∀ φ : Site → ℝ, (bx_latSys a σ).fld (‖g‖⁻¹ • g) φ ^ 2 = (‖g‖ ^ 2)⁻¹ * (bx_latSys a σ).fld g φ ^ 2 := fun φ => by
    rw [bxS_lin_lat, mul_pow, inv_pow]
  simp only [e] at key
  rw [integral_const_mul, inv_mul_le_iff₀ (by positivity)] at key
  exact key
end

/-- Characteristic functions of nearby variables. -/
lemma cis_near {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ] {u v w : Ω → ℝ} (mu : Measurable u) (mv : Measurable v) (ad : ∀ᵐ φ ∂σ, u φ - v φ = w φ)
    (i1 : Integrable (fun φ => |w φ|) σ) (i2 : Integrable (fun φ => w φ ^ 2) σ) :
    ‖∫ φ, Complex.exp (Complex.I * (u φ : ℂ)) ∂σ - ∫ φ, Complex.exp (Complex.I * (v φ : ℂ)) ∂σ‖ ≤ √(∫ φ, w φ ^ 2 ∂σ) := by
  have ie : ∀ {f : Ω → ℝ}, Measurable f → Integrable (fun φ => Complex.exp (Complex.I * (f φ : ℂ))) σ := fun {f} mf =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun φ => by rw [Complex.norm_exp_I_mul_ofReal])
  rw [← integral_sub (ie mu) (ie mv)]
  calc _ ≤ ∫ φ, |w φ| ∂σ := by
        refine norm_integral_le_of_norm_le i1 (ad.mono fun φ k => ?_)
        rw [← k]
        have e : Complex.exp (Complex.I * (u φ : ℂ)) - Complex.exp (Complex.I * (v φ : ℂ)) = Complex.exp (Complex.I * (v φ : ℂ)) * (Complex.exp (Complex.I * ((u φ - v φ : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
        rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ _ := by
        refine Real.le_sqrt_of_sq_le ?_
        have v := variance_nonneg (fun φ => |w φ|) σ
        have ml : MemLp (fun φ => |w φ|) 2 σ := (memLp_two_iff_integrable_sq i1.aestronglyMeasurable).2 (by simpa only [sq_abs] using i2)
        rw [variance_eq_sub ml] at v
        simp only [Pi.pow_apply, sq_abs] at v
        linarith

/-- The characteristic functions are continuous in the test function. -/
lemma chf_near {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (hσ : bx_IsSt l b a t σ) (h g : C(S4, ℝ)) :
    ‖∫ φ, Complex.exp (Complex.I * ((bx_latSys a σ).fld h φ : ℂ)) ∂(σ : Measure (Site → ℝ)) - ∫ φ, Complex.exp (Complex.I * ((bx_latSys a σ).fld g φ : ℂ)) ∂(σ : Measure (Site → ℝ))‖ ≤ ‖h - g‖ * √(bx_latSys a σ).S := by
  have am : ∀ (f : C(S4, ℝ)) (m : ℕ), Integrable (fun φ : Site → ℝ => |(bx_latSys a σ).fld f φ| ^ m) (σ : Measure (Site → ℝ)) := fun f m => bxS_lat_am hl hb a0 a1 t0 hσ f m
  -- the averages are additive almost surely
  have ad : ∀ᵐ φ : Site → ℝ ∂(σ : Measure (Site → ℝ)), (bx_latSys a σ).fld h φ - (bx_latSys a σ).fld g φ = (bx_latSys a σ).fld (h - g) φ := by
    have G := Phi4.good_ae a0 a1 (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩) (bxS_isSt hl hσ)
    refine G.mono fun φ hφ => ?_
    have hs : Summable fun x : Z4 => Spin.Om a x ^ 3 * |φ x| := hφ
    have sf : ∀ f : C(S4, ℝ), Summable fun x : Z4 => bxS_w a x * f (stereo fun i => a * x i) * φ x := fun f => by
      refine Summable.of_norm_bounded (hs.mul_left (a ^ 3 * ‖f‖)) fun x => ?_
      have o := Spin.Om_pos a x
      have k := f.norm_coe_le_norm (stereo fun i => a * x i)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (φ x), abs_of_nonneg (bxS_w_nn a0 x)]
      have w : bxS_w a x = a ^ 3 * Spin.Om a x ^ 3 := by unfold bxS_w; rw [cf_Om]
      rw [w]
      calc _ ≤ a ^ 3 * Spin.Om a x ^ 3 * ‖f‖ * |φ x| := by gcongr
        _ = _ := by ring
    have k : ∀ f : C(S4, ℝ), (bx_latSys a σ).fld f φ = ∑' x : Z4, bxS_w a x * f (stereo fun i => a * x i) * φ x := fun f => bxS_fld a σ f φ
    rw [k, k, k, ← (sf h).tsum_sub (sf g)]
    exact tsum_congr fun x => by rw [sub_apply]; ring
  have i1 : Integrable (fun φ : Site → ℝ => |(bx_latSys a σ).fld (h - g) φ|) (σ : Measure (Site → ℝ)) := (am (h - g) 1).congr (ae_of_all _ fun φ => pow_one _)
  have i2 : Integrable (fun φ : Site → ℝ => (bx_latSys a σ).fld (h - g) φ ^ 2) (σ : Measure (Site → ℝ)) := (am (h - g) 2).congr (ae_of_all _ fun φ => sq_abs _)
  calc _ ≤ √(∫ φ : Site → ℝ, (bx_latSys a σ).fld (h - g) φ ^ 2 ∂(σ : Measure (Site → ℝ))) := cis_near (σ : Measure (Site → ℝ)) (bxS_lat_meas a σ h) (bxS_lat_meas a σ g) ad i1 i2
    _ ≤ √(‖h - g‖ ^ 2 * (bx_latSys a σ).S) := Real.sqrt_le_sqrt (l2_le hl a0 a1 t0 hσ _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **All continuous functions**, for a sequence in Case 1 with `M² = 2`. -/
theorem chf_cont {l b r : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 ≤ t n)
    (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) (C : bx_Case1 r 2 fun n => bx_latSys (a n) (σ n)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * greenCov h h) / 2) : ℂ)) := by
  change Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((bx_latSys (a n) (σ n)).fld h φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop _
  set E : C(S4, ℝ) → ℂ := fun h => (Real.exp (-(r * greenCov h h) / 2) : ℂ) with hE
  -- the limit is continuous in `h`
  have cE : Tendsto (fun g : C(S4, ℝ) => E g) (𝓝 h) (𝓝 (E h)) := by
    have c : Tendsto (fun g : C(S4, ℝ) => greenCov g g) (𝓝 h) (𝓝 (greenCov h h)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have z : Tendsto (fun g : C(S4, ℝ) => ‖g - h‖ * (‖g‖ + ‖h‖) * ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area) (𝓝 h) (𝓝 0) := by
        have : Continuous fun g : C(S4, ℝ) => ‖g - h‖ * (‖g‖ + ‖h‖) * ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area := by fun_prop
        have := this.tendsto h
        simpa using this
      exact squeeze_zero (fun _ => norm_nonneg _) (fun g => green_lip g h) z
    exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((c.const_mul r).neg.div_const 2))
  rw [Metric.tendsto_nhds]
  intro ε e0
  set s := r * bx_vv / 2 with hs
  have v := bx_vv_pos
  have s0 : 0 < s := by positivity
  obtain ⟨δ, δ0, hδ⟩ := Metric.tendsto_nhds_nhds.1 cE (ε / 3) (by positivity)
  obtain ⟨g, sg, hg⟩ := smooth_dense h (lt_min δ0 (show 0 < ε / (3 * √(s + 1)) by positivity))
  obtain ⟨e1, e2⟩ := sobo_two sg
  have L := case1_chf (s := fun n => bx_latSys (a n) (σ n)) (fun n => inferInstanceAs (IsProbabilityMeasure (σ n : Measure (Site → ℝ)))) (fun n f => bxS_lat_meas _ _ f) C sg (by rw [e1]; positivity)
  rw [e1] at L
  filter_upwards [Metric.tendsto_nhds.1 L (ε / 3) (by positivity), ha.eventually (ge_mem_nhds one_pos), C.1.eventually (gt_mem_nhds (lt_add_one _))] with n h1 h2 h3
  have k := chf_near hl hb (a0 n) h2 (t0 n) (hσ n) h g
  have k2 := hδ (x := g) (by rw [dist_comm, dist_eq_norm]; exact hg.trans_le (min_le_left _ _))
  have k3 : ‖h - g‖ * √(bx_latSys (a n) (σ n)).S ≤ ε / 3 := by
    calc _ ≤ ε / (3 * √(s + 1)) * √(s + 1) := by
          gcongr
          · exact (hg.trans_le (min_le_right _ _)).le
      _ = _ := by field_simp
  have h1 : dist (∫ φ, Complex.exp (Complex.I * ((bx_latSys (a n) (σ n)).fld g φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) (E g) < ε / 3 := h1
  rw [← dist_eq_norm] at k
  have t1 := dist_triangle4 (∫ φ, Complex.exp (Complex.I * ((bx_latSys (a n) (σ n)).fld h φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) (∫ φ, Complex.exp (Complex.I * ((bx_latSys (a n) (σ n)).fld g φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) (E g) (E h)
  linarith
end RealTime.Mass
