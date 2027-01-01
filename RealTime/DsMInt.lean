import RealTime.DsMDom

/-!
# The momentum integral at Euclidean points

`mink_int`: `∫ |p| K(β|p|) K(α|p|) e^{ix·p} d³p/2|p| = 2π² ∫ c(u) (α² + β² + |x|² + 2αβ cosh u)^{-3/2} du`, where `K(r) = ∫ c(t) e^{-r cosh t} dt` and `c = cM m`.
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace

namespace RealTime.DsM

/-- `∫ |p| e^{-τ|p| + ix·p} d³p/2|p| = 4πτ/(τ² + |x|²)²`. -/
lemma cone_one {τ : ℝ} (ht : 0 < τ) (x : P) :
    Integrable (fun p => (‖p‖ : ℂ) * Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫)) cone ∧
    ∫ p, (‖p‖ : ℂ) * Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫) ∂cone = ((4 * Real.pi * τ / (τ ^ 2 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have nr : ∀ (s : ℝ) (p : P), ‖Complex.exp (-s * ‖p‖ + Complex.I * ⟪x, p⟫)‖ = Real.exp (-s * ‖p‖) := fun s p => by
    rw [Complex.norm_exp]; congr 1; simp
  have bd : Integrable (fun p : P => 4 / τ * Real.exp (-(τ / 4) * ‖p‖)) cone := (cone_dec (by positivity)).const_mul _
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := cone) (bound := fun p : P => 4 / τ * Real.exp (-(τ / 4) * ‖p‖)) (x₀ := τ) (s := Set.Ioi (τ / 2))
    (F := fun (s : ℝ) (p : P) => Complex.exp (-s * ‖p‖ + Complex.I * ⟪x, p⟫)) (F' := fun (s : ℝ) (p : P) => -((‖p‖ : ℂ) * Complex.exp (-s * ‖p‖ + Complex.I * ⟪x, p⟫)))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun s => (by fun_prop : Continuous fun p : P => Complex.exp (-s * ‖p‖ + Complex.I * ⟪x, p⟫)).aestronglyMeasurable)
    (cone_kern (τ := τ) (by simpa using ht) x).1 (by fun_prop : Continuous fun p : P => -((‖p‖ : ℂ) * Complex.exp (-τ * ‖p‖ + Complex.I * ⟪x, p⟫))).aestronglyMeasurable
    (ae_of_all _ fun p s hs => ?_) bd (ae_of_all _ fun p s _ => ?_)
  · refine ⟨by simpa using k.1.neg, ?_⟩
    have g : ∀ s : ℝ, 0 < s → ∫ p, Complex.exp (-s * ‖p‖ + Complex.I * ⟪x, p⟫) ∂cone = ((2 * Real.pi / (s ^ 2 + ‖x‖ ^ 2) : ℝ) : ℂ) := fun s hs => by
      have e := (cone_kern (τ := s) (by simpa using hs) x).2
      have n : ((s : ℂ) ^ 2 + (‖x‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : s ^ 2 + ‖x‖ ^ 2 ≠ 0)
      push_cast; rw [eq_div_iff n, mul_comm]; exact e
    have d : HasDerivAt (fun s : ℝ => ((2 * Real.pi / (s ^ 2 + ‖x‖ ^ 2) : ℝ) : ℂ)) ((-(4 * Real.pi * τ / (τ ^ 2 + ‖x‖ ^ 2) ^ 2) : ℝ) : ℂ) τ := by
      have a : HasDerivAt (fun s : ℝ => s ^ 2 + ‖x‖ ^ 2) (2 * τ) τ := by simpa using (hasDerivAt_pow 2 τ).add_const (‖x‖ ^ 2)
      refine ((a.inv (by positivity)).const_mul (2 * Real.pi)).ofReal_comp.congr_deriv ?_
      congr 1; ring
    have u := k.2.unique (d.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds ht] with s hs using g s hs))
    rw [integral_neg, Complex.ofReal_neg, neg_inj] at u
    exact u
  · have hs : τ / 2 < s := hs
    rw [norm_neg, norm_mul, nr, Complex.norm_real, norm_norm]
    have h1 : ‖p‖ ≤ 4 / τ * Real.exp (τ / 4 * ‖p‖) := by
      have := Real.add_one_le_exp (τ / 4 * ‖p‖)
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
    calc ‖p‖ * Real.exp (-s * ‖p‖) ≤ (4 / τ * Real.exp (τ / 4 * ‖p‖)) * Real.exp (-(τ / 2) * ‖p‖) :=
          mul_le_mul h1 (Real.exp_le_exp.2 (by nlinarith [norm_nonneg p])) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have a : HasDerivAt (fun s : ℝ => (-(s : ℂ) * ‖p‖ + Complex.I * ⟪x, p⟫)) (-(‖p‖ : ℂ)) s := by
      have := (((hasDerivAt_id s).ofReal_comp.neg).mul_const (‖p‖ : ℂ)).add_const (Complex.I * ⟪x, p⟫)
      refine this.congr_deriv ?_; simp
    exact a.cexp.congr_deriv (by ring)

/-- The function of the rapidity: `τ(t) = α cosh t + β cosh (u - t)`. -/
lemma rap_time {α β X : ℝ} (ha : 0 < α) (hb : 0 < β) (u : ℝ) :
    Integrable (fun t : ℝ => 4 * Real.pi * (β * Real.cosh (u - t) + α * Real.cosh t) / ((β * Real.cosh (u - t) + α * Real.cosh t) ^ 2 + X ^ 2) ^ 2) ∧
    ∫ t : ℝ, 4 * Real.pi * (β * Real.cosh (u - t) + α * Real.cosh t) / ((β * Real.cosh (u - t) + α * Real.cosh t) ^ 2 + X ^ 2) ^ 2
      = 2 * Real.pi ^ 2 * (α ^ 2 + β ^ 2 + X ^ 2 + 2 * α * β * Real.cosh u) ^ (-(3 / 2) : ℝ) := by
  have pi0 := Real.pi_pos
  have cu := Real.cosh_pos u
  set Q := α ^ 2 + β ^ 2 + X ^ 2 + 2 * α * β * Real.cosh u with hQ
  have Q0 : 0 < Q := by positivity
  set M := √Q with hM
  have M0 : 0 < M := Real.sqrt_pos.2 Q0
  have M2 : M ^ 2 = Q := Real.sq_sqrt Q0.le
  set T : ℝ → ℝ := fun t => β * Real.cosh (u - t) + α * Real.cosh t with hT
  set y : ℝ → ℝ := fun t => α * Real.sinh t - β * Real.sinh (u - t) with hy
  have T0 : ∀ t, 0 < T t := fun t => by have := Real.cosh_pos t; have := Real.cosh_pos (u - t); simp only [hT]; positivity
  have alg : ∀ t, T t ^ 2 + X ^ 2 = y t ^ 2 + M ^ 2 := fun t => by
    rw [M2, hQ]; simp only [hT, hy]
    have h1 := Real.cosh_sq t
    have h2 := Real.cosh_sq (u - t)
    have h3 : Real.cosh u = Real.cosh (u - t) * Real.cosh t + Real.sinh (u - t) * Real.sinh t := by rw [← Real.cosh_add]; congr 1; ring
    rw [h3]; linear_combination α ^ 2 * h1 + β ^ 2 * h2
  have yd : ∀ t, HasDerivAt y (T t) t := fun t => by
    have a := (Real.hasDerivAt_sinh t).const_mul α
    have b := ((Real.hasDerivAt_sinh (u - t)).comp t ((hasDerivAt_id t).const_sub u)).const_mul β
    refine (a.sub b).congr_deriv ?_
    simp only [hT]; ring
  set G : ℝ → ℝ := fun t => 4 * Real.pi * (y t / (2 * M ^ 2 * (y t ^ 2 + M ^ 2)) + Real.arctan (y t / M) / (2 * M ^ 3)) with hG
  have Gd : ∀ t, HasDerivAt G (4 * Real.pi * T t / (T t ^ 2 + X ^ 2) ^ 2) t := fun t => by
    have p : 0 < y t ^ 2 + M ^ 2 := by positivity
    have a := (yd t).div ((((yd t).pow 2).add_const (M ^ 2)).const_mul (2 * M ^ 2)) (show 2 * M ^ 2 * (y t ^ 2 + M ^ 2) ≠ 0 by positivity)
    have b := (((yd t).div_const M).arctan).div_const (2 * M ^ 3)
    refine ((a.add b).const_mul (4 * Real.pi)).congr_deriv ?_
    rw [alg]
    have e : 1 + (y t / M) ^ 2 = (y t ^ 2 + M ^ 2) / M ^ 2 := by field_simp; ring
    simp only [Pi.pow_apply]
    rw [e]; field_simp; ring
  have I : Integrable fun t : ℝ => 4 * Real.pi * T t / (T t ^ 2 + X ^ 2) ^ 2 := by
    refine ((rap_int (k := 0) (a := 3) le_rfl (by norm_num)).const_mul (4 * Real.pi * (α ^ 3)⁻¹)).mono' ?_ (ae_of_all _ fun t => ?_)
    · have c : Continuous T := by simp only [hT]; fun_prop
      refine (Continuous.div₀ (continuous_const.mul c) (((c.pow 2).add continuous_const).pow 2) fun t => ?_).aestronglyMeasurable
      have := T0 t; exact (show (T t ^ 2 + X ^ 2) ^ 2 ≠ 0 by positivity)
    · have t0 := T0 t
      have c0 := Real.cosh_pos t
      have lo : α * Real.cosh t ≤ T t := by have := Real.cosh_pos (u - t); simp only [hT]; nlinarith
      rw [Real.norm_of_nonneg (by positivity), zero_mul, Real.cosh_zero, one_mul]
      have e : Real.cosh t ^ (-3 : ℝ) = (Real.cosh t ^ 3)⁻¹ := by rw [Real.rpow_neg c0.le]; norm_cast
      rw [e]
      calc 4 * Real.pi * T t / (T t ^ 2 + X ^ 2) ^ 2 ≤ 4 * Real.pi * T t / (T t ^ 2) ^ 2 := by gcongr; nlinarith
        _ = 4 * Real.pi * (T t ^ 3)⁻¹ := by field_simp
        _ ≤ 4 * Real.pi * ((α * Real.cosh t) ^ 3)⁻¹ := by gcongr
        _ = _ := by rw [mul_pow, mul_inv]; ring
  refine ⟨I, ?_⟩
  have sT : Tendsto Real.sinh atTop atTop := tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop 0] with t ht using Real.self_le_sinh_iff.2 ht) tendsto_id
  have sB : Tendsto Real.sinh atBot atBot := tendsto_atBot_mono' _ (by filter_upwards [eventually_le_atBot 0] with t ht using Real.sinh_le_self_iff.2 ht) tendsto_id
  have y1 : Tendsto y atTop atTop := by
    have a := sT.const_mul_atTop ha
    have b := (sB.comp (tendsto_atBot_add_const_left atTop u tendsto_neg_atTop_atBot)).const_mul_atBot hb
    refine (a.atTop_add_atTop (tendsto_neg_atBot_atTop.comp b)).congr fun t => ?_
    simp only [hy, Function.comp]; rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  have y2 : Tendsto y atBot atBot := by
    have a := sB.const_mul_atBot ha
    have b := (sT.comp (tendsto_atTop_add_const_left atBot u tendsto_neg_atBot_atTop)).const_mul_atTop hb
    refine (a.atBot_add_atBot (tendsto_neg_atTop_atBot.comp b)).congr fun t => ?_
    simp only [hy, Function.comp]; rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  have fr : ∀ {l : Filter ℝ}, Tendsto (fun t => |y t|) l atTop → Tendsto (fun t => y t / (2 * M ^ 2 * (y t ^ 2 + M ^ 2))) l (𝓝 0) := fun {l} h => by
    have hi : Tendsto (fun t => (2 * M ^ 2)⁻¹ * |y t|⁻¹) l (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp h).const_mul (2 * M ^ 2)⁻¹
      rw [mul_zero] at this; exact this
    refine squeeze_zero_norm' ?_ hi
    filter_upwards [h.eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 2 * M ^ 2 * (y t ^ 2 + M ^ 2) by positivity), ← mul_inv, div_le_iff₀ (by positivity), ← sq_abs (y t)]
    field_simp; nlinarith [sq_nonneg M]
  have L1 : Tendsto G atTop (𝓝 (4 * Real.pi * (0 + Real.pi / 2 / (2 * M ^ 3)))) :=
    ((fr (tendsto_abs_atTop_atTop.comp y1)).add (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (y1.atTop_div_const M0)).div_const _)).const_mul _
  have L2 : Tendsto G atBot (𝓝 (4 * Real.pi * (0 + -(Real.pi / 2) / (2 * M ^ 3)))) :=
    ((fr (tendsto_abs_atBot_atTop.comp y2)).add (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp (y2.atBot_div_const M0)).div_const _)).const_mul _
  rw [integral_of_hasDerivAt_of_tendsto Gd I L2 L1]
  have q : Q ^ (-(3 / 2) : ℝ) = (M ^ 3)⁻¹ := by
    rw [Real.rpow_neg Q0.le, hM, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Q0.le]; norm_num
  rw [q]; field_simp; ring

end RealTime.DsM
