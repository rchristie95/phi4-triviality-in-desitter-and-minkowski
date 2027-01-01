import RealTime.DsMM0e
import RealTime.DsMThHv2

/-!
# The limit `M² → 0` at times of the order `1/M²`

`FM_ou`: `m FM m (b_s) → 3/(8π²) e^{-τ/3}` for `s = τ/m`, `m → 0`, if `b_s ~ A e^s`.  After the substitution `t = x/m` in the integral over the rapidity only the part `|x| > τ` contributes.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

lemma div_top {c : ℝ} (h : 0 < c) : Tendsto (fun m : ℝ => c / m) (𝓝[>] 0) atTop := by
  simp only [div_eq_mul_inv]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop h

lemma exp_div {c : ℝ} (h : 0 < c) : Tendsto (fun m : ℝ => Real.exp (-(c / m))) (𝓝[>] 0) (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (div_top h)

lemma kap_prod (h1 : m ≤ 9 / 4) : (3 / 2 - kap m) * (3 / 2 + kap m) = m := by
  have k := Real.sq_sqrt (show 0 ≤ 9 / 4 - m by linarith)
  change (3 / 2 - √(9 / 4 - m)) * (3 / 2 + √(9 / 4 - m)) = m; linear_combination -k

lemma kap_lim : Tendsto kap (𝓝[>] 0) (𝓝 (3 / 2)) := by
  have c : Continuous fun m : ℝ => √(9 / 4 - m) := by fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [sub_zero, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  exact this.congr fun m => by unfold kap; norm_num

/-- The rate of the decay in units of `m`. -/
lemma rate_div (h0 : 0 < m) (h1 : m ≤ 9 / 4) (y : ℝ) : (3 / 2 - kap m) * (y / m) = y / (3 / 2 + kap m) := by
  have k := kap_nonneg m
  have p : 0 < 3 / 2 + kap m := by linarith
  have q : 0 < 3 / 2 - kap m := by linarith [kap_lt h0]
  have e := kap_prod h1
  have h := h0.ne'
  rw [mul_div_assoc', div_eq_div_iff h p.ne']
  linear_combination y * e

lemma cM_exp (h1 : m ≤ 9 / 4) (t : ℝ) : cM m t = (Real.exp (kap m * t) + Real.exp (-(kap m * t))) / 2 := by
  unfold cM; rw [ite_eq_left h1, ← Real.cosh_eq]; rfl

/-- The factor of the mass outside. -/
lemma amp_out {y : ℝ} (y0 : 0 < y) : Tendsto (fun m : ℝ => cM m (y / m) * Real.exp (-(3 / 2 * (y / m)))) (𝓝[>] 0) (𝓝 (Real.exp (-(y / 3)) / 2)) := by
  have a : Tendsto (fun m : ℝ => Real.exp (-(y / (3 / 2 + kap m)))) (𝓝[>] 0) (𝓝 (Real.exp (-(y / (3 / 2 + 3 / 2))))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.div (kap_lim.const_add _) (by norm_num)).neg)
  have b : Tendsto (fun m : ℝ => Real.exp (-((3 / 2 + kap m) * (y / m)))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ (exp_div y0)
    filter_upwards [self_mem_nhdsWithin] with m hm
    have k := kap_nonneg m
    have : 0 < y / m := div_pos y0 hm
    exact Real.exp_le_exp.2 (by nlinarith)
  have t := (a.add b).div_const 2
  rw [add_zero, show (3 / 2 + 3 / 2 : ℝ) = 3 by norm_num] at t
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 9 / 4 by norm_num)] with m hm
  have e : ∀ a b c : ℝ, (a + b) / 2 * c = (a * c + b * c) / 2 := fun a b c => by ring
  rw [cM_exp hm.2.le, ← rate_div hm.1 hm.2.le, e, ← Real.exp_add, ← Real.exp_add]
  congr 2
  · congr 1; ring
  · congr 1; ring

section
variable {τ : ℝ} {b : ℝ → ℂ} {A : ℂ}

lemma scale_eq (t : ℝ) {z c : ℂ} (h : (Real.exp (-t) : ℂ) * z = c) (n : c ≠ 0) : z ^ ((-(3 / 2) : ℝ) : ℂ) = ((Real.exp (-(3 / 2 * t)) : ℝ) : ℂ) * c ^ ((-(3 / 2) : ℝ) : ℂ) := by
  have e : z = (Real.exp t : ℂ) * c := by
    have : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
    rw [← h, ← mul_assoc, this, one_mul]
  rw [e, pos_mul_cpow (Real.exp_pos t) n, ← Real.exp_mul]; congr 3; ring

lemma ech (t : ℝ) : Real.exp (-t) * Real.cosh t = (1 + Real.exp (-(2 * t))) / 2 := by
  rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring_nf; simp

/-- Outside of `|x| ≤ τ`. -/
lemma pt_out (t0 : 0 < τ) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) {y : ℝ} (hy : τ < y) :
    Tendsto (fun m : ℝ => (cM m (y / m) : ℂ) * ((Real.cosh (y / m) : ℂ) - b (τ / m)) ^ ((-(3 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((√2 * Real.exp (-(y / 3)) : ℝ) : ℂ)) := by
  have y0 := t0.trans hy
  have c1 : Tendsto (fun m : ℝ => (1 + Real.exp (-(2 * y / m))) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have := ((exp_div (show 0 < 2 * y by positivity)).const_add 1).div_const 2; rwa [add_zero] at this
  have c2 : Tendsto (fun m : ℝ => (Real.exp (-((y - τ) / m)) : ℂ) * ((Real.exp (-(τ / m)) : ℂ) * b (τ / m))) (𝓝[>] 0) (𝓝 (((0 : ℝ) : ℂ) * A)) :=
    ((Complex.continuous_ofReal.tendsto _).comp (exp_div (show 0 < y - τ by linarith))).mul (hb.comp (div_top t0))
  have c := ((Complex.continuous_ofReal.tendsto _).comp c1).sub c2
  rw [ofReal_zero, zero_mul, sub_zero] at c
  have sl : ((1 / 2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by norm_num)
  have d := (continuousAt_cpow_const (b := ((-(3 / 2) : ℝ) : ℂ)) sl).tendsto.comp c
  have v : ((1 / 2 : ℝ) : ℂ) ^ ((-(3 / 2) : ℝ) : ℂ) = ((2 * √2 : ℝ) : ℂ) := by
    rw [← ofReal_cpow (by norm_num)]; congr 1
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [v] at d
  have T := ((Complex.continuous_ofReal.tendsto _).comp (amp_out y0)).mul d
  have w : ((Real.exp (-(y / 3)) / 2 : ℝ) : ℂ) * ((2 * √2 : ℝ) : ℂ) = ((√2 * Real.exp (-(y / 3)) : ℝ) : ℂ) := by push_cast; ring
  rw [w] at T
  refine T.congr' ?_
  filter_upwards [c.eventually_ne (slitPlane_ne_zero sl)] with m hm
  simp only [Function.comp] at hm ⊢
  have h : (Real.exp (-(y / m)) : ℂ) * ((Real.cosh (y / m) : ℂ) - b (τ / m)) = (((1 + Real.exp (-(2 * y / m))) / 2 : ℝ) : ℂ) - (Real.exp (-((y - τ) / m)) : ℂ) * ((Real.exp (-(τ / m)) : ℂ) * b (τ / m)) := by
    rw [mul_sub, ← ofReal_mul, ech]
    congr 1
    · rw [mul_div_assoc]
    · rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add]; congr 3; ring
  rw [scale_eq (y / m) h hm, ofReal_mul]; ring

/-- Inside of `|x| < τ`. -/
lemma pt_in (hA : -A ∈ slitPlane) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) {y : ℝ} (y0 : 0 ≤ y) (hy : y < τ) :
    Tendsto (fun m : ℝ => (cM m (y / m) : ℂ) * ((Real.cosh (y / m) : ℂ) - b (τ / m)) ^ ((-(3 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have t0 := y0.trans_lt hy
  have c1 : Tendsto (fun m : ℝ => Real.exp (-(τ / m)) * Real.cosh (y / m)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ (exp_div (show 0 < τ - y by linarith))
    filter_upwards [self_mem_nhdsWithin] with m hm
    have p : 0 ≤ y / m := div_nonneg y0 (le_of_lt hm)
    have : Real.cosh (y / m) ≤ Real.exp (y / m) := by rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (show -(y / m) ≤ y / m by linarith)]
    calc _ ≤ Real.exp (-(τ / m)) * Real.exp (y / m) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have c := ((Complex.continuous_ofReal.tendsto _).comp c1).sub (hb.comp (div_top t0))
  rw [ofReal_zero, zero_sub] at c
  have d := ((continuousAt_cpow_const (b := ((-(3 / 2) : ℝ) : ℂ)) hA).tendsto.comp c).norm
  have a : Tendsto (fun m : ℝ => |cM m (y / m)| * Real.exp (-(3 / 2 * (τ / m)))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ (exp_div (show 0 < 3 / 2 * (τ - y) by linarith))
    filter_upwards [self_mem_nhdsWithin] with m hm
    have p : 0 ≤ y / m := div_nonneg y0 (le_of_lt hm)
    have q : Real.cosh (3 / 2 * (y / m)) ≤ Real.exp (3 / 2 * (y / m)) := by rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (show -(3 / 2 * (y / m)) ≤ 3 / 2 * (y / m) by linarith)]
    calc _ ≤ Real.exp (3 / 2 * (y / m)) * Real.exp (-(3 / 2 * (τ / m))) := mul_le_mul_of_nonneg_right ((cM_le0 hm _).trans q) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have T := a.mul d
  rw [zero_mul] at T
  refine squeeze_zero_norm' ?_ T
  filter_upwards [c.eventually_ne (slitPlane_ne_zero hA)] with m hm
  simp only [Function.comp] at hm ⊢
  have h : (Real.exp (-(τ / m)) : ℂ) * ((Real.cosh (y / m) : ℂ) - b (τ / m)) = ((Real.exp (-(τ / m)) * Real.cosh (y / m) : ℝ) : ℂ) - (Real.exp (-(τ / m)) : ℂ) * b (τ / m) := by rw [mul_sub, ← ofReal_mul]
  rw [scale_eq (τ / m) h hm, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]

/-- **Times of the order `1/M²`.** -/
theorem FM_ou (t0 : 0 < τ) (hA : -A ∈ slitPlane) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) :
    Tendsto (fun m : ℝ => (m : ℂ) * FM m (b (τ / m))) (𝓝[>] 0) (𝓝 ((3 / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ)) := by
  have pi0 := Real.pi_pos
  obtain ⟨R, R0, δ, d, low⟩ := ray_low hA
  have ev : ∀ᶠ m : ℝ in 𝓝[>] 0, Low δ ((Real.exp (-(τ / m)) : ℂ) * b (τ / m)) := ((hb.comp (div_top t0)).eventually (Metric.ball_mem_nhds A R0)).mono fun m hm => low _ hm
  set G : ℝ → ℝ := fun y => if τ < y then √2 * Real.exp (-(y / 3)) else 0 with hG
  have T : Tendsto (fun m : ℝ => ∫ x : ℝ, (cM m (x / m) : ℂ) * ((Real.cosh (x / m) : ℂ) - b (τ / m)) ^ ((-(3 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (∫ x : ℝ, ((G |x| : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (δ / 2) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 3 * |x|))) ?_ ?_ ((exp_dec (by norm_num)).const_mul _) ?_
    · filter_upwards [ev] with m h
      exact (((Complex.continuous_ofReal.comp (cM_cont m)).mul (pow_cont d h ((-(3 / 2) : ℝ) : ℂ))).comp (continuous_id.div_const m)).aestronglyMeasurable
    · filter_upwards [ev, Ioo_mem_nhdsGT (show (0 : ℝ) < 9 / 4 by norm_num)] with m h hm
      refine ae_of_all _ fun x => ?_
      have k0 := kap_nonneg m
      have k1 := kap_lt hm.1
      have p := pow_dec d h (a := 3 / 2) (by norm_num) (x / m)
      have q : |cM m (x / m)| ≤ Real.exp (kap m * (|x| / m)) := by
        refine (cM_le m _).trans ?_
        have n : 0 ≤ kap m * (|x| / m) := mul_nonneg k0 (div_nonneg (abs_nonneg _) hm.1.le)
        rw [← Real.cosh_abs, abs_mul, abs_div, abs_of_nonneg k0, abs_of_pos hm.1, Real.cosh_eq]
        linarith [Real.exp_le_exp.2 (show -(kap m * (|x| / m)) ≤ kap m * (|x| / m) by linarith)]
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc _ ≤ Real.exp (kap m * (|x| / m)) * ((δ / 2) ^ (-(3 / 2) : ℝ) * Real.exp (-(3 / 2 * |x / m|))) := mul_le_mul q p (norm_nonneg _) (Real.exp_pos _).le
        _ = (δ / 2) ^ (-(3 / 2) : ℝ) * Real.exp (-((3 / 2 - kap m) * (|x| / m))) := by
            rw [abs_div, abs_of_pos hm.1, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by
            rw [rate_div hm.1 hm.2.le]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
            rw [le_div_iff₀ (by linarith)]
            nlinarith [abs_nonneg x]
    · have ne : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c => by rw [ae_iff]; simp
      filter_upwards [ne τ, ne (-τ)] with x h1 h2
      have h3 : |x| ≠ τ := fun h => by
        rcases abs_cases x with k | k
        · exact h1 (by linarith [k.1])
        · exact h2 (by linarith [k.1])
      have e : ∀ m : ℝ, (cM m (x / m) : ℂ) * ((Real.cosh (x / m) : ℂ) - b (τ / m)) ^ ((-(3 / 2) : ℝ) : ℂ) = (cM m (|x| / m) : ℂ) * ((Real.cosh (|x| / m) : ℂ) - b (τ / m)) ^ ((-(3 / 2) : ℝ) : ℂ) := fun m => by
        rcases abs_cases x with k | k
        · rw [k.1]
        · rw [k.1, neg_div, Real.cosh_neg]
          have : cM m (-(x / m)) = cM m (x / m) := by unfold cM; simp only [mul_neg, Real.cosh_neg, Real.cos_neg]
          rw [this]
      simp only [e, hG]
      rcases lt_or_gt_of_ne h3 with h | h
      · rw [ite_eq_right (not_lt.2 h.le), ofReal_zero]; exact pt_in hA hb (abs_nonneg x) h
      · rw [ite_eq_left h]; exact pt_out t0 hb h
  have v : ∫ x : ℝ, ((G |x| : ℝ) : ℂ) = ((6 * √2 * Real.exp (-(τ / 3)) : ℝ) : ℂ) := by
    have i : ∫ x in Ioi (0 : ℝ), G x = ∫ x in Ioi τ, √2 * Real.exp (-(1 / 3) * x) := by
      have e : G = (Ioi τ).indicator fun x => √2 * Real.exp (-(1 / 3) * x) := by
        funext x
        simp only [hG, indicator, mem_Ioi]
        rw [show -(x / 3) = -(1 / 3) * x by ring]
      rw [e, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right t0.le]
    rw [integral_complex_ofReal, integral_comp_abs (f := G), i, integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    congr 1
    rw [show -(1 / 3) * τ = -(τ / 3) by ring]; ring
  rw [v] at T
  have cc : C3 * (2 * √2) = 1 / (8 * Real.pi ^ 2) := by unfold C3; field_simp; norm_num
  have F := T.const_mul (C3 : ℂ)
  have w : (C3 : ℂ) * ((6 * √2 * Real.exp (-(τ / 3)) : ℝ) : ℂ) = ((3 / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1; linear_combination 3 * Real.exp (-(τ / 3)) * cc
  rw [w] at F
  refine F.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm : 0 < m := hm
  have s := Measure.integral_comp_div (fun t : ℝ => (cM m t : ℂ) * ((Real.cosh t : ℂ) - b (τ / m)) ^ ((-(3 / 2) : ℝ) : ℂ)) m
  rw [s, abs_of_pos hm]
  unfold FM Ia
  rw [Complex.real_smul]; ring

end

/-- The value of `X·Y` in the coordinates of the observer. -/
lemma time_form2 {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (V Z : Fin 5 → ℂ) (s : ℝ) : formC .dS (mv (time Λ s) Z) (bar V) = formC .dS (mv (boost s) (mv Λ⁻¹ Z)) (bar (mv Λ⁻¹ V)) := by
  obtain ⟨m, a, b⟩ := inv_isom l
  have e : Λ⁻¹ * time Λ s = boost s * Λ⁻¹ := by unfold time; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b, Matrix.one_mul]
  have c : bar (mv Λ⁻¹ V) = mv Λ⁻¹ (bar V) := by
    funext i; simp [bar, mv, Matrix.mulVec, dotProduct, map_sum]
  rw [c, ← mv_mul, ← e, mv_mul, iso_formC m]

lemma corr_std {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) {τ : ℝ} (t0 : 0 < τ) :
    Tendsto (fun m : ℝ => (m : ℂ) * FM m (formC .dS (mv (boost (τ / m)) Z) (bar V))) (𝓝[>] 0) (𝓝 ((3 / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ)) :=
  FM_ou (b := fun s => formC .dS (mv (boost s) Z) (bar V)) t0 (late_slit hV hZ) (boost_late V Z)

/-- **The slow relaxation**: the two-point function along the observer at times of the order `1/M²`. -/
theorem corr_ou (r : ℝ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) {τ : ℝ} (t0 : 0 ≤ τ) :
    Tendsto (fun m : ℝ => (m : ℂ) * (r * FM m (formC .dS (mv (time Λ (τ / m)) Z) (bar V)))) (𝓝[>] 0) (𝓝 ((3 * r / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ)) := by
  obtain ⟨m', a, b⟩ := inv_isom l
  have tV := iso_tube m' hV
  have tZ := iso_tube m' hZ
  have key : Tendsto (fun m : ℝ => (m : ℂ) * FM m (formC .dS (mv (time Λ (τ / m)) Z) (bar V))) (𝓝[>] 0) (𝓝 ((3 / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ)) := by
    rcases t0.eq_or_lt with t0 | t0
    · subst t0
      have z : ∀ m : ℝ, time Λ (0 / m) = 1 := fun m => by rw [zero_div]; exact time_zero l
      have o : mv 1 Z = Z := by unfold mv; simp
      simp only [z, o]
      have pc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
      have m0 : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [ofReal_zero] at this
      have T := (m0.mul (FM_zero (form_cut hV hZ))).add_const (3 / (8 * (Real.pi : ℂ) ^ 2))
      rw [zero_mul, zero_add] at T
      have v : ((3 / (8 * Real.pi ^ 2) * Real.exp (-(0 / 3)) : ℝ) : ℂ) = 3 / (8 * (Real.pi : ℂ) ^ 2) := by rw [zero_div, neg_zero, Real.exp_zero, mul_one]; push_cast; rfl
      rw [v]
      refine T.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with m hm
      have mc : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt (mem_Ioi.1 hm))
      have e : (m : ℂ) * (3 / (8 * (Real.pi : ℂ) ^ 2 * m)) = 3 / (8 * (Real.pi : ℂ) ^ 2) := by field_simp
      rw [mul_sub, e, sub_add_cancel]; rfl
    · simp only [time_form2 l]
      exact corr_std tV tZ t0
  have T := key.const_mul (r : ℂ)
  have v : (r : ℂ) * ((3 / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ) = ((3 * r / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ) := by rw [← ofReal_mul]; congr 1; ring
  rw [v] at T
  exact T.congr fun m => by ring

/-- The change of the field at these times. -/
theorem spread_ou (r : ℝ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V : Fin 5 → ℂ} (hV : Tube .dS V) {τ : ℝ} (t0 : 0 ≤ τ) :
    Tendsto (fun m : ℝ => m * (2 * r * (FM m (formC .dS V (bar V)) - FM m (formC .dS (mv (time Λ (τ / m)) V) (bar V))).re)) (𝓝[>] 0) (𝓝 (3 * r / (4 * Real.pi ^ 2) * (1 - Real.exp (-(τ / 3))))) := by
  have a := corr_ou r l hV hV le_rfl
  have z : ∀ m : ℝ, time Λ (0 / m) = 1 := fun m => by rw [zero_div]; exact time_zero l
  have o : mv 1 V = V := by unfold mv; simp
  simp only [z, o] at a
  have b := corr_ou r l hV hV t0
  have T := ((Complex.continuous_re.tendsto _).comp (a.sub b)).const_mul 2
  rw [Complex.sub_re, ofReal_re, ofReal_re, zero_div, neg_zero, Real.exp_zero] at T
  refine (T.congr fun m => ?_).trans_eq (congrArg 𝓝 (by ring))
  simp only [Function.comp]
  rw [← mul_sub, ← mul_sub, ← mul_assoc, ← ofReal_mul, re_ofReal_mul]; ring

end RealTime.DsM.Th
