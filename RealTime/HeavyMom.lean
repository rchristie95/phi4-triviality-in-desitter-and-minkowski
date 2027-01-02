import RealTime.MassPLaw
/-!
# Moments for bare masses above the conformal one

`mom_conv`: weak convergence and bounded second moments of `F` give the convergence of the mean of `F`.
`exp_mom`: the exponential moments of the averages for `t ≤ 0`, bounded by the second moment of the average over the sphere.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Heavy
open Rg RealTime.Mass
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

lemma clip_le (R y : ℝ) (R0 : 0 < R) : |y - max (-R) (min R y)| ≤ y ^ 2 / R := by
  rw [le_div_iff₀ R0]
  rcases le_total y R with h | h
  · rw [min_eq_right h]
    rcases le_total (-R) y with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero, zero_mul]; positivity
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg (y + R)]
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (y - R)]

lemma clip_bd (R y : ℝ) (R0 : 0 < R) : ‖max (-R) (min R y)‖ ≤ R := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Convergence of means from weak convergence and bounded second moments. -/
theorem mom_conv {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ν : ℕ → ProbabilityMeasure E} {ν₀ : ProbabilityMeasure E} (W : Tendsto ν atTop (𝓝 ν₀)) {F : E → ℝ} (cF : Continuous F) {C : ℝ}
    (H : ∀ᶠ n in atTop, Integrable (fun x => F x ^ 2) (ν n : Measure E) ∧ ∫ x, F x ^ 2 ∂(ν n : Measure E) ≤ C) :
    Tendsto (fun n => ∫ x, F x ∂(ν n : Measure E)) atTop (𝓝 (∫ x, F x ∂(ν₀ : Measure E))) := by
  have C0 : 0 ≤ C := by obtain ⟨n, h⟩ := H.exists; exact (integral_nonneg fun x => sq_nonneg _).trans h.2
  have sq0 : ∀ x, 0 ≤ F x ^ 2 := fun x => sq_nonneg _
  have L : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(ν₀ : Measure E) ≤ ENNReal.ofReal C := by
    have op : ∀ G : Set E, IsOpen G → (ν₀ : Measure E) G ≤ atTop.liminf fun n => (ν n : Measure E) G := fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto W hG
    have k := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (f := fun x => F x ^ 2) (cF.pow 2) (fun x => sq0 x) op
    refine k.trans (liminf_le_of_frequently_le' (Eventually.frequently (H.mono fun n h => ?_)))
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ sq0)]
    exact ENNReal.ofReal_le_ofReal h.2
  have i0 : Integrable (fun x => F x ^ 2) (ν₀ : Measure E) :=
    ⟨(cF.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ sq0)).2 (L.trans_lt ENNReal.ofReal_lt_top)⟩
  have h0 : ∫ x, F x ^ 2 ∂(ν₀ : Measure E) ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ sq0)] at L
    exact (ENNReal.ofReal_le_ofReal_iff C0).1 L
  -- the clipped function
  have clip : ∀ (R : ℝ), 0 < R → ∀ μ : ProbabilityMeasure E, Integrable (fun x => F x ^ 2) (μ : Measure E) → ∫ x, F x ^ 2 ∂(μ : Measure E) ≤ C →
      |∫ x, F x ∂(μ : Measure E) - ∫ x, max (-R) (min R (F x)) ∂(μ : Measure E)| ≤ C / R := fun R R0 μ i h => by
    have iF : Integrable F (μ : Measure E) := ((memLp_two_iff_integrable_sq cF.aestronglyMeasurable).2 i).integrable (by norm_num)
    have iG : Integrable (fun x => max (-R) (min R (F x))) (μ : Measure E) := Integrable.of_bound (by fun_prop) R (ae_of_all _ fun x => clip_bd R _ R0)
    rw [← integral_sub iF iG]
    refine abs_integral_le_integral_abs.trans ((integral_mono (iF.sub iG).abs (i.div_const R) fun x => clip_le R (F x) R0).trans ?_)
    rw [integral_div]; exact div_le_div_of_nonneg_right h R0.le
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  set R := 3 * (C + 1) / ε with hR
  have R0 : 0 < R := by positivity
  have small : C / R < ε / 3 := by rw [hR, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let G : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-R) (min R (F x))) (by fun_prop) R fun x => clip_bd R _ R0
  have g := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 W G
  filter_upwards [H, Metric.tendsto_nhds.1 g (ε / 3) (by positivity)] with n hn k
  have a := clip R R0 (ν n) hn.1 hn.2
  have b := clip R R0 ν₀ i0 h0
  rw [Real.dist_eq] at k ⊢
  change |∫ x, max (-R) (min R (F x)) ∂(ν n : Measure E) - ∫ x, max (-R) (min R (F x)) ∂(ν₀ : Measure E)| < ε / 3 at k
  rw [abs_lt] at k ⊢; rw [abs_le] at a b
  constructor <;> linarith [a.1, a.2, b.1, b.2, k.1, k.2]

section
variable {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)}

/-- The exponential moments of finite sums with weights of any sign, `t ≤ 0`. -/
lemma exp_fin (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) {C : ℝ} (C0 : 0 ≤ C) {v : Z4 → ℝ} (hv : ∀ x, |v x| ≤ C * bxS_w a x) (N : ℕ) :
    Integrable (fun φ => Real.exp (lin (zb N) v φ)) (σ : Measure (Site → ℝ)) ∧ ∫ φ, Real.exp (lin (zb N) v φ) ∂(σ : Measure (Site → ℝ)) ≤ Real.exp (2 * C ^ 2 * (bx_latSys a σ).S) := by
  have hl4 : 0 < l / 4 := by positivity
  have g := good_phi hl4 b
  obtain ⟨M, hM⟩ := g.bdd (1 : ℝ).toNNReal
  have H : Below (1 : ℝ).toNNReal (siteK 1 a (2 - t)) fun _ => True := le_site 1 a (2 - t) zero_le_one (by linarith)
  have hs : IsLim g.nice.law (siteK 1 a (2 - t)) (fun _ => True) σ := lim_of_heavy g hσ
  have w0 := fun x => bxS_w_nn a0 x
  obtain ⟨μ₀, hμ₀⟩ := ex_st hl hb a 0
  have up := fun x y => (c2_up hl t0 hσ hμ₀ x y).1
  obtain ⟨_, _, L⟩ := Small.c2_neg hl4 t0 hσ
  have S0 : 0 ≤ (bx_latSys a σ).S := integral_nonneg fun _ => sq_nonneg _
  have cS : c2s a σ N ≤ (bx_latSys a σ).S := by
    refine Monotone.ge_of_tendsto (fun A B h => ?_) (c2s_neg hl a0 a1 t0 hσ) N
    have s : zb A ⊆ zb B := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans h)
    have p : ∀ x y, 0 ≤ bxS_w a x * bxS_w a y * Small.c2 σ x y := fun x y => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (up x y)
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg s fun y _ _ => p x y).trans (Finset.sum_le_sum_of_subset_of_nonneg s fun x _ _ => Finset.sum_nonneg fun y _ => p x y)
  have ie : ∀ u : Z4 → ℝ, Integrable (fun φ => Real.exp (lin (zb N) u φ)) (σ : Measure (Site → ℝ)) := fun u => by
    obtain ⟨V, hV, c⟩ := hs
    exact (lim_loc g.nice H hM hV c (Phi4.loc_lexp (zb N) u)).1
  have one : ∀ u : Z4 → ℝ, (∀ x, 0 ≤ u x) → (∀ x, u x ≤ C * bxS_w a x) → ∫ φ, Real.exp (lin (zb N) (fun x => 2 * u x) φ) ∂(σ : Measure (Site → ℝ)) ≤ Real.exp (2 * C ^ 2 * (bx_latSys a σ).S) := fun u u0 hu => by
    have q : ∫ φ, lin (zb N) (fun x => 2 * u x) φ ^ 2 ∂(σ : Measure (Site → ℝ)) ≤ 4 * C ^ 2 * (bx_latSys a σ).S := by
      have e : ∀ φ : Site → ℝ, lin (zb N) (fun x => 2 * u x) φ ^ 2 = ∑ x ∈ zb N, ∑ y ∈ zb N, (2 * u x) * (2 * u y) * (φ x * φ y) := fun φ => by
        unfold lin
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      simp only [e]
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (L x y).1.const_mul _]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left cS (by positivity))
      unfold c2s
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => (L x y).1.const_mul _, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [integral_const_mul]
      have p := mul_le_mul (hu x) (hu y) (u0 y) ((u0 x).trans (hu x))
      have k := up x y
      have p' := mul_le_mul_of_nonneg_right p k
      change 2 * u x * (2 * u y) * Small.c2 σ x y ≤ _
      calc _ = 4 * (u x * u y * Small.c2 σ x y) := by ring
        _ ≤ 4 * (C * bxS_w a x * (C * bxS_w a y) * Small.c2 σ x y) := by linarith
        _ = _ := by ring
    have hμ' : ∃ μ : ProbabilityMeasure Phi4.Cfg, IsLim g.nice.law (fl (1 : ℝ).toNNReal) (fun _ => True) μ := by
      obtain ⟨μ, φ, hφ, h⟩ := exists_lim g.nice (below_fl (1 : ℝ).toNNReal) hM (V := zb) fun _ _ _ => trivial
      exact ⟨μ, fun i => zb (φ i), exh_cube hφ.tendsto_atTop, h⟩
    obtain ⟨μ, hμ⟩ := hμ'
    have c := (cmp g.nice H hM hs hμ (s := zb N) (fun _ _ => trivial) (w := fun x => 2 * u x) (fun x => by have := u0 x; positivity)).2.2.2
    have c : Real.log (∫ φ, Real.exp (lin (zb N) (fun x => 2 * u x) φ) ∂(σ : Measure (Site → ℝ))) ≤ (∫ φ, lin (zb N) (fun x => 2 * u x) φ ^ 2 ∂(σ : Measure (Site → ℝ))) / 2 := c
    rw [← Real.log_le_iff_le_exp (integral_exp_pos (ie _))]
    linarith
  refine ⟨ie v, ?_⟩
  set p : Z4 → ℝ := fun x => max (v x) 0 with hp
  set m : Z4 → ℝ := fun x => max (-v x) 0 with hm
  have Cw : ∀ x, 0 ≤ C * bxS_w a x := fun x => mul_nonneg C0 (w0 x)
  have b1 := one p (fun x => le_max_right _ _) fun x => max_le ((le_abs_self _).trans (hv x)) (Cw x)
  have b2 := one m (fun x => le_max_right _ _) fun x => max_le ((neg_le_abs _).trans (hv x)) (Cw x)
  have sy : ∫ φ, Real.exp (lin (zb N) (fun x => -(2 * m x)) φ) ∂(σ : Measure (Site → ℝ)) = ∫ φ, Real.exp (lin (zb N) (fun x => 2 * m x) φ) ∂(σ : Measure (Site → ℝ)) := by
    have k := lim_sym g.nice.law hs
    conv_rhs => rw [← k]
    have cc : Continuous fun φ : Phi4.Cfg => Real.exp (lin (zb N) (fun x => 2 * m x) φ) := (Phi4.loc_lexp (zb N) fun x => 2 * m x).1
    rw [integral_map measurable_neg.aemeasurable cc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    unfold lin; simp
  have pt : ∀ φ : Site → ℝ, Real.exp (lin (zb N) v φ) ≤ (Real.exp (lin (zb N) (fun x => 2 * p x) φ) + Real.exp (lin (zb N) (fun x => -(2 * m x)) φ)) / 2 := fun φ => by
    have e : lin (zb N) v φ = lin (zb N) (fun x => 2 * p x) φ / 2 + lin (zb N) (fun x => -(2 * m x)) φ / 2 := by
      unfold lin
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : v x = p x - m x := by
        simp only [hp, hm]
        rcases le_total 0 (v x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [this]; ring
    rw [e, Real.exp_add]
    have e2 : ∀ y : ℝ, Real.exp y = Real.exp (y / 2) ^ 2 := fun y => by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e2 (lin (zb N) (fun x => 2 * p x) φ), e2 (lin (zb N) (fun x => -(2 * m x)) φ)]
    nlinarith [sq_nonneg (Real.exp (lin (zb N) (fun x => 2 * p x) φ / 2) - Real.exp (lin (zb N) (fun x => -(2 * m x)) φ / 2))]
  refine (integral_mono (ie v) (((ie _).add (ie _)).div_const 2) pt).trans ?_
  have i2 : ∫ φ, (Real.exp (lin (zb N) (fun x => 2 * p x) φ) + Real.exp (lin (zb N) (fun x => -(2 * m x)) φ)) / 2 ∂(σ : Measure (Site → ℝ)) =
      (∫ φ, Real.exp (lin (zb N) (fun x => 2 * p x) φ) ∂(σ : Measure (Site → ℝ)) + ∫ φ, Real.exp (lin (zb N) (fun x => -(2 * m x)) φ) ∂(σ : Measure (Site → ℝ))) / 2 := by
    rw [integral_div, integral_add (ie _) (ie _)]
  refine i2.le.trans ?_
  rw [sy]; linarith

/-- **The exponential moments of the averages**, `t ≤ 0`. -/
theorem exp_mom (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) (h : C(S4, ℝ)) :
    Integrable (fun φ => Real.exp (a ^ 3 * sphField a h φ)) (σ : Measure (Site → ℝ)) ∧ ∫ φ, Real.exp (a ^ 3 * sphField a h φ) ∂(σ : Measure (Site → ℝ)) ≤ Real.exp (2 * ‖h‖ ^ 2 * (bx_latSys a σ).S) := by
  have hl4 : 0 < l / 4 := by positivity
  have B := (heavy_l2 (good_phi hl4 b) le_site zero_le_one a0 a1 (by linarith : 2 ≤ 2 - t) hσ 1 h).2
  set v : Z4 → ℝ := fun x => bxS_w a x * h (stereo fun i => a * x i) with hv
  have F := fun N => exp_fin hl hb a0 a1 t0 hσ (norm_nonneg h) (v := v) (fun x => by
    rw [hv]; dsimp only
    rw [abs_mul, abs_of_nonneg (bxS_w_nn a0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (bxS_w_nn a0 x)) N
  have me : Measurable fun φ : Site → ℝ => a ^ 3 * sphField a h φ := bxS_lat_meas a σ h
  have ae : ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Tendsto (fun N => Real.exp (lin (zb N) v φ)) atTop (𝓝 (Real.exp (a ^ 3 * sphField a h φ))) := by
    filter_upwards [B.sum] with φ s
    refine (Real.continuous_exp.tendsto _).comp ?_
    have k := (s.hasSum.comp (show Tendsto zb atTop atTop from Current.zb_top)).const_mul (a ^ 3)
    refine k.congr fun N => ?_
    simp only [Function.comp, lin, hv, bxS_w]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have L : ∫⁻ φ, ENNReal.ofReal (Real.exp (a ^ 3 * sphField a h φ)) ∂(σ : Measure (Site → ℝ)) ≤ ENNReal.ofReal (Real.exp (2 * ‖h‖ ^ 2 * (bx_latSys a σ).S)) := by
    have e : ∫⁻ φ, ENNReal.ofReal (Real.exp (a ^ 3 * sphField a h φ)) ∂(σ : Measure (Site → ℝ)) = ∫⁻ φ, atTop.liminf (fun N => ENNReal.ofReal (Real.exp (lin (zb N) v φ))) ∂(σ : Measure (Site → ℝ)) :=
      lintegral_congr_ae (ae.mono fun φ k => ((ENNReal.continuous_ofReal.tendsto _).comp k).liminf_eq.symm)
    rw [e]
    refine (lintegral_liminf_le fun N => by unfold lin; fun_prop).trans (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun N => ?_)))
    rw [← ofReal_integral_eq_lintegral_ofReal (F N).1 (ae_of_all _ fun φ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (F N).2
  have p : ∀ φ : Site → ℝ, 0 ≤ Real.exp (a ^ 3 * sphField a h φ) := fun φ => (Real.exp_pos _).le
  have i : Integrable (fun φ => Real.exp (a ^ 3 * sphField a h φ)) (σ : Measure (Site → ℝ)) :=
    ⟨me.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ p)).2 (L.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ p)] at L
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 L
end
end RealTime.Heavy
