import RealTime.WickNice
import DSTriviality.BridgeCurved

/-!
# Newman's inequalities for the lattice fields

`lat_ising`, `lat_phi`: in the states of the critical models finite sums of the field with nonnegative weights satisfy Newman's inequalities.  `lat_nice`: the same for infinite sums with summable weights.
-/

open Filter Topology MeasureTheory FlatTriviality Finset
open scoped NNReal ENNReal

namespace RealTime.Wick

/-- Newman's inequalities for finite sums, the symmetry `φ → -φ`, and a bound for the variances. -/
structure Lat (μ : ProbabilityMeasure (Site → ℝ)) : Prop where
  exp : ∀ (V : Finset Site) (w : Site → ℝ), (∀ x, 0 ≤ w x) → Integrable (fun φ : Site → ℝ => Real.exp (∑ x ∈ V, w x * φ x)) (μ : Measure (Site → ℝ)) ∧
    ∫ φ, Real.exp (∑ x ∈ V, w x * φ x) ∂(μ : Measure (Site → ℝ)) ≤ Real.exp ((∫ φ, (∑ x ∈ V, w x * φ x) ^ 2 ∂(μ : Measure (Site → ℝ))) / 2)
  four : ∀ (V : Finset Site) (w : Site → ℝ), (∀ x, 0 ≤ w x) → ∫ φ, (∑ x ∈ V, w x * φ x) ^ 4 ∂(μ : Measure (Site → ℝ)) ≤ 3 * (∫ φ, (∑ x ∈ V, w x * φ x) ^ 2 ∂(μ : Measure (Site → ℝ))) ^ 2
  sym : (μ : Measure (Site → ℝ)).map Neg.neg = μ
  sq : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ∫ φ, φ x ^ 2 ∂(μ : Measure (Site → ℝ)) ≤ B

lemma lat_phi {l : ℝ} (hl : 0 < l) (b : ℝ) {J : ℝ} (J0 : 0 < J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State (phiSpin l b) J μ) : Lat μ := by
  have s := state_phi hl b J0 h
  have nw := fun V w w0 => DSTriviality.Phi4.state_newman_fin le_rfl s V (w := w) w0
  obtain ⟨_, m, hm, L⟩ := DSTriviality.Phi4.state_lim s le_rfl
  refine ⟨fun V w w0 => ?_, fun V w w0 => ?_, DSTriviality.Phi4.state_sym s, ?_⟩
  · have i := (L (DSTriviality.Phi4.loc_lexp V w)).1
    exact ⟨i, (Real.log_le_iff_le_exp (integral_exp_pos i)).1 (nw V w w0).2⟩
  · have := (nw V w w0).1.trans (nw V w w0).2; linarith
  · refine ⟨DSTriviality.Flat.GJ (DSTriviality.GS.nphi l (2 * b)) J.toNNReal 0, ENNReal.toReal_nonneg, fun x => le_of_eq ?_⟩
    · have := DSTriviality.Flat.phi_sq hl s {x} fun _ => 1
      simpa only [sum_singleton, one_mul, sub_self] using this

open DSTriviality.Current in
lemma lat_ising {J : ℝ} (J0 : 0 < J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State isingSpin J μ) : Lat μ := by
  obtain ⟨μ', s, e⟩ := ising_state (J := J.toNNReal) (μ := μ) (by rw [Real.coe_toNNReal _ J0.le]; exact h)
  have tr : ∀ F : (Site → ℝ) → ℝ, ∫ φ, F φ ∂(μ : Measure (Site → ℝ)) = ∫ σ, F (inc σ) ∂(μ' : Measure Conf) := fun F => by rw [e, inc_emb.measurableEmbedding.integral_map]
  have nw : ∀ (V : Finset Site) (w : Site → ℝ), (∀ x, 0 ≤ w x) → ∃ v : Site → ℝ, Summable v ∧ (∀ x, 0 ≤ v x) ∧ ∀ σ : Conf, ∑ x ∈ V, w x * inc σ x = fld v σ := fun V w w0 => by
    classical
    refine ⟨fun x => if x ∈ V then w x else 0, summable_of_ne_finset_zero (s := V) fun x hx => by simp [hx], fun x => by dsimp only; split_ifs <;> [exact w0 x; exact le_rfl], fun σ => ?_⟩
    unfold fld
    rw [tsum_eq_sum (s := V) fun x hx => by simp [hx]]
    exact sum_congr rfl fun x hx => by simp only [hx, ite_true]; rfl
  refine ⟨fun V w w0 => ?_, fun V w w0 => ?_, ?_, 1, zero_le_one, fun x => ?_⟩
  · obtain ⟨v, vs, v0, ve⟩ := nw V w w0
    have i : Integrable (fun σ => Real.exp (fld v σ)) (μ' : Measure Conf) := cont_int _ (fld_cont vs).rexp _
    refine ⟨?_, ?_⟩
    · rw [e, inc_emb.measurableEmbedding.integrable_map_iff]
      exact i.congr (ae_of_all _ fun σ => by simp only [Function.comp, ve])
    · rw [tr, tr]
      simp only [ve]
      exact (Real.log_le_iff_le_exp (integral_exp_pos i)).1 (state_newman le_rfl s vs v0).2
  · obtain ⟨v, vs, v0, ve⟩ := nw V w w0
    rw [tr, tr]
    simp only [ve]
    have := (state_newman le_rfl s vs v0).1.trans (state_newman le_rfl s vs v0).2; linarith
  · rw [e, Measure.map_map measurable_neg inc_emb.continuous.measurable]
    conv_rhs => rw [← state_sym s]
    rw [Measure.map_map inc_emb.continuous.measurable flipC_cont.measurable]
    congr 1
  · rw [tr]
    have b : ∀ σ : Conf, inc σ x ^ 2 ≤ 1 := fun σ => by
      have := (σ x).2; change (σ x : ℝ) ^ 2 ≤ 1; nlinarith [this.1, this.2]
    calc _ ≤ ∫ _, (1 : ℝ) ∂(μ' : Measure Conf) := integral_mono (cont_int _ ((((continuous_apply x).comp inc_emb.continuous)).pow 2) _) (integrable_const _) b
      _ = 1 := by simp

section sums

lemma cont_lin (V : Finset Site) (w : Site → ℝ) : Continuous fun φ : Site → ℝ => ∑ x ∈ V, w x * φ x := by fun_prop
lemma cont_abs (V : Finset Site) (w : Site → ℝ) : Continuous fun φ : Site → ℝ => ∑ x ∈ V, w x * |φ x| := by fun_prop

variable {μ : ProbabilityMeasure (Site → ℝ)} (h : Lat μ)
include h

lemma Lat.neg (F : (Site → ℝ) → ℝ) : ∫ φ, F (-φ) ∂(μ : Measure (Site → ℝ)) = ∫ φ, F φ ∂(μ : Measure (Site → ℝ)) := by
  conv_rhs => rw [← h.sym]
  exact ((MeasurableEquiv.neg (Site → ℝ)).measurableEmbedding.integral_map F).symm

/-- Finite sums are nice. -/
lemma Lat.fin (V : Finset Site) {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x) : Nice (μ : Measure (Site → ℝ)) fun φ => ∑ x ∈ V, w x * φ x := by
  have P : ∀ c : ℝ, 0 ≤ c → Integrable (fun φ : Site → ℝ => Real.exp (c * ∑ x ∈ V, w x * φ x)) (μ : Measure (Site → ℝ)) ∧
      ∫ φ, Real.exp (c * ∑ x ∈ V, w x * φ x) ∂(μ : Measure (Site → ℝ)) ≤ Real.exp (c ^ 2 * (∫ φ, (∑ x ∈ V, w x * φ x) ^ 2 ∂(μ : Measure (Site → ℝ))) / 2) := fun c c0 => by
    have := h.exp V (fun x => c * w x) fun x => mul_nonneg c0 (w0 x)
    simpa only [mul_assoc, ← mul_sum, mul_pow, integral_const_mul] using this
  refine ⟨(cont_lin V w).aestronglyMeasurable, fun c => ?_, h.four V w w0⟩
  rcases le_total 0 c with c0 | c0
  · exact P c c0
  · obtain ⟨i, b⟩ := P (-c) (neg_nonneg.2 c0)
    have e : ∀ φ : Site → ℝ, Real.exp (c * ∑ x ∈ V, w x * φ x) = (fun φ : Site → ℝ => Real.exp (-c * ∑ x ∈ V, w x * φ x)) (-φ) := fun φ => by
      simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, neg_mul, neg_neg]
    constructor
    · rw [← h.sym] at i
      refine (((MeasurableEquiv.neg (Site → ℝ)).measurableEmbedding.integrable_map_iff).1 i).congr (ae_of_all _ fun φ => (e φ).symm)
    · simp only [e]
      rw [h.neg fun φ : Site → ℝ => Real.exp (-c * ∑ x ∈ V, w x * φ x), ← neg_sq c]
      exact b

/-- Exponential moments of `∑ w |φ|`. -/
lemma Lat.top {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x) (ws : Summable w) (c : ℝ) (c0 : 0 ≤ c) :
    ∫⁻ φ, ⨆ N, ENNReal.ofReal (Real.exp (c * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|)) ∂(μ : Measure (Site → ℝ)) < ⊤ := by
  obtain ⟨B, B0, hB⟩ := h.sq
  have SG : DSTriviality.Phi4.SubG B (μ : Measure (Site → ℝ)) := fun x c => by
    have := (h.fin {x} (w := fun _ => 1) fun _ => zero_le_one).exp c
    simp only [sum_singleton, one_mul] at this
    exact ⟨this.1, this.2.trans (Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg c); linarith))⟩
  have mono : Monotone fun (N : ℕ) (φ : Site → ℝ) => ENNReal.ofReal (Real.exp (c * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|)) := fun N M hNM φ =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (DSTriviality.Current.zb_mono hNM) fun x _ _ => mul_nonneg (w0 x) (abs_nonneg _)) c0))
  have e := lintegral_iSup (μ := (μ : Measure (Site → ℝ))) (fun N => (((cont_abs (DSTriviality.Current.zb N) w).const_mul c).rexp.measurable.ennreal_ofReal)) mono
  rw [e]
  refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := 2 * Real.exp ((c * ∑' x, w x) ^ 2 * B / 2)))
  have b := DSTriviality.Phi4.sub_fin SG B0 (DSTriviality.Current.zb N) (w := fun x => c * w x) (fun x => mul_nonneg c0 (w0 x)) (W := c * ∑' x, w x)
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ws.sum_le_tsum _ fun x _ => w0 x) c0)
  simp only [mul_assoc, ← mul_sum] at b
  rw [← ofReal_integral_eq_lintegral_ofReal b.1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (b.2.trans_eq ?_)
  ring_nf

/-- Infinite sums with summable weights converge almost surely. -/
lemma Lat.summable {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x) (ws : Summable w) : ∀ᵐ φ ∂(μ : Measure (Site → ℝ)), Summable fun x => w x * |φ x| := by
  have m : Measurable fun φ : Site → ℝ => ⨆ N, ENNReal.ofReal (Real.exp (1 * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|)) :=
    Measurable.iSup fun N => (((cont_abs (DSTriviality.Current.zb N) w).const_mul 1).rexp.measurable.ennreal_ofReal)
  filter_upwards [ae_lt_top m (h.top w0 ws 1 zero_le_one).ne] with φ hφ
  have n0 : ∀ x, 0 ≤ w x * |φ x| := fun x => mul_nonneg (w0 x) (abs_nonneg _)
  refine summable_of_sum_le (c := (⨆ N, ENNReal.ofReal (Real.exp (1 * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|))).toReal) n0 fun u => ?_
  obtain ⟨N, hN⟩ := (DSTriviality.Current.zb_top.eventually_ge_atTop u).exists
  have a : Real.exp (∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|) ≤ (⨆ N, ENNReal.ofReal (Real.exp (1 * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|))).toReal := by
    have := ENNReal.toReal_mono hφ.ne (le_iSup (fun N => ENNReal.ofReal (Real.exp (1 * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|))) N)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le, one_mul] at this
  refine (sum_le_sum_of_subset_of_nonneg hN fun x _ _ => n0 x).trans (le_trans ?_ a)
  linarith [Real.add_one_le_exp (∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|)]

/-- The sum `∑ w |φ|` has all exponential moments, and bounds the partial sums. -/
lemma Lat.dom {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x) (ws : Summable w) : ∃ Z : (Site → ℝ) → ℝ, (∀ c : ℝ, 0 ≤ c → Integrable (fun φ => Real.exp (c * Z φ)) (μ : Measure (Site → ℝ))) ∧
    ∀ᵐ φ ∂(μ : Measure (Site → ℝ)), (∀ N, |∑ x ∈ DSTriviality.Current.zb N, w x * φ x| ≤ Z φ) ∧ Tendsto (fun N => ∑ x ∈ DSTriviality.Current.zb N, w x * φ x) atTop (𝓝 (∑' x, w x * φ x)) := by
  have zt := DSTriviality.Current.zb_top
  have sm := h.summable w0 ws
  have Zm : AEStronglyMeasurable (fun φ : Site → ℝ => ∑' x, w x * |φ x|) (μ : Measure (Site → ℝ)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (cont_abs (DSTriviality.Current.zb N) w).aestronglyMeasurable) (sm.mono fun φ s => s.hasSum.comp zt)
  refine ⟨fun φ => ∑' x, w x * |φ x|, fun c c0 => ?_, sm.mono fun φ s => ⟨fun N => (abs_sum_le_sum_abs _ _).trans ?_, ?_⟩⟩
  · refine ⟨Real.continuous_exp.comp_aestronglyMeasurable (Zm.const_mul c), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine (lintegral_mono_ae (sm.mono fun φ s => ?_)).trans_lt (h.top w0 ws c c0)
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((s.hasSum.comp zt).const_mul c))) (Eventually.of_forall fun N => ?_)
    exact le_iSup (fun N => ENNReal.ofReal (Real.exp (c * ∑ x ∈ DSTriviality.Current.zb N, w x * |φ x|))) N
  · simp only [abs_mul, abs_of_nonneg (w0 _)]
    exact s.sum_le_tsum _ fun x _ => mul_nonneg (w0 x) (abs_nonneg _)
  · refine (Summable.of_norm ?_).hasSum.comp zt
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 _)] using s

/-- **Infinite sums with summable weights are nice.** -/
theorem Lat.nice {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x) (ws : Summable w) : Nice (μ : Measure (Site → ℝ)) fun φ => ∑' x, w x * φ x := by
  obtain ⟨Z, Ze, YZ⟩ := h.dom w0 ws
  set Y : ℕ → (Site → ℝ) → ℝ := fun N φ => ∑ x ∈ DSTriviality.Current.zb N, w x * φ x with hY
  have Yc : ∀ N, Continuous (Y N) := fun N => cont_lin _ w
  have Ym : AEStronglyMeasurable (fun φ : Site → ℝ => ∑' x, w x * φ x) (μ : Measure (Site → ℝ)) := aestronglyMeasurable_of_tendsto_ae atTop (f := Y) (fun N => (Yc N).aestronglyMeasurable) (YZ.mono fun φ s => s.2)
  have lp : ∀ k : ℕ, Tendsto (fun N => ∫ φ, Y N φ ^ k ∂(μ : Measure (Site → ℝ))) atTop (𝓝 (∫ φ, (∑' x, w x * φ x) ^ k ∂(μ : Measure (Site → ℝ)))) := fun k => by
    refine tendsto_integral_of_dominated_convergence (fun φ => k.factorial * Real.exp (1 * Z φ)) (fun N => ((Yc N).pow k).aestronglyMeasurable) ((Ze 1 zero_le_one).const_mul _) (fun N => YZ.mono fun φ s => ?_) (YZ.mono fun φ s => s.2.pow k)
    have Z0 : 0 ≤ Z φ := (abs_nonneg _).trans (s.1 0)
    have a := Real.pow_div_factorial_le_exp (Z φ) Z0 k
    rw [div_le_iff₀ (by positivity), mul_comm] at a
    rw [Real.norm_eq_abs, abs_pow, one_mul]
    exact (pow_le_pow_left₀ (abs_nonneg _) (s.1 N) k).trans a
  have Nf := fun N => h.fin (DSTriviality.Current.zb N) w0
  refine ⟨Ym, fun c => ?_, ?_⟩
  · have dom : ∀ φ : Site → ℝ, ∀ y : ℝ, |y| ≤ Z φ → ‖Real.exp (c * y)‖ ≤ Real.exp (|c| * Z φ) := fun φ y hy => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have le : Tendsto (fun N => ∫ φ, Real.exp (c * Y N φ) ∂(μ : Measure (Site → ℝ))) atTop (𝓝 (∫ φ, Real.exp (c * ∑' x, w x * φ x) ∂(μ : Measure (Site → ℝ)))) :=
      tendsto_integral_of_dominated_convergence (fun φ => Real.exp (|c| * Z φ)) (fun N => ((Yc N).const_mul c).rexp.aestronglyMeasurable) (Ze _ (abs_nonneg c)) (fun N => YZ.mono fun φ s => dom φ _ (s.1 N))
        (YZ.mono fun φ s => (Real.continuous_exp.tendsto _).comp (s.2.const_mul c))
    refine ⟨(Ze _ (abs_nonneg c)).mono' (Real.continuous_exp.comp_aestronglyMeasurable (Ym.const_mul c)) (YZ.mono fun φ s => dom φ _ (le_of_tendsto s.2.abs (Eventually.of_forall s.1))), ?_⟩
    exact le_of_tendsto_of_tendsto' le ((Real.continuous_exp.tendsto _).comp (((lp 2).const_mul (c ^ 2)).div_const 2)) fun N => ((Nf N).exp c).2
  · exact le_of_tendsto_of_tendsto' (lp 4) (((lp 2).pow 2).const_mul 3) fun N => (Nf N).four

end sums

end RealTime.Wick
