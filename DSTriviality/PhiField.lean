import DSTriviality.PhiState

/-!
# Averages of the `φ⁴` field

`Phi J a h φ = a³ √J ∑ Ω(x)³ h(x) φ_x`.  The sum converges absolutely for almost every configuration (`good_ae`), since `∑ Ω³ < ∞`; on the other configurations `Phi` is set
to `0`, so that it is linear in `h` everywhere.  `NN a φ = ∑ Ω³ |φ_x|` has all exponential moments (`NN_exp`), and Newman's inequalities hold for `Phi` (`state_newman`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Phi4

open Current GS
open Spin (Om Om_pos Tm)

/-- The configurations with `∑ Ω³ |φ| < ∞`. -/
def Good (a : ℝ) (σ : Cfg) : Prop := Summable fun x => Om a x ^ 3 * |σ x|

/-- `∑ Ω³ |φ|`. -/
noncomputable def NN (a : ℝ) (σ : Cfg) : ℝ := ∑' x, Om a x ^ 3 * |σ x|

open Classical in
/-- The average of the field against `h`. -/
noncomputable def Phi (J : ℝ≥0) (a : ℝ) (h : Z4 → ℝ) (σ : Cfg) : ℝ := if Good a σ then ∑' x, ww J a h x * σ x else 0

variable {l mu : ℝ} {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} {μ : ProbabilityMeasure Cfg}

lemma nt_nonneg (σ : Cfg) (x : Z4) : 0 ≤ Om a x ^ 3 * |σ x| := by have := Om_pos a x; positivity

lemma NN_nonneg (σ : Cfg) : 0 ≤ NN a σ := tsum_nonneg fun x => nt_nonneg σ x

/-- The sum with values in `[0, ∞]`. -/
noncomputable def NE (a : ℝ) (σ : Cfg) : ℝ≥0∞ := ∑' x, ENNReal.ofReal (Om a x ^ 3 * |σ x|)

lemma NE_meas : Measurable (NE a) := Measurable.tsum fun x => by fun_prop

lemma NN_eq (σ : Cfg) : NN a σ = (NE a σ).toReal := by
  unfold NN NE
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun x => (ENNReal.toReal_ofReal (nt_nonneg σ x)).symm

lemma good_iff (σ : Cfg) : Good a σ ↔ NE a σ ≠ ∞ := by
  constructor
  · intro h; exact h.tsum_ofReal_ne_top
  · intro h
    refine (ENNReal.summable_toReal h).congr fun x => ENNReal.toReal_ofReal (nt_nonneg σ x)

lemma NN_meas : Measurable (NN a) := by
  have : NN a = fun σ => (NE a σ).toReal := funext NN_eq
  rw [this]; exact NE_meas.ennreal_toReal

lemma good_meas : MeasurableSet {σ : Cfg | Good a σ} := by
  have : {σ : Cfg | Good a σ} = NE a ⁻¹' {∞}ᶜ := by ext σ; exact good_iff σ
  rw [this]; exact NE_meas (measurableSet_singleton _).compl

lemma good_neg (σ : Cfg) : Good a (-σ) ↔ Good a σ := by simp [Good]

lemma ww_le (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) (σ : Cfg) (x : Z4) : |ww J a h x * σ x| ≤ a ^ 3 * √J * H * (Om a x ^ 3 * |σ x|) := by
  have := Om_pos a x
  have k : 0 ≤ a ^ 3 * √(J : ℝ) * Om a x ^ 3 := by positivity
  unfold ww
  rw [abs_mul, abs_mul, abs_of_nonneg k]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh x) k) (abs_nonneg (σ x))
  linarith

lemma good_sum (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) {σ : Cfg} (g : Good a σ) : Summable fun x => ww J a h x * σ x :=
  Summable.of_norm_bounded (g.mul_left (a ^ 3 * √J * H)) fun x => ww_le ha hh σ x

/-- Partial sums, set to `0` outside the good set. -/
noncomputable def PN (J : ℝ≥0) (a : ℝ) (h : Z4 → ℝ) (N : ℕ) (σ : Cfg) : ℝ := ∑ x ∈ zb N, ww J a h x * σ x

lemma Phi_lim (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) {σ : Cfg} (g : Good a σ) : Tendsto (fun N => PN J a h N σ) atTop (𝓝 (Phi J a h σ)) := by
  unfold Phi
  rw [ite_eq_left g]
  exact (good_sum ha hh g).hasSum.comp zb_top

lemma Phi_meas (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) : Measurable (Phi J a h) := by
  classical
  refine measurable_of_tendsto_metrizable (f := fun N σ => if Good a σ then PN J a h N σ else 0) (fun N => Measurable.ite good_meas ?_ measurable_const) ?_
  · unfold PN; fun_prop
  · refine tendsto_pi_nhds.2 fun σ => ?_
    by_cases g : Good a σ
    · simp only [g, ite_true]; exact Phi_lim ha hh g
    · simp only [g, ite_false, Phi]; exact tendsto_const_nhds

lemma PN_le (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) {σ : Cfg} (g : Good a σ) (N : ℕ) : |PN J a h N σ| ≤ a ^ 3 * √J * H * NN a σ := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ww_le ha hh σ x).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (g.sum_le_tsum _ fun x _ => nt_nonneg σ x) (by positivity)

lemma Phi_le (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) (σ : Cfg) : |Phi J a h σ| ≤ a ^ 3 * √J * H * NN a σ := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  by_cases g : Good a σ
  · exact le_of_tendsto' (Phi_lim ha hh g).abs fun N => PN_le ha hh g N
  · unfold Phi; rw [ite_eq_right g, abs_zero]; have := NN_nonneg (a := a) σ; positivity

/-- `Phi` is of moderate growth. -/
lemma tm_Phi (ha : 0 < a) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) : Tm (NN a) (Phi J a h) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  refine ⟨Phi_meas ha hh, a ^ 3 * √J * H, 1, by positivity, zero_le_one, fun σ => (Phi_le ha hh σ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  linarith [Real.add_one_le_exp (1 * NN a σ)]

/-- Exponentials of linear combinations. -/
lemma tm_exp2 (ha : 0 < a) {h g : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) (hg : ∀ x, |g x| ≤ H) (p q : ℝ) : Tm (NN a) fun σ => Real.exp (p * Phi J a h σ + q * Phi J a g σ) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  refine Tm.exp (((Phi_meas ha hh).const_mul p).add ((Phi_meas ha hg).const_mul q)) (c := (|p| + |q|) * (a ^ 3 * √J * H)) (by positivity) fun σ => ?_
  have b1 := mul_le_mul_of_nonneg_left (Phi_le (J := J) ha hh σ) (abs_nonneg p)
  have b2 := mul_le_mul_of_nonneg_left (Phi_le (J := J) ha hg σ) (abs_nonneg q)
  rw [← abs_mul] at b1 b2
  linarith [le_abs_self (p * Phi J a h σ), le_abs_self (q * Phi J a g σ)]

lemma Phi_add (ha : 0 < a) {h g : Z4 → ℝ} {H G : ℝ} (hh : ∀ x, |h x| ≤ H) (hg : ∀ x, |g x| ≤ G) (p q : ℝ) (σ : Cfg) :
    Phi J a (fun x => p * h x + q * g x) σ = p * Phi J a h σ + q * Phi J a g σ := by
  by_cases k : Good a σ
  · unfold Phi
    rw [ite_eq_left k, ite_eq_left k, ite_eq_left k, ← tsum_mul_left, ← tsum_mul_left, ← ((good_sum ha hh k).mul_left p).tsum_add ((good_sum ha hg k).mul_left q)]
    exact tsum_congr fun x => by unfold ww; ring
  · unfold Phi; rw [ite_eq_right k, ite_eq_right k, ite_eq_right k]; ring

lemma Phi_flip (h : Z4 → ℝ) (σ : Cfg) : Phi J a h (-σ) = -Phi J a h σ := by
  unfold Phi
  by_cases g : Good a σ
  · rw [ite_eq_left ((good_neg σ).2 g), ite_eq_left g, ← tsum_neg]; exact tsum_congr fun x => by rw [Pi.neg_apply]; ring
  · rw [ite_eq_right (mt (good_neg σ).1 g), ite_eq_right g, neg_zero]

/-! ### Integrability in a state -/

lemma sub_abs {M : ℝ} (h : SubG M (μ : Measure Cfg)) (x : Z4) : ∫⁻ σ, ENNReal.ofReal |σ x| ∂(μ : Measure Cfg) ≤ ENNReal.ofReal (2 * Real.exp (M / 2)) := by
  set F : Cfg → ℝ := fun σ => Real.exp (1 * σ x) + Real.exp (-1 * σ x) with hF
  have I : Integrable F (μ : Measure Cfg) := (h x 1).1.add (h x (-1)).1
  have F0 : ∀ σ, 0 ≤ F σ := fun σ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have b : ∀ σ : Cfg, |σ x| ≤ F σ := fun σ => by
    have := exp_abs_le (σ x)
    simp only [hF, one_mul, neg_one_mul]; linarith [Real.add_one_le_exp |σ x|]
  have e : ∫ σ, F σ ∂(μ : Measure Cfg) ≤ 2 * Real.exp (M / 2) := by
    have b1 := (h x 1).2
    have b2 := (h x (-1)).2
    rw [show (1 : ℝ) ^ 2 * M / 2 = M / 2 by ring] at b1
    rw [show (-1 : ℝ) ^ 2 * M / 2 = M / 2 by ring] at b2
    have e := integral_add (h x 1).1 (h x (-1)).1
    calc ∫ σ, F σ ∂(μ : Measure Cfg) = _ := e
      _ ≤ _ := by linarith
  calc ∫⁻ σ, ENNReal.ofReal |σ x| ∂(μ : Measure Cfg) ≤ ∫⁻ σ, ENNReal.ofReal (F σ) ∂(μ : Measure Cfg) := lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (b σ)
    _ = ENNReal.ofReal (∫ σ, F σ ∂(μ : Measure Cfg)) := (ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ F0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal e

/-- **The sum converges absolutely for almost every configuration.** -/
theorem good_ae (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) : ∀ᵐ σ ∂(μ : Measure Cfg), Good a σ := by
  have S := state_sub hμ ht
  have f : ∫⁻ σ, NE a σ ∂(μ : Measure Cfg) ≠ ∞ := by
    unfold NE
    rw [lintegral_tsum fun x => (by fun_prop : Measurable fun σ : Cfg => ENNReal.ofReal (Om a x ^ 3 * |σ x|)).aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (Om_summable ha h1).tsum_ofReal_ne_top (ENNReal.ofReal_ne_top (r := 2 * Real.exp (MB l mu J t a / 2)))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine _root_.tsum_le_tsum fun x => ?_
    have := Om_pos a x
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ Om a x ^ 3)]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact mul_le_mul_right (sub_abs S x) _
  filter_upwards [ae_lt_top NE_meas f] with σ hσ
  exact (good_iff σ).2 hσ.ne

lemma Phi_ae (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) (h : Z4 → ℝ) : Phi J a h =ᵐ[(μ : Measure Cfg)] fun σ => ∑' x, ww J a h x * σ x := by
  filter_upwards [good_ae ha h1 ht hμ] with σ g
  unfold Phi; rw [ite_eq_left g]

/-- `∑ Ω³ |φ|` has all exponential moments. -/
theorem NN_exp (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) (c : ℝ) : Integrable (fun σ => Real.exp (c * NN a σ)) (μ : Measure Cfg) := by
  have S := state_sub hμ ht
  have M0 : 0 ≤ MB l mu J t a := zero_le_one.trans (MB_pos hμ.choose ht)
  have pos : ∀ c : ℝ, 0 ≤ c → Integrable (fun σ => Real.exp (c * NN a σ)) (μ : Measure Cfg) := fun c c0 => by
    set w : Z4 → ℝ := fun x => c * Om a x ^ 3 with hw
    have w0 : ∀ x, 0 ≤ w x := fun x => by have := Om_pos a x; rw [hw]; positivity
    have ws : Summable w := (Om_summable ha h1).mul_left c
    have b := fun N => sub_fin S M0 (zb N) w0 (ws.sum_le_tsum (zb N) fun x _ => w0 x)
    refine ⟨(NN_meas.const_mul c).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    have lm : ∀ᵐ σ ∂(μ : Measure Cfg), ENNReal.ofReal (Real.exp (c * NN a σ)) = liminf (fun N => ENNReal.ofReal (Real.exp (∑ x ∈ zb N, w x * |σ x|))) atTop := by
      filter_upwards [good_ae ha h1 ht hμ] with σ g
      refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_))).symm
      refine ((g.hasSum.comp zb_top).const_mul c).congr fun N => ?_
      simp only [Function.comp_apply, mul_sum, hw]
      exact sum_congr rfl fun x _ => by ring
    rw [lintegral_congr_ae lm]
    refine (lintegral_liminf_le fun N => by fun_prop).trans_lt ?_
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * Real.exp ((∑' x, w x) ^ 2 * MB l mu J t a / 2)))
    refine liminf_le_of_le (by isBoundedDefault) fun d hd => ?_
    obtain ⟨N, hN⟩ := hd.exists
    refine hN.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (b N).1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (b N).2
  rcases le_total 0 c with k | k
  · exact pos c k
  · refine (integrable_const (1 : ℝ)).mono' (NN_meas.const_mul c).exp.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg k (NN_nonneg σ))

/-- Functions of moderate growth are integrable. -/
lemma tm_int (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) {F : Cfg → ℝ} (hF : Tm (NN a) F) : Integrable F (μ : Measure Cfg) :=
  Tm.int (NN_exp ha h1 ht hμ) hF

/-- Moments of the field are limits of finite sums. -/
lemma mom_lim (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) (n : ℕ) :
    Tendsto (fun N => ∫ σ, PN J a h N σ ^ n ∂(μ : Measure Cfg)) atTop (𝓝 (∫ σ, Phi J a h σ ^ n ∂(μ : Measure Cfg))) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  set K := a ^ 3 * √(J : ℝ) * H with hK
  have K0 : 0 ≤ K := by positivity
  have b : Tm (NN a) fun σ => (K * Real.exp (1 * NN a σ)) ^ n := ((Tm.const K).mul (Tm.exp (NN_meas.const_mul 1) zero_le_one fun σ => le_rfl)).pow n
  refine tendsto_integral_of_dominated_convergence (fun σ => (K * Real.exp (1 * NN a σ)) ^ n) (fun N => by unfold PN; exact Continuous.aestronglyMeasurable (by fun_prop))
    (tm_int ha h1 ht hμ b) (fun N => ?_) ?_
  · filter_upwards [good_ae ha h1 ht hμ] with σ g
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((PN_le ha hh g N).trans (mul_le_mul_of_nonneg_left ?_ K0)) n
    linarith [Real.add_one_le_exp (1 * NN a σ)]
  · filter_upwards [good_ae ha h1 ht hμ] with σ g
    exact (Phi_lim ha hh g).pow n

/-- **Newman's inequalities in infinite volume**, for `Phi(h)/q` with `h ≥ 0`. -/
theorem state_newman (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) {h : Z4 → ℝ} {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, |h x| ≤ H) {q : ℝ} (hq : 0 < q) :
    (∫ σ, (Phi J a h σ / q) ^ 2 ∂(μ : Measure Cfg)) / 2 - (3 * (∫ σ, (Phi J a h σ / q) ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, (Phi J a h σ / q) ^ 4 ∂(μ : Measure Cfg)) / 24
      ≤ Real.log (∫ σ, Real.exp (Phi J a h σ / q) ∂(μ : Measure Cfg))
    ∧ Real.log (∫ σ, Real.exp (Phi J a h σ / q) ∂(μ : Measure Cfg)) ≤ (∫ σ, (Phi J a h σ / q) ^ 2 ∂(μ : Measure Cfg)) / 2 := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  have m : ∀ n : ℕ, Tendsto (fun N => ∫ σ, (PN J a h N σ / q) ^ n ∂(μ : Measure Cfg)) atTop (𝓝 (∫ σ, (Phi J a h σ / q) ^ n ∂(μ : Measure Cfg))) := fun n => by
    simp only [div_pow, integral_div]; exact (mom_lim ha h1 ht hμ hh n).div_const _
  set K := a ^ 3 * √(J : ℝ) * H / q with hK
  have K0 : 0 ≤ K := by positivity
  have te : Tm (NN a) fun σ => Real.exp (Phi J a h σ / q) := by
    refine (congrArg (Tm (NN a)) (funext fun σ => ?_)).mp (tm_exp2 (J := J) ha hh hh (1 / q) 0)
    congr 1; ring
  have e : Tendsto (fun N => ∫ σ, Real.exp (PN J a h N σ / q) ∂(μ : Measure Cfg)) atTop (𝓝 (∫ σ, Real.exp (Phi J a h σ / q) ∂(μ : Measure Cfg))) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => Real.exp (K * NN a σ)) (fun N => by unfold PN; exact Continuous.aestronglyMeasurable (by fun_prop))
      (NN_exp ha h1 ht hμ K) (fun N => ?_) ?_
    · filter_upwards [good_ae ha h1 ht hμ] with σ g
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ hq]
      refine (le_abs_self _).trans ((PN_le ha hh g N).trans_eq ?_)
      rw [hK]; field_simp
    · filter_upwards [good_ae ha h1 ht hμ] with σ g
      exact (Real.continuous_exp.tendsto _).comp ((Phi_lim ha hh g).div_const q)
  have ll := e.log (integral_exp_pos (tm_int ha h1 ht hμ te)).ne'
  have w0 : ∀ x, 0 ≤ ww J a h x / q := fun x => by have := Om_pos a x; have := h0 x; unfold ww; positivity
  have N := fun N : ℕ => state_newman_fin ht hμ (zb N) w0
  have r : ∀ (N : ℕ) (σ : Cfg), ∑ x ∈ zb N, ww J a h x / q * σ x = PN J a h N σ / q := fun N σ => by unfold PN; rw [sum_div]; exact sum_congr rfl fun x _ => by ring
  simp only [r] at N
  exact ⟨le_of_tendsto_of_tendsto' (((m 2).div_const 2).sub ((((m 2).pow 2).const_mul 3).sub (m 4) |>.div_const 24)) ll fun k => (N k).1,
    le_of_tendsto_of_tendsto' ll ((m 2).div_const 2) fun k => (N k).2⟩

end DSTriviality.Phi4
