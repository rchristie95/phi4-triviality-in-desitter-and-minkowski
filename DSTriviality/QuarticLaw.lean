import DSTriviality.LeeYangPhi
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Selection of the quartic law (claim B of Theorem 6)

Let `ρ` be a probability measure on `ℝ`, `ρ_θ ∝ exp(-θ V y²/2) ρ`, with second moment `s(θ)` and `u = 3s² - ⟨y⁴⟩`.  Suppose for all `θ > 0`
that `max(0, 6Vs⁴ - 54V²s⁶) ≤ u ≤ 6Vs⁴`, that Newman's inequalities hold for `ρ_θ`, and that `s(θ) → 0` as `θ → ∞`.
Then `ρ` has density `∝ exp(-V (y⁴/4) - c y²/2)` for some `c`  (`Sel.quartic`).

Newman's inequalities replace the factorisation theorems of Hadamard and Lindelöf: along a sequence `θ → ∞` the coefficient of the sixth
order term, multiplied by `θ⁶`, tends to zero (`ode`), so the Gaussian regularisations of `ρ` converge to the quartic density.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.QuarticLaw

/-! ### The flow in `θ` -/

lemma le_of_deriv {f f' : ℝ → ℝ} {T : ℝ} (hf : ∀ y, T ≤ y → HasDerivAt f (f' y) y) (h' : ∀ y, T ≤ y → 0 ≤ f' y) {x : ℝ} (hx : T ≤ x) :
    f T ≤ f x := by
  have m : MonotoneOn f (Set.Ici T) := monotoneOn_of_deriv_nonneg (convex_Ici T) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [(hf x (interior_subset hx)).deriv]; exact h' x (interior_subset hx)
  exact m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

lemma ode {V : ℝ} (V0 : 0 < V) {s f g : ℝ → ℝ} (s0 : ∀ t, 0 < t → 0 < s t) (ds : ∀ t, 0 < t → HasDerivAt s (-(V / 2) * (f t - s t ^ 2)) t)
    (df : ∀ t, 0 < t → HasDerivAt f (-(V / 2) * (g t - f t * s t)) t) (u0 : ∀ t, 0 < t → 0 ≤ 3 * s t ^ 2 - f t)
    (up : ∀ t, 0 < t → 3 * s t ^ 2 - f t ≤ 6 * V * s t ^ 4) (lo : ∀ t, 0 < t → 6 * V * s t ^ 4 - 54 * V ^ 2 * s t ^ 6 ≤ 3 * s t ^ 2 - f t)
    (hk : ∀ t, 0 < t → 0 ≤ g t - 15 * s t * f t + 30 * s t ^ 3) (lim : Tendsto s atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (c : ℝ), Tendsto t atTop atTop ∧ Tendsto (fun n => 1 / s (t n) - V * t n) atTop (𝓝 c)
      ∧ Tendsto (fun n => t n ^ 6 * (g (t n) - 15 * s (t n) * f (t n) + 30 * s (t n) ^ 3)) atTop (𝓝 0) := by
  -- far out `6 V s² ≤ 1`
  have e1 : ∀ᶠ t in atTop, 6 * V * s t ^ 2 ≤ 1 := by
    have : Tendsto (fun t => 6 * V * s t ^ 2) atTop (𝓝 0) := by simpa using (lim.pow 2).const_mul (6 * V)
    exact this.eventually_le_const one_pos
  obtain ⟨T0', hT0'⟩ := eventually_atTop.1 e1
  set T0 := max T0' 1 with hT0
  have T1 : 1 ≤ T0 := le_max_right _ _
  have sm : ∀ t, T0 ≤ t → 6 * V * s t ^ 2 ≤ 1 := fun t ht => hT0' t ((le_max_left _ _).trans ht)
  have pos : ∀ t, T0 ≤ t → 0 < t := fun t ht => by linarith
  -- `1/s`
  have dp : ∀ t, 0 < t → HasDerivAt (fun t => 1 / s t) (V / 2 * (2 - (3 * s t ^ 2 - f t) / s t ^ 2)) t := fun t ht => by
    have := s0 t ht
    have h := (ds t ht).inv this.ne'
    simp only [one_div]
    refine h.congr_deriv ?_
    field_simp; ring
  have ub : ∀ t, 0 < t → (3 * s t ^ 2 - f t) / s t ^ 2 ≤ 6 * V * s t ^ 2 := fun t ht => by
    have := s0 t ht
    rw [div_le_iff₀ (by positivity)]
    exact (up t ht).trans_eq (by ring)
  have ub0 : ∀ t, 0 < t → 0 ≤ (3 * s t ^ 2 - f t) / s t ^ 2 := fun t ht => div_nonneg (u0 t ht) (sq_nonneg _)
  have grow : ∀ t, 2 * T0 ≤ t → V * t / 4 ≤ 1 / s t := fun t ht => by
    have h := le_of_deriv (f := fun t => 1 / s t - V / 2 * t) (T := T0) (f' := fun t => V / 2 * (2 - (3 * s t ^ 2 - f t) / s t ^ 2) - V / 2)
      (fun y hy => ((dp y (pos y hy)).sub (((hasDerivAt_id y).const_mul (V / 2)).congr_deriv (mul_one _)))) (fun y hy => by
        have := ub y (pos y hy)
        have := sm y hy
        have : 0 ≤ V / 2 * (1 - (3 * s y ^ 2 - f y) / s y ^ 2) := mul_nonneg (by positivity) (by linarith)
        linarith) (by linarith : T0 ≤ t)
    have h2 := s0 T0 (by linarith)
    have h3 : 0 < 1 / s T0 := by positivity
    have h4 : V * (2 * T0) ≤ V * t := mul_le_mul_of_nonneg_left ht V0.le
    linarith
  have sb : ∀ t, 2 * T0 ≤ t → s t ≤ 4 / (V * t) := fun t ht => by
    have tp : 0 < t := by linarith
    have h1 := s0 t tp
    have h2 := grow t ht
    rw [le_div_iff₀ h1] at h2
    rw [le_div_iff₀ (by positivity)]; linarith
  set T := 2 * T0 with hT
  have Tp : 0 < T := by linarith
  -- `1/s - V t` is bounded
  set g1 : ℝ → ℝ := fun t => 1 / s t - V * t with hg1
  have dg : ∀ t, 0 < t → HasDerivAt g1 (-(V / 2 * ((3 * s t ^ 2 - f t) / s t ^ 2))) t := fun t ht =>
    ((dp t ht).sub ((hasDerivAt_id t).const_mul V)).congr_deriv (by ring)
  have gu : ∀ t, T ≤ t → g1 t ≤ g1 T := fun t ht => by
    have := le_of_deriv (f := fun t => -g1 t) (T := T) (fun y hy => (dg y (by linarith)).neg) (fun y hy => by
      have := ub0 y (by linarith)
      rw [neg_neg]; positivity) ht
    linarith
  have gl : ∀ t, T ≤ t → g1 T - 48 / T ≤ g1 t := fun t ht => by
    have d48 : ∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => 48 / y) (-(48 / y ^ 2)) y := fun y hy => by
      have := ((hasDerivAt_id y).inv hy.ne').const_mul 48
      simp only [div_eq_mul_inv]
      refine this.congr_deriv ?_
      simp; ring
    have := le_of_deriv (f := fun t => g1 t - 48 / t) (T := T) (fun y hy => (dg y (by linarith)).sub (d48 y (by linarith))) (fun y hy => by
      have yp : 0 < y := by linarith
      have h1 := ub y yp
      have h2 := sb y hy
      have h3 := s0 y yp
      have h4 : s y ^ 2 ≤ (4 / (V * y)) ^ 2 := pow_le_pow_left₀ h3.le h2 2
      have h5 : V / 2 * (6 * V * (4 / (V * y)) ^ 2) = 48 / y ^ 2 := by field_simp; ring
      have h6 : V / 2 * ((3 * s y ^ 2 - f y) / s y ^ 2) ≤ V / 2 * (6 * V * (4 / (V * y)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        gcongr
      linarith) ht
    have : 0 < 48 / t := by have : 0 < t := by linarith
                            positivity
    linarith
  -- `u/s⁴`
  set W : ℝ → ℝ := fun t => (3 * s t ^ 2 - f t) / s t ^ 4 with hW
  set k : ℝ → ℝ := fun t => g t - 15 * s t * f t + 30 * s t ^ 3 with hkd
  have dW : ∀ t, 0 < t → HasDerivAt W (V / 2 * (k t / s t ^ 4 - 4 * (3 * s t ^ 2 - f t) ^ 2 / s t ^ 5)) t := fun t ht => by
    have sp := s0 t ht
    have h := ((((ds t ht).pow 2).const_mul 3).sub (df t ht)).div ((ds t ht).pow 4) (pow_ne_zero 4 sp.ne')
    refine h.congr_deriv ?_
    simp only [hkd, Pi.pow_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring
  have Wu : ∀ t, 0 < t → W t ≤ 6 * V := fun t ht => by
    have := s0 t ht
    rw [hW]; simp only
    rw [div_le_iff₀ (by positivity)]; exact up t ht
  have Wl : ∀ t, 0 < t → 6 * V - 54 * V ^ 2 * s t ^ 2 ≤ W t := fun t ht => by
    have := s0 t ht
    rw [hW]; simp only
    rw [le_div_iff₀ (by positivity)]; exact (le_of_eq (by ring)).trans (lo t ht)
  set C : ℝ := 64 * ((4 / V) ^ 4 * (108 * V * (4 / V) ^ 2 + 144 * V ^ 2 * (4 / V) ^ 3)) with hC
  have C0 : 0 ≤ C := by positivity
  have pick : ∀ n : ℕ, ∃ t, T + n + 1 ≤ t ∧ t ^ 6 * k t ≤ C / (T + n + 1) := fun n => by
    set a := T + n + 1 with ha
    have aT : T ≤ a := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                          linarith
    have ap : 0 < a := by linarith
    obtain ⟨x, ⟨x1, x2⟩, hx⟩ := exists_hasDerivAt_eq_slope W _ (by linarith : a < 2 * a)
      (fun y hy => (dW y (by linarith [hy.1])).continuousAt.continuousWithinAt) fun y hy => dW y (by linarith [hy.1])
    have xp : 0 < x := by linarith
    refine ⟨x, x1.le, ?_⟩
    rw [show 2 * a - a = a by ring, eq_div_iff ap.ne'] at hx
    have sx := s0 x xp
    have sa := s0 a ap
    have bx : s x ≤ 4 / V / a := (sb x (by linarith)).trans (by
      rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left x1.le V0.le))
    have ba : s a ≤ 4 / V / a := (sb a aT).trans_eq (by rw [div_div])
    have h1 := Wu (2 * a) (by linarith)
    have h2 := Wl a ap
    have h3 : k x / s x ^ 4 ≤ 108 * V * s a ^ 2 / a + 144 * V ^ 2 * s x ^ 3 := by
      have q1 : 4 * (3 * s x ^ 2 - f x) ^ 2 / s x ^ 5 ≤ 144 * V ^ 2 * s x ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (u0 x xp) (up x xp) 2
        calc _ ≤ 4 * (6 * V * s x ^ 4) ^ 2 := by linarith
          _ = _ := by ring
      have q2 : k x / s x ^ 4 - 4 * (3 * s x ^ 2 - f x) ^ 2 / s x ^ 5 ≤ 108 * V * s a ^ 2 / a := by
        rw [le_div_iff₀ ap]
        have : V / 2 * ((k x / s x ^ 4 - 4 * (3 * s x ^ 2 - f x) ^ 2 / s x ^ 5) * a) ≤ V / 2 * (108 * V * s a ^ 2) := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)] at h3
    calc x ^ 6 * k x ≤ (2 * a) ^ 6 * ((108 * V * (4 / V / a) ^ 2 / a + 144 * V ^ 2 * (4 / V / a) ^ 3) * (4 / V / a) ^ 4) := by
          refine mul_le_mul (pow_le_pow_left₀ xp.le x2.le 6) (h3.trans ?_) (hk x xp) (by positivity)
          gcongr
      _ = C / a := by rw [hC]; field_simp; norm_num
  choose t ht1 ht2 using pick
  have tT : ∀ n, T ≤ t n := fun n => by have := ht1 n; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have tlim : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => by have := ht1 n; linarith : ∀ n : ℕ, (n:ℝ) ≤ t n) tendsto_natCast_atTop_atTop
  have klim : Tendsto (fun n => t n ^ 6 * k (t n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (by have := tT n; positivity) (hk _ (by linarith [tT n]))) ht2 ?_
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ) ≤ T + n + 1) tendsto_natCast_atTop_atTop)
  obtain ⟨c, -, φ, hφ, hc⟩ := isCompact_Icc.tendsto_subseq fun n => (⟨gl _ (tT n), gu _ (tT n)⟩ : g1 (t n) ∈ Set.Icc (g1 T - 48 / T) (g1 T))
  exact ⟨t ∘ φ, c, tlim.comp hφ.tendsto_atTop, hc, klim.comp hφ.tendsto_atTop⟩

/-! ### Tilted moments -/

/-- `exp(-θ V y²/2)`. -/
noncomputable def w (V θ y : ℝ) : ℝ := Real.exp (-(θ * V / 2 * y ^ 2))
/-- Unnormalised moments. -/
noncomputable def N (V : ℝ) (ρ : Measure ℝ) (k : ℕ) (θ : ℝ) : ℝ := ∫ y, y ^ k * w V θ y ∂ρ
/-- Moments of the tilted law. -/
noncomputable def mo (V : ℝ) (ρ : Measure ℝ) (k : ℕ) (θ : ℝ) : ℝ := N V ρ k θ / N V ρ 0 θ
/-- Moment generating function of the tilted law. -/
noncomputable def Mg (V : ℝ) (ρ : Measure ℝ) (θ z : ℝ) : ℝ := (∫ y, Real.exp (z * y) * w V θ y ∂ρ) / N V ρ 0 θ

@[fun_prop] lemma w_cont (V θ : ℝ) : Continuous (w V θ) := by unfold w; fun_prop
lemma w_pos (V θ y : ℝ) : 0 < w V θ y := Real.exp_pos _

lemma pow_bd (n : ℕ) {a : ℝ} (ha : 0 < a) (y : ℝ) : |y| ^ n * Real.exp (-(a * y ^ 2)) ≤ n.factorial * Real.exp (1 / (4 * a)) := by
  have h1 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) n
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : |y| - a * y ^ 2 ≤ 1 / (4 * a) := by
    have h : 0 ≤ (2 * a * |y| - 1) ^ 2 / (4 * a) := by positivity
    have e : (2 * a * |y| - 1) ^ 2 / (4 * a) = a * y ^ 2 - |y| + 1 / (4 * a) := by
      have := sq_abs y
      field_simp; rw [← this]; ring
    linarith
  calc _ ≤ (Real.exp |y| * n.factorial) * Real.exp (-(a * y ^ 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = n.factorial * Real.exp (|y| - a * y ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)

section meas
variable {V : ℝ} (V0 : 0 < V) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
include V0

lemma int_pow (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : Integrable (fun y => y ^ k * w V θ y) ρ := by
  refine (integrable_const ((k.factorial : ℝ) * Real.exp (1 / (4 * (θ * V / 2))))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (w_pos V θ y), abs_pow]
  exact pow_bd k (by positivity) y

lemma N0_pos {θ : ℝ} (hθ : 0 < θ) : 0 < N V ρ 0 θ := by
  unfold N
  have := integral_exp_pos (μ := ρ) (f := fun y => -(θ * V / 2 * y ^ 2)) (by simpa [w] using int_pow V0 ρ 0 hθ)
  simpa [w] using this

lemma N_deriv (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : HasDerivAt (N V ρ k) (-(V / 2) * N V ρ (k + 2) θ) θ := by
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (F := fun θ y => y ^ k * w V θ y) (x₀ := θ) (s := Metric.ball θ (θ / 2))
    (F' := fun θ y => -(V / 2) * (y ^ (k + 2) * w V θ y))
    (bound := fun _ => V / 2 * (((k + 2).factorial : ℝ) * Real.exp (1 / (4 * (θ / 2 * V / 2))))) (Metric.ball_mem_nhds _ (by positivity))
    (.of_forall fun t => by fun_prop) (int_pow V0 ρ k hθ) (by fun_prop) (ae_of_all _ fun y t ht => ?_) (integrable_const _)
    (ae_of_all _ fun y t _ => ?_)
  · have := d.2
    rwa [integral_const_mul] at this
  · have ht' : θ / 2 < t := by
      have := Metric.mem_ball.1 ht
      rw [Real.dist_eq, abs_lt] at this; linarith
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < V / 2),
      abs_of_pos (w_pos V t y), abs_pow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_bd (k + 2) (by positivity : 0 < θ / 2 * V / 2) y)) (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    gcongr
  · have h : HasDerivAt (fun t => -(t * V / 2 * y ^ 2)) (-(V / 2 * y ^ 2)) t := by
      have := (((hasDerivAt_id t).mul_const (V / 2 * y ^ 2))).neg
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun x => by simp; ring)
    refine (h.exp.const_mul (y ^ k)).congr_deriv ?_
    unfold w; ring

lemma mo_deriv (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (mo V ρ k) (-(V / 2) * (mo V ρ (k + 2) θ - mo V ρ k θ * mo V ρ 2 θ)) θ := by
  have n0 := N0_pos V0 ρ hθ
  refine ((N_deriv V0 ρ k hθ).div (N_deriv V0 ρ 0 hθ) n0.ne').congr_deriv ?_
  unfold mo; field_simp; ring

end meas

/-! ### The selection -/

/-- The hypotheses on the law. -/
structure Sel (V : ℝ) (ρ : Measure ℝ) : Prop where
  V0 : 0 < V
  pos : ∀ θ, 0 < θ → 0 < mo V ρ 2 θ
  u0 : ∀ θ, 0 < θ → 0 ≤ 3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ
  up : ∀ θ, 0 < θ → 3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ ≤ 6 * V * mo V ρ 2 θ ^ 4
  lo : ∀ θ, 0 < θ → 6 * V * mo V ρ 2 θ ^ 4 - 54 * V ^ 2 * mo V ρ 2 θ ^ 6 ≤ 3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ
  k0 : ∀ θ, 0 < θ → 0 ≤ mo V ρ 6 θ - 15 * mo V ρ 2 θ * mo V ρ 4 θ + 30 * mo V ρ 2 θ ^ 3
  new : ∀ θ, 0 < θ → ∀ z : ℝ,
    mo V ρ 2 θ / 2 * z ^ 2 - (3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ) / 24 * z ^ 4 ≤ Real.log (Mg V ρ θ z)
    ∧ Real.log (Mg V ρ θ z) ≤ mo V ρ 2 θ / 2 * z ^ 2 - (3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ) / 24 * z ^ 4
        + (mo V ρ 6 θ - 15 * mo V ρ 2 θ * mo V ρ 4 θ + 30 * mo V ρ 2 θ ^ 3) / 720 * z ^ 6
    ∧ Real.log (Mg V ρ θ z) ≤ mo V ρ 2 θ / 2 * z ^ 2
  lim : Tendsto (mo V ρ 2) atTop (𝓝 0)

/-- The quartic density, not normalised. -/
noncomputable def q (V c y : ℝ) : ℝ := Real.exp (-(V / 4 * y ^ 4) - c / 2 * y ^ 2)
lemma q_pos (V c y : ℝ) : 0 < q V c y := Real.exp_pos _

/-- A Gaussian integral with a linear term. -/
lemma gauss {a : ℝ} (ha : 0 < a) (l : ℝ) : ∫ y : ℝ, Real.exp (-(a * y ^ 2) + l * y) = √(Real.pi / a) * Real.exp (l ^ 2 / (4 * a)) := by
  have e : ∀ y : ℝ, Real.exp (-(a * y ^ 2) + l * y) = Real.exp (l ^ 2 / (4 * a)) * Real.exp (-a * (y - l / (2 * a)) ^ 2) := fun y => by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [e]
  rw [integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun y => Real.exp (-a * y ^ 2)), integral_gaussian, mul_comm]

lemma gauss_int {a : ℝ} (ha : 0 < a) (l : ℝ) : Integrable fun y : ℝ => Real.exp (-(a * y ^ 2) + l * y) := by
  have e : ∀ y : ℝ, Real.exp (-(a * y ^ 2) + l * y) = Real.exp (l ^ 2 / (4 * a)) * Real.exp (-a * (y - l / (2 * a)) ^ 2) := fun y => by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [e]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (l / (2 * a))).const_mul _

section final
variable {V : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- Fubini for the Gaussian regularisation. -/
lemma fub (V0 : 0 < V) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (z : ℝ) :
    ∫ y : ℝ, Real.exp (-(η * y ^ 2) + z * y) * (Real.exp (-(θ * V / 2 * y ^ 2)) * Mg V ρ θ (2 * (θ * V / 2) * y))
      = √(Real.pi / (η + θ * V / 2)) / N V ρ 0 θ
        * ∫ x, Real.exp ((z + 2 * (θ * V / 2) * x) ^ 2 / (4 * (η + θ * V / 2)) - θ * V / 2 * x ^ 2) ∂ρ := by
  set b := θ * V / 2 with hb
  have b0 : 0 < b := by positivity
  have e1 : ∀ y : ℝ, Real.exp (-(η * y ^ 2) + z * y) * (Real.exp (-(b * y ^ 2)) * Mg V ρ θ (2 * b * y))
      = 1 / N V ρ 0 θ * ∫ x, Real.exp (-(η * y ^ 2) + z * y - b * (y - x) ^ 2) ∂ρ := fun y => by
    unfold Mg
    have : ∀ x, Real.exp (-(η * y ^ 2) + z * y - b * (y - x) ^ 2)
        = Real.exp (-(η * y ^ 2) + z * y) * Real.exp (-(b * y ^ 2)) * (Real.exp (2 * b * y * x) * w V θ x) := fun x => by
      unfold w; rw [← hb, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [this]
    rw [integral_const_mul]; ring
  simp only [e1]
  rw [integral_const_mul, integral_integral_swap]
  · have e2 : ∀ x, ∫ y : ℝ, Real.exp (-(η * y ^ 2) + z * y - b * (y - x) ^ 2)
        = √(Real.pi / (η + b)) * Real.exp ((z + 2 * b * x) ^ 2 / (4 * (η + b)) - b * x ^ 2) := fun x => by
      have : ∀ y : ℝ, Real.exp (-(η * y ^ 2) + z * y - b * (y - x) ^ 2)
          = Real.exp (-(b * x ^ 2)) * Real.exp (-((η + b) * y ^ 2) + (z + 2 * b * x) * y) := fun y => by
        rw [← Real.exp_add]; congr 1; ring
      simp only [this]
      rw [integral_const_mul, gauss (by positivity), sub_eq_add_neg, Real.exp_add]; ring
    simp only [e2]
    rw [integral_const_mul]; ring
  · have h := (gauss_int hη z).mul_prod (integrable_const (μ := ρ) (1:ℝ))
    refine h.mono' (Continuous.aestronglyMeasurable (by simp only [Function.uncurry_def]; fun_prop)) (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry_def, mul_one]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ b * (p.1 - p.2) ^ 2 := by positivity
    linarith

/-- **Selection of the quartic law.** -/
theorem Sel.quartic (h : Sel V ρ) : ∃ c Z : ℝ, 0 < Z ∧ ρ = volume.withDensity fun y => ENNReal.ofReal (q V c y / Z) := by
  have V0 := h.V0
  obtain ⟨t, c, tl, gl, kl⟩ := ode V0 h.pos (fun t ht => (mo_deriv V0 ρ 2 ht).congr_deriv (by rw [sq])) (fun t ht => mo_deriv V0 ρ 4 ht)
    h.u0 h.up h.lo h.k0 h.lim
  set s : ℕ → ℝ := fun n => mo V ρ 2 (t n) with hs
  set u : ℕ → ℝ := fun n => 3 * mo V ρ 2 (t n) ^ 2 - mo V ρ 4 (t n) with hu
  set k : ℕ → ℝ := fun n => mo V ρ 6 (t n) - 15 * mo V ρ 2 (t n) * mo V ρ 4 (t n) + 30 * mo V ρ 2 (t n) ^ 3 with hk
  set b : ℕ → ℝ := fun n => t n * V / 2 with hb
  have tp : ∀ᶠ n in atTop, 0 < t n := tl.eventually_gt_atTop 0
  have sl : Tendsto s atTop (𝓝 0) := h.lim.comp tl
  have bl : Tendsto b atTop atTop := by
    have := tl.atTop_mul_const (by positivity : 0 < V / 2)
    exact this.congr fun n => by simp only [hb]; ring
  -- `b s → 1/2`
  have bs : Tendsto (fun n => b n * s n) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n => 1 / 2 - (1 / s n - V * t n) * s n / 2) atTop (𝓝 (1 / 2 - c * 0 / 2)) := ((gl.mul sl).div_const 2).const_sub (1 / 2)
    rw [show 1 / 2 - c * 0 / 2 = (1:ℝ) / 2 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [tp] with n hn
    have : 0 < s n := h.pos _ hn
    simp only [hb]; field_simp; ring
  -- the coefficients
  have al : Tendsto (fun n => -b n + 2 * b n ^ 2 * s n) atTop (𝓝 (-(c / 2))) := by
    have h1 := (bs.mul gl).neg
    rw [show -(1 / 2 * c) = -(c / 2) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [tp] with n hn
    have : 0 < s n := h.pos _ hn
    have e : mo V ρ 2 (t n) = s n := rfl
    rw [e]
    simp only [hb]; field_simp; ring
  have ul : Tendsto (fun n => u n / s n ^ 4) atTop (𝓝 (6 * V)) := by
    have l1 : Tendsto (fun n => 6 * V - 54 * V ^ 2 * s n ^ 2) atTop (𝓝 (6 * V)) := by
      simpa using ((sl.pow 2).const_mul (54 * V ^ 2)).const_sub (6 * V)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 tendsto_const_nhds ?_ ?_ <;> filter_upwards [tp] with n hn
    · have : 0 < s n := h.pos _ hn
      rw [le_div_iff₀ (by positivity)]
      exact (le_of_eq (by ring)).trans (h.lo _ hn)
    · have : 0 < s n := h.pos _ hn
      rw [div_le_iff₀ (by positivity)]
      exact h.up _ hn
  have βl : Tendsto (fun n => 2 / 3 * b n ^ 4 * u n) atTop (𝓝 (V / 4)) := by
    have h1 := ((bs.pow 4).mul ul).const_mul (2 / 3)
    rw [show 2 / 3 * ((1 / 2) ^ 4 * (6 * V)) = V / 4 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [tp] with n hn
    have : 0 < s n := h.pos _ hn
    field_simp
  have γl : Tendsto (fun n => 4 / 45 * b n ^ 6 * k n) atTop (𝓝 0) := by
    have h1 := kl.const_mul (4 / 45 * (V / 2) ^ 6)
    rw [mul_zero] at h1
    exact h1.congr fun n => by simp only [hb, hk]; ring
  -- the regularised density
  set F : ℕ → ℝ → ℝ := fun n y => Real.exp (-(t n * V / 2 * y ^ 2)) * Mg V ρ (t n) (2 * (t n * V / 2) * y) with hF
  have Mp : ∀ θ, 0 < θ → ∀ z, 0 < Mg V ρ θ z := fun θ hθ z => by
    refine div_pos ?_ (N0_pos V0 ρ hθ)
    have e : (fun y => Real.exp (z * y) * w V θ y) = fun y => Real.exp (z * y + -(θ * V / 2 * y ^ 2)) := by
      ext y; unfold w; rw [Real.exp_add]
    rw [e]
    refine integral_exp_pos ((integrable_const (Real.exp (z ^ 2 / (4 * (θ * V / 2))))).mono' (by fun_prop) (ae_of_all _ fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have a0 : 0 < θ * V / 2 := by positivity
    have h1 : 0 ≤ (z - 2 * (θ * V / 2) * y) ^ 2 / (4 * (θ * V / 2)) := by positivity
    have h2 : (z - 2 * (θ * V / 2) * y) ^ 2 / (4 * (θ * V / 2)) = z ^ 2 / (4 * (θ * V / 2)) - z * y + θ * V / 2 * y ^ 2 := by field_simp; ring
    linarith
  have Fe : ∀ n, 0 < t n → ∀ y, F n y = Real.exp (-(b n * y ^ 2) + Real.log (Mg V ρ (t n) (2 * b n * y))) := fun n hn y => by
    rw [Real.exp_add, Real.exp_log (Mp _ hn _)]
  have Fl : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (q V c y)) := fun y => by
    have lo : Tendsto (fun n => (-b n + 2 * b n ^ 2 * s n) * y ^ 2 - 2 / 3 * b n ^ 4 * u n * y ^ 4) atTop (𝓝 (-(c / 2) * y ^ 2 - V / 4 * y ^ 4)) :=
      (al.mul_const _).sub (βl.mul_const _)
    have up : Tendsto (fun n => (-b n + 2 * b n ^ 2 * s n) * y ^ 2 - 2 / 3 * b n ^ 4 * u n * y ^ 4 + 4 / 45 * b n ^ 6 * k n * y ^ 6) atTop
        (𝓝 (-(c / 2) * y ^ 2 - V / 4 * y ^ 4)) := by simpa using lo.add (γl.mul_const (y ^ 6))
    have m : Tendsto (fun n => -(b n * y ^ 2) + Real.log (Mg V ρ (t n) (2 * b n * y))) atTop (𝓝 (-(c / 2) * y ^ 2 - V / 4 * y ^ 4)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_ <;> filter_upwards [tp] with n hn
      · have := (h.new _ hn (2 * b n * y)).1
        simp only [hs, hu]
        linarith [show mo V ρ 2 (t n) / 2 * (2 * b n * y) ^ 2 = 2 * b n ^ 2 * mo V ρ 2 (t n) * y ^ 2 by ring,
          show (3 * mo V ρ 2 (t n) ^ 2 - mo V ρ 4 (t n)) / 24 * (2 * b n * y) ^ 4
            = 2 / 3 * b n ^ 4 * (3 * mo V ρ 2 (t n) ^ 2 - mo V ρ 4 (t n)) * y ^ 4 by ring]
      · have := (h.new _ hn (2 * b n * y)).2.1
        simp only [hs, hu, hk]
        linarith [show mo V ρ 2 (t n) / 2 * (2 * b n * y) ^ 2 = 2 * b n ^ 2 * mo V ρ 2 (t n) * y ^ 2 by ring,
          show (3 * mo V ρ 2 (t n) ^ 2 - mo V ρ 4 (t n)) / 24 * (2 * b n * y) ^ 4
            = 2 / 3 * b n ^ 4 * (3 * mo V ρ 2 (t n) ^ 2 - mo V ρ 4 (t n)) * y ^ 4 by ring,
          show (mo V ρ 6 (t n) - 15 * mo V ρ 2 (t n) * mo V ρ 4 (t n) + 30 * mo V ρ 2 (t n) ^ 3) / 720 * (2 * b n * y) ^ 6
            = 4 / 45 * b n ^ 6 * (mo V ρ 6 (t n) - 15 * mo V ρ 2 (t n) * mo V ρ 4 (t n) + 30 * mo V ρ 2 (t n) ^ 3) * y ^ 6 by ring]
    have := (Real.continuous_exp.tendsto _).comp m
    rw [show -(c / 2) * y ^ 2 - V / 4 * y ^ 4 = -(V / 4 * y ^ 4) - c / 2 * y ^ 2 by ring] at this
    refine this.congr' ?_
    filter_upwards [tp] with n hn
    exact (Fe n hn y).symm
  -- test functions
  set η := |c| / 2 + 2 with hη
  have η0 : 0 < η := by positivity
  have ab : ∀ᶠ n in atTop, -b n + 2 * b n ^ 2 * s n ≤ η - 1 := al.eventually_le_const (by
    have := neg_abs_le c
    rw [hη]; linarith)
  set Q : ℝ → ℝ := fun z => ∫ y : ℝ, Real.exp (-(η * y ^ 2) + z * y) * q V c y with hQ
  have QL : ∀ z, Tendsto (fun n => ∫ y : ℝ, Real.exp (-(η * y ^ 2) + z * y) * F n y) atTop (𝓝 (Q z)) := fun z => by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n => ?_) ?_ (gauss_int one_pos z)
      (ae_of_all _ fun y => (Fl y).const_mul _)
    · have : Measurable fun y => Mg V ρ (t n) (2 * (t n * V / 2) * y) := by
        unfold Mg
        refine Measurable.div_const ?_ _
        exact (StronglyMeasurable.integral_prod_right' (ν := ρ) (f := fun p : ℝ × ℝ => Real.exp (2 * (t n * V / 2) * p.1 * p.2) * w V (t n) p.2)
          (Continuous.stronglyMeasurable (by fun_prop))).measurable
      exact Measurable.aestronglyMeasurable (by simp only [hF]; fun_prop)
    · filter_upwards [tp, ab] with n hn hab
      refine ae_of_all _ fun y => ?_
      rw [Fe n hn, ← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have h1 := (h.new _ hn (2 * b n * y)).2.2
      have h2 := mul_le_mul_of_nonneg_right hab (sq_nonneg y)
      simp only [hs] at h2
      linarith [show mo V ρ 2 (t n) / 2 * (2 * b n * y) ^ 2 = 2 * b n ^ 2 * mo V ρ 2 (t n) * y ^ 2 by ring]
  set R : ℝ → ℝ := fun z => ∫ x, Real.exp (-(η * x ^ 2) + z * x) ∂ρ with hR
  have RL : ∀ z, Tendsto (fun n => ∫ x, Real.exp ((z + 2 * (t n * V / 2) * x) ^ 2 / (4 * (η + t n * V / 2)) - t n * V / 2 * x ^ 2) ∂ρ) atTop (𝓝 (R z)) := fun z => by
    have il : Tendsto (fun n => (η + b n)⁻¹) atTop (𝓝 0) := (tendsto_atTop_add_const_left _ η bl).inv_tendsto_atTop
    have e : ∀ n, η ≤ b n → ∀ x, (z + 2 * (t n * V / 2) * x) ^ 2 / (4 * (η + t n * V / 2)) - t n * V / 2 * x ^ 2
        = z ^ 2 / 4 * (η + b n)⁻¹ + (1 - η * (η + b n)⁻¹) * (-(η * x ^ 2) + z * x) := fun n hn x => by
      have : 0 < η + b n := by linarith
      change (z + 2 * b n * x) ^ 2 / (4 * (η + b n)) - b n * x ^ 2 = _
      field_simp; ring
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (z ^ 2 / 4 * η⁻¹ + z ^ 2 / (4 * η))) (.of_forall fun n => by fun_prop) ?_
      (integrable_const _) (ae_of_all _ fun x => ?_)
    · filter_upwards [bl.eventually_ge_atTop η] with n hn
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), e n hn]
      refine Real.exp_le_exp.2 ?_
      have i0 : 0 ≤ (η + b n)⁻¹ := by have : 0 < η + b n := by linarith
                                      positivity
      have i1 : (η + b n)⁻¹ ≤ η⁻¹ := inv_anti₀ η0 (by linarith)
      have i2 : η * (η + b n)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
      have i3 : 0 ≤ η * (η + b n)⁻¹ := by positivity
      have j : -(η * x ^ 2) + z * x ≤ z ^ 2 / (4 * η) := by
        have h1 : 0 ≤ (z - 2 * η * x) ^ 2 / (4 * η) := by positivity
        have h2 : (z - 2 * η * x) ^ 2 / (4 * η) = z ^ 2 / (4 * η) - z * x + η * x ^ 2 := by field_simp; ring
        linarith
      have j0 : 0 ≤ z ^ 2 / (4 * η) := by positivity
      have j1 : (1 - η * (η + b n)⁻¹) * (-(η * x ^ 2) + z * x) ≤ z ^ 2 / (4 * η) :=
        (mul_le_mul_of_nonneg_left j (by linarith)).trans (mul_le_of_le_one_left j0 (by linarith))
      have j2 : z ^ 2 / 4 * (η + b n)⁻¹ ≤ z ^ 2 / 4 * η⁻¹ := mul_le_mul_of_nonneg_left i1 (by positivity)
      linarith
    · have l1 : Tendsto (fun n => z ^ 2 / 4 * (η + b n)⁻¹ + (1 - η * (η + b n)⁻¹) * (-(η * x ^ 2) + z * x)) atTop (𝓝 (-(η * x ^ 2) + z * x)) := by
        simpa using (il.const_mul (z ^ 2 / 4)).add (((il.const_mul η).const_sub 1).mul_const (-(η * x ^ 2) + z * x))
      refine ((Real.continuous_exp.tendsto _).comp l1).congr' ?_
      filter_upwards [bl.eventually_ge_atTop η] with n hn
      simp only [Function.comp]; rw [e n hn]
  -- the normalisation
  set A : ℕ → ℝ := fun n => √(Real.pi / (η + t n * V / 2)) / N V ρ 0 (t n) with hA
  have AL : ∀ z, Tendsto (fun n => A n * ∫ x, Real.exp ((z + 2 * (t n * V / 2) * x) ^ 2 / (4 * (η + t n * V / 2)) - t n * V / 2 * x ^ 2) ∂ρ) atTop (𝓝 (Q z)) :=
    fun z => (QL z).congr' (by filter_upwards [tp] with n hn; exact fub V0 hn η0 z)
  have ri : ∀ z, Integrable (fun x => Real.exp (-(η * x ^ 2) + z * x)) ρ := fun z =>
    (integrable_const (Real.exp (z ^ 2 / (4 * η)))).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have h1 : 0 ≤ (z - 2 * η * x) ^ 2 / (4 * η) := by positivity
      have h2 : (z - 2 * η * x) ^ 2 / (4 * η) = z ^ 2 / (4 * η) - z * x + η * x ^ 2 := by field_simp; ring
      linarith)
  have Rp : ∀ z, 0 < R z := fun z => integral_exp_pos (ri z)
  have qi : ∀ z, Integrable fun y : ℝ => Real.exp (-(η * y ^ 2) + z * y) * q V c y := fun z => by
    refine (gauss_int one_pos z).mono' (by unfold q; fun_prop) (ae_of_all _ fun y => ?_)
    unfold q
    rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ V / 4 * y ^ 4 := by positivity
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg y)
    have h3 : 0 ≤ y ^ 2 := sq_nonneg y
    rw [hη]; linarith
  have Qp : ∀ z, 0 < Q z := fun z => by
    have e : (fun y : ℝ => Real.exp (-(η * y ^ 2) + z * y) * q V c y)
        = fun y => Real.exp ((-(η * y ^ 2) + z * y) + (-(V / 4 * y ^ 4) - c / 2 * y ^ 2)) := by ext y; unfold q; rw [← Real.exp_add]
    have h1 := qi z
    rw [e] at h1
    simp only [hQ]; rw [e]
    exact integral_exp_pos h1
  set Z := Q 0 / R 0 with hZ
  have Z0 : 0 < Z := div_pos (Qp 0) (Rp 0)
  have Al : Tendsto A atTop (𝓝 Z) := by
    refine ((AL 0).div (RL 0) (Rp 0).ne').congr' ?_
    filter_upwards [(RL 0).eventually_ne (Rp 0).ne'] with n hn
    simp only [Pi.div_apply]
    exact mul_div_cancel_right₀ _ hn
  have main : ∀ z, Z * R z = Q z := fun z => tendsto_nhds_unique (Al.mul (RL z)) (AL z)
  -- two measures with the same moment generating function
  set μ1 := ρ.withDensity fun y => ENNReal.ofReal (Z * Real.exp (-(η * y ^ 2))) with hμ1
  set μ2 := (volume : Measure ℝ).withDensity fun y => ENNReal.ofReal (Real.exp (-(η * y ^ 2)) * q V c y) with hμ2
  have mq : Measurable (q V c) := by unfold q; fun_prop
  have m1 : ∀ z, mgf id μ1 z = Z * R z ∧ Integrable (fun y => Real.exp (z * y)) μ1 := fun z => by
    have e : ∀ y : ℝ, (ENNReal.ofReal (Z * Real.exp (-(η * y ^ 2)))).toReal • Real.exp (z * y) = Z * Real.exp (-(η * y ^ 2) + z * y) := fun y => by
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.exp_add]; ring
    constructor
    · simp only [mgf, id]
      rw [hμ1, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]; rw [integral_const_mul]
    · rw [hμ1, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]; exact (ri z).const_mul Z
  have m2 : ∀ z, mgf id μ2 z = Q z ∧ Integrable (fun y => Real.exp (z * y)) μ2 := fun z => by
    have e : ∀ y : ℝ, (ENNReal.ofReal (Real.exp (-(η * y ^ 2)) * q V c y)).toReal • Real.exp (z * y) = Real.exp (-(η * y ^ 2) + z * y) * q V c y := fun y => by
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (q_pos _ _ _).le), smul_eq_mul, Real.exp_add]; ring
    constructor
    · simp only [mgf, id]
      rw [hμ2, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]; rfl
    · rw [hμ2, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]; exact qi z
  have f1 : IsFiniteMeasure μ1 := by
    have := (m1 0).2
    simp only [zero_mul, Real.exp_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have f2 : IsFiniteMeasure μ2 := by
    have := (m2 0).2
    simp only [zero_mul, Real.exp_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have meq : mgf id μ1 = mgf id μ2 := funext fun z => by rw [(m1 z).1, (m2 z).1, main]
  have n1 : μ1 ≠ 0 := fun h0 => by
    have := (m1 0).1
    rw [h0, mgf_zero_measure] at this
    exact (mul_pos Z0 (Rp 0)).ne' this.symm
  have n2 : μ2 ≠ 0 := fun h0 => by
    have := (m2 0).1
    rw [h0, mgf_zero_measure] at this
    exact (Qp 0).ne' this.symm
  have univ1 : integrableExpSet id μ1 = Set.univ := Set.eq_univ_of_forall fun z => (m1 z).2
  have eqm : μ1 = μ2 := Measure.ext_of_complexMGF_id_eq (funext fun z =>
    eqOn_complexMGF_of_mgf' meq (iff_of_false n1 n2) (by simp [univ1]))
  refine ⟨c, Z, Z0, ?_⟩
  set r : ℝ → ENNReal := fun y => ENNReal.ofReal (Real.exp (η * y ^ 2) / Z) with hr
  have mr : Measurable r := by fun_prop
  have a1 : μ1.withDensity r = ρ := by
    rw [hμ1, ← withDensity_mul _ (by fun_prop) mr]
    have : ((fun y => ENNReal.ofReal (Z * Real.exp (-(η * y ^ 2)))) * r) = 1 := by
      ext y
      simp only [hr, Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      congr 1
      rw [Real.exp_neg]; field_simp
    rw [this, withDensity_one]
  have a2 : μ2.withDensity r = volume.withDensity fun y => ENNReal.ofReal (q V c y / Z) := by
    rw [hμ2, ← withDensity_mul _ (by fun_prop) mr]
    congr 1
    ext y
    simp only [hr, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (q_pos _ _ _).le)]
    congr 1
    rw [Real.exp_neg]; field_simp
  rw [← a2, ← eqm, a1]

end final

end DSTriviality.QuarticLaw
