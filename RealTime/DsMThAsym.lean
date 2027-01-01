import RealTime.DsMGr

/-!
# The two-point function at short distance and at late times

* `FM_near`: `(1 - b) FM m b → 1/(8π²)` as `b → 1`, for every mass: the singularity on the light cone does not depend on the mass.
* `FM_late`: for `0 < m < 9/4`, `ν = √(9/4 - m)` and `e^{-s} b(s) → A`, where `A` is not in `[0, ∞)`: `e^{(3/2-ν)s} FM m (b(s)) → cL m (-A)^{-(3/2-ν)}` with a constant `cL m > 0`.
* `FM_late_le`: for every `m` and every `k` with `Re ν < k < 3/2` the function `FM m (b(s))` is `O(e^{-(3/2-k)s})`.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace RealTime.DsM

variable {m : ℝ}

/-! ### Late times -/

/-- The distance of `β` near `A` to the half-line `[0, ∞)`, uniformly. -/
lemma ray_low {A : ℂ} (hA : -A ∈ Complex.slitPlane) : ∃ R > 0, ∃ δ > 0, ∀ β ∈ Metric.ball A R, ∀ x : ℝ, 0 ≤ x → δ * (1 + x) ≤ ‖(x : ℂ) - β‖ := by
  obtain ⟨R, R0, R1, i, i0, hi⟩ : ∃ R > 0, R ≤ (1 : ℝ) ∧ ∃ i > 0, ∀ β ∈ Metric.ball A R, ∀ x : ℝ, 0 ≤ x → i ≤ ‖(x : ℂ) - β‖ := by
    rcases hA with h | h
    · rw [Complex.neg_re] at h
      refine ⟨min 1 (-A.re / 2), lt_min one_pos (by linarith), min_le_left _ _, -A.re / 2, by linarith, fun β hβ x hx => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hβ
      have a := (Complex.abs_re_le_norm (β - A)).trans (hβ.le.trans (min_le_right _ _))
      have b := (le_abs_self _).trans (Complex.abs_re_le_norm ((x : ℂ) - β))
      rw [Complex.sub_re] at a b
      rw [Complex.ofReal_re] at b
      linarith [(abs_le.1 a).2]
    · rw [Complex.neg_im, Ne, neg_eq_zero] at h
      have h := abs_pos.2 h
      refine ⟨min 1 (|A.im| / 2), lt_min one_pos (by linarith), min_le_left _ _, |A.im| / 2, by linarith, fun β hβ x _ => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hβ
      have a := (Complex.abs_im_le_norm (β - A)).trans (hβ.le.trans (min_le_right _ _))
      have b := Complex.abs_im_le_norm ((x : ℂ) - β)
      rw [Complex.sub_im] at a b
      rw [Complex.ofReal_im, zero_sub, abs_neg] at b
      have := abs_sub_abs_le_abs_sub A.im β.im
      rw [abs_sub_comm] at this; linarith
  set M := ‖A‖ + 1 with hM
  have M0 : 0 < M := by positivity
  refine ⟨R, R0, i / (1 + M + i), by positivity, fun β hβ x hx => ?_⟩
  have a := hi β hβ x hx
  have nb : ‖β‖ ≤ M := by
    rw [Metric.mem_ball, dist_eq_norm] at hβ
    have := norm_sub_norm_le β A; linarith
  have b : x - M ≤ ‖(x : ℂ) - β‖ := by
    have := norm_sub_norm_le (x : ℂ) β
    rw [Complex.norm_real, Real.norm_of_nonneg hx] at this; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1 + M), mul_le_mul_of_nonneg_left b i0.le]

lemma pos_mul_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (c : ℝ) : ((a : ℂ) * z) ^ (c : ℂ) = ((a ^ c : ℝ) : ℂ) * z ^ (c : ℂ) := by
  have a0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero a0 hz), Complex.log_ofReal_mul ha hz, add_mul, Complex.exp_add, Complex.ofReal_cpow ha.le, Complex.cpow_def_of_ne_zero a0, Complex.cpow_def_of_ne_zero hz, ← Complex.ofReal_log ha.le]

/-- The dominating function. -/
noncomputable def gL (k u : ℝ) : ℝ := Real.exp (k * u) * (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ)

lemma gL_int {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) : Integrable (gL k) := by
  have c0 : 0 < min k (3 / 2 - k) := lt_min k0 (by linarith)
  have cc : Continuous (gL k) := by
    unfold gL
    exact (by fun_prop : Continuous fun u : ℝ => Real.exp (k * u)).mul ((by fun_prop : Continuous fun u : ℝ => 1 + Real.exp u / 2).rpow_const fun u => Or.inl (by positivity))
  refine ((exp_abs_int c0).const_mul (2 ^ (3 / 2 : ℝ))).mono' cc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have e0 := Real.exp_pos u
  have t1 : 1 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  rw [Real.norm_of_nonneg (by unfold gL; positivity)]
  unfold gL
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    have a : (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc _ ≤ Real.exp (k * u) * 1 := by gcongr
      _ ≤ 1 * Real.exp (-min k (3 / 2 - k) * -u) := by rw [mul_one, one_mul]; exact Real.exp_le_exp.2 (by nlinarith [min_le_left k (3 / 2 - k)])
      _ ≤ _ := by gcongr
  · rw [abs_of_nonneg h]
    have a : (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ) ≤ (Real.exp u / 2) ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have b : (Real.exp u / 2) ^ (-(3 / 2) : ℝ) = 2 ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2) * u) := by
      rw [Real.div_rpow e0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_mul, div_inv_eq_mul, mul_comm]; congr 2; ring
    calc _ ≤ Real.exp (k * u) * (2 ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2) * u)) := by rw [← b]; gcongr
      _ = 2 ^ (3 / 2 : ℝ) * Real.exp (k * u + -(3 / 2) * u) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; nlinarith [min_le_right k (3 / 2 - k)]

/-- `cosh (u + s)` in units of `e^s`. -/
noncomputable def xs (s u : ℝ) : ℝ := (Real.exp u + Real.exp (-u - 2 * s)) / 2

lemma xs_cosh (s u : ℝ) : Real.cosh (u + s) = Real.exp s * xs s u := by
  rw [Real.cosh_eq, xs, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; congr 3 <;> ring

lemma xs_low (s u : ℝ) : Real.exp u / 2 ≤ xs s u := by unfold xs; linarith [Real.exp_pos (-u - 2 * s)]

lemma xs_bd {δ : ℝ} (d : 0 < δ) {β : ℂ} (h : ∀ x : ℝ, 0 ≤ x → δ * (1 + x) ≤ ‖(x : ℂ) - β‖) (k s u : ℝ) :
    Real.exp (k * u) * ‖(xs s u : ℂ) - β‖ ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(3 / 2) : ℝ) * gL k u := by
  have e0 := Real.exp_pos u
  have l := xs_low s u
  have a : ‖(xs s u : ℂ) - β‖ ^ (-(3 / 2) : ℝ) ≤ (δ * (1 + Real.exp u / 2)) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ((mul_le_mul_of_nonneg_left (by linarith) d.le).trans (h _ (by linarith))) (by norm_num)
  rw [Real.mul_rpow d.le (by positivity)] at a
  unfold gL
  calc _ ≤ Real.exp (k * u) * (δ ^ (-(3 / 2) : ℝ) * (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ)) := by gcongr
    _ = _ := by ring

lemma base_ne {δ : ℝ} (d : 0 < δ) {β : ℂ} (h : ∀ x : ℝ, 0 ≤ x → δ * (1 + x) ≤ ‖(x : ℂ) - β‖) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) - β ≠ 0 := by
  rw [← norm_pos_iff]; exact (by positivity : 0 < δ * (1 + x)).trans_le (h x hx)

/-- Substitution in the integral over the rapidity. -/
lemma late_sub {δ : ℝ} (d : 0 < δ) {b : ℂ} {s : ℝ} (h : ∀ x : ℝ, 0 ≤ x → δ * (1 + x) ≤ ‖(x : ℂ) - (Real.exp (-s) : ℂ) * b‖) (u : ℝ) :
    ((Real.cosh (u + s) : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) = ((Real.exp (-(3 / 2) * s) : ℝ) : ℂ) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b) ^ ((-(3 / 2) : ℝ) : ℂ) := by
  have e : (Real.cosh (u + s) : ℂ) - b = (Real.exp s : ℂ) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b) := by
    have : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    rw [xs_cosh]; push_cast at this ⊢; linear_combination b * this
  rw [e, pos_mul_cpow (Real.exp_pos s) (base_ne d h ((by positivity : 0 ≤ Real.exp u / 2).trans (xs_low s u))), ← Real.exp_mul, mul_comm s]

/-- **The bound at late times.** -/
theorem FM_late_le {k : ℝ} (hk : kap m < k) (k1 : k < 3 / 2) {b : ℝ → ℂ} {A : ℂ} (hA : -A ∈ Complex.slitPlane) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) :
    ∃ C : ℝ, ∀ᶠ s in atTop, ‖FM m (b s)‖ ≤ C * Real.exp (-((3 / 2 - k) * s)) := by
  obtain ⟨R, R0, δ, d, low⟩ := ray_low hA
  have k0 : 0 < k := (kap_nonneg m).trans_lt hk
  have gi := gL_int k0 k1
  refine ⟨C3 * (δ ^ (-(3 / 2) : ℝ) * ∫ u, gL k u), (hb.eventually (Metric.ball_mem_nhds A R0)).mono fun s hs => ?_⟩
  have h := low _ hs
  have b1 : ∀ u, Real.exp (k * (u + s)) * ‖((Real.cosh (u + s) : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤ Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * gL k u) := fun u => by
    rw [late_sub d h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_real]
    calc _ = Real.exp (-((3 / 2 - k) * s)) * (Real.exp (k * u) * ‖(xs s u : ℂ) - (Real.exp (-s) : ℂ) * b s‖ ^ (-(3 / 2) : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (xs_bd d h k s u) (Real.exp_pos _).le
  have i1 : Integrable fun t : ℝ => Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * gL k (t - s)) := ((gi.comp_sub_right s).const_mul _).const_mul _
  have i2 : Integrable fun t : ℝ => Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * gL k (-t - s)) := by
    have := i1.comp_neg; exact this
  have b2 : ∀ t : ℝ, ‖(cM m t : ℂ) * ((Real.cosh t : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤
      (Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * gL k (t - s)) + Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * gL k (-t - s))) / 2 := fun t => by
    have c1 := b1 (t - s)
    have c2 := b1 (-t - s)
    rw [sub_add_cancel] at c1 c2
    rw [Real.cosh_neg] at c2
    have q := (cM_le m t).trans (show Real.cosh (kap m * t) ≤ Real.cosh (k * t) by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (kap_nonneg m), abs_of_pos k0]; exact mul_le_mul_of_nonneg_right hk.le (abs_nonneg t))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have n := norm_nonneg (((Real.cosh t : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ))
    have q' := mul_le_mul_of_nonneg_right q n
    rw [Real.cosh_eq (k * t)] at q'
    rw [show k * -t = -(k * t) by ring] at c2
    linarith
  have := norm_integral_le_of_norm_le ((i1.add i2).div_const 2) (ae_of_all _ b2)
  rw [integral_div] at this
  simp only [Pi.add_apply] at this
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_sub_right_eq_self (gL k) s,
    show ∫ t : ℝ, gL k (-t - s) = ∫ u, gL k u by rw [← integral_sub_right_eq_self (gL k) s, ← integral_neg_eq_self (fun t => gL k (t - s))]] at this
  unfold FM Ia
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg C3_pos.le]
  calc _ ≤ C3 * _ := mul_le_mul_of_nonneg_left this C3_pos.le
    _ = _ := by ring

lemma cpc {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) (c : ℂ) (h : ∀ x, f x ∈ Complex.slitPlane) : Continuous fun x => f x ^ c :=
  continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := fun z : ℂ => z ^ c) (continuousAt_cpow_const (h x)) hf.continuousAt

/-- The limit integral. -/
noncomputable def JL (k : ℝ) (w : ℂ) : ℂ := ∫ u : ℝ, (Real.exp (k * u) : ℂ) * ((Real.exp u / 2 : ℝ) + w) ^ ((-(3 / 2) : ℝ) : ℂ)

lemma ray_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ∈ Complex.slitPlane := by
  rcases hw with h | h
  · left; rw [Complex.add_re, Complex.ofReal_re]; linarith
  · right; rwa [Complex.add_im, Complex.ofReal_im, zero_add]

lemma JL_cont (k : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) : Continuous fun u : ℝ => (Real.exp (k * u) : ℂ) * ((Real.exp u / 2 : ℝ) + w) ^ ((-(3 / 2) : ℝ) : ℂ) :=
  (by fun_prop : Continuous fun u : ℝ => (Real.exp (k * u) : ℂ)).mul (cpc (by fun_prop : Continuous fun u : ℝ => ((Real.exp u / 2 : ℝ) : ℂ) + w) _ fun u => ray_slit hw (by positivity))

lemma xs_cont (s : ℝ) : Continuous (xs s) := by unfold xs; fun_prop

/-- **The limit at late times**, first form. -/
theorem late_lim {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) {b : ℝ → ℂ} {A : ℂ} (hA : -A ∈ Complex.slitPlane) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) :
    Tendsto (fun s => (Real.exp ((3 / 2 - k) * s) : ℂ) * ∫ t : ℝ, (Real.cosh (k * t) : ℂ) * ((Real.cosh t : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ)) atTop (𝓝 (JL k (-A))) := by
  obtain ⟨R, R0, δ, d, low⟩ := ray_low hA
  have gi := gL_int k0 k1
  have ev := hb.eventually (Metric.ball_mem_nhds A R0)
  have sl : ∀ {β : ℂ}, β ∈ Metric.ball A R → ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, x < y → (y : ℂ) - β ∈ Complex.slitPlane := fun {β} hβ x hx y hy => by
    by_contra n
    rw [Complex.mem_slitPlane_iff, not_or, not_not, not_lt] at n
    have q := low β hβ β.re (by have := n.1; rw [Complex.sub_re, Complex.ofReal_re] at this; linarith)
    have e : (β.re : ℂ) - β = 0 := by
      have := n.2; rw [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at this
      apply Complex.ext <;> simp [this]
    rw [e, norm_zero] at q
    have : 0 ≤ β.re := by have := n.1; rw [Complex.sub_re, Complex.ofReal_re] at this; linarith
    nlinarith
  have main : Tendsto (fun s => ∫ u : ℝ, (Real.exp (k * u) : ℂ) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b s) ^ ((-(3 / 2) : ℝ) : ℂ)) atTop (𝓝 (JL k (-A))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => δ ^ (-(3 / 2) : ℝ) * gL k u) ?_ ?_ (gi.const_mul _) (ae_of_all _ fun u => ?_)
    · filter_upwards [ev] with s hs
      refine Continuous.aestronglyMeasurable ((by fun_prop : Continuous fun u : ℝ => (Real.exp (k * u) : ℂ)).mul ?_)
      refine cpc ((Complex.continuous_ofReal.comp (xs_cont s)).sub continuous_const) _ fun u => ?_
      exact sl hs 0 le_rfl _ ((by positivity : 0 < Real.exp u / 2).trans_le (xs_low s u))
    · filter_upwards [ev] with s hs
      refine ae_of_all _ fun u => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_real]
      exact xs_bd d (low _ hs) k s u
    · refine tendsto_const_nhds.mul ?_
      have t1 : Tendsto (fun s => xs s u) atTop (𝓝 (Real.exp u / 2)) := by
        have : Tendsto (fun s : ℝ => Real.exp (-u - 2 * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (by
          have := tendsto_atBot_add_const_left atTop (-u) (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop (two_pos : (0 : ℝ) < 2)))
          exact this)
        have := (this.const_add (Real.exp u)).div_const 2
        rw [add_zero] at this; exact this
      have t2 : Tendsto (fun s => (xs s u : ℂ) - (Real.exp (-s) : ℂ) * b s) atTop (𝓝 (((Real.exp u / 2 : ℝ) : ℂ) + -A)) := by
        rw [← sub_eq_add_neg]; exact ((Complex.continuous_ofReal.tendsto _).comp t1).sub hb
      exact (continuousAt_cpow_const (ray_slit hA (by positivity))).tendsto.comp t2
  refine main.congr' ?_
  filter_upwards [ev] with s hs
  have h := low _ hs
  set G : ℝ → ℂ := fun t => (Real.exp (k * t) : ℂ) * ((Real.cosh t : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ) with hG
  have Gs : ∀ u, G (u + s) = (Real.exp (-((3 / 2 - k) * s)) : ℂ) * ((Real.exp (k * u) : ℂ) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b s) ^ ((-(3 / 2) : ℝ) : ℂ)) := fun u => by
    simp only [hG]
    rw [late_sub d h, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]; congr 3; ring_nf
  have Gi : Integrable G := by
    have c : Continuous fun u : ℝ => (Real.exp (k * u) : ℂ) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b s) ^ ((-(3 / 2) : ℝ) : ℂ) :=
      (by fun_prop : Continuous fun u : ℝ => (Real.exp (k * u) : ℂ)).mul (cpc ((Complex.continuous_ofReal.comp (xs_cont s)).sub continuous_const) _ fun u =>
        sl hs 0 le_rfl _ ((by positivity : 0 < Real.exp u / 2).trans_le (xs_low s u)))
    have i : Integrable fun u => G (u + s) := by
      simp only [Gs]
      refine ((gi.const_mul (δ ^ (-(3 / 2) : ℝ))).mono' c.aestronglyMeasurable (ae_of_all _ fun u => ?_)).const_mul _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_real]
      exact xs_bd d h k s u
    have := i.comp_sub_right s
    simpa using this
  have e1 : ∫ t : ℝ, (Real.cosh (k * t) : ℂ) * ((Real.cosh t : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ) = ∫ t, G t := by
    have e : ∀ t : ℝ, (Real.cosh (k * t) : ℂ) * ((Real.cosh t : ℂ) - b s) ^ ((-(3 / 2) : ℝ) : ℂ) = (G t + G (-t)) / 2 := fun t => by
      simp only [hG, Real.cosh_neg]
      rw [Real.cosh_eq (k * t), show k * -t = -(k * t) by ring]; push_cast; ring
    simp only [e]
    rw [integral_div, integral_add Gi Gi.comp_neg, integral_neg_eq_self]; ring
  rw [e1, ← integral_add_right_eq_self G s]
  simp only [Gs]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The constant at late times, for `M² < 9/4`. -/
noncomputable def cJ (k : ℝ) : ℝ := ∫ u : ℝ, Real.exp (k * u) * (Real.exp u / 2 + 1) ^ (-(3 / 2) : ℝ)

lemma cJ_pos {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) : 0 < cJ k := by
  have i : Integrable fun u : ℝ => Real.exp (k * u) * (Real.exp u / 2 + 1) ^ (-(3 / 2) : ℝ) := (gL_int k0 k1).congr (ae_of_all _ fun u => by simp only [gL, add_comm])
  refine (integral_pos_iff_support_of_nonneg (fun u => by positivity) i).2 ?_
  have : Function.support (fun u : ℝ => Real.exp (k * u) * (Real.exp u / 2 + 1) ^ (-(3 / 2) : ℝ)) = Set.univ := Set.eq_univ_of_forall fun u => (by positivity : 0 < Real.exp (k * u) * (Real.exp u / 2 + 1) ^ (-(3 / 2) : ℝ)).ne'
  rw [this]; simp

lemma JL_pos (k : ℝ) {a : ℝ} (ha : 0 < a) : JL k a = ((cJ k * a ^ (k - 3 / 2) : ℝ) : ℂ) := by
  have e : ∀ u : ℝ, (Real.exp (k * u) : ℂ) * ((Real.exp u / 2 : ℝ) + (a : ℂ)) ^ ((-(3 / 2) : ℝ) : ℂ) = ((Real.exp (k * u) * (Real.exp u / 2 + a) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := fun u => by
    rw [← Complex.ofReal_add, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul]
  unfold JL cJ
  simp only [e]
  rw [integral_complex_ofReal, ← integral_mul_const, ← integral_add_right_eq_self _ (Real.log a)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [Real.exp_add, Real.exp_log ha, mul_add, Real.exp_add, show Real.exp (k * Real.log a) = a ^ k by rw [Real.rpow_def_of_pos ha, mul_comm], show Real.exp u * a / 2 + a = (Real.exp u / 2 + 1) * a by ring,
    Real.mul_rpow (by positivity) ha.le, sub_eq_add_neg, Real.rpow_add ha]; ring

lemma JL_holo {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) : DifferentiableOn ℂ (JL k) Complex.slitPlane := by
  refine holo_int (fun w hw => (JL_cont k hw).aestronglyMeasurable) (fun u w hw => ?_) fun w0 h0 => ?_
  · have : DifferentiableAt ℂ (fun w : ℂ => ((Real.exp u / 2 : ℝ) : ℂ) + w) w := by fun_prop
    exact ((this.cpow_const (ray_slit hw (by positivity))).const_mul _).differentiableWithinAt
  · obtain ⟨R, R0, δ, d, low⟩ := ray_low (A := -w0) (by rwa [neg_neg])
    obtain ⟨R', R0', hR'⟩ := Metric.isOpen_iff.1 Complex.isOpen_slitPlane w0 h0
    refine ⟨min R R', lt_min R0 R0', _, (gL_int k0 k1).const_mul (δ ^ (-(3 / 2) : ℝ)), fun w hw => hR' (Metric.ball_subset_ball (min_le_right _ _) hw), fun w hw u => ?_⟩
    have hw' : -w ∈ Metric.ball (-w0) R := by
      have := Metric.ball_subset_ball (min_le_left R R') hw
      rw [Metric.mem_ball, dist_eq_norm] at this ⊢
      rwa [neg_sub_neg, norm_sub_rev]
    have l := low _ hw' (Real.exp u / 2) (by positivity)
    rw [sub_neg_eq_add] at l
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_real]
    have a := Real.rpow_le_rpow_of_nonpos (by positivity) l (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
    rw [Real.mul_rpow d.le (by positivity)] at a
    unfold gL
    calc _ ≤ Real.exp (k * u) * (δ ^ (-(3 / 2) : ℝ) * (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ)) := by gcongr
      _ = _ := by ring

/-- The limit integral in closed form. -/
theorem JL_eq {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) {w : ℂ} (hw : w ∈ Complex.slitPlane) : JL k w = cJ k * w ^ ((k - 3 / 2 : ℝ) : ℂ) := by
  have g : DifferentiableOn ℂ (fun w : ℂ => (cJ k : ℂ) * w ^ ((k - 3 / 2 : ℝ) : ℂ)) Complex.slitPlane := fun w hw =>
    ((differentiableAt_id.cpow_const hw).const_mul _).differentiableWithinAt
  have fr : ∃ᶠ z in 𝓝[≠] (1 : ℂ), JL k z = cJ k * z ^ ((k - 3 / 2 : ℝ) : ℂ) := by
    have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : x ≠ 1 := hx
        exact fun q => hx (Complex.ofReal_eq_one.1 q)
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1))] with x hx
    rw [JL_pos k hx, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hx)]
  exact ((JL_holo k0 k1).analyticOnNhd Complex.isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq (g.analyticOnNhd Complex.isOpen_slitPlane)
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected Complex.one_mem_slitPlane fr hw

/-- **The two-point function at late times.** -/
theorem FM_late (h0 : 0 < m) (h1 : m < 9 / 4) {b : ℝ → ℂ} {A : ℂ} (hA : -A ∈ Complex.slitPlane) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) :
    Tendsto (fun s => (Real.exp ((3 / 2 - kap m) * s) : ℂ) * FM m (b s)) atTop (𝓝 (((C3 * cJ (kap m) : ℝ) : ℂ) * (-A) ^ ((-(3 / 2 - kap m) : ℝ) : ℂ))) := by
  have k0 : 0 < kap m := Real.sqrt_pos.2 (by linarith)
  have k1 := kap_lt h0
  have c : ∀ t : ℝ, cM m t = Real.cosh (kap m * t) := fun t => by unfold cM; rw [ite_eq_left h1.le]; rfl
  have f : ∀ b, FM m b = C3 * ∫ t : ℝ, (Real.cosh (kap m * t) : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) := fun b => by unfold FM Ia; simp only [c]
  clear c
  generalize kap m = k at *
  have e : k - 3 / 2 = -(3 / 2 - k) := by ring
  have t := (late_lim k0 k1 hA hb).const_mul (C3 : ℂ)
  rw [JL_eq k0 k1 hA, ← mul_assoc, ← Complex.ofReal_mul, e] at t
  refine t.congr fun s => ?_
  rw [f, mul_left_comm]

end RealTime.DsM
