import DSTriviality.QuarticLimit
import DSTriviality.GaussLimit

/-!
# The last step of the main theorem of `small_coupling_revised.tex` (Section `sec:three`), on the torus

* `Rg.lat_law` : the abstract limit theorem. `P_n` are laws on `ℝ` with density `Z_n w_n` on
  `|y| ≤ R_n → ∞`, `w_n → w` pointwise with a common integrable bound, and tails that vanish with all
  moments. Then `∫ f dP_n → ∫ f w / ∫ w` for all measurable `f` of polynomial growth.
* `Rg.lat_final` : the case `κ_a → κ < ∞`. The density of `y` on `|y| ≤ R_n` is proportional to
  `exp[-v_n y⁴/4 - b_n y²/2] J_n(y) (1 + e_n(y))` (this is (dens), `b_n = v κ_a`), with `v_n → v > 0`,
  `b_n → b`, `|log J_n(y) - log J_n(0)| ≤ ε_n (1 + y⁴)` on `|y| ≤ R_n` (Lemma `lem:J`), `|e_n| ≤ ε_n → 0`.
  Then `∫ f dP_n → ⟨f⟩`, the mean with density `∝ exp[-v y⁴/4 - b y²/2]`, for every `f` of polynomial
  growth: convergence in law and of all moments (`Rg.lat_final_law`).
* `Rg.lat_final_gauss` : the case `κ_a → ∞`, for the variable `u = b_n^(1/2) y`, whose density is
  proportional to `exp[-a_n u⁴/4 - u²/2] J_n (1 + e_n)`, `a_n = v_n/b_n² → 0`, with
  `|log J_n - log J_n(0)| ≤ ε_n (1 + a_n u⁴)`: the limit is `N(0,1)`, with all moments.

HYPOTHESES: (dens), Lemma `lem:J` and the tail (tail) in the form `∫_(|y|>R_n) y^(2k) dP_n → 0`; the last
is derived from Newman's inequality in `RgLat12`. The step from the law of `y` to that of `Y` and to the
infinite lattice is not here.
-/

open MeasureTheory Filter Topology Set
open DSTriviality DSTriviality.PhiFour

namespace Rg

/-- `[-R,R]`. -/
abbrev lat_I (R : ℝ) : Set ℝ := Icc (-R) R

theorem lat_law {P : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P n)] {R Z : ℕ → ℝ} {w : ℕ → ℝ → ℝ} {w' D : ℝ → ℝ}
    (hR : Tendsto R atTop atTop) (Z0 : ∀ n, 0 ≤ Z n)
    (mw : ∀ n, Measurable (w n)) (w0 : ∀ n, ∀ y ∈ lat_I (R n), 0 ≤ w n y)
    (hP : ∀ n, (P n).restrict (lat_I (R n)) =
      (volume.restrict (lat_I (R n))).withDensity fun y => ENNReal.ofReal (Z n * w n y))
    (hlim : ∀ y, Tendsto (fun n => w n y) atTop (𝓝 (w' y)))
    (hD : ∀ᶠ n in atTop, ∀ y ∈ lat_I (R n), w n y ≤ D y)
    (iD : ∀ k : ℕ, Integrable fun y : ℝ => (1 + y ^ (2 * k)) * D y) (hpos : 0 < ∫ y, w' y)
    (im : ∀ n, ∀ k : ℕ, Integrable (fun y : ℝ => y ^ (2 * k)) (P n))
    (ht : ∀ k : ℕ, Tendsto (fun n => ∫ y in (lat_I (R n))ᶜ, y ^ (2 * k) ∂(P n)) atTop (𝓝 0))
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} {k : ℕ} (hf : ∀ y, |f y| ≤ C * (1 + y ^ (2 * k))) :
    Tendsto (fun n => ∫ y, f y ∂(P n)) atTop (𝓝 ((∫ y, f y * w' y) / ∫ y, w' y)) := by
  have mI : ∀ n, MeasurableSet (lat_I (R n)) := fun n => measurableSet_Icc
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hf 0)
    have e : (0:ℝ) < 1 + 0 ^ (2 * k) := by positivity
    exact nonneg_of_mul_nonneg_left this e
  -- integrals over the window
  have inside : ∀ n, ∀ g : ℝ → ℝ, ∫ y in lat_I (R n), g y ∂(P n) =
      Z n * ∫ y, (lat_I (R n)).indicator (fun y => g y * w n y) y := by
    intro n g
    rw [hP n, integral_withDensity_eq_integral_toReal_smul (by have := mw n; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_indicator (mI n), ← integral_const_mul]
    refine setIntegral_congr_fun (mI n) fun y hy => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (Z0 n) (w0 n y hy)), smul_eq_mul]; ring
  have D0 : ∀ y, 0 ≤ D y := fun y => by
    obtain ⟨n, h1, h2⟩ := ((hR.eventually_ge_atTop |y|).and hD).exists
    have hy : y ∈ lat_I (R n) := abs_le.1 h1
    exact (w0 n y hy).trans (h2 y hy)
  -- the limit of the window integrals
  have lim : ∀ g : ℝ → ℝ, Measurable g → ∀ C' : ℝ, ∀ j : ℕ, (∀ y, |g y| ≤ C' * (1 + y ^ (2 * j))) →
      Tendsto (fun n => ∫ y, (lat_I (R n)).indicator (fun y => g y * w n y) y) atTop (𝓝 (∫ y, g y * w' y)) := by
    intro g mg C' j hg
    refine tendsto_integral_filter_of_dominated_convergence (fun y => C' * ((1 + y ^ (2 * j)) * D y))
      (Eventually.of_forall fun n => ((mg.mul (mw n)).indicator (mI n)).aestronglyMeasurable) ?_
      ((iD j).const_mul C') (ae_of_all _ fun y => ?_)
    · filter_upwards [hD] with n hn
      refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ lat_I (R n)
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n y hy), ← mul_assoc]
        exact mul_le_mul (hg y) (hn y hy) (w0 n y hy) ((abs_nonneg _).trans (hg y))
      · rw [indicator_of_notMem hy, norm_zero]
        rw [← mul_assoc]
        exact mul_nonneg ((abs_nonneg _).trans (hg y)) (D0 y)
    · have h1 : ∀ᶠ n in atTop, (lat_I (R n)).indicator (fun y => g y * w n y) y = g y * w n y := by
        filter_upwards [hR.eventually_ge_atTop |y|] with n hn
        exact indicator_of_mem (abs_le.1 hn) _
      exact ((hlim y).const_mul (g y)).congr' (h1.mono fun n h => h.symm)
  -- the tails
  have tl : ∀ g : ℝ → ℝ, Measurable g → ∀ C' : ℝ, ∀ j : ℕ, 0 ≤ C' → (∀ y, |g y| ≤ C' * (1 + y ^ (2 * j))) →
      (∀ n, Integrable g (P n)) ∧ Tendsto (fun n => ∫ y in (lat_I (R n))ᶜ, g y ∂(P n)) atTop (𝓝 0) := by
    intro g mg C' j C0' hg
    have ib : ∀ n, Integrable (fun y : ℝ => C' * (1 + y ^ (2 * j))) (P n) := fun n =>
      ((integrable_const 1).add (im n j)).const_mul C'
    refine ⟨fun n => (ib n).mono' mg.aestronglyMeasurable (ae_of_all _ hg), ?_⟩
    have u : Tendsto (fun n => C' * ((∫ y in (lat_I (R n))ᶜ, y ^ (2 * 0) ∂(P n))
        + ∫ y in (lat_I (R n))ᶜ, y ^ (2 * j) ∂(P n))) atTop (𝓝 0) := by
      simpa using ((ht 0).add (ht j)).const_mul C'
    refine squeeze_zero_norm (fun n => ?_) u
    refine (norm_integral_le_of_norm_le (ib n).integrableOn (ae_of_all _ hg)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const _) (im n j).integrableOn]
    simp
  -- normalisation
  have h1 := lim (fun _ => 1) measurable_const 1 0 (fun y => by norm_num)
  have t1 := (tl (fun _ => 1) measurable_const 1 0 zero_le_one (fun y => by norm_num)).2
  simp only [one_mul] at h1
  have nz : Tendsto (fun n => Z n * ∫ y, (lat_I (R n)).indicator (fun y => w n y) y) atTop (𝓝 1) := by
    have : ∀ n, Z n * ∫ y, (lat_I (R n)).indicator (fun y => w n y) y =
        1 - ∫ y in (lat_I (R n))ᶜ, (1:ℝ) ∂(P n) := by
      intro n
      have a := inside n fun _ => 1
      simp only [one_mul] at a
      rw [← a, eq_sub_iff_add_eq, integral_add_compl (mI n) (integrable_const _)]
      simp
    simp only [this]
    simpa using t1.const_sub 1
  have hZ : Tendsto Z atTop (𝓝 (∫ y, w' y)⁻¹) := by
    have a := nz.mul (h1.inv₀ hpos.ne')
    rw [one_mul] at a
    refine a.congr' ?_
    filter_upwards [h1.eventually_ne hpos.ne'] with n hn
    rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
  have a := (hZ.mul (lim f mf C k hf)).add (tl f mf C k C0 hf).2
  rw [add_zero, inv_mul_eq_div] at a
  refine a.congr fun n => ?_
  rw [← inside n f, integral_add_compl (mI n) ((tl f mf C k C0 hf).1 n)]

theorem lat_pow_abs (k : ℕ) (y : ℝ) : |y ^ (2 * k)| = y ^ (2 * k) :=
  abs_of_nonneg (by rw [pow_mul]; positivity)

/-- **The last step, `κ_a → κ < ∞`.** -/
theorem lat_final {P : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P n)] {R Z v b ε : ℕ → ℝ}
    {J e : ℕ → ℝ → ℝ} {V c : ℝ} (hV : 0 < V)
    (hR : Tendsto R atTop atTop) (hv : Tendsto v atTop (𝓝 V)) (hb : Tendsto b atTop (𝓝 c))
    (hε : Tendsto ε atTop (𝓝 0)) (Z0 : ∀ n, 0 ≤ Z n)
    (mJ : ∀ n, Measurable (J n)) (me : ∀ n, Measurable (e n)) (J0 : ∀ n y, 0 < J n y)
    (hJ : ∀ n, ∀ y ∈ lat_I (R n), |Real.log (J n y) - Real.log (J n 0)| ≤ ε n * (1 + y ^ 4))
    (he : ∀ n, ∀ y ∈ lat_I (R n), |e n y| ≤ ε n) (he1 : ∀ n, ε n ≤ 1)
    (hP : ∀ n, (P n).restrict (lat_I (R n)) = (volume.restrict (lat_I (R n))).withDensity fun y =>
      ENNReal.ofReal (Z n * (Real.exp (-(v n * (y ^ 4 / 4)) - b n * (y ^ 2 / 2)) * J n y * (1 + e n y))))
    (im : ∀ n, ∀ k : ℕ, Integrable (fun y : ℝ => y ^ (2 * k)) (P n))
    (ht : ∀ k : ℕ, Tendsto (fun n => ∫ y in (lat_I (R n))ᶜ, y ^ (2 * k) ∂(P n)) atTop (𝓝 0))
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} {k : ℕ} (hf : ∀ y, |f y| ≤ C * (1 + y ^ (2 * k))) :
    Tendsto (fun n => ∫ y, f y ∂(P n)) atTop (𝓝 (qav V c f)) := by
  set w : ℕ → ℝ → ℝ := fun n y =>
    Real.exp (-(v n * (y ^ 4 / 4)) - b n * (y ^ 2 / 2)) * (J n y / J n 0) * (1 + e n y) with hw
  have hratio : ∀ n y, J n y / J n 0 = Real.exp (Real.log (J n y) - Real.log (J n 0)) := fun n y => by
    rw [Real.exp_sub, Real.exp_log (J0 n y), Real.exp_log (J0 n 0)]
  have p4 : ∀ y : ℝ, 0 ≤ y ^ 4 := fun y => by positivity
  have ylim : ∀ y : ℝ, ∀ᶠ n in atTop, y ∈ lat_I (R n) := fun y => by
    filter_upwards [hR.eventually_ge_atTop |y|] with n hn
    exact abs_le.1 hn
  have key := lat_law (P := P) (R := R) (Z := fun n => Z n * J n 0) (w := w) (w' := QuarticLaw.q V c)
    (D := fun y => 2 * Real.exp 1 * QuarticLaw.q (V / 4) (-(|c| + 1)) y) hR
    (fun n => mul_nonneg (Z0 n) (J0 n 0).le) (fun n => by have := mJ n; have := me n; fun_prop)
    (fun n y hy => by
      have h1 := (abs_le.1 (he n y hy)).1
      have h2 := he1 n
      have := J0 n y
      have := J0 n 0
      exact mul_nonneg (by positivity) (by linarith))
    (fun n => by
      rw [hP n]
      congr 1
      ext y
      congr 1
      have := (J0 n 0).ne'
      simp only [hw]
      field_simp)
    (fun y => by
      have l1 : Tendsto (fun n => Real.exp (-(v n * (y ^ 4 / 4)) - b n * (y ^ 2 / 2))) atTop
          (𝓝 (Real.exp (-(V * (y ^ 4 / 4)) - c * (y ^ 2 / 2)))) :=
        (Real.continuous_exp.tendsto _).comp ((hv.mul_const _).neg.sub (hb.mul_const _))
      have l2 : Tendsto (fun n => J n y / J n 0) atTop (𝓝 1) := by
        have a : Tendsto (fun n => Real.log (J n y) - Real.log (J n 0)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hε.mul_const (1 + y ^ 4))
          filter_upwards [ylim y] with n hn
          exact hJ n y hn
        have := (Real.continuous_exp.tendsto _).comp a
        rw [Real.exp_zero] at this
        exact this.congr fun n => (hratio n y).symm
      have l3 : Tendsto (fun n => 1 + e n y) atTop (𝓝 1) := by
        have a : Tendsto (fun n => e n y) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hε
          filter_upwards [ylim y] with n hn
          exact he n y hn
        simpa using a.const_add 1
      have := (l1.mul l2).mul l3
      rw [mul_one, mul_one] at this
      convert this using 2
      unfold QuarticLaw.q; congr 1; ring)
    (by
      filter_upwards [hv.eventually_const_le (show V / 2 < V by linarith),
        hε.eventually_le_const (show 0 < min 1 (V / 32) by positivity),
        hb.eventually_const_le (show -(|c| + 1) < c by linarith [neg_abs_le c])] with n h1 h2 h3 y hy
      have h4 : ε n ≤ 1 := h2.trans (min_le_left _ _)
      have h5 : ε n ≤ V / 32 := h2.trans (min_le_right _ _)
      have a1 := (abs_le.1 (hJ n y hy)).2
      have a2 := (abs_le.1 (he n y hy)).2
      simp only [hw]
      rw [hratio, ← Real.exp_add]
      have x1 : 1 + e n y ≤ 2 := by linarith
      have x2 : Real.exp (-(v n * (y ^ 4 / 4)) - b n * (y ^ 2 / 2) + (Real.log (J n y) - Real.log (J n 0))) ≤
          Real.exp 1 * QuarticLaw.q (V / 4) (-(|c| + 1)) y := by
        unfold QuarticLaw.q
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have b1 := mul_le_mul_of_nonneg_right h1 (p4 y)
        have b2 := mul_le_mul_of_nonneg_right h5 (p4 y)
        have b3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg y)
        have b4 := p4 y
        have b5 := mul_nonneg hV.le b4
        linarith
      calc _ ≤ (Real.exp 1 * QuarticLaw.q (V / 4) (-(|c| + 1)) y) * 2 :=
            mul_le_mul x2 x1 (by have := (abs_le.1 (he n y hy)).1; linarith) (by
              have := QuarticLaw.q_pos (V / 4) (-(|c| + 1)) y; positivity)
        _ = _ := by ring)
    (fun k => by
      have i1 := q_int1 (show 0 < V / 4 by positivity) (-(|c| + 1))
      have i2 := q_int (show 0 < V / 4 by positivity) (-(|c| + 1)) (by fun_prop) (gr_pow (2 * k))
      refine ((i1.add i2).const_mul (2 * Real.exp 1)).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply]; ring)
    (q_tot hV c) im ht mf hf
  exact key

/-- The same as convergence in law. -/
theorem lat_law_weak {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Tendsto (fun n => ∫ y, f y ∂(P n : Measure ℝ)) atTop (𝓝 (∫ y, f y ∂(Q : Measure ℝ)))) :
    Tendsto P atTop (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact fun g => h g g.continuous.measurable ⟨‖g‖, fun y => g.norm_coe_le_norm y⟩

/-- **The last step, `κ_a → ∞`**, for `u = (v κ_a)^(1/2) y`: `a_n = v_n/(v κ_a)² → 0`. -/
theorem lat_final_gauss {P : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P n)] {R Z a ε : ℕ → ℝ}
    {J e : ℕ → ℝ → ℝ} (hR : Tendsto R atTop atTop) (a0 : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) (Z0 : ∀ n, 0 ≤ Z n)
    (mJ : ∀ n, Measurable (J n)) (me : ∀ n, Measurable (e n)) (J0 : ∀ n y, 0 < J n y)
    (hJ : ∀ n, ∀ u ∈ lat_I (R n), |Real.log (J n u) - Real.log (J n 0)| ≤ ε n * (1 + a n * u ^ 4))
    (he : ∀ n, ∀ u ∈ lat_I (R n), |e n u| ≤ ε n) (he1 : ∀ n, ε n ≤ 1)
    (hP : ∀ n, (P n).restrict (lat_I (R n)) = (volume.restrict (lat_I (R n))).withDensity fun u =>
      ENNReal.ofReal (Z n * (Real.exp (-(a n * (u ^ 4 / 4)) - u ^ 2 / 2) * J n u * (1 + e n u))))
    (im : ∀ n, ∀ k : ℕ, Integrable (fun y : ℝ => y ^ (2 * k)) (P n))
    (ht : ∀ k : ℕ, Tendsto (fun n => ∫ y in (lat_I (R n))ᶜ, y ^ (2 * k) ∂(P n)) atTop (𝓝 0))
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} {k : ℕ} (hf : ∀ y, |f y| ≤ C * (1 + y ^ (2 * k))) :
    Tendsto (fun n => ∫ y, f y ∂(P n)) atTop (𝓝 (∫ u, f u ∂(ProbabilityTheory.gaussianReal 0 1))) := by
  set w : ℕ → ℝ → ℝ := fun n y =>
    Real.exp (-(a n * (y ^ 4 / 4)) - y ^ 2 / 2) * (J n y / J n 0) * (1 + e n y) with hw
  have hratio : ∀ n y, J n y / J n 0 = Real.exp (Real.log (J n y) - Real.log (J n 0)) := fun n y => by
    rw [Real.exp_sub, Real.exp_log (J0 n y), Real.exp_log (J0 n 0)]
  have p4 : ∀ y : ℝ, 0 ≤ y ^ 4 := fun y => by positivity
  have ylim : ∀ y : ℝ, ∀ᶠ n in atTop, y ∈ lat_I (R n) := fun y => by
    filter_upwards [hR.eventually_ge_atTop |y|] with n hn
    exact abs_le.1 hn
  have ig : ∀ j : ℕ, Integrable fun y : ℝ => y ^ (2 * j) * Real.exp (-(y ^ 2 / 2)) := fun j => by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (2 * j : ℕ))
      (by have : (0:ℝ) ≤ (2 * j : ℕ) := Nat.cast_nonneg _
          linarith)
    refine this.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Real.rpow_natCast]; congr 2; ring
  have pos : 0 < ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) := integral_exp_pos (by simpa using ig 0)
  have key := lat_law (P := P) (R := R) (Z := fun n => Z n * J n 0) (w := w)
    (w' := fun y => Real.exp (-(y ^ 2 / 2)))
    (D := fun y => 2 * Real.exp 1 * Real.exp (-(y ^ 2 / 2))) hR
    (fun n => mul_nonneg (Z0 n) (J0 n 0).le) (fun n => by have := mJ n; have := me n; fun_prop)
    (fun n y hy => by
      have h1 := (abs_le.1 (he n y hy)).1
      have h2 := he1 n
      have := J0 n y
      have := J0 n 0
      exact mul_nonneg (by positivity) (by linarith))
    (fun n => by
      rw [hP n]
      congr 1
      ext y
      congr 1
      have := (J0 n 0).ne'
      simp only [hw]
      field_simp)
    (fun y => by
      have l1 : Tendsto (fun n => Real.exp (-(a n * (y ^ 4 / 4)) - y ^ 2 / 2)) atTop
          (𝓝 (Real.exp (-(0 * (y ^ 4 / 4)) - y ^ 2 / 2))) :=
        (Real.continuous_exp.tendsto _).comp ((ha.mul_const _).neg.sub_const _)
      have l2 : Tendsto (fun n => J n y / J n 0) atTop (𝓝 1) := by
        have a : Tendsto (fun n => Real.log (J n y) - Real.log (J n 0)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hε.mul ((ha.mul_const (y ^ 4)).const_add 1))
          filter_upwards [ylim y] with n hn
          exact hJ n y hn
        have := (Real.continuous_exp.tendsto _).comp a
        rw [Real.exp_zero] at this
        exact this.congr fun n => (hratio n y).symm
      have l3 : Tendsto (fun n => 1 + e n y) atTop (𝓝 1) := by
        have a : Tendsto (fun n => e n y) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hε
          filter_upwards [ylim y] with n hn
          exact he n y hn
        simpa using a.const_add 1
      have := (l1.mul l2).mul l3
      rw [mul_one, mul_one] at this
      convert this using 2
      congr 1; ring)
    (by
      filter_upwards [hε.eventually_le_const (show (0:ℝ) < 1 / 4 by norm_num)] with n h2 y hy
      have a1 := (abs_le.1 (hJ n y hy)).2
      have a2 := (abs_le.1 (he n y hy)).2
      simp only [hw]
      rw [hratio, ← Real.exp_add]
      have x1 : 1 + e n y ≤ 2 := by linarith
      have x2 : Real.exp (-(a n * (y ^ 4 / 4)) - y ^ 2 / 2 + (Real.log (J n y) - Real.log (J n 0))) ≤
          Real.exp 1 * Real.exp (-(y ^ 2 / 2)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have b1 := mul_nonneg (a0 n) (p4 y)
        have b2 := mul_le_mul_of_nonneg_right h2 b1
        linarith
      calc _ ≤ (Real.exp 1 * Real.exp (-(y ^ 2 / 2))) * 2 :=
            mul_le_mul x2 x1 (by have := (abs_le.1 (he n y hy)).1; linarith) (by positivity)
        _ = _ := by ring)
    (fun k => by
      refine (((ig 0).add (ig k)).const_mul (2 * Real.exp 1)).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply, mul_zero, pow_zero]; ring)
    pos im ht mf hf
  convert key using 2
  -- the Gaussian density
  have gs : ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    have := integral_gaussian (1 / 2)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at this
    rw [← this]; congr 1; ext y; congr 1; ring
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num), gs, div_eq_inv_mul,
    ← integral_const_mul]
  congr 1; ext y
  simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  rw [neg_div]; ring

end Rg
