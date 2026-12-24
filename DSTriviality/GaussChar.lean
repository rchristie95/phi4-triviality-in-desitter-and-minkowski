module

public import DSTriviality.Vit

/-!
# Generating functions with non-negative arguments determine a Gaussian limit

`gauss_char`: let `X = ∑ k_x φ_x - p`, `Y = ∑ l_x φ_x - q`.  If `log ⟨exp(u X + v Y)⟩ → (A u² + 2 B u v + C v²)/2` for all `u, v ≥ 0`, then `⟨exp(i (X - Y))⟩ → exp(-(A - 2B + C)/2)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Complex

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open LeeYang (one one_nonneg)

universe u

section one
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (g : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) ν) (k l : ι → ℝ) (p q : ℝ)

/-- `u X + v Y`. -/
def xy (k l : ι → ℝ) (p q u v : ℝ) (φ : ι → ℝ) : ℝ := u * (lin k φ - p) + v * (lin l φ - q)

lemma xy_cont (u v : ℝ) : Continuous (xy k l p q u v) := by unfold xy lin; fun_prop

include g in
lemma xy_int (u v : ℝ) : Integrable (fun φ => Real.exp (xy k l p q u v φ)) ν := by
  have h := (g (∑ i, |(u • k + v • l) i|)).const_mul (Real.exp (-(u * p + v * q)))
  refine h.mono' (xy_cont k l p q u v).rexp.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := (le_abs_self _).trans (lin_one (u • k + v • l) φ)
  rw [lin_add, lin_smul, lin_smul] at this
  unfold xy; linarith

/-- The centred generating function. -/
noncomputable def gn (ν : Measure (ι → ℝ)) (k l : ι → ℝ) (p q u v : ℝ) : ℝ := ∫ φ, Real.exp (xy k l p q u v φ) ∂ν

lemma gn_eq (u v : ℝ) : gn ν k l p q u v = (∫ φ, Real.exp (lin (u • k + v • l) φ) ∂ν) * Real.exp (-(u * p + v * q)) := by
  unfold gn
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [← Real.exp_add, lin_add, lin_smul, lin_smul]; congr 1; unfold xy; ring

include g in
lemma gn_lg (u v : ℝ) : gn ν k l p q u v = Real.exp (lg ν (u • k + v • l) - (u * p + v * q)) := by
  have i := xy_int g k l 0 0 u v
  have e : (fun φ => Real.exp (xy k l 0 0 u v φ)) = fun φ => Real.exp (lin (u • k + v • l) φ) := by
    ext φ; rw [lin_add, lin_smul, lin_smul]; unfold xy; congr 1; ring
  rw [e] at i
  rw [gn_eq, sub_eq_add_neg, Real.exp_add]; unfold lg
  rw [Real.exp_log (integral_exp_pos i)]

/-- With complex arguments. -/
noncomputable def en (ν : Measure (ι → ℝ)) (k l : ι → ℝ) (p q : ℝ) (α β : ℂ) : ℂ :=
  Zc ν ((α • fun x => (k x : ℂ)) + β • fun x => (l x : ℂ)) * cexp (-(α * p + β * q))

lemma en_eq (α β : ℂ) : en ν k l p q α β = ∫ φ, cexp (α * ((lin k φ - p : ℝ) : ℂ) + β * ((lin l φ - q : ℝ) : ℂ)) ∂ν := by
  unfold en Zc
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [← Complex.exp_add, cl_add, cl_smul, cl_smul, cl_real, cl_real]; congr 1; push_cast; ring

lemma en_real (u v : ℝ) : en ν k l p q u v = (gn ν k l p q u v : ℂ) := by
  rw [en_eq]; unfold gn
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only; unfold xy; push_cast; rfl

lemma en_norm (α β : ℂ) : ‖en ν k l p q α β‖ ≤ gn ν k l p q α.re β.re := by
  rw [en_eq]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))
  simp only [Complex.norm_exp, add_re, re_mul_ofReal]; rfl

include g in
lemma en_diff1 (β : ℂ) : Differentiable ℂ fun α => en ν k l p q α β := by
  unfold en
  have := Zc_diff g (β • fun x => (l x : ℂ)) fun x => (k x : ℂ)
  simp only [add_comm (β • fun x => (l x : ℂ))] at this
  exact this.mul (by fun_prop)

include g in
lemma en_diff2 (α : ℂ) : Differentiable ℂ fun β => en ν k l p q α β := by
  unfold en
  exact (Zc_diff g (α • fun x => (k x : ℂ)) fun x => (l x : ℂ)).mul (by fun_prop)

include g in
lemma gn_le1 {u U : ℝ} (u0 : 0 ≤ u) (uU : u ≤ U) (v : ℝ) : gn ν k l p q u v ≤ gn ν k l p q 0 v + gn ν k l p q U v := by
  unfold gn
  rw [← integral_add (xy_int g k l p q 0 v) (xy_int g k l p q U v)]
  refine integral_mono (xy_int g k l p q u v) ((xy_int g k l p q 0 v).add (xy_int g k l p q U v)) fun φ => ?_
  dsimp only [Pi.add_apply]
  rcases le_total 0 (lin k φ - p) with h | h
  · have : Real.exp (xy k l p q u v φ) ≤ Real.exp (xy k l p q U v φ) := Real.exp_le_exp.2 (by unfold xy; linarith [mul_le_mul_of_nonneg_right uU h])
    linarith [Real.exp_pos (xy k l p q 0 v φ)]
  · have : Real.exp (xy k l p q u v φ) ≤ Real.exp (xy k l p q 0 v φ) := Real.exp_le_exp.2 (by unfold xy; linarith [mul_nonpos_of_nonneg_of_nonpos u0 h])
    linarith [Real.exp_pos (xy k l p q U v φ)]

lemma gn_swap (u v : ℝ) : gn ν k l p q u v = gn ν l k q p v u := by
  unfold gn xy; simp only [add_comm]

include g in
lemma gn_le2 {v U : ℝ} (v0 : 0 ≤ v) (vU : v ≤ U) (u : ℝ) : gn ν k l p q u v ≤ gn ν k l p q u 0 + gn ν k l p q u U := by
  simp only [gn_swap k l p q]; exact gn_le1 g l k q p v0 vU u

include g in
/-- Removing the tilt. -/
lemma untilt (a : ℝ) {η : ℝ} (e0 : 0 < η) :
    ‖en ν k l p q I (-I) - en ν k l p q (a + I) (a - I)‖ ≤ (η + (1 - 2 * gn ν k l p q a a + gn ν k l p q (2 * a) (2 * a)) / η) / 2 := by
  have i1 := xy_int g k l p q a a
  have i2 := xy_int g k l p q (2 * a) (2 * a)
  have I1 : ∀ α β : ℂ, Integrable (fun φ => cexp (α * ((lin k φ - p : ℝ) : ℂ) + β * ((lin l φ - q : ℝ) : ℂ))) ν := fun α β => by
    refine (xy_int g k l p q α.re β.re).mono' (by unfold lin; fun_prop) (ae_of_all _ fun φ => ?_)
    rw [Complex.norm_exp, add_re, re_mul_ofReal, re_mul_ofReal]; rfl
  rw [en_eq, en_eq, ← integral_sub (I1 _ _) (I1 _ _)]
  have R : ∫ φ, (η + (1 - 2 * Real.exp (xy k l p q a a φ) + Real.exp (xy k l p q (2 * a) (2 * a) φ)) / η) / 2 ∂ν = (η + (1 - 2 * gn ν k l p q a a + gn ν k l p q (2 * a) (2 * a)) / η) / 2 := by
    have j : Integrable (fun φ => 1 - 2 * Real.exp (xy k l p q a a φ)) ν := (integrable_const 1).sub (i1.const_mul 2)
    have j2 : Integrable (fun φ => 1 - 2 * Real.exp (xy k l p q a a φ) + Real.exp (xy k l p q (2 * a) (2 * a) φ)) ν := j.add i2
    rw [integral_div, integral_add (integrable_const _) (j2.div_const _), integral_div, integral_add j i2, integral_sub (integrable_const _) (i1.const_mul 2), integral_const_mul]
    simp [gn]
  rw [← R]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun φ => ?_)
  · have j : Integrable (fun φ => 1 - 2 * Real.exp (xy k l p q a a φ)) ν := (integrable_const 1).sub (i1.const_mul 2)
    exact (((integrable_const η).add ((j.add i2).div_const η))).div_const 2
  · set X := lin k φ - p
    set Y := lin l φ - q
    have e1 : cexp (I * (X : ℂ) + -I * (Y : ℂ)) - cexp ((a + I) * (X : ℂ) + (a - I) * (Y : ℂ)) = cexp (((X - Y : ℝ) : ℂ) * I) * ((1 - Real.exp (a * X + a * Y) : ℝ) : ℂ) := by
      push_cast
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> ring
    have e2 : xy k l p q a a φ = a * X + a * Y := rfl
    have e3 : Real.exp (xy k l p q (2 * a) (2 * a) φ) = Real.exp (a * X + a * Y) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; unfold xy; push_cast; ring
    rw [e1, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs, e2, e3]
    set E := Real.exp (a * X + a * Y)
    have : 0 ≤ (|1 - E| - η) ^ 2 / η := by positivity
    have h : (|1 - E| - η) ^ 2 / η = (1 - 2 * E + E ^ 2) / η + η - 2 * |1 - E| := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith

end one

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ν : ∀ n, Measure (ι n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)]

/-- A disc in the right half-plane. -/
lemma big_disc {α : ℂ} (h : 0 < α.re) : ∃ c : ℝ, 0 < c ∧ α ∈ ball (c:ℂ) c := by
  refine ⟨‖α‖ ^ 2 / (2 * α.re) + 1, by positivity, ?_⟩
  set c := ‖α‖ ^ 2 / (2 * α.re) + 1 with hc
  have c0 : 0 < c := by positivity
  rw [mem_ball, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 c0.le ?_
  have e : ‖α‖ ^ 2 = (c - 1) * (2 * α.re) := by rw [hc]; field_simp; ring
  rw [← normSq_eq_norm_sq, normSq_apply] at e ⊢
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  nlinarith

theorem gauss_char (g : ∀ n, ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (ν n)) (k l : ∀ n, ι n → ℝ) (p q : ℕ → ℝ) {A B C : ℝ}
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Tendsto (fun n => lg (ν n) (u • k n + v • l n) - (u * p n + v * q n)) atTop (𝓝 ((A * u ^ 2 + 2 * B * u * v + C * v ^ 2) / 2))) :
    Tendsto (fun n => en (ν n) (k n) (l n) (p n) (q n) I (-I)) atTop (𝓝 (cexp ((-(A - 2 * B + C) / 2 : ℝ)))) := by
  set T : ℂ → ℂ → ℂ := fun α β => cexp ((A * α ^ 2 + 2 * B * α * β + C * β ^ 2) / 2) with hT
  have hG : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Tendsto (fun n => gn (ν n) (k n) (l n) (p n) (q n) u v) atTop (𝓝 (Real.exp ((A * u ^ 2 + 2 * B * u * v + C * v ^ 2) / 2))) := fun u v u0 v0 => by
    simp only [gn_lg (g _)]; exact (Real.continuous_exp.tendsto _).comp (h u v u0 v0)
  have hE : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Tendsto (fun n => en (ν n) (k n) (l n) (p n) (q n) u v) atTop (𝓝 (T u v)) := fun u v u0 v0 => by
    simp only [en_real]
    have := (continuous_ofReal.tendsto _).comp (hG u v u0 v0)
    have e : T u v = ((Real.exp ((A * u ^ 2 + 2 * B * u * v + C * v ^ 2) / 2) : ℝ) : ℂ) := by simp only [hT]; push_cast; rfl
    rw [e]; exact this
  have s1 : ∀ v : ℝ, 0 ≤ v → ∀ α : ℂ, 0 < α.re → Tendsto (fun n => en (ν n) (k n) (l n) (p n) (q n) α v) atTop (𝓝 (T α v)) := fun v v0 α a0 => by
    obtain ⟨c, c0, hc⟩ := big_disc a0
    have Tc : Continuous fun z => T z v := by simp only [hT]; fun_prop
    obtain ⟨D, hD⟩ := (isCompact_closedBall (c:ℂ) c).exists_bound_of_continuousOn Tc.continuousOn
    rw [← tendsto_sub_nhds_zero_iff]
    refine vit (d := fun n z => en (ν n) (k n) (l n) (p n) (q n) z v - T z v) (ρ := c)
      (C := Real.exp ((A * 0 ^ 2 + 2 * B * 0 * v + C * v ^ 2) / 2) + 1 + (Real.exp ((A * (2 * c) ^ 2 + 2 * B * (2 * c) * v + C * v ^ 2) / 2) + 1) + D) ?_ (fun t t0 t1 => ?_) hc
    · filter_upwards [(hG 0 v le_rfl v0).eventually_le_const (lt_add_one _), (hG (2 * c) v (by positivity) v0).eventually_le_const (lt_add_one _)] with n h1 h2
      refine ⟨((en_diff1 (g n) _ _ _ _ _).sub (by simp only [hT]; fun_prop)).differentiableOn, fun z hz => (norm_sub_le _ _).trans (add_le_add ?_ (hD z (ball_subset_closedBall hz)))⟩
      have b := (abs_re_le_norm (z - c)).trans_lt (by rw [← dist_eq_norm]; exact hz)
      rw [sub_re, ofReal_re, abs_lt] at b
      refine (en_norm _ _ _ _ _ _).trans ?_
      rw [ofReal_re]
      exact (gn_le1 (g n) _ _ _ _ (by linarith [b.1]) (by linarith [b.2]) v).trans (add_le_add h1 h2)
    · rw [tendsto_sub_nhds_zero_iff]; exact hE t v (by linarith) v0
  have s2 : ∀ α : ℂ, 0 < α.re → ∀ β : ℂ, 0 < β.re → Tendsto (fun n => en (ν n) (k n) (l n) (p n) (q n) α β) atTop (𝓝 (T α β)) := fun α a0 β b0 => by
    obtain ⟨c, c0, hc⟩ := big_disc b0
    have Tc : Continuous fun z => T α z := by simp only [hT]; fun_prop
    obtain ⟨D, hD⟩ := (isCompact_closedBall (c:ℂ) c).exists_bound_of_continuousOn Tc.continuousOn
    rw [← tendsto_sub_nhds_zero_iff]
    refine vit (d := fun n z => en (ν n) (k n) (l n) (p n) (q n) α z - T α z) (ρ := c)
      (C := Real.exp ((A * α.re ^ 2 + 2 * B * α.re * 0 + C * 0 ^ 2) / 2) + 1 + (Real.exp ((A * α.re ^ 2 + 2 * B * α.re * (2 * c) + C * (2 * c) ^ 2) / 2) + 1) + D) ?_ (fun t t0 t1 => ?_) hc
    · filter_upwards [(hG α.re 0 a0.le le_rfl).eventually_le_const (lt_add_one _), (hG α.re (2 * c) a0.le (by positivity)).eventually_le_const (lt_add_one _)] with n h1 h2
      refine ⟨((en_diff2 (g n) _ _ _ _ _).sub (by simp only [hT]; fun_prop)).differentiableOn, fun z hz => (norm_sub_le _ _).trans (add_le_add ?_ (hD z (ball_subset_closedBall hz)))⟩
      have b := (abs_re_le_norm (z - c)).trans_lt (by rw [← dist_eq_norm]; exact hz)
      rw [sub_re, ofReal_re, abs_lt] at b
      refine (en_norm _ _ _ _ _ _).trans ?_
      exact (gn_le2 (g n) _ _ _ _ (by linarith [b.1]) (by linarith [b.2]) _).trans (add_le_add h1 h2)
    · rw [tendsto_sub_nhds_zero_iff]; exact s1 t (by linarith) α a0
  -- remove the tilt
  have Te : T I (-I) = cexp ((-(A - 2 * B + C) / 2 : ℝ)) := by
    simp only [hT]; congr 1; push_cast
    have := I_sq
    linear_combination (A / 2 - B + C / 2 : ℂ) * this
  rw [← Te, Metric.tendsto_atTop']
  intro ε e0
  have c1 : Tendsto (fun a : ℝ => T (a + I) (a - I)) (𝓝[>] 0) (𝓝 (T I (-I))) := by
    have : Continuous fun a : ℝ => T (a + I) (a - I) := by simp only [hT]; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have c2 : Tendsto (fun a : ℝ => 1 - 2 * Real.exp ((A * a ^ 2 + 2 * B * a * a + C * a ^ 2) / 2) + Real.exp ((A * (2 * a) ^ 2 + 2 * B * (2 * a) * (2 * a) + C * (2 * a) ^ 2) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => 1 - 2 * Real.exp ((A * a ^ 2 + 2 * B * a * a + C * a ^ 2) / 2) + Real.exp ((A * (2 * a) ^ 2 + 2 * B * (2 * a) * (2 * a) + C * (2 * a) ^ 2) / 2) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num at this
    exact this
  obtain ⟨a, ⟨h1, h2⟩, a0⟩ := (((Metric.tendsto_nhds.1 c1 (ε / 4) (by positivity)).and (c2.eventually_lt_const (show 0 < (ε / 4) ^ 2 by positivity))).and self_mem_nhdsWithin).exists
  have a0 : 0 < a := a0
  have t1 := s2 (a + I) (by simpa using a0) (a - I) (by simpa using a0)
  have t2 := (((hG a a a0.le a0.le).const_mul 2).const_sub 1).add (hG (2 * a) (2 * a) (by positivity) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 t1 (ε / 4) (by positivity)).and (t2.eventually_lt_const h2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hN n (le_of_lt hn)
  have u := untilt (g n) (k n) (l n) (p n) (q n) a (show 0 < ε / 4 by positivity)
  have h5 : (1 - 2 * gn (ν n) (k n) (l n) (p n) (q n) a a + gn (ν n) (k n) (l n) (p n) (q n) (2 * a) (2 * a)) / (ε / 4) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity), ← sq]; exact h4.le
  rw [← dist_eq_norm] at u
  have d1 := dist_triangle (en (ν n) (k n) (l n) (p n) (q n) I (-I)) (en (ν n) (k n) (l n) (p n) (q n) (a + I) (a - I)) (T I (-I))
  have d2 := dist_triangle (en (ν n) (k n) (l n) (p n) (q n) (a + I) (a - I)) (T (a + I) (a - I)) (T I (-I))
  linarith

end DSTriviality.Src
