import DSTriviality.Vit
import RealTime.GapSti
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Continuation of Stieltjes functions to a half-plane

`ext`: if `h s (√Z)` is, for each `s`, a Stieltjes function of `Z`, bounded by `C` and continuous in `s`, it continues in the second variable to a holomorphic function
in the half-plane `Re w > 0`, bounded by `C |w| / Re w` and continuous in `s`.
-/

open MeasureTheory Filter Topology Metric

namespace RealTime.Gap

lemma PosSti.scale {F : ℝ → ℝ} (h : PosSti F) {a : ℝ} (a0 : 0 < a) : PosSti fun Z => F (a * Z) := fun s c hs hu => by
  have k := h (s.map ⟨fun z => a * z, mul_right_injective₀ a0.ne'⟩) (fun z => c (z / a)) (fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz; exact mul_pos a0 (hs y hy)) fun u u0 => by
      have := mul_nonneg (inv_pos.2 a0).le (hu (u / a) (by positivity))
      rw [Finset.mul_sum] at this
      rw [Finset.sum_map]
      refine this.trans_eq (Finset.sum_congr rfl fun z hz => ?_)
      have z0 := hs z hz
      change a⁻¹ * (c z / (z + u / a)) = c (a * z / a) / (a * z + u)
      rw [mul_div_cancel_left₀ _ a0.ne']
      have e : z + u / a = (a * z + u) / a := by field_simp
      rw [e]; field_simp
  rw [Finset.sum_map] at k
  refine k.trans_eq (Finset.sum_congr rfl fun z _ => ?_)
  change c (a * z / a) * F (a * z) = _
  rw [mul_div_cancel_left₀ _ a0.ne']

/-- The denominator for a complex argument. -/
noncomputable def dn (v : X01) (w : ℂ) : ℂ := 1 - (v : ℝ) + (v : ℝ) * w ^ 2

lemma dn_low (v : X01) {w : ℂ} (hw : 0 < w.re) : w.re / ‖w‖ * (1 - (v : ℝ) + v * ‖w‖ ^ 2) ≤ ‖dn v w‖ := by
  have n0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  have e : dn v w * (starRingEnd ℂ) w = ((1 - (v : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) w + (((v : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ) * w := by
    have := Complex.mul_conj' w
    unfold dn
    push_cast
    rw [← this]; ring
  have r : (dn v w * (starRingEnd ℂ) w).re = w.re * (1 - (v : ℝ) + v * ‖w‖ ^ 2) := by
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re]; ring
  have k := Complex.re_le_norm (dn v w * (starRingEnd ℂ) w)
  rw [r, norm_mul, Complex.norm_conj] at k
  rw [div_mul_eq_mul_div, div_le_iff₀ n0]; exact k

lemma dn_pos (v : X01) {w : ℂ} (hw : 0 < w.re) : 0 < ‖dn v w‖ := by
  have n0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  exact (mul_pos (div_pos hw n0) (den_pos01 v (by positivity))).trans_le (dn_low v hw)

/-- The continuation. -/
noncomputable def EE (ν : Measure X01) (w : ℂ) : ℂ := ∫ v, (dn v w)⁻¹ ∂ν

lemma dn_cont (w : ℂ) : Continuous fun v => dn v w := by
  unfold dn
  have : Continuous fun v : X01 => ((v : ℝ) : ℂ) := Complex.continuous_ofReal.comp continuous_subtypeVal
  exact (continuous_const.sub this).add (this.mul continuous_const)

lemma dn_inv_meas (w : ℂ) (ν : Measure X01) : AEStronglyMeasurable (fun v => (dn v w)⁻¹) ν := (dn_cont w).measurable.inv.aestronglyMeasurable

lemma den_min (v : X01) (r : ℝ) : min 1 (r ^ 2) ≤ 1 - (v : ℝ) + v * r ^ 2 := by
  have h0 := v.2.1
  have h1 := v.2.2
  have a := min_le_left 1 (r ^ 2)
  have b := min_le_right 1 (r ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left b h0, mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1 - (v : ℝ))]

lemma dn_min (v : X01) {w : ℂ} (hw : 0 < w.re) : w.re / ‖w‖ * min 1 (‖w‖ ^ 2) ≤ ‖dn v w‖ := by
  have n0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  exact (mul_le_mul_of_nonneg_left (den_min v ‖w‖) (by positivity)).trans (dn_low v hw)

lemma EE_int (ν : Measure X01) [IsFiniteMeasure ν] {w : ℂ} (hw : 0 < w.re) : Integrable (fun v => (dn v w)⁻¹) ν := by
  have n0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  refine Integrable.of_bound (dn_inv_meas w ν) (w.re / ‖w‖ * min 1 (‖w‖ ^ 2))⁻¹ (ae_of_all _ fun v => ?_)
  rw [norm_inv]
  exact inv_anti₀ (mul_pos (div_pos hw n0) (lt_min one_pos (by positivity))) (dn_min v hw)

lemma EE_diff (ν : Measure X01) [IsFiniteMeasure ν] : DifferentiableOn ℂ (EE ν) {w | 0 < w.re} := fun w hw => by
  have hw : 0 < w.re := hw
  have nw : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  set r := w.re / 2 with hr
  have r0 : 0 < r := by positivity
  have inb : ∀ z ∈ ball w r, r < z.re ∧ r < ‖z‖ ∧ ‖z‖ ≤ 2 * ‖w‖ := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have a := Complex.abs_re_le_norm (z - w)
    rw [Complex.sub_re] at a
    have b := (abs_le.1 (a.trans hz.le)).1
    have c := (abs_lt.1 (a.trans_lt hz)).1
    have d : r < z.re := by rw [hr] at c ⊢; linarith
    refine ⟨d, d.trans_le (Complex.re_le_norm z), ?_⟩
    have e : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by have := norm_add_le w (z - w); rwa [add_sub_cancel] at this
    have f := Complex.re_le_norm w
    rw [hr] at hz; linarith
  set δ := r / (2 * ‖w‖) * min 1 (r ^ 2) with hδ
  have δ0 : 0 < δ := mul_pos (by positivity) (lt_min one_pos (by positivity))
  have low : ∀ z ∈ ball w r, ∀ v, δ ≤ ‖dn v z‖ := fun z hz v => by
    obtain ⟨h1, h2, h3⟩ := inb z hz
    have z0 := r0.trans h1
    refine le_trans ?_ (dn_min v z0)
    refine mul_le_mul (div_le_div₀ z0.le h1.le (r0.trans h2) h3) (min_le_min le_rfl (pow_le_pow_left₀ r0.le h2.le 2)) (by positivity) (by positivity)
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun z v => (dn v z)⁻¹) (F' := fun z v => -((v : ℝ) * (2 * z)) / dn v z ^ 2) (x₀ := w) (s := ball w r) (bound := fun _ => 4 * ‖w‖ / δ ^ 2)
    (ball_mem_nhds w r0) (Eventually.of_forall fun z => dn_inv_meas z ν) (EE_int ν hw) ?_ (ae_of_all _ fun v z hz => ?_) (integrable_const _) (ae_of_all _ fun v z hz => ?_)
  · exact k.2.differentiableAt.differentiableWithinAt
  · have : Continuous fun v : X01 => ((v : ℝ) : ℂ) := Complex.continuous_ofReal.comp continuous_subtypeVal
    exact ((this.mul continuous_const).neg.measurable.div ((dn_cont w).pow 2).measurable).aestronglyMeasurable
  · obtain ⟨h1, h2, h3⟩ := inb z hz
    have l := low z hz v
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v.2.1, Complex.norm_ofNat]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ δ0.le l 2)
    have := mul_le_mul v.2.2 (mul_le_mul_of_nonneg_left h3 zero_le_two) (by positivity) zero_le_one
    linarith
  · have l := δ0.trans_le (low z hz v)
    have d : HasDerivAt (dn v) ((v : ℝ) * (2 * z)) z :=
      (((hasDerivAt_pow 2 z).const_mul ((v : ℝ) : ℂ)).const_add (1 - ((v : ℝ) : ℂ))).congr_deriv (by norm_num)
    exact d.fun_inv (norm_pos_iff.1 l)

theorem ext {h : ℝ → ℝ → ℝ} {C : ℝ} (bd : ∀ s y, 0 < y → |h s y| ≤ C) (ct : ∀ y, 0 < y → Continuous fun s => h s y) (st : ∀ s, PosSti fun Z => h s √Z) :
    ∃ E : ℝ → ℂ → ℂ, (∀ s, DifferentiableOn ℂ (E s) {w | 0 < w.re}) ∧ (∀ s (y : ℝ), 0 < y → E s y = h s y) ∧ (∀ s w, 0 < w.re → ‖E s w‖ ≤ C * (‖w‖ / w.re)) ∧
      ∀ w : ℂ, 0 < w.re → Continuous fun s => E s w := by
  choose ν fin hν using fun s => sti_rep (st s)
  have re : ∀ s (y : ℝ), 0 < y → EE (ν s) y = h s y := fun s y hy => by
    have a := hν s (y ^ 2) (by positivity)
    rw [Real.sqrt_sq hy.le] at a
    rw [a, ← integral_complex_ofReal]
    unfold EE dn
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce; push_cast; rw [one_div]
  have b : ∀ s w, 0 < w.re → ‖EE (ν s) w‖ ≤ C * (‖w‖ / w.re) := fun s w hw => by
    have n0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
    have a := hν s (‖w‖ ^ 2) (by positivity)
    rw [Real.sqrt_sq n0.le] at a
    have i : Integrable (fun v : X01 => 1 / (1 - (v : ℝ) + v * ‖w‖ ^ 2)) (ν s) := by
      have := (EE_int (ν s) (w := (‖w‖ : ℂ)) (by simpa using n0)).re
      refine this.congr (ae_of_all _ fun v => ?_)
      have e : (dn v (‖w‖ : ℂ))⁻¹ = ((1 / (1 - (v : ℝ) + v * ‖w‖ ^ 2) : ℝ) : ℂ) := by unfold dn; push_cast; rw [one_div]
      change ((dn v (‖w‖ : ℂ))⁻¹).re = _
      rw [e, Complex.ofReal_re]
    calc ‖EE (ν s) w‖ ≤ ∫ v, ‖w‖ / w.re * (1 / (1 - (v : ℝ) + v * ‖w‖ ^ 2)) ∂(ν s) := by
          refine norm_integral_le_of_norm_le (i.const_mul _) (ae_of_all _ fun v => ?_)
          have p := den_pos01 v (z := ‖w‖ ^ 2) (by positivity)
          rw [norm_inv]
          refine (inv_anti₀ (mul_pos (div_pos hw n0) p) (dn_low v hw)).trans_eq ?_
          field_simp
      _ = ‖w‖ / w.re * h s ‖w‖ := by rw [integral_const_mul, a]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bd s _ n0)) (by positivity)
  refine ⟨fun s => EE (ν s), fun s => EE_diff (ν s), re, b, fun w hw => ?_⟩
  have n0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  -- a disc with real centre
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ‖w - c‖ < c := by
    refine ⟨‖w‖ ^ 2 / w.re, by positivity, ?_⟩
    have c0 : 0 < ‖w‖ ^ 2 / w.re := by positivity
    refine lt_of_pow_lt_pow_left₀ 2 c0.le ?_
    have e : ‖w - ((‖w‖ ^ 2 / w.re : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re * (‖w‖ ^ 2 / w.re) + (‖w‖ ^ 2 / w.re) ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [e]
    have : 2 * w.re * (‖w‖ ^ 2 / w.re) = 2 * ‖w‖ ^ 2 := by field_simp
    rw [this]; nlinarith [sq_nonneg ‖w‖, pow_pos n0 2]
  set ρ := (‖w - c‖ + c) / 2 with hρ
  have r1 : ‖w - c‖ < ρ := by rw [hρ]; linarith
  have r2 : ρ < c := by rw [hρ]; linarith
  have inb : ∀ z ∈ ball (c : ℂ) ρ, c - ρ < z.re ∧ ‖z‖ ≤ 2 * c := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have a := (Complex.abs_re_le_norm (z - c)).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re] at a
    refine ⟨by linarith [(abs_lt.1 a).1], ?_⟩
    have : ‖z‖ ≤ ‖(c : ℂ)‖ + ‖z - c‖ := by have := norm_add_le (c : ℂ) (z - c); rwa [add_sub_cancel] at this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at this; linarith
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bd 0 1 one_pos)
  refine continuous_iff_continuousAt.2 fun s => tendsto_of_seq_tendsto fun x hx => ?_
  have V := DSTriviality.Src.vit (c := c) (ρ := ρ) (C := 2 * (C * (2 * c / (c - ρ)))) (d := fun n z => EE (ν (x n)) z - EE (ν s) z) (Eventually.of_forall fun n => ⟨?_, fun z hz => ?_⟩) (fun t t1 t2 => ?_) (z := w) (by rw [mem_ball, dist_eq_norm]; exact r1)
  · have := V.add_const (EE (ν s) w)
    rw [zero_add] at this
    exact this.congr fun n => by rw [sub_add_cancel]; rfl
  · have sub : ball (c : ℂ) ρ ⊆ {w | 0 < w.re} := fun z hz => (sub_pos.2 r2).trans (inb z hz).1
    exact ((EE_diff _).mono sub).sub ((EE_diff _).mono sub)
  · obtain ⟨h1, h2⟩ := inb z hz
    have z0 : 0 < z.re := (sub_pos.2 r2).trans h1
    have q : ‖z‖ / z.re ≤ 2 * c / (c - ρ) := div_le_div₀ (by positivity) h2 (by linarith) h1.le
    have := fun s => (b s z z0).trans (mul_le_mul_of_nonneg_left q C0)
    refine (norm_sub_le _ _).trans ?_
    linarith [this (x n), this s]
  · have t0 : 0 < t := c0.trans t1
    have := (((ct t t0).tendsto s).comp hx)
    have L : Tendsto (fun n => ((h (x n) t - h s t : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp (by simpa using this.sub_const (h s t))
    rw [Complex.ofReal_zero] at L
    refine L.congr fun n => ?_
    rw [re _ _ t0, re _ _ t0]; push_cast; rfl

end RealTime.Gap
