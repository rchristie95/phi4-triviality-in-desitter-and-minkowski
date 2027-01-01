import RealTime.DsMInt

/-!
# The momentum integral at Euclidean points, continued
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace

namespace RealTime.DsM

variable {m : ℝ}

/-- Exponential decay against the dominating function. -/
lemma exp_le_inv {δ x : ℝ} (d : 0 < δ) (hx : 0 ≤ x) : Real.exp (-(δ * x)) ≤ (1 + 2 / δ ^ 2) * (1 + x ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg d.le hx)
  have e : 1 + x ^ 2 ≤ (1 + 2 / δ ^ 2) * Real.exp (δ * x) := by
    have q : 1 + (δ * x) ^ 2 / 2 ≤ Real.exp (δ * x) := by have := mul_nonneg d.le hx; linarith
    calc 1 + x ^ 2 ≤ (1 + 2 / δ ^ 2) * (1 + (δ * x) ^ 2 / 2) := by
          have : (1 + 2 / δ ^ 2) * (1 + (δ * x) ^ 2 / 2) = 1 + x ^ 2 + 2 / δ ^ 2 + (δ * x) ^ 2 / 2 := by field_simp; ring
          rw [this]; have : 0 ≤ 2 / δ ^ 2 := by positivity
          nlinarith [sq_nonneg (δ * x)]
      _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]; linarith

lemma exp_Dk {δ : ℝ} (d : 0 < δ) (k : ℝ) (p : P) (t : ℝ) : √‖p‖ * (Real.cosh (k * t) * Real.exp (-(δ * (‖p‖ * Real.cosh t)))) ≤ (1 + 2 / δ ^ 2) * Dk k p t := by
  have c := Real.cosh_pos t
  have c' := Real.cosh_pos (k * t)
  have h := exp_le_inv d (x := ‖p‖ * Real.cosh t) (by positivity)
  unfold Dk
  calc _ ≤ √‖p‖ * (Real.cosh (k * t) * ((1 + 2 / δ ^ 2) * (1 + (‖p‖ * Real.cosh t) ^ 2)⁻¹)) := by gcongr
    _ = _ := by ring

lemma cexp_int (h : kap m < 3 / 2) {δ : ℝ} (d : 0 < δ) {p : P} (hp : p ≠ 0) : Integrable fun t : ℝ => cM m t * Real.exp (-(δ * (‖p‖ * Real.cosh t))) := by
  have n := norm_pos_iff.2 hp
  have s0 : 0 < √‖p‖ := Real.sqrt_pos.2 n
  refine (((Dk_int (kap_nonneg m) h hp).const_mul (1 + 2 / δ ^ 2)).const_mul (√‖p‖)⁻¹).mono' ((cM_cont m).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, ← div_eq_inv_mul, le_div_iff₀ s0, mul_comm]
  refine le_trans ?_ (exp_Dk d (kap m) p t)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cM_le m t) (Real.exp_pos _).le) s0.le

lemma cosh_add_le (a b : ℝ) : Real.cosh (a + b) ≤ 2 * (Real.cosh a * Real.cosh b) := by
  have : 0 < Real.cosh (a - b) := Real.cosh_pos _
  rw [Real.cosh_sub] at this; rw [Real.cosh_add]; linarith

/-- The product of two integrals over the rapidity. -/
lemma two_rap (h : kap m < 3 / 2) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) {p : P} (hp : p ≠ 0) :
    (∫ s, cM m s * Real.exp (-(β * (‖p‖ * Real.cosh s)))) * (∫ t, cM m t * Real.exp (-(α * (‖p‖ * Real.cosh t))))
      = ∫ z : ℝ × ℝ, cM m (z.1 + z.2) * (Real.exp (-(β * (‖p‖ * Real.cosh z.1))) * Real.exp (-(α * (‖p‖ * Real.cosh z.2)))) := by
  set f : ℝ → ℝ := fun s => Real.exp (-(β * (‖p‖ * Real.cosh s))) with hf
  set g : ℝ → ℝ := fun t => Real.exp (-(α * (‖p‖ * Real.cosh t))) with hg
  have I : ∀ σ : ℝ, |σ| = 1 → Integrable (fun z : ℝ × ℝ => cM m (z.1 + σ * z.2) * (f z.1 * g z.2)) := fun σ hσ => by
    have n := norm_pos_iff.2 hp
    have a : ∀ δ : ℝ, 0 < δ → Integrable fun t : ℝ => Real.cosh (kap m * t) * Real.exp (-(δ * (‖p‖ * Real.cosh t))) := fun δ d => by
      have s0 : 0 < √‖p‖ := Real.sqrt_pos.2 n
      refine (((Dk_int (kap_nonneg m) h hp).const_mul (1 + 2 / δ ^ 2)).const_mul (√‖p‖)⁻¹).mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (by have := Real.cosh_pos (kap m * t); positivity), ← div_eq_inv_mul, le_div_iff₀ s0, mul_comm]
      exact exp_Dk d (kap m) p t
    refine (((a β hb).mul_prod (a α ha)).const_mul 2).mono' (((cM_cont m).comp (by fun_prop)).mul (by simp only [hf, hg]; fun_prop)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have q : |cM m (z.1 + σ * z.2)| ≤ 2 * (Real.cosh (kap m * z.1) * Real.cosh (kap m * z.2)) := by
      refine (cM_le m _).trans ?_
      rw [mul_add]; refine (cosh_add_le _ _).trans (le_of_eq ?_)
      rw [← Real.cosh_abs (kap m * (σ * z.2)), abs_mul, abs_mul, hσ, one_mul, ← abs_mul, Real.cosh_abs]
    calc _ ≤ 2 * (Real.cosh (kap m * z.1) * Real.cosh (kap m * z.2)) * (f z.1 * g z.2) := mul_le_mul_of_nonneg_right q (by positivity)
      _ = _ := by ring
  have I1 := I 1 (by simp)
  have I2 := I (-1) (by simp)
  have sym : ∫ z : ℝ × ℝ, cM m (z.1 + -1 * z.2) * (f z.1 * g z.2) = ∫ z : ℝ × ℝ, cM m (z.1 + 1 * z.2) * (f z.1 * g z.2) := by
    have mp : MeasurePreserving (Prod.map id fun t : ℝ => -t) ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((volume : Measure ℝ).prod volume) := (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
    have em : MeasurableEmbedding (Prod.map (id : ℝ → ℝ) fun t : ℝ => -t) := MeasurableEmbedding.id.prodMap (MeasurableEquiv.neg ℝ).measurableEmbedding
    have := mp.integral_comp em fun z : ℝ × ℝ => cM m (z.1 + 1 * z.2) * (f z.1 * g z.2)
    refine Eq.trans ?_ this
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [hg]
  have e : ∀ z : ℝ × ℝ, (cM m z.1 * f z.1) * (cM m z.2 * g z.2) = (cM m (z.1 + 1 * z.2) * (f z.1 * g z.2) + cM m (z.1 + -1 * z.2) * (f z.1 * g z.2)) / 2 := fun z => by
    have := cM_mul m z.1 z.2
    rw [show z.1 + 1 * z.2 = z.1 + z.2 by ring, show z.1 + -1 * z.2 = z.1 - z.2 by ring]
    linear_combination (f z.1 * g z.2) * this
  rw [← integral_prod_mul]
  change ∫ z : ℝ × ℝ, (cM m z.1 * f z.1) * (cM m z.2 * g z.2) = _
  simp only [e]
  rw [integral_div, integral_add I1 I2, sym]
  simp only [one_mul]; ring

theorem mink_int (h : kap m < 3 / 2) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (x : P) :
    ∫ p : P, (‖p‖ : ℂ) * (((∫ s, cM m s * Real.exp (-(β * (‖p‖ * Real.cosh s))) : ℝ) : ℂ) * ((∫ t, cM m t * Real.exp (-(α * (‖p‖ * Real.cosh t))) : ℝ) : ℂ)) * Complex.exp (Complex.I * ⟪x, p⟫) ∂cone
      = ((2 * Real.pi ^ 2 * ∫ u, cM m u * (α ^ 2 + β ^ 2 + ‖x‖ ^ 2 + 2 * α * β * Real.cosh u) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
  have k0 := kap_nonneg m
  have a0 : ∀ᵐ p ∂cone, p ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le ae_ne0
  set τ : ℝ × ℝ → ℝ := fun z => β * Real.cosh z.1 + α * Real.cosh z.2 with hτ
  have τ0 : ∀ z, 0 < τ z := fun z => by have := Real.cosh_pos z.1; have := Real.cosh_pos z.2; simp only [hτ]; positivity
  have τc : Continuous τ := by simp only [hτ]; fun_prop
  set F : P → ℝ × ℝ → ℂ := fun p z => (cM m (z.1 + z.2) : ℂ) * ((‖p‖ : ℂ) * Complex.exp (-(τ z : ℂ) * ‖p‖ + Complex.I * ⟪x, p⟫)) with hF
  have Fc : Continuous (Function.uncurry F) := by
    have c1 : Continuous fun z : P × ℝ × ℝ => (cM m (z.2.1 + z.2.2) : ℂ) := Complex.continuous_ofReal.comp ((cM_cont m).comp (by fun_prop))
    have c2 : Continuous fun z : P × ℝ × ℝ => (τ z.2 : ℂ) := Complex.continuous_ofReal.comp (τc.comp continuous_snd)
    have c3 : Continuous fun z : P × ℝ × ℝ => (⟪x, z.1⟫ : ℂ) := by fun_prop
    have c4 : Continuous fun z : P × ℝ × ℝ => (‖z.1‖ : ℂ) := by fun_prop
    exact c1.mul (c4.mul (Complex.continuous_exp.comp ((c2.neg.mul c4).add (continuous_const.mul c3))))
  have Fn : ∀ p z, ‖F p z‖ ≤ 2 * ((1 + 2 / β ^ 2) * (1 + 2 / α ^ 2)) * (Dk (kap m) p z.1 * Dk (kap m) p z.2) := fun p z => by
    have e1 : ‖F p z‖ = |cM m (z.1 + z.2)| * (√‖p‖ * Real.exp (-(β * (‖p‖ * Real.cosh z.1)))) * (√‖p‖ * Real.exp (-(α * (‖p‖ * Real.cosh z.2)))) := by
      simp only [hF]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs, Complex.norm_exp]
      have : (-(τ z : ℂ) * ‖p‖ + Complex.I * ⟪x, p⟫).re = -(β * (‖p‖ * Real.cosh z.1)) + -(α * (‖p‖ * Real.cosh z.2)) := by simp [hτ]; ring
      rw [this, Real.exp_add]
      nth_rewrite 1 [← Real.mul_self_sqrt (norm_nonneg p)]; ring
    rw [e1]
    have q : |cM m (z.1 + z.2)| ≤ 2 * (Real.cosh (kap m * z.1) * Real.cosh (kap m * z.2)) := by
      refine (cM_le m _).trans ?_
      rw [mul_add]; exact cosh_add_le _ _
    have d1 := exp_Dk hb (kap m) p z.1
    have d2 := exp_Dk ha (kap m) p z.2
    have D1 := Dk_nonneg (kap m) p z.1
    calc _ ≤ 2 * (Real.cosh (kap m * z.1) * Real.cosh (kap m * z.2)) * (√‖p‖ * Real.exp (-(β * (‖p‖ * Real.cosh z.1)))) * (√‖p‖ * Real.exp (-(α * (‖p‖ * Real.cosh z.2)))) := by gcongr
      _ = 2 * ((√‖p‖ * (Real.cosh (kap m * z.1) * Real.exp (-(β * (‖p‖ * Real.cosh z.1))))) * (√‖p‖ * (Real.cosh (kap m * z.2) * Real.exp (-(α * (‖p‖ * Real.cosh z.2)))))) := by ring
      _ ≤ 2 * (((1 + 2 / β ^ 2) * Dk (kap m) p z.1) * ((1 + 2 / α ^ 2) * Dk (kap m) p z.2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul d1 d2 ?_ (by positivity)) (by norm_num)
        have := Real.cosh_pos (kap m * z.2); positivity
      _ = _ := by ring
  have DD : Integrable (fun z : P × ℝ × ℝ => Dk (kap m) z.1 z.2.1 * Dk (kap m) z.1 z.2.2) (cone.prod volume) := by
    have mm : AEStronglyMeasurable (fun z : P × ℝ × ℝ => Dk (kap m) z.1 z.2.1 * Dk (kap m) z.1 z.2.2) (cone.prod volume) := by
      have a := (Dk_cont (kap m)).comp (by fun_prop : Continuous fun z : P × ℝ × ℝ => (z.1, z.2.1))
      have b := (Dk_cont (kap m)).comp (by fun_prop : Continuous fun z : P × ℝ × ℝ => (z.1, z.2.2))
      exact (a.mul b).aestronglyMeasurable
    refine (integrable_prod_iff mm).2 ⟨?_, ?_⟩
    · filter_upwards [a0] with p hp
      exact (Dk_int k0 h hp).mul_prod (Dk_int k0 h hp)
    · refine ((memLp_two_iff_integrable_sq_norm (Ek_meas _).aestronglyMeasurable).1 (Ek_mem k0 h)).congr (ae_of_all _ fun p => ?_)
      have e : ∀ z : ℝ × ℝ, ‖Dk (kap m) p z.1 * Dk (kap m) p z.2‖ = Dk (kap m) p z.1 * Dk (kap m) p z.2 := fun z => Real.norm_of_nonneg (mul_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _))
      simp only [e]
      rw [Real.norm_of_nonneg (Ek_nonneg _ _), sq]
      exact (integral_prod_mul (Dk (kap m) p) (Dk (kap m) p)).symm
  have FI : Integrable (Function.uncurry F) (cone.prod volume) := (DD.const_mul _).mono' Fc.aestronglyMeasurable (ae_of_all _ fun z => Fn z.1 z.2)
  set H : ℝ × ℝ → ℝ := fun z => cM m (z.1 + z.2) * (4 * Real.pi * τ z / (τ z ^ 2 + ‖x‖ ^ 2) ^ 2) with hH
  have inn : ∀ z, ∫ p, F p z ∂cone = (H z : ℂ) := fun z => by
    simp only [hF]; rw [integral_const_mul, (cone_one (τ0 z) x).2]; simp only [hH]; push_cast; ring
  have HI : Integrable H := by
    have := FI.integral_prod_right
    simp only [Function.uncurry, inn] at this
    exact_mod_cast this.re
  have st1 : ∫ p : P, (‖p‖ : ℂ) * (((∫ s, cM m s * Real.exp (-(β * (‖p‖ * Real.cosh s))) : ℝ) : ℂ) * ((∫ t, cM m t * Real.exp (-(α * (‖p‖ * Real.cosh t))) : ℝ) : ℂ)) * Complex.exp (Complex.I * ⟪x, p⟫) ∂cone
      = ∫ p, (∫ z, F p z) ∂cone := by
    refine integral_congr_ae ?_
    filter_upwards [a0] with p hp
    rw [← Complex.ofReal_mul, two_rap h ha hb hp, ← integral_complex_ofReal, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hF, hτ]
    rw [Complex.exp_add]; push_cast
    rw [show (-((β : ℂ) * Complex.cosh z.1 + α * Complex.cosh z.2) * ‖p‖) = -(β * (‖p‖ * Complex.cosh z.1)) + -(α * (‖p‖ * Complex.cosh z.2)) by ring, Complex.exp_add]; ring
  rw [st1, integral_integral_swap FI]
  simp only [inn]
  rw [integral_complex_ofReal]; congr 1
  have mp := measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ)
  have em : MeasurableEmbedding fun z : ℝ × ℝ => (z.1 - z.2, z.2) := by
    refine Continuous.measurableEmbedding (by fun_prop) fun a b e => ?_
    simp only [Prod.mk.injEq] at e; exact Prod.ext (by linarith [e.1, e.2]) e.2
  have HI' : Integrable (fun z : ℝ × ℝ => H (z.1 - z.2, z.2)) (volume.prod volume) := (mp.integrable_comp_emb em).2 HI
  rw [Measure.volume_eq_prod, ← mp.integral_comp em H, integral_prod _ HI', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [hH, hτ, sub_add_cancel]
  rw [integral_const_mul, (rap_time ha hb u).2]; ring

end RealTime.DsM
