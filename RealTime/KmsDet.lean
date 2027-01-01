import RealTime.KmsDSF
import RealTime.KmsPlanckF

/-!
# The detector of an observer

The two-point functions along the world lines are `wGeo`, and their Fourier transforms are Planck's formula.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

lemma one_sub_cosh (u : ℂ) : 1 - Complex.cosh u = -2 * Complex.sinh (u / 2) ^ 2 := by
  have h := Complex.cosh_two_mul (u / 2)
  have k := Complex.cosh_sq (u / 2)
  rw [mul_div_cancel₀ u two_ne_zero] at h
  rw [h, k]; ring

lemma wDS_geo (u : ℂ) : wDS (Complex.cosh u) = wGeo u / sphN := by
  unfold wDS wGeo
  change _ / (sphN : ℂ) = _
  congr 1
  rw [one_sub_cosh, neg_div, ← div_neg]; congr 1; ring

lemma wGeo_neg (u : ℂ) : wGeo (-u) = wGeo u := by unfold wGeo; rw [show -u / 2 = -(u / 2) by ring, Complex.sinh_neg, _root_.neg_sq]

/-- The period `2πi`. -/
lemma wGeo_per (z : ℂ) : wGeo (z + 2 * Real.pi * I) = wGeo z := by
  unfold wGeo
  have : Complex.sinh ((z + 2 * Real.pi * I) / 2) = -Complex.sinh (z / 2) := by
    rw [show (z + 2 * Real.pi * I) / 2 = z / 2 + Real.pi * I by ring, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  rw [this, _root_.neg_sq]

lemma wGeo_lim {s : ℝ} (hs : s ≠ 0) : Tendsto (fun ε : ℝ => wGeo (s - I * ε)) (𝓝[>] 0) (𝓝 (-1 / (16 * Real.pi ^ 2 * Real.sinh (s / 2) ^ 2) : ℝ)) := by
  have pi1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have n : Real.sinh (s / 2) ≠ 0 := fun k => hs (by have := Real.sinh_eq_zero.1 k; linarith)
  have n' : Complex.sinh ((((s : ℂ) - I * ((0 : ℝ) : ℂ)) / 2)) ≠ 0 := by
    have : ((s : ℂ) - I * ((0 : ℝ) : ℂ)) / 2 = ((s / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← ofReal_sinh]; exact_mod_cast n
  have c : ContinuousAt (fun ε : ℝ => wGeo (s - I * ε)) 0 := by
    have cs : Continuous fun ε : ℝ => Complex.sinh (((s : ℂ) - I * ε) / 2) := Complex.continuous_sinh.comp (by fun_prop)
    have cd : Continuous fun ε : ℝ => 16 * (Real.pi : ℂ) ^ 2 * Complex.sinh (((s : ℂ) - I * ε) / 2) ^ 2 := continuous_const.mul (cs.pow 2)
    exact (continuousAt_const (y := (-1 : ℂ))).div cd.continuousAt (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi1)) (pow_ne_zero 2 n'))
  have e : wGeo (s - I * ((0 : ℝ) : ℂ)) = ((-1 / (16 * Real.pi ^ 2 * Real.sinh (s / 2) ^ 2) : ℝ) : ℂ) := by
    unfold wGeo
    have : ((s : ℂ) - I * ((0 : ℝ) : ℂ)) / 2 = ((s / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← ofReal_sinh]; push_cast; rfl
  have t := c.tendsto
  rw [e] at t
  exact t.mono_left nhdsWithin_le_nhds

lemma path_tube {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) : Tube .dS (path Λ (s + I * θ)) := by
  have sn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have a : (Complex.sinh (s + I * θ)).im = Real.cosh s * Real.sin θ := by
    rw [mul_comm I, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have b : (Complex.cosh (s + I * θ)).im = Real.sinh s * Real.sin θ := by
    rw [mul_comm I, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have c := Real.cosh_sq s
  refine iso_tube l ⟨?_, ?_, ?_⟩
  · have := Complex.cosh_sq (s + I * θ)
    simp [formC, Space.sgn]; linear_combination this
  · simp only [form, Matrix.cons_val, a, b, Space.sgn, zero_im]
    nlinarith [pow_pos sn 2]
  · change 0 < (Complex.sinh (s + I * θ)).im
    rw [a]; exact mul_pos (Real.cosh_pos s) sn

lemma path_bar (Λ : Matrix (Fin 5) (Fin 5) ℝ) (z : ℂ) : bar (path Λ z) = path Λ (conj z) := by
  unfold path
  change cj (mv Λ _) = _
  rw [mv_cj]; congr 1
  funext i; fin_cases i <;> simp [cj, Complex.sinh_conj, Complex.cosh_conj]

lemma exp_lim (E p : ℝ) : Tendsto (fun ε : ℝ => (Real.exp (ε * E) * p : ℂ)) (𝓝[>] 0) (𝓝 p) := by
  have c : Continuous fun ε : ℝ => Real.exp (ε * E) * p := by fun_prop
  have t := ((Complex.continuous_ofReal.comp c).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [Function.comp_def, zero_mul, Real.exp_zero, one_mul, ofReal_mul] at t
  exact t

/-- **Planck's formula for the observer in de Sitter space.** -/
theorem de_sitter_planck : DeSitterPlanck := by
  refine ⟨NS_pos, ?_⟩
  intro K _ _ _ k w U q P Λ l
  refine ⟨fun z z' => by rw [path_form l, wDS_geo], wGeo_per, fun s hs => wGeo_lim hs, fun ε h0 h1 => ⟨fun s => ⟨path_tube l s (half_pos h0) (by linarith), ?_⟩, planck_transform h0 h1⟩, fun E => ?_,
    fun E => ⟨planck_pos E, planck_balance E⟩⟩
  · have t0 := path_tube l 0 (half_pos h0) (by linarith : ε / 2 < Real.pi)
    rw [ofReal_zero, zero_add] at t0
    rw [P.k_inner _ _ (path_tube l s (half_pos h0) (by linarith)) t0, path_bar, path_form l, wDS_geo, ← wGeo_neg]
    congr 2
    simp only [map_add, map_mul, conj_ofReal, conj_I]; push_cast; ring
  · refine (exp_lim E (planck E)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
    exact (planck_transform hε.1 hε.2 E).2.symm

/-! ### The accelerated observer in Minkowski space -/

lemma wMink_geo {a : ℝ} (ha : 0 < a) (z z' : ℂ) : wMink (accel a z - accel a z') = a ^ 2 * wGeo (a * (z - z')) := by
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := one_sub_cosh (a * z - a * z')
  rw [Complex.cosh_sub, ← mul_sub] at h
  have c1 := Complex.cosh_sq (a * z)
  have c2 := Complex.cosh_sq (a * z')
  have e : 4 * (Real.pi : ℂ) ^ 2 * (-(accel a z - accel a z') 0 ^ 2 + (accel a z - accel a z') 1 ^ 2 + (accel a z - accel a z') 2 ^ 2 + (accel a z - accel a z') 3 ^ 2) =
      -(16 * Real.pi ^ 2 * Complex.sinh (a * (z - z') / 2) ^ 2) / a ^ 2 := by
    simp only [accel, Pi.sub_apply, Matrix.cons_val]
    field_simp
    linear_combination 4 * c1 + 4 * c2 + 8 * h
  unfold wMink wGeo
  rw [e, one_div_div, neg_div, div_neg, mul_neg, mul_one_div]

lemma accel_planck {a : ℝ} (ha : 0 < a) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 2 * Real.pi / a) (E : ℝ) :
    Integrable (fun s : ℝ => cexp (-(I * E * s)) * wMink (accel a (s - I * ε) - accel a 0)) ∧
    ∫ s : ℝ, cexp (-(I * E * s)) * wMink (accel a (s - I * ε) - accel a 0) = Real.exp (ε * E) * (a * planck (E / a)) := by
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨i, v⟩ := planck_transform (ε := a * ε) (by positivity) (by rw [lt_div_iff₀ ha] at h1; linarith) (E / a)
  set F : ℝ → ℂ := fun t => cexp (-(I * (E / a : ℝ) * t)) * wGeo (t - I * (a * ε : ℝ)) with hF
  have e : ∀ s : ℝ, cexp (-(I * E * s)) * wMink (accel a (s - I * ε) - accel a 0) = a ^ 2 * F (a * s) := fun s => by
    rw [wMink_geo ha, hF]
    simp only
    have e1 : I * ((E / a : ℝ) : ℂ) * ((a * s : ℝ) : ℂ) = I * E * s := by push_cast; field_simp
    have e2 : (a : ℂ) * (s - I * ε - 0) = ((a * s : ℝ) : ℂ) - I * ((a * ε : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2]; ring
  simp only [e]
  refine ⟨(i.comp_mul_left' ha.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left F a, v, abs_of_pos (inv_pos.2 ha), Complex.real_smul]
  have : a * ε * (E / a) = ε * E := by field_simp
  rw [this]; push_cast; field_simp

/-- The kernel in `OneParticle.two_point` is `wMink`. -/
lemma two_point_wMink {k : Test → OnePart} {w : Schw → OnePart} {U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart} {E₁ : ℂ → OnePart →L[ℂ] OnePart}
    (P : OneParticle k w U E₁) (h g : Schw) : Tendsto (fun ε : ℝ => ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ((at' h z.1 * at' g z.2 : ℝ) : ℂ) *
      (4 * Real.pi ^ 2 / cubeInt * wMink fun i => ((z.1 i - z.2 i : ℝ) : ℂ) - if i = 0 then I * ε else 0)) (𝓝[>] 0) (𝓝 (inner ℂ (w h) (w g))) := by
  refine (P.two_point h g).congr fun ε => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have pi1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have n : (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2 = ((z.1 1 - z.2 1 : ℝ) : ℂ) ^ 2 + ((z.1 2 - z.2 2 : ℝ) : ℂ) ^ 2 + ((z.1 3 - z.2 3 : ℝ) : ℂ) ^ 2 := by
    have : ‖spatial z.1 - spatial z.2‖ ^ 2 = (z.1 1 - z.2 1) ^ 2 + (z.1 2 - z.2 2) ^ 2 + (z.1 3 - z.2 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [spatial]
    exact_mod_cast this
  have e : ((ε : ℂ) + I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2 =
      -(((z.1 0 - z.2 0 : ℝ) : ℂ) - I * ε) ^ 2 + ((z.1 1 - z.2 1 : ℝ) : ℂ) ^ 2 + ((z.1 2 - z.2 2 : ℝ) : ℂ) ^ 2 + ((z.1 3 - z.2 3 : ℝ) : ℂ) ^ 2 := by
    rw [n]; linear_combination (((z.1 0 - z.2 0 : ℝ) : ℂ) ^ 2 + (ε : ℂ) ^ 2) * I_sq
  simp only [wMink]
  rw [e]
  simp only [ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_false, sub_zero]
  generalize -(((z.1 0 - z.2 0 : ℝ) : ℂ) - I * ε) ^ 2 + ((z.1 1 - z.2 1 : ℝ) : ℂ) ^ 2 + ((z.1 2 - z.2 2 : ℝ) : ℂ) ^ 2 + ((z.1 3 - z.2 3 : ℝ) : ℂ) ^ 2 = D
  field_simp

/-- **Planck's formula for the accelerated observer.** -/
theorem unruh_planck : UnruhPlanck := by
  refine ⟨⟨DSTriviality.Flat.box_int_pos, fun k w U E₁ P h g => two_point_wMink P h g⟩, ?_⟩
  intro a ha
  refine ⟨wMink_geo ha, fun ε h0 h1 E => accel_planck ha h0 h1 E, fun E hE => ?_⟩
  have pe : a * planck (E / a) = E / (2 * Real.pi * (Real.exp (2 * Real.pi * E / a) - 1)) := by
    unfold planck
    rw [ite_eq_right (div_ne_zero hE ha.ne'), mul_div_assoc', mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ E ha.ne']
  have t := exp_lim E (a * planck (E / a))
  rw [pe] at t
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi / a)] with ε hε
  rw [← pe, (accel_planck ha hε.1 hε.2 E).2, ofReal_mul]

end RealTime.Kms
