import DSTriviality.Spin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparison of `φ⁴` spins with Ising spins, after Wells

The spin `s` has the law with density `exp(-B (s²-1)²)`.  For `0 < η < 1/4` and `B ≥ 6/η²`, and all couplings `K ≥ 0` on a
finite set, `⟨s_x s_y⟩_K ≥ (1-η) ⟨σ_x σ_y⟩` with `σ` the Ising model with couplings `(1-η) K`.

`sphere_paper.tex` has some `B(η)`; the proof here gives `6/η²`.
-/

open MeasureTheory Filter Topology Real Set

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour

/-! ## The single-site laws -/

/-- The measure with density `exp(-B (s²-1)²)`. -/
noncomputable def well (B : ℝ) : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (exp (-(B * (s ^ 2 - 1) ^ 2)))

/-- Spins `±T` with equal weights. -/
noncomputable def ising (T : ℝ) : Measure ℝ := Measure.dirac T + Measure.dirac (-T)

lemma ising_int (T : ℝ) (f : ℝ → ℝ) : ∫ x, f x ∂ising T = f T + f (-T) := by
  unfold ising
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]

lemma ising_law (T : ℝ) : Law (ising T) := by
  refine ⟨by unfold ising; infer_instance, fun h => ?_, ⟨measurable_neg, ?_⟩, fun c => ?_⟩
  · have := congrArg (fun m : Measure ℝ => m univ) h
    simp [ising] at this
  · unfold ising
    rw [Measure.map_add _ _ measurable_neg]
    have h : ∀ a : ℝ, Measure.map (fun x : ℝ => -x) (Measure.dirac a) = Measure.dirac (-a) := fun a =>
      Measure.map_dirac' measurable_neg a
    have h' := h (-T)
    rw [neg_neg] at h'
    exact (congrArg₂ (· + ·) (h T) h').trans (add_comm _ _)
  · unfold ising
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

section
variable {B : ℝ}

lemma well_bound (hB : 0 < B) (c : ℝ) : ∃ C, ∀ s : ℝ, exp (c * s ^ 2) * exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ C * exp (-1 * s ^ 2) := by
  refine ⟨exp ((c + 1) ^ 2 / (4 * B) + (c + 1)), fun s => ?_⟩
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have h : 0 ≤ (2 * B * (s ^ 2 - 1) - (c + 1)) ^ 2 / (4 * B) := by positivity
  have e : (2 * B * (s ^ 2 - 1) - (c + 1)) ^ 2 / (4 * B)
      = B * (s ^ 2 - 1) ^ 2 - (c + 1) * (s ^ 2 - 1) + (c + 1) ^ 2 / (4 * B) := by field_simp; ring
  linarith

lemma well_gauss (hB : 0 < B) (c : ℝ) : Integrable fun s : ℝ => exp (c * s ^ 2) * exp (-(B * (s ^ 2 - 1) ^ 2)) := by
  obtain ⟨C, h⟩ := well_bound hB c
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul C).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact h s

lemma well_int (f : ℝ → ℝ) : ∫ s, f s ∂well B = ∫ s, f s * exp (-(B * (s ^ 2 - 1) ^ 2)) := by
  unfold well
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

lemma well_integrable {f : ℝ → ℝ} : Integrable f (well B) ↔ Integrable fun s => f s * exp (-(B * (s ^ 2 - 1) ^ 2)) := by
  unfold well
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun s => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

lemma well_law (hB : 0 < B) : Law (well B) := by
  have g := well_gauss hB
  have g0 : Integrable fun s : ℝ => exp (-(B * (s ^ 2 - 1) ^ 2)) := by simpa using g 0
  refine ⟨?_, fun h => ?_, ⟨measurable_neg, ?_⟩, fun c => well_integrable.2 (g c)⟩
  · unfold well
    exact isFiniteMeasure_withDensity_ofReal g0.2
  · have := well_int (B := B) fun _ => 1
    rw [h] at this
    simp only [integral_zero_measure, one_mul] at this
    exact (integral_exp_pos g0).ne this
  · unfold well
    have m : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
    ext A hA
    rw [Measure.map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
    have := m.setLIntegral_comp_preimage hA (f := fun s : ℝ => ENNReal.ofReal (exp (-(B * (s ^ 2 - 1) ^ 2)))) (by fun_prop)
    simpa only [neg_sq] using this

end

/-- The `φ⁴` law with density `exp(-l φ⁴ - ½ μ φ²)`. -/
noncomputable def phi4 (l mu : ℝ) : Measure ℝ :=
  volume.withDensity fun s => ENNReal.ofReal (exp (-(l * s ^ 4 + 1 / 2 * mu * s ^ 2)))

/-- `φ⁴` spins with any `l > 0` and any real `μ` are covered by the general theorems. -/
lemma phi4_law {l : ℝ} (hl : 0 < l) (mu : ℝ) : Law (phi4 l mu) := by
  have g : ∀ c : ℝ, Integrable fun s : ℝ => exp (c * s ^ 2) * exp (-(l * s ^ 4 + 1 / 2 * mu * s ^ 2)) := fun c => by
    set k := c - mu / 2 + 1 with hk
    refine ((integrable_exp_neg_mul_sq one_pos).const_mul (exp (k ^ 2 / (4 * l)))).mono' (by fun_prop)
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have h : 0 ≤ (2 * l * s ^ 2 - k) ^ 2 / (4 * l) := by positivity
    have e : (2 * l * s ^ 2 - k) ^ 2 / (4 * l) = l * s ^ 4 - k * s ^ 2 + k ^ 2 / (4 * l) := by field_simp; ring
    have e' : k * s ^ 2 = c * s ^ 2 - 1 / 2 * mu * s ^ 2 + s ^ 2 := by rw [hk]; ring
    linarith
  have g0 : Integrable fun s : ℝ => exp (-(l * s ^ 4 + 1 / 2 * mu * s ^ 2)) := by simpa using g 0
  refine ⟨?_, fun h => ?_, ⟨measurable_neg, ?_⟩, fun c => ?_⟩
  · unfold phi4
    exact isFiniteMeasure_withDensity_ofReal g0.2
  · have h1 : phi4 l mu univ = 0 := by rw [h]; rfl
    unfold phi4 at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal g0 (ae_of_all _ fun _ => (exp_pos _).le), ENNReal.ofReal_eq_zero] at h1
    exact absurd h1 (not_le.2 (integral_exp_pos g0))
  · unfold phi4
    have m : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
    ext A hA
    rw [Measure.map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
    have := m.setLIntegral_comp_preimage hA
      (f := fun s : ℝ => ENNReal.ofReal (exp (-(l * s ^ 4 + 1 / 2 * mu * s ^ 2)))) (by fun_prop)
    simpa only [neg_sq, (by decide : Even 4).neg_pow] using this
  · unfold phi4
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (g c).congr (ae_of_all _ fun s => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

/-! ## An even polynomial that increases with `|s|` -/

lemma pw_mono {T : ℝ} (hT : 0 ≤ T) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (k : ℕ) :
    (0 ≤ (x + T) ^ k + (x - T) ^ k ∧ 0 ≤ (x + T) ^ k - (x - T) ^ k) ∧
    (x + T) ^ k + (x - T) ^ k ≤ (y + T) ^ k + (y - T) ^ k ∧ (x + T) ^ k - (x - T) ^ k ≤ (y + T) ^ k - (y - T) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨⟨a, b⟩, c, d⟩ := ih
    have e1 : ∀ z : ℝ, (z + T) ^ (k + 1) + (z - T) ^ (k + 1)
      = z * ((z + T) ^ k + (z - T) ^ k) + T * ((z + T) ^ k - (z - T) ^ k) := fun z => by ring
    have e2 : ∀ z : ℝ, (z + T) ^ (k + 1) - (z - T) ^ (k + 1)
      = z * ((z + T) ^ k - (z - T) ^ k) + T * ((z + T) ^ k + (z - T) ^ k) := fun z => by ring
    have hy := hx.trans h
    simp only [e1, e2]
    refine ⟨⟨by positivity, by positivity⟩, ?_, ?_⟩ <;>
    exact add_le_add (mul_le_mul h (by assumption) (by assumption) hy) (mul_le_mul_of_nonneg_left (by assumption) hT)

/-- `P(s) = (s+T)^k + (s-T)^k`. -/
def PP (T : ℝ) (k : ℕ) (s : ℝ) : ℝ := (s + T) ^ k + (s - T) ^ k

lemma PP_abs {T : ℝ} {k : ℕ} (hk : Even k) (s : ℝ) : PP T k |s| = PP T k s := by
  rcases abs_choice s with h | h <;> rw [h]
  unfold PP
  rw [show -s + T = -(s - T) by ring, show -s - T = -(s + T) by ring, hk.neg_pow, hk.neg_pow, add_comm]

/-- `(s²-T²)^n (P(s) - P(T)) ≥ 0`. -/
lemma PP_sign {T : ℝ} (hT : 0 ≤ T) {k n : ℕ} (hk : Even k) (hn : Odd n) (s : ℝ) :
    (s ^ 2 - T ^ 2) ^ n * PP T k T ≤ (s ^ 2 - T ^ 2) ^ n * PP T k s := by
  rw [← PP_abs hk s, ← sq_abs s]
  have a := abs_nonneg s
  rcases le_total |s| T with h | h
  · exact mul_le_mul_of_nonpos_left (pw_mono hT a h k).2.1 (hn.pow_nonpos (by nlinarith))
  · exact mul_le_mul_of_nonneg_left (pw_mono hT hT h k).2.1 (pow_nonneg (by nlinarith) _)

/-! ## The one-dimensional estimate -/

/-- Density of `r = s²`, up to normalisation. -/
noncomputable def hd (B r : ℝ) : ℝ := (√r)⁻¹ * exp (-(B * (r - 1) ^ 2))

lemma hd_nonneg (B r : ℝ) : 0 ≤ hd B r := by unfold hd; positivity

lemma half_line (f : ℝ → ℝ) : ∫ s in Ioi (0:ℝ), f (s ^ 2) = 1 / 2 * ∫ r in Ioi (0:ℝ), (√r)⁻¹ * f r := by
  have h := integral_comp_rpow_Ioi (fun r => (√r)⁻¹ * f r) (p := 2) two_ne_zero
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : (0:ℝ) < s := hs
  have e : s ^ (2:ℝ) = s ^ 2 := by exact_mod_cast rpow_natCast s 2
  simp only [e, sqrt_sq hs.le, smul_eq_mul, abs_two]
  rw [show (2:ℝ) - 1 = 1 by norm_num, rpow_one]
  field_simp

/-- Reflection at `a`: the density at `a + u` is at least that at `a - u`, away from `0`. -/
lemma hd_refl {B η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hB : 6 / η ^ 2 ≤ B) {u : ℝ} (u0 : 0 ≤ u) (hu : u ≤ 1 - η - η / 2) :
    hd B (1 - η - u) ≤ hd B (1 - η + u) := by
  set a := 1 - η
  have B0 : 6 ≤ B * η ^ 2 := (div_le_iff₀ (by positivity)).1 hB
  have p1 : η / 2 ≤ a - u := by linarith
  have p2 : 0 < a - u := by linarith
  have p3 : 0 < a + u := by linarith
  -- the ratio of the square roots
  have q : √(a + u) ≤ √(a - u) * exp (2 * u / η) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt p2.le, ← exp_natCast_mul]
    have k1 := add_one_le_exp ((2:ℕ) * (2 * u / η))
    have k2 : a + u ≤ (a - u) * ((2:ℕ) * (2 * u / η) + 1) := by
      push_cast
      have : 2 * u ≤ (a - u) * (2 * (2 * u / η)) := by
        rw [show (a - u) * (2 * (2 * u / η)) = 2 * u * ((a - u) * 2 / η) by ring]
        refine le_mul_of_one_le_right (by linarith) ((one_le_div h0).2 (by linarith))
      linarith
    exact k2.trans (mul_le_mul_of_nonneg_left k1 p2.le)
  -- the exponents
  have ex : 2 * u / η ≤ 4 * (B * η * u) := by
    rw [div_le_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left B0 u0]
  have e1 : -(B * (a - u - 1) ^ 2) + 4 * (B * η * u) = -(B * (a + u - 1) ^ 2) := by simp only [a]; ring
  unfold hd
  rw [← e1, exp_add, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (sqrt_pos.2 p2) (sqrt_pos.2 p3)]
  calc _ ≤ exp (-(B * (a - u - 1) ^ 2)) * (√(a - u) * exp (4 * (B * η * u))) := by gcongr; exact q.trans (by gcongr)
    _ = _ := by ring

section
variable {B η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hB : 6 / η ^ 2 ≤ B)
include h0 h1 hB

/-- The part near `0` is smaller than the part between `2 - 2η` and `2 - η`. -/
lemma hd_ii : IntervalIntegrable (hd B) volume 0 (η / 2) ∧ ∫ r in (0:ℝ)..(η / 2), (√r)⁻¹ = 2 * √(η / 2)
    ∧ IntervalIntegrable (fun r : ℝ => (√r)⁻¹) volume 0 (η / 2) := by
  have e : ∀ r : ℝ, 0 ≤ r → r ^ (-(1/2) : ℝ) = (√r)⁻¹ := fun r hr => by rw [rpow_neg hr, sqrt_eq_rpow]
  have sq : IntervalIntegrable (fun r : ℝ => (√r)⁻¹) volume 0 (η / 2) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := η / 2) (r := -(1/2)) (by norm_num)
    refine this.congr fun r hr => ?_
    rw [uIoc_of_le (by positivity)] at hr
    exact e r hr.1.le
  refine ⟨sq.mul_continuousOn (g := fun r => exp (-(B * (r - 1) ^ 2))) (by fun_prop), ?_, sq⟩
  have h := integral_rpow (a := 0) (b := η / 2) (r := -(1/2)) (Or.inl (by norm_num))
  rw [intervalIntegral.integral_congr (g := fun r : ℝ => (√r)⁻¹) fun r hr => ?_] at h
  · rw [h, zero_rpow (by norm_num), sqrt_eq_rpow]; norm_num; ring
  · rw [uIcc_of_le (by positivity)] at hr
    exact e r hr.1

/-- The part near `0` is smaller than the part between `2 - 2η` and `2 - η`. -/
lemma tails : ∫ r in (0:ℝ)..(η / 2), hd B r ≤ ∫ r in (2 - 2 * η)..(2 - η), hd B r := by
  have B0 : 6 ≤ B * η ^ 2 := (div_le_iff₀ (by positivity)).1 hB
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) hB
  obtain ⟨i1, v, i2⟩ := hd_ii (B := B) h0 h1 hB
  set E := exp (-(B * (1 - η) ^ 2)) with hE
  have E0 : 0 < E := exp_pos _
  have up : ∫ r in (0:ℝ)..(η / 2), hd B r ≤ η / 2 * E := by
    have m : ∫ r in (0:ℝ)..(η / 2), hd B r ≤ ∫ r in (0:ℝ)..(η / 2), (√r)⁻¹ * exp (-(B * (1 - η / 2) ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by positivity) i1 (i2.mul_const _) fun r hr => ?_
      unfold hd
      have : (1 - η / 2) ^ 2 ≤ (r - 1) ^ 2 := by nlinarith [hr.1, hr.2]
      gcongr
    rw [intervalIntegral.integral_mul_const, v] at m
    have s1 : 2 * √(η / 2) ≤ 1 := by
      have : √(η / 2) ≤ 1 / 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      linarith
    have k : exp (-(B * (1 - η / 2) ^ 2)) ≤ η / 2 * E := by
      have e : -(B * (1 - η / 2) ^ 2) = -(B * (η - 3 / 4 * η ^ 2)) + -(B * (1 - η) ^ 2) := by ring
      rw [e, exp_add]
      refine mul_le_mul_of_nonneg_right ?_ E0.le
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
      refine le_trans ?_ (add_one_le_exp _)
      have : (η / 2)⁻¹ ≤ B * (η - 3 / 4 * η ^ 2) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : B * (η - 3 / 4 * η ^ 2) * (η / 2) = B * η ^ 2 * ((1 - 3 / 4 * η) / 2) := by ring
        rw [this]
        nlinarith
      linarith
    calc _ ≤ _ := m
      _ ≤ 1 * exp (-(B * (1 - η / 2) ^ 2)) := mul_le_mul_of_nonneg_right s1 (exp_pos _).le
      _ ≤ _ := by rw [one_mul]; exact k
  have lo : η / 2 * E ≤ ∫ r in (2 - 2 * η)..(2 - η), hd B r := by
    have c : ContinuousOn (hd B) (Icc (2 - 2 * η) (2 - η)) := by
      unfold hd
      refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_) (by fun_prop)
      exact (sqrt_pos.2 (by linarith [hr.1])).ne'
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => 1 / 2 * E) (g := hd B) (a := 2 - 2 * η)
      (b := 2 - η) (by linarith) intervalIntegrable_const (c.intervalIntegrable_of_Icc (by linarith)) fun r hr => by
        unfold hd
        have r0 : 0 < r := by linarith [hr.1]
        have a1 : 1 / 2 ≤ (√r)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (sqrt_pos.2 r0) (sqrt_le_iff.2 ⟨by norm_num, by linarith [hr.2]⟩)
        have a2 : (r - 1) ^ 2 ≤ (1 - η) ^ 2 := by nlinarith [hr.1, hr.2]
        have a3 : E ≤ exp (-(B * (r - 1) ^ 2)) := exp_le_exp.2 (by nlinarith)
        exact mul_le_mul a1 a3 E0.le (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  exact up.trans lo

/-- **The one-dimensional estimate**: odd moments of `s² - (1-η)` are non-negative. -/
theorem odd_moment {n : ℕ} (hn : Odd n) : 0 ≤ ∫ s : ℝ, (s ^ 2 - (1 - η)) ^ n * exp (-(B * (s ^ 2 - 1) ^ 2)) := by
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) hB
  set a := 1 - η with ha
  have a0 : 0 < a := by linarith
  set F : ℝ → ℝ := fun r => (r - a) ^ n * hd B r with hF
  -- in the variable `r = s²`
  have T : Integrable fun s : ℝ => (s ^ 2 - a) ^ n * exp (-(B * (s ^ 2 - 1) ^ 2)) := by
    have hN : ∀ s : ℝ, 0 ≤ s ^ 2 := sq_nonneg
    have t : Tm (fun s : ℝ => s ^ 2) fun s => s := .of_sq measurable_id fun _ => le_rfl
    have : Tm (fun s : ℝ => s ^ 2) fun s => (s ^ 2 + -a) ^ n := (Tm.add hN (t.pow 2) (Tm.const _)).pow n
    simpa only [sub_eq_add_neg] using well_integrable.1 (Tm.int (well_law Bp).gauss this)
  have e1 : ∫ s : ℝ, (s ^ 2 - a) ^ n * exp (-(B * (s ^ 2 - 1) ^ 2)) = ∫ r in Ioi (0:ℝ), F r := by
    have := integral_comp_abs (f := fun s : ℝ => (s ^ 2 - a) ^ n * exp (-(B * (s ^ 2 - 1) ^ 2)))
    simp only [sq_abs] at this
    rw [this, half_line fun r => (r - a) ^ n * exp (-(B * (r - 1) ^ 2)), ← mul_assoc, mul_one_div_cancel two_ne_zero,
      one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [hF, hd]; ring
  have iF : IntegrableOn F (Ioi 0) := by
    rw [← integrableOn_Ioi_comp_rpow_iff F two_ne_zero]
    refine ((T.const_mul 2).integrableOn).congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs : (0:ℝ) < s := hs
    have e : s ^ (2:ℝ) = s ^ 2 := by exact_mod_cast rpow_natCast s 2
    simp only [hF, hd, e, sqrt_sq hs.le, smul_eq_mul, abs_two]
    rw [show (2:ℝ) - 1 = 1 by norm_num, rpow_one]
    field_simp
  have ii : ∀ x y : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable F volume x y := fun x y hx hy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2 (iF.mono_set fun r hr => lt_of_le_of_lt hx hr.1)
  obtain ⟨i1, -, -⟩ := hd_ii (B := B) h0 h1 hB
  -- near zero
  have p1 : -(a ^ n * ∫ r in (0:ℝ)..(η / 2), hd B r) ≤ ∫ r in (0:ℝ)..(η / 2), F r := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on (by positivity) (i1.const_mul _).neg (ii _ _ le_rfl (by positivity))
      fun r hr => ?_
    have : -a ^ n ≤ (r - a) ^ n := by
      rw [← hn.neg_pow]
      exact hn.strictMono_pow.monotone (by linarith [hr.1])
    have := mul_le_mul_of_nonneg_right this (hd_nonneg B r)
    simp only [hF]; linarith
  -- the symmetric part
  have p2 : 0 ≤ ∫ r in (η / 2)..(2 * a - η / 2), F r := by
    have c := intervalIntegral.integral_comp_sub_left F (2 * a) (a := η / 2) (b := 2 * a - η / 2)
    rw [sub_sub_cancel] at c
    have j1 := ii (η / 2) (2 * a - η / 2) (by positivity) (by linarith)
    have j2 : IntervalIntegrable (fun r => F (2 * a - r)) volume (η / 2) (2 * a - η / 2) := by
      have := (j1.comp_sub_left (2 * a)).symm
      rwa [sub_sub_cancel] at this
    have : 0 ≤ ∫ r in (η / 2)..(2 * a - η / 2), (F r + F (2 * a - r)) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun r hr => ?_
      have e : F r + F (2 * a - r) = (r - a) ^ n * (hd B r - hd B (2 * a - r)) := by
        simp only [hF]
        rw [show 2 * a - r - a = -(r - a) by ring, hn.neg_pow]; ring
      rw [e]
      rcases le_total a r with h | h
      · have := hd_refl h0 h1 hB (u := r - a) (by linarith) (by linarith [hr.2])
        rw [← ha, show a - (r - a) = 2 * a - r by ring, show a + (r - a) = r by ring] at this
        exact mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
      · have := hd_refl h0 h1 hB (u := a - r) (by linarith) (by linarith [hr.1])
        rw [← ha, show a - (a - r) = r by ring, show a + (a - r) = 2 * a - r by ring] at this
        exact mul_nonneg_of_nonpos_of_nonpos (hn.pow_nonpos (by linarith)) (by linarith)
    rw [intervalIntegral.integral_add j1 j2, c] at this
    linarith
  -- the far part
  have p3 : a ^ n * (∫ r in (2 - 2 * η)..(2 - η), hd B r) ≤ ∫ r in Ioi (2 * a - η / 2), F r := by
    have s1 : ∫ r in (2 - 2 * η)..(2 - η), F r ≤ ∫ r in Ioi (2 * a - η / 2), F r := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set (iF.mono_set (Ioi_subset_Ioi (by linarith))) ?_ ?_
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
        have : 2 * a - η / 2 < r := hr
        exact mul_nonneg (pow_nonneg (by linarith) _) (hd_nonneg _ _)
      · refine Eventually.of_forall fun r hr => ?_
        have hr : r ∈ Ioc (2 - 2 * η) (2 - η) := hr
        have := hr.1
        change 2 * a - η / 2 < r
        linarith
    refine le_trans ?_ s1
    rw [← intervalIntegral.integral_const_mul]
    have c : ContinuousOn (hd B) (Icc (2 - 2 * η) (2 - η)) := by
      unfold hd
      refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_) (by fun_prop)
      exact (sqrt_pos.2 (by linarith [hr.1])).ne'
    refine intervalIntegral.integral_mono_on (by linarith)
      ((c.intervalIntegrable_of_Icc (by linarith)).const_mul _) (ii _ _ (by linarith) (by linarith)) fun r hr => ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0.le (by linarith [hr.1]) n) (hd_nonneg _ _)
  have t := mul_le_mul_of_nonneg_left (tails h0 h1 hB) (pow_nonneg a0.le n)
  -- together
  have sp1 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := 2 * a - η / 2) iF
    (iF.mono_set (Ioi_subset_Ioi (by linarith)))
  have sp2 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (η / 2) le_rfl (by positivity))
    (ii (η / 2) (2 * a - η / 2) (by positivity) (by linarith))
  rw [e1, ← sp1, ← sp2]
  linarith

/-- **The moment condition of Wells**, for all powers. -/
theorem wells_moments (m n : ℕ) :
    0 ≤ ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂(well B).prod (ising √(1 - η)) := by
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) hB
  have L := well_law Bp
  have L' := ising_law √(1 - η)
  have := L.fin
  have := L'.fin
  set T := √(1 - η) with hT
  have T0 : 0 ≤ T := sqrt_nonneg _
  have T2 : T ^ 2 = 1 - η := sq_sqrt (by linarith)
  -- integrate over the Ising spin
  set g : ℝ → ℝ := fun s => (s + T) ^ m * (s - T) ^ n + (s - T) ^ m * (s + T) ^ n with hg
  have e : ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂(well B).prod (ising T) = ∫ s, g s ∂well B := by
    rw [integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [ising_int, hg, sub_neg_eq_add, ← sub_eq_add_neg]
    · have hN : ∀ e : ℝ × ℝ, 0 ≤ e.1 ^ 2 + e.2 ^ 2 := fun e => by positivity
      have t1 : Tm (fun e : ℝ × ℝ => e.1 ^ 2 + e.2 ^ 2) fun e => e.1 :=
        .of_sq measurable_fst fun e => by linarith [sq_nonneg e.2]
      have t2 : Tm (fun e : ℝ × ℝ => e.1 ^ 2 + e.2 ^ 2) fun e => e.2 :=
        .of_sq measurable_snd fun e => by linarith [sq_nonneg e.1]
      have t3 := Tm.add hN t1 ((Tm.const (-1)).mul t2)
      simp only [neg_one_mul, ← sub_eq_add_neg] at t3
      refine Tm.int (fun c => ?_) (((Tm.add hN t1 t2).pow m).mul (t3.pow n))
      exact ((L.gauss c).mul_prod (L'.gauss c)).congr (ae_of_all _ fun e => by simp only [mul_add, exp_add])
  rw [e]
  -- the case of two odd powers
  have main : ∀ {n k : ℕ}, Odd n → Even k → 0 ≤ ∫ s, (s ^ 2 - T ^ 2) ^ n * PP T k s ∂well B := fun {n k} hn hk => by
    have hN : ∀ s : ℝ, 0 ≤ s ^ 2 := sq_nonneg
    have t : Tm (fun s : ℝ => s ^ 2) fun s => s := .of_sq measurable_id fun _ => le_rfl
    have t1 : Tm (fun s : ℝ => s ^ 2) fun s => (s ^ 2 + -T ^ 2) ^ n := (Tm.add hN (t.pow 2) (Tm.const _)).pow n
    have t2 : Tm (fun s : ℝ => s ^ 2) fun s => (s + T) ^ k + (s + -T) ^ k :=
      Tm.add hN ((Tm.add hN t (Tm.const _)).pow k) ((Tm.add hN t (Tm.const _)).pow k)
    simp only [← sub_eq_add_neg] at t1 t2
    have i1 := Tm.int L.gauss (t1.mul (Tm.const (PP T k T)))
    have i2 := Tm.int L.gauss (t1.mul t2)
    refine le_trans ?_ (integral_mono i1 i2 fun s => PP_sign T0 hk hn s)
    rw [integral_mul_const, well_int, T2]
    exact mul_nonneg (odd_moment h0 h1 hB hn) (pw_mono T0 T0 le_rfl k).1.1
  have odd0 : (∀ s, g (-s) = -g s) → ∫ s, g s ∂well B = 0 := fun h => by
    have := L.even.integral_comp' (f := MeasurableEquiv.neg ℝ) g
    change ∫ s : ℝ, g (-s) ∂well B = _ at this
    simp only [h, integral_neg] at this
    linarith
  have n1 : ∀ s : ℝ, -s + T = -(s - T) := fun s => by ring
  have n2 : ∀ s : ℝ, -s - T = -(s + T) := fun s => by ring
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · exact integral_nonneg fun s => add_nonneg (mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _))
      (mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _))
  · refine (odd0 fun s => ?_).ge
    simp only [hg, n1, n2, hm.neg_pow, hn.neg_pow]; ring
  · refine (odd0 fun s => ?_).ge
    simp only [hg, n1, n2, hm.neg_pow, hn.neg_pow]; ring
  · have sq : ∀ s : ℝ, s ^ 2 - T ^ 2 = (s + T) * (s - T) := fun s => by ring
    rcases le_total n m with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (hn.add_odd h) (Nat.not_even_iff_odd.2 hm)
      refine (main hn hk).trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
      simp only [hg, PP, sq, mul_pow, pow_add]; ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (hm.add_odd h) (Nat.not_even_iff_odd.2 hn)
      refine (main hm hk).trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
      simp only [hg, PP, sq, mul_pow, pow_add]; ring

end

/-! ## The comparison theorem -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Change of the unit of the field. -/
lemma G_scale (ρ : Measure ℝ) [IsFiniteMeasure ρ] (c : ℝ) (J : Matrix ι ι ℝ) (x z : ι) :
    G (ρ.map fun t => c * t) J x z = c ^ 2 * G ρ (fun x y => c ^ 2 * J x y) x z := by
  have m : Measurable fun (φ : ι → ℝ) i => c * φ i := by fun_prop
  have e : free ι (ρ.map fun t => c * t) = (free ι ρ).map fun φ i => c * φ i :=
    (Measure.pi_map_pi fun _ => (measurable_const_mul c).aemeasurable).symm
  have p : ∀ φ : ι → ℝ, pair J (fun i => c * φ i) = pair (fun x y => c ^ 2 * J x y) φ := fun φ => by
    unfold pair
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have f1 : Measurable fun φ : ι → ℝ => φ x * φ z * exp (pair J φ) := by fun_prop
  have f2 : Measurable fun φ : ι → ℝ => exp (pair J φ) := by fun_prop
  unfold G ev
  rw [e, integral_map m.aemeasurable f1.aestronglyMeasurable, integral_map m.aemeasurable f2.aestronglyMeasurable]
  simp only [p]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun φ => by ring)

lemma ising_scale (T : ℝ) : ising T = (ising 1).map fun t => T * t := by
  unfold ising
  have m : Measurable fun t : ℝ => T * t := by fun_prop
  rw [Measure.map_add _ _ m, Measure.map_dirac' m, Measure.map_dirac' m, mul_one, mul_neg_one]

/-- **Lemma "after Wells"**, with the explicit constant `B(η) = 6/η²`. -/
theorem wells {B η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hB : 6 / η ^ 2 ≤ B) {K : Matrix ι ι ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (x y : ι) : (1 - η) * G (ising 1) (fun x y => (1 - η) * K x y) x y ≤ G (well B) K x y := by
  have := (ising_law 1).fin
  have h := compare (well_law (lt_of_lt_of_le (by positivity) hB)) (ising_law √(1 - η)) (wells_moments h0 h1 hB) hK
    (fun x y => le_rfl) x y
  rwa [ising_scale, G_scale, sq_sqrt (by linarith)] at h

end DSTriviality.Spin
