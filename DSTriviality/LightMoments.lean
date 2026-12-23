import DSTriviality.LightFields
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Light fields: convergence of moments and the kurtosis of the limit

All moments of the constant mode converge.  For `κ = 0` its kurtosis tends to `Γ(1/4)² / (4 Γ(3/4)²)`, which is
less than the Gaussian value `3`.
-/

open MeasureTheory Filter Topology Real

namespace DSTriviality

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure X} [IsFiniteMeasure μ]
  {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → X → ℝ} {G : ℝ}

/-- At fixed constant mode, the averaged weight is close to the limiting one. -/
lemma inner_bound (h : FreeField μ P ψ G) (ℓ κ y : ℝ) :
    |(∫ ω, exp (-action μ ℓ κ y (ψ ω)) ∂P) - exp (-zeroAction μ κ y)|
      ≤ exp (-zeroAction μ κ y) * (vol μ * (2 * y ^ 2 * (ℓ ^ 2 * G) + 9 / 4 * (ℓ ^ 2 * G) ^ 2)) := by
  have mS := action_measurable h ℓ κ
  have i1 : Integrable (fun ω => exp (-action μ ℓ κ y (ψ ω))) P := by
    refine (integrable_const (exp (-zeroAction μ κ y))).mono'
      (mS.neg.exp.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (neg_le_neg (h.action_lower ℓ κ y ω))
  have e : (∫ ω, exp (-action μ ℓ κ y (ψ ω)) ∂P) - exp (-zeroAction μ κ y)
      = ∫ ω, (exp (-action μ ℓ κ y (ψ ω)) - exp (-zeroAction μ κ y)) ∂P := by
    rw [integral_sub i1 (integrable_const _)]; simp
  obtain ⟨ei, eb⟩ := h.excess_mean ℓ y
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ei.const_mul (exp (-zeroAction μ κ y))) (ae_of_all _ fun ω => ?_)).trans ?_
  · have lo := h.action_lower ℓ κ y ω
    have up := h.action_upper ℓ κ y ω
    have e1 : exp (-action μ ℓ κ y (ψ ω)) = exp (-zeroAction μ κ y)
        * exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y)) := by rw [← exp_add]; congr 1; ring
    have e2 := add_one_le_exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y))
    have e3 : exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have pos := exp_pos (-zeroAction μ κ y)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by rw [e1]; nlinarith), e1]
    calc _ = exp (-zeroAction μ κ y) * (1 - exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y))) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left eb (exp_pos _).le

/-- The `2k`-th moment of the constant mode, before normalisation, with an error linear in `ε = √λ G`. -/
theorem moment_bound (hV : 0 < vol μ) (h : FreeField μ P ψ G) (ℓ κ : ℝ) (k : ℕ) :
    |(∫ y : ℝ, ∫ ω, y ^ (2 * k) * exp (-action μ ℓ κ y (ψ ω)) ∂P) - ∫ y : ℝ, y ^ (2 * k) * exp (-zeroAction μ κ y)|
      ≤ (ℓ ^ 2 * G) * (2 * vol μ * ∫ y : ℝ, y ^ (2 * (k + 1)) * exp (-zeroAction μ κ y))
        + (ℓ ^ 2 * G) ^ 2 * (9 / 4 * vol μ * ∫ y : ℝ, y ^ (2 * k) * exp (-zeroAction μ κ y)) := by
  have mS := action_measurable h ℓ κ
  simp only [integral_const_mul]
  set I : ℝ → ℝ := fun y => ∫ ω, exp (-action μ ℓ κ y (ψ ω)) ∂P with hI
  have mI : Measurable I := (mS.neg.exp.stronglyMeasurable.integral_prod_right').measurable
  have wk := weight_int (μ := μ) hV κ k
  have wk1 := weight_int (μ := μ) hV κ (k + 1)
  have k0 : ∀ y : ℝ, 0 ≤ y ^ (2 * k) := fun y => (even_two_mul k).pow_nonneg y
  have Ile : ∀ y, |I y| ≤ exp (-zeroAction μ κ y) := fun y => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (exp (-zeroAction μ κ y))) (ae_of_all _ fun ω => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (neg_le_neg (h.action_lower ℓ κ y ω))
  have i1 : Integrable (fun y : ℝ => y ^ (2 * k) * I y) := by
    refine wk.mono' ((measurable_id.pow_const _).mul mI).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (k0 y)]
    exact mul_le_mul_of_nonneg_left (Ile y) (k0 y)
  have b := (wk1.const_mul ((ℓ ^ 2 * G) * (2 * vol μ))).add (wk.const_mul ((ℓ ^ 2 * G) ^ 2 * (9 / 4 * vol μ)))
  rw [← integral_sub i1 wk, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le b (ae_of_all _ fun y => ?_)).trans (le_of_eq ?_)
  · rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (k0 y)]
    refine (mul_le_mul_of_nonneg_left (inner_bound h ℓ κ y) (k0 y)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]; ring
  · simp only [Pi.add_apply]
    rw [integral_add (wk1.const_mul _) (wk.const_mul _), integral_const_mul, integral_const_mul]
    ring

/-- **All moments of the constant mode converge** to those of the quartic law. -/
theorem moments_limit (hV : 0 < vol μ) (κ : ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (ψ : ∀ n, Ω n → X → ℝ)
    (G ℓ : ℕ → ℝ) (h : ∀ n, FreeField μ (P n) (ψ n) (G n))
    (hε : Tendsto (fun n => ℓ n ^ 2 * G n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => expect μ (P n) (ψ n) (ℓ n) κ (fun z => z.1 ^ (2 * k))) atTop
      (𝓝 ((∫ y : ℝ, y ^ (2 * k) * exp (-zeroAction μ κ y)) / ∫ y : ℝ, exp (-zeroAction μ κ y))) := by
  have key : ∀ k : ℕ, Tendsto (fun n => ∫ y : ℝ, ∫ ω, y ^ (2 * k) * exp (-action μ (ℓ n) κ y (ψ n ω)) ∂(P n)) atTop
      (𝓝 (∫ y : ℝ, y ^ (2 * k) * exp (-zeroAction μ κ y))) := fun k => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => moment_bound hV (h n) (ℓ n) κ k) ?_
    simpa using (hε.mul_const (2 * vol μ * ∫ y : ℝ, y ^ (2 * (k + 1)) * exp (-zeroAction μ κ y))).add
      ((hε.pow 2).mul_const (9 / 4 * vol μ * ∫ y : ℝ, y ^ (2 * k) * exp (-zeroAction μ κ y)))
  have hd := key 0
  simp only [mul_zero, pow_zero, one_mul] at hd
  exact (key k).div hd (weight_pos hV κ).ne'

/-! ## The kurtosis -/

/-- Even moments of `exp(-b y⁴)`. -/
lemma quartic_moment {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k) * exp (-(b * y ^ 4)) = 1 / 2 * b ^ (-((2 * k + 1 : ℝ) / 4)) * Gamma ((2 * k + 1) / 4) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 4) (q := (2 * k : ℕ)) (b := b) (by norm_num)
    (by have : (0:ℝ) ≤ (2 * k : ℕ) := Nat.cast_nonneg _
        linarith) hb
  have e : ∫ y : ℝ, y ^ (2 * k) * exp (-(b * y ^ 4)) = ∫ y : ℝ, (fun t : ℝ => t ^ (2 * k) * exp (-(b * t ^ 4))) |y| := by
    congr 1; ext y
    simp only [(even_two_mul k).pow_abs, (by decide : Even 4).pow_abs]
  rw [e, integral_comp_abs (f := fun t : ℝ => t ^ (2 * k) * exp (-(b * t ^ 4)))]
  have e2 : ∫ x in Set.Ioi (0:ℝ), x ^ (2 * k) * exp (-(b * x ^ 4))
      = ∫ x in Set.Ioi (0:ℝ), x ^ (((2 * k : ℕ) : ℝ)) * exp (-b * x ^ (4:ℝ)) := by
    congr 1; ext x
    rw [Real.rpow_natCast, show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
  rw [e2, h]
  push_cast
  rw [neg_div]
  ring

/-- **Kurtosis of the quartic law** `exp(-b y⁴)`. -/
theorem quartic_kurtosis {b : ℝ} (hb : 0 < b) :
    ((∫ y : ℝ, y ^ 4 * exp (-(b * y ^ 4))) / ∫ y : ℝ, exp (-(b * y ^ 4)))
      / ((∫ y : ℝ, y ^ 2 * exp (-(b * y ^ 4))) / ∫ y : ℝ, exp (-(b * y ^ 4))) ^ 2
      = Gamma (1 / 4) ^ 2 / (4 * Gamma (3 / 4) ^ 2) := by
  have m0 := quartic_moment hb 0
  have m2 := quartic_moment hb 1
  have m4 := quartic_moment hb 2
  norm_num at m0 m2 m4
  have g5 : Gamma (5 / 4) = 1 / 4 * Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have p1 : 0 < Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have p3 : 0 < Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  set c := b ^ (-(1 / 4) : ℝ) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos hb _
  have c3 : b ^ (-(3 / 4) : ℝ) = c ^ 3 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have c5 : b ^ (-(5 / 4) : ℝ) = c ^ 5 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  rw [m0, m2, m4, g5, c3, c5]
  field_simp

/-- The kurtosis of the quartic law is below the Gaussian value `3`. -/
theorem kurtosis_lt_three : Gamma (1 / 4) ^ 2 / (4 * Gamma (3 / 4) ^ 2) < 3 := by
  have p1 : 0 < Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have p3 : 0 < Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  -- reflection formula
  have hrefl : Gamma (1 / 4) * Gamma (3 / 4) = π * √2 := by
    have := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring, Real.sin_pi_div_four] at this
    rw [this]
    have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have s0 : 0 < √2 := by positivity
    field_simp
    linarith
  -- log-convexity bounds `Γ(9/4)`
  have conv : Gamma (9 / 4) ≤ (2:ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 2) (t := 3) (a := 3 / 4) (b := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have g2 : Gamma 2 = 1 := Real.Gamma_two
    have g3 : Gamma 3 = 2 := by
      rw [show (3:ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g2]; norm_num
    rw [g2, g3, Real.one_rpow, one_mul] at this
    convert this using 2; norm_num
  have g9 : Gamma (9 / 4) = 5 / 16 * Gamma (1 / 4) := by
    rw [show (9 / 4 : ℝ) = (1 / 4 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num)]
    ring
  have four : (5 / 16 * Gamma (1 / 4)) ^ 4 ≤ 2 := by
    rw [← g9]
    calc Gamma (9 / 4) ^ 4 ≤ ((2:ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
          have : 0 < Gamma (9 / 4) := Real.Gamma_pos_of_pos (by norm_num)
          gcongr
      _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have sq : Gamma (1 / 4) ^ 2 * Gamma (3 / 4) ^ 2 = 2 * π ^ 2 := by
    rw [← mul_pow, hrefl, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have pi3 := Real.pi_gt_d2
  rw [div_lt_iff₀ (by positivity)]
  have a : Gamma (1 / 4) ^ 4 < 12 * (2 * π ^ 2) := by nlinarith
  rw [← sq] at a
  have : 0 < Gamma (1 / 4) ^ 2 := by positivity
  nlinarith

/-- **The corollary of Theorem 3.**  At `κ = 0`, along any sequence with `√λ G → 0`, the kurtosis of the average field
tends to `Γ(1/4)² / (4 Γ(3/4)²)`.  By `kurtosis_lt_three` this is not the Gaussian value. -/
theorem kurtosis_limit (hV : 0 < vol μ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (ψ : ∀ n, Ω n → X → ℝ)
    (G ℓ : ℕ → ℝ) (h : ∀ n, FreeField μ (P n) (ψ n) (G n))
    (hε : Tendsto (fun n => ℓ n ^ 2 * G n) atTop (𝓝 0)) :
    Tendsto (fun n => expect μ (P n) (ψ n) (ℓ n) 0 (fun z => z.1 ^ 4)
        / expect μ (P n) (ψ n) (ℓ n) 0 (fun z => z.1 ^ 2) ^ 2) atTop
      (𝓝 (Gamma (1 / 4) ^ 2 / (4 * Gamma (3 / 4) ^ 2))) := by
  have m4 := moments_limit hV 0 P ψ G ℓ h hε 2
  have m2 := moments_limit hV 0 P ψ G ℓ h hε 1
  norm_num at m4 m2
  have e : ∀ y : ℝ, zeroAction μ 0 y = vol μ / 4 * y ^ 4 := fun y => by unfold zeroAction; ring
  simp only [e] at m4 m2
  have p2 : 0 < (∫ y : ℝ, y ^ 2 * exp (-(vol μ / 4 * y ^ 4))) / ∫ y : ℝ, exp (-(vol μ / 4 * y ^ 4)) := by
    have hb : 0 < vol μ / 4 := by positivity
    have a := quartic_moment hb 1
    have c := quartic_moment hb 0
    norm_num at a c
    rw [a, c]
    have p1 : 0 < Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have p3 : 0 < Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  rw [← quartic_kurtosis (b := vol μ / 4) (by positivity)]
  exact m4.div (m2.pow 2) (pow_pos p2 2).ne'

end DSTriviality
