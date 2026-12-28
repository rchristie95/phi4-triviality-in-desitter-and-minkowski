import FixedCoupling.RgSmaA6
import FixedCoupling.RgCrB2
import FixedCoupling.RgBxTor

/-!
# Package P1, part 7: the potential of the spins with a site-dependent mass, its lower bound, and the law of `φ' = φ/√r`
-/
open Finset MeasureTheory ProbabilityTheory Matrix
namespace Rg
variable {M : ℕ} [NeZero M]

/-- `V₀` with the lump `τ`. -/
noncomputable def sma_U (g z ν : ℝ) (τ φ : norm_Site 4 M → ℝ) : ℝ := crB_U g z ν φ + ∑ x, τ x / 2 * φ x ^ 2

lemma sma_U_meas (g z ν : ℝ) (τ : norm_Site 4 M → ℝ) : Measurable (sma_U (M := M) g z ν τ) := by
  have := crB_U_meas (M := M) g z ν
  unfold sma_U
  exact this.add (by fun_prop)

/-- The quartic term dominates. -/
lemma sma_U_low {g : ℝ} (hg : 0 < g) (z ν : ℝ) (τ : norm_Site 4 M → ℝ) : ∃ B : ℝ, ∀ φ, Real.exp (-sma_U g z ν τ φ) ≤ B := by
  set c : ℝ := 8 * |z| + |ν| / 2 + ∑ x, |τ x| with hc
  have c0 : 0 ≤ c := by positivity
  refine ⟨Real.exp (∑ _x : norm_Site 4 M, c ^ 2 / g), fun φ => Real.exp_le_exp.2 ?_⟩
  have h1 : ∑ x, ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 ≤ 16 * ∑ x, φ x ^ 2 := by
    rw [sum_comm]
    have e : ∀ μ : Fin 4, ∑ x, (φ (x + Pi.single μ 1) - φ x) ^ 2 ≤ 4 * ∑ x, φ x ^ 2 := fun μ => by
      have h : ∑ x : norm_Site 4 M, φ (x + Pi.single μ 1) ^ 2 = ∑ x, φ x ^ 2 := by
        simpa using Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 M)) fun x => φ x ^ 2
      calc _ ≤ ∑ x : norm_Site 4 M, (2 * φ (x + Pi.single μ 1) ^ 2 + 2 * φ x ^ 2) := sum_le_sum fun x _ => by nlinarith [sq_nonneg (φ (x + Pi.single μ 1) + φ x)]
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h]; ring
    refine (sum_le_sum fun μ _ => e μ).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h0 : 0 ≤ ∑ x, ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 := by positivity
  have hz : -(8 * |z|) * ∑ x, φ x ^ 2 ≤ z / 2 * ∑ x, ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 := by
    have a := neg_abs_le z
    nlinarith [abs_nonneg z]
  have e : sma_U g z ν τ φ = ∑ x, (g / 4 * φ x ^ 4 + ν / 2 * φ x ^ 2 + τ x / 2 * φ x ^ 2) + z / 2 * ∑ x, ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 := by
    unfold sma_U crB_U; simp only [sum_add_distrib, mul_sum]; ring
  have h2 : ∑ x, (-(c ^ 2 / g) + 8 * |z| * φ x ^ 2) ≤ ∑ x, (g / 4 * φ x ^ 4 + ν / 2 * φ x ^ 2 + τ x / 2 * φ x ^ 2) := by
    refine sum_le_sum fun x _ => ?_
    have t : |τ x| ≤ ∑ x, |τ x| := single_le_sum (f := fun x => |τ x|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have k : c * φ x ^ 2 ≤ g / 4 * φ x ^ 4 + c ^ 2 / g := by
      have : g / 4 * φ x ^ 4 + c ^ 2 / g - c * φ x ^ 2 = (g * φ x ^ 2 / 2 - c) ^ 2 / g := by field_simp; ring
      have h : 0 ≤ (g * φ x ^ 2 / 2 - c) ^ 2 / g := by positivity
      linarith
    have n1 : -(|ν| / 2) * φ x ^ 2 ≤ ν / 2 * φ x ^ 2 := mul_le_mul_of_nonneg_right (by linarith [neg_abs_le ν]) (sq_nonneg _)
    have n2 : -(∑ x, |τ x|) * φ x ^ 2 ≤ τ x / 2 * φ x ^ 2 := mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (τ x), abs_nonneg (τ x)]) (sq_nonneg _)
    rw [hc] at k ⊢
    nlinarith
  rw [e]
  have h3 : ∑ x, (-(c ^ 2 / g) + 8 * |z| * φ x ^ 2) = -(∑ _x : norm_Site 4 M, c ^ 2 / g) + 8 * |z| * ∑ x, φ x ^ 2 := by rw [sum_add_distrib, sum_neg_distrib, mul_sum]
  linarith

/-- `V₀(Λ)` with the lump. -/
lemma sma_U_VX {E : fl_Par} (v : ℝ × ℝ × ℝ) (τ φ : E.Fld) : st_VX (fl_V0 (crit_V v : E.Pot) τ) univ φ = (sma_U v.1 v.2.1 v.2.2 τ φ : ℂ) := by
  have h := crB_U_VX (L := E.L) (N := E.N) v φ
  rw [sma_U, Complex.ofReal_add, ← h]
  simp only [st_VX, Finset.sum_apply]
  rw [Complex.ofReal_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [st_Vx, fl_V0, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  congr 1
  simp [st_mon]

/-- The action of the spins at `φ = √r φ'`. -/
lemma sma_E {l m2 g z ν : ℝ} {ν' τ : norm_Site 4 M → ℝ} (hr : 0 < 1 + z) (hg : g = l * (1 + z) ^ 2) (hν : ∀ x, (1 + z) * ν' x = m2 + ν + τ x) (φ : norm_Site 4 M → ℝ) :
    bx_torE l ν' (√(1 + z) • φ) = sma_U g z ν τ φ + 1 / 2 * (φ ⬝ᵥ cov_lam (cov_unit M) 1 m2 *ᵥ φ) := by
  have s2 : √(1 + z) ^ 2 = 1 + z := Real.sq_sqrt hr.le
  have s4 : √(1 + z) ^ 4 = (1 + z) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, s2]
  have e : bx_torE l ν' (√(1 + z) • φ) = ∑ x, (1 / 4 * l * (1 + z) ^ 2 * φ x ^ 4 + 1 / 2 * ((1 + z) * ν' x) * φ x ^ 2) +
      1 / 2 * (1 + z) * ∑ x, φ x * ∑ μ : Fin 4, (2 * φ x - φ (x + Pi.single μ 1) - φ (x - Pi.single μ 1)) := by
    rw [bx_torE, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, mul_pow, s2, s4]
    have : ∑ i : Fin 4, (2 * (√(1 + z) * φ x) - √(1 + z) * φ (x + Pi.single i 1) - √(1 + z) * φ (x - Pi.single i 1)) =
        √(1 + z) * ∑ μ : Fin 4, (2 * φ x - φ (x + Pi.single μ 1) - φ (x - Pi.single μ 1)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]
    linear_combination (1 / 2 * φ x * ∑ μ : Fin 4, (2 * φ x - φ (x + Pi.single μ 1) - φ (x - Pi.single μ 1))) * s2
  rw [e, crB_grad, crB_form, sma_U, crB_U]
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [hν, hg]; ring

/-- **The law of `φ' = φ/√r`** relative to `N(0,(-Δ+m²)⁻¹)`. -/
theorem sma_spin {l m2 g z ν : ℝ} {ν' τ : norm_Site 4 M → ℝ} (hl : 0 < l) (hm : 0 < m2) (hr : 0 < 1 + z) (hg : g = l * (1 + z) ^ 2) (hν : ∀ x, (1 + z) * ν' x = m2 + ν + τ x)
    (f : (norm_Site 4 M → ℝ) → ℝ) : (∫ φ, f ((√(1 + z))⁻¹ • φ) ∂bx_torP l ν') * ∫ ζ, Real.exp (-sma_U g z ν τ (WithLp.ofLp ζ)) ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹) =
      ∫ ζ, f (WithLp.ofLp ζ) * Real.exp (-sma_U g z ν τ (WithLp.ofLp ζ)) ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹) := by
  obtain ⟨κ, hκ, hd⟩ := crB_dens (cov_lam_pos (cov_unit M) one_pos hm)
  set A := cov_lam (cov_unit M) 1 m2
  have s0 : 0 < √(1 + z) := Real.sqrt_pos.2 hr
  set J := |((√(1 + z)) ^ Module.finrank ℝ (norm_Site 4 M → ℝ))⁻¹| with hJ
  have J0 : 0 < J := by rw [hJ]; positivity
  have key : ∀ f : (norm_Site 4 M → ℝ) → ℝ, ∫ ζ, f (WithLp.ofLp ζ) * Real.exp (-sma_U g z ν τ (WithLp.ofLp ζ)) ∂(multivariateGaussian 0 A⁻¹) =
      κ * (J * ∫ φ : norm_Site 4 M → ℝ, f ((√(1 + z))⁻¹ • φ) * Real.exp (-bx_torE l ν' φ)) := fun f => by
    have h1 := Measure.integral_comp_smul (volume : Measure (norm_Site 4 M → ℝ)) (fun φ => f ((√(1 + z))⁻¹ • φ) * Real.exp (-bx_torE l ν' φ)) (√(1 + z))
    rw [← hJ, smul_eq_mul] at h1
    refine (hd fun φ => f φ * Real.exp (-sma_U g z ν τ φ)).trans (congrArg (κ * ·) (Eq.trans ?_ h1))
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [inv_smul_smul₀ s0.ne', sma_E hr hg hν, neg_add, Real.exp_add, ← mul_assoc]
    rw [show -(1 / 2 * (φ ⬝ᵥ A *ᵥ φ)) = -(1 / 2) * (φ ⬝ᵥ A *ᵥ φ) by ring]
  have k1 := key fun _ => 1
  simp only [one_mul] at k1
  have pr := bx_torP_prob hl ν'
  have mE : Measurable fun φ : norm_Site 4 M → ℝ => bx_torE l ν' φ := by unfold bx_torE; fun_prop
  have Z0 : ∫ φ : norm_Site 4 M → ℝ, Real.exp (-bx_torE l ν' φ) ≠ 0 := fun h => by
    have := pr.measure_univ
    simp [bx_torP, h] at this
  have e : ∫ φ, f ((√(1 + z))⁻¹ • φ) ∂bx_torP l ν' = (∫ φ : norm_Site 4 M → ℝ, f ((√(1 + z))⁻¹ • φ) * Real.exp (-bx_torE l ν' φ)) / ∫ φ : norm_Site 4 M → ℝ, Real.exp (-bx_torE l ν' φ) := by
    have I0 : 0 ≤ ∫ φ : norm_Site 4 M → ℝ, Real.exp (-bx_torE l ν' φ) := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [bx_torP, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le I0), smul_eq_mul]; ring
  rw [key f, k1, e]
  field_simp
end Rg
