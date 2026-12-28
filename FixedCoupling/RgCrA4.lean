import FixedCoupling.RgCrA2
import FixedCoupling.RgCrA3
/-!
# Package COEF, part 4: the Fourier integral of the square of a piece

`crA_four`: `9 (2π)⁻⁴ ∫ Q(p)² dp = 9/(8π²) log T + O(1)`, uniformly in the mass with `m² T² ≤ 1`.
-/
open MeasureTheory Filter Topology Polynomial
open scoped Real
namespace Rg
variable {N : ℕ} {h f : ℝ → ℝ}

lemma crA_alg1 {R A : ℝ} (hR : 0 < R) (h1 : 2/5 * R ≤ A) (h2 : R - R ^ 2 / 12 ≤ A) (h3 : A ≤ R) :
    (A ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ + 2 * 8 * R⁻¹ := by
  have hA : 0 < A := by linarith
  have h4 : R ^ 2 ≤ A ^ 2 * (1 + 16 * R) := by
    have h5 : (R - A) * (R + A) ≤ R ^ 2 / 12 * (2 * R) := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h6 : (2/5 * R) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h6 hR.le, pow_pos hR 3]
  have e : (R ^ 2)⁻¹ + 2 * 8 * R⁻¹ = (1 + 16 * R) / R ^ 2 := by field_simp; ring
  rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma crA_alg2 {R D m q E : ℝ} (hR : 0 < R) (hm : 0 ≤ m) (h1 : 2/5 * R ≤ D) (h3 : D ≤ R + m) (hE : 0 ≤ E)
    (hq : D⁻¹ - E / D ^ 2 ≤ q) : (R ^ 2)⁻¹ - (2 * m + 32 * E) * (R ^ 3)⁻¹ ≤ q ^ 2 := by
  have hD : 0 < D := by linarith
  have hDi : 0 < D⁻¹ := inv_pos.2 hD
  have a1 : (D ^ 2)⁻¹ - 2 * E * (D ^ 3)⁻¹ ≤ q ^ 2 := by
    have b1 : 2 * D⁻¹ * (D⁻¹ - E / D ^ 2) ≤ 2 * D⁻¹ * q := mul_le_mul_of_nonneg_left hq (by positivity)
    have b2 : 2 * D⁻¹ * (D⁻¹ - E / D ^ 2) = 2 * (D ^ 2)⁻¹ - 2 * E * (D ^ 3)⁻¹ := by field_simp
    have b3 : (D⁻¹) ^ 2 = (D ^ 2)⁻¹ := by rw [inv_pow]
    nlinarith [sq_nonneg (q - D⁻¹)]
  have a2 : (R ^ 2)⁻¹ - 2 * m * (R ^ 3)⁻¹ ≤ (D ^ 2)⁻¹ := by
    have b1 : ((R + m) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hD.le h3 2)
    refine le_trans ?_ b1
    have e : (R ^ 2)⁻¹ - 2 * m * (R ^ 3)⁻¹ = (R - 2 * m) / R ^ 3 := by field_simp
    rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 3 * m ^ 2 * R + 2 * m ^ 3 := by positivity
    linarith [show (R - 2 * m) * (R + m) ^ 2 = R ^ 3 - (3 * m ^ 2 * R + 2 * m ^ 3) by ring]
  have a3 : (D ^ 3)⁻¹ ≤ 16 * (R ^ 3)⁻¹ := by
    have b1 : (2/5 * R) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hR3 : 0 < R ^ 3 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 2 * E)
  linarith

theorem crA_four (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) : ∃ B : ℝ, ∀ T m2 : ℝ, 1/2 ≤ T → 0 ≤ m2 → m2 ≤ 1 → m2 * T ^ 2 ≤ 1 →
    |9 * (((2 * π) ^ 4)⁻¹ * ∫ p in cov_box4, (crA_Q h f 0 T).eval (cov_sym (1/7) m2 p) * (crA_Q h f 0 T).eval (cov_sym (1/7) m2 p)) -
      9 / (8 * π ^ 2) * Real.log T| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := crA_Q_bds H hN h0
  refine ⟨C ^ 2 + 394 + 1568 * C, fun T m2 hT hm hm1 hmT => ?_⟩
  have hpi := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 hT0
  have ha2 : T⁻¹ ≤ 2 := by rw [inv_le_comm₀ hT0 (by norm_num)]; linarith
  set q : (Fin 4 → ℝ) → ℝ := fun p => (crA_Q h f 0 T).eval (cov_sym (1/7) m2 p) with hq
  have hqc : Continuous q := (crA_Q h f 0 T).continuous.comp (cov_sym_cont _ _)
  have hs : ∀ p, 0 ≤ cov_sym (1/7) m2 p ∧ cov_sym (1/7) m2 p ≤ 4 := fun p => by
    simpa using cov_sym_mem (aD := 0) (by norm_num) hm hm1 p
  have hqn : ∀ p, 0 ≤ q p := fun p => crA_Q_nonneg H hN h0 le_rfl (hs p).1 (hs p).2
  have hD : ∀ p, 7 * cov_sym (1/7) m2 p = ∑ i, (2 - 2 * Real.cos (p i)) + m2 := fun p => by rw [cov_sym]; ring
  have hint : IntegrableOn (fun p => q p * q p) cov_box4 := cov_box_cont_int (hqc.mul hqc)
  -- upper bound
  have hU : ∀ p, cov_box4.indicator (fun p => q p * q p) p ≤ crA_U ((C * T ^ 2) ^ 2) 8 T⁻¹ 7 (crA_rho p) := fun p => by
    by_cases hp : p ∈ cov_box4
    · rw [Set.indicator_of_mem hp]
      obtain ⟨u1, u2, u3⟩ := crA_sym hp
      have hb := hC T (cov_sym (1/7) m2 p) hT (hs p).1 (hs p).2
      unfold crA_U
      split_ifs with c1
      · rw [sq]; exact mul_self_le_mul_self (hqn p) hb.1
      · have hr : 0 < crA_rho p := ha.trans (not_le.1 c1)
        have hR : 0 < crA_rho p ^ 2 := by positivity
        have hA : 0 < ∑ i, (2 - 2 * Real.cos (p i)) := by linarith
        have hs0 : 0 < cov_sym (1/7) m2 p := by have := hD p; linarith
        have h1 := (hb.2 hs0).1
        rw [hD p] at h1
        have h2 : q p ≤ (∑ i, (2 - 2 * Real.cos (p i)))⁻¹ := h1.trans (by
          rw [one_div]; exact inv_anti₀ hA (by linarith))
        have h3 := crA_alg1 hR u1 (by rw [← pow_mul]; exact u2) (crA_sym_le p)
        rw [← pow_mul] at h3
        refine le_trans ?_ h3
        rw [← inv_pow, sq]
        exact mul_self_le_mul_self (hqn p) h2
    · rw [Set.indicator_of_notMem hp]
      unfold crA_U
      have := crA_rho_nonneg p
      split_ifs <;> positivity
  have hE : 0 ≤ 49 * C / T ^ 2 := by positivity
  have hL : ∀ p, crA_V (2 * m2 + 32 * (49 * C / T ^ 2)) T⁻¹ 3 (crA_rho p) ≤ cov_box4.indicator (fun p => q p * q p) p := fun p => by
    unfold crA_V
    split_ifs with c1
    · have hp := crA_box c1.2
      rw [Set.indicator_of_mem hp]
      obtain ⟨u1, u2, u3⟩ := crA_sym hp
      have hr : 0 < crA_rho p := ha.trans c1.1
      have hR : 0 < crA_rho p ^ 2 := by positivity
      have hs0 : 0 < cov_sym (1/7) m2 p := by have := hD p; linarith
      have h1 := ((hC T (cov_sym (1/7) m2 p) hT (hs p).1 (hs p).2).2 hs0).2
      have h4 := crA_alg2 (q := q p) (D := 7 * cov_sym (1/7) m2 p) hR hm (by rw [hD p]; linarith) (by rw [hD p]; linarith [crA_sym_le p]) hE (by
        have e : 49 * C / T ^ 2 / (7 * cov_sym (1/7) m2 p) ^ 2 = C / (T ^ 2 * cov_sym (1/7) m2 p ^ 2) := by field_simp; ring
        rw [e, ← one_div]; linarith)
      rw [← pow_mul, ← pow_mul] at h4
      rw [← sq]; exact h4
    · exact Set.indicator_nonneg (fun p _ => mul_self_nonneg _) p
  obtain ⟨i1, v1⟩ := crA_radU (K := (C * T ^ 2) ^ 2) (c := 8) (a := T⁻¹) (b := 7) (by positivity) (by norm_num) ha (by linarith)
  obtain ⟨i2, v2⟩ := crA_radV (M := 2 * m2 + 32 * (49 * C / T ^ 2)) (a := T⁻¹) (b := 3) (by positivity) ha (by linarith)
  have hi := hint.integrable_indicator cov_box4_meas
  have w1 := (integral_mono hi i1 hU).trans v1
  have w2 := v2.trans (integral_mono i2 hi hL)
  rw [integral_indicator cov_box4_meas] at w1 w2
  change |9 * (((2 * π) ^ 4)⁻¹ * ∫ p in cov_box4, q p * q p) - _| ≤ _
  set I := ∫ p in cov_box4, q p * q p with hI
  have e1 : (C * T ^ 2) ^ 2 * T⁻¹ ^ 4 = C ^ 2 := by field_simp
  have e2 : (2 * m2 + 32 * (49 * C / T ^ 2)) / T⁻¹ ^ 2 = 2 * (m2 * T ^ 2) + 1568 * C := by field_simp; ring
  rw [e1, div_inv_eq_mul, Real.log_mul (by norm_num) hT0.ne'] at w1
  rw [e2, div_inv_eq_mul, Real.log_mul (by norm_num) hT0.ne'] at w2
  have l7 : Real.log 7 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have k1 : 9 * (((2 * π) ^ 4)⁻¹ * I) = 9 / (8 * π ^ 2) * (I / (2 * π ^ 2)) := by field_simp; ring
  have k2 : I / (2 * π ^ 2) ≤ C ^ 2 + (Real.log 7 + Real.log T) + 8 * 7 ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have k3 : Real.log 3 + Real.log T - (2 * (m2 * T ^ 2) + 1568 * C) ≤ I / (2 * π ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have k4 : |I / (2 * π ^ 2) - Real.log T| ≤ C ^ 2 + 394 + 1568 * C := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg C]
  have k5 : 9 / (8 * π ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  rw [k1, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have := abs_nonneg (I / (2 * π ^ 2) - Real.log T)
  nlinarith

end Rg
