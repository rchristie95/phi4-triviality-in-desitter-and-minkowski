import RealTime.DsMKern
import DSTriviality.CurvKernel

/-!
# The dominating function for the mode functions

`Dk k p t = √|p| cosh(k t) / (1 + (|p| cosh t)²)`.  For `k < 3/2` its integral over `t` is square integrable with respect to `d³p/2|p|` (`Ek_mem`).
-/

open MeasureTheory Filter Topology DSTriviality.Mink

namespace RealTime.DsM

instance : SFinite cone := by unfold cone; infer_instance

noncomputable def Dk (k : ℝ) (p : P) (t : ℝ) : ℝ := √‖p‖ * (Real.cosh (k * t) * (1 + (‖p‖ * Real.cosh t) ^ 2)⁻¹)

noncomputable def Ek (k : ℝ) (p : P) : ℝ := ∫ t, Dk k p t

variable {k : ℝ}

lemma Dk_cont (k : ℝ) : Continuous fun z : P × ℝ => Dk k z.1 z.2 := by
  have c1 : Continuous fun z : P × ℝ => 1 + (‖z.1‖ * Real.cosh z.2) ^ 2 := by fun_prop
  have c2 : Continuous fun z : P × ℝ => √‖z.1‖ := by fun_prop
  have c3 : Continuous fun z : P × ℝ => Real.cosh (k * z.2) := by fun_prop
  exact c2.mul (c3.mul (c1.inv₀ fun z => (by positivity : 0 < 1 + (‖z.1‖ * Real.cosh z.2) ^ 2).ne'))

lemma Dk_nonneg (k : ℝ) (p : P) (t : ℝ) : 0 ≤ Dk k p t := by
  unfold Dk; have := Real.cosh_pos (k * t); positivity

lemma Ek_nonneg (k : ℝ) (p : P) : 0 ≤ Ek k p := integral_nonneg fun t => Dk_nonneg k p t

/-- `1/(1+x²) ≤ x^{-a}` for `0 ≤ a ≤ 2`. -/
lemma inv_le_pow {x a : ℝ} (x0 : 0 < x) (a0 : 0 ≤ a) (a2 : a ≤ 2) : (1 + x ^ 2)⁻¹ ≤ x ^ (-a) := by
  rcases le_total x 1 with h | h
  · exact (inv_le_one_of_one_le₀ (by nlinarith)).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos x0 h (by linarith))
  · calc (1 + x ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = x ^ (-2 : ℝ) := by rw [Real.rpow_neg x0.le]; norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by linarith)

lemma Dk_le {a : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 2) {p : P} (hp : p ≠ 0) (t : ℝ) : Dk k p t ≤ √‖p‖ * ‖p‖ ^ (-a) * (Real.cosh (k * t) * Real.cosh t ^ (-a)) := by
  have n := norm_pos_iff.2 hp
  have c := Real.cosh_pos t
  have c' := Real.cosh_pos (k * t)
  unfold Dk
  calc _ ≤ √‖p‖ * (Real.cosh (k * t) * (‖p‖ * Real.cosh t) ^ (-a)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_le_pow (by positivity) a0 a2) c'.le) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.mul_rpow n.le c.le]; ring

lemma Dk_int (k0 : 0 ≤ k) (k1 : k < 3 / 2) {p : P} (hp : p ≠ 0) : Integrable (Dk k p) := by
  refine ((rap_int k0 (by linarith : k < 2)).const_mul (√‖p‖ * ‖p‖ ^ (-2 : ℝ))).mono' ((Dk_cont k).comp (by fun_prop : Continuous fun t : ℝ => (p, t))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (Dk_nonneg k p t)]; exact Dk_le (by norm_num) le_rfl hp t

lemma Ek_le (k0 : 0 ≤ k) {a : ℝ} (ka : k < a) (a2 : a ≤ 2) {p : P} (hp : p ≠ 0) : Ek k p ≤ √‖p‖ * ‖p‖ ^ (-a) * ∫ t, Real.cosh (k * t) * Real.cosh t ^ (-a) := by
  unfold Ek
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun t => Dk_nonneg k p t) ((rap_int k0 ka).const_mul _) (ae_of_all _ fun t => Dk_le (by linarith) a2 hp t)

lemma Ek_meas (k : ℝ) : StronglyMeasurable (Ek k) := StronglyMeasurable.integral_prod_right (f := fun p t => Dk k p t) (Dk_cont k).stronglyMeasurable

/-- The radial integral. -/
lemma rad_int {a : ℝ} (a1 : a < 3 / 2) : Integrable fun p : P => if ‖p‖ ≤ 1 then ‖p‖ ^ (-(2 * a)) else ‖p‖ ^ (-4 : ℝ) := by
  have d : Module.finrank ℝ P - 1 = 2 := by simp
  refine (integrable_fun_norm_addHaar (volume : Measure P) (f := fun r : ℝ => if r ≤ 1 then r ^ (-(2 * a)) else r ^ (-4 : ℝ))).2 ?_
  rw [d, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have : IntegrableOn (fun r : ℝ => r ^ (2 - 2 * a)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine this.congr_fun (fun r hr => ?_) measurableSet_Ioc
    simp only [smul_eq_mul]; rw [ite_eq_left hr.2, ← Real.rpow_natCast, ← Real.rpow_add hr.1]; congr 1
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).congr_fun (fun r hr => ?_) measurableSet_Ioi
    have r0 : 0 < r := one_pos.trans hr
    simp only [smul_eq_mul]; rw [ite_eq_right (not_le.2 hr), ← Real.rpow_natCast, ← Real.rpow_add r0]; congr 1; push_cast; norm_num

theorem Ek_mem (k0 : 0 ≤ k) (k1 : k < 3 / 2) : MemLp (Ek k) 2 cone := by
  refine (memLp_two_iff_integrable_sq_norm (Ek_meas k).aestronglyMeasurable).2 ?_
  obtain ⟨a, ka, a1⟩ := exists_between k1
  have a0 : 0 < a := k0.trans_lt ka
  set A := ∫ t, Real.cosh (k * t) * Real.cosh t ^ (-a) with hA
  set B := ∫ t, Real.cosh (k * t) * Real.cosh t ^ (-2 : ℝ) with hB
  have A0 : 0 ≤ A := integral_nonneg fun t => by have := Real.cosh_pos t; have := Real.cosh_pos (k * t); positivity
  have B0 : 0 ≤ B := integral_nonneg fun t => by have := Real.cosh_pos t; have := Real.cosh_pos (k * t); positivity
  refine (integrable_withDensity_iff_integrable_smul₀' cone_dens.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
  refine ((rad_int a1).const_mul (A ^ 2 + B ^ 2)).mono' ?_ ?_
  · exact (cone_dens.ennreal_toReal.aestronglyMeasurable).smul ((Ek_meas k).norm.pow 2).aestronglyMeasurable
  · filter_upwards [ae_ne0] with p hp
    have n := norm_pos_iff.2 hp
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Ek_nonneg k p)]
    have key : ∀ (c C : ℝ), 0 ≤ C → Ek k p ≤ √‖p‖ * ‖p‖ ^ (-c) * C → 1 / (2 * ‖p‖) * Ek k p ^ 2 ≤ C ^ 2 * ‖p‖ ^ (-(2 * c)) := fun c C C0 h => by
      have h2 : Ek k p ^ 2 ≤ ‖p‖ * ‖p‖ ^ (-(2 * c)) * C ^ 2 := by
        refine (pow_le_pow_left₀ (Ek_nonneg k p) h 2).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, Real.sq_sqrt n.le, ← Real.rpow_natCast (‖p‖ ^ (-c)), ← Real.rpow_mul n.le]; congr 3; push_cast; ring
      have q : 0 ≤ ‖p‖ ^ (-(2 * c)) * C ^ 2 := by positivity
      calc _ ≤ 1 / (2 * ‖p‖) * (‖p‖ * ‖p‖ ^ (-(2 * c)) * C ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (‖p‖ ^ (-(2 * c)) * C ^ 2) / 2 := by field_simp
        _ ≤ _ := by linarith
    split_ifs
    · refine (key a A A0 (Ek_le k0 ka (by linarith) hp)).trans ?_
      have q : 0 ≤ ‖p‖ ^ (-(2 * a)) := by positivity
      nlinarith [sq_nonneg B, mul_nonneg (sq_nonneg B) q]
    · refine (key 2 B B0 (Ek_le k0 (by linarith) le_rfl hp)).trans ?_
      have q : 0 ≤ ‖p‖ ^ (-4 : ℝ) := by positivity
      rw [show (-(2 * 2) : ℝ) = -4 by norm_num]
      nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) q]

/-- The joint bound. -/
theorem joint_int (k0 : 0 ≤ k) (k1 : k < 3 / 2) {ψ : P → ℂ} (h : MemLp ψ 2 cone) : Integrable (fun z : P × ℝ => ‖ψ z.1‖ * Dk k z.1 z.2) (cone.prod volume) := by
  have m : AEStronglyMeasurable (fun z : P × ℝ => ‖ψ z.1‖ * Dk k z.1 z.2) (cone.prod volume) := by
    have a1 : AEStronglyMeasurable (fun z : P × ℝ => ‖ψ z.1‖) (cone.prod volume) := h.aestronglyMeasurable.norm.comp_fst
    exact a1.mul (Dk_cont k).aestronglyMeasurable
  have e : ∀ p t, ‖‖ψ p‖ * Dk k p t‖ = ‖ψ p‖ * Dk k p t := fun p t => Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Dk_nonneg k p t))
  refine (integrable_prod_iff m).2 ⟨?_, ?_⟩
  · have : ∀ᵐ p ∂cone, p ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le ae_ne0
    filter_upwards [this] with p hp
    exact (Dk_int k0 k1 hp).const_mul ‖ψ p‖
  · have q : Integrable (fun p => ‖ψ p‖ * Ek k p) cone := h.norm.integrable_mul (Ek_mem k0 k1)
    refine q.congr (ae_of_all _ fun p => ?_)
    change ‖ψ p‖ * Ek k p = ∫ t, ‖‖ψ p‖ * Dk k p t‖
    simp only [e, Ek]; rw [integral_const_mul]

end RealTime.DsM
