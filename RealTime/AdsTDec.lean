import RealTime.AdsTClu

/-!
# Decay of the free covariances, and the vacuum

`cluster_covD`: `covD g f (h shifted by t)` goes to zero if `g → 0` at infinity.  `green_tail`: this is so for `IsGreen Δ g`, `Δ > 0`.
-/

open MeasureTheory Filter Topology
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

lemma green_tail {Δ : ℝ} (hΔ : 0 < Δ) {g : ℝ → ℝ} (hg : IsGreen Δ g) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨-, -, c, -, l, -⟩ := hg
  have e : Tendsto (fun d : ℝ => Real.exp (-(Δ * d))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hΔ)
  have := e.mul l
  rw [zero_mul] at this
  have l : Tendsto (fun d => g (Real.cosh d)) atTop (𝓝 0) := this.congr fun d => by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [Metric.tendsto_nhds] at l ⊢
  intro ε ε0
  obtain ⟨d₀, hd⟩ := eventually_atTop.1 (l ε ε0)
  filter_upwards [eventually_ge_atTop (Real.cosh (max d₀ 0))] with c hc
  have c1 : 1 ≤ c := (Real.one_le_cosh _).trans hc
  have h := hd (Real.arcosh c) ?_
  · rwa [Real.cosh_arcosh c1] at h
  · refine (le_max_left d₀ 0).trans ?_
    by_contra k
    have := Real.cosh_lt_cosh.2 (show |Real.arcosh c| < |max d₀ 0| by
      rw [abs_of_nonneg (Real.arcosh_nonneg c1), abs_of_nonneg (le_max_right _ _)]; exact not_le.1 k)
    rw [Real.cosh_arcosh c1] at this
    linarith

/-- **The covariances decay in time.** -/
theorem cluster_covD {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) : Cluster (covD g) := fun f h => by
  obtain ⟨r₁, r1, h1⟩ := exists_sup f
  obtain ⟨r₂, r2, h2⟩ := exists_sup h
  set r := max r₁ r₂ with hr
  have r0 : 0 < r := r1.trans_le (le_max_left _ _)
  have h1 : Sup r f := h1.mono r1 (le_max_left _ _)
  have h2 : Sup r h := h2.mono r2 (le_max_right _ _)
  obtain ⟨M, M0, hM⟩ := bdd_abs f.1
  obtain ⟨N, N0, hN⟩ := bdd_abs h.1
  set B : Set (Fin 4 → ℝ) := Metric.closedBall 0 r with hB
  have Bm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have Bf : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set χ : (Fin 4 → ℝ) → ℝ := B.indicator fun _ => 1 with hχ
  have χi : Integrable χ := (integrable_indicator_iff Bm).2 (integrableOn_const Bf)
  set V := ∫ y, χ y with hV
  have V0 : 0 ≤ V := integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  set A := M * N * (r ^ 4 * r ^ 4) * (V * V) with hA
  have A0 : 0 ≤ A := by positivity
  rw [Metric.tendsto_nhds]
  intro ε ε0
  set η := ε / (2 * (A + 1)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨c₀, hc⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hg) η η0)
  filter_upwards [eventually_ge_atTop (2 * r + 1), eventually_ge_atTop (2 * r + 2 * r ^ 2 * |c₀|)] with t ht ht'
  rw [Real.dist_eq, sub_zero]
  set b := hvec (tvec t) with hb
  have bound : ∀ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ‖dens g f.1 (slide (tvec t) h).1 z‖ ≤ η * (M * N * (r ^ 4 * r ^ 4)) * (χ z.1 * χ (z.2 - b)) := fun z => by
    have χ0 : ∀ y, 0 ≤ χ y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have rhs : 0 ≤ η * (M * N * (r ^ 4 * r ^ 4)) * (χ z.1 * χ (z.2 - b)) := by have := χ0 z.1; have := χ0 (z.2 - b); positivity
    unfold dens
    rw [slide_val]
    by_cases k1 : f.1 z.1 = 0
    · rw [k1, zero_mul, zero_mul, zero_mul, norm_zero]; exact rhs
    by_cases k2 : h.1 (z.2 - b) = 0
    · rw [k2, mul_zero, zero_mul, zero_mul, norm_zero]; exact rhs
    obtain ⟨a1, a2⟩ := h1 _ k1
    obtain ⟨b1, b2⟩ := h2 _ k2
    have b3 : (z.2 - b) 3 = z.2 3 := by change z.2 3 - hvec (tvec t) 3 = z.2 3; simp [hvec]
    have b0 : (z.2 - b) 0 = z.2 0 - t := by change z.2 0 - hvec (tvec t) 0 = _; rw [hvec_time, tvec_self]
    rw [b3] at b2
    have e1 : χ z.1 = 1 := Set.indicator_of_mem (mem_closedBall_zero_iff.2 a1) _
    have e2 : χ (z.2 - b) = 1 := Set.indicator_of_mem (mem_closedBall_zero_iff.2 b1) _
    have p1 : 0 < z.1 3 := (by positivity : 0 < 1 / r).trans_le a2
    have p2 : 0 < z.2 3 := (by positivity : 0 < 1 / r).trans_le b2
    have q1 : (z.1 3)⁻¹ ≤ r := by rw [inv_le_comm₀ p1 r0]; simpa using a2
    have q2 : (z.2 3)⁻¹ ≤ r := by rw [inv_le_comm₀ p2 r0]; simpa using b2
    have u1 : z.1 3 ≤ r := (le_abs_self _).trans ((norm_le_pi_norm z.1 3).trans a1)
    have u2 : z.2 3 ≤ r := by rw [← b3]; exact (le_abs_self _).trans ((norm_le_pi_norm (z.2 - b) 3).trans b1)
    have u3 := abs_le.1 ((norm_le_pi_norm z.1 0).trans a1)
    have u4 := abs_le.1 ((norm_le_pi_norm (z.2 - b) 0).trans b1)
    rw [b0] at u4
    have co : c₀ ≤ coshD z.1 z.2 := by
      have s1 : (z.1 0 - z.2 0) ^ 2 ≤ ∑ i, (z.1 i - z.2 i) ^ 2 := Finset.single_le_sum (f := fun i => (z.1 i - z.2 i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      have s2 : t - 2 * r ≤ z.2 0 - z.1 0 := by linarith [u3.2, u4.1]
      have s3 : (t - 2 * r) * 1 ≤ (z.1 0 - z.2 0) ^ 2 := by nlinarith
      have s4 : 2 * z.1 3 * z.2 3 ≤ 2 * r ^ 2 := by nlinarith
      have s5 : |c₀| ≤ (∑ i, (z.1 i - z.2 i) ^ 2) / (2 * z.1 3 * z.2 3) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left s4 (abs_nonneg c₀)
        nlinarith
      unfold coshD; linarith [le_abs_self c₀]
    have g1 := hc _ co
    rw [Real.dist_eq, sub_zero] at g1
    rw [e1, e2, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, Real.norm_of_nonneg p1.le, Real.norm_of_nonneg p2.le, ← inv_pow, ← inv_pow]
    have m1 : ‖f.1 z.1‖ * ‖h.1 (z.2 - b)‖ ≤ M * N := mul_le_mul (hM _) (hN _) (norm_nonneg _) M0
    have m2 : (z.1 3)⁻¹ ^ 4 * (z.2 3)⁻¹ ^ 4 ≤ r ^ 4 * r ^ 4 := mul_le_mul (pow_le_pow_left₀ (by positivity) q1 4) (pow_le_pow_left₀ (by positivity) q2 4) (by positivity) (by positivity)
    have m3 : ‖f.1 z.1‖ * ‖h.1 (z.2 - b)‖ * ‖g (coshD z.1 z.2)‖ ≤ M * N * η := mul_le_mul m1 g1.le (norm_nonneg _) (by positivity)
    refine (mul_le_mul m3 m2 (by positivity) (by positivity)).trans_eq (by ring)
  have χt : Integrable fun y => χ (y - b) := χi.comp_sub_right b
  have bi : Integrable (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => η * (M * N * (r ^ 4 * r ^ 4)) * (χ z.1 * χ (z.2 - b))) := (χi.mul_prod χt).const_mul _
  have fin := norm_integral_le_of_norm_le bi (ae_of_all _ bound)
  have val : ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), η * (M * N * (r ^ 4 * r ^ 4)) * (χ z.1 * χ (z.2 - b)) = η * A := by
    rw [integral_const_mul]
    have : ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), χ z.1 * χ (z.2 - b) = V * V := by
      refine (integral_prod_mul χ fun y => χ (y - b)).trans ?_
      rw [integral_sub_right_eq_self χ b]
    rw [this, hA]; ring
  rw [val] at fin
  refine fin.trans_lt ?_
  rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The same after multiplication of the test functions by `y₃³`. -/
theorem cluster_up {C : HTest → HTest → ℝ} (h : Cluster C) : Cluster fun f g => C (upH f) (upH g) := fun f g => by
  simp only [upH_slide]; exact h _ _

end RealTime.AdsT
