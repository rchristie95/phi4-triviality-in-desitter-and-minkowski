import FixedCoupling.RgCov9

/-!
notes/t3_covariance.md, Section 2, proof of Lemma 1 (b): `φ*_t(θ) ≤ C(1+tθ)^{-2N}` for `t ≥ 1/2`, and
`|D^α D^β φ*_t(x,y)| ≤ C t^{-4-k} (1+t²a)⁻¹`, `k = |α|+|β| ≤ 2N-7`, on `ℤ⁴`. Difference: none.
-/

open MeasureTheory Filter Topology Polynomial
open scoped Real

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

/-- `φ*_t(θ) ≤ C (1 + tθ)^{-2N}` for `t ≥ 1/2`, `0 ≤ θ ≤ π`. -/
lemma cov_phi_decay (H : cov_Cut N h f) (hN : 1 ≤ N) : ∃ C, 0 ≤ C ∧ ∀ t θ : ℝ, 1/2 ≤ t → 0 ≤ θ →
    θ ≤ π → cov_phi f t θ * (1 + t * θ) ^ (2 * N) ≤ C := by
  obtain ⟨C0, hC0, hC⟩ := H.sq_decay
  set w : ℤ → ℝ := fun n => (if n = 0 then 1 else 0) + 2 ^ (2 * N) * (1 / (n:ℝ) ^ (2 * N)) with hw
  have hws : Summable w := (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable.add
    ((Real.summable_one_div_int_pow.2 (by omega : 1 < 2 * N)).mul_left _)
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    have h1 : 0 ≤ (n:ℝ) ^ (2 * N) := by rw [pow_mul]; positivity
    simp only [hw]; split_ifs <;> positivity
  refine ⟨C0 * ∑' n, w n, mul_nonneg hC0 (tsum_nonneg hw0), fun t θ ht h0 hπ => ?_⟩
  have htp : 0 < t := by linarith
  have hterm : ∀ n : ℤ, f (t * (θ + 2 * π * n)) ^ 2 * (1 + t * θ) ^ (2 * N) ≤ C0 * w n := by
    intro n
    have h1 := hC (t * (θ + 2 * π * n))
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, mul_zero, add_zero] at h1 ⊢
      rw [abs_of_nonneg (by positivity)] at h1
      refine h1.trans ?_
      have : 1 ≤ w 0 := by simp only [hw, ite_true]; simp
      nlinarith
    · have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have h2 : π * |(n:ℝ)| ≤ |θ + 2 * π * n| := by
        have h3 := abs_sub_abs_le_abs_sub (2 * π * n) (-θ)
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg h0,
          add_comm] at h3
        nlinarith [Real.pi_pos]
      have h3 : (1 + t * θ) * |(n:ℝ)| ≤ 2 * (1 + |t * (θ + 2 * π * n)|) := by
        rw [abs_mul, abs_of_pos htp]
        have h4 : 1 ≤ t * π := by nlinarith [Real.pi_gt_three]
        have h5 : t * θ ≤ t * π := by nlinarith
        have h6 : t * (π * |(n:ℝ)|) ≤ t * |θ + 2 * π * n| := by nlinarith
        nlinarith
      have h4 := pow_le_pow_left₀ (by positivity) h3 (2 * N)
      rw [mul_pow, mul_pow, pow_mul |(n:ℝ)|, sq_abs, ← pow_mul] at h4
      have h5 : 0 < (n:ℝ) ^ (2 * N) := by
        rw [pow_mul]; have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
        positivity
      have h6 : w n = 2 ^ (2 * N) / (n:ℝ) ^ (2 * N) := by simp only [hw, hn, ite_false]; ring
      rw [h6, ← mul_div_assoc, le_div_iff₀ h5]
      calc _ = f (t * (θ + 2 * π * n)) ^ 2 * ((1 + t * θ) ^ (2 * N) * (n:ℝ) ^ (2 * N)) := by ring
        _ ≤ f (t * (θ + 2 * π * n)) ^ 2 * (2 ^ (2 * N) * (1 + |t * (θ + 2 * π * n)|) ^ (2 * N)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = (f (t * (θ + 2 * π * n)) ^ 2 * (1 + |t * (θ + 2 * π * n)|) ^ (2 * N)) * 2 ^ (2 * N) := by ring
        _ ≤ C0 * 2 ^ (2 * N) := mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [cov_phi, ← tsum_mul_right, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun n => by positivity) hterm (hws.mul_left _)) (hws.mul_left _)

/-- `P_t(x) ≤ C (1 + t√x)^{-2N}` for `t ≥ 1/2`, `0 ≤ x ≤ 4`. -/
theorem cov_P_decay (H : cov_Cut N h f) (hN : 1 ≤ N) : ∃ C, 0 ≤ C ∧ ∀ t x : ℝ, 1/2 ≤ t → 0 ≤ x →
    x ≤ 4 → (cov_P h t).eval x * (1 + t * √x) ^ (2 * N) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := cov_phi_decay H hN
  refine ⟨C, hC0, fun t x ht h0 h4 => ?_⟩
  have hcos : Real.cos (Real.arccos (1 - x / 2)) = 1 - x / 2 := by
    rw [Real.cos_arccos] <;> linarith
  set θ := Real.arccos (1 - x / 2) with hθ
  have e : x = 2 - 2 * Real.cos θ := by rw [hcos]; ring
  have h1 : 0 ≤ θ := Real.arccos_nonneg _
  have h2 : √x ≤ θ := by
    rw [Real.sqrt_le_left h1]
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have h3 := hC t θ ht h1 (Real.arccos_le_pi _)
  rw [cov_phi_eq_P H hN (by linarith), ← e] at h3
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (cov_P_nonneg H hN (by linarith) h0 h4)) h3
  have : 0 ≤ √x := Real.sqrt_nonneg x
  gcongr

lemma cov_sym_ge {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) {p : Fin 4 → ℝ} (hp : p ∈ cov_box4) :
    ‖p‖ ≤ 5 * √(cov_sym (1/7) (a / (1 + aD)) p) ∧ a ≤ 16 * cov_sym (1/7) (a / (1 + aD)) p := by
  have hD' := abs_le.1 hD
  have hD1 : 0 < 1 + aD := by linarith
  have hm : 2/3 * a ≤ a / (1 + aD) := by rw [le_div_iff₀ hD1]; nlinarith
  have h0 : ∀ i, 0 ≤ 2 - 2 * Real.cos (p i) := fun i => by linarith [Real.cos_le_one (p i)]
  have hs : 0 ≤ ∑ i, (2 - 2 * Real.cos (p i)) := Finset.sum_nonneg fun i _ => h0 i
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := hp i (Set.mem_univ i)
    have h2 := Real.cos_le_one_sub_mul_cos_sq (x := p i) (abs_le.2 ⟨h1.1.le, h1.2⟩)
    have h3 : 2 - 2 * Real.cos (p i) ≤ ∑ i, (2 - 2 * Real.cos (p i)) :=
      Finset.single_le_sum (f := fun i => 2 - 2 * Real.cos (p i)) (fun i _ => h0 i) (Finset.mem_univ i)
    have h4 : p i ^ 2 ≤ 25 * cov_sym (1/7) (a / (1 + aD)) p := by
      unfold cov_sym
      have h5 : (2 / π ^ 2) * p i ^ 2 ≥ 7/50 * p i ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_lt_d2, Real.pi_pos]
      nlinarith
    rw [Real.norm_eq_abs, show (5:ℝ) = √25 by rw [show (25:ℝ) = 5 ^ 2 by norm_num]; simp,
      ← Real.sqrt_mul (by norm_num)]
    exact Real.abs_le_sqrt h4
  · unfold cov_sym; linarith

lemma cov_sym_mem {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1) (p : Fin 4 → ℝ) :
    0 ≤ cov_sym (1/7) (a / (1 + aD)) p ∧ cov_sym (1/7) (a / (1 + aD)) p ≤ 4 := by
  have := cov_symbol_bound p hD ha ha1
  exact ⟨this.1, this.2.trans cov_eighteen.le⟩

/-- The pointwise bound of the integrand. -/
lemma cov_integrand_le (H : cov_Cut N h f) {k : ℕ} (hk : k + 7 ≤ 2 * N) : ∃ C, 0 ≤ C ∧
    ∀ aD a t : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t → ∀ p ∈ cov_box4,
      |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) p)| * ‖p‖ ^ k ≤
        C / (t ^ k * (1 + t ^ 2 * a)) * (1 + ‖(t / 5) • p‖) ^ (-(5:ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := cov_P_decay H (by omega)
  refine ⟨16 * 5 ^ k * C, by positivity, fun aD a t hD ha ha1 ht p hp => ?_⟩
  obtain ⟨h1, h2⟩ := cov_sym_ge hD ha hp
  obtain ⟨h3, h4⟩ := cov_sym_mem hD ha ha1 p
  set x := cov_sym (1/7) (a / (1 + aD)) p with hx
  have ht0 : 0 < t := by linarith
  have hP := cov_P_nonneg H (by omega) ht0 h3 h4
  have h5 := hC t x ht h3 h4
  have hs := Real.sqrt_nonneg x
  have hs2 := Real.sq_sqrt h3
  set P := (cov_P h t).eval x
  set u := 1 + t * √x with hu
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith [mul_nonneg ht0.le hs]
  have hnorm : ‖(t / 5) • p‖ = t / 5 * ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  set b := 1 + ‖(t / 5) • p‖ with hb
  have hb0 : 0 < b := by positivity
  have hbu : b ≤ u := by rw [hb, hnorm, hu]; nlinarith
  have hau : 1 + t ^ 2 * a ≤ 16 * u ^ 2 := by
    have h6 : t ^ 2 * a ≤ t ^ 2 * (16 * x) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 : u ^ 2 = 1 + 2 * (t * √x) + t ^ 2 * x := by
      rw [hu]; linear_combination t ^ 2 * hs2
    rw [h7]; nlinarith [mul_nonneg ht0.le hs]
  have hpk : t ^ k * ‖p‖ ^ k ≤ 5 ^ k * b ^ k := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [hb, hnorm]; linarith
  rw [abs_of_nonneg hP, Real.rpow_neg hb0.le, show ((5:ℝ)) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  have h1a : 0 ≤ 1 + t ^ 2 * a := by positivity
  push_cast
  calc P * ‖p‖ ^ k * (t ^ k * (1 + t ^ 2 * a) * b ^ 5)
      = P * (t ^ k * ‖p‖ ^ k) * b ^ 5 * (1 + t ^ 2 * a) := by ring
    _ ≤ P * (5 ^ k * b ^ k) * b ^ 5 * (16 * u ^ 2) := by gcongr
    _ = 16 * 5 ^ k * (P * (b ^ (k + 5) * u ^ 2)) := by ring
    _ ≤ 16 * 5 ^ k * (P * (u ^ (k + 5) * u ^ 2)) := by gcongr
    _ = 16 * 5 ^ k * (P * u ^ (k + 7)) := by ring
    _ ≤ 16 * 5 ^ k * (P * u ^ (2 * N)) := by gcongr
    _ ≤ 16 * 5 ^ k * C := by gcongr

/-- **The bound in the proof of Lemma 1 (b)**: `|D^α D^β φ*_t(x,y)| ≤ C t^{-4-k} (1 + t² a)⁻¹`,
`k = |α| + |β|`, for `t ≥ 1/2`. -/
theorem cov_ker_decay (H : cov_Cut N h f) {k : ℕ} (hk : k + 7 ≤ 2 * N) : ∃ C, 0 ≤ C ∧
    ∀ aD a t : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t → ∀ as : List (Fin 4 → ℤ),
      (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs as (cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t)) z| ≤
        C / (t ^ (k + 4) * (1 + t ^ 2 * a)) := by
  obtain ⟨C, hC0, hC⟩ := cov_integrand_le H hk
  set J := ∫ p : Fin 4 → ℝ, (1 + ‖p‖) ^ (-(5:ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun p => by positivity
  have hJi : Integrable fun p : Fin 4 → ℝ => (1 + ‖p‖) ^ (-(5:ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  have hpi := Real.pi_pos
  refine ⟨((2 * π) ^ 4)⁻¹ * (C * (5 ^ 4 * J)), by positivity,
    fun aD a t hD ha ha1 ht as has hlen z => ?_⟩
  have ht0 : 0 < t := by linarith
  refine (cov_ker_diffs_le _ _ _ as has z).trans ?_
  rw [hlen, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsc : Integrable fun p : Fin 4 → ℝ => (1 + ‖(t / 5) • p‖) ^ (-(5:ℝ)) :=
    hJi.comp_smul (by positivity : t / 5 ≠ 0)
  have hval : ∫ p : Fin 4 → ℝ, (1 + ‖(t / 5) • p‖) ^ (-(5:ℝ)) = 5 ^ 4 / t ^ 4 * J := by
    have h1 := Measure.integral_comp_smul (volume : Measure (Fin 4 → ℝ))
      (fun p => (1 + ‖p‖) ^ (-(5:ℝ))) (t / 5)
    rw [h1, Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul, div_pow, inv_div]
  have hM : 0 ≤ C / (t ^ k * (1 + t ^ 2 * a)) := by positivity
  calc _ ≤ ∫ p in cov_box4, C / (t ^ k * (1 + t ^ 2 * a)) * (1 + ‖(t / 5) • p‖) ^ (-(5:ℝ)) := by
        refine setIntegral_mono_on ?_ (hsc.const_mul _).integrableOn cov_box4_meas
          fun p hp => hC aD a t hD ha ha1 ht p hp
        have h1 : Continuous fun p => (cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) p) :=
          (cov_P h t).continuous.comp (cov_sym_cont _ _)
        exact ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
          (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -π) (b := π))).mono_set
          (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
    _ ≤ ∫ p, C / (t ^ k * (1 + t ^ 2 * a)) * (1 + ‖(t / 5) • p‖) ^ (-(5:ℝ)) :=
        setIntegral_le_integral (hsc.const_mul _) (ae_of_all _ fun p => by positivity)
    _ = C * (5 ^ 4 * J) / (t ^ (k + 4) * (1 + t ^ 2 * a)) := by
        rw [integral_const_mul, hval, pow_add]; field_simp

end Rg
