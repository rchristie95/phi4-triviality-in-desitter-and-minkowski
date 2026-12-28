import FixedCoupling.RgSmcA1

/-!
# Prop. S, part 2: lattice sums of `e_s = 1/(s²+d²)`

`smc_S0` : `a⁴ ∑_{d≤ρ} e_a ≤ 8000 ρ²`; `smc_S1` : `a⁴ ∑_{d≤ρ} e_s² ≤ 4000 (1+log(2ρ/s))`; `smc_SH` : for a slowly varying `h ≥ 0` the kernel `e_a` may be replaced by `e_s`.
`smc_I1` to `smc_I3` : `∑ e_s Ω³ ≤ C ℓ Ω`, `∑ e_s Ω² e_s ≤ C ℓ Ω`, where `ℓ` bounds `a⁴ ∑ e_s²`.
-/
open Finset Filter Topology FlatTriviality
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n] {a : ℝ}

lemma smc_e_two (a0 : 0 < a) {s : ℝ} (s0 : 0 < s) (x y : norm_Site 4 n) : smc_e s a x y ≤ 2 * (a ^ 2)⁻¹ * ((s / a + cov_len (y - x)) ^ 2)⁻¹ := by
  unfold smc_e smc_d
  have h0 : (0 : ℝ) ≤ cov_len (y - x) := Nat.cast_nonneg _
  have p : 0 < s / a := by positivity
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  have e : a ^ 2 * (s / a + cov_len (y - x)) ^ 2 = (s + a * cov_len (y - x)) ^ 2 := by rw [← mul_pow]; congr 1; field_simp
  rw [e]; nlinarith [sq_nonneg (s - a * cov_len (y - x))]

lemma smc_W (x : norm_Site 4 n) {r T : ℝ} (hr : 1 / 2 ≤ r) (hT : r ≤ T) {e : ℕ} (he : 2 ≤ e) (D : Finset (norm_Site 4 n)) (hD : ∀ y ∈ D, (cov_len (y - x) : ℝ) < T) :
    ∑ y ∈ D, ((r + cov_len (y - x)) ^ e)⁻¹ ≤ 1000 * ln_W r T e := by
  classical
  have := ln_sum_W hr hT he (D.image fun y => y - x) (fun z hz => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; exact hD y hy)
  rwa [sum_image fun y _ z _ h => sub_left_injective h] at this

theorem smc_S0 (a0 : 0 < a) {ρ : ℝ} (h : a ≤ ρ) (x : norm_Site 4 n) (D : Finset (norm_Site 4 n)) (hD : ∀ y ∈ D, smc_d a x y ≤ ρ) : a ^ 4 * ∑ y ∈ D, smc_e a a x y ≤ 8000 * ρ ^ 2 := by
  have q : 1 ≤ ρ / a := (one_le_div₀ a0).2 h
  have w := smc_W x (r := 1) (T := ρ / a + 1) (by norm_num) (by linarith) le_rfl D fun y hy => by
    have := hD y hy
    unfold smc_d at this
    have : (cov_len (y - x) : ℝ) ≤ ρ / a := by rw [le_div_iff₀ a0, mul_comm]; exact this
    linarith
  simp only [ln_W, le_refl, if_true] at w
  calc _ ≤ a ^ 4 * ∑ y ∈ D, 2 * (a ^ 2)⁻¹ * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := by
        gcongr with y _
        have := smc_e_two a0 a0 x y
        rwa [div_self a0.ne'] at this
    _ = 2 * a ^ 2 * ∑ y ∈ D, ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := by rw [← mul_sum]; field_simp
    _ ≤ 2 * a ^ 2 * (1000 * (ρ / a + 1) ^ 2) := by gcongr
    _ ≤ 2 * a ^ 2 * (1000 * (2 * (ρ / a)) ^ 2) := by gcongr; linarith
    _ = _ := by field_simp; ring

theorem smc_S1 (a0 : 0 < a) {s ρ : ℝ} (hs : a ≤ s) (h : s ≤ ρ) (x : norm_Site 4 n) (D : Finset (norm_Site 4 n)) (hD : ∀ y ∈ D, smc_d a x y ≤ ρ) :
    a ^ 4 * ∑ y ∈ D, smc_e s a x y ^ 2 ≤ 4000 * (1 + Real.log (2 * ρ / s)) := by
  have s0 : 0 < s := lt_of_lt_of_le a0 hs
  have ρ0 : 0 < ρ := lt_of_lt_of_le s0 h
  have q : 1 ≤ s / a := (one_le_div₀ a0).2 hs
  have q' : s / a ≤ ρ / a := by gcongr
  have w := smc_W x (r := s / a) (T := 2 * (ρ / a)) (by linarith) (by linarith) (e := 4) (by norm_num) D fun y hy => by
    have := hD y hy
    unfold smc_d at this
    have : (cov_len (y - x) : ℝ) ≤ ρ / a := by rw [le_div_iff₀ a0, mul_comm]; exact this
    linarith
  have e4 : ln_W (s / a) (2 * (ρ / a)) 4 = 1 + Real.log (2 * ρ / s) := by
    unfold ln_W
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
    congr 2; field_simp
  rw [e4] at w
  calc _ ≤ a ^ 4 * ∑ y ∈ D, (2 * (a ^ 2)⁻¹ * ((s / a + (cov_len (y - x) : ℝ)) ^ 2)⁻¹) ^ 2 := by
        gcongr with y _
        · exact (smc_e_pos s0 x y).le
        · exact smc_e_two a0 s0 x y
    _ = 4 * ∑ y ∈ D, ((s / a + (cov_len (y - x) : ℝ)) ^ 4)⁻¹ := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun y _ => ?_
        have : 0 < s / a + (cov_len (y - x) : ℝ) := by positivity
        field_simp; norm_num
    _ ≤ 4 * (1000 * (1 + Real.log (2 * ρ / s))) := by gcongr
    _ = _ := by ring

/-- The kernel `e_a` may be replaced by `e_s` for slowly varying `h`. -/
theorem smc_SH (a0 : 0 < a) {s : ℝ} (hs : a ≤ s) (hn : s ≤ a * n) {C₀ : ℝ} {h : norm_Site 4 n → ℝ} (h0 : ∀ z, 0 ≤ h z) (hh : ∀ z z', smc_d a z z' ≤ s → h z ≤ C₀ * h z') (y : norm_Site 4 n)
    (D D' : Finset (norm_Site 4 n)) (hD : D ⊆ D') (hD' : ∀ z, smc_d a y z ≤ s → z ∈ D') :
    a ^ 4 * ∑ z ∈ D, smc_e a a y z * h z ≤ (5000000 * C₀ ^ 2 + 2) * (a ^ 4 * ∑ z ∈ D', smc_e s a y z * h z) := by
  classical
  have s0 : 0 < s := lt_of_lt_of_le a0 hs
  set B := univ.filter fun z => smc_d a y z ≤ s with hB
  have T0 : ∀ z, 0 ≤ smc_e s a y z * h z := fun z => mul_nonneg (smc_e_pos s0 y z).le (h0 z)
  have n1 : a ^ 4 * ∑ z ∈ B, smc_e a a y z * h z ≤ 8000 * s ^ 2 * (C₀ * h y) := by
    calc _ ≤ a ^ 4 * ∑ z ∈ B, smc_e a a y z * (C₀ * h y) := by
          gcongr with z hz
          · exact (smc_e_pos a0 y z).le
          · exact hh z y (by rw [smc_d_symm]; exact (mem_filter.1 hz).2)
      _ = (a ^ 4 * ∑ z ∈ B, smc_e a a y z) * (C₀ * h y) := by rw [← sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (smc_S0 a0 hs y B fun z hz => (mem_filter.1 hz).2) ((h0 y).trans (hh y y (by rw [smc_d_self]; exact s0.le)))
  have n2 : s ^ 4 / 256 * h y ≤ C₀ * (2 * s ^ 2) * (a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z) := by
    calc _ ≤ a ^ 4 * (B.card : ℝ) * h y := mul_le_mul_of_nonneg_right (smc_cnt_low a0 hs hn y) (h0 y)
      _ = a ^ 4 * ∑ z ∈ B, h y := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ a ^ 4 * ∑ z ∈ B, C₀ * (2 * s ^ 2) * (smc_e s a y z * h z) := by
          gcongr with z hz
          have hz := (mem_filter.1 hz).2
          have k := hh y z hz
          have e1 : 1 ≤ 2 * s ^ 2 * smc_e s a y z := by
            unfold smc_e; rw [← div_eq_mul_inv, one_le_div₀ (by positivity)]
            have := pow_le_pow_left₀ (smc_d_nn a0.le y z) hz 2; linarith
          calc _ ≤ 1 * (C₀ * h z) := by rw [one_mul]; exact k
            _ ≤ 2 * s ^ 2 * smc_e s a y z * (C₀ * h z) := mul_le_mul_of_nonneg_right e1 ((h0 y).trans k)
            _ = _ := by ring
      _ = _ := by rw [← mul_sum]; ring
  have C0 : 0 ≤ C₀ ∨ h y = 0 := by
    by_cases hy : h y = 0
    · exact Or.inr hy
    · refine Or.inl ?_
      have p := lt_of_le_of_ne (h0 y) (Ne.symm hy)
      have k := hh y y (by rw [smc_d_self]; exact s0.le)
      by_contra hc
      nlinarith [not_le.1 hc]
  have n3 : a ^ 4 * ∑ z ∈ B, smc_e a a y z * h z ≤ 5000000 * C₀ ^ 2 * (a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z) := by
    have S0 : 0 ≤ a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z := mul_nonneg (by positivity) (sum_nonneg fun z _ => T0 z)
    rcases C0 with C0 | hy
    · refine n1.trans ?_
      have : h y ≤ 512 * C₀ / s ^ 2 * (a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have s2 : 0 < s ^ 2 := by positivity
        refine le_of_mul_le_mul_right ?_ s2
        nlinarith
      calc _ ≤ 8000 * s ^ 2 * (C₀ * (512 * C₀ / s ^ 2 * (a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z))) := by gcongr
        _ = 4096000 * C₀ ^ 2 * (a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z) := by field_simp; ring
        _ ≤ _ := by gcongr; norm_num
    · rw [hy, mul_zero, mul_zero] at n1
      exact n1.trans (by positivity)
  have n4 : a ^ 4 * ∑ z ∈ D \ B, smc_e a a y z * h z ≤ 2 * (a ^ 4 * ∑ z ∈ D', smc_e s a y z * h z) := by
    calc _ ≤ a ^ 4 * ∑ z ∈ D \ B, 2 * (smc_e s a y z * h z) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (by positivity)
          have hz : s < smc_d a y z := by
            have := (mem_sdiff.1 hz).2
            simpa [hB] using this
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (h0 z)
          unfold smc_e
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
          have := pow_le_pow_left₀ s0.le hz.le 2; nlinarith [sq_nonneg a]
      _ ≤ a ^ 4 * ∑ z ∈ D', 2 * (smc_e s a y z * h z) := by
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hD) fun z _ _ => mul_nonneg two_pos.le (T0 z)) (by positivity)
      _ = _ := by rw [← mul_sum]; ring
  have n5 : a ^ 4 * ∑ z ∈ B, smc_e s a y z * h z ≤ a ^ 4 * ∑ z ∈ D', smc_e s a y z * h z := by
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun z hz => hD' z (mem_filter.1 hz).2) fun z _ _ => T0 z) (by positivity)
  have n6 : a ^ 4 * ∑ z ∈ D, smc_e a a y z * h z ≤ a ^ 4 * ∑ z ∈ B, smc_e a a y z * h z + a ^ 4 * ∑ z ∈ D \ B, smc_e a a y z * h z := by
    rw [← mul_add, add_comm, ← sum_union sdiff_disjoint]
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => mul_nonneg (smc_e_pos a0 y z).le (h0 z)) (by positivity)
    by_cases h : z ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.2 ⟨hz, h⟩)
  have n7 := mul_le_mul_of_nonneg_left n5 (by positivity : 0 ≤ 5000000 * C₀ ^ 2)
  linarith

/-! ## Sums with one logarithm -/
variable {s ℓ : ℝ} (a0 : 0 < a) (s0 : 0 < s) (s1 : s ≤ 1) {D : Finset (norm_Site 4 n)} (z0 : (0 : norm_Site 4 n) ∈ D) (hℓ : ∀ x ∈ D, a ^ 4 * ∑ z ∈ D, smc_e s a x z ^ 2 ≤ ℓ)
include a0 s0 s1 z0 hℓ

lemma smc_E2 {x y : norm_Site 4 n} (hx : x ∈ D) (hy : y ∈ D) : a ^ 4 * ∑ z ∈ D, smc_e s a x z * smc_e s a y z ≤ ℓ := by
  have h : a ^ 4 * ∑ z ∈ D, smc_e s a x z * smc_e s a y z ≤ (a ^ 4 * ∑ z ∈ D, smc_e s a x z ^ 2 + a ^ 4 * ∑ z ∈ D, smc_e s a y z ^ 2) / 2 := by
    rw [← mul_add, ← sum_add_distrib, mul_div_assoc, sum_div]
    gcongr with z _
    nlinarith [sq_nonneg (smc_e s a x z - smc_e s a y z)]
  linarith [hℓ x hx, hℓ y hy]
lemma smc_EO {x : norm_Site 4 n} (hx : x ∈ D) : a ^ 4 * ∑ z ∈ D, smc_e s a x z * smc_O a z ≤ 32 * ℓ := by
  have := smc_E2 a0 s0 s1 z0 hℓ hx z0
  calc _ ≤ a ^ 4 * ∑ z ∈ D, smc_e s a x z * (32 * smc_e s a 0 z) := by
        gcongr with z _
        · exact (smc_e_pos s0 x z).le
        · exact smc_O_e0 a0 s0 s1 z
    _ = 32 * (a ^ 4 * ∑ z ∈ D, smc_e s a x z * smc_e s a 0 z) := by rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ ≤ _ := by gcongr
lemma smc_O2 : a ^ 4 * ∑ z ∈ D, smc_O a z ^ 2 ≤ 1024 * ℓ := by
  calc _ ≤ a ^ 4 * ∑ z ∈ D, (32 * smc_e s a 0 z) ^ 2 := by
        gcongr with z _
        · exact (smc_O_pos z).le
        · exact smc_O_e0 a0 s0 s1 z
    _ = 1024 * (a ^ 4 * ∑ z ∈ D, smc_e s a 0 z ^ 2) := by rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ ≤ _ := by gcongr; exact hℓ 0 z0
/-- `∑ e(y,z) Ω(z)² H(z) ≤ Ω(y) ∑ Ω H (2e+Ω)`. -/
lemma smc_I0 (y : norm_Site 4 n) {H : norm_Site 4 n → ℝ} (H0 : ∀ z, 0 ≤ H z) : a ^ 4 * ∑ z ∈ D, smc_e s a y z * (smc_O a z ^ 2 * H z) ≤
    smc_O a y * (4 * (a ^ 4 * ∑ z ∈ D, smc_e s a y z * H z) + 2 * (a ^ 4 * ∑ z ∈ D, smc_O a z * H z)) := by
  calc _ ≤ a ^ 4 * ∑ z ∈ D, smc_O a y * (4 * (smc_e s a y z * H z) + 2 * (smc_O a z * H z)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        have k := smc_Oe a0 s0 y z
        have o := smc_O_pos (a := a) z; have o' := smc_O_le (a := a) z; have oy := smc_O_pos (a := a) y; have e := smc_e_pos (a := a) s0 y z
        calc _ = (smc_O a z * smc_e s a y z) * (smc_O a z * H z) := by ring
          _ ≤ smc_O a y * (2 * smc_e s a y z + smc_O a z) * (smc_O a z * H z) := mul_le_mul_of_nonneg_right k (mul_nonneg o.le (H0 z))
          _ ≤ smc_O a y * (2 * smc_e s a y z + smc_O a z) * (2 * H z) := by gcongr; exact H0 z
          _ = _ := by ring
    _ = _ := by rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
lemma smc_I1 {y : norm_Site 4 n} (hy : y ∈ D) : a ^ 4 * ∑ z ∈ D, smc_e s a y z * smc_O a z ^ 3 ≤ 2200 * ℓ * smc_O a y := by
  have h := smc_I0 a0 s0 s1 z0 hℓ y (H := smc_O a) fun z => (smc_O_pos z).le
  have h1 := smc_EO a0 s0 s1 z0 hℓ hy
  have h2 := smc_O2 a0 s0 s1 z0 hℓ
  have o := smc_O_pos (a := a) y
  have e : ∀ z : norm_Site 4 n, smc_e s a y z * smc_O a z ^ 3 = smc_e s a y z * (smc_O a z ^ 2 * smc_O a z) := fun z => by ring
  simp only [e]
  refine h.trans ?_
  have : ∀ z : norm_Site 4 n, smc_O a z * smc_O a z = smc_O a z ^ 2 := fun z => (sq _).symm
  simp only [this]
  have p : 0 ≤ ℓ := le_trans (by positivity) (hℓ 0 z0)
  calc _ ≤ smc_O a y * (4 * (32 * ℓ) + 2 * (1024 * ℓ)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg o.le p]
lemma smc_I2 {x y : norm_Site 4 n} (hx : x ∈ D) (hy : y ∈ D) : a ^ 4 * ∑ z ∈ D, smc_e s a y z * (smc_O a z ^ 2 * smc_e s a x z) ≤ 68 * ℓ * smc_O a y := by
  have h := smc_I0 a0 s0 s1 z0 hℓ y (H := smc_e s a x) fun z => (smc_e_pos s0 x z).le
  have h1 := smc_E2 a0 s0 s1 z0 hℓ hy hx
  have h2 := smc_EO a0 s0 s1 z0 hℓ hx
  have o := smc_O_pos (a := a) y
  refine h.trans ?_
  have : ∀ z : norm_Site 4 n, smc_O a z * smc_e s a x z = smc_e s a x z * smc_O a z := fun z => mul_comm _ _
  simp only [this]
  calc _ ≤ smc_O a y * (4 * ℓ + 2 * (32 * ℓ)) := by gcongr
    _ = _ := by ring
end
end Rg
