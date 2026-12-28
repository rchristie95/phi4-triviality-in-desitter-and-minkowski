import FixedCoupling.RgSmbA12
import FixedCoupling.RgLnC2
/-!
# P4, part 16: the majorant `h` of the directions, the tent `β`

`smb_h_slow`, `smb_h_sum`; `smb_β`: `r⁻⁴` on the cube of radius `r`, `0` off the cube of radius `2r`, Lipschitz.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n]

/-- The majorant. -/
noncomputable def smb_h (a s : ℝ) (z : norm_Site 4 n) : ℝ := (max (400 * s) (cov_len z) ^ 2)⁻¹ * Real.exp (-(a * cov_len z))
lemma smb_h_nn (a s : ℝ) (z : norm_Site 4 n) : 0 ≤ smb_h a s z := by unfold smb_h; positivity

lemma smb_h_slow {a s : ℝ} (a0 : 0 < a) (s0 : 0 < s) (h : a * s ≤ 1 / 200) (x y : norm_Site 4 n) : smb_h a s x ≤ Real.exp (cov_len (x - y) / (100 * s)) * smb_h a s y := by
  set δ : ℝ := (cov_len (x - y) : ℝ) with hδ
  have δ0 : 0 ≤ δ := Nat.cast_nonneg _
  have t : (cov_len y : ℝ) ≤ cov_len x + δ := by
    have h1 := cov_len_ok.add x (-(x - y))
    rw [cov_len_ok.neg, show x + -(x - y) = y by abel] at h1
    rw [hδ]; exact_mod_cast h1
  set D : ℝ := max (400 * s) (cov_len x) with hD
  set D' : ℝ := max (400 * s) (cov_len y) with hD'
  have D0 : 400 * s ≤ D := le_max_left _ _
  have Dp : 0 < D := by linarith
  have Dp' : 0 < D' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have e1 : D' ≤ D * (1 + δ / (400 * s)) := by
    have h2 : δ ≤ D * (δ / (400 * s)) := by
      calc δ = 400 * s * (δ / (400 * s)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right D0 (by positivity)
    have h1 : D * (1 + δ / (400 * s)) = D + D * (δ / (400 * s)) := by ring
    rw [h1]
    refine max_le (by linarith) (by linarith [le_max_right (400 * s) (cov_len x : ℝ)])
  have e2 : D' ^ 2 ≤ D ^ 2 * Real.exp (δ / (200 * s)) := by
    calc _ ≤ (D * (1 + δ / (400 * s))) ^ 2 := pow_le_pow_left₀ Dp'.le e1 2
      _ ≤ (D * Real.exp (δ / (400 * s))) ^ 2 := by gcongr; linarith [Real.add_one_le_exp (δ / (400 * s))]
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; field_simp; ring
  have e3 : -(a * cov_len x) ≤ δ / (200 * s) + -(a * cov_len y) := by
    have : a * δ ≤ δ / (200 * s) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  unfold smb_h
  calc _ ≤ (D' ^ 2)⁻¹ * Real.exp (δ / (200 * s)) * (Real.exp (δ / (200 * s)) * Real.exp (-(a * cov_len y))) := by
        rw [← Real.exp_add]
        refine mul_le_mul ?_ (Real.exp_le_exp.2 e3) (Real.exp_pos _).le (by positivity)
        rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    _ = Real.exp (δ / (200 * s) + δ / (200 * s)) * ((D' ^ 2)⁻¹ * Real.exp (-(a * cov_len y))) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; field_simp; ring

lemma smb_len_sum {T : ℝ} (hT : 1 ≤ T) (D : Finset (norm_Site 4 n)) (hD : ∀ z ∈ D, (cov_len z : ℝ) < T) : ∑ z ∈ D, ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ ≤ 1000 * T ^ 2 := by
  have := ln_sum_W (r := 1) (T := T) (by norm_num) hT (e := 2) le_rfl D hD
  simpa [ln_W] using this

lemma smb_h_sum {a s : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (s1 : 1 ≤ s) : ∑ z : norm_Site 4 n, smb_h a s z ≤ 2 * 10 ^ 7 / a ^ 2 := by
  classical
  have ai : 1 ≤ a⁻¹ := (one_le_inv₀ a0).2 a1
  have m : ∀ z : norm_Site 4 n, (1 + (cov_len z : ℝ)) / 2 ≤ max (400 * s) (cov_len z) := fun z => by
    have := le_max_left (400 * s) (cov_len z : ℝ); have := le_max_right (400 * s) (cov_len z : ℝ); linarith
  rw [← sum_filter_add_sum_filter_not univ fun z => (cov_len z : ℝ) < 2 * a⁻¹]
  have h1 : ∑ z : norm_Site 4 n with (cov_len z : ℝ) < 2 * a⁻¹, smb_h a s z ≤ 16000 / a ^ 2 := by
    calc _ ≤ ∑ z : norm_Site 4 n with (cov_len z : ℝ) < 2 * a⁻¹, 4 * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by
          refine sum_le_sum fun z _ => ?_
          unfold smb_h
          calc _ ≤ (((1 + (cov_len z : ℝ)) / 2) ^ 2)⁻¹ * 1 := by
                refine mul_le_mul ?_ (Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ cov_len z := Nat.cast_nonneg _; nlinarith)) (Real.exp_pos _).le (by positivity)
                exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (m z) 2)
            _ = _ := by field_simp; norm_num
      _ ≤ 4 * (1000 * (2 * a⁻¹) ^ 2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (smb_len_sum (by linarith) _ fun z hz => (mem_filter.1 hz).2) (by norm_num)
      _ = _ := by field_simp; norm_num
  have h2 : ∑ z : norm_Site 4 n with ¬ (cov_len z : ℝ) < 2 * a⁻¹, smb_h a s z ≤ 15360000 / a ^ 2 := by
    obtain ⟨T, hT, hz⟩ : ∃ T : ℝ, a⁻¹ ≤ T ∧ ∀ z : norm_Site 4 n, (cov_len z : ℝ) < T := by
      obtain ⟨b, hb⟩ := (Finset.univ.image fun z : norm_Site 4 n => (cov_len z : ℝ)).exists_le
      exact ⟨max a⁻¹ (b + 1), le_max_left _ _, fun z => lt_of_lt_of_le (by linarith [hb _ (mem_image_of_mem _ (mem_univ z))]) (le_max_right _ _)⟩
    calc _ ≤ ∑ z : norm_Site 4 n with ¬ (cov_len z : ℝ) < 2 * a⁻¹, 15360 / a ^ 5 * ((a⁻¹ + (cov_len z : ℝ)) ^ 7)⁻¹ := by
          refine sum_le_sum fun z hz => ?_
          have hz := not_lt.1 (mem_filter.1 hz).2
          set d : ℝ := (cov_len z : ℝ)
          have d0 : 0 < d := by linarith [inv_pos.2 a0]
          have e1 : Real.exp (-(a * d)) ≤ 120 / (a * d) ^ 5 := by
            have := Real.pow_div_factorial_le_exp (a * d) (by positivity) 5
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
            refine le_trans (le_of_eq ?_) this; norm_num [Nat.factorial]
          unfold smb_h
          calc _ ≤ (d ^ 2)⁻¹ * (120 / (a * d) ^ 5) := mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ d0.le (le_max_right _ _) 2)) e1 (Real.exp_pos _).le (by positivity)
            _ = 120 / a ^ 5 * (d ^ 7)⁻¹ := by field_simp
            _ ≤ 120 / a ^ 5 * (((a⁻¹ + d) / 2) ^ 7)⁻¹ := by
                refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [inv_pos.2 a0]) 7)) (by positivity)
            _ = _ := by rw [div_pow, inv_div]; ring
      _ ≤ 15360 / a ^ 5 * (1000 * ln_W a⁻¹ T 7) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (ln_sum_W (by linarith) hT (by norm_num) _ fun z _ => hz z) (by positivity)
      _ = _ := by simp [ln_W]; field_simp; norm_num
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div]; gcongr; norm_num

/-- `max |x_i|`. -/
def smb_mx (x : norm_Site 4 n) : ℕ := univ.sup fun i => smb_ab (x i)
lemma smb_mx_le {x : norm_Site 4 n} {r : ℕ} : smb_mx x ≤ r ↔ x ∈ smb_cu (0 : norm_Site 4 n) r := by
  unfold smb_mx
  rw [Finset.sup_le_iff, smb_cu_mem]
  exact ⟨fun h i => by rw [Pi.zero_apply, zero_sub, smb_ab_neg]; exact h i (mem_univ i), fun h i _ => by have := h i; rwa [Pi.zero_apply, zero_sub, smb_ab_neg] at this⟩
lemma smb_mx_add {x y : norm_Site 4 n} {r : ℕ} (h : y ∈ smb_cu x r) : smb_mx y ≤ smb_mx x + r := smb_mx_le.2 (smb_cu_tri (smb_mx_le.1 le_rfl) h)

/-- The tent. -/
noncomputable def smb_β (r : ℕ) (x : norm_Site 4 n) : ℝ := ((r : ℝ) ^ 4)⁻¹ * min 1 (max 0 (2 - (smb_mx x : ℝ) / (r : ℝ)))
variable {r : ℕ}
lemma smb_β_nn (x : norm_Site 4 n) : 0 ≤ smb_β r x := mul_nonneg (by positivity) (le_min zero_le_one (le_max_left _ _))
lemma smb_β_le (x : norm_Site 4 n) : smb_β r x ≤ ((r : ℝ) ^ 4)⁻¹ := mul_le_of_le_one_right (by positivity) (min_le_left _ _)
lemma smb_β_one (r1 : 1 ≤ r) {x : norm_Site 4 n} (h : x ∈ smb_cu (0 : norm_Site 4 n) r) : smb_β r x = ((r : ℝ) ^ 4)⁻¹ := by
  have h : (smb_mx x : ℝ) ≤ r := by exact_mod_cast smb_mx_le.2 h
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have : (smb_mx x : ℝ) / r ≤ 1 := (div_le_one r0).2 h
  unfold smb_β; rw [min_eq_left (le_max_of_le_right (by linarith)), mul_one]
lemma smb_β_sp (r1 : 1 ≤ r) {x : norm_Site 4 n} (h : smb_β r x ≠ 0) : x ∈ smb_cu (0 : norm_Site 4 n) (2 * r) := by
  rw [← smb_mx_le]
  by_contra k
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have k : (2 * r : ℝ) ≤ smb_mx x := by exact_mod_cast (not_le.1 k).le
  have : 2 ≤ (smb_mx x : ℝ) / r := (le_div_iff₀ r0).2 k
  exact h (by unfold smb_β; rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero])
lemma smb_β_lip (r1 : 1 ≤ r) {x y : norm_Site 4 n} {ρ : ℕ} (h : y ∈ smb_cu x ρ) : |smb_β r x - smb_β r y| ≤ ((r : ℝ) ^ 4)⁻¹ * (ρ / r) := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have h1 : (smb_mx y : ℝ) ≤ smb_mx x + ρ := by exact_mod_cast smb_mx_add h
  have h2 : (smb_mx x : ℝ) ≤ smb_mx y + ρ := by exact_mod_cast smb_mx_add (smb_cu_symm.1 h)
  unfold smb_β
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ((r : ℝ) ^ 4)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)))
  rw [show (2 : ℝ) - smb_mx x / r - (2 - smb_mx y / r) = (smb_mx y - smb_mx x) / r by ring, abs_div, abs_of_pos r0]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) r0.le
lemma smb_β_sum (r1 : 1 ≤ r) : ∑ x : norm_Site 4 n, smb_β r x ≤ 625 := by
  classical
  have r0 : (1 : ℝ) ≤ r := by exact_mod_cast r1
  calc _ ≤ ∑ x : norm_Site 4 n, if x ∈ smb_cu (0 : norm_Site 4 n) (2 * r) then ((r : ℝ) ^ 4)⁻¹ else 0 := sum_le_sum fun x _ => by
        split_ifs with h
        · exact smb_β_le x
        · exact le_of_eq (by by_contra k; exact h (smb_β_sp r1 k))
    _ = (smb_cu (0 : norm_Site 4 n) (2 * r)).card * ((r : ℝ) ^ 4)⁻¹ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ (5 * r) ^ 4 * ((r : ℝ) ^ 4)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ((smb_cu_cardx _ _).trans ?_) (by positivity)
        push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = _ := by field_simp; norm_num
end
end Rg
