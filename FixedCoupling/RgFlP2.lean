import FixedCoupling.RgCrA8
import FixedCoupling.RgCrA5
import FixedCoupling.RgCrA6
import FixedCoupling.RgStB1
/-! # Package PROD, part 2: the numbers of the covariances for general `a_Δ`, `a`: upper bounds -/
open Finset MeasureTheory
open scoped Real
namespace Rg

/-- The pieces of the covariance. -/
noncomputable def flP_G (Nc L N : ℕ) (σ aD a : ℝ) (i : ℕ) : norm_Site 4 (L ^ N) → ℝ :=
  cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) aD a (cov_Tj L σ i) (cov_Tj L σ (i + 1))

lemma flP_w_ws (Nc L N j : ℕ) [NeZero L] (σ aD a : ℝ) (x : norm_Site 4 (L ^ N)) : st_wj Nc L N j σ aD a 0 x = crA_ws (flP_G Nc L N σ aD a) j x := by
  simp [st_wj, crA_ws, flP_G, st_Gam, mom_cov, Matrix.sum_apply]

theorem flP_pt {Nc : ℕ} (hN : 5 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P N j : ℕ) (σ aD a : ℝ), ∀ _ : NeZero L,
    mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 → ∀ x : norm_Site 4 (L ^ N), |flP_G Nc L N σ aD a j x| ≤ C / ((L : ℝ) ^ j) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := cov_lemma1b_torus (K := 0) (cov_cut_f0 (by omega : 2 ≤ Nc)) (cov_f0_zero Nc) (by omega)
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  refine ⟨C * (L:ℝ) ^ 2, by positivity, fun P N j σ aD a _ K x => ?_⟩
  obtain ⟨hσ, s1, s2, s3, s4, s5, s6⟩ := crA_scale (m2 := 0) hL K.hj K.hσ K.hσ1 (by positivity)
  have hp1 : (1:ℝ) ≤ (L:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
  have := hC (L ^ N) L σ aD a (cov_Tj L σ (j + 1)) j j (by linarith) K.hσ K.hσ1 K.hD K.ha K.ha1 (fun h => absurd h (lt_irrefl _)) [] (by simp) (by simp)
      (by simp only [List.length_nil, Nat.cast_zero]; linarith) x
  simp only [List.map_nil, cov_diffs, List.length_nil, add_zero] at this
  refine this.trans ?_
  rw [Nat.sub_self, pow_zero, inv_one, mul_one, ← div_eq_mul_inv, ← pow_mul, mul_comm j]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (by positivity)
  rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]; exact one_le_pow₀ (by linarith [mul_comm σ (L:ℝ)])

theorem flP_mom {Nc : ℕ} (hN : 5 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (P N j : ℕ) (σ aD a : ℝ), ∀ _ : NeZero L,
    mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 → (∀ x : norm_Site 4 (L ^ N), |flP_G Nc L N σ aD a j x| ≤ A / ((L : ℝ) ^ j) ^ 2) ∧
    ∑ x : norm_Site 4 (L ^ N), |flP_G Nc L N σ aD a j x| ≤ A * ((L : ℝ) ^ j) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := flP_pt hN hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hA : C ≤ C * (81 * (L:ℝ) ^ 4) := le_mul_of_one_le_right hC0 (by have : (1:ℝ) ≤ (L:ℝ) ^ 4 := one_le_pow₀ (by linarith); linarith)
  refine ⟨C * (81 * (L:ℝ) ^ 4), by positivity, fun P N j σ aD a _ K => ⟨fun x => (hC P N j σ aD a ‹_› K x).trans (by gcongr), ?_⟩⟩
  obtain ⟨hσ, s1, s2, s3, s4, s5, s6⟩ := crA_scale (m2 := 0) hL K.hj K.hσ K.hσ1 (by positivity)
  obtain ⟨-, r1, -⟩ := crA_scale (m2 := 0) hL (by have := K.hj; omega : j < N) K.hσ K.hσ1 (by positivity)
  have hP : (0:ℝ) < (L:ℝ) ^ j := by positivity
  have hp1 : (1:ℝ) ≤ (L:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
  set S := Finset.univ.filter fun x : norm_Site 4 (L ^ N) => cov_len x ≤ L ^ (j + 1) with hS
  have hsup : ∀ x, x ∉ S → |flP_G Nc L N σ aD a j x| = 0 := fun x hx => by
    have : flP_G Nc L N σ aD a j x = 0 := by
      refine cov_Gam_range cov_len_ok aD a r1 x ?_
      rw [hS, Finset.mem_filter] at hx
      have hx' : L ^ (j + 1) ≤ cov_len x := by by_contra h; exact hx ⟨Finset.mem_univ _, by omega⟩
      have : (((L ^ (j + 1) : ℕ)) : ℝ) ≤ cov_len x := by exact_mod_cast hx'
      push_cast at this
      linarith
    rw [this, abs_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsup x hx]
  refine (Finset.sum_le_sum fun x _ => hC P N j σ aD a ‹_› K x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have e9 : (S.card : ℝ) ≤ 81 * ((L:ℝ) ^ 4 * ((L:ℝ) ^ j) ^ 4) := by
    refine (crA_card (L ^ N) (L ^ (j + 1))).trans ?_
    push_cast
    calc _ ≤ (3 * (L:ℝ) ^ (j + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by rw [pow_succ]; ring
  calc _ ≤ 81 * ((L:ℝ) ^ 4 * ((L:ℝ) ^ j) ^ 4) * (C / ((L : ℝ) ^ j) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- The upper bounds. -/
theorem flP_up {Nc : ℕ} (hN : 5 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (P N j : ℕ) (σ aD a : ℝ), ∀ _ : NeZero L,
    mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 →
    |∑ z : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 z| ≤ A * ((L : ℝ) ^ 2) ^ j ∧
    |st_wj Nc L N (j + 1) σ aD a (0 : norm_Site 4 (L ^ N)) 0 - st_wj Nc L N j σ aD a (0 : norm_Site 4 (L ^ N)) 0| * ((L : ℝ) ^ 2) ^ j ≤ A ∧
    |∑ z : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 z ^ 2 - ∑ z : norm_Site 4 (L ^ N), st_wj Nc L N j σ aD a 0 z ^ 2| ≤ A := by
  obtain ⟨A, hA, hb⟩ := flP_mom hN hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hA1 : 1 ≤ 1 + A * (L:ℝ) ^ 2 + A + 3 * A ^ 2 := by
    have : 0 ≤ A * (L:ℝ) ^ 2 + A + 3 * A ^ 2 := by positivity
    linarith
  refine ⟨1 + A * (L:ℝ) ^ 2 + A + 3 * A ^ 2, hA1, fun P N j σ aD a hz K => ?_⟩
  have p1 : 0 ≤ A * (L:ℝ) ^ 2 := by positivity
  have p2 : 0 ≤ 3 * A ^ 2 := by positivity
  set Y : ℝ := (L:ℝ) ^ j with hYd
  have hY : 0 < Y := by positivity
  have hY2 : ((L:ℝ) ^ 2) ^ j = Y ^ 2 := by rw [hYd, ← pow_mul, ← pow_mul, mul_comm]
  set Gs := flP_G Nc L N σ aD a with hGs
  have q2 : ∀ i ≤ j, ∑ x, |Gs i x| ≤ A * ((L:ℝ) ^ i) ^ 2 := fun i hi => (hb P N i σ aD a hz (stB_sc K hi)).2
  have M : ∀ n ≤ j + 1, ∑ x, |crA_ws Gs n x| ≤ A * (L:ℝ) ^ (2 * n) := fun n hn =>
    calc _ ≤ ∑ x, ∑ i ∈ range n, |Gs i x| := sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range n, ∑ x, |Gs i x| := sum_comm
      _ ≤ ∑ i ∈ range n, A * (L:ℝ) ^ (2 * i) := sum_le_sum fun i hi => by
          have := q2 i (by have := mem_range.1 hi; omega)
          rwa [← pow_mul, mul_comm i 2] at this
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (crA_geo (by linarith) (by norm_num) n) hA
  have g1 := (hb P N j σ aD a hz K).1
  have g2 := (hb P N j σ aD a hz K).2
  have w1 := M j (by omega)
  rw [mul_comm 2 j, pow_mul] at w1
  have w2 := M (j + 1) le_rfl
  rw [show (L:ℝ) ^ (2 * (j + 1)) = Y ^ 2 * (L:ℝ) ^ 2 by rw [hYd]; ring] at w2
  simp only [flP_w_ws, hY2]
  refine ⟨?_, ?_, ?_⟩
  · refine ((abs_sum_le_sum_abs _ _).trans w2).trans ?_
    nlinarith [pow_pos hY 2, mul_nonneg hA (pow_pos hY 2).le, mul_nonneg p2 (pow_pos hY 2).le]
  · rw [crA_ws_succ, add_sub_cancel_left]
    have := g1 0
    rw [le_div_iff₀ (by positivity)] at this; linarith
  · rw [← sum_sub_distrib]
    refine le_trans ?_ (by linarith : 3 * A ^ 2 ≤ _)
    refine crA_abs_sum (B := fun x => A / Y ^ 2 * (2 * |crA_ws Gs j x| + |Gs j x|)) (fun x => ?_) ?_
    · rw [crA_ws_succ, show (crA_ws Gs j x + Gs j x) ^ 2 - crA_ws Gs j x ^ 2 = Gs j x * (2 * crA_ws Gs j x + Gs j x) by ring, abs_mul]
      refine mul_le_mul (g1 x) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_two]
    · rw [← mul_sum, sum_add_distrib, ← mul_sum]
      calc _ ≤ A / Y ^ 2 * (3 * (A * Y ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp
end Rg
