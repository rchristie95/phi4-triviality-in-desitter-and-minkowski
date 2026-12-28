import FixedCoupling.RgCrA5
/-! # Package PROD, part 3: lower bound of `β_j` for general `a_Δ`, below the mass scale -/
open Finset MeasureTheory
open scoped Real
namespace Rg
lemma flP_Gam_red {Nc : ℕ} (hN : 2 ≤ Nc) (n : ℕ) [NeZero n] (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (x : Fin 4 → ZMod n) :
    cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit n) aD a T1 T2 x = (1 + aD)⁻¹ * cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit n) 0 (a / (1 + aD)) T1 T2 x := by
  simp only [cov_Gam, add_zero, div_one, mul_one, mul_inv]; ring

theorem flP_low0 {Nc : ℕ} (hN : 2 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ c : ℝ, 0 < c ∧ ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
    0 ≤ m2 → m2 * ((L : ℝ) ^ (j + 1)) ^ 2 ≤ 1 / 81 → ∀ _ : NeZero L,
    c ≤ ∑ x : norm_Site 4 (L ^ N), (st_wj Nc L N (j + 1) σ 0 m2 0 x ^ 2 - st_wj Nc L N j σ 0 m2 0 x ^ 2) := by
  obtain ⟨c, hc, hC⟩ := crA_Q_low hN
  have H := cov_cut_f0 hN
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  refine ⟨(c / 8) ^ 2 / (81 * (L:ℝ) ^ 4), by positivity, fun N j σ m2 hj h1 h2 h3 h4 _ => ?_⟩
  obtain ⟨hσ, s1, s2, s3, -, -, s6⟩ := crA_scale (m2 := 0) hL hj h1 h2 (by positivity)
  have s5 := h4
  have s4 : m2 ≤ 1 := by
    have : (1:ℝ) ≤ ((L:ℝ) ^ (j + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    nlinarith
  obtain ⟨-, r1, r2, r3, -, -, -⟩ := crA_scale (m2 := 0) hL (by omega : j < N) h1 h2 (by positivity)
  have hm := (st_Tj_mono (L := L) hσ.le j).2
  set T := cov_Tj L σ j
  set T' := cov_Tj L σ (j + 1) with hT'
  have hP : (0:ℝ) < (L:ℝ) ^ j := by positivity
  set w : norm_Site 4 (L ^ N) → ℝ := cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) 0 m2 0 T with hw
  set G : norm_Site 4 (L ^ N) → ℝ := cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) 0 m2 T T' with hG
  have hadd : ∀ x, st_wj Nc L N (j + 1) σ 0 m2 0 x = w x + G x := fun x => by
    rw [crA_w_eq hN L N (j + 1) hσ.le, st_Gam_add H _ 0 m2 le_rfl r1 hm]
  simp only [hadd, crA_w_eq hN L N j hσ.le]
  have e1 : ∑ x, ((w x + G x) ^ 2 - w x ^ 2) = ∑ x, G x ^ 2 + 2 * ∑ x, G x * w x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : 0 ≤ ∑ x, G x * w x := crA_ss_nonneg H hN (cov_f0_zero Nc) (L ^ N) h3 s4 r1 le_rfl s1 r1 (by linarith)
  change _ ≤ ∑ x, ((w x + G x) ^ 2 - w x ^ 2)
  rw [e1]
  -- the sum of `Γ`
  have e3 : ∑ x, G x = (crA_Q (st_cuth Nc) (cov_f0 Nc) T T').eval (1/7 * m2) := by
    simp only [hG, crA_Q_ker H _ _ r1]; exact crA_sum _ _ _ _
  have e4 : c * (T' ^ 2 - T ^ 2) ≤ ∑ x, G x := by
    rw [e3]
    refine hC T T' _ r1 hm (by positivity) (by linarith) ?_
    have : (T' * √(1/7 * m2)) ^ 2 ≤ (1/2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : T' ^ 2 ≤ ((L:ℝ) ^ (j + 1)) ^ 2 := pow_le_pow_left₀ s1 (by linarith [pow_pos hL0 (j + 1)]) 2
      nlinarith
    exact le_of_sq_le_sq this (by norm_num)
  have e5 : ((L:ℝ) ^ j) ^ 2 / 8 ≤ T' ^ 2 - T ^ 2 := by
    have t1 : T' = σ * (L:ℝ) ^ j * L / 2 := by rw [hT', cov_Tj, ite_eq_right (Nat.succ_ne_zero j), pow_succ]; ring
    have t2 : T ≤ σ * (L:ℝ) ^ j / 2 := by
      simp only [T, cov_Tj]; split_ifs
      · positivity
      · exact le_rfl
    have t3 : T ^ 2 ≤ (σ * (L:ℝ) ^ j / 2) ^ 2 := pow_le_pow_left₀ r1 t2 2
    have t4 : 1 ≤ (σ * L) ^ 2 := one_le_pow₀ s6
    have t5 : σ ^ 2 ≤ (σ * L) ^ 2 / 2 := by
      have : (2:ℝ) ≤ L ^ 2 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg σ]
    have t6 : 0 < ((L:ℝ) ^ j) ^ 2 := by positivity
    rw [t1]
    have t7 : ((L:ℝ) ^ j) ^ 2 * (1/2) ≤ ((L:ℝ) ^ j) ^ 2 * ((σ * L) ^ 2 - σ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) t6.le
    nlinarith
  have e6 : c / 8 * ((L:ℝ) ^ j) ^ 2 ≤ ∑ x, G x := by nlinarith
  -- Cauchy-Schwarz
  set S := Finset.univ.filter fun x : norm_Site 4 (L ^ N) => cov_len x ≤ L ^ (j + 1) with hS
  have hsup : ∀ x, x ∉ S → G x = 0 := fun x hx => by
    refine cov_Gam_range cov_len_ok 0 m2 r1 x ?_
    rw [hS, Finset.mem_filter] at hx
    have hx' : L ^ (j + 1) ≤ cov_len x := by by_contra h; exact hx ⟨Finset.mem_univ _, by omega⟩
    have : (((L ^ (j + 1) : ℕ)) : ℝ) ≤ cov_len x := by exact_mod_cast hx'
    push_cast at this
    linarith [pow_pos hL0 (j + 1)]
  have e7 : ∑ x, G x = ∑ x ∈ S, G x := (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsup x hx).symm
  have e8 : (∑ x, G x) ^ 2 ≤ S.card * ∑ x, G x ^ 2 := by
    rw [e7]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have e9 : (S.card : ℝ) ≤ 81 * ((L:ℝ) ^ 4 * (((L:ℝ) ^ j) ^ 2) ^ 2) := by
    refine (crA_card (L ^ N) (L ^ (j + 1))).trans ?_
    have : (1:ℝ) ≤ (L:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ (3 * (L:ℝ) ^ (j + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by rw [pow_succ]; ring
  have e10 : 0 ≤ ∑ x, G x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have e11 : (c / 8 * ((L:ℝ) ^ j) ^ 2) ^ 2 ≤ 81 * ((L:ℝ) ^ 4 * (((L:ℝ) ^ j) ^ 2) ^ 2) * ∑ x, G x ^ 2 :=
    (pow_le_pow_left₀ (by positivity) e6 2).trans (e8.trans (mul_le_mul_of_nonneg_right e9 e10))
  have e12 : (c / 8) ^ 2 / (81 * (L:ℝ) ^ 4) ≤ ∑ x, G x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 < (((L:ℝ) ^ j) ^ 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ this
    calc _ = (c / 8 * ((L:ℝ) ^ j) ^ 2) ^ 2 := by ring
      _ ≤ _ := e11
      _ = _ := by ring
  linarith

theorem flP_low {Nc : ℕ} (hN : 2 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ c : ℝ, 0 < c ∧ ∀ (N j : ℕ) (σ aD a : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 → |aD| ≤ 1 / 2 →
    0 ≤ a → 2 * a * ((L : ℝ) ^ (j + 1)) ^ 2 ≤ 1 / 81 → ∀ _ : NeZero L,
    c ≤ ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N (j + 1) σ aD a 0 x ^ 2 - ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N j σ aD a 0 x ^ 2 := by
  obtain ⟨c, hc, h⟩ := flP_low0 hN hL
  refine ⟨c * (4 / 9), by positivity, fun N j σ aD a hj h1 h2 hD ha h4 _ => ?_⟩
  have hD' := abs_le.1 hD
  have hσ : 0 ≤ σ := (inv_nonneg.2 (Nat.cast_nonneg L)).trans h1.le
  have p : 0 < 1 + aD := by linarith
  have hm : a / (1 + aD) ≤ 2 * a := by rw [div_le_iff₀ p]; nlinarith
  have key := h N j σ (a / (1 + aD)) hj h1 h2 (by positivity) ((mul_le_mul_of_nonneg_right hm (by positivity)).trans h4) ‹_›
  have e : ∀ n x, st_wj Nc L N n σ aD a (0 : norm_Site 4 (L ^ N)) x = (1 + aD)⁻¹ * st_wj Nc L N n σ 0 (a / (1 + aD)) 0 x := fun n x => by
    rw [st_wj_eq hN L N n hσ, st_wj_eq hN L N n hσ]; exact flP_Gam_red hN _ _ _ le_rfl _
  simp only [e, mul_pow, ← mul_sum]
  rw [← mul_sub, ← sum_sub_distrib]
  have q : 4 / 9 ≤ ((1 + aD)⁻¹) ^ 2 := by
    have : (2 / 3 : ℝ) ≤ (1 + aD)⁻¹ := by rw [le_inv_comm₀ (by norm_num) p]; norm_num; linarith
    nlinarith
  rw [mul_comm c]
  exact mul_le_mul q key hc.le (by positivity)
end Rg
