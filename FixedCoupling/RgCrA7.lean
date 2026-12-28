import FixedCoupling.RgCrA5
import FixedCoupling.RgCrA6
/-!
# Package COEF, part 7: the bounds of the pieces on the torus

`crA_all`: all bounds of the pieces and of `w_j` that enter the coefficients, with one constant that depends on `L`.
-/
open MeasureTheory Filter Topology Polynomial
open scoped Real
namespace Rg

/-- A function with small differences is close to its value at zero. -/
lemma crA_lip {n : ℕ} [NeZero n] {g : (Fin 4 → ZMod n) → ℝ} {B : ℝ}
    (h : ∀ s, cov_IsStep s → ∀ x, |g (x + cov_pr n s) - g x| ≤ B) (x : Fin 4 → ZMod n) : |g x - g 0| ≤ B * cov_len x := by
  have key : ∀ (m : ℕ) (z : Fin 4 → ℤ), cov_lenZ z = m → |g (cov_pr n z) - g 0| ≤ B * m := by
    intro m
    induction m with
    | zero =>
      intro z hz
      have : z = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff.1 hz) i (Finset.mem_univ i)
        simpa using this
      subst this; simp
    | succ m ih =>
      intro z hz
      have h1 : ∃ i, z i ≠ 0 := by
        by_contra hc; push Not at hc
        have : cov_lenZ z = 0 := by simp [cov_lenZ, hc]
        omega
      obtain ⟨i, hi⟩ := h1
      obtain ⟨s, hs, hsz⟩ : ∃ s, cov_IsStep s ∧ cov_lenZ (z - s) = m := by
        rcases lt_or_gt_of_ne hi with h2 | h2
        · refine ⟨-cov_unitZ i, ⟨i, Or.inr rfl⟩, ?_⟩
          have : cov_lenZ (z - -cov_unitZ i) + 1 = cov_lenZ z := by
            unfold cov_lenZ cov_unitZ
            fin_cases i <;> simp [Fin.sum_univ_four] at h2 ⊢ <;> omega
          omega
        · refine ⟨cov_unitZ i, ⟨i, Or.inl rfl⟩, ?_⟩
          have : cov_lenZ (z - cov_unitZ i) + 1 = cov_lenZ z := by
            unfold cov_lenZ cov_unitZ
            fin_cases i <;> simp [Fin.sum_univ_four] at h2 ⊢ <;> omega
          omega
      have h3 := ih _ hsz
      have h4 := h s hs (cov_pr n (z - s))
      rw [← map_add, sub_add_cancel] at h4
      have h5 := abs_add_le (g (cov_pr n z) - g (cov_pr n (z - s))) (g (cov_pr n (z - s)) - g 0)
      rw [sub_add_sub_cancel] at h5
      push_cast; linarith
  have h1 : cov_pr n (fun i => (x i).valMinAbs) = x := by funext i; exact ZMod.coe_valMinAbs (x i)
  have := key (cov_len x) (fun i => (x i).valMinAbs) rfl
  rwa [h1] at this

/-- The piece of scale `i` as a function on the torus. -/
noncomputable def crA_G (Nc L N : ℕ) (σ m2 : ℝ) (i : ℕ) : norm_Site 4 (L ^ N) → ℝ :=
  cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) 0 m2 (cov_Tj L σ i) (cov_Tj L σ (i + 1))

lemma crA_w_ws (Nc L N j : ℕ) (σ m2 : ℝ) (x : norm_Site 4 (L ^ N)) : st_wj Nc L N j σ 0 m2 0 x = crA_ws (crA_G Nc L N σ m2) j x := by
  simp [st_wj, crA_ws, crA_G, st_Gam, mom_cov, Matrix.sum_apply]

/-- Pointwise bounds of a piece, its first differences and its second differences. -/
theorem crA_pt {Nc : ℕ} (hN : 5 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
    0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L, ∀ x : norm_Site 4 (L ^ N),
    |crA_G Nc L N σ m2 j x| ≤ C / ((L : ℝ) ^ j) ^ 2 ∧
    |crA_G Nc L N σ m2 j x - crA_G Nc L N σ m2 j 0| ≤ C / ((L : ℝ) ^ j) ^ 3 * cov_len x ∧
    |∑ μ : Fin 4, (2 * crA_G Nc L N σ m2 j x - crA_G Nc L N σ m2 j (x + Pi.single μ 1) - crA_G Nc L N σ m2 j (x - Pi.single μ 1))| ≤
      4 * (C / ((L : ℝ) ^ j) ^ 4) := by
  obtain ⟨C, hC0, hC⟩ := cov_lemma1b_torus (K := 2) (cov_cut_f0 (by omega : 2 ≤ Nc)) (cov_f0_zero Nc) (by omega)
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  refine ⟨C * (L:ℝ) ^ 4, by positivity, fun N j σ m2 hj h1 h2 h3 h4 _ x => ?_⟩
  obtain ⟨hσ, s1, s2, s3, s4, s5, s6⟩ := crA_scale hL hj h1 h2 h4
  have hp1 : (1:ℝ) ≤ (L:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
  have hb : ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ 2 → ∀ y : Fin 4 → ZMod (L ^ N),
      |cov_diffs (as.map (cov_pr (L ^ N))) (crA_G Nc L N σ m2 j) y| ≤ C * (L:ℝ) ^ 4 / ((L:ℝ) ^ j) ^ (2 + as.length) := by
    intro as has hl y
    have hl' : (as.length : ℝ) ≤ 2 := by exact_mod_cast hl
    have := hC (L ^ N) L σ 0 m2 (cov_Tj L σ (j + 1)) j j (by linarith) h1 h2 (by norm_num) h3 s4 (fun h => absurd h (lt_irrefl _)) as has hl
      (by linarith) y
    refine this.trans ?_
    rw [Nat.sub_self, pow_zero, inv_one, mul_one, ← div_eq_mul_inv, ← pow_mul, mul_comm j]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (by positivity)
    have e1 : (σ ^ (2 + as.length))⁻¹ ≤ (L:ℝ) ^ (2 + as.length) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]; exact one_le_pow₀ (by linarith [mul_comm σ (L:ℝ)])
    exact e1.trans (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · simpa [cov_diffs] using hb [] (by simp) (by simp) x
  · refine crA_lip (fun s hs x => ?_) x
    simpa [cov_diffs, cov_diff] using hb [s] (by simpa using hs) (by simp) x
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C * (L:ℝ) ^ 4 / ((L:ℝ) ^ j) ^ 4) fun μ _ => ?_).trans (by simp))
    have h5 := hb [cov_unitZ μ, -cov_unitZ μ] (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨μ, Or.inl rfl⟩
      · exact ⟨μ, Or.inr rfl⟩) (by simp) x
    have e : cov_pr (L ^ N) (cov_unitZ μ) = Pi.single μ 1 := by
      funext i; by_cases h : i = μ
      · subst h; simp [cov_pr, cov_unitZ]
      · simp [cov_pr, cov_unitZ, h]
    simp only [List.map_cons, List.map_nil, cov_diffs, cov_diff, map_neg, e, List.length_cons, List.length_nil] at h5
    rw [show x + Pi.single μ 1 + -Pi.single μ 1 = x by abel, ← sub_eq_add_neg] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1; ring

/-- The moments of a piece. -/
theorem crA_mom {Nc : ℕ} (hN : 5 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
    0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L,
    (∀ x : norm_Site 4 (L ^ N), |crA_G Nc L N σ m2 j x| ≤ A / ((L : ℝ) ^ j) ^ 2 ∧
    |crA_G Nc L N σ m2 j x - crA_G Nc L N σ m2 j 0| ≤ A / ((L : ℝ) ^ j) ^ 3 * cov_len x ∧
    |∑ μ : Fin 4, (2 * crA_G Nc L N σ m2 j x - crA_G Nc L N σ m2 j (x + Pi.single μ 1) - crA_G Nc L N σ m2 j (x - Pi.single μ 1))| ≤
      4 * (A / ((L : ℝ) ^ j) ^ 4)) ∧
    ∀ k ≤ 2, ∑ x : norm_Site 4 (L ^ N), (cov_len x : ℝ) ^ k * |crA_G Nc L N σ m2 j x| ≤ A * ((L : ℝ) ^ j) ^ (2 + k) := by
  obtain ⟨C, hC0, hC⟩ := crA_pt hN hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hA : C ≤ C * (81 * (L:ℝ) ^ 6) := le_mul_of_one_le_right hC0 (by have : (1:ℝ) ≤ (L:ℝ) ^ 6 := one_le_pow₀ (by linarith); linarith)
  refine ⟨C * (81 * (L:ℝ) ^ 6), by positivity, fun N j σ m2 hj h1 h2 h3 h4 _ => ⟨fun x => ?_, fun k hk => ?_⟩⟩
  · obtain ⟨a1, a2, a3⟩ := hC N j σ m2 hj h1 h2 h3 h4 ‹_› x
    refine ⟨a1.trans (by gcongr), a2.trans (by gcongr), a3.trans (by gcongr)⟩
  · obtain ⟨hσ, s1, s2, s3, s4, s5, s6⟩ := crA_scale hL hj h1 h2 h4
    obtain ⟨-, r1, -⟩ := crA_scale hL (by omega : j < N) h1 h2 h4
    have hP : (0:ℝ) < (L:ℝ) ^ j := by positivity
    have hp1 : (1:ℝ) ≤ (L:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
    set S := Finset.univ.filter fun x : norm_Site 4 (L ^ N) => cov_len x ≤ L ^ (j + 1) with hS
    have hsup : ∀ x, x ∉ S → (cov_len x : ℝ) ^ k * |crA_G Nc L N σ m2 j x| = 0 := fun x hx => by
      have : crA_G Nc L N σ m2 j x = 0 := by
        refine cov_Gam_range cov_len_ok 0 m2 r1 x ?_
        rw [hS, Finset.mem_filter] at hx
        have hx' : L ^ (j + 1) ≤ cov_len x := by by_contra h; exact hx ⟨Finset.mem_univ _, by omega⟩
        have : (((L ^ (j + 1) : ℕ)) : ℝ) ≤ cov_len x := by exact_mod_cast hx'
        push_cast at this
        linarith
      rw [this]; simp
    rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsup x hx]
    have h5 : ∀ x ∈ S, (cov_len x : ℝ) ^ k * |crA_G Nc L N σ m2 j x| ≤ ((L:ℝ) ^ (j + 1)) ^ k * (C / ((L : ℝ) ^ j) ^ 2) := fun x hx => by
      rw [hS, Finset.mem_filter] at hx
      have h6 : (cov_len x : ℝ) ≤ (L:ℝ) ^ (j + 1) := by exact_mod_cast hx.2
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h6 k) (hC N j σ m2 hj h1 h2 h3 h4 ‹_› x).1 (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e9 : (S.card : ℝ) ≤ 81 * ((L:ℝ) ^ 4 * ((L:ℝ) ^ j) ^ 4) := by
      refine (crA_card (L ^ N) (L ^ (j + 1))).trans ?_
      push_cast
      calc _ ≤ (3 * (L:ℝ) ^ (j + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := by rw [pow_succ]; ring
    have e10 : (L:ℝ) ^ k ≤ (L:ℝ) ^ 2 := pow_le_pow_right₀ (by linarith) hk
    calc _ ≤ 81 * ((L:ℝ) ^ 4 * ((L:ℝ) ^ j) ^ 4) * (((L:ℝ) ^ (j + 1)) ^ k * (C / ((L : ℝ) ^ j) ^ 2)) := by gcongr
      _ = C * (81 * ((L:ℝ) ^ 4 * (L:ℝ) ^ k)) * ((L : ℝ) ^ j) ^ (2 + k) := by
          rw [pow_succ (L:ℝ) j, mul_pow, pow_add]; field_simp
      _ ≤ C * (81 * ((L:ℝ) ^ 4 * (L:ℝ) ^ 2)) * ((L : ℝ) ^ j) ^ (2 + k) := by gcongr
      _ = _ := by ring

end Rg
