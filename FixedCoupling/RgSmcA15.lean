import FixedCoupling.RgSmcA14

/-!
# Prop. S, part 15: `g = C a² f`: size, differences far from `B`, effect of the truncation
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

noncomputable def smc_g {n : ℕ} [NeZero n] (a : ℝ) (f : norm_Site 4 n → ℝ) (y : norm_Site 4 n) : ℝ := a ^ 4 * ∑ z, smc_c a y z * f z
lemma smc_Hg {n : ℕ} [NeZero n] {a : ℝ} (a0 : 0 < a) (f : norm_Site 4 n → ℝ) (y : norm_Site 4 n) : smc_H (smc_g a f) y = a ^ 2 * f y := by
  have : smc_g a f = smc_C n *ᵥ fun z => a ^ 2 * f z := by
    funext y; simp only [smc_g, Matrix.mulVec, dotProduct, mul_sum]; refine sum_congr rfl fun z _ => ?_
    unfold smc_c; field_simp
  rw [this, smc_HC]

/-- The majorant of `f`. -/
noncomputable def smc_F {n : ℕ} [NeZero n] (a R : ℝ) (x y : norm_Site 4 n) : ℝ := smc_O a y ^ 2 * smc_e R a x y + smc_O a y ^ 3

section
variable {n : ℕ} [NeZero n] {a s R ℓ : ℝ} (a0 : 0 < a) (as : a ≤ s) (sR : s ≤ R) (R1 : R ≤ 1) (hP : 1 ≤ a * n) (hℓ : ∀ x : norm_Site 4 n, a ^ 4 * ∑ z, smc_e s a x z ^ 2 ≤ ℓ) (x y : norm_Site 4 n)
include a0 as sR R1 hP hℓ
lemma smc_EF : a ^ 4 * ∑ z, smc_e a a y z * smc_F a R x z ≤ 10 ^ 16 * ℓ * smc_O a y := by
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have R0 : 0 < R := lt_of_lt_of_le s0 sR
  have hR : ∀ x ∈ (univ : Finset (norm_Site 4 n)), a ^ 4 * ∑ z, smc_e R a x z ^ 2 ≤ ℓ := fun x _ => by
    refine le_trans ?_ (hℓ x)
    gcongr with z _; exacts [(smc_e_pos R0 x z).le, smc_e_anti s0 sR x z]
  have ℓ0 : 0 ≤ ℓ := le_trans (by positivity) (hℓ 0)
  have F0 : ∀ z, 0 ≤ smc_F a R x z := fun z => by unfold smc_F; have := smc_O_pos (a := a) z; have := smc_e_pos (a := a) R0 x z; positivity
  have g := smc_SH a0 (as.trans sR) (R1.trans hP) (C₀ := 600) (h := smc_F a R x) F0 (fun z z' d => by
    have h1 : smc_O a z ≤ 8 * smc_O a z' := by
      refine (smc_O_harn a0 z z').trans (mul_le_mul_of_nonneg_right ?_ (smc_O_pos z').le)
      have := smc_d_nn a0.le z z'; nlinarith
    have h2 : smc_e R a x z ≤ 3 * smc_e R a x z' := smc_e_harn a0 R0 d
    have := smc_O_pos (a := a) z; have o' := smc_O_pos (a := a) z'; have := smc_e_pos (a := a) R0 x z; have e' := smc_e_pos (a := a) R0 x z'
    unfold smc_F
    calc _ ≤ (8 * smc_O a z') ^ 2 * (3 * smc_e R a x z') + (8 * smc_O a z') ^ 3 := by gcongr
      _ = 192 * (smc_O a z' ^ 2 * smc_e R a x z') + 512 * smc_O a z' ^ 3 := by ring
      _ ≤ 600 * (smc_O a z' ^ 2 * smc_e R a x z') + 600 * smc_O a z' ^ 3 := by gcongr <;> norm_num
      _ = _ := by ring) y univ univ (subset_refl _) fun _ _ => mem_univ _
  refine g.trans ?_
  have i1 := smc_I2 a0 R0 R1 (mem_univ 0) hR (mem_univ x) (mem_univ y)
  have i2 := smc_I1 a0 R0 R1 (mem_univ 0) hR (mem_univ y)
  have e : a ^ 4 * ∑ z, smc_e R a y z * smc_F a R x z = a ^ 4 * ∑ z, smc_e R a y z * (smc_O a z ^ 2 * smc_e R a x z) + a ^ 4 * ∑ z, smc_e R a y z * smc_O a z ^ 3 := by
    rw [← mul_add, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun z _ => by unfold smc_F; ring
  rw [e]
  have o := smc_O_pos (a := a) y
  have p := mul_nonneg ℓ0 o.le
  calc _ ≤ (5000000 * 600 ^ 2 + 2) * (68 * ℓ * smc_O a y + 2200 * ℓ * smc_O a y) := by gcongr
    _ ≤ _ := by nlinarith
lemma smc_IF : a ^ 4 * ∑ z, smc_F a R x z ≤ 2200 * ℓ := by
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have R0 : 0 < R := lt_of_lt_of_le s0 sR
  have hR : ∀ x ∈ (univ : Finset (norm_Site 4 n)), a ^ 4 * ∑ z, smc_e R a x z ^ 2 ≤ ℓ := fun x _ => by
    refine le_trans ?_ (hℓ x)
    gcongr with z _; exacts [(smc_e_pos R0 x z).le, smc_e_anti s0 sR x z]
  have i1 := smc_EO a0 R0 R1 (mem_univ 0) hR (mem_univ x)
  have i2 := smc_O2 a0 R0 R1 (mem_univ 0) hR
  calc _ ≤ a ^ 4 * ∑ z, (2 * (smc_e R a x z * smc_O a z) + 2 * smc_O a z ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        have := smc_O_pos (a := a) z; have o2 := smc_O_le (a := a) z; have := smc_e_pos (a := a) R0 x z
        unfold smc_F
        calc _ = smc_O a z * (smc_e R a x z * smc_O a z) + smc_O a z * smc_O a z ^ 2 := by ring
          _ ≤ _ := by gcongr
    _ = 2 * (a ^ 4 * ∑ z, smc_e R a x z * smc_O a z) + 2 * (a ^ 4 * ∑ z, smc_O a z ^ 2) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    _ ≤ _ := by have ℓ0 : 0 ≤ ℓ := le_trans (by positivity) (hℓ 0)
                linarith
end

set_option maxHeartbeats 1000000 in
theorem smc_gb (C₀ : ℝ) (C1 : 1 ≤ C₀) (M₁ : ℝ) (M11 : 1 ≤ M₁) : ∃ M, 1 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (a s R ρ : ℝ), smc_Sz 1 n a s R ρ → ∀ (x : norm_Site 4 n) (b f : norm_Site 4 n → ℝ),
    smc_Bump C₀ R a x b → (∀ y, y ∉ smc_B n a ρ → f y = 0) → (∀ y, |f y| ≤ b y + M₁ * smc_ℓ n a s ^ 2 * smc_F a R x y) →
    (∀ y, |smc_g a f y| ≤ M * smc_ℓ n a s ^ 3 * (smc_e R a x y + smc_O a y)) ∧
    (∀ y, 3 / 2 * ρ ≤ smc_r a y → 8 * a ≤ ρ → ∀ i (σ : ℤ), σ = 1 ∨ σ = -1 → |smc_g a f (y + Pi.single i (σ : ZMod n)) - smc_g a f y| ≤ M * smc_ℓ n a s ^ 3 * (a / ρ ^ 3)) ∧
    ∀ y, |smc_g a f y - a ^ 4 * ∑ z, smc_cs s a y z * f z| ≤ M * smc_ℓ n a s ^ 2 * (s ^ 2 * (R ^ 4)⁻¹) := by
  classical
  obtain ⟨K, K1, hc⟩ := smc_c_le
  obtain ⟨K2, K20, hd⟩ := smc_C_grad
  have c0 : 0 < C₀ := by linarith
  obtain ⟨m1, hm1⟩ : ∃ c : ℝ, c = K * (1000000 * C₀ ^ 5 + M₁ * 10 ^ 16) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ c : ℝ, c = 8 * K2 * (81 * C₀ ^ 5 + M₁ * 2200) := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ c : ℝ, c = 8000 * K ^ 3 * (C₀ + 12 * M₁) := ⟨_, rfl⟩
  have m10 : 0 < m1 := by rw [hm1]; positivity
  have m20 : 0 < m2 := by rw [hm2]; positivity
  have m30 : 0 < m3 := by rw [hm3]; positivity
  refine ⟨1 + m1 + m2 + m3, by linarith, fun n _ a s R ρ Z x b f H f0 hf => ?_⟩
  have a0 := Z.a0; have as := Z.as; have ρ1 := Z.ρ1
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have R0 : 0 < R := lt_of_lt_of_le s0 Z.sR
  have s1 : s ≤ 1 := Z.sR.trans Z.R1
  have P1 : 1 ≤ a * n := by linarith [Z.P]
  have ℓ1 : 1 ≤ smc_ℓ n a s := smc_ℓ1 s0 s1 P1
  have hℓ := smc_hℓ (n := n) a0 as s1 P1
  have aR : a ≤ R := as.trans Z.sR
  set ℓ := smc_ℓ n a s with hℓd
  have ℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ ℓ1
  have ℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ ℓ1
  have ℓ23 : ℓ ^ 2 * ℓ = ℓ ^ 3 := by ring
  refine ⟨fun y => ?_, fun y hy a8 i σ hσ => ?_, fun y => ?_⟩
  · have o := smc_O_pos (a := a) y
    have e0 := smc_e_pos (a := a) R0 x y
    have h1 : |smc_g a f y| ≤ K * (a ^ 4 * ∑ z, smc_e a a y z * b z + M₁ * ℓ ^ 2 * (a ^ 4 * ∑ z, smc_e a a y z * smc_F a R x z)) := by
      unfold smc_g
      rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 4)]
      calc _ ≤ a ^ 4 * ∑ z, K * smc_e a a y z * (b z + M₁ * ℓ ^ 2 * smc_F a R x z) := by
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)) (by positivity)
            rw [abs_mul, abs_of_nonneg (smc_c_nn y z)]
            exact mul_le_mul (hc n a a0 y z) (hf z) (abs_nonneg _) (mul_nonneg (by linarith) (smc_e_pos a0 y z).le)
        _ = _ := by simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
    have h2 := smc_Eb H a0 C1 R0 aR le_rfl y
    have h3 := smc_EF a0 as Z.sR Z.R1 P1 hℓ x y
    refine h1.trans ?_
    calc _ ≤ K * (1000000 * C₀ ^ 5 * smc_e R a x y + M₁ * ℓ ^ 2 * (10 ^ 16 * ℓ * smc_O a y)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (by positivity))) (by linarith)
      _ = K * (1000000 * C₀ ^ 5) * 1 * smc_e R a x y + K * (M₁ * 10 ^ 16) * ℓ ^ 3 * smc_O a y := by ring
      _ ≤ m1 * ℓ ^ 3 * smc_e R a x y + m1 * ℓ ^ 3 * smc_O a y := by
          have u1 : K * (1000000 * C₀ ^ 5) ≤ m1 := by rw [hm1]; gcongr; exact le_add_of_nonneg_right (by positivity)
          have u2 : K * (M₁ * 10 ^ 16) ≤ m1 := by rw [hm1]; gcongr; exact le_add_of_nonneg_left (by positivity)
          gcongr
      _ = m1 * ℓ ^ 3 * (smc_e R a x y + smc_O a y) := by ring
      _ ≤ _ := by gcongr; linarith
  · set y' := y + Pi.single i (σ : ZMod n) with hy'
    have I : a ^ 4 * ∑ z, |f z| ≤ (81 * C₀ ^ 5 + M₁ * 2200) * ℓ ^ 3 := by
      have i1 := smc_b1 H a0 C1 R0 aR
      have i2 := smc_IF a0 as Z.sR Z.R1 P1 hℓ x
      calc _ ≤ a ^ 4 * ∑ z, (b z + M₁ * ℓ ^ 2 * smc_F a R x z) := by gcongr with z _; exact hf z
        _ = a ^ 4 * ∑ z, b z + M₁ * ℓ ^ 2 * (a ^ 4 * ∑ z, smc_F a R x z) := by rw [sum_add_distrib, ← mul_sum]; ring
        _ ≤ 81 * C₀ ^ 5 * 1 + M₁ * ℓ ^ 2 * (2200 * ℓ) := by rw [mul_one]; gcongr
        _ ≤ 81 * C₀ ^ 5 * ℓ ^ 3 + M₁ * ℓ ^ 2 * (2200 * ℓ) := by gcongr
        _ = _ := by ring
    have ρ0 : 0 < ρ := by linarith
    have ker : ∀ z ∈ smc_B n a ρ, |smc_c a y' z - smc_c a y z| ≤ 8 * K2 * (a / ρ ^ 3) := fun z hz => by
      have d1 : ρ / 2 ≤ smc_d a z y := by linarith [smc_r_tri a0 z y, smc_memB.1 hz]
      have l1 : ρ / (2 * a) ≤ (cov_len (y - z) : ℝ) := by rw [div_le_iff₀ (by positivity)]; unfold smc_d at d1; linarith
      have l2 : (2 : ℝ) ≤ (cov_len (y - z) : ℝ) := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) l1
      have k : |smc_C n z y' - smc_C n z y| ≤ K2 * ((cov_len (y - z) : ℝ) ^ 3)⁻¹ := by
        have := fun σ' => hd n z y i σ' (by exact_mod_cast l2)
        rcases hσ with rfl | rfl
        · simpa [hy'] using this true
        · simpa [hy'] using this false
      have e : smc_c a y' z - smc_c a y z = (smc_C n z y' - smc_C n z y) / a ^ 2 := by unfold smc_c; rw [smc_C_symm y' z, smc_C_symm y z]; ring
      rw [e, abs_div, abs_of_pos (by positivity : 0 < a ^ 2), div_le_iff₀ (by positivity)]
      refine k.trans ?_
      calc _ ≤ K2 * ((ρ / (2 * a)) ^ 3)⁻¹ := by gcongr
        _ = _ := by field_simp; ring
    unfold smc_g
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < a ^ 4)]
    calc _ ≤ a ^ 4 * ∑ z, 8 * K2 * (a / ρ ^ 3) * |f z| := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)) (by positivity)
          by_cases hz : z ∈ smc_B n a ρ
          · rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (ker z hz) (abs_nonneg _)
          · rw [f0 z hz]; simp
      _ = 8 * K2 * (a / ρ ^ 3) * (a ^ 4 * ∑ z, |f z|) := by rw [← mul_sum]; ring
      _ ≤ 8 * K2 * (a / ρ ^ 3) * ((81 * C₀ ^ 5 + M₁ * 2200) * ℓ ^ 3) := by gcongr
      _ = m2 * ℓ ^ 3 * (a / ρ ^ 3) := by rw [hm2]; ring
      _ ≤ _ := by gcongr; linarith
  · have ks : a ≤ K * s := as.trans (le_mul_of_one_le_left s0.le K1)
    have R4 : 1 ≤ (R ^ 4)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ R0.le Z.R1)
    have fb : ∀ z, |f z| ≤ (C₀ + 12 * M₁) * ℓ ^ 2 * (R ^ 4)⁻¹ := fun z => by
      refine (hf z).trans ?_
      have F1 : smc_F a R x z ≤ 12 * (R ^ 4)⁻¹ := by
        have o := smc_O_pos (a := a) z; have o2 := smc_O_le (a := a) z; have e1 := smc_e_le (a := a) R0 x z; have := smc_e_pos (a := a) R0 x z
        have r2 : (R ^ 2)⁻¹ ≤ (R ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one R0.le Z.R1 (by norm_num))
        unfold smc_F
        calc _ ≤ 2 ^ 2 * (R ^ 4)⁻¹ + 2 ^ 3 * (R ^ 4)⁻¹ := by
              refine add_le_add (mul_le_mul (by gcongr) (e1.trans r2) (by positivity) (by positivity)) ?_
              calc _ ≤ (2 : ℝ) ^ 3 * 1 := by rw [mul_one]; gcongr
                _ ≤ _ := by gcongr
          _ = _ := by ring
      calc _ ≤ C₀ * (R ^ 4)⁻¹ * 1 + M₁ * ℓ ^ 2 * (12 * (R ^ 4)⁻¹) := by rw [mul_one]; gcongr; exact (H z).2.1
        _ ≤ C₀ * (R ^ 4)⁻¹ * ℓ ^ 2 + M₁ * ℓ ^ 2 * (12 * (R ^ 4)⁻¹) := by gcongr
        _ = _ := by ring
    set D := univ.filter fun z => smc_d a y z ≤ K * s with hD
    unfold smc_g
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < a ^ 4)]
    set F := (C₀ + 12 * M₁) * ℓ ^ 2 * (R ^ 4)⁻¹ with hF
    calc _ ≤ a ^ 4 * ∑ z ∈ D, K * smc_e a a y z * F := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
          rw [hD, sum_filter]
          refine sum_le_sum fun z _ => ?_
          obtain ⟨q1, q2⟩ := smc_cd (s := s) K1 a0 s0 (hc n a a0 y z)
          rw [← sub_mul, abs_mul, abs_of_nonneg q1]
          split_ifs at q2 ⊢ with c
          · exact mul_le_mul q2 (fb z) (abs_nonneg _) (q1.trans q2)
          · rw [le_antisymm q2 q1, zero_mul]
      _ = K * F * (a ^ 4 * ∑ z ∈ D, smc_e a a y z) := by simp only [mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ K * F * (8000 * (K * s) ^ 2) := mul_le_mul_of_nonneg_left (smc_S0 a0 ks y D fun z hz => (mem_filter.1 hz).2) (by positivity)
      _ = m3 * ℓ ^ 2 * (s ^ 2 * (R ^ 4)⁻¹) := by rw [hm3, hF]; ring
      _ ≤ _ := by gcongr; linarith
end Rg
