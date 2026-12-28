import FixedCoupling.RgSmcA10

/-!
# Prop. S, part 11: the linear equation `f = w + 2τ Ω² 1_B k_s f`
Solved in the finite dimensional space of functions on the ball `B` (injective, hence surjective); norm `∑ Ω|f|`.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

theorem smc_sol : ∃ M, 1 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (a s ρ : ℝ), 0 < a → a ≤ s → s ≤ 1 → a ≤ 1 / 4 → 1 ≤ ρ → 8 * ρ ≤ a * n → M * ((1 + Real.log n) * ρ ^ 2) ≤ (a * n) ^ 2 → M * smc_η n a s ρ ≤ 1 →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ 3 → ∀ w : norm_Site 4 n → ℝ, (∀ y, y ∉ smc_B n a ρ → w y = 0) → ∃ f : norm_Site 4 n → ℝ, (∀ y, y ∉ smc_B n a ρ → f y = 0) ∧
      (∀ y ∈ smc_B n a ρ, f y = w y + τ * smc_O a y ^ 2 * (a ^ 4 * ∑ z ∈ smc_B n a ρ, smc_cs s a y z * f z - smc_O a y / (8 * Real.pi ^ 2) * (a ^ 4 * ∑ z ∈ smc_B n a ρ, smc_O a z * f z))) ∧
      a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_O a y * |f y| ≤ 10 * (a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_O a y * |w y|) ∧
      |a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_O a y * f y| ≤ 2 * |a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_O a y * w y| + M * smc_η n a s ρ * (a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_O a y * |w y|) := by
  classical
  obtain ⟨M0, M01, h0⟩ := smc_contr
  obtain ⟨M1, M10, h1⟩ := smc_half
  obtain ⟨C4, C40, h4⟩ := smc_S45 (p := 4) (Or.inl rfl)
  refine ⟨M0 + 60 * (M1 + C4), by linarith, fun n _ a s ρ a0 as s1 a4 ρ1 hP hM hη τ τ0 τ3 w hw => ?_⟩
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have P1 : 1 ≤ a * n := by linarith
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have ℓ1 := smc_lP_nn P1
  set θ := smc_η n a s ρ with hθ
  have η0 : a + (ρ ^ 2)⁻¹ ≤ θ := by
    rw [hθ]; unfold smc_η
    have x : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
    have y : 0 ≤ ρ ^ 4 / (a * n) ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : 0 ≤ smc_lP (a * n) - 1) x, mul_nonneg (by linarith : 0 ≤ smc_lP (a * n)) y, sq_nonneg s]
  have θ0 : 0 ≤ θ := le_trans (by positivity) η0
  have K0 := h0 n a s ρ a0 as s1 a4 ρ1 hP (le_trans (by gcongr; linarith) hM) (le_trans (by gcongr; linarith) hη)
  have K1 := h1 n a s ρ a0 as s1 a4 ρ1 hP
  have K4 := (h4 n a ρ a0 (by linarith) ρ1 hP).trans (mul_le_mul_of_nonneg_left η0 C40)
  set B := smc_B n a ρ with hB
  set O := smc_O (n := n) a with hO
  have o : ∀ y, 0 < O y := fun y => smc_O_pos y
  have a40 : 0 < a ^ 4 := by positivity
  -- the operator
  let T : (norm_Site 4 n → ℝ) →ₗ[ℝ] (norm_Site 4 n → ℝ) :=
    { toFun := fun f y => if y ∈ B then τ * O y ^ 2 * (a ^ 4 * ∑ z ∈ B, smc_k s a y z * f z) else 0
      map_add' := fun f g => by funext y; simp only [Pi.add_apply, mul_add, sum_add_distrib]; split_ifs <;> simp
      map_smul' := fun r f => by
        funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · have : ∑ z ∈ B, smc_k s a y z * (r * f z) = r * ∑ z ∈ B, smc_k s a y z * f z := by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
          rw [this]; ring
        · simp }
  have Td : ∀ f y, T f y = if y ∈ B then τ * O y ^ 2 * (a ^ 4 * ∑ z ∈ B, smc_k s a y z * f z) else 0 := fun f y => rfl
  have ksym : ∀ y z : norm_Site 4 n, smc_k s a y z = smc_k s a z y := fun y z => by unfold smc_k smc_ee; rw [smc_cs_symm, mul_comm (smc_O a y)]
  let N : (norm_Site 4 n → ℝ) → ℝ := fun f => a ^ 4 * ∑ y ∈ B, O y * |f y|
  have N0 : ∀ f, 0 ≤ N f := fun f => mul_nonneg a40.le (sum_nonneg fun y _ => mul_nonneg (o y).le (abs_nonneg _))
  have NT : ∀ f, N (T f) ≤ 9 / 10 * N f := fun f => by
    calc N (T f) ≤ a ^ 4 * ∑ y ∈ B, 3 * O y ^ 3 * (a ^ 4 * ∑ z ∈ B, |smc_k s a y z| * |f z|) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) a40.le
          rw [Td, if_pos hy, abs_mul, abs_mul, abs_of_nonneg τ0, abs_of_pos (pow_pos (o y) 2), abs_mul, abs_of_pos a40]
          have k : |∑ z ∈ B, smc_k s a y z * f z| ≤ ∑ z ∈ B, |smc_k s a y z| * |f z| := (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => abs_mul _ _))
          have := o y
          calc _ ≤ O y * (3 * O y ^ 2 * (a ^ 4 * ∑ z ∈ B, |smc_k s a y z| * |f z|)) := by gcongr
            _ = _ := by ring
      _ = 3 * (a ^ 4 * ∑ z ∈ B, |f z| * (a ^ 4 * ∑ y ∈ B, |smc_k s a z y| * O y ^ 3)) := by
          simp only [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
          rw [ksym y z]; ring
      _ ≤ 3 * (a ^ 4 * ∑ z ∈ B, |f z| * (3 / 10 * O z)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (K0 z hz) (abs_nonneg _)) a40.le) (by norm_num)
      _ = _ := by simp only [N, mul_sum]; refine sum_congr rfl fun z _ => by ring
  have off : ∀ f y, y ∉ B → T f y = 0 := fun f y hy => by rw [Td, if_neg hy]
  let U : (norm_Site 4 n → ℝ) →ₗ[ℝ] (norm_Site 4 n → ℝ) := LinearMap.id - T
  have Ud : ∀ f, U f = f - T f := fun f => rfl
  have inj : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have e : f = T f := sub_eq_zero.1 ((Ud f).symm.trans hf)
    have n1 := NT f
    rw [← e] at n1
    have n2 : N f = 0 := le_antisymm (by linarith) (N0 f)
    have n3 := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (o y).le (abs_nonneg _)).1 ((mul_eq_zero.1 n2).resolve_left a40.ne')
    funext y
    by_cases hy : y ∈ B
    · exact abs_eq_zero.1 ((mul_eq_zero.1 (n3 y hy)).resolve_left (o y).ne')
    · rw [e, off f y hy]; rfl
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 inj w
  have e : ∀ y, f y = w y + T f y := fun y => by have := congrFun hf y; simp only [Ud, Pi.sub_apply] at this; linarith
  have Nf : N f ≤ 10 * N w := by
    have : N f ≤ N w + N (T f) := by
      simp only [N]; rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) a40.le
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (o y).le
      nth_rewrite 1 [e y]; exact abs_add_le _ _
    linarith [NT f]
  refine ⟨f, fun y hy => by rw [e, hw y hy, off f y hy, add_zero], fun y hy => ?_, Nf, ?_⟩
  · nth_rewrite 1 [e y]; rw [Td, if_pos hy]
    congr 2
    unfold smc_k smc_ee
    simp only [sub_mul, sum_sub_distrib, mul_sub]
    congr 1
    simp only [mul_sum]; exact sum_congr rfl fun z _ => by ring
  · -- the component along `Ω`
    set J := a ^ 4 * ∑ y ∈ B, O y * f y with hJ
    set J0 := a ^ 4 * ∑ y ∈ B, O y * w y with hJ0
    set β : norm_Site 4 n → ℝ := fun z => a ^ 4 * ∑ y ∈ B, smc_k s a z y * O y ^ 3 - O z / 6 with hβ
    have pi9 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have β1 : ∀ z ∈ B, |β z| ≤ (M1 + C4) * θ * O z := fun z hz => by
      have q1 := K1 z hz
      have e2 : β z = (a ^ 4 * ∑ y ∈ B, smc_cs s a z y * O y ^ 3 - O z / 2) - O z / (8 * Real.pi ^ 2) * (a ^ 4 * ∑ y ∈ B, O y ^ 4 - bx_vv) := by
        simp only [hβ]
        have : ∑ y ∈ B, smc_k s a z y * O y ^ 3 = ∑ y ∈ B, smc_cs s a z y * O y ^ 3 - O z / (8 * Real.pi ^ 2) * ∑ y ∈ B, O y ^ 4 := by
          rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
          unfold smc_k smc_ee; ring
        rw [this]; unfold bx_vv; field_simp; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      have q2 : |O z / (8 * Real.pi ^ 2) * (a ^ 4 * ∑ y ∈ B, O y ^ 4 - bx_vv)| ≤ O z * (C4 * θ) := by
        rw [abs_mul, abs_of_pos (div_pos (o z) (by positivity))]
        exact mul_le_mul (div_le_self (o z).le (by linarith)) K4 (abs_nonneg _) (o z).le
      calc _ ≤ M1 * θ * O z + O z * (C4 * θ) := add_le_add q1 q2
        _ = _ := by ring
    have eJ : J = J0 + τ * (a ^ 4 * ∑ z ∈ B, f z * β z) + τ / 6 * J := by
      have s1 : J = J0 + a ^ 4 * ∑ y ∈ B, O y * T f y := by
        rw [hJ, hJ0, ← mul_add, ← sum_add_distrib]; congr 1
        exact sum_congr rfl fun y _ => by nth_rewrite 1 [e y]; ring
      have s2 : a ^ 4 * ∑ y ∈ B, O y * T f y = τ * (a ^ 4 * ∑ z ∈ B, f z * (β z + O z / 6)) := by
        have : ∀ y ∈ B, O y * T f y = τ * (a ^ 4 * ∑ z ∈ B, smc_k s a y z * O y ^ 3 * f z) := fun y hy => by
          rw [Td, if_pos hy]; simp only [mul_sum]; exact sum_congr rfl fun z _ => by ring
        rw [sum_congr rfl this]
        simp only [hβ, sub_add_cancel, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
        rw [ksym y z]; ring
      have s3 : ∑ z ∈ B, f z * (O z / 6) = (∑ y ∈ B, O y * f y) / 6 := by rw [sum_div]; exact sum_congr rfl fun z _ => by ring
      have : a ^ 4 * ∑ y ∈ B, O y * T f y = τ * (a ^ 4 * ∑ z ∈ B, f z * β z) + τ / 6 * J := by
        rw [s2]; simp only [mul_add, sum_add_distrib]; rw [s3, hJ]; ring
      rw [this] at s1; linarith
    have r : |a ^ 4 * ∑ z ∈ B, f z * β z| ≤ (M1 + C4) * θ * N f := by
      rw [abs_mul, abs_of_pos a40]
      calc _ ≤ a ^ 4 * ∑ z ∈ B, |f z| * ((M1 + C4) * θ * O z) := by
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)) a40.le
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (β1 z hz) (abs_nonneg _)
        _ = _ := by simp only [N, mul_sum]; exact sum_congr rfl fun z _ => by ring
    set X := a ^ 4 * ∑ z ∈ B, f z * β z with hX
    have e3 : J * (1 - τ / 6) = J0 + τ * X := by linarith
    have t2 : 1 / 2 ≤ 1 - τ / 6 := by linarith
    have q : |J| * (1 / 2) ≤ |J0| + 3 * |X| := by
      calc _ ≤ |J| * (1 - τ / 6) := by gcongr
        _ = |J0 + τ * X| := by rw [← e3, abs_mul J, abs_of_pos (by linarith : 0 < 1 - τ / 6)]
        _ ≤ |J0| + |τ * X| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul τ X, abs_of_nonneg τ0]; gcongr
    have w0 := N0 w
    have q2 : (M1 + C4) * θ * N f ≤ (M1 + C4) * θ * (10 * N w) := by gcongr
    have q3 : 0 ≤ M0 * θ * N w := by positivity
    show |J| ≤ 2 * |J0| + (M0 + 60 * (M1 + C4)) * θ * N w
    nlinarith
end Rg
