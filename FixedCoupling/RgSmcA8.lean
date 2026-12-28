import FixedCoupling.RgSmcA6
import FixedCoupling.RgSmcA7

/-!
# Prop. S, part 8: sums of `Ω⁴`, `Ω⁵`, `Ω⁵|y-z|²` over the ball `|y| ≤ ρ` of the torus
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n] {a ρ : ℝ}

noncomputable def smc_B (n : ℕ) [NeZero n] (a ρ : ℝ) : Finset (norm_Site 4 n) := univ.filter fun y => smc_r a y ≤ ρ
lemma smc_memB {y : norm_Site 4 n} : y ∈ smc_B n a ρ ↔ smc_r a y ≤ ρ := by simp [smc_B]
lemma smc_B0 (hρ : 0 ≤ ρ) : (0 : norm_Site 4 n) ∈ smc_B n a ρ := by rw [smc_memB, smc_r_zero]; exact hρ

lemma smc_t_le (y : norm_Site 4 n) (i : Fin 4) : |smc_t a y i| ≤ smc_r a y := by
  refine abs_le_of_sq_le_sq ?_ (smc_r_nn y)
  rw [← smc_r2]; exact single_le_sum (f := fun i => smc_t a y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- `4|v_i| ≤ n` in the ball. -/
lemma smc_v4 (a0 : 0 < a) (hP : 8 * ρ ≤ a * n) {y : norm_Site 4 n} (hy : y ∈ smc_B n a ρ) (i : Fin 4) : 8 * |(y i).valMinAbs| ≤ n := by
  have h := (smc_t_le (a := a) y i).trans (smc_memB.1 hy)
  unfold smc_t at h
  rw [abs_mul, abs_of_pos a0] at h
  have : 8 * |((y i).valMinAbs : ℝ)| ≤ n := by
    refine le_of_mul_le_mul_left ?_ a0; linarith
  exact_mod_cast this

lemma smc_vsub (a0 : 0 < a) (hP : 8 * ρ ≤ a * n) {y z : norm_Site 4 n} (hy : y ∈ smc_B n a ρ) (hz : z ∈ smc_B n a ρ) (i : Fin 4) : ((y - z) i).valMinAbs = (y i).valMinAbs - (z i).valMinAbs := by
  have h1 := abs_le.1 (show |(y i).valMinAbs| ≤ (n : ℤ) / 8 by have := smc_v4 a0 hP hy i; omega)
  have h2 := abs_le.1 (show |(z i).valMinAbs| ≤ (n : ℤ) / 8 by have := smc_v4 a0 hP hz i; omega)
  have n0 := NeZero.pos n
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, ?_⟩
  · push_cast; rfl
  · omega
  · omega

lemma smc_dE (a0 : 0 < a) (hP : 8 * ρ ≤ a * n) {y z : norm_Site 4 n} (hy : y ∈ smc_B n a ρ) (hz : z ∈ smc_B n a ρ) :
    a ^ 2 * sq2 (smc_v (y - z)) = smc_r a y ^ 2 + smc_r a z ^ 2 - 2 * ∑ i, smc_t a z i * smc_t a y i := by
  rw [← smc_r2, ← smc_r2, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  unfold sq2
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold smc_v smc_t
  rw [smc_vsub a0 hP hy hz i]; push_cast; ring

lemma smc_odd (a0 : 0 < a) (hP : 8 * ρ ≤ a * n) (φ : ℝ → ℝ) (i : Fin 4) : ∑ y ∈ smc_B n a ρ, φ (smc_r a y) * smc_t a y i = 0 := by
  have tn : ∀ y ∈ smc_B n a ρ, ∀ j, smc_t a (-y) j = - smc_t a y j := fun y hy j => by
    unfold smc_t
    have h1 := abs_le.1 (show |(y j).valMinAbs| ≤ (n : ℤ) / 8 by have := smc_v4 a0 hP hy j; omega)
    have n0 := NeZero.pos n
    have : ((-y) j).valMinAbs = -(y j).valMinAbs := by
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, ?_⟩
      · push_cast; rfl
      · omega
      · omega
    rw [this]; push_cast; ring
  have rn : ∀ y ∈ smc_B n a ρ, smc_r a (-y) = smc_r a y := fun y hy => by
    refine (pow_left_inj₀ (smc_r_nn _) (smc_r_nn _) two_ne_zero).1 ?_
    rw [← smc_r2, ← smc_r2]; exact sum_congr rfl fun j _ => by rw [tn y hy j, neg_sq]
  have k : ∑ y ∈ smc_B n a ρ, φ (smc_r a y) * smc_t a y i = ∑ y ∈ smc_B n a ρ, -(φ (smc_r a y) * smc_t a y i) := by
    refine sum_nbij' (fun y => -y) (fun y => -y) (fun y hy => ?_) (fun y hy => ?_) (fun y _ => neg_neg y) (fun y _ => neg_neg y) fun y hy => ?_
    · rw [smc_memB, rn y hy]; exact smc_memB.1 hy
    · rw [smc_memB, rn y hy]; exact smc_memB.1 hy
    · rw [rn y hy, tn y hy]; ring
  rw [sum_neg_distrib] at k; linarith

lemma smc_W_O (y : norm_Site 4 n) : DSTriviality.S4.W (FlatTriviality.pt a (smc_v y)) = smc_O a y := rfl
end

theorem smc_S45 {p : ℕ} (hp : p = 4 ∨ p = 5) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a ρ : ℝ), 0 < a → a ≤ 1 → 1 ≤ ρ → 8 * ρ ≤ a * n →
    |a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_O a y ^ p - bx_vv| ≤ C * (a + (ρ ^ 2)⁻¹) := by
  classical
  obtain ⟨C, C0, h⟩ := smc_ballZ hp
  refine ⟨C, C0, fun n _ a ρ a0 a1 ρ1 hP => ?_⟩
  have inj : Function.Injective (smc_v (n := n)) := fun y z h => funext fun i => ZMod.injective_valMinAbs (congrFun h i)
  have k := h a ρ a0 a1 ρ1 ((smc_B n a ρ).image smc_v) fun k hk => by
    have kb : ∀ i, 8 * |k i| ≤ (n : ℤ) := fun i => by
      have h1 : (a * (k i : ℝ)) ^ 2 ≤ ρ ^ 2 := (single_le_sum (f := fun i => (FlatTriviality.pt a k i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hk
      have h2 := abs_le_of_sq_le_sq h1 (by linarith)
      rw [abs_mul, abs_of_pos a0] at h2
      have : 8 * |(k i : ℝ)| ≤ n := by refine le_of_mul_le_mul_left ?_ a0; linarith
      exact_mod_cast this
    have n0 := NeZero.pos n
    have ev : smc_v (fun i => (k i : ZMod n)) = k := funext fun i => (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := abs_le.1 (show |k i| ≤ (n : ℤ) / 8 by have := kb i; omega); omega, by have := abs_le.1 (show |k i| ≤ (n : ℤ) / 8 by have := kb i; omega); omega⟩
    refine mem_image.2 ⟨fun i => (k i : ZMod n), ?_, ev⟩
    rw [smc_memB]
    refine Real.sqrt_le_iff.2 ⟨by linarith, le_trans (le_of_eq ?_) hk⟩
    refine sum_congr rfl fun i _ => ?_
    have : ((k i : ZMod n)).valMinAbs = k i := congrFun ev i
    unfold bx_torY
    rw [this]; rfl
  rw [sum_image fun y _ z _ h => inj h] at k
  simpa only [smc_W_O] using k
end Rg
