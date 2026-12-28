import FixedCoupling.RgSmcA4

/-!
# Prop. S, part 5: `C(2Ω³) ≈ Ω` on the torus
`smc_nbr` : a neighbour is a formal neighbour, or it is on the other side of a face; then its representative is not larger.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n] {a : ℝ}

lemma smc_vnb (v : ZMod n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : ((v + (σ : ZMod n)).valMinAbs : ℤ) = v.valMinAbs + σ ∨
    ((v + (σ : ZMod n)).valMinAbs.natAbs ≤ (v.valMinAbs + σ).natAbs ∧ n ≤ 2 * (v + (σ : ZMod n)).valMinAbs.natAbs + 5) := by
  have e : ((v.valMinAbs + σ : ℤ) : ZMod n) = v + (σ : ZMod n) := by push_cast; first | rfl | rw [ZMod.coe_valMinAbs]
  rcases mom_vma (M := n) (k := v.valMinAbs + σ) _ e.symm with h | h
  · exact Or.inl h
  · refine Or.inr ⟨by rw [← e]; exact smc_vma _, ?_⟩
    have h1 := ZMod.natAbs_valMinAbs_add_le (v + (σ : ZMod n)) (-(σ : ZMod n))
    rw [add_neg_cancel_right] at h1
    have h2 : (-(σ : ZMod n)).valMinAbs.natAbs ≤ 1 := by
      have := smc_vma (n := n) (-σ)
      push_cast at this
      rcases hσ with rfl | rfl <;> simpa using this
    have h3 := h1.trans (Int.natAbs_add_le _ _)
    simp only [Int.abs_eq_natAbs] at h
    have h4 : (v.valMinAbs + σ).natAbs ≤ v.valMinAbs.natAbs + 1 := (Int.natAbs_add_le _ _).trans (by rcases hσ with rfl | rfl <;> simp)
    omega

/-- The coordinates in macroscopic units. -/
noncomputable def smc_t (a : ℝ) (y : norm_Site 4 n) (i : Fin 4) : ℝ := a * ((y i).valMinAbs : ℝ)
lemma smc_r2 (y : norm_Site 4 n) : ∑ i, smc_t a y i ^ 2 = smc_r a y ^ 2 := by
  unfold smc_r bx_nr bx_torY smc_t; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem smc_nbr (a0 : 0 < a) (hn : 12 ≤ n) (y : norm_Site 4 n) (i : Fin 4) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    let ρ := smc_r a (y + Pi.single i (σ : ZMod n)) ^ 2
    let ρ' := smc_r a y ^ 2 + 2 * a * (σ * smc_t a y i) + a ^ 2
    ρ = ρ' ∨ (ρ ≤ ρ' ∧ (a * n) ^ 2 / 16 ≤ ρ) := by
  intro ρ ρ'
  have e1 : ρ = ∑ j ∈ univ.erase i, smc_t a y j ^ 2 + (a * ((y i + (σ : ZMod n)).valMinAbs : ℝ)) ^ 2 := by
    show smc_r a _ ^ 2 = _
    rw [← smc_r2, ← sum_erase_add _ _ (mem_univ i)]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      unfold smc_t; rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
    · unfold smc_t; rw [Pi.add_apply, Pi.single_eq_same]
  have s1 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e2 : ρ' = ∑ j ∈ univ.erase i, smc_t a y j ^ 2 + (a * (((y i).valMinAbs + σ : ℤ) : ℝ)) ^ 2 := by
    show smc_r a _ ^ 2 + _ + _ = _
    rw [← smc_r2, ← sum_erase_add _ _ (mem_univ i)]
    unfold smc_t; push_cast; linear_combination (-a ^ 2) * s1
  rcases smc_vnb (y i) σ hσ with h | ⟨h, h'⟩
  · left; rw [e1, e2, h]
  · right
    have ab : ∀ z : ℤ, (a * (z : ℝ)) ^ 2 = a ^ 2 * (z.natAbs : ℝ) ^ 2 := fun z => by rw [mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have S0 : 0 ≤ ∑ j ∈ univ.erase i, smc_t a y j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨?_, ?_⟩
    · rw [e1, e2, ab, ab]; gcongr
    · rw [e1, ab]
      have : (n : ℝ) / 4 ≤ ((y i + (σ : ZMod n)).valMinAbs.natAbs : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * ((y i + (σ : ZMod n)).valMinAbs.natAbs : ℝ) + 5 := by exact_mod_cast h'
        have h2 : (12 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc _ = a ^ 2 * ((n : ℝ) / 4) ^ 2 := by ring
        _ ≤ a ^ 2 * ((y i + (σ : ZMod n)).valMinAbs.natAbs : ℝ) ^ 2 := by gcongr
        _ ≤ _ := le_add_of_nonneg_left S0

lemma smc_nb2 (a0 : 0 < a) (hn : 12 ≤ n) (φ : ℝ → ℝ) (hφ : ∀ ρ ρ', (a * n) ^ 2 / 16 ≤ ρ → ρ ≤ ρ' → φ ρ ≤ φ ρ') (y : norm_Site 4 n) :
    ∑ i, (2 * φ (smc_r a y ^ 2) - φ (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2) - φ (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2)) ≤
      ∑ i, (2 * φ (smc_r a y ^ 2) - φ (smc_r a (y + Pi.single i 1) ^ 2) - φ (smc_r a (y - Pi.single i 1) ^ 2)) := by
  refine sum_le_sum fun i _ => ?_
  have h1 : φ (smc_r a (y + Pi.single i 1) ^ 2) ≤ φ (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2) := by
    have := smc_nbr a0 hn y i 1 (Or.inl rfl)
    simp only [Int.cast_one, one_mul] at this
    rcases this with h | ⟨h, h'⟩
    · rw [h]
    · exact hφ _ _ h' h
  have h2 : φ (smc_r a (y - Pi.single i 1) ^ 2) ≤ φ (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2) := by
    have := smc_nbr a0 hn y i (-1) (Or.inr rfl)
    simp only [Int.cast_neg, Int.cast_one, Pi.single_neg, ← sub_eq_add_neg, neg_one_mul, mul_neg] at this
    rcases this with h | ⟨h, h'⟩
    · rw [h]
    · exact hφ _ _ h' h
  linarith

/-- `Ω ≤ (1+3a²) C(2Ω³) + P⁻² C Ω`. -/
theorem smc_COlo (a0 : 0 < a) (ha : a ≤ 1 / 4) (hn : 12 ≤ n) (z : norm_Site 4 n) :
    smc_O a z ≤ (1 + 3 * a ^ 2) * (a ^ 2 * ∑ y, smc_C n z y * (2 * smc_O a y ^ 3)) + ((n : ℝ) ^ 2)⁻¹ * ∑ y, smc_C n z y * smc_O a y := by
  have h : ∀ y, smc_H (smc_O a) y ≤ (1 + 3 * a ^ 2) * a ^ 2 * (2 * smc_O a y ^ 3) + ((n : ℝ) ^ 2)⁻¹ * smc_O a y := fun y => by
    have k := smc_nb2 a0 hn (fun ρ => -(2 / (1 + ρ))) (fun ρ ρ' h h' => by
      have : 0 ≤ ρ := le_trans (by positivity) h
      show -(2 / (1 + ρ)) ≤ -(2 / (1 + ρ'))
      rw [neg_le_neg_iff]; gcongr) y
    have l := smc_lap_lo (smc_r2 (a := a) y) a0 ha
    unfold smc_H
    simp only [smc_O_eq]
    have e : ∀ A B C : ℝ, 2 * -A - -B - -C = -(2 * A - B - C) := fun A B C => by ring
    simp only [e, sum_neg_distrib] at k
    linarith
  have m := smc_cmp (w := smc_O a) (w' := smc_C n *ᵥ fun y => (1 + 3 * a ^ 2) * a ^ 2 * (2 * smc_O a y ^ 3) + ((n : ℝ) ^ 2)⁻¹ * smc_O a y) (fun y => by rw [smc_HC]; exact h y) z
  refine m.trans (le_of_eq ?_)
  simp only [Matrix.mulVec, dotProduct, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun y _ => by ring

/-- `(1-10a²) C(2Ω³) ≤ Ω + 512 r²/P⁴ + 4096/P²`. -/
theorem smc_COup (a0 : 0 < a) (ha : a ≤ 1 / 4) (hn : 12 ≤ n) (z : norm_Site 4 n) :
    (1 - 10 * a ^ 2) * (a ^ 2 * ∑ y, smc_C n z y * (2 * smc_O a y ^ 3)) ≤ smc_O a z + 512 / (a * n) ^ 4 * smc_r a z ^ 2 + 4096 / (a * n) ^ 2 := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set P := a * n with hP
  have P0 : 0 < P := by positivity
  set φ : ℝ → ℝ := fun ρ => 2 / (1 + ρ) + 512 / P ^ 4 * ρ + 4096 / P ^ 2 with hφ
  have mono : ∀ ρ ρ', P ^ 2 / 16 ≤ ρ → ρ ≤ ρ' → φ ρ ≤ φ ρ' := fun ρ ρ' h h' => by
    have r0 : 0 < ρ := lt_of_lt_of_le (by positivity) h
    have e : φ ρ' - φ ρ = (ρ' - ρ) * (512 / P ^ 4 - 2 / ((1 + ρ) * (1 + ρ'))) := by
      have : 0 < 1 + ρ := by linarith
      have : 0 < 1 + ρ' := by linarith
      simp only [hφ]; field_simp; ring
    have : 2 / ((1 + ρ) * (1 + ρ')) ≤ 512 / P ^ 4 := by
      calc _ ≤ 2 / (P ^ 2 / 16 * (P ^ 2 / 16)) := by gcongr <;> linarith
        _ = _ := by field_simp; norm_num
    have := mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 this)
    linarith
  have h : ∀ y, (1 - 10 * a ^ 2) * a ^ 2 * (2 * smc_O a y ^ 3) ≤ smc_H (fun y => φ (smc_r a y ^ 2)) y := fun y => by
    have k := smc_nb2 a0 hn φ mono y
    have l := smc_lap_up (smc_r2 (a := a) y) a0 ha
    unfold smc_H
    have e : ∑ i, (2 * φ (smc_r a y ^ 2) - φ (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2) - φ (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2)) =
        ∑ i, (2 * (2 / (1 + smc_r a y ^ 2)) - 2 / (1 + (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2)) - 2 / (1 + (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2))) - 4096 * a ^ 2 / P ^ 4 := by
      have : ∀ i, 2 * φ (smc_r a y ^ 2) - φ (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2) - φ (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2) =
        (2 * (2 / (1 + smc_r a y ^ 2)) - 2 / (1 + (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2)) - 2 / (1 + (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2))) - 1024 * a ^ 2 / P ^ 4 := fun i => by
        simp only [hφ]; ring
      simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have m : 4096 * a ^ 2 / P ^ 4 ≤ ((n : ℝ) ^ 2)⁻¹ * φ (smc_r a y ^ 2) := by
      have : 4096 / P ^ 2 ≤ φ (smc_r a y ^ 2) := by simp only [hφ]; exact le_add_of_nonneg_left (by positivity)
      calc _ = ((n : ℝ) ^ 2)⁻¹ * (4096 / P ^ 2) := by rw [hP]; field_simp
        _ ≤ _ := by gcongr
    rw [e] at k
    simp only [smc_O_eq]
    linarith
  have m := smc_cmp (w := smc_C n *ᵥ fun y => (1 - 10 * a ^ 2) * a ^ 2 * (2 * smc_O a y ^ 3)) (w' := fun y => φ (smc_r a y ^ 2)) (fun y => by rw [smc_HC]; exact h y) z
  have e : φ (smc_r a z ^ 2) = smc_O a z + 512 / P ^ 4 * smc_r a z ^ 2 + 4096 / P ^ 2 := by simp only [hφ, smc_O_eq]
  rw [← e]
  refine le_trans (le_of_eq ?_) m
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun y _ => by ring
end
end Rg
