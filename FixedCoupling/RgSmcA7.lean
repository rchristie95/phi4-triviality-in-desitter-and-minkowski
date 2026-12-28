import FixedCoupling.RgSmcA5
import DSTriviality.FreeBd

/-!
# Prop. S, part 7: a sharp lower bound of the propagator at distances far below the side
`smc_Clow` : `C(x,y) ≥ ((1+ε) 4π²|y-x|² + K)⁻¹ - K (1+log n)/n²` (Euclidean distance), from the propagator of `ℤ⁴` (`free_ex`) cut at the height `M ~ n⁻²`.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

lemma smc_free (ε : ℝ) (ε0 : 0 < ε) : ∃ (h : Site → ℝ) (K : ℝ), 0 < K ∧ (∀ x, 8 * h x - ∑ i, (h (x + Pi.single i 1) + h (x - Pi.single i 1)) = if x = 0 then 1 else 0) ∧ (∀ x, 0 < h x) ∧
    (∀ x, h x ≤ K * (1 + sq2 x)⁻¹) ∧ ∀ x, ((1 + ε) * (4 * Real.pi ^ 2 * sq2 x) + K)⁻¹ ≤ h x := by
  obtain ⟨h, fr, h0, lim⟩ := free_ex
  have e1 : ∀ᶠ v in cofinite, 4 * Real.pi ^ 2 * (h v * sq2 v) ≤ 2 := lim.eventually_le_const (by norm_num)
  have e2 : ∀ᶠ v in cofinite, (1 + ε)⁻¹ ≤ 4 * Real.pi ^ 2 * (h v * sq2 v) := lim.eventually_const_le (inv_lt_one_of_one_lt₀ (by linarith))
  have fin : {v | ¬(4 * Real.pi ^ 2 * (h v * sq2 v) ≤ 2 ∧ (1 + ε)⁻¹ ≤ 4 * Real.pi ^ 2 * (h v * sq2 v))}.Finite := e1.and e2
  set S := fin.toFinset with hS
  have s0 : ∀ v, 0 ≤ h v * (1 + sq2 v) := fun v => mul_nonneg (h0 v).le (by have := sq2_nn v; linarith)
  have s1 : ∀ v, 0 ≤ (h v)⁻¹ := fun v => (inv_pos.2 (h0 v)).le
  have A0 : 0 ≤ ∑ v ∈ S, h v * (1 + sq2 v) := sum_nonneg fun v _ => s0 v
  have B0 : 0 ≤ ∑ v ∈ S, (h v)⁻¹ := sum_nonneg fun v _ => s1 v
  refine ⟨h, 1 + ∑ v ∈ S, h v * (1 + sq2 v) + ∑ v ∈ S, (h v)⁻¹, by positivity, fr.1, h0, fun x => ?_, fun x => ?_⟩
  · have q : 0 < 1 + sq2 x := by have := sq2_nn x; linarith
    rw [← div_eq_mul_inv, le_div_iff₀ q]
    by_cases hx : x ∈ S
    · have := single_le_sum (f := fun v => h v * (1 + sq2 v)) (fun v _ => s0 v) hx
      linarith
    · have k := not_not.1 (fun c => hx (fin.mem_toFinset.2 c)) |>.1
      have k2 := not_not.1 (fun c => hx (fin.mem_toFinset.2 c)) |>.2
      have pi3 := Real.pi_gt_three
      have p9 : 9 ≤ Real.pi ^ 2 := by nlinarith
      have sx : 1 ≤ sq2 x := by
        have : sq2 x ≠ 0 := fun c => by rw [c, mul_zero, mul_zero] at k2; exact absurd k2 (not_le.2 (by positivity))
        have e : sq2 x = ((∑ i, x i ^ 2 : ℤ) : ℝ) := by unfold sq2; push_cast; rfl
        rw [e] at this ⊢
        have z0 : (0 : ℤ) ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have z1 : (∑ i, x i ^ 2 : ℤ) ≠ 0 := fun c => this (by rw [c]; norm_num)
        exact_mod_cast (by omega : (1 : ℤ) ≤ ∑ i, x i ^ 2)
      have hs : 0 ≤ h x * sq2 x := mul_nonneg (h0 x).le (sq2_nn x)
      have : h x ≤ h x * sq2 x := le_mul_of_one_le_right (h0 x).le sx
      nlinarith
  · have q : 0 ≤ (1 + ε) * (4 * Real.pi ^ 2 * sq2 x) := by have := sq2_nn x; positivity
    refine inv_le_of_inv_le₀ (h0 x) ?_
    by_cases hx : x ∈ S
    · have := single_le_sum (f := fun v => (h v)⁻¹) (fun v _ => s1 v) hx
      linarith
    · have k := not_not.1 (fun c => hx (fin.mem_toFinset.2 c)) |>.2
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at k
      have : (h x)⁻¹ ≤ (1 + ε) * (4 * Real.pi ^ 2 * sq2 x) := by
        rw [inv_le_iff_one_le_mul₀ (h0 x)]; linarith
      linarith

/-- The representative of `y`. -/
def smc_v {n : ℕ} (y : norm_Site 4 n) : Site := fun i => (y i).valMinAbs

theorem smc_Clow (ε : ℝ) (ε0 : 0 < ε) : ∃ K, 0 < K ∧ ∀ (n : ℕ) [NeZero n], 14 ≤ n → ∀ x y : norm_Site 4 n,
    ((1 + ε) * (4 * Real.pi ^ 2 * sq2 (smc_v (y - x))) + K)⁻¹ - K * (1 + Real.log n) / (n : ℝ) ^ 2 ≤ smc_C n x y := by
  obtain ⟨h, K, K0, eq, h0, up, lo⟩ := smc_free ε ε0
  obtain ⟨K1, K10, hC⟩ := smc_C_le
  refine ⟨K + 16 * K + K1 * (K * 40000), by positivity, fun n _ hn x y => ?_⟩
  have n0 : (14 : ℝ) ≤ n := by exact_mod_cast hn
  set M := 16 * K / (n : ℝ) ^ 2 with hM
  set u : norm_Site 4 n → ℝ := fun z => max (h (smc_v (z - x)) - M) 0 with hu
  have u0 : ∀ z, 0 ≤ u z := fun z => le_max_right _ _
  have uh : ∀ z, u z ≤ h (smc_v (z - x)) := fun z => max_le (by have : 0 ≤ M := by positivity
                                                                linarith) (h0 _).le
  -- where `u > 0` no neighbour is on the other side of a face
  have nb : ∀ z, 0 < u z → ∀ (i : Fin 4) (σ : ℤ), σ = 1 ∨ σ = -1 → smc_v (z + Pi.single i (σ : ZMod n) - x) = smc_v (z - x) + Pi.single i σ := fun z hz i σ hσ => by
    have hz : M < h (smc_v (z - x)) := by
      by_contra c
      have : u z = 0 := max_eq_right (by linarith [not_lt.1 c])
      linarith
    funext j
    rw [show z + Pi.single i (σ : ZMod n) - x = (z - x) + Pi.single i (σ : ZMod n) by abel]
    unfold smc_v
    by_cases hj : j = i
    · subst hj
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
      rcases smc_vnb ((z - x) j) σ hσ with k | ⟨k1, k2⟩
      · exact k
      exfalso
      have k3 : n ≤ 4 * ((z - x) j).valMinAbs.natAbs := by rcases hσ with rfl | rfl <;> omega
      have k4 : ((n : ℝ) / 4) ^ 2 ≤ sq2 (smc_v (z - x)) := by
        have : (n : ℝ) / 4 ≤ (((z - x) j).valMinAbs.natAbs : ℝ) := by
          have : (n : ℝ) ≤ 4 * (((z - x) j).valMinAbs.natAbs : ℝ) := by exact_mod_cast k3
          linarith
        calc _ ≤ (((z - x) j).valMinAbs.natAbs : ℝ) ^ 2 := by gcongr
          _ = (smc_v (z - x) j : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; rfl
          _ ≤ _ := single_le_sum (f := fun i => (smc_v (z - x) i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
      have k5 := up (smc_v (z - x))
      have : K * (1 + sq2 (smc_v (z - x)))⁻¹ ≤ M := by
        rw [← div_eq_mul_inv, hM, div_le_div_iff₀ (by have := sq2_nn (smc_v (z - x)); linarith) (by positivity)]
        nlinarith
      linarith
    · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, add_zero, add_zero]
  have Hu : ∀ z, smc_H u z ≤ ((n : ℝ) ^ 2)⁻¹ * u z + (if z = x then 1 else 0) := fun z => by
    unfold smc_H
    refine add_le_add_right ?_ _
    rcases (u0 z).eq_or_lt with hz | hz
    · have : ∑ i, (2 * u z - u (z + Pi.single i 1) - u (z - Pi.single i 1)) ≤ 0 := sum_nonpos fun i _ => by
        have := u0 (z + Pi.single i 1); have := u0 (z - Pi.single i 1); linarith
      refine this.trans ?_; split_ifs <;> norm_num
    · have e := eq (smc_v (z - x))
      have uz : u z = h (smc_v (z - x)) - M := by
        rcases max_choice (h (smc_v (z - x)) - M) 0 with k | k
        · exact k
        · exact absurd hz (by rw [show u z = 0 from k]; exact lt_irrefl _)
      have s : ∑ i, (2 * u z - u (z + Pi.single i 1) - u (z - Pi.single i 1)) ≤ ∑ i, (2 * h (smc_v (z - x)) - (h (smc_v (z - x) + Pi.single i 1) + h (smc_v (z - x) - Pi.single i 1))) := sum_le_sum fun i _ => by
        have a1 := nb z hz i 1 (Or.inl rfl)
        have a2 := nb z hz i (-1) (Or.inr rfl)
        simp only [Int.cast_one, Int.cast_neg, Pi.single_neg, ← sub_eq_add_neg] at a1 a2
        have b1 : h (smc_v (z - x) + Pi.single i 1) - M ≤ u (z + Pi.single i 1) := by rw [← a1]; exact le_max_left _ _
        have b2 : h (smc_v (z - x) - Pi.single i 1) - M ≤ u (z - Pi.single i 1) := by rw [← a2]; exact le_max_left _ _
        linarith
      refine s.trans ?_
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e0 : (smc_v (z - x) = 0) ↔ z = x := by
        constructor
        · intro c; refine sub_eq_zero.1 (funext fun i => ?_)
          exact (ZMod.valMinAbs_eq_zero _).1 (congrFun c i)
        · rintro rfl; funext i; simp [smc_v]
      have e' : (if smc_v (z - x) = 0 then (1 : ℝ) else 0) = if z = x then 1 else 0 := if_congr e0 rfl rfl
      rw [← e', ← e]; push_cast; linarith
  have cm := smc_cmp (w := u - smc_C n *ᵥ fun z => ((n : ℝ) ^ 2)⁻¹ * u z) (w' := smc_C n *ᵥ Pi.single x 1) (fun z => by
    have l : smc_H (u - smc_C n *ᵥ fun z => ((n : ℝ) ^ 2)⁻¹ * u z) z = smc_H u z - ((n : ℝ) ^ 2)⁻¹ * u z := by
      rw [← smc_Cmul, Matrix.mulVec_sub, smc_Cmul, smc_Cmul, smc_HC]; rfl
    rw [l, smc_HC, Pi.single_apply]; linarith [Hu z]) y
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.sub_apply] at cm
  rw [smc_C_symm] at cm
  -- the correction
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have corr : (smc_C n *ᵥ fun z => ((n : ℝ) ^ 2)⁻¹ * u z) y ≤ K1 * (K * 40000) * (1 + Real.log n) / (n : ℝ) ^ 2 := by
    have ck : ∀ x z : norm_Site 4 n, ((1 + (cov_len (z - x) : ℝ)) ^ 2)⁻¹ ≤ smc_e 1 1 x z := fun x z => by
      unfold smc_e smc_d; rw [one_mul]
      have : (0 : ℝ) ≤ cov_len (z - x) := Nat.cast_nonneg _
      exact inv_anti₀ (by positivity) (by nlinarith)
    have uk : ∀ z, u z ≤ K * (4 * smc_e 1 1 x z) := fun z => by
      refine (uh z).trans ((up _).trans (mul_le_mul_of_nonneg_left ?_ K0.le))
      unfold smc_e smc_d
      have s2 : (cov_len (z - x) : ℝ) ^ 2 ≤ 4 * sq2 (smc_v (z - x)) := by
        have e : (cov_len (z - x) : ℝ) = ∑ i, |(smc_v (z - x) i : ℝ)| := by unfold cov_len smc_v; push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl
        rw [e]
        refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
        unfold sq2; simp
      rw [one_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by have := sq2_nn (smc_v (z - x)); linarith)]
      linarith
    have ℓ := fun x : norm_Site 4 n => smc_S1 (n := n) one_pos (s := 1) (ρ := 2 * n) le_rfl (by linarith) x univ fun y _ => by unfold smc_d; rw [one_mul]; exact smc_len_le _
    have E := smc_E2 (n := n) one_pos one_pos le_rfl (D := univ) (mem_univ 0) (fun x _ => ℓ x) (mem_univ y) (mem_univ x)
    rw [one_pow, one_mul] at E
    have lg : 4000 * (1 + Real.log (2 * (2 * n) / 1)) ≤ 10000 * (1 + Real.log n) := by
      have : Real.log (2 * (2 * n) / 1) = Real.log 4 + Real.log n := by rw [div_one, ← mul_assoc, Real.log_mul (by norm_num) (by positivity)]; norm_num
      have l4 : Real.log 4 ≤ 1.4 := by
        have := Real.log_two_lt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      rw [this]; linarith
    calc _ = ((n : ℝ) ^ 2)⁻¹ * ∑ z, smc_C n y z * u z := by simp only [Matrix.mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ z, K1 * smc_e 1 1 y z * (K * (4 * smc_e 1 1 x z)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul ((hC n y z).trans (mul_le_mul_of_nonneg_left (ck y z) K10.le)) (uk z) (u0 z) (mul_nonneg K10.le (smc_e_pos (a := 1) one_pos y z).le)) (by positivity)
      _ = ((n : ℝ) ^ 2)⁻¹ * (K1 * (K * 4) * ∑ z, smc_e 1 1 y z * smc_e 1 1 x z) := by congr 1; rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * (K1 * (K * 4) * (10000 * (1 + Real.log n))) := by gcongr; exact E.trans lg
      _ = _ := by ring
  have f1 : ((1 + ε) * (4 * Real.pi ^ 2 * sq2 (smc_v (y - x))) + (K + 16 * K + K1 * (K * 40000)))⁻¹ ≤ h (smc_v (y - x)) := by
    refine le_trans (inv_anti₀ ?_ ?_) (lo _)
    · have := sq2_nn (smc_v (y - x)); positivity
    · have : 0 ≤ 16 * K + K1 * (K * 40000) := by positivity
      linarith
  have f2 : h (smc_v (y - x)) - M ≤ u y := le_max_left _ _
  have f3 : M ≤ (K + 16 * K) * (1 + Real.log n) / (n : ℝ) ^ 2 := by
    rw [hM]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg K0.le l0]
  have f4 : (K + 16 * K + K1 * (K * 40000)) * (1 + Real.log n) / (n : ℝ) ^ 2 = (K + 16 * K) * (1 + Real.log n) / (n : ℝ) ^ 2 + K1 * (K * 40000) * (1 + Real.log n) / (n : ℝ) ^ 2 := by ring
  rw [f4]; linarith
end Rg
