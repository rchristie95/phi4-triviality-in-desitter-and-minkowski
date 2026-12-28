import FixedCoupling.RgSmaB5
import FixedCoupling.RgSmaA5

/-!
# Package P2, part 8: the propagator `C = (-Δ+m²)⁻¹` of the torus with `m² M² = 1` has the properties `sma_Pr`
-/
open Finset Matrix
namespace Rg
section
variable {M : ℕ} [NeZero M]

/-- The kernel of `C`. -/
noncomputable def sma_Gk (M : ℕ) [NeZero M] (m2 : ℝ) (z : Fin 4 → ZMod M) : ℝ := cov_C M 0 m2 0 z

lemma sma_Gk_split {Nc : ℕ} (hN : 2 ≤ Nc) {m2 T : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) (z : Fin 4 → ZMod M) : sma_Gk M m2 z = sma_g Nc M m2 T z + sma_W Nc M m2 T 0 z := by
  unfold sma_Gk; rw [sma_add hN hm hm1 hT, Matrix.add_apply]; simp [sma_C1]

lemma sma_Gk_eq {m2 : ℝ} (hm : 0 < m2) (z : Fin 4 → ZMod M) : sma_kg m2 (sma_Gk M m2) z = if z = 0 then 1 else 0 := by
  have hC := sma_C (M := M) hm
  have s : (cov_C M 0 m2)ᵀ = cov_C M 0 m2 := by simpa [IsHermitian] using hC.1.1
  have e : (cov_lam (cov_unit M) 1 m2 * cov_C M 0 m2) z 0 = if z = 0 then 1 else 0 := by
    rw [← hC.2, nonsing_inv_mul _ hC.1.det_pos.ne'.isUnit]; exact Matrix.one_apply
  have e2 : (cov_lam (cov_unit M) 1 m2 * cov_C M 0 m2) z 0 = (cov_lam (cov_unit M) 1 m2 *ᵥ sma_Gk M m2) z := by
    rw [Matrix.mul_apply, mulVec, dotProduct]
    exact sum_congr rfl fun w _ => by rw [sma_Gk, ← congrFun (congrFun s w) 0]; rfl
  rw [← e, e2, cov_lam, one_smul, add_mulVec, Pi.add_apply, cov_lap_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, sma_kg]

/-- Minimum principle. -/
lemma sma_Gk_nn {m2 : ℝ} (hm : 0 < m2) (z : Fin 4 → ZMod M) : 0 ≤ sma_Gk M m2 z := by
  obtain ⟨w, _, hw⟩ := exists_min_image univ (sma_Gk M m2) univ_nonempty
  refine le_trans ?_ (hw z (mem_univ z))
  have h := sma_Gk_eq hm w
  unfold sma_kg at h
  have a : ∑ i, (2 * sma_Gk M m2 w - sma_Gk M m2 (w + cov_unit M i) - sma_Gk M m2 (w - cov_unit M i)) ≤ 0 := sum_nonpos fun i _ => by
    linarith [hw (w + cov_unit M i) (mem_univ _), hw (w - cov_unit M i) (mem_univ _)]
  have b : (0:ℝ) ≤ if w = 0 then 1 else 0 := by split_ifs <;> norm_num
  by_contra hc
  nlinarith [not_le.1 hc]
end

theorem sma_Gk_ok : ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ (M : ℕ) [NeZero M] (m2 : ℝ), 2 ≤ M → 0 < m2 → m2 ≤ 1 → m2 * (M:ℝ) ^ 2 = 1 → sma_Pr m2 (sma_Gk M m2) K1 := by
  obtain ⟨C, C0, hC⟩ := sma_G_dec (cov_cut_f0 (N := 5) (by norm_num)) (le_refl 5) (cov_f0_zero 5) (K := 2) (by norm_num)
  set A : ℝ := 1 + 4 * C with hA
  have A1 : 1 ≤ A := by linarith
  refine ⟨1024 * A, by linarith, fun M _ m2 M2 hm hm1 hM => ?_⟩
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  set g := sma_g 5 M m2 (1 / 2) with hg
  have dec : ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ 2 → ∀ z, |cov_diffs (as.map (mom_pr M)) g z| ≤ C * ((max (1 / 2) (cov_len z : ℝ)) ^ (as.length + 2))⁻¹ :=
    hC M m2 (1 / 2) hm hm1 le_rfl (by linarith) hM
  have ne : ∀ z : Fin 4 → ZMod M, 1 ≤ cov_len z → sma_Gk M m2 z = g z := fun z hz => by
    rw [sma_Gk_split (Nc := 5) (T := 1 / 2) (by norm_num) hm hm1 (by norm_num) z, add_eq_left]
    by_contra h
    have := sma_W_rng (by norm_num) h
    rw [sub_zero] at this
    have : (1:ℝ) ≤ cov_len z := by exact_mod_cast hz
    linarith
  have Gn := sma_Gk_nn (M := M) hm
  have sg : ∀ z, 1 ≤ cov_len z → sma_Gk M m2 z ≤ 4 * C := fun z hz => by
    rw [ne z hz]
    refine (le_abs_self _).trans ((dec [] (by simp) (by simp) z).trans ?_)
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (max (1 / 2) (cov_len z : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 2
    calc _ ≤ C * ((1 / 2 : ℝ) ^ 2)⁻¹ := by simp only [List.length_nil, zero_add]; gcongr
      _ = _ := by norm_num; ring
  have z0 : ∀ z : Fin 4 → ZMod M, ¬ 1 ≤ cov_len z → z = 0 := fun z hz => by
    have h : cov_len z = 0 := by omega
    unfold cov_len at h
    rw [sum_eq_zero_iff] at h
    exact funext fun i => (ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (h i (mem_univ i)))
  have sup : ∀ z, sma_Gk M m2 z ≤ A := fun z => by
    by_cases hz : 1 ≤ cov_len z
    · exact (sg z hz).trans (by linarith)
    rw [z0 z hz]
    have nb : ∀ w : Fin 4 → ZMod M, sma_Gk M m2 w ≤ max (4 * C) (sma_Gk M m2 0) := fun w => by
      by_cases hw : 1 ≤ cov_len w
      · exact (sg w hw).trans (le_max_left _ _)
      · rw [z0 w hw]; exact le_max_right _ _
    have h := sma_Gk_eq (M := M) hm 0
    unfold sma_kg at h
    rw [ite_eq_left rfl] at h
    have u : ∀ i, 1 ≤ cov_len (0 + cov_unit M i) ∧ 1 ≤ cov_len (0 - cov_unit M i) := fun i => by
      have u0 : cov_unit M i ≠ 0 := fun e => by
        have q := congrFun e i
        have : Fact (1 < M) := ⟨M2⟩
        rw [cov_unit, Pi.single_eq_same, Pi.zero_apply] at q
        exact one_ne_zero q
      constructor <;> by_contra hc
      · exact u0 (by simpa using z0 _ hc)
      · exact u0 (by simpa using z0 _ hc)
    have b : ∑ i : Fin 4, (2 * sma_Gk M m2 0 - 4 * C - 4 * C) ≤ ∑ i, (2 * sma_Gk M m2 0 - sma_Gk M m2 (0 + cov_unit M i) - sma_Gk M m2 (0 - cov_unit M i)) := sum_le_sum fun i _ => by
      linarith [sg _ (u i).1, sg _ (u i).2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    push_cast at b
    have := mul_nonneg hm.le (Gn 0)
    linarith
  have big : ∀ k ≤ 2, ∀ z : Fin 4 → ZMod M, 3 ≤ cov_len z → C * ((max (1 / 2) (cov_len z : ℝ)) ^ (k + 2))⁻¹ ≤ 1024 * A / (1 + (cov_len z : ℝ)) ^ (k + 2) := fun k hk z hz => by
    have h3 : (3:ℝ) ≤ cov_len z := by exact_mod_cast hz
    rw [max_eq_right (by linarith), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (1 + (cov_len z : ℝ)) ^ (k + 2) ≤ 2 ^ (k + 2) * (cov_len z : ℝ) ^ (k + 2) := by rw [← mul_pow]; gcongr; linarith
    have h5 : (2:ℝ) ^ (k + 2) ≤ 16 := (pow_le_pow_right₀ one_le_two (by omega : k + 2 ≤ 4)).trans (by norm_num)
    calc _ ≤ C * (16 * (cov_len z : ℝ) ^ (k + 2)) := by gcongr; exact h4.trans (by gcongr)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have small : ∀ k ≤ 2, ∀ z : Fin 4 → ZMod M, ¬ 3 ≤ cov_len z → 4 * A ≤ 1024 * A / (1 + (cov_len z : ℝ)) ^ (k + 2) := fun k hk z hz => by
    have h3 : (cov_len z : ℝ) ≤ 2 := by exact_mod_cast (by omega : cov_len z ≤ 2)
    rw [le_div_iff₀ (by positivity)]
    have h4 : (1 + (cov_len z : ℝ)) ^ (k + 2) ≤ 256 := by
      calc _ ≤ (4:ℝ) ^ (k + 2) := by gcongr; linarith
        _ ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 256 := by norm_num
    nlinarith
  have st : ∀ b : Fin 4 → ZMod M, sma_St b → ∃ b' : Fin 4 → ℤ, cov_IsStep b' ∧ mom_pr M b' = b := fun b hb => by
    obtain ⟨i, rfl | rfl⟩ := hb
    · exact ⟨cov_unitZ i, ⟨i, Or.inl rfl⟩, crB_pr_unit i⟩
    · exact ⟨-cov_unitZ i, ⟨i, Or.inr rfl⟩, by rw [map_neg, crB_pr_unit]⟩
  have ln : ∀ b : Fin 4 → ZMod M, sma_St b → ∀ z, cov_len z ≤ cov_len (z + b) + 1 := fun b hb z => by exact_mod_cast (sma_St_len hb z).2
  refine ⟨by linarith, hm.le, sma_Gk_eq hm, Gn, fun z => ?_, fun b hb z => ?_, fun b b' hb hb' z => ?_⟩
  · by_cases hz : 3 ≤ cov_len z
    · rw [ne z (by omega)]
      exact (le_abs_self _).trans ((dec [] (by simp) (by simp) z).trans (big 0 (by norm_num) z hz))
    · exact ((sup z).trans (by linarith)).trans (small 0 (by norm_num) z hz)
  · by_cases hz : 3 ≤ cov_len z
    · obtain ⟨c, hc, rfl⟩ := st b hb
      rw [ne z (by omega), ne _ (by have := ln _ hb z; omega)]
      exact (dec [c] (by simpa using hc) (by simp) z).trans (big 1 (by norm_num) z hz)
    · refine le_trans ?_ (small 1 (by norm_num) z hz)
      rw [abs_le]; constructor <;> linarith [Gn z, sup z, Gn (z + b), sup (z + b)]
  · by_cases hz : 3 ≤ cov_len z
    · obtain ⟨c, hc, rfl⟩ := st b hb
      obtain ⟨c', hc', rfl⟩ := st b' hb'
      have l1 := ln _ hb z
      have l2 := ln _ hb' z
      have l3 := ln _ hb (z + mom_pr M c')
      rw [ne z (by omega), ne _ (by omega : 1 ≤ cov_len (z + mom_pr M c)), ne _ (by omega : 1 ≤ cov_len (z + mom_pr M c')), ne _ (by omega : 1 ≤ cov_len (z + mom_pr M c' + mom_pr M c))]
      exact (dec [c', c] (by simp [hc, hc']) (by simp) z).trans (big 2 le_rfl z hz)
    · refine le_trans ?_ (small 2 le_rfl z hz)
      rw [abs_le]; constructor <;> linarith [Gn z, sup z, Gn (z + b), sup (z + b), Gn (z + b'), sup (z + b'), Gn (z + b' + b), sup (z + b' + b)]
end Rg
