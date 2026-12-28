import FixedCoupling.RgCrB4
import FixedCoupling.RgLsB13

/-!
# Package P1, part 2: the covariance above the cut `T`, with differences and decay

`sma_G_dec` : `|D^β C₁(z)| ≤ C max(T,|z|)^{-2-|β|}` on the torus of side `M` with `m² M² = 1`, `1/2 ≤ T ≤ M`. For `|z| > 4T` the cut may be moved to `|z|/4`, since the pieces between have finite range.
-/
open Finset MeasureTheory Filter Topology Matrix Polynomial
namespace Rg
variable {Nh : ℕ} {h f : ℝ → ℝ}

lemma sma_diffs_add {G : Type*} [Add G] (g g' : G → ℝ) (as : List G) (z : G) : cov_diffs as (fun z => g z + g' z) z = cov_diffs as g z + cov_diffs as g' z := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih => rw [cov_diffs, cov_diff, ih, ih, cov_diffs, cov_diff, cov_diffs, cov_diff]; ring

lemma sma_len_le {M : ℕ} [NeZero M] (z : Fin 4 → ZMod M) : (cov_len z : ℝ) ≤ 2 * M := by
  have : cov_len z ≤ 4 * (M / 2) := by
    unfold cov_len
    refine (sum_le_sum fun i _ => ZMod.natAbs_valMinAbs_le (z i)).trans ?_
    simp
  have h2 : cov_len z ≤ 2 * M := by omega
  exact_mod_cast h2

lemma sma_G_split (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {M : ℕ} [NeZero M] {m2 T T' : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) (hT' : T ≤ T') (z : Fin 4 → ZMod M) :
    crB_G h f M m2 T z = crB_G h f M m2 T' z + cov_Gam h f (cov_unit M) 0 m2 T T' z := by
  have a := crB_G_eq H hN h0 hm hm1 hT 0 z
  have b := crB_G_eq H hN h0 hm hm1 (hT.trans hT') 0 z
  rw [st_Gam_add H _ 0 m2 le_rfl hT hT'] at b
  rw [sub_zero] at a b
  linarith

theorem sma_G_dec (H : cov_Cut Nh h f) (hN : 5 ≤ Nh) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 8 ≤ 2 * Nh) : ∃ C, 0 ≤ C ∧
    ∀ (M : ℕ) [NeZero M] (m2 T : ℝ), 0 < m2 → m2 ≤ 1 → 1/2 ≤ T → T ≤ M → m2 * (M:ℝ) ^ 2 = 1 → ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K → ∀ z,
      |cov_diffs (as.map (mom_pr M)) (crB_G h f M m2 T) z| ≤ C * ((max T (cov_len z : ℝ)) ^ (as.length + 2))⁻¹ := by
  obtain ⟨C0, a0, hC0⟩ := lsB_rem H hN h0
  obtain ⟨C1, a1, hC1⟩ := crB_G_diffs H (by omega) h0 hK
  set B := 2 * C0 + C1 with hB
  have B0 : 0 ≤ B := by positivity
  have base : ∀ (M : ℕ) [NeZero M] (m2 T : ℝ), 0 < m2 → m2 ≤ 1 → 1/2 ≤ T → T ≤ M → m2 * (M:ℝ) ^ 2 = 1 → ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K → ∀ z,
      |cov_diffs (as.map (mom_pr M)) (crB_G h f M m2 T) z| ≤ B * (T ^ (as.length + 2))⁻¹ := by
    intro M _ m2 T hm hm1 hT hTM hM as has hl z
    have T0 : 0 < T := by linarith
    have M0 : (0:ℝ) < M := T0.trans_le hTM
    rcases Nat.eq_zero_or_pos as.length with e | e
    · have e' := List.length_eq_zero_iff.1 e
      subst e'
      have b := crB_G_eq H (by omega) h0 hm hm1 T0.le 0 z
      have c := hC0 M 0 m2 T (by norm_num) hm hm1 hT 0 z
      have d : cov_C M 0 m2 = (cov_lam (cov_unit M) 1 m2)⁻¹ := by
        rw [cov_C, cov_lam, one_smul, add_zero, one_smul]
      rw [d, b, add_sub_cancel_left, sub_zero] at c
      simp only [List.map_nil, cov_diffs, List.length_nil, zero_add]
      refine c.trans ?_
      have f1 : ((M:ℝ) ^ 4 * m2)⁻¹ ≤ (T ^ 2)⁻¹ := by
        have : (M:ℝ) ^ 4 * m2 = M ^ 2 := by linear_combination (M:ℝ) ^ 2 * hM
        rw [this]; gcongr
      have f2 : 0 ≤ (T ^ 2)⁻¹ := by positivity
      calc _ ≤ C0 * ((T ^ 2)⁻¹ + (T ^ 2)⁻¹) := by gcongr
        _ ≤ _ := by rw [hB]; nlinarith [mul_nonneg a1 f2]
    · refine (hC1 _ e hl M m2 T hm hm1 hT hTM as has rfl z).trans ?_
      gcongr; rw [hB]; linarith
  set D : ℝ := 4 * K + 4 with hD
  have D4 : 4 ≤ D := by rw [hD]; have : (0:ℝ) ≤ K := Nat.cast_nonneg K; linarith
  refine ⟨B * D ^ (K + 2), by positivity, fun M _ m2 T hm hm1 hT hTM hM as has hl z => ?_⟩
  have T0 : 0 < T := by linarith
  have hl' : (as.length : ℝ) ≤ K := by exact_mod_cast hl
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have fin : ∀ T' : ℝ, 0 < T' → max T (cov_len z : ℝ) ≤ D * T' → B * (T' ^ (as.length + 2))⁻¹ ≤ B * D ^ (K + 2) * ((max T (cov_len z : ℝ)) ^ (as.length + 2))⁻¹ := by
    intro T' h1 h2
    have m0 : 0 < max T (cov_len z : ℝ) := lt_max_of_lt_left T0
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ B0
    calc (T' ^ (as.length + 2))⁻¹ = D ^ (as.length + 2) * ((D * T') ^ (as.length + 2))⁻¹ := by rw [mul_pow, mul_inv]; field_simp
      _ ≤ D ^ (K + 2) * ((max T (cov_len z : ℝ)) ^ (as.length + 2))⁻¹ := by
        have : (1:ℝ) ≤ D := by linarith
        gcongr
  by_cases hc : (cov_len z : ℝ) ≤ D * T
  · refine (base M m2 T hm hm1 hT hTM hM as has hl z).trans (fin T T0 (max_le (by nlinarith) hc))
  · push Not at hc
    set l : ℝ := (cov_len z : ℝ) with hl2
    have l1 : 4 * T ≤ l := by nlinarith
    have l2 : 2 * K ≤ l := by rw [hD] at hc; nlinarith
    have l3 := sma_len_le z
    have e : crB_G h f M m2 T = fun z => crB_G h f M m2 (l / 4) z + cov_Gam h f (cov_unit M) 0 m2 T (l / 4) z :=
      funext fun z => sma_G_split H (by omega) h0 hm hm1 T0.le (by linarith) z
    have l5 : l ≤ D * (l / 4) := by nlinarith [mul_nonneg (sub_nonneg.2 D4) (T0.le.trans (by linarith : T ≤ l))]
    rw [e, sma_diffs_add, mom_diffs_range (fun z hz => cov_Gam_range cov_len_ok 0 m2 T0.le z hz) as has z (by rw [← hl2]; linarith), add_zero]
    refine (base M m2 (l / 4) hm hm1 (by linarith) (by rw [← hl2] at l3; linarith) hM as has hl z).trans (fin (l / 4) (by linarith) (max_le (by linarith) l5))
end Rg
