import FixedCoupling.RgSmcA2
import FixedCoupling.RgCrB3
import FixedCoupling.RgLsB13

/-!
# Prop. S, part 3: the propagator `C = (-Δ+n⁻²)⁻¹` on the torus of side `n`

`smc_Cmul` : `C⁻¹` acts as `n⁻² - Δ`; `smc_cmp` : comparison principle; `smc_C_nn`; `smc_C_le` : `C(x,y) ≤ K/(1+|y-x|)²`; `smc_C_grad` : a difference costs a factor `1/(1+|y-x|)`.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n]

/-- `C`, with `m² = n⁻²`. -/
noncomputable def smc_C (n : ℕ) [NeZero n] : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ := cov_C n 0 (((n : ℝ) ^ 2)⁻¹)
/-- `(n⁻² - Δ) w`. -/
noncomputable def smc_H (w : norm_Site 4 n → ℝ) (x : norm_Site 4 n) : ℝ := ((n : ℝ) ^ 2)⁻¹ * w x + ∑ i, (2 * w x - w (x + Pi.single i 1) - w (x - Pi.single i 1))

lemma smc_m0 : 0 < ((n : ℝ) ^ 2)⁻¹ := by have := NeZero.pos n; positivity
lemma smc_m1 : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))

lemma smc_C_lam : smc_C n = (cov_lam (cov_unit n) 1 (((n : ℝ) ^ 2)⁻¹))⁻¹ := by
  unfold smc_C cov_C cov_lam
  rw [add_zero, one_smul, one_smul]
lemma smc_lam_pd : (cov_lam (cov_unit n) 1 (((n : ℝ) ^ 2)⁻¹)).PosDef := cov_lam_pos _ one_pos smc_m0
lemma smc_C_pd : (smc_C n).PosDef := by rw [smc_C_lam]; exact smc_lam_pd.inv
lemma smc_C_det : IsUnit (smc_C n).det := (Matrix.isUnit_iff_isUnit_det _).1 smc_C_pd.isUnit
lemma smc_C_inv : (smc_C n)⁻¹ = cov_lam (cov_unit n) 1 (((n : ℝ) ^ 2)⁻¹) := by
  rw [smc_C_lam, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 smc_lam_pd.isUnit)]
lemma smc_Cmul (w : norm_Site 4 n → ℝ) : (smc_C n)⁻¹ *ᵥ w = smc_H w := by
  funext x
  rw [smc_C_inv, cov_lam, one_smul, Matrix.add_mulVec, Pi.add_apply, cov_lap_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_comm]
  rfl
lemma smc_CH (w : norm_Site 4 n → ℝ) : smc_C n *ᵥ smc_H w = w := by
  rw [← smc_Cmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ smc_C_det, Matrix.one_mulVec]
lemma smc_HC (w : norm_Site 4 n → ℝ) : smc_H (smc_C n *ᵥ w) = w := by
  rw [← smc_Cmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ smc_C_det, Matrix.one_mulVec]
lemma smc_C_symm (x y : norm_Site 4 n) : smc_C n x y = smc_C n y x := by
  have := smc_C_pd (n := n) |>.1
  have h := congrFun (congrFun this y) x
  simpa [Matrix.conjTranspose_apply] using h

/-- Comparison. -/
theorem smc_cmp {w w' : norm_Site 4 n → ℝ} (h : ∀ x, smc_H w x ≤ smc_H w' x) (x : norm_Site 4 n) : w x ≤ w' x := by
  obtain ⟨z, -, hz⟩ := exists_max_image univ (fun x => w x - w' x) univ_nonempty
  have k := h z
  unfold smc_H at k
  have s : ∑ i, (2 * w' z - w' (z + Pi.single i 1) - w' (z - Pi.single i 1)) ≤ ∑ i, (2 * w z - w (z + Pi.single i 1) - w (z - Pi.single i 1)) :=
    sum_le_sum fun i _ => by have h1 := hz (z + Pi.single i 1) (mem_univ _); have h2 := hz (z - Pi.single i 1) (mem_univ _); linarith
  have m := smc_m0 (n := n)
  have : ((n : ℝ) ^ 2)⁻¹ * (w z - w' z) ≤ 0 := by rw [mul_sub]; linarith
  have h0 : w z - w' z ≤ 0 := by by_contra hc; exact absurd (mul_pos m (not_le.1 hc)) (not_lt.2 this)
  have := hz x (mem_univ _)
  linarith
lemma smc_H_zero (x : norm_Site 4 n) : smc_H (fun _ : norm_Site 4 n => (0 : ℝ)) x = 0 := by simp [smc_H]
theorem smc_C_nn (x y : norm_Site 4 n) : 0 ≤ smc_C n x y := by
  classical
  have h := smc_cmp (w := fun _ => 0) (w' := smc_C n *ᵥ Pi.single y 1) (fun z => by
    rw [smc_HC, smc_H_zero, Pi.single_apply]; split_ifs <;> norm_num) x
  simpa using h

lemma smc_cut5 : cov_Cut 5 (cov_spl (1 / (2 * (5 : ℕ))) (5 - 1)) (cov_f0 5) := cov_cut_f0 (by norm_num)
lemma smc_f05 : cov_f0 5 0 ≠ 0 := by simp [cov_f0]

lemma smc_len_le (x : norm_Site 4 n) : (cov_len x : ℝ) ≤ 2 * n := by
  have : cov_len x ≤ 4 * (n / 2) := by
    unfold cov_len; exact (sum_le_card_nsmul univ _ (n / 2) fun i _ => ZMod.natAbs_valMinAbs_le _).trans (by simp)
  have : cov_len x ≤ 2 * n := by omega
  exact_mod_cast this

theorem smc_C_le : ∃ K, 0 < K ∧ ∀ (n : ℕ) [NeZero n] (x y : norm_Site 4 n), smc_C n x y ≤ K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := by
  obtain ⟨C, C0, h⟩ := lsB_rem smc_cut5 (le_refl 5) smc_f05
  have far : ∀ (n : ℕ) [NeZero n] (x y : norm_Site 4 n), 1 ≤ cov_len (y - x) → smc_C n x y ≤ 25 * C * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := fun n _ x y hl => by
    have l1 : (1 : ℝ) ≤ cov_len (y - x) := by exact_mod_cast hl
    have k := h n 0 (((n : ℝ) ^ 2)⁻¹) (cov_len (y - x)) (by norm_num) smc_m0 smc_m1 (by linarith) x y
    rw [cov_Gam_range cov_len_ok _ _ le_rfl _ le_rfl, sub_zero] at k
    refine (le_abs_self _).trans (k.trans ?_)
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hn := smc_len_le (y - x)
    set l : ℝ := ((cov_len (y - x) : ℕ) : ℝ)
    have e : (n : ℝ) ^ 4 * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ 2 := by field_simp
    rw [e]
    have a1 : (l ^ 2)⁻¹ ≤ 4 * ((1 + l) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; nlinarith
    have a2 : ((n : ℝ) ^ 2)⁻¹ ≤ 16 * ((1 + l) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      have : 1 + l ≤ 4 * n := by linarith
      have := pow_le_pow_left₀ (by positivity) this 2
      linarith
    have p : 0 ≤ ((1 + l) ^ 2)⁻¹ := by positivity
    calc _ ≤ C * (4 * ((1 + l) ^ 2)⁻¹ + 16 * ((1 + l) ^ 2)⁻¹) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg C0 p]
  refine ⟨25 * C + 1, by positivity, fun n _ x y => ?_⟩
  by_cases hl : 1 ≤ cov_len (y - x)
  · refine (far n x y hl).trans ?_
    gcongr; linarith
  have l0 : cov_len (y - x) = 0 := by omega
  have yx : y = x := by
    unfold cov_len at l0
    rw [sum_eq_zero_iff] at l0
    funext i
    have := l0 i (mem_univ i)
    rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at this
    exact sub_eq_zero.1 this
  subst yx
  rw [l0]
  simp only [Nat.cast_zero, add_zero, one_pow, inv_one, mul_one]
  have H := congrFun (smc_HC (n := n) (Pi.single y 1)) y
  rw [Pi.single_eq_same] at H
  unfold smc_H at H
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at H
  have cn := smc_C_nn (n := n) y y
  have nb : ∀ z : norm_Site 4 n, z ≠ y → smc_C n z y ≤ 25 * C := fun z hz => by
    have hl : 1 ≤ cov_len (y - z) := by
      by_contra hc
      refine hz (funext fun i => ?_)
      have l0 : cov_len (y - z) = 0 := by omega
      unfold cov_len at l0
      rw [sum_eq_zero_iff] at l0
      have := l0 i (mem_univ i)
      rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at this
      exact (sub_eq_zero.1 this).symm
    refine (far n z y hl).trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_))
    exact one_le_pow₀ (by have : (0 : ℝ) ≤ cov_len (y - z) := Nat.cast_nonneg _; linarith)
  by_contra hc
  have hc := not_le.1 hc
  by_cases n1 : n = 1
  · subst n1
    have e : ∀ z : norm_Site 4 1, z = y := fun z => Subsingleton.elim _ _
    have s : ∑ i : Fin 4, (2 * smc_C 1 y y - smc_C 1 (y + Pi.single i 1) y - smc_C 1 (y - Pi.single i 1) y) = 0 := sum_eq_zero fun i _ => by
      rw [e (y + Pi.single i 1), e (y - Pi.single i 1)]; ring
    rw [s] at H
    norm_num at H
    rw [H] at hc
    linarith
  · have hn : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    have e1 : ∀ i : Fin 4, y + Pi.single i 1 ≠ y := fun i h => by
      have := congrFun (add_eq_left.1 h) i
      simp at this
    have e2 : ∀ i : Fin 4, y - Pi.single i 1 ≠ y := fun i h => by
      have := congrFun (sub_eq_self.1 h) i
      simp at this
    have s : ∑ i : Fin 4, (2 : ℝ) * 1 ≤ ∑ i : Fin 4, (2 * smc_C n y y - smc_C n (y + Pi.single i 1) y - smc_C n (y - Pi.single i 1) y) := sum_le_sum fun i _ => by
      have := nb _ (e1 i); have := nb _ (e2 i); linarith
    replace s := le_trans (show (8 : ℝ) ≤ ∑ i : Fin 4, (2 : ℝ) * 1 by simp; norm_num) s
    have := mul_nonneg (smc_m0 (n := n)).le cn
    linarith

theorem smc_C_grad : ∃ K, 0 < K ∧ ∀ (n : ℕ) [NeZero n] (x y : norm_Site 4 n) (i : Fin 4) (σ : Bool), 2 ≤ cov_len (y - x) →
    |smc_C n x (y + Pi.single i (if σ then 1 else -1)) - smc_C n x y| ≤ K * ((cov_len (y - x) : ℝ) ^ 3)⁻¹ := by
  obtain ⟨C, C0, h⟩ := crB_G_diff smc_cut5 (by norm_num) smc_f05 (k := 1) le_rfl (by norm_num)
  refine ⟨8 * C + 1, by positivity, fun n _ x y i σ hl => ?_⟩
  set l := cov_len (y - x) with hld
  have l2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  set e : norm_Site 4 n := Pi.single i (if σ then 1 else -1) with he
  set v : Fin 4 → ℤ := if σ then cov_unitZ i else -cov_unitZ i with hv
  have ev : mom_pr n v = e := by
    rw [hv, he]; funext j
    cases σ <;> by_cases hj : j = i <;> simp [mom_pr, cov_unitZ, hj, Pi.single_apply]
  have sv : cov_IsStep v := ⟨i, by rw [hv]; cases σ <;> simp⟩
  have T1 : (1 / 2 : ℝ) ≤ (l : ℝ) / 2 := by linarith
  have T2 : (l : ℝ) / 2 ≤ n := by have := smc_len_le (y - x); rw [← hld] at this; linarith
  have k := h n (((n : ℝ) ^ 2)⁻¹) (l / 2) smc_m0 smc_m1 T1 T2 [v] (by simpa using sv) rfl (y - x)
  simp only [List.map_cons, List.map_nil, ev, cov_diffs, cov_diff] at k
  have G : ∀ z : norm_Site 4 n, (l : ℝ) / 2 ≤ cov_len (z - x) → smc_C n x z = crB_G (cov_spl (1 / (2 * (5 : ℕ))) (5 - 1)) (cov_f0 5) n (((n : ℝ) ^ 2)⁻¹) (l / 2) (z - x) := fun z hz => by
    rw [smc_C_lam, crB_G_eq (T := (l : ℝ) / 2) smc_cut5 (by norm_num) smc_f05 smc_m0 smc_m1 (by positivity) x z, cov_Gam_range (T2 := (l : ℝ) / 2) cov_len_ok _ _ le_rfl _ hz, zero_add]
  have el : cov_len e ≤ 1 := by
    have := cov_len_ok (n := n)
    rw [he]; cases σ
    · have h2 := this.step i; rw [← this.neg] at h2
      convert h2 using 2; simp [cov_unit, Pi.single_neg]
    · simpa [cov_unit] using this.step i
  have hz : (l : ℝ) / 2 ≤ cov_len (y + e - x) := by
    have h1 := cov_len_ok.add (y + e - x) (-e)
    rw [show y + e - x + -e = y - x by abel, cov_len_ok.neg, ← hld] at h1
    have : (l : ℝ) ≤ cov_len (y + e - x) + 1 := by exact_mod_cast h1.trans (by omega)
    linarith
  rw [G _ hz, G y (by rw [← hld]; linarith), show y + e - x = y - x + e by abel]
  refine k.trans ?_
  rw [div_pow, show 1 + 2 = 3 from rfl, inv_div]
  have : 0 < ((l : ℝ) ^ 3)⁻¹ := by positivity
  rw [div_eq_mul_inv]; nlinarith
end
end Rg
