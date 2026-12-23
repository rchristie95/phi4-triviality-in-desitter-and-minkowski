import DSTriviality.FlatResp
import DSTriviality.SphereGood

/-!
# Test functions on flat space

A continuous function `f` of compact support on `ℝ⁴` is written as `Ω³ h` with `h` bounded, uniformly in the spacing `a = 1/L`.  `Facts` lists the cited
facts (C1) to (C6) on the two-point function `G₀` of a critical flat model.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Om Om_pos)

/-- The cited facts (C1) to (C6) on the two-point function `G₀` of the flat model at the coupling `J`. -/
structure Facts (C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ) (J : ℝ≥0) (G₀ : Z4 → ℝ) : Prop where
  /-- (C1), the infrared bound -/
  C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2
  C1' : J * G₀ 0 ≤ C₁
  /-- (C2) -/
  C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v
  /-- (C3), Messager and Miracle-Solé -/
  C3 : Mono4 G₀
  /-- (C4), the sliding-scale infrared bound -/
  C4 : Slide G₀ c₄
  /-- (C5), (C6), and the lower bound in (C1) -/
  crit : Crit G₀ J P c₀ c₅ c₆

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {J : ℝ≥0} {G₀ : Z4 → ℝ}

lemma Facts.pos (h : Facts C₁ c₂ c₄ P c₀ c₅ c₆ J G₀) (c0 : 0 < c₂) (v : Z4) : 0 < G₀ v := by
  have J0 : (0 : ℝ) ≤ J := J.2
  by_cases z : v = 0
  · subst z; exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.crit.C10) J0
  · have : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos z
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (h.C2 v z)) J0

lemma Facts.J_pos (h : Facts C₁ c₂ c₄ P c₀ c₅ c₆ J G₀) : 0 < J := pos_iff_ne_zero.2 fun e => by
  have := h.crit.C10
  rw [e] at this
  norm_num at this

/-- The point `x/L`. -/
noncomputable def pt (L : ℕ) (x : Z4) : Fin 4 → ℝ := fun i => x i / L

/-- The function `f(x/L)/Ω(x)³`, with the spacing `1/L`. -/
noncomputable def lift (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (x : Z4) : ℝ := f (pt L x) / Om (1 / L) x ^ 3

/-- It is bounded, uniformly in `L`. -/
lemma lift_le {f : (Fin 4 → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℕ) (x : Z4), |lift L f x| ≤ B := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * ((1 + 4 * R ^ 2) / 2) ^ 3, by positivity, fun L x => ?_⟩
  have O := Om_pos (1 / (L : ℝ)) x
  unfold lift
  by_cases z : f (pt L x) = 0
  · rw [z, zero_div, abs_zero]; positivity
  have b := hR _ (subset_tsupport f z)
  have R0 : 0 ≤ R := (norm_nonneg _).trans b
  have s : (1 / (L : ℝ)) ^ 2 * ∑ l, (x l : ℝ) ^ 2 ≤ 4 * R ^ 2 := by
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (R ^ 2) fun l _ => ?_).trans_eq (by simp)
    have k := (norm_le_pi_norm (pt L x) l).trans b
    rw [Real.norm_eq_abs] at k
    have e : (1 / (L : ℝ)) ^ 2 * (x l : ℝ) ^ 2 = (pt L x l) ^ 2 := by unfold pt; ring
    rw [e]
    exact sq_le_sq' (abs_le.1 k).1 (abs_le.1 k).2
  have o : 1 / Om (1 / (L : ℝ)) x ≤ (1 + 4 * R ^ 2) / 2 := by
    unfold Om
    rw [one_div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  rw [abs_div, abs_of_pos (pow_pos O 3), div_eq_mul_one_div, ← one_div_pow]
  exact mul_le_mul (hM _) (pow_le_pow_left₀ (by positivity) o 3) (by positivity) M0

/-- `x ↦ f(x/L)` vanishes outside a finite set. -/
lemma pt_fin {f : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport f) {L : ℕ} (hL : 1 ≤ L) : ∃ s : Finset Z4, ∀ x ∉ s, f (pt L x) = 0 := by
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨zb ⌈R * L⌉₊, fun x hx => by_contra fun z => hx (mem_zb.2 (nrm_le.2 fun i => ?_))⟩
  have k := (norm_le_pi_norm (pt L x) i).trans (hR _ (subset_tsupport f z))
  rw [Real.norm_eq_abs, pt, abs_div, Nat.abs_cast, div_le_iff₀ L0] at k
  have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e] at k
  exact_mod_cast k.trans (Nat.le_ceil _)

/-- The indicator function of the box `Λ_L`, divided by `Ω³`. -/
noncomputable def box (L : ℕ) (x : Z4) : ℝ := if x ∈ zb L then 1 / Om (1 / L) x ^ 3 else 0

lemma box_nonneg (L : ℕ) (x : Z4) : 0 ≤ box L x := by unfold box; have := Om_pos (1 / (L : ℝ)) x; split_ifs <;> positivity

lemma box_le {L : ℕ} (hL : 1 ≤ L) (x : Z4) : box L x ≤ 20 := by
  unfold box
  split_ifs with h
  · have L0 : (0 : ℝ) < L := by exact_mod_cast hL
    have k : 1 / (L : ℝ) * nrm x ≤ 1 := by rw [one_div_mul_eq_div, div_le_one L0]; exact_mod_cast mem_zb.1 h
    have k2 : (1 / (L : ℝ) * nrm x) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) k
    have o := Om_ge (1 / (L : ℝ)) x (r := 4) (by linarith)
    have o3 := pow_le_pow_left₀ (by norm_num) o 3
    rw [div_le_iff₀ (pow_pos (Om_pos _ _) 3)]
    have : (1 : ℝ) / 20 ≤ (2 / (1 + 4)) ^ 3 := by norm_num
    linarith
  · norm_num

lemma box_ge {L : ℕ} (hL : 1 ≤ L) (x : Z4) (h : ∀ i, |1 / (L : ℝ) * x i - (0 : Fin 4 → ℝ) i| ≤ 1) : 1 / 8 ≤ box L x := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have m : x ∈ zb L := mem_zb.2 (nrm_le.2 fun i => by
    have k := h i
    rw [Pi.zero_apply, sub_zero, one_div_mul_eq_div, abs_div, Nat.abs_cast, div_le_one L0] at k
    have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e] at k; exact_mod_cast k)
  unfold box
  rw [ite_eq_left m]
  have O := Om_pos (1 / (L : ℝ)) x
  exact one_div_le_one_div_of_le (pow_pos O 3) ((pow_le_pow_left₀ O.le (Om_two _ x) 3).trans_eq (by norm_num))

end DSTriviality.Flat
