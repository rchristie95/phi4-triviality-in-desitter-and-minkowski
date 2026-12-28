import FixedCoupling.RgSmaC4
/-!
# P3, part 5: what is used at one spacing; sums with `Ω²`; the bound of `GG(g,g)` by `S` for slowly varying majorants (folding: `smb_cov`)
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

/-- What is used at one spacing: `C` the infrared constant, `M ≍ 1/a`, `2^k ≥` side. -/
structure sma_cAt (F : sm_Fam) (a t C : ℝ) (M k : ℕ) : Prop where
  O : smb_Ok F a t
  a1 : a ≤ 1
  ht : t ≤ 12 * F.zs a
  C0 : 0 ≤ C
  ir : ∀ x z : F.Site a, 3 * nrm (bxS_c x) ≤ F.L ^ F.N a → sma_cg F a 0 x z ≤ C / (mx (bxS_c (x - z)) : ℝ) ^ 2
  M1 : 1 ≤ a * M
  M2 : a * M ≤ 2
  hk : F.L ^ F.N a ≤ 2 ^ k * M
  sd : ∀ r : ℕ, a * r ≤ 8 → 2 * r < F.L ^ F.N a

lemma sma_cnr_tri (a0 : 0 < a) (x z : F.Site a) : F.nr a x ≤ F.nr a z + 4 * (a * sma_cd x z) := by
  refine smb_nr_cu a0 (x := z) (y := x) (r := sma_cd x z) ?_
  exact sma_cd_cu.2 (sma_cd_symm z x).le
lemma sma_cnr_ge (a0 : 0 < a) (z : F.Site a) : a * nrm (bxS_c z) ≤ F.nr a z := bxS_nr_ge a0 z
lemma sma_cnr_nn (z : F.Site a) : 0 ≤ F.nr a z := Real.sqrt_nonneg _

lemma sma_cOm_q (a0 : 0 < a) (z : F.Site a) : F.Om a z ≤ 2 * sma_cq a 0 z := by
  have h := sma_cnr_ge a0 z
  have e : sma_cq a (0 : F.Site a) z = 1 / (1 + (a * nrm (bxS_c z)) ^ 2) := by unfold sma_cq; rw [sma_cd_zero]
  rw [smb_Om_eq, e, mul_one_div]
  have := pow_le_pow_left₀ (by positivity) h 2
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

lemma sma_calg2 {X Z d : ℝ} (X0 : 0 ≤ X) (Z0 : 0 ≤ Z) (d0 : 0 ≤ d) (h : X ≤ Z + 4 * d) :
    (1 + X ^ 2) * ((2 / (1 + Z ^ 2)) ^ 2 * (1 / (1 + d ^ 2))) ≤ 192 * (1 / (1 + Z ^ 2)) ^ 2 + 64 * (1 / (1 + d ^ 2)) ^ 2 := by
  have h1 : 1 + X ^ 2 ≤ 32 * ((1 + Z ^ 2) + (1 + d ^ 2)) := by nlinarith [pow_le_pow_left₀ X0 h 2, sq_nonneg (Z - 4 * d)]
  set A := 1 + Z ^ 2 with hA
  set E := 1 + d ^ 2 with hE
  have A0 : 0 < A := by positivity
  have E0 : 0 < E := by positivity
  calc _ ≤ 32 * (A + E) * ((2 / A) ^ 2 * (1 / E)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 128 * (1 / A * (1 / E)) + 128 * (1 / A) ^ 2 := by field_simp; ring
    _ ≤ _ := by nlinarith [sq_nonneg (1 / A - 1 / E)]

namespace sma_cAt
variable {C : ℝ} {M k : ℕ} (H : sma_cAt F a t C M k)
include H

lemma sumq (x : F.Site a) : a ^ 4 * ∑ z, sma_cq a x z ^ 2 ≤ 1296 * (k + 1) := sma_cq_sum H.O.a0 H.M1 H.M2 H.hk x

lemma sumO : a ^ 4 * ∑ z, F.Om a z ^ 2 ≤ 5184 * (k + 1) := by
  have h := H.sumq 0
  calc _ ≤ a ^ 4 * ∑ z, 4 * sma_cq a (0 : F.Site a) z ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        have := pow_le_pow_left₀ (smb_Om_pos z).le (sma_cOm_q H.O.a0 z) 2
        linarith [this, mul_pow 2 (sma_cq a (0 : F.Site a) z) 2]
    _ = 4 * (a ^ 4 * ∑ z, sma_cq a (0 : F.Site a) z ^ 2) := by rw [← mul_sum]; ring
    _ ≤ _ := by linarith

lemma sumOq (x : F.Site a) : a ^ 4 * ∑ z, F.Om a z ^ 2 * sma_cq a x z ≤ 331776 * (k + 1) / (1 + F.nr a x ^ 2) := by
  have a0 := H.O.a0
  rw [le_div_iff₀ (by positivity)]
  have p : ∀ z : F.Site a, (1 + F.nr a x ^ 2) * (F.Om a z ^ 2 * sma_cq a x z) ≤ 192 * sma_cq a (0 : F.Site a) z ^ 2 + 64 * sma_cq a x z ^ 2 := fun z => by
    have h := sma_calg2 (sma_cnr_nn x) (sma_cnr_nn z) (by positivity : 0 ≤ a * (sma_cd x z : ℝ)) (sma_cnr_tri a0 x z)
    have q := sma_cOm_q a0 z
    rw [smb_Om_eq] at q ⊢
    have q2 : 1 / (1 + F.nr a z ^ 2) ≤ sma_cq a (0 : F.Site a) z := by
      have : 2 / (1 + F.nr a z ^ 2) = 2 * (1 / (1 + F.nr a z ^ 2)) := by ring
      linarith
    have q3 := pow_le_pow_left₀ (by positivity) q2 2
    exact h.trans (add_le_add (by linarith) le_rfl)
  have s := mul_le_mul_of_nonneg_left (sum_le_sum fun z (_ : z ∈ univ) => p z) (by positivity : 0 ≤ a ^ 4)
  have h1 := H.sumq 0
  have h2 := H.sumq x
  calc _ = a ^ 4 * ∑ z, (1 + F.nr a x ^ 2) * (F.Om a z ^ 2 * sma_cq a x z) := by rw [← mul_sum]; ring
    _ ≤ _ := s
    _ = 192 * (a ^ 4 * ∑ z, sma_cq a (0 : F.Site a) z ^ 2) + 64 * (a ^ 4 * ∑ z, sma_cq a x z ^ 2) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    _ ≤ _ := by linarith

/-- The radius of the cubes: `4 ≤ a r ≤ 8`. -/
lemma rad : ∃ r : ℕ, 4 ≤ a * r ∧ a * r ≤ 8 := ⟨4 * M, by push_cast; nlinarith [H.M1], by push_cast; nlinarith [H.M2]⟩

lemma S_nn (B : sm_Base F) : 0 ≤ F.S a t := by
  rw [smb_S_GG B H.O]; exact mul_nonneg (by linarith [H.O.r1]) (sma_cGG_nn B H.O _ _)

/-- **Slowly varying majorants.** -/
theorem slow (B : sm_Base F) {g s : F.Site a → ℝ} {κ b : ℝ} (κ0 : 0 ≤ κ) (b0 : 0 ≤ b) (s0 : ∀ z, 0 ≤ s z) (x : F.Site a) {r : ℕ} (h4 : 4 ≤ a * r) (h8 : a * r ≤ 8)
    (hs : ∀ y z : F.Site a, sma_cd z y ≤ r → s y ≤ κ * s z) (hg : ∀ y, |g y| ≤ s y + if sma_cd x y ≤ r then b else 0) :
    F.GG a t g g ≤ 1024 * (2049 / 2) ^ 6 * F.S a t * (κ * (a ^ 4 * ∑ z, s z) + b) ^ 2 := by
  classical
  have a0 := H.O.a0
  have r0 : (0 : ℝ) < r + 1 := by positivity
  set p : F.Site a → ℝ := fun z => κ * s z / (r + 1) ^ 4 + if x = z then b else 0 with hp
  have p1 : ∀ z, 0 ≤ κ * s z / ((r : ℝ) + 1) ^ 4 := fun z => div_nonneg (mul_nonneg κ0 (s0 z)) (by positivity)
  have p2 : ∀ z, 0 ≤ if x = z then b else 0 := fun z => by split_ifs; exacts [b0, le_rfl]
  have p0 : ∀ z, 0 ≤ p z := fun z => add_nonneg (p1 z) (p2 z)
  have cov : ∀ y, |g y| ≤ ∑ z, p z * if y ∈ smb_cu z r then 1 else 0 := fun y => by
    refine (hg y).trans ?_
    simp only [hp, add_mul, sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : ∑ z ∈ smb_cu y r, s y / ((r : ℝ) + 1) ^ 4 ≤ ∑ z, κ * s z / ((r : ℝ) + 1) ^ 4 * if y ∈ smb_cu z r then 1 else 0 := by
        refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (smb_cu y r)) fun z _ _ => mul_nonneg (p1 z) (by split_ifs <;> norm_num))
        have hz' := smb_cu_symm.1 hz
        rw [ite_eq_left hz', mul_one]
        exact div_le_div_of_nonneg_right (hs y z (sma_cd_cu.1 hz')) (by positivity)
      refine le_trans ?_ h1
      rw [sum_const, nsmul_eq_mul]
      have := smb_cu_card_ge y (H.sd r h8)
      calc s y = (r + 1 : ℝ) ^ 4 * (s y / (r + 1) ^ 4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right this (div_nonneg (s0 y) (by positivity))
    · rw [sum_eq_single x (fun z _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul]) (fun h => absurd (mem_univ x) h), ite_eq_left rfl]
      by_cases h : sma_cd x y ≤ r
      · rw [ite_eq_left h, ite_eq_left (sma_cd_cu.2 h), mul_one]
      · rw [ite_eq_right h, ite_eq_right fun q => h (sma_cd_cu.1 q), mul_zero]
  have sp : ∑ z, p z ≤ κ * (a ^ 4 * ∑ z, s z) + b := by
    simp only [hp, sum_add_distrib]
    refine add_le_add ?_ (by simp)
    have S0 : 0 ≤ ∑ z, s z := sum_nonneg fun z _ => s0 z
    calc _ = κ * (1 / ((r : ℝ) + 1) ^ 4 * ∑ z, s z) := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ S0) κ0
        rw [div_le_iff₀ (by positivity), ← mul_pow]
        exact one_le_pow₀ (by nlinarith)
  have key := smb_cov B H.O p0 cov
  have Q := smb_Q_le_S B H.O h8
  have sp0 : 0 ≤ ∑ z, p z := sum_nonneg fun z _ => p0 z
  have S0 := H.S_nn B
  calc _ ≤ 256 * a ^ 8 * (∑ z, p z) ^ 2 * smb_Q F a t r := key
    _ = 256 * (∑ z, p z) ^ 2 * (a ^ 8 * smb_Q F a t r) := by ring
    _ ≤ 256 * (∑ z, p z) ^ 2 * (4 * (2049 / 2) ^ 6 * F.S a t) := mul_le_mul_of_nonneg_left Q (by positivity)
    _ = 1024 * (2049 / 2) ^ 6 * F.S a t * (∑ z, p z) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp0 sp 2) (by positivity)

/-- `Ω²`, `Ω² q` vary slowly. -/
lemma Oslow {y z : F.Site a} {r : ℕ} (h8 : a * r ≤ 8) (h : sma_cd z y ≤ r) : F.Om a y ^ 2 ≤ 2049 ^ 2 * F.Om a z ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow H.O.a0 h8 (sma_cd_cu.2 (by rw [sma_cd_symm]; exact h))) 2
lemma Oqslow (x : F.Site a) {y z : F.Site a} {r : ℕ} (h8 : a * r ≤ 8) (h : sma_cd z y ≤ r) :
    F.Om a y ^ 2 * sma_cq a x y ≤ 2049 ^ 2 * 129 * (F.Om a z ^ 2 * sma_cq a x z) := by
  calc _ ≤ (2049 ^ 2 * F.Om a z ^ 2) * (129 * sma_cq a x z) := mul_le_mul (H.Oslow h8 h) (sma_cq_slow H.O.a0 x h8 h) (sma_cq_pos _ _).le (by positivity)
    _ = _ := by ring
end sma_cAt
end Rg
