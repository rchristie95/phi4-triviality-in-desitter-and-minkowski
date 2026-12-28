import FixedCoupling.RgCrI4
import FixedCoupling.RgCrI5
import DSTriviality.LyLaw
/-!
# The infrared bound on the torus

`crI_ir`: the statement `crit_ir`. `crI_ir_all`: the same for every side `M ≥ 2`, even or odd, and every momentum, with no condition on `k`.
-/
open Finset MeasureTheory Filter Topology
open DSTriviality.Spin
namespace Rg
set_option linter.unusedSectionVars false

section
variable {M : ℕ} [NeZero M]

/-- One step in direction `μ` changes the phase by `2π k_μ/M`, up to a multiple of `2π`. -/
lemma crI_ph (k : Fin 4 → ℤ) (x : norm_Site 4 M) (μ : Fin 4) :
    ∃ n : ℤ, crit_ph k (x + Pi.single μ 1) = crit_ph k x + 2 * Real.pi * k μ / M + n * (2 * Real.pi) := by
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have d : ∑ i, (k i : ℝ) * (((x + Pi.single μ 1 : norm_Site 4 M) i).val : ℝ) - ∑ i, (k i : ℝ) * ((x i).val : ℝ) = k μ * (((x μ + 1).val : ℝ) - ((x μ).val : ℝ)) := by
    rw [← sum_sub_distrib, sum_eq_single μ]
    · rw [Pi.add_apply, Pi.single_eq_same]; ring
    · intro i _ hi; rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, sub_self]
    · simp
  have h := ZMod.val_lt (x μ)
  by_cases c : (x μ).val + 1 < M
  · refine ⟨0, ?_⟩
    rw [crI_v2, ite_eq_left c] at d
    unfold crit_ph
    rw [sub_eq_iff_eq_add.1 d]; push_cast; ring
  · refine ⟨-k μ, ?_⟩
    rw [crI_v2, ite_eq_right c] at d
    have e : ((x μ).val : ℝ) = M - 1 := by
      have : ((x μ).val : ℝ) + 1 = M := by exact_mod_cast (by omega : (x μ).val + 1 = M)
      linarith
    unfold crit_ph
    rw [sub_eq_iff_eq_add.1 d, e]; push_cast; field_simp; ring

/-- `cos` and `sin` of the phase are eigenfunctions of the second difference. -/
lemma crI_eig (k : Fin 4 → ℤ) (x : norm_Site 4 M) (μ : Fin 4) (α : ℝ) :
    2 * Real.cos (crit_ph k x + α) - Real.cos (crit_ph k (x + Pi.single μ 1) + α) - Real.cos (crit_ph k (x - Pi.single μ 1) + α) =
      (2 - 2 * Real.cos (2 * Real.pi * k μ / M)) * Real.cos (crit_ph k x + α) := by
  obtain ⟨n, hn⟩ := crI_ph k x μ
  obtain ⟨m, hm⟩ := crI_ph k (x - Pi.single μ 1) μ
  rw [sub_add_cancel] at hm
  set q := 2 * Real.pi * k μ / M
  have h1 : Real.cos (crit_ph k (x + Pi.single μ 1) + α) = Real.cos (crit_ph k x + α + q) := by
    rw [hn, ← Real.cos_add_int_mul_two_pi (crit_ph k x + α + q) n]; congr 1; ring
  have h2 : Real.cos (crit_ph k (x - Pi.single μ 1) + α) = Real.cos (crit_ph k x + α - q) := by
    rw [← Real.cos_add_int_mul_two_pi (crit_ph k (x - Pi.single μ 1) + α) m]; congr 1; linarith
  rw [h1, h2, Real.cos_add _ q, Real.cos_sub _ q]; ring

/-- Summation by parts for an eigenfunction. -/
lemma crI_parts {g : norm_Site 4 M → ℝ} {q : Fin 4 → ℝ} (hg : ∀ x μ, 2 * g x - g (x + Pi.single μ 1) - g (x - Pi.single μ 1) = q μ * g x) (φ : norm_Site 4 M → ℝ) :
    crI_X (crI_s (M := M)) crI_t g φ = (∑ μ, q μ) * ∑ x, g x * φ x := by
  unfold crI_X crI_s crI_t
  rw [Fintype.sum_prod_type, sum_comm, sum_mul]
  refine sum_congr rfl fun μ _ => ?_
  have e : ∑ x : norm_Site 4 M, φ (x + Pi.single μ 1) * (g (x + Pi.single μ 1) - g x) = ∑ x, φ x * (g x - g (x - Pi.single μ 1)) := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 M)) fun x => φ x * (g x - g (x - Pi.single μ 1)))
    refine sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right]
  have e2 : ∑ x : norm_Site 4 M, (φ (x + Pi.single μ 1) - φ x) * (g (x + Pi.single μ 1) - g x) =
      ∑ x : norm_Site 4 M, φ (x + Pi.single μ 1) * (g (x + Pi.single μ 1) - g x) - ∑ x : norm_Site 4 M, φ x * (g (x + Pi.single μ 1) - g x) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  dsimp only
  rw [e2, e, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun x _ => by linear_combination φ x * hg x μ

lemma crI_sy0 (k : Fin 4 → ℤ) : 0 ≤ crit_sy M k := sum_nonneg fun μ _ => by linarith [Real.cos_le_one (2 * Real.pi * k μ / M)]

/-- The integrals with the weight of `crit_H`, written with the product measure of the single-site laws. -/
lemma crI_conv {lam : ℝ} (hl : 0 < lam) (nu : ℝ) (f : (norm_Site 4 M → ℝ) → ℝ) :
    ∫ φ : norm_Site 4 M → ℝ, f φ * Real.exp (-crit_H lam nu φ) = ∫ φ, f φ * crI_w (crI_s (M := M)) crI_t φ ∂free (norm_Site 4 M) (phi4 (lam / 4) nu) := by
  rw [DSTriviality.Src.free_phi4 (by positivity) nu, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_left_comm]
  congr 1
  unfold crI_w crit_H crI_s crI_t
  rw [← Real.exp_add]
  congr 1
  rw [Fintype.sum_prod_type, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- **The infrared bound on the torus of any side `M ≥ 2`, at every site mass, for all momenta.** -/
theorem crI_ir_all (hM : 2 ≤ M) {lam : ℝ} (hl : 0 < lam) (nu : ℝ) (k : Fin 4 → ℤ) : crit_sy M k * crit_S M lam nu k ≤ 1 := by
  have L := phi4_law (l := lam / 4) (by positivity) nu
  have := L.fin
  set ρ := phi4 (lam / 4) nu with hρ
  set S := crit_sy M k with hS
  rcases (crI_sy0 (M := M) k).eq_or_lt with h0 | S0
  · rw [hS, ← h0, zero_mul]; exact zero_le_one
  let gc : norm_Site 4 M → ℝ := fun x => Real.cos (crit_ph k x)
  let gs : norm_Site 4 M → ℝ := fun x => Real.sin (crit_ph k x)
  let q : Fin 4 → ℝ := fun μ => 2 - 2 * Real.cos (2 * Real.pi * k μ / M)
  have hc : ∀ x μ, 2 * gc x - gc (x + Pi.single μ 1) - gc (x - Pi.single μ 1) = q μ * gc x := fun x μ => by
    have := crI_eig k x μ 0
    simp only [add_zero] at this; exact this
  have hs : ∀ x μ, 2 * gs x - gs (x + Pi.single μ 1) - gs (x - Pi.single μ 1) = q μ * gs x := fun x μ => by
    have := crI_eig k x μ (-(Real.pi / 2))
    simp only [← sub_eq_add_neg, Real.cos_sub_pi_div_two] at this; exact this
  have Pc := crI_parts hc
  have Ps := crI_parts hs
  change ∀ φ, _ = S * _ at Pc
  change ∀ φ, _ = S * _ at Ps
  have dom := crI_dom_tor (M := M) (ρ := ρ) hM
  obtain ⟨ic, bc⟩ := crI_sec dom gc
  obtain ⟨is, bs⟩ := crI_sec dom gs
  set w := crI_w (crI_s (M := M)) crI_t with hw
  set z := ∫ φ, w φ ∂free (norm_Site 4 M) ρ with hz
  set I := ∫ φ, ((∑ x, gc x * φ x) ^ 2 + (∑ x, gs x * φ x) ^ 2) * w φ ∂free (norm_Site 4 M) ρ with hI
  have tot : S ^ 2 * I ≤ S * (M : ℝ) ^ 4 * z := by
    have e1 : S ^ 2 * I = ∫ φ, crI_X (crI_s (M := M)) crI_t gc φ ^ 2 * w φ ∂free (norm_Site 4 M) ρ + ∫ φ, crI_X (crI_s (M := M)) crI_t gs φ ^ 2 * w φ ∂free (norm_Site 4 M) ρ := by
      rw [← integral_add ic is, hI, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [Pc, Ps]; ring
    have e2 : crI_X (crI_s (M := M)) crI_t gc gc + crI_X (crI_s (M := M)) crI_t gs gs = S * (M : ℝ) ^ 4 := by
      rw [Pc, Ps, ← mul_add, ← sum_add_distrib]
      congr 1
      have : ∀ x, gc x * gc x + gs x * gs x = 1 := fun x => by
        have := Real.cos_sq_add_sin_sq (crit_ph k x)
        simp only [gc, gs]; linarith
      simp only [this]
      simp [ZMod.card]
    rw [e1, ← e2, add_mul]
    exact add_le_add bc bs
  have zp : 0 < z := by
    have : NeZero ρ := ⟨L.ne⟩
    have : NeZero (free (norm_Site 4 M) ρ) := ⟨fun h => by
      have p := Z_pos L (0 : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ)
      rw [h, integral_zero_measure] at p; exact lt_irrefl _ p⟩
    have iw : Integrable w (free (norm_Site 4 M) ρ) := Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by rw [hw]; unfold crI_w; fun_prop)) (ae_of_all _ fun φ => by
      rw [hw]; unfold crI_w
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => sq_nonneg _))
    have := integral_exp_pos (μ := free (norm_Site 4 M) ρ) (f := fun φ => -(1 / 2 * ∑ b, (φ (crI_t b) - φ (crI_s (M := M) b)) ^ 2)) iw
    exact this
  have Sd : crit_S M lam nu k = I / z / (M : ℝ) ^ 4 := by
    unfold crit_S
    have h1 := crI_conv (M := M) hl nu fun φ => (∑ x, gc x * φ x) ^ 2 + (∑ x, gs x * φ x) ^ 2
    have h2 := crI_conv (M := M) hl nu fun _ => 1
    simp only [one_mul] at h2
    rw [h2]
    congr 2
  have M4 : (0 : ℝ) < (M : ℝ) ^ 4 := by have : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M); positivity
  rw [Sd, div_div, ← mul_div_assoc, div_le_one (by positivity)]
  refine le_of_mul_le_mul_left ?_ S0
  linarith
end

/-- **The infrared bound on a torus of any side `M ≥ 3`.** -/
theorem crI_ir : crit_ir := fun _ _ hM _ nu hl k _ => crI_ir_all (by omega) hl nu k
end Rg
