import FixedCoupling.RgCrI6
import FixedCoupling.RgCrC2
import DSTriviality.PhiMoments
import DSTriviality.HomGrow
import DSTriviality.TorBox
/-!
# `crit_S` as a Fourier sum of the two-point function of the torus

`crC_S`: `crit_S M lam nu k = ∑_y cos(2πk·y/M) gT(0,y)`, `M ≥ 3`. `crC_sq`: `∑_y gT(0,y)² ≤ 2 (X²/M⁴ + 1 + log M)`, from the infrared bound.
-/
open Finset MeasureTheory Filter Topology
open scoped NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Src DSTriviality.GS
open DSTriviality.Spin (G Law)
variable {M : ℕ} [NeZero M]

lemma crC_two (hM : 3 ≤ M) : (1 : ZMod M) ≠ 0 ∧ (1 : ZMod M) ≠ -1 := by
  have h2 : ((2 : ℕ) : ZMod M) ≠ 0 := fun h => by have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 M).1 h); omega
  have h1 : ((1 : ℕ) : ZMod M) ≠ 0 := fun h => by have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 M).1 h); omega
  refine ⟨by simpa using h1, fun h => h2 ?_⟩
  push_cast
  calc (2 : ZMod M) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [← h]
    _ = 0 := neg_add_cancel _

/-- The sum over the neighbours. -/
lemma crC_nb (hM : 3 ≤ M) (x : To M) (f : To M → ℝ) : ∑ y, (tA x y : ℝ) * f y = ∑ μ, (f (x + Pi.single μ 1) + f (x - Pi.single μ 1)) := by
  classical
  obtain ⟨h1, h2⟩ := crC_two hM
  let e : Fin 4 × Bool → To M := fun q => x + Pi.single q.1 (if q.2 then 1 else -1)
  have ne : ∀ b : Bool, (if b then (1 : ZMod M) else -1) ≠ 0 := fun b => by cases b <;> simp [h1]
  have inj : Function.Injective e := fun ⟨i, a⟩ ⟨j, b⟩ h => by
    have h := add_left_cancel h
    have ij : i = j := by
      by_contra k
      have := congrFun h i
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne k] at this
      exact ne a this
    subst ij
    have := congrFun h i
    simp only [Pi.single_eq_same] at this
    cases a <;> cases b <;> simp_all
  have im : univ.filter (fun y => tnn x y) = univ.image e := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · rintro ⟨j, h, k⟩
      rcases h with h | h
      · refine ⟨j, false, funext fun l => ?_⟩
        by_cases q : l = j
        · subst q; simp only [e, Pi.add_apply, Pi.single_eq_same, Bool.false_eq_true, ite_false]; rw [← h]; ring
        · simp only [e, Pi.add_apply, Pi.single_eq_of_ne q, add_zero]; exact k l q
      · refine ⟨j, true, funext fun l => ?_⟩
        by_cases q : l = j
        · subst q; simp only [e, Pi.add_apply, Pi.single_eq_same, ite_true]; rw [← h]; ring
        · simp only [e, Pi.add_apply, Pi.single_eq_of_ne q, add_zero]; exact k l q
    · rintro ⟨j, b, rfl⟩
      refine ⟨j, ?_, fun l q => by simp only [e, Pi.add_apply, Pi.single_eq_of_ne q, add_zero]⟩
      cases b
      · left; simp [e]
      · right; simp [e]
  have t : ∀ y, (tA x y : ℝ) * f y = if tnn x y then f y else 0 := fun y => by unfold tA; split_ifs <;> simp
  simp only [t]
  rw [← sum_filter, im, sum_image fun a _ b _ h => inj h, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_
  rw [Fintype.sum_bool]
  simp only [e, ite_true, Bool.false_eq_true, ite_false, sub_eq_add_neg, Pi.single_neg]

/-- The weight of `crit_H` in the notation of the older files. -/
lemma crC_wt (hM : 3 ≤ M) (lam nu : ℝ) (φ : To M → ℝ) :
    Real.exp (-crit_H lam nu φ) = PhiFour.weight (fun _ => lam) (fun _ => 8 + nu) (mJ (tJ 1)) φ := by
  unfold PhiFour.weight
  congr 1
  have p : PhiFour.pair (mJ (tJ (n := M) 1)) φ = ∑ x, ∑ μ, φ x * φ (x + Pi.single μ 1) := by
    unfold PhiFour.pair
    have a : ∀ x, ∑ y, mJ (tJ (n := M) 1) x y * φ x * φ y = φ x * ∑ μ, (φ (x + Pi.single μ 1) + φ (x - Pi.single μ 1)) := fun x => by
      rw [← crC_nb hM, mul_sum]
      exact sum_congr rfl fun y _ => by simp only [mJ, tJ, one_mul]; ring
    have b : ∑ x, ∑ μ, φ x * φ (x - Pi.single μ 1) = ∑ x, ∑ μ, φ x * φ (x + Pi.single μ 1) := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun μ _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : To M))]
      exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_sub_cancel_right]; ring
    have c : ∀ x, φ x * ∑ μ, (φ (x + Pi.single μ 1) + φ (x - Pi.single μ 1)) = ∑ μ, φ x * φ (x + Pi.single μ 1) + ∑ μ, φ x * φ (x - Pi.single μ 1) := fun x => by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => mul_add _ _ _
    simp only [a, c]
    rw [sum_add_distrib, b]; ring
  have s : ∑ x : To M, ∑ μ : Fin 4, φ (x + Pi.single μ 1) ^ 2 = 4 * ∑ x : To M, φ x ^ 2 := by
    rw [sum_comm]
    have : ∀ μ : Fin 4, ∑ x : To M, φ (x + Pi.single μ 1) ^ 2 = ∑ x : To M, φ x ^ 2 := fun μ => Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : To M)) fun x => φ x ^ 2
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have g : crit_H lam nu φ = ∑ x : To M, (lam / 4 * φ x ^ 4 + nu / 2 * φ x ^ 2 + 2 * φ x ^ 2) + 1 / 2 * ∑ x : To M, ∑ μ : Fin 4, φ (x + Pi.single μ 1) ^ 2 - ∑ x : To M, ∑ μ, φ x * φ (x + Pi.single μ 1) := by
    unfold crit_H
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← mul_sum]
    have : ∑ μ : Fin 4, φ (x + Pi.single μ 1) * φ x = φ x * ∑ μ : Fin 4, φ (x + Pi.single μ 1) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]; push_cast; ring
  rw [g, s, p]
  unfold PhiFour.site
  have : ∑ x : To M, (lam / 4 * φ x ^ 4 + (8 + nu) / 2 * φ x ^ 2) = ∑ x : To M, (lam / 4 * φ x ^ 4 + nu / 2 * φ x ^ 2 + 2 * φ x ^ 2) + 2 * ∑ x : To M, φ x ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [this]; ring

/-- Translation invariance. -/
lemma crC_tr {ρ : Measure ℝ} (hρ : Law ρ) (J : ℝ≥0) (x y : To M) : gT ρ J M x y = gT ρ J M 0 (y - x) := by
  have p : Pres (mJ (tJ (n := M) J)) (mJ tA) (Equiv.addRight x) := (shift_pres J x).2
  have h := us_inv hρ p 0 0 fun φ => φ 0 * φ (y - x)
  rw [us0, us0, Ks0] at h
  simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at h
  exact h

/-- **`crit_S` as a Fourier sum.** -/
theorem crC_S (hM : 3 ≤ M) {lam : ℝ} (hl : 0 < lam) (nu : ℝ) (k : Fin 4 → ℤ) :
    crit_S M lam nu k = ∑ y, Real.cos (crit_ph k y) * gT (nphi (lam / 4) (8 + nu)) 1 M 0 y := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 4 := by have := NeZero.pos M; positivity
  have h4 : 0 < lam / 4 := by positivity
  have L := nphi_law (mu := 8 + nu) h4
  set F : (To M → ℝ) → ℝ := fun φ => (∑ x, Real.cos (crit_ph k x) * φ x) ^ 2 + (∑ x, Real.sin (crit_ph k x) * φ x) ^ 2 with hF
  have a : crit_S M lam nu k = Spin.ev (nphi (lam / 4) (8 + nu)) (mJ (tJ 1)) F / (M : ℝ) ^ 4 := by
    rw [ev_avg h4]
    unfold crit_S PhiFour.avg
    simp only [crC_wt hM, mul_div_cancel₀ lam (four_ne_zero' ℝ)]
    rfl
  have F2 : F = fun φ => ∑ x, ∑ y, Real.cos (crit_ph k (y - x)) * (φ x * φ y) := by
    ext φ
    simp only [hF, sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [crC_cos_sub, Real.cos_sub]; ring
  have t : ∀ x y : To M, Spin.Tm (PhiFour.nsq (ι := To M)) fun φ => Real.cos (crit_ph k (y - x)) * (φ x * φ y) := fun x y =>
    (Spin.Tm.const _).mul ((Spin.tm_coord _).mul (Spin.tm_coord _))
  have b : Spin.ev (nphi (lam / 4) (8 + nu)) (mJ (tJ 1)) F = ∑ x : To M, ∑ y, Real.cos (crit_ph k (y - x)) * gT (nphi (lam / 4) (8 + nu)) 1 M x y := by
    rw [F2, Spin.ev_sum L _ _ fun x => Spin.Tm.sum PhiFour.nsq_nonneg _ fun y => t x y]
    simp only [Spin.ev_sum L _ _ fun y => t _ y, Spin.ev_mul]
    rfl
  have c : ∀ x : To M, ∑ y, Real.cos (crit_ph k (y - x)) * gT (nphi (lam / 4) (8 + nu)) 1 M x y = ∑ y, Real.cos (crit_ph k y) * gT (nphi (lam / 4) (8 + nu)) 1 M 0 y := fun x => by
    simp only [crC_tr L 1 x]
    exact Equiv.sum_comp (Equiv.subRight x) fun y => Real.cos (crit_ph k y) * gT (nphi (lam / 4) (8 + nu)) 1 M 0 y
  rw [a, b, sum_congr rfl fun x _ => c x, sum_const, nsmul_eq_mul, card_univ, div_eq_iff M0.ne', mul_comm]
  congr 1
  simp [Fintype.card_pi, ZMod.card]

theorem crC_S0 (hM : 3 ≤ M) {lam : ℝ} (hl : 0 < lam) (nu : ℝ) : crit_S M lam nu 0 = ∑ y, gT (nphi (lam / 4) (8 + nu)) 1 M 0 y := by
  rw [crC_S hM hl]
  exact sum_congr rfl fun y _ => by simp [crit_ph]

lemma crC_S_nonneg (lam nu : ℝ) (k : Fin 4 → ℤ) : 0 ≤ crit_S M lam nu k := by
  unfold crit_S
  exact div_nonneg (div_nonneg (integral_nonneg fun φ => by positivity) (integral_nonneg fun φ => (Real.exp_pos _).le)) (by positivity)

/-- **The sum of squares on the torus**, at every mass. -/
theorem crC_sq (hM : 3 ≤ M) {lam : ℝ} (hl : 0 < lam) (nu : ℝ) :
    ∑ y, gT (nphi (lam / 4) (8 + nu)) 1 M 0 y ^ 2 ≤ 2 * (crit_S M lam nu 0 ^ 2 / (M : ℝ) ^ 4 + (1 + Real.log M)) := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 4 := by have := NeZero.pos M; positivity
  have L := nphi_law (mu := 8 + nu) (show 0 < lam / 4 by positivity)
  have p := crC_pars (M := M) (g := fun y => gT (nphi (lam / 4) (8 + nu)) 1 M 0 y) fun y => gT_nonneg L _ _ _
  simp only [← crC_S hM hl] at p
  have q := crC_sy_sum (M := M) (F := fun k => crit_S M lam nu (crC_rep k)) (fun k => crC_S_nonneg _ _ _) fun k => crI_ir_all (by omega) hl nu _
  have z : crC_rep (0 : norm_Site 4 M) = 0 := funext fun μ => by simp [crC_rep]
  simp only [z] at q
  refine p.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans_eq ?_)
  field_simp

end Rg
