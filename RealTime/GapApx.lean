import RealTime.GapFou
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Approximation of test functions

`approx`: a test function is a function with a smooth compactly supported Fourier transform up to an error `η (1 + |y|)⁻⁵`.
`test_rot`: for a test function `w` and a rotation `A`, the sums `N⁻¹ ∑ S(x) w(a x)` and `N⁻¹ ∑ S(x) w(A a x)` have the same limits.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality

set_option maxHeartbeats 1000000 in
/-- **Approximation.** -/
theorem approx (w : Test) {η : ℝ} (η0 : 0 < η) : ∃ W : 𝓢(E4R, ℂ), HasCompactSupport W ∧ ∀ y : E4R, ‖(w (WithLp.ofLp y) : ℂ) - (𝓕⁻ W) y‖ ≤ η * om ‖y‖ := by
  set f : E4R → ℂ := fun y => (w (WithLp.ofLp y) : ℂ) with hf
  have fc : Continuous f := Complex.continuous_ofReal.comp (w.continuous.comp (by fun_prop))
  have fs : HasCompactSupport f := by
    have a := w.hasCompactSupport.comp_homeomorph (PiLp.homeomorph 2 fun _ : Fin 4 => ℝ)
    exact a.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  obtain ⟨R0, hR0⟩ := fs.isBounded.exists_norm_le
  set R := max R0 0 with hR
  have R1 : 0 ≤ R := le_max_right _ _
  have oR := om_pos R1
  obtain ⟨g, g1, g2, g3⟩ := fc.exists_contDiff_approx ⊤ (ε := fun _ => η / 2 * om R) continuous_const fun _ => by positivity
  have gs : HasCompactSupport g := fs.mono g3
  have near : ∀ y, ‖f y - g y‖ ≤ η / 2 * om ‖y‖ := fun y => by
    by_cases z : f y = 0
    · have : g y = 0 := by by_contra k; exact g3 k z
      rw [z, this, sub_zero, norm_zero]; exact mul_nonneg (by positivity) (om_pos (norm_nonneg _)).le
    · have yR : ‖y‖ ≤ R := (hR0 y (subset_tsupport _ z)).trans (le_max_left _ _)
      have k := (g2 y).le
      rw [dist_comm, dist_eq_norm] at k
      exact k.trans (mul_le_mul_of_nonneg_left (om_anti (norm_nonneg _) yR) (by positivity))
  set s : 𝓢(E4R, ℂ) := gs.toSchwartzMap g1 with hs
  set q : Seminorm ℝ 𝓢(E4R, ℂ) := (Finset.Iic (5, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2 with hq
  have qc : Continuous q := (schwartz_withSeminorms ℝ E4R ℂ).continuous_finsetSup_seminorm _
  have op : IsOpen {W : 𝓢(E4R, ℂ) | q (𝓕⁻ W - s) < η / 64} := isOpen_lt (qc.comp ((ContinuousFourierInv.continuous_fourierInv : Continuous fun W : 𝓢(E4R, ℂ) => 𝓕⁻ W).sub continuous_const)) continuous_const
  have e0 : 0 < η / 64 := by positivity
  have ne : {W : 𝓢(E4R, ℂ) | q (𝓕⁻ W - s) < η / 64}.Nonempty := ⟨𝓕 s, by
    change q (𝓕⁻ (𝓕 s) - s) < _
    rw [FourierTransform.fourierInv_fourier_eq, sub_self, map_zero]; exact e0⟩
  obtain ⟨W, h1, h2⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty _ op ne
  refine ⟨W, h2, fun y => ?_⟩
  have k := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl (𝓕⁻ W - s) y
  rw [norm_iteratedFDeriv_zero] at k
  have k2 : ‖(𝓕⁻ W - s) y‖ ≤ η / 2 * om ‖y‖ := by
    unfold om
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have h1 : q (𝓕⁻ W - s) < η / 64 := h1
    refine k.trans ?_
    change 2 ^ 5 * q (𝓕⁻ W - s) ≤ _
    linarith
  have sy : (𝓕⁻ W - s) y = (𝓕⁻ W) y - g y := rfl
  have ry : f y - (𝓕⁻ W) y = (f y - g y) - (𝓕⁻ W - s) y := by rw [sy]; ring
  change ‖f y - (𝓕⁻ W) y‖ ≤ _
  rw [ry]
  calc _ ≤ η / 2 * om ‖y‖ + η / 2 * om ‖y‖ := (norm_sub_le _ _).trans (add_le_add (near y) k2)
    _ = _ := by ring

/-- `N⁻¹ ∑ S(x) w(a x)`. -/
noncomputable def mw (S : Z4 → ℝ) (a : ℝ) (w : (Fin 4 → ℝ) → ℝ) : ℝ := (∑' x : Z4, S x * w (ptr a x)) / Fh S (ax1 a)

/-- A rotation in the coordinates. -/
def ra (A : E4R ≃ₗᵢ[ℝ] E4R) (y : Fin 4 → ℝ) : Fin 4 → ℝ := WithLp.ofLp (A (WithLp.toLp 2 y))

lemma sup_le_norm (y : E4R) : ‖WithLp.ofLp y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le y i

section
variable {S : Z4 → ℝ} (h : Fld S) (s0 : 0 < S 0) {L : ℕ} (hL : 1 ≤ L)
include h s0 hL

lemma Fh_inv_pos : 0 < Fh S (ax1 (L : ℝ)⁻¹) :=
  Fax_pos h s0 (inv_pos.2 (by exact_mod_cast hL)) ((inv_le_one_of_one_le₀ (by exact_mod_cast hL)).trans (by linarith [Real.pi_gt_three]))

/-- The error of an approximation. -/
lemma mw_err {u : Z4 → ℂ} {η : ℝ} (hu : ∀ x, ‖u x‖ ≤ η * om ‖ptr (L : ℝ)⁻¹ x‖) : ‖(∑' x : Z4, (S x : ℂ) * u x) / (Fh S (ax1 (L : ℝ)⁻¹) : ℂ)‖ ≤ η * (148 * cUp) := by
  have N := Fh_inv_pos h s0 hL
  have T := tail_bd h s0 hL
  have sm := (tail_sum h (a := (L : ℝ)⁻¹) (by positivity)).mul_left η
  have η0 : 0 ≤ η := by
    have := (norm_nonneg _).trans (hu 0)
    exact nonneg_of_mul_nonneg_left this (om_pos (norm_nonneg _))
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos N, div_le_iff₀ N]
  refine (tsum_of_norm_bounded sm.hasSum fun x => ?_).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]
    calc _ ≤ S x * (η * om ‖ptr (L : ℝ)⁻¹ x‖) := mul_le_mul_of_nonneg_left (hu x) (h.nonneg x)
      _ = _ := by ring
  · rw [tsum_mul_left, mul_assoc]; exact mul_le_mul_of_nonneg_left T η0

lemma mw_err' {u : Z4 → ℝ} {η : ℝ} (hu : ∀ x, |u x| ≤ η * om ‖ptr (L : ℝ)⁻¹ x‖) : |(∑' x : Z4, S x * u x) / Fh S (ax1 (L : ℝ)⁻¹)| ≤ η * (148 * cUp) := by
  have := mw_err h s0 hL (u := fun x => (u x : ℂ)) (η := η) fun x => by rw [Complex.norm_real]; exact hu x
  have e : (∑' x : Z4, (S x : ℂ) * (u x : ℂ)) / (Fh S (ax1 (L : ℝ)⁻¹) : ℂ) = (((∑' x : Z4, S x * u x) / Fh S (ax1 (L : ℝ)⁻¹) : ℝ) : ℂ) := by push_cast; rfl
  rwa [e, Complex.norm_real] at this

omit s0 hL in
lemma bd_sum {u : Z4 → ℂ} {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) : Summable fun x : Z4 => (S x : ℂ) * u x := by
  refine Summable.of_norm_bounded (h.sum.mul_right C) fun x => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hu x) (h.nonneg x)

end

/-- **Rotations of test functions.** -/
theorem test_rot {S : ℕ → Z4 → ℝ} {L : ℕ → ℕ} {K : (Fin 4 → ℝ) → ℝ} (H : LimK S (fun n => (L n : ℝ)⁻¹) K) (w : Test) (A : E4R ≃ₗᵢ[ℝ] E4R) :
    Tendsto (fun n => mw (S n) (L n : ℝ)⁻¹ (fun y => w (ra A y)) - mw (S n) (L n : ℝ)⁻¹ w) atTop (𝓝 0) := by
  have L1 : ∀ n, 1 ≤ L n := fun n => by have := inv_pos.1 (H.apos n); exact_mod_cast this
  have U := cUp_nonneg
  refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
  set η := ε / (4 * (148 * cUp + 1)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨W, W1, W2⟩ := approx w η0
  have t := (H.fou_rot A W W1).sub (H.fou_lim W W1)
  rw [sub_self] at t
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop'.1 t (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := H.fld n
  have s0 := H.pos n
  have k := hN n hn
  rw [dist_zero_right] at k ⊢
  obtain ⟨Cw, hCw⟩ := w.hasCompactSupport.exists_bound_of_continuous w.continuous
  have bW : ∀ y, ‖(𝓕⁻ W) y‖ ≤ Cw + η := fun y => by
    have a := W2 y
    have b := hCw (WithLp.ofLp y)
    have c := norm_sub_norm_le ((𝓕⁻ W) y) (w (WithLp.ofLp y) : ℂ)
    rw [norm_sub_rev, Complex.norm_real] at c
    have d : η * om ‖y‖ ≤ η := mul_le_of_le_one_right η0.le (om_le (norm_nonneg _))
    linarith
  -- the error for one function
  have er : ∀ B : E4R ≃ₗᵢ[ℝ] E4R, ‖((mw (S n) (L n : ℝ)⁻¹ (fun y => w (ra B y)) : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (B (pe (L n : ℝ)⁻¹ x))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ)‖ ≤ η * (148 * cUp) := fun B => by
    have e : ((mw (S n) (L n : ℝ)⁻¹ (fun y => w (ra B y)) : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (B (pe (L n : ℝ)⁻¹ x))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ) =
        (∑' x : Z4, (S n x : ℂ) * ((w (WithLp.ofLp (B (pe (L n : ℝ)⁻¹ x))) : ℂ) - (𝓕⁻ W) (B (pe (L n : ℝ)⁻¹ x)))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ) := by
      unfold mw
      simp only [mul_sub]
      rw [Summable.tsum_sub (bd_sum h (C := Cw) fun x => by rw [Complex.norm_real]; exact hCw _) (bd_sum h fun x => bW _), sub_div]
      congr 1
      push_cast; rfl
    rw [e]
    refine mw_err h s0 (L1 n) fun x => (W2 _).trans (mul_le_mul_of_nonneg_left (om_anti (norm_nonneg _) ?_) η0.le)
    rw [LinearIsometryEquiv.norm_map]; exact sup_le_norm (pe _ x)
  have e1 := er A
  have e2 := er (LinearIsometryEquiv.refl ℝ E4R)
  have fin := norm_add₃_le (a := ((mw (S n) (L n : ℝ)⁻¹ (fun y => w (ra A y)) : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (A (pe (L n : ℝ)⁻¹ x))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ))
    (b := (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (A (pe (L n : ℝ)⁻¹ x))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (L n : ℝ)⁻¹ x)) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ))
    (c := -(((mw (S n) (L n : ℝ)⁻¹ w : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (L n : ℝ)⁻¹ x)) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ)))
  rw [norm_neg] at fin
  have : ((mw (S n) (L n : ℝ)⁻¹ (fun y => w (ra A y)) - mw (S n) (L n : ℝ)⁻¹ w : ℝ) : ℂ) = (((mw (S n) (L n : ℝ)⁻¹ (fun y => w (ra A y)) : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (A (pe (L n : ℝ)⁻¹ x))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ))
    + ((∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (A (pe (L n : ℝ)⁻¹ x))) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (L n : ℝ)⁻¹ x)) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ))
    + -(((mw (S n) (L n : ℝ)⁻¹ w : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (L n : ℝ)⁻¹ x)) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ)) := by push_cast; ring
  rw [← Complex.norm_real, this]
  refine fin.trans_lt ?_
  have small : η * (148 * cUp) ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e2' : ‖((mw (S n) (L n : ℝ)⁻¹ w : ℝ) : ℂ) - (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (L n : ℝ)⁻¹ x)) / (Fh (S n) (ax1 (L n : ℝ)⁻¹) : ℂ)‖ ≤ η * (148 * cUp) := e2
  linarith

end RealTime.Gap
