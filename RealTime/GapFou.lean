import RealTime.GapLow
import RealTime.GapRad
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Sums against functions with a compactly supported Fourier transform

`fou_lim`: for `u = 𝓕⁻ W` with `W` smooth and of compact support, `N⁻¹ ∑ S(x) u(a x)` tends to `∫ W(v) K(2π v) dv`.
`fou_rot`: hence the limit does not change if `u` is rotated.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality

/-- Euclidean space. -/
abbrev E4R := EuclideanSpace ℝ (Fin 4)

/-- The point `a x` in Euclidean space. -/
noncomputable def pe (a : ℝ) (x : Z4) : E4R := WithLp.toLp 2 (ptr a x)

/-- The frequency `2π v`. -/
noncomputable def fq (v : E4R) : Fin 4 → ℝ := fun i => 2 * Real.pi * v i

lemma fq_cont : Continuous fq := by unfold fq; fun_prop

/-- The transform with the exponential function. -/
lemma Fh_exp {S : Z4 → ℝ} (h : Fld S) (q : Fin 4 → ℝ) : HasSum (fun x : Z4 => (S x : ℂ) * Complex.exp ((dt q x : ℝ) * Complex.I)) (Fh S q : ℂ) := by
  have s : Summable fun x : Z4 => (S x : ℂ) * Complex.exp ((dt q x : ℝ) * Complex.I) := by
    refine Summable.of_norm ?_
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact h.sum.norm
  have s' := (Equiv.neg Z4).summable_iff.2 s
  have e : ∑' x : Z4, (S x : ℂ) * Complex.exp ((dt q x : ℝ) * Complex.I) = (Fh S q : ℂ) := by
    have e1 := (Equiv.neg Z4).tsum_eq fun x : Z4 => (S x : ℂ) * Complex.exp ((dt q x : ℝ) * Complex.I)
    have e2 : (2 : ℂ) * ∑' x : Z4, (S x : ℂ) * Complex.exp ((dt q x : ℝ) * Complex.I) = 2 * (Fh S q : ℂ) := by
      rw [two_mul]
      nth_rw 1 [← e1]
      rw [← Summable.tsum_add (f := fun c : Z4 => (S ((Equiv.neg Z4) c) : ℂ) * Complex.exp ((dt q ((Equiv.neg Z4) c) : ℝ) * Complex.I)) s' s]
      unfold Fh
      rw [Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      have n : dt q (-x) = -dt q x := by unfold dt; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [Pi.neg_apply]; push_cast; ring
      change (S (-x) : ℂ) * Complex.exp ((dt q (-x) : ℝ) * Complex.I) + _ = _
      rw [h.neg, n, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      ring
    exact mul_left_cancel₀ two_ne_zero e2
  rw [← e]; exact s.hasSum

lemma dt_fq (a : ℝ) (v : E4R) (x : Z4) : 2 * Real.pi * inner ℝ v (pe a x) = dt (fun l => a * fq v l) x := by
  rw [PiLp.inner_apply, mul_sum]
  unfold dt pe ptr fq
  refine sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **The sum in momentum space.** -/
lemma fou_sum {S : Z4 → ℝ} (h : Fld S) (W : 𝓢(E4R, ℂ)) (a : ℝ) : HasSum (fun x : Z4 => (S x : ℂ) * (𝓕⁻ W) (pe a x)) (∫ v, W v * (Fh S fun l => a * fq v l : ℂ)) := by
  have I : ∀ x : Z4, Integrable fun v : E4R => W v * ((S x : ℂ) * Complex.exp ((dt (fun l => a * fq v l) x : ℝ) * Complex.I)) := fun x => by
    refine W.integrable.mul_bdd (c := |S x|) ?_ (ae_of_all _ fun v => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold dt
      have := fun l => (continuous_apply l).comp fq_cont
      fun_prop
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have n : Summable fun x : Z4 => ∫ v : E4R, ‖W v * ((S x : ℂ) * Complex.exp ((dt (fun l => a * fq v l) x : ℝ) * Complex.I))‖ := by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    simp only [integral_mul_const]
    exact h.sum.norm.mul_left _
  have k := hasSum_integral_of_summable_integral_norm I n
  have e : ∀ v : E4R, ∑' x : Z4, W v * ((S x : ℂ) * Complex.exp ((dt (fun l => a * fq v l) x : ℝ) * Complex.I)) = W v * (Fh S fun l => a * fq v l : ℂ) := fun v => by
    rw [tsum_mul_left, (Fh_exp h _).tsum_eq]
  simp only [e] at k
  refine k.congr_fun ?_ |> fun t => t
  intro x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [dt_fq, smul_eq_mul]
  ring

/-- The bound of `Kn` by an integrable function. -/
lemma Kn_dom {S : Z4 → ℝ} (h : Fld S) (s0 : 0 < S 0) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) {R : ℝ} {q : Fin 4 → ℝ} (q0 : ∀ j, q j ≠ 0) (qR : ∀ j, |q j| ≤ R) (aR : a * R ≤ 1) :
    Kn S a q ≤ pb q * ((1 + R ^ 2) / 20) ^ 4 := by
  have pi3 := Real.pi_gt_three
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  have b0 : 0 < |q i| := abs_pos.2 (q0 i)
  have aq : a * |q i| ≤ Real.pi := (mul_le_mul_of_nonneg_left (qR i) a0.le).trans (by linarith)
  have k : Kn S a q ≤ 1 + 1 / |q i| ^ 2 := by
    rcases le_total |q i| 1 with c | c
    · refine (Kn_bd h s0 a0 b0 c (by linarith) i le_rfl aq).trans ?_
      rw [div_pow, one_pow]; linarith
    · refine (Kn_bd h s0 a0 one_pos le_rfl (by linarith) i c aq).trans ?_
      have : 0 ≤ 1 / |q i| ^ 2 := by positivity
      rw [div_one, one_pow]; linarith
  have d := dom_le q0 (fun j => hi j (mem_univ _)) (F := fun _ => 20 / (1 + R ^ 2)) (fun _ => by positivity) fun j => by
    unfold ub
    rw [div_eq_mul_inv]
    have := pow_le_pow_left₀ (abs_nonneg _) (qR j) 2
    rw [sq_abs] at this
    gcongr
  rw [prod_const, card_univ, Fintype.card_fin] at d
  calc Kn S a q ≤ 1 + 1 / |q i| ^ 2 := k
    _ = (1 + 1 / |q i| ^ 2) * (20 / (1 + R ^ 2)) ^ 4 * ((1 + R ^ 2) / 20) ^ 4 := by rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀' (by norm_num), div_self (by positivity), one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)

lemma pb_fq : Integrable fun v : E4R => pb (fq v) := by
  have a : Integrable fun y : Fin 4 → ℝ => pb ((2 * Real.pi) • y) := (integrable_comp_smul_iff volume pb (by positivity)).2 pb_int
  have b := (PiLp.volume_preserving_ofLp (Fin 4)).integrable_comp_of_integrable a
  have e : ∀ v : E4R, fq v = (2 * Real.pi) • (WithLp.ofLp v) := fun v => rfl
  simp only [e]
  exact b

lemma fq_ae : ∀ᵐ v : E4R, ∀ j, fq v j ≠ 0 := by
  have b : ∀ᵐ y : Fin 4 → ℝ, ∀ j, y j ≠ 0 := ae_ne
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin 4)).quasiMeasurePreserving.ae b] with v hv j
  exact mul_ne_zero (by positivity) (hv j)

section lim
variable {S : ℕ → Z4 → ℝ} {a : ℕ → ℝ} {K : (Fin 4 → ℝ) → ℝ} (H : LimK S a K)
include H

/-- **The limit.** -/
theorem LimK.fou_lim (W : 𝓢(E4R, ℂ)) (hW : HasCompactSupport W) :
    Tendsto (fun n => (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (a n) x)) / (Fh (S n) (ax1 (a n)) : ℂ)) atTop (𝓝 (∫ v, W v * (K (fq v) : ℂ))) := by
  obtain ⟨R0, hR0⟩ := hW.isBounded.exists_norm_le
  set R := 2 * Real.pi * max R0 0 with hR
  have e : ∀ n, (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (pe (a n) x)) / (Fh (S n) (ax1 (a n)) : ℂ) = ∫ v, W v * (Kn (S n) (a n) (fq v) : ℂ) := fun n => by
    rw [(fou_sum (H.fld n) W (a n)).tsum_eq, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [Kn, Complex.ofReal_div]; ring
  simp only [e]
  obtain ⟨B, hB⟩ := hW.exists_bound_of_continuous W.continuous
  refine tendsto_integral_filter_of_dominated_convergence (fun v => B * (pb (fq v) * ((1 + R ^ 2) / 20) ^ 4)) (Eventually.of_forall fun n => ?_) ?_ ((pb_fq.mul_const _).const_mul _) ?_
  · refine Continuous.aestronglyMeasurable ?_
    have c : Continuous fun v => Kn (S n) (a n) (fq v) := by
      unfold Kn
      refine ((Fh_cont (H.fld n)).comp ?_).div_const _
      have := fun l => (continuous_apply l).comp fq_cont
      exact continuous_pi fun l => continuous_const.mul (this l)
    exact W.continuous.mul (Complex.continuous_ofReal.comp c)
  · filter_upwards [ev_small H.lim0 1 1 one_pos, ev_small H.lim0 R 1 one_pos] with n h1 h2
    filter_upwards [fq_ae] with v hv
    have B0 := (norm_nonneg _).trans (hB v)
    by_cases z : W v = 0
    · rw [z, zero_mul, norm_zero]; exact mul_nonneg B0 (mul_nonneg (pb_nonneg _) (by positivity))
    · have vR : ∀ j, |fq v j| ≤ R := fun j => by
        have a1 := (PiLp.norm_apply_le v j).trans ((hR0 v (subset_tsupport _ z)).trans (le_max_left R0 0))
        unfold fq
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        exact mul_le_mul_of_nonneg_left a1 (by positivity)
      have k0 : 0 ≤ Kn (S n) (a n) (fq v) := div_nonneg (Fh_nonneg (H.fld n) _) (Fh_nonneg (H.fld n) _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg k0]
      exact mul_le_mul (hB v) (Kn_dom (H.fld n) (H.pos n) (H.apos n) (by linarith) hv vR h2) k0 B0
  · filter_upwards [fq_ae] with v hv
    have : fq v ≠ 0 := fun h => hv 0 (by rw [h]; rfl)
    exact ((Complex.continuous_ofReal.tendsto _).comp (H.lim _ this)).const_mul _

/-- The limit function is invariant under rotations. -/
lemma LimK.K_rot (A : E4R ≃ₗᵢ[ℝ] E4R) (v : E4R) : K (fq (A v)) = K (fq v) := by
  by_cases h : v = 0
  · rw [h, map_zero]
  have nz : ∀ v : E4R, v ≠ 0 → fq v ≠ 0 := fun v h k => h (by
    ext i
    have : 2 * Real.pi * v i = 0 := congrFun k i
    exact (mul_eq_zero.1 this).resolve_left (by positivity))
  have sq : ∀ v : E4R, ∑ i, fq v i ^ 2 = (2 * Real.pi) ^ 2 * ‖v‖ ^ 2 := fun v => by
    rw [EuclideanSpace.real_norm_sq_eq, mul_sum]; exact sum_congr rfl fun i _ => by unfold fq; ring
  rw [H.radial (nz _ h), H.radial (nz _ fun k => h (by simpa using k)), sq, sq, LinearIsometryEquiv.norm_map]

/-- The rotated function. -/
noncomputable def srot (A : E4R ≃ₗᵢ[ℝ] E4R) (W : 𝓢(E4R, ℂ)) : 𝓢(E4R, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv W

omit H in
lemma srot_inv (A : E4R ≃ₗᵢ[ℝ] E4R) (W : 𝓢(E4R, ℂ)) (y : E4R) : (𝓕⁻ (srot A W)) y = (𝓕⁻ W) (A y) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  exact Real.fourierInv_comp_linearIsometry A W y

/-- **Rotations do not change the limit.** -/
theorem LimK.fou_rot (A : E4R ≃ₗᵢ[ℝ] E4R) (W : 𝓢(E4R, ℂ)) (hW : HasCompactSupport W) :
    Tendsto (fun n => (∑' x : Z4, (S n x : ℂ) * (𝓕⁻ W) (A (pe (a n) x))) / (Fh (S n) (ax1 (a n)) : ℂ)) atTop (𝓝 (∫ v, W v * (K (fq v) : ℂ))) := by
  have h := H.fou_lim (srot A W) (hW.comp_homeomorph A.toHomeomorph)
  simp only [srot_inv] at h
  convert h using 2
  rw [← A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [H.K_rot]
  rfl

end lim
end RealTime.Gap
