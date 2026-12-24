module

public import DSTriviality.LySrc
public import DSTriviality.IsingNewman

/-!
# Lee and Yang: `φ⁴` and Ising laws

`LY ρ`: for spins with single-site law `ρ` and non-negative couplings between different sites, the Laplace transform has no zeros where all sources have positive real part.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour
open LeeYang (one one_nonneg)

universe u

/-- **The Lee-Yang property** of a single-site law. -/
def LY (ρ : Measure ℝ) : Prop := ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ), (∀ x y, x ≠ y → 0 ≤ K x y) → NZ (st ρ K 0)

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

lemma one_le (φ : ι → ℝ) : one φ ≤ Fintype.card ι + nsq φ := by
  have : (Fintype.card ι : ℝ) = ∑ _i : ι, 1 := by simp
  unfold LeeYang.one nsq
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs (φ i)]
  nlinarith [sq_nonneg (|φ i| - 1), abs_nonneg (φ i)]

lemma st_one {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ) : Integrable (fun φ => Real.exp (c * one φ)) (st ρ K h) := by
  refine ((st_gauss hρ K h |c|).const_mul (Real.exp (|c| * Fintype.card ι))).mono' ((one_meas.const_mul c).exp.aestronglyMeasurable) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (one_nonneg φ)
  have h2 := mul_le_mul_of_nonneg_left (one_le φ) (abs_nonneg c)
  linarith

/-! ## `φ⁴` -/

lemma dens_int4 {l : ℝ} (hl : 0 < l) (mu : ℝ) : Integrable (fun s : ℝ => Real.exp (-(l * s ^ 4 + 1 / 2 * mu * s ^ 2))) := by
  have h := (phi4_law hl mu).gauss 0
  unfold phi4 at h
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, zero_mul, Real.exp_zero, smul_eq_mul, mul_one]

/-- The product of `φ⁴` laws has a density. -/
lemma free_phi4 {l : ℝ} (hl : 0 < l) (mu : ℝ) : free ι (phi4 l mu) = volume.withDensity fun φ : ι → ℝ => ENNReal.ofReal (Real.exp (∑ i, -(l * φ i ^ 4 + 1 / 2 * mu * φ i ^ 2))) := by
  unfold phi4
  rw [free_wd (v := fun s => -(l * s ^ 4 + 1 / 2 * mu * s ^ 2)) (dens_int4 hl mu)]
  rfl

lemma st_wd {l : ℝ} (hl : 0 < l) (mu : ℝ) (K : Matrix ι ι ℝ) :
    st (phi4 l mu) K 0 = ENNReal.ofReal (∫ φ, weight (fun _ => 4 * l) (fun _ => mu) K φ)⁻¹ • wd (weight (fun _ => 4 * l) (fun _ => mu) K) := by
  have m1 : Measurable fun φ : ι → ℝ => ∑ i, -(l * φ i ^ 4 + 1 / 2 * mu * φ i ^ 2) := by fun_prop
  have m2 : Measurable (weight (fun _ => 4 * l) (fun _ => mu) K : (ι → ℝ) → ℝ) := by unfold weight site PhiFour.pair; fun_prop
  have m3 : Measurable fun φ : ι → ℝ => PhiFour.pair K φ + lin 0 φ := (measurable_pair _).add (lin_meas _)
  have e : ∀ φ : ι → ℝ, Real.exp (∑ i, -(l * φ i ^ 4 + 1 / 2 * mu * φ i ^ 2)) * Real.exp (PhiFour.pair K φ + lin 0 φ) = weight (fun _ => 4 * l) (fun _ => mu) K φ := fun φ => by
    unfold weight site
    rw [← Real.exp_add, ← Finset.sum_neg_distrib]
    congr 1
    have : lin 0 φ = 0 := by unfold lin; simp
    rw [this, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have z : ∫ φ, Real.exp (PhiFour.pair K φ + lin 0 φ) ∂free ι (phi4 l mu) = ∫ φ, weight (fun _ => 4 * l) (fun _ => mu) K φ := by
    rw [free_phi4 hl, integral_withDensity_eq_integral_toReal_smul m1.exp.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, e]
  have p := part_pos (b := fun _ : ι => mu) (lam := fun _ : ι => 4 * l) (fun _ => by positivity) K
  unfold st Measure.tilted
  rw [z, free_phi4 hl, ← withDensity_mul _ m1.exp.ennreal_ofReal (m3.exp.div_const _).ennreal_ofReal]
  unfold wd
  rw [← withDensity_smul _ m2.ennreal_ofReal]
  congr 1
  ext φ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_pos.2 p).le, ← e φ]
  congr 1; ring

lemma st_avg {l : ℝ} (hl : 0 < l) (mu : ℝ) (K : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ∫ φ, f φ ∂st (phi4 l mu) K 0 = avg (fun _ => 4 * l) (fun _ => mu) K f := by
  have p := part_pos (b := fun _ : ι => mu) (lam := fun _ : ι => 4 * l) (fun _ => by positivity) K
  have m2 : Measurable (weight (fun _ => 4 * l) (fun _ => mu) K : (ι → ℝ) → ℝ) := by unfold weight site PhiFour.pair; fun_prop
  have w : ∀ φ : ι → ℝ, 0 ≤ weight (fun _ => 4 * l) (fun _ => mu) K φ := fun φ => (Real.exp_pos _).le
  rw [st_wd hl, integral_smul_measure, wd_intr w m2, ENNReal.toReal_ofReal (inv_pos.2 p).le, smul_eq_mul]
  unfold avg
  rw [inv_mul_eq_div]

/-- A state depends only on the symmetric part of the couplings. -/
lemma st_symm (ρ : Measure ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : st ρ K h = st ρ (Matrix.of fun x y => (K x y + K y x) / 2) h := by
  have : ∀ φ : ι → ℝ, PhiFour.pair (Matrix.of fun x y => (K x y + K y x) / 2) φ = PhiFour.pair K φ := fun φ => by
    have c : ∑ i, ∑ j, K j i * φ i * φ j = ∑ i, ∑ j, K i j * φ i * φ j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e : ∑ i, ∑ j, (Matrix.of fun x y => (K x y + K y x) / 2) i j * φ i * φ j = 1 / 2 * (∑ i, ∑ j, K i j * φ i * φ j + ∑ i, ∑ j, K j i * φ i * φ j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.of_apply]; ring
    unfold PhiFour.pair
    rw [e, c]; ring
  unfold st
  simp only [this]

/-- **`φ⁴` laws have the Lee-Yang property.** -/
theorem ly_phi4 {l : ℝ} (hl : 0 < l) (mu : ℝ) : LY.{u} (phi4 l mu) := fun ι _ _ K hK => by
  obtain ⟨C, C0, hC⟩ := shift_nonneg hK
  have hρ := phi4_law hl mu
  rw [st_shift hρ C, sh_phi4, st_symm, st_wd hl]
  set K' : Matrix ι ι ℝ := Matrix.of fun x y => ((K + (2 * C) • (1 : Matrix ι ι ℝ)) x y + (K + (2 * C) • (1 : Matrix ι ι ℝ)) y x) / 2
  have p := part_pos (b := fun _ : ι => mu + 2 * C) (lam := fun _ : ι => 4 * l) (fun _ => by positivity) K'
  have nz := nz_weight (lam := fun _ : ι => 4 * l) (b := fun _ => mu + 2 * C) (fun _ => by positivity) (J := K')
    (fun x y => by have := hC C le_rfl x y; have := hC C le_rfl y x; simp only [K', Matrix.of_apply]; positivity)
    (by ext x y; simp only [K', Matrix.transpose_apply, Matrix.of_apply]; ring)
  intro h hh
  unfold Zc
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 p).le]
  exact smul_ne_zero (inv_pos.2 p).ne' (nz h hh)

/-! ## Ising -/

lemma tame_cos (h : ι → ℂ) : Tame fun φ : ι → ℝ => (Complex.exp (cl h φ)).re := by
  refine ⟨Complex.measurable_re.comp (cl_cont h).cexp.measurable, Real.exp (∑ i, ‖h i‖ * Fintype.card ι), ∑ i, ‖h i‖, (Real.exp_pos _).le, fun φ => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_cl h φ).trans ?_))
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_left (one_le φ) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (h i))
  linarith

lemma tame_sin (h : ι → ℂ) : Tame fun φ : ι → ℝ => (Complex.exp (cl h φ)).im := by
  refine ⟨Complex.measurable_im.comp (cl_cont h).cexp.measurable, Real.exp (∑ i, ‖h i‖ * Fintype.card ι), ∑ i, ‖h i‖, (Real.exp_pos _).le, fun φ => ?_⟩
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_cl h φ).trans ?_))
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_left (one_le φ) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (h i))
  linarith

lemma st_ev (ρ : Measure ℝ) (K : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ∫ φ, f φ ∂st ρ K 0 = ev ρ K f := by
  rw [st_val]
  unfold ev
  have : ∀ φ : ι → ℝ, lin 0 φ = 0 := fun φ => by unfold lin; simp
  simp only [this, add_zero]

/-- `φ⁴` states with deep wells converge to Ising states. -/
lemma st_lim (K : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (fc : Continuous f) (hf : Tame f) :
    Tendsto (fun n : ℕ => ∫ φ, f φ ∂st (phi4 (n + 1) (-4 * (n + 1))) K 0) atTop (𝓝 (∫ φ, f φ ∂st (ising 1) K 0)) := by
  rw [st_ev]
  have t : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ((_root_.DSTriviality.LeeYang.avg_lim K fc hf).comp t).congr fun n => ?_
  exact (st_avg (by positivity) _ K f).symm

/-- **The Ising law has the Lee-Yang property.** -/
theorem ly_ising : LY.{u} (ising 1) := fun ι _ _ K hK => by
  have hi := ising_law 1
  have hn : ∀ n : ℕ, Law (phi4 (n + 1) (-4 * (n + 1))) := fun n => phi4_law (by positivity) _
  have := st_prob hi K 0
  refine NZ.lim (μ := fun n : ℕ => st (phi4 (n + 1) (-4 * (n + 1))) K 0) (st_one hi K 0) (.of_forall fun n => st_one (hn n) K 0) (.of_forall fun n => ly_phi4 (by positivity) _ ι K hK)
    (fun C => ?_) fun h => ?_
  · have hc : Continuous fun φ : ι → ℝ => Real.exp ((∑ _i : ι, |C|) * one φ) := by unfold LeeYang.one; fun_prop
    have ht : Tame fun φ : ι → ℝ => Real.exp ((∑ _i : ι, |C|) * one φ) := by
      refine ⟨hc.measurable, Real.exp ((∑ _i : ι, |C|) * Fintype.card ι), ∑ _i : ι, |C|, (Real.exp_pos _).le, fun φ => ?_⟩
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (one_le φ) (by positivity))
    refine ⟨∫ φ, Real.exp ((∑ _i : ι, |C|) * one φ) ∂st (ising 1) K 0 + 1, ?_⟩
    filter_upwards [(st_lim K hc ht).eventually_le_const (lt_add_one _)] with n hb h hh
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun φ => (Real.exp_pos _).le) (st_one (hn n) K 0 _) (ae_of_all _ fun φ => ?_)) hb
    refine Real.exp_le_exp.2 (((le_abs_self _).trans (lin_one h φ)).trans ?_)
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => (hh i).trans (le_abs_self C)) (one_nonneg φ)
  · have ri : ∀ {ρ : Measure ℝ}, Law ρ → Zc (st ρ K 0) h = ((∫ φ, (Complex.exp (cl h φ)).re ∂st ρ K 0 : ℝ) : ℂ) + ((∫ φ, (Complex.exp (cl h φ)).im ∂st ρ K 0 : ℝ) : ℂ) * Complex.I := fun hρ => by
      unfold Zc
      exact (integral_re_add_im (𝕜 := ℂ) (cl_int1 (st_one hρ K 0) h)).symm
    rw [ri hi]
    simp only [ri (hn _)]
    refine Tendsto.add ?_ (Tendsto.mul_const _ ?_)
    · exact (Complex.continuous_ofReal.tendsto _).comp (st_lim K (Complex.continuous_re.comp (cl_cont h).cexp) (tame_cos h))
    · exact (Complex.continuous_ofReal.tendsto _).comp (st_lim K (Complex.continuous_im.comp (cl_cont h).cexp) (tame_sin h))

end DSTriviality.Src
