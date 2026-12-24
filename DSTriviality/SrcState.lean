module

public import DSTriviality.Wells
public import DSTriviality.IsingNewman
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.Covariance

/-!
# Finite spin systems in a source

`st ρ K h` is the probability measure on `ι → ℝ` with density proportional to `exp(½ ∑ K_xy φ_x φ_y + ∑ h_x φ_x)` with respect to `∏ ρ(dφ_x)`.
The diagonal of `K` may have any sign: `st_shift` moves a multiple of `∑ φ_x²` into the single-site law.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑ h_x φ_x`. -/
def lin (h φ : ι → ℝ) : ℝ := ∑ i, h i * φ i

@[fun_prop] lemma lin_meas (h : ι → ℝ) : Measurable (lin h) := by unfold lin; fun_prop
@[fun_prop] lemma lin_cont (h : ι → ℝ) : Continuous (lin h) := by unfold lin; fun_prop

lemma lin_add (h k φ : ι → ℝ) : lin (h + k) φ = lin h φ + lin k φ := by
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma lin_smul (s : ℝ) (h φ : ι → ℝ) : lin (s • h) φ = s * lin h φ := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The state with couplings `K` in the source `h`. -/
noncomputable def st (ρ : Measure ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : Measure (ι → ℝ) := (free ι ρ).tilted fun φ => pair K φ + lin h φ

lemma lin_le (h φ : ι → ℝ) : |lin h φ| ≤ (∑ i, |h i|) * (1 + nsq φ) := by
  unfold lin
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := sq_le_nsq φ i
  rw [← sq_abs] at this
  nlinarith [sq_nonneg (|φ i| - 1), abs_nonneg (φ i)]

lemma tm_exp_lin (K : Matrix ι ι ℝ) (h : ι → ℝ) : Tm (nsq (ι := ι)) fun φ => exp (pair K φ + lin h φ) := by
  refine ⟨((measurable_pair K).add (lin_meas h)).exp, exp (∑ i, |h i|), (∑ i, ∑ j, |K i j|) + ∑ i, |h i|, (exp_pos _).le, by positivity, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := (le_abs_self _).trans (pair_bound K φ)
  have h2 := (le_abs_self _).trans (lin_le h φ)
  linarith

lemma tm_lin (h : ι → ℝ) : Tm (nsq (ι := ι)) (lin h) := by
  unfold lin
  exact Tm.sum nsq_nonneg _ fun i => (Tm.const _).mul (tm_coord i)

lemma exp_int {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : Integrable (fun φ => exp (pair K φ + lin h φ)) (free ι ρ) :=
  Tm.int (nsq_int hρ) (tm_exp_lin K h)

lemma free_ne {ρ : Measure ℝ} (hρ : Law ρ) : NeZero (free ι ρ) := by
  have := hρ.fin
  refine ⟨?_⟩
  rw [Ne, ← Measure.measure_univ_eq_zero, Measure.pi_univ, Finset.prod_eq_zero_iff]
  rintro ⟨_, _, h⟩
  exact hρ.ne (Measure.measure_univ_eq_zero.1 h)

lemma st_prob {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : IsProbabilityMeasure (st ρ K h) := by
  have := free_ne (ι := ι) hρ
  exact isProbabilityMeasure_tilted (exp_int hρ K h)

/-- Functions of Gaussian growth are integrable in every state. -/
lemma st_gauss {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ) : Integrable (fun φ => exp (c * nsq φ)) (st ρ K h) := by
  unfold st
  rw [integrable_tilted_iff (exp_int hρ K h)]
  simp only [smul_eq_mul]
  refine Tm.int (nsq_int hρ) ((tm_exp_lin K h).mul ?_)
  refine ⟨by fun_prop, 1, |c|, zero_le_one, abs_nonneg _, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), one_mul]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (nsq_nonneg φ))

lemma st_int {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : Integrable f (st ρ K h) :=
  Tm.int (st_gauss hρ K h) hf

lemma st_memLp {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : MemLp f 2 (st ρ K h) := by
  refine (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).2 ?_
  exact st_int hρ K h (hf.pow 2)

/-- A source in the direction `k` tilts the state. -/
lemma st_tilt {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h k : ι → ℝ) : (st ρ K h).tilted (lin k) = st ρ K (h + k) := by
  unfold st
  rw [tilted_tilted (exp_int hρ K h)]
  congr 1
  ext φ
  simp only [Pi.add_apply, lin_add]; ring

/-! ### Moving the diagonal into the single-site law -/

/-- The law `exp(-C x²) ρ(dx)`. -/
noncomputable def sh (C : ℝ) (ρ : Measure ℝ) : Measure ℝ := ρ.withDensity fun x => ENNReal.ofReal (exp (-(C * x ^ 2)))

lemma sh_law {ρ : Measure ℝ} (hρ : Law ρ) (C : ℝ) : Law (sh C ρ) := by
  have := hρ.fin
  have i0 : ∀ c : ℝ, Integrable (fun x : ℝ => exp (-(C * x ^ 2)) * exp (c * x ^ 2)) ρ := fun c => (hρ.gauss (c - C)).congr (ae_of_all _ fun x => by
    dsimp only; rw [← exp_add]; congr 1; ring)
  have mf : Measurable fun x : ℝ => ENNReal.ofReal (exp (-(C * x ^ 2))) := by fun_prop
  refine ⟨?_, fun h => hρ.ne ?_, ⟨measurable_neg, ?_⟩, fun c => ?_⟩
  · refine isFiniteMeasure_withDensity_ofReal ?_
    have := (i0 0).2
    simpa using this
  · have := withDensity_absolutelyContinuous' (μ := ρ) mf.aemeasurable (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (exp_pos _)).ne')
    change ρ ≪ sh C ρ at this
    rw [h] at this
    exact Measure.absolutelyContinuous_zero_iff.1 this
  · ext s hs
    rw [Measure.map_apply measurable_neg hs]
    unfold sh
    rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs, ← hρ.even.setLIntegral_comp_preimage hs mf]
    refine lintegral_congr fun x => by simp
  · unfold sh
    rw [integrable_withDensity_iff_integrable_smul' mf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (i0 c).congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le]

/-- The product of laws with a density. -/
lemma free_wd {μ : Measure ℝ} [SigmaFinite μ] {v : ℝ → ℝ} (vi : Integrable (fun x => exp (v x)) μ) :
    free ι (μ.withDensity fun x => ENNReal.ofReal (exp (v x))) = (free ι μ).withDensity fun φ => ENNReal.ofReal (exp (∑ i, v (φ i))) := by
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (exp (v x))) := isFiniteMeasure_withDensity_ofReal vi.2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  set g : ι → ℝ → ℝ := fun i => (s i).indicator fun x : ℝ => exp (v x) with hg
  have g0 : ∀ i x, 0 ≤ g i x := fun i x => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have gi : ∀ i, Integrable (g i) μ := fun i => vi.indicator (hs i)
  have e : ∀ φ : ι → ℝ, (Set.univ.pi s).indicator (fun φ : ι → ℝ => ENNReal.ofReal (exp (∑ i, v (φ i)))) φ = ENNReal.ofReal (∏ i, g i (φ i)) := fun φ => by
    by_cases h : φ ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      have : ∀ i, g i (φ i) = exp (v (φ i)) := fun i => Set.indicator_of_mem (h i (Set.mem_univ i)) _
      simp only [this]
      rw [← exp_sum]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (φ i) = 0 from Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (μ := fun _ : ι => μ) gi) (ae_of_all _ fun φ => Finset.prod_nonneg fun i _ => g0 i _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) g, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (g0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (gi i) (ae_of_all _ (g0 i)), withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  rw [hg]
  by_cases h : x ∈ s i
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, ENNReal.ofReal_zero]

lemma free_sh {ρ : Measure ℝ} (hρ : Law ρ) (C : ℝ) : free ι (sh C ρ) = (free ι ρ).withDensity fun φ => ENNReal.ofReal (exp (-(C * nsq φ))) := by
  have := hρ.fin
  unfold sh
  rw [free_wd (v := fun x => -(C * x ^ 2)) (by simpa using hρ.gauss (-C))]
  congr 1
  ext φ
  congr 2
  unfold nsq; rw [Finset.sum_neg_distrib, Finset.mul_sum]

lemma wd_tilted {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ] {g f : E → ℝ} (hg : Measurable g) (hf : Measurable f) :
    (μ.withDensity fun x => ENNReal.ofReal (exp (g x))).tilted f = μ.tilted fun x => g x + f x := by
  unfold Measure.tilted
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  have e : ∫ x, exp (f x) ∂(μ.withDensity fun x => ENNReal.ofReal (exp (g x))) = ∫ x, exp (g x + f x) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le, exp_add]
  rw [e]
  congr 1
  ext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, exp_add, mul_div_assoc]

lemma pair_diag (K : Matrix ι ι ℝ) (c : ℝ) (φ : ι → ℝ) : pair (K + c • (1 : Matrix ι ι ℝ)) φ = pair K φ + c / 2 * nsq φ := by
  rw [pair_add_smul]
  have : pair (1 : Matrix ι ι ℝ) φ = 1 / 2 * nsq φ := by
    unfold pair nsq
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.one_apply, sq]
  rw [this]; ring

lemma st_shift {ρ : Measure ℝ} (hρ : Law ρ) (C : ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : st ρ K h = st (sh C ρ) (K + (2 * C) • (1 : Matrix ι ι ℝ)) h := by
  have := hρ.fin
  unfold st
  rw [free_sh hρ, wd_tilted (g := fun φ => -(C * nsq φ)) (f := fun φ => pair (K + (2 * C) • (1 : Matrix ι ι ℝ)) φ + lin h φ) (by unfold nsq; fun_prop) ((measurable_pair _).add (lin_meas h))]
  congr 1
  ext φ
  rw [pair_diag]; ring

/-- All entries become non-negative after a shift. -/
lemma shift_nonneg {K : Matrix ι ι ℝ} (hK : ∀ x y, x ≠ y → 0 ≤ K x y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D, C ≤ D → ∀ x y, 0 ≤ (K + (2 * D) • (1 : Matrix ι ι ℝ)) x y := by
  refine ⟨∑ x, |K x x|, by positivity, fun D hD x y => ?_⟩
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    have h1 := Finset.single_le_sum (f := fun x => |K x x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 := neg_abs_le (K x x)
    have h3 := abs_nonneg (K x x)
    linarith
  · simpa using hK x y h

/-! ### Products of states -/

lemma tilted_prod {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν] {f : E → ℝ} {g : F → ℝ}
    (hf : Measurable f) (hg : Measurable g) : (μ.tilted f).prod (ν.tilted g) = (μ.prod ν).tilted fun e => f e.1 + g e.2 := by
  unfold Measure.tilted
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  ext e
  have : ∫ e, exp (f e.1 + g e.2) ∂μ.prod ν = (∫ x, exp (f x) ∂μ) * ∫ y, exp (g y) ∂ν := by
    simp only [exp_add]
    exact integral_prod_mul (fun x => exp (f x)) fun y => exp (g y)
  rw [this, ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)), exp_add, div_mul_div_comm]

lemma integral_tilted_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ} (h : 0 ≤ ∫ e, g e * exp (f e) ∂μ) : 0 ≤ ∫ e, g e ∂(μ.tilted f) := by
  rw [integral_tilted]
  have : ∀ e, (exp (f e) / ∫ x, exp (f x) ∂μ) • g e = (g e * exp (f e)) / ∫ x, exp (f x) ∂μ := fun e => by rw [smul_eq_mul]; ring
  simp only [this]
  rw [integral_div]
  exact div_nonneg h (integral_nonneg fun _ => (exp_pos _).le)

end DSTriviality.Src
