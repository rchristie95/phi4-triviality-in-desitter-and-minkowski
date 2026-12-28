import FixedCoupling.RgPoly

/-!
# Elementary parts of the section `sec:convex` of `notes/small_coupling_revised.tex`

* `conv_affine_cube_four`, `conv_affine_lattice_four`: the mean square of an affine function on a cube in
  dimension four is at least `1/13` of the square of its maximum. DIFFERENCE: none; the general forms hold in every
  dimension `d` with `1/(1+3d)`. The lattice cube has `R ≥ 1` points on each side.
* `conv_q_C2`, `conv_q_deriv`, `conv_q1_deriv`, `conv_q_convex`, `conv_q_mono`, `conv_q_le_pow`, `conv_q_out`,
  `conv_q_ratio_anti`, `conv_q_ratio`, `conv_q_ratio_far`: `x⁴` continued beyond `M` by its second-order Taylor
  polynomial (first item in the proof of `prop:A`). DIFFERENCE: the text assumes `M ≫ u₀`; `M ≥ 2 u₀` is enough for `11/16`,
  and the bound beyond `M` is proved directly, since `6 u₀²/M² ≤ 11/16` would need `M ≥ 2.96 u₀`. The common factor
  `𝔤/4` is left out.
* `conv_schur`, `conv_schur_form`: Schur's test, and the form used in the proof of `prop:B`. DIFFERENCE: the kernel
  bound and the bound on its integral are hypotheses; they are not proved here for the covariance `C'`.
* `conv_boot`, `conv_boot_strict`, `conv_boot_sup`: the continuity argument in `t` in the proof of `prop:B`. DIFFERENCE:
  abstract. The hypotheses are explicit: `C ≥ 1`, `4 B ≤ 1`, `2 A < 1`, start at most `2 A`, continuity. The text has them for
  small `a`. The inequality `v ≤ A + B (v + v^C)` for the field theory is a hypothesis.
* `conv_combine`, `conv_close`, `conv_propA`: `prop:A` as a lemma on measures. DIFFERENCE: abstract. The domination
  `dom` (`dom`), the equality of the densities on `𝒦` (`hF`) and the rarity of the two events (`hd`) are hypotheses, and
  the result is `4 e`, `2 e` in terms of `e`, not `e^{-c T_D²}`. Total variation distance means the supremum over measurable
  sets.
* `conv_simplex_path`, `conv_simplices`: each bond has total weight one, as a sum over cubes and simplices. DIFFERENCE:
  the volume `1/d!` enters as a weight here. `RgConv8` has the statement for the interpolating function itself.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Rg

/-! ### Affine functions on cubes -/

section Affine

variable {ι : Type*} [Fintype ι]

/-- Abstract form: independent centred coordinates `X i` with `r i ^ 2 ≤ 3 Var (X i)`. -/
lemma conv_affine_abs {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (X : ∀ i, Ω i → ℝ) (hX : ∀ i, MemLp (X i) 2 (μ i))
    (h0 : ∀ i, ∫ x, X i x ∂μ i = 0) (r : ι → ℝ) 
    (hr : ∀ i, r i ^ 2 ≤ 3 * ∫ x, X i x ^ 2 ∂μ i) (a : ℝ) (b : ι → ℝ) :
    (|a| + ∑ i, |b i| * r i) ^ 2
      ≤ (1 + 3 * Fintype.card ι) * ∫ x, (a + ∑ i, b i * X i (x i)) ^ 2 ∂Measure.pi μ := by
  have hbX : ∀ i, MemLp (fun x => b i * X i x) 2 (μ i) := fun i => (hX i).const_mul _
  have hc : ∀ i, MemLp (fun x : ∀ i, Ω i => b i * X i (x i)) 2 (Measure.pi μ) := fun i =>
    (hbX i).comp_measurePreserving (measurePreserving_eval μ i)
  have hS : MemLp (fun x : ∀ i, Ω i => ∑ i, b i * X i (x i)) 2 (Measure.pi μ) :=
    memLp_finsetSum _ fun i _ => hc i
  have hu : MemLp (fun x : ∀ i, Ω i => a + ∑ i, b i * X i (x i)) 2 (Measure.pi μ) :=
    (memLp_const a).add hS
  have m0 : ∀ i, ∫ x : ∀ i, Ω i, b i * X i (x i) ∂Measure.pi μ = 0 := fun i => by
    have := integral_comp_eval (μ := μ) (i := i) (f := fun y => b i * X i y) (hbX i).aestronglyMeasurable
    rw [this, integral_const_mul, h0, mul_zero]
  have mS : ∫ x : ∀ i, Ω i, ∑ i, b i * X i (x i) ∂Measure.pi μ = 0 := by
    rw [integral_finsetSum _ fun i _ => (hc i).integrable one_le_two]
    exact sum_eq_zero fun i _ => m0 i
  have mu : ∫ x : ∀ i, Ω i, a + ∑ i, b i * X i (x i) ∂Measure.pi μ = a := by
    rw [integral_add (integrable_const a) (hS.integrable one_le_two), mS]; simp
  have V1 : ∀ i, Var[fun x => b i * X i x; μ i] = b i ^ 2 * ∫ x, X i x ^ 2 ∂μ i := fun i => by
    rw [variance_const_mul, variance_eq_sub (hX i), h0]; simp
  have V2 := variance_sum_pi (μ := μ) (X := fun i x => b i * X i x) hbX
  have V3 : Var[fun x : ∀ i, Ω i => a + ∑ i, b i * X i (x i); Measure.pi μ]
      = ∑ i, b i ^ 2 * ∫ x, X i x ^ 2 ∂μ i := by
    rw [variance_const_add hS.aestronglyMeasurable, ← sum_congr rfl fun i _ => V1 i, ← V2]
    congr 1; ext x; simp
  have E : ∫ x : ∀ i, Ω i, (a + ∑ i, b i * X i (x i)) ^ 2 ∂Measure.pi μ
      = a ^ 2 + ∑ i, b i ^ 2 * ∫ x, X i x ^ 2 ∂μ i := by
    have := variance_eq_sub hu
    rw [V3, mu] at this
    simp only [Pi.pow_apply] at this
    linarith
  rw [E]
  have CS : (∑ i, |b i| * r i) ^ 2 ≤ Fintype.card ι * ∑ i, (|b i| * r i) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |b i| * r i)
  have L : ∑ i, (|b i| * r i) ^ 2 ≤ 3 * ∑ i, b i ^ 2 * ∫ x, X i x ^ 2 ∂μ i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (hr i) (sq_nonneg (b i))]
  set S := ∑ i, |b i| * r i
  set W := ∑ i, b i ^ 2 * ∫ x, X i x ^ 2 ∂μ i
  have n0 : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have key : S ^ 2 ≤ 3 * Fintype.card ι * W := by nlinarith
  set n : ℝ := (Fintype.card ι : ℝ)
  have W0 : 0 ≤ W := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  rcases eq_or_lt_of_le n0 with h | h
  · rw [← h] at key ⊢
    have : S = 0 := by nlinarith [sq_nonneg S]
    rw [this]; nlinarith [sq_abs a]
  · have : 2 * |a| * S ≤ 3 * n * a ^ 2 + W := by
      have h1 : 0 ≤ (3 * n * |a| - S) ^ 2 := sq_nonneg _
      have h2 : 3 * n * (2 * |a| * S) ≤ 3 * n * (3 * n * a ^ 2 + W) := by rw [← sq_abs a]; nlinarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    nlinarith [sq_abs a]

lemma conv_abs_affine_le (a : ℝ) (b r t : ι → ℝ) (h : ∀ i, |t i| ≤ r i) :
    |a + ∑ i, b i * t i| ≤ |a| + ∑ i, |b i| * r i := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- The uniform probability measure on `[c, c + h]`. -/
noncomputable def conv_unif (h c : ℝ) : Measure ℝ :=
  ENNReal.ofReal h⁻¹ • volume.restrict (Set.Icc c (c + h))

lemma conv_unif_prob {h : ℝ} (hh : 0 < h) (c : ℝ) : IsProbabilityMeasure (conv_unif h c) := ⟨by
  simp only [conv_unif, smul_apply, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp [hh.ne']⟩

lemma conv_unif_integral {h : ℝ} (hh : 0 < h) (c : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂conv_unif h c = h⁻¹ * ∫ x in c..(c + h), f x := by
  rw [conv_unif, integral_smul_measure, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma conv_pi_unif {h : ℝ} (hh : 0 < h) (c : ι → ℝ) :
    Measure.pi (fun i => conv_unif h (c i))
      = ENNReal.ofReal (h⁻¹ ^ Fintype.card ι) • volume.restrict (Set.Icc c (fun i => c i + h)) := by
  have := fun i => conv_unif_prob hh (c i)
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  simp only [conv_unif, smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- **Affine functions on a cube of side `h` in dimension `d`**: the mean square is at least
`1 / (1 + 3 d)` of the square of the maximum. -/
theorem conv_affine_cube {h : ℝ} (hh : 0 < h) (c : ι → ℝ) (a : ℝ) (b : ι → ℝ) (y : ι → ℝ)
    (hy : y ∈ Set.Icc c (fun i => c i + h)) :
    (a + ∑ i, b i * y i) ^ 2 ≤ (1 + 3 * Fintype.card ι) *
      (h⁻¹ ^ Fintype.card ι * ∫ x in Set.Icc c (fun i => c i + h), (a + ∑ i, b i * x i) ^ 2) := by
  have := fun i => conv_unif_prob hh (c i)
  have e0 : ∀ i, ∫ x, (x - (c i + h / 2)) ∂conv_unif h (c i) = 0 := fun i => by
    rw [conv_unif_integral hh, intervalIntegral.integral_sub (by simp) (by simp)]
    simp; right; ring
  have e2 : ∀ i, ∫ x, (x - (c i + h / 2)) ^ 2 ∂conv_unif h (c i) = h ^ 2 / 12 := fun i => by
    rw [conv_unif_integral hh, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2)]
    simp; field_simp; ring
  have mem : ∀ i, MemLp (fun x => x - (c i + h / 2)) 2 (conv_unif h (c i)) := fun i => by
    refine MemLp.of_bound (by fun_prop) (h / 2) ?_
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have K := conv_affine_abs (fun i => conv_unif h (c i)) (fun i x => x - (c i + h / 2)) mem e0
    (fun _ => h / 2) (fun i => by rw [e2]; nlinarith) (a + ∑ i, b i * (c i + h / 2)) b
  have ex : ∀ x : ι → ℝ, a + ∑ i, b i * (c i + h / 2) + ∑ i, b i * (x i - (c i + h / 2))
      = a + ∑ i, b i * x i := fun x => by
    rw [add_assoc, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun i _ => by ring
  simp only [ex] at K
  rw [conv_pi_unif hh, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at K
  refine le_trans ?_ K
  rw [← ex y, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (conv_abs_affine_le _ b (fun _ => h / 2) _ fun i => ?_) 2
  rw [abs_le]; constructor <;> linarith [hy.1 i, hy.2 i]

/-- The text's statement: dimension four, constant `1/13`. -/
theorem conv_affine_cube_four {h : ℝ} (hh : 0 < h) (c : Fin 4 → ℝ) (a : ℝ) (b : Fin 4 → ℝ) (y : Fin 4 → ℝ)
    (hy : y ∈ Set.Icc c (fun i => c i + h)) :
    1 / 13 * (a + ∑ i, b i * y i) ^ 2 ≤
      h⁻¹ ^ 4 * ∫ x in Set.Icc c (fun i => c i + h), (a + ∑ i, b i * x i) ^ 2 := by
  have := conv_affine_cube hh c a b y hy
  norm_num at this ⊢
  linarith

lemma conv_sum_centered (R : ℕ) (m : ℝ) :
    ∑ k ∈ range R, ((k:ℝ) - m) = R * ((R - 1) / 2 - m) ∧
    ∑ k ∈ range R, ((k:ℝ) - m) ^ 2 = R * ((R - 1) * (2 * R - 1) / 6 - m * (R - 1) + m ^ 2) := by
  induction R with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; push_cast; constructor <;> ring

/-- **Affine functions on a lattice cube** of `R ^ d` points, `R ≥ 1`. -/
theorem conv_affine_lattice [DecidableEq ι] {R : ℕ} (hR : 0 < R) (a : ℝ) (b : ι → ℝ) (y : ι → Fin R) :
    (a + ∑ i, b i * (y i : ℝ)) ^ 2 ≤ (1 + 3 * Fintype.card ι) *
      ((R:ℝ)⁻¹ ^ Fintype.card ι * ∑ x : ι → Fin R, (a + ∑ i, b i * (x i : ℝ)) ^ 2) := by
  classical
  have R0 : (0:ℝ) < R := by exact_mod_cast hR
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let ν : Measure (Fin R) := ENNReal.ofReal (R:ℝ)⁻¹ • Measure.count
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rw [ENNReal.ofReal_inv_of_pos R0, ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (by simp [hR.ne']) (by simp)⟩
  have sing : ∀ k, ν.real {k} = (R:ℝ)⁻¹ := fun k => by
    simp [ν, Measure.real]
  have I1 : ∀ f : Fin R → ℝ, ∫ k, f k ∂ν = (R:ℝ)⁻¹ * ∑ k, f k := fun f => by
    rw [integral_fintype Integrable.of_finite, mul_sum]
    exact sum_congr rfl fun k _ => by rw [sing]; rfl
  have I2 : ∀ f : (ι → Fin R) → ℝ, ∫ x, f x ∂Measure.pi (fun _ => ν)
      = (R:ℝ)⁻¹ ^ Fintype.card ι * ∑ x, f x := fun f => by
    rw [integral_fintype Integrable.of_finite, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have : (Measure.pi fun _ : ι => ν).real {x} = (R:ℝ)⁻¹ ^ Fintype.card ι := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      simp only [← Measure.real.eq_1, sing, prod_const, card_univ]
    rw [this]; rfl
  set m : ℝ := (R - 1) / 2
  have K := conv_affine_abs (fun _ : ι => ν) (fun _ k => (k:ℝ) - m) (fun _ => MemLp.of_discrete)
    (fun _ => by
      rw [I1, Fin.sum_univ_eq_sum_range (fun k => (k:ℝ) - m), (conv_sum_centered R m).1]; simp [m])
    (fun _ => m) (fun _ => by
      rw [I1, Fin.sum_univ_eq_sum_range (fun k => ((k:ℝ) - m) ^ 2), (conv_sum_centered R m).2, inv_mul_cancel_left₀ R0.ne']

      simp only [m]; nlinarith) (a + ∑ i, b i * m) b
  have ex : ∀ x : ι → Fin R, a + ∑ i, b i * m + ∑ i, b i * ((x i : ℝ) - m)
      = a + ∑ i, b i * (x i : ℝ) := fun x => by
    rw [add_assoc, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun i _ => by ring
  simp only [ex] at K
  rw [I2] at K
  refine le_trans ?_ K
  rw [← ex y, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (conv_abs_affine_le _ b (fun _ => m) _ fun i => ?_) 2
  have h1 : ((y i : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast (y i).2
  have h2 : (0:ℝ) ≤ ((y i : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> simp only [m] <;> linarith

theorem conv_affine_lattice_four {R : ℕ} (hR : 0 < R) (a : ℝ) (b : Fin 4 → ℝ) (y : Fin 4 → Fin R) :
    1 / 13 * (a + ∑ i, b i * (y i : ℝ)) ^ 2 ≤
      (R:ℝ)⁻¹ ^ 4 * ∑ x : Fin 4 → Fin R, (a + ∑ i, b i * (x i : ℝ)) ^ 2 := by
  have := conv_affine_lattice hR a b y
  norm_num at this ⊢
  linarith

end Affine

/-! ### The quartic continued by its second-order Taylor polynomial -/

section Quartic

/-- The point of `[-M, M]` next to `x`. -/
noncomputable def conv_cl (M x : ℝ) : ℝ := max (-M) (min x M)

/-- `x⁴` on `[-M, M]`, continued by the second-order Taylor polynomial at the end point. -/
noncomputable def conv_q (M x : ℝ) : ℝ :=
  conv_cl M x ^ 4 + 4 * conv_cl M x ^ 3 * (x - conv_cl M x) + 6 * conv_cl M x ^ 2 * (x - conv_cl M x) ^ 2

/-- First derivative of `conv_q`. -/
noncomputable def conv_q1 (M x : ℝ) : ℝ := 4 * conv_cl M x ^ 3 + 12 * conv_cl M x ^ 2 * (x - conv_cl M x)

lemma conv_cl_mid {M x : ℝ} (h : |x| ≤ M) : conv_cl M x = x := by
  have := abs_le.1 h; rw [conv_cl, min_eq_left this.2, max_eq_right this.1]
lemma conv_cl_right {M x : ℝ} (hM : 0 ≤ M) (h : M ≤ x) : conv_cl M x = M := by
  rw [conv_cl, min_eq_right h, max_eq_right (by linarith)]
lemma conv_cl_left {M x : ℝ} (hM : 0 ≤ M) (h : x ≤ -M) : conv_cl M x = -M := by
  rw [conv_cl, min_eq_left (by linarith), max_eq_left h]

lemma conv_q_mid {M x : ℝ} (h : |x| ≤ M) : conv_q M x = x ^ 4 := by rw [conv_q, conv_cl_mid h]; ring

/-- The formula of the text for the continuation. -/
lemma conv_q_out {M x : ℝ} (hM : 0 ≤ M) (h : M ≤ |x|) :
    conv_q M x = 6 * M ^ 2 * x ^ 2 - 8 * M ^ 3 * |x| + 3 * M ^ 4 := by
  rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at h ⊢
  · rw [conv_q, conv_cl_right hM h]; ring
  · rw [conv_q, conv_cl_left hM (by linarith)]; ring

/-- A function that is a common quadratic expansion up to a cubic error is differentiable. -/
lemma conv_hasDeriv_of_sq {f : ℝ → ℝ} {f' x C : ℝ} (h : ∀ y, |y - x| ≤ 1 → |f y - f x - f' * (y - x)| ≤ C * (y - x) ^ 2) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_isLittleO]
  have A : (fun y => f y - f x - (y - x) • f') =O[nhds x] fun y => (y - x) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    have := h y (by simpa [Real.dist_eq] using hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul, mul_comm (y - x)]
    exact this
  refine A.trans_isLittleO ?_
  have B : (fun h : ℝ => h ^ 2) =o[nhds 0] fun h => h := by
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  have T : Filter.Tendsto (fun y => y - x) (nhds x) (nhds 0) := by
    have : Filter.Tendsto (fun y => y - x) (nhds x) (nhds (x - x)) := (continuous_id.sub continuous_const).tendsto x
    simpa using this
  exact B.comp_tendsto T

lemma conv_pp_deriv (M : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => max (y - M) 0 ^ (k + 2)) ((k + 2) * max (x - M) 0 ^ (k + 1)) x := by
  rcases lt_trichotomy x M with h | h | h
  · have : (fun y => max (y - M) 0 ^ (k + 2)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [max_eq_right (by linarith [Set.mem_Iio.1 hy])]; simp
    rw [max_eq_right (by linarith)]
    simpa using (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    refine conv_hasDeriv_of_sq (C := 1) fun y hy => ?_
    have h1 : 0 ≤ max (y - x) 0 := le_max_right _ _
    have h2 : max (y - x) 0 ≤ |y - x| := max_le (le_abs_self _) (abs_nonneg _)
    simp only [sub_self, max_self, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, one_mul]
    rw [abs_of_nonneg (pow_nonneg h1 _), pow_add, ← sq_abs (y - x)]
    calc _ ≤ 1 * max (y - x) 0 ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ h1 (h2.trans hy)) (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ h1 h2 2
  · have : (fun y => max (y - M) 0 ^ (k + 2)) =ᶠ[nhds x] fun y => (y - M) ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [max_eq_left (by linarith [Set.mem_Ioi.1 hy])]
    rw [max_eq_left (by linarith)]
    have d := ((hasDerivAt_id x).sub_const M).pow (k + 2)
    refine (d.congr_of_eventuallyEq this).congr_deriv ?_
    simp

/-- `x⁴` minus the continuation. -/
lemma conv_q_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : conv_q M x =
    x ^ 4 - (max (x - M) 0 ^ 4 + 4 * M * max (x - M) 0 ^ 3) - (max (-x - M) 0 ^ 4 + 4 * M * max (-x - M) 0 ^ 3) := by
  rcases le_total |x| M with h | h
  · have := abs_le.1 h
    rw [conv_q_mid h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at h
    · rw [conv_q, conv_cl_right hM h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [conv_q, conv_cl_left hM (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma conv_q1_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : conv_q1 M x =
    4 * x ^ 3 - (4 * max (x - M) 0 ^ 3 + 12 * M * max (x - M) 0 ^ 2)
      + (4 * max (-x - M) 0 ^ 3 + 12 * M * max (-x - M) 0 ^ 2) := by
  rcases le_total |x| M with h | h
  · have := abs_le.1 h
    rw [conv_q1, conv_cl_mid h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at h
    · rw [conv_q1, conv_cl_right hM h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [conv_q1, conv_cl_left hM (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma conv_cl_sq_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 12 * conv_cl M x ^ 2 =
    12 * x ^ 2 - (12 * max (x - M) 0 ^ 2 + 24 * M * max (x - M) 0) - (12 * max (-x - M) 0 ^ 2 + 24 * M * max (-x - M) 0) := by
  rcases le_total |x| M with h | h
  · have := abs_le.1 h
    rw [conv_cl_mid h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at h
    · rw [conv_cl_right hM h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [conv_cl_left hM (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma conv_ppn_deriv (M : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => max (-y - M) 0 ^ (k + 2)) (-((k + 2) * max (-x - M) 0 ^ (k + 1))) x := by
  have := (conv_pp_deriv M k (-x)).comp x (hasDerivAt_neg x)
  simpa [Function.comp_def] using this

theorem conv_q_deriv {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : HasDerivAt (conv_q M) (conv_q1 M x) x := by
  rw [funext (conv_q_eq hM), conv_q1_eq hM]
  have := ((hasDerivAt_pow 4 x).sub ((conv_pp_deriv M 2 x).add ((conv_pp_deriv M 1 x).const_mul (4 * M)))).sub
    ((conv_ppn_deriv M 2 x).add ((conv_ppn_deriv M 1 x).const_mul (4 * M)))
  refine this.congr_deriv ?_
  norm_num; ring

/-- The second derivative is `12 min(x², M²)`. -/
theorem conv_q1_deriv {M : ℝ} (hM : 0 < M) (x : ℝ) : HasDerivAt (conv_q1 M) (12 * conv_cl M x ^ 2) x := by
  have H : ∀ y, conv_q1 M y = 4 * y ^ 3 - (4 * max (y - M) 0 ^ 3 + 12 * M * max (y - M) 0 ^ 2)
      + (4 * max (-y - M) 0 ^ 3 + 12 * M * max (-y - M) 0 ^ 2) := conv_q1_eq hM.le
  rw [funext H, conv_cl_sq_eq hM.le]
  have := (((hasDerivAt_pow 3 x).const_mul 4).sub (((conv_pp_deriv M 1 x).const_mul 4).add
    ((conv_pp_deriv M 0 x).const_mul (12 * M)))).add
    (((conv_ppn_deriv M 1 x).const_mul 4).add ((conv_ppn_deriv M 0 x).const_mul (12 * M)))
  refine this.congr_deriv ?_
  norm_num; ring

lemma conv_cl_cont (M : ℝ) : Continuous (conv_cl M) := by unfold conv_cl; fun_prop

lemma conv_cl_sq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : conv_cl M x ^ 2 = min (x ^ 2) (M ^ 2) := by
  rcases le_total |x| M with h | h
  · rw [conv_cl_mid h, min_eq_left (sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2)]
  · have : M ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hM h 2
    rw [min_eq_right this]
    rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at h
    · rw [conv_cl_right hM h]
    · rw [conv_cl_left hM (by linarith)]; ring

/-- The continuation is twice continuously differentiable. -/
theorem conv_q_C2 {M : ℝ} (hM : 0 < M) : ContDiff ℝ 2 (conv_q M) := by
  have d1 : deriv (conv_q M) = conv_q1 M := funext fun x => (conv_q_deriv hM.le x).deriv
  have d2 : deriv (conv_q1 M) = fun x => 12 * conv_cl M x ^ 2 := funext fun x => (conv_q1_deriv hM x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (conv_q_deriv hM.le x).differentiableAt, by simp, ?_⟩
  rw [d1, contDiff_one_iff_deriv, d2]
  exact ⟨fun x => (conv_q1_deriv hM x).differentiableAt, by have := conv_cl_cont M; fun_prop⟩

/-- The continuation is convex. -/
theorem conv_q_convex {M : ℝ} (hM : 0 < M) : ConvexOn ℝ Set.univ (conv_q M) := by
  have d1 : deriv (conv_q M) = conv_q1 M := funext fun x => (conv_q_deriv hM.le x).deriv
  refine (monotone_of_deriv_nonneg (f := deriv (conv_q M)) ?_ ?_).convexOn_univ_of_deriv ?_
  · rw [d1]; exact fun x => (conv_q1_deriv hM x).differentiableAt
  · intro x; rw [d1, (conv_q1_deriv hM x).deriv]; positivity
  · exact fun x => (conv_q_deriv hM.le x).differentiableAt

theorem conv_q_nonneg (M x : ℝ) : 0 ≤ conv_q M x := by
  unfold conv_q
  nlinarith [sq_nonneg (conv_cl M x * (conv_cl M x + 2 * (x - conv_cl M x))),
    sq_nonneg (conv_cl M x * (x - conv_cl M x))]

/-- The continuation lies below `x⁴`. -/
theorem conv_q_le_pow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : conv_q M x ≤ x ^ 4 := by
  rw [conv_q_eq hM]
  have h1 : 0 ≤ max (x - M) 0 := le_max_right _ _
  have h2 : 0 ≤ max (-x - M) 0 := le_max_right _ _
  have := pow_nonneg h1 4
  have := pow_nonneg h2 4
  have := mul_nonneg hM (pow_nonneg h1 3)
  have := mul_nonneg hM (pow_nonneg h2 3)
  linarith

lemma conv_q_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : conv_q M |x| = conv_q M x := by
  rcases le_total |x| M with h | h
  · have e : |x| ^ 4 = x ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [conv_q_mid h, conv_q_mid (by simpa using h), e]
  · rw [conv_q_out hM h, conv_q_out hM (by simpa using h), abs_abs, sq_abs]

/-- The continuation increases with the matching point. -/
theorem conv_q_mono {u M : ℝ} (hu : 0 ≤ u) (h : u ≤ M) (x : ℝ) : conv_q u x ≤ conv_q M x := by
  rcases le_total |x| M with h1 | h1
  · rw [conv_q_mid h1]; exact conv_q_le_pow hu x
  · rw [conv_q_out hu (h.trans h1), conv_q_out (hu.trans h) h1, ← sq_abs x]
    generalize |x| = r at h1 ⊢
    -- `6 m² r² - 8 m³ r + 3 m⁴ = r⁴ - (r - m)³ (r + 3 m)`
    have a1 : 0 ≤ r - M := by linarith
    have key : (r - M) ^ 3 * (r + 3 * M) ≤ (r - u) ^ 3 * (r + 3 * u) := by
      have e : (r - u) ^ 3 * (r + 3 * u) - (r - M) ^ 3 * (r + 3 * M)
          = (M - u) * (6 * r ^ 2 * (M + u) - 8 * r * (M ^ 2 + M * u + u ^ 2) + 3 * (M + u) * (M ^ 2 + u ^ 2)) := by ring
      have : 0 ≤ 6 * r ^ 2 * (M + u) - 8 * r * (M ^ 2 + M * u + u ^ 2) + 3 * (M + u) * (M ^ 2 + u ^ 2) := by
        have M0 : 0 ≤ M := hu.trans h
        obtain ⟨p, rfl⟩ : ∃ p, r = M + p := ⟨r - M, by ring⟩
        obtain ⟨s, rfl⟩ : ∃ s, M = u + s := ⟨M - u, by ring⟩
        have hp : 0 ≤ p := by linarith
        have hs : 0 ≤ s := by linarith
        ring_nf; positivity
      nlinarith [mul_nonneg (sub_nonneg.2 h) this]
    nlinarith [key]

/-- `q_u / x⁴` decreases in `x ≥ u`; in the form without division. -/
theorem conv_q_ratio_anti {u x y : ℝ} (hu : 0 ≤ u) (hx : u ≤ x) (hxy : x ≤ y) :
    conv_q u y * x ^ 4 ≤ conv_q u x * y ^ 4 := by
  have x0 := hu.trans hx
  have y0 := x0.trans hxy
  rw [conv_q_out hu (by rw [abs_of_nonneg y0]; linarith), conv_q_out hu (by rwa [abs_of_nonneg x0]),
    abs_of_nonneg x0, abs_of_nonneg y0]
  obtain ⟨p, rfl⟩ : ∃ p, x = u + p := ⟨x - u, by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, y = u + p + s := ⟨y - (u + p), by ring⟩
  have hp : 0 ≤ p := by linarith
  have hs : 0 ≤ s := by linarith
  rw [← sub_nonneg]; ring_nf; positivity

/-- **The ratio `11/16`**: for `|x| ≥ 2 u₀` and every matching point `M ≥ 2 u₀`. -/
theorem conv_q_ratio {u M x : ℝ} (hu : 0 ≤ u) (hM : 2 * u ≤ M) (hx : 2 * u ≤ |x|) :
    conv_q u x ≤ 11 / 16 * conv_q M x := by
  have M0 : 0 ≤ M := by linarith
  rw [conv_q_out hu (by linarith)]
  rcases le_total |x| M with h1 | h1
  · rw [conv_q_mid h1, ← sq_abs x, show x ^ 4 = |x| ^ 4 by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    obtain ⟨p, hp⟩ : ∃ p, |x| = 2 * u + p := ⟨|x| - 2 * u, by ring⟩
    rw [hp] at hx ⊢
    have : 0 ≤ p := by linarith
    rw [← sub_nonneg]; ring_nf; positivity
  · rw [conv_q_out M0 h1, ← sq_abs x]
    obtain ⟨p, hp⟩ : ∃ p, |x| = M + p := ⟨|x| - M, by ring⟩
    obtain ⟨s, rfl⟩ : ∃ s, M = 2 * u + s := ⟨M - 2 * u, by ring⟩
    rw [hp] at h1 ⊢
    have : 0 ≤ p := by linarith
    have : 0 ≤ s := by linarith
    rw [← sub_nonneg]; ring_nf; positivity

/-- Beyond `M` the ratio is at most `6 u₀² / M²`. -/
theorem conv_q_ratio_far {u M x : ℝ} (hu : 0 ≤ u) (hM : u ≤ M) (hx : M ≤ |x|) :
    conv_q u x * M ^ 2 ≤ 6 * u ^ 2 * conv_q M x := by
  have M0 : 0 ≤ M := by linarith
  rw [conv_q_out hu (by linarith), conv_q_out M0 hx, ← sq_abs x]
  set r := |x|
  have a : 6 * u ^ 2 * r ^ 2 - 8 * u ^ 3 * r + 3 * u ^ 4 ≤ 6 * u ^ 2 * r ^ 2 := by
    nlinarith [mul_nonneg (pow_nonneg hu 3) (by linarith : 0 ≤ 8 * r - 3 * u)]
  have b : M ^ 2 * r ^ 2 ≤ 6 * M ^ 2 * r ^ 2 - 8 * M ^ 3 * r + 3 * M ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg M) (mul_nonneg (sub_nonneg.2 hx) (by linarith : 0 ≤ 5 * r - 3 * M))]
  nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg M), mul_le_mul_of_nonneg_left b (sq_nonneg u)]

end Quartic

/-! ### Schur's test -/

section Schur

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Schur's test** with weights `p`, `q`: a non-negative kernel `K` with
`∫ K(x,y) q(y) dν ≤ A p(x)` and `∫ K(x,y) p(x) dμ ≤ B q(y)` satisfies
`(∬ K f g)² ≤ A B ∫ f² ∫ g²`. -/
theorem conv_schur (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) {f p : α → ℝ≥0∞} {g q : β → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hp : Measurable p) (hq : Measurable q)
    (p0 : ∀ x, p x ≠ 0) (pt : ∀ x, p x ≠ ∞) (q0 : ∀ y, q y ≠ 0) (qt : ∀ y, q y ≠ ∞) {A B : ℝ≥0∞}
    (h1 : ∀ x, ∫⁻ y, K x y * q y ∂ν ≤ A * p x) (h2 : ∀ y, ∫⁻ x, K x y * p x ∂μ ≤ B * q y) :
    (∫⁻ x, ∫⁻ y, K x y * f x * g y ∂ν ∂μ) ^ 2 ≤ A * B * (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ y, g y ^ 2 ∂ν := by
  have hK' : Measurable fun z : α × β => K z.1 z.2 := hK
  have sq2 : ∀ a : ℝ≥0∞, (a ^ (1/2:ℝ)) ^ (2:ℝ) = a := fun a => by rw [← ENNReal.rpow_mul]; norm_num
  let F : α × β → ℝ≥0∞ := fun z => (K z.1 z.2 * f z.1 ^ 2 * q z.2 * (p z.1)⁻¹) ^ (1/2:ℝ)
  let G : α × β → ℝ≥0∞ := fun z => (K z.1 z.2 * g z.2 ^ 2 * p z.1 * (q z.2)⁻¹) ^ (1/2:ℝ)
  have mF0 : Measurable fun z : α × β => K z.1 z.2 * f z.1 ^ 2 * q z.2 * (p z.1)⁻¹ := by fun_prop
  have mG0 : Measurable fun z : α × β => K z.1 z.2 * g z.2 ^ 2 * p z.1 * (q z.2)⁻¹ := by fun_prop
  have FG : ∀ z, K z.1 z.2 * f z.1 * g z.2 = F z * G z := fun z => by
    simp only [F, G]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    have : K z.1 z.2 * f z.1 ^ 2 * q z.2 * (p z.1)⁻¹ * (K z.1 z.2 * g z.2 ^ 2 * p z.1 * (q z.2)⁻¹)
        = (K z.1 z.2 * f z.1 * g z.2) ^ (2:ℝ) := by
      rw [ENNReal.rpow_two]
      calc _ = (K z.1 z.2 * f z.1 * g z.2) ^ 2 * (p z.1 * (p z.1)⁻¹) * (q z.2 * (q z.2)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (p0 _) (pt _), ENNReal.mul_inv_cancel (q0 _) (qt _)]; simp
    rw [this, ← ENNReal.rpow_mul]; norm_num
  have e : ∫⁻ x, ∫⁻ y, K x y * f x * g y ∂ν ∂μ = ∫⁻ z, F z * G z ∂μ.prod ν := by
    rw [← lintegral_congr FG, lintegral_prod _ (by fun_prop)]
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) Real.HolderConjugate.two_two
    (f := F) (g := G) (mF0.pow_const _).aemeasurable (mG0.pow_const _).aemeasurable
  have bF : ∫⁻ z, F z ^ (2:ℝ) ∂μ.prod ν ≤ A * ∫⁻ x, f x ^ 2 ∂μ := by
    simp only [F, sq2]
    rw [lintegral_prod _ mF0.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x => ?_
    calc ∫⁻ y, K x y * f x ^ 2 * q y * (p x)⁻¹ ∂ν = f x ^ 2 * (p x)⁻¹ * ∫⁻ y, K x y * q y ∂ν := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact lintegral_congr fun y => by ring
      _ ≤ f x ^ 2 * (p x)⁻¹ * (A * p x) := by gcongr; exact h1 x
      _ = A * f x ^ 2 * (p x * (p x)⁻¹) := by ring
      _ = A * f x ^ 2 := by rw [ENNReal.mul_inv_cancel (p0 _) (pt _), mul_one]
  have bG : ∫⁻ z, G z ^ (2:ℝ) ∂μ.prod ν ≤ B * ∫⁻ y, g y ^ 2 ∂ν := by
    simp only [G, sq2]
    rw [lintegral_prod_symm _ mG0.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y => ?_
    calc ∫⁻ x, K x y * g y ^ 2 * p x * (q y)⁻¹ ∂μ = g y ^ 2 * (q y)⁻¹ * ∫⁻ x, K x y * p x ∂μ := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact lintegral_congr fun y => by ring
      _ ≤ g y ^ 2 * (q y)⁻¹ * (B * q y) := by gcongr; exact h2 y
      _ = B * g y ^ 2 * (q y * (q y)⁻¹) := by ring
      _ = B * g y ^ 2 := by rw [ENNReal.mul_inv_cancel (q0 _) (qt _), mul_one]
  rw [e]
  calc _ ≤ ((∫⁻ z, F z ^ (2:ℝ) ∂μ.prod ν) ^ (1/2:ℝ) * (∫⁻ z, G z ^ (2:ℝ) ∂μ.prod ν) ^ (1/2:ℝ)) ^ 2 := by
        gcongr; exact H
    _ = (∫⁻ z, F z ^ (2:ℝ) ∂μ.prod ν) * (∫⁻ z, G z ^ (2:ℝ) ∂μ.prod ν) := by
        rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, sq2, sq2]
    _ ≤ (A * ∫⁻ x, f x ^ 2 ∂μ) * (B * ∫⁻ y, g y ^ 2 ∂ν) := by gcongr
    _ = _ := by ring

/-- The use of Schur's test in the proof of Proposition B: if
`|C(x,y)| ≤ (l x l y)^e k(x,y)` with `k` symmetric and `∫ k(x,y) dy ≤ A`, then
`|(f, C f)| ≤ A ‖l^e f‖₂²`. There `C = C'^k`, `l = Λ`, `e = k - 2` and
`k(x,y) = (log 𝓛)^c min(Λ(x)Λ(y), |x-y|⁻²)²`. -/
theorem conv_schur_form (μ : Measure α) [SFinite μ] {C k : α → α → ℝ} {l f : α → ℝ} {A : ℝ} (A0 : 0 ≤ A)
    (hk : Measurable (Function.uncurry k)) (hl : Measurable l)
    (hf : Measurable f) (l0 : ∀ x, 0 ≤ l x) (k0 : ∀ x y, 0 ≤ k x y) (ks : ∀ x y, k x y = k y x) (e : ℕ)
    (hCk : ∀ x y, |C x y| ≤ (l x * l y) ^ e * k x y)
    (h : ∀ x, ∫⁻ y, ENNReal.ofReal (k x y) ∂μ ≤ ENNReal.ofReal A)
    (hi : Integrable (fun x => (l x ^ e * f x) ^ 2) μ) :
    |∫ x, ∫ y, C x y * f x * f y ∂μ ∂μ| ≤ A * ∫ x, (l x ^ e * f x) ^ 2 ∂μ := by
  have mk' : Measurable fun z : α × α => k z.1 z.2 := hk
  let φ : α → ℝ≥0∞ := fun x => ENNReal.ofReal |l x ^ e * f x|
  have S := conv_schur μ μ (K := fun x y => ENNReal.ofReal (k x y)) (f := φ) (g := φ) (p := fun _ => 1) (q := fun _ => 1)
    (A := ENNReal.ofReal A) (B := ENNReal.ofReal A)
    (by simp only [Function.uncurry_def]; fun_prop) (by fun_prop) (by fun_prop) measurable_const measurable_const (by simp) (by simp) (by simp) (by simp)
    (by simpa using h) (by intro y; simp only [mul_one, fun x => ks x y]; exact h y)
  have e2 : ∫⁻ x, φ x ^ 2 ∂μ = ENNReal.ofReal (∫ x, (l x ^ e * f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact lintegral_congr fun x => by simp only [φ]; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have I0 : 0 ≤ ∫ x, (l x ^ e * f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have S' : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y) * φ x * φ y ∂μ ∂μ ≤ ENNReal.ofReal (A * ∫ x, (l x ^ e * f x) ^ 2 ∂μ) := by
    rw [ENNReal.ofReal_mul A0]
    rw [e2] at S
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (S.trans (le_of_eq (by ring)))
  have pt : ∀ x y, ‖C x y * f x * f y‖ₑ ≤ ENNReal.ofReal (k x y) * φ x * φ y := fun x y => by
    simp only [φ]
    rw [← ENNReal.ofReal_mul (k0 _ _), ← ENNReal.ofReal_mul (mul_nonneg (k0 _ _) (abs_nonneg _)), Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (l0 x) e), abs_of_nonneg (pow_nonneg (l0 y) e)]
    calc _ ≤ (l x * l y) ^ e * k x y * |f x| * |f y| := by gcongr; exact hCk x y
      _ = _ := by rw [mul_pow]; ring
  have : ‖∫ x, ∫ y, C x y * f x * f y ∂μ ∂μ‖ₑ ≤ ENNReal.ofReal (A * ∫ x, (l x ^ e * f x) ^ 2 ∂μ) := by
    refine le_trans (eNorm_integral_le_lintegral_eNorm _) (le_trans (lintegral_mono fun x => ?_) S')
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => pt x y)
  rw [Real.eNorm_eq_ofReal_abs] at this
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg A0 I0)).1 this

end Schur

/-! ### The continuity argument -/

section Boot

/-- **The continuity argument of Proposition B.** `v` is continuous on `[0,T]` and starts at most at
`2A`. Where `v ≤ 1` one has `v ≤ A + B (v + v^C)`. Then `v ≤ 2A` throughout, if `4B ≤ 1` and `2A < 1`. -/
theorem conv_boot {T A B C : ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc 0 T)) (v0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ v t)
    (B0 : 0 ≤ B) (hC : 1 ≤ C) (hB : 4 * B ≤ 1) (hA : 2 * A < 1) (hs : v 0 ≤ 2 * A)
    (H : ∀ t ∈ Set.Icc 0 T, v t ≤ 1 → v t ≤ A + B * (v t + v t ^ C)) :
    ∀ t ∈ Set.Icc 0 T, v t ≤ 2 * A := by
  -- where `v ≤ 1` the inequality gives `v ≤ 2A`
  have K : ∀ t ∈ Set.Icc 0 T, v t ≤ 1 → v t ≤ 2 * A := fun t ht h1 => by
    have p : v t ^ C ≤ v t := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (v0 t ht) h1 zero_le_one hC
    have := H t ht h1
    nlinarith [mul_le_mul_of_nonneg_left p B0, mul_le_mul_of_nonneg_right hB (v0 t ht)]
  intro t ht
  by_contra hc
  push Not at hc
  have h1 : 1 < v t := by
    by_contra h; exact absurd (K t ht (not_lt.1 h)) (not_le.2 hc)
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  obtain ⟨s, hs', e⟩ := intermediate_value_Icc ht.1 (hv.mono sub) (show (1:ℝ) ∈ Set.Icc (v 0) (v t) from ⟨by linarith, h1.le⟩)
  have := K s (sub hs') e.le
  linarith

/-- The same with a strict conclusion, for `A > 0` and `4B < 1`. -/
theorem conv_boot_strict {T A B C : ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc 0 T)) (v0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ v t)
    (A0 : 0 < A) (B0 : 0 ≤ B) (hC : 1 ≤ C) (hB : 4 * B < 1) (hA : 2 * A < 1) (hs : v 0 ≤ 2 * A)
    (H : ∀ t ∈ Set.Icc 0 T, v t ≤ 1 → v t ≤ A + B * (v t + v t ^ C)) :
    ∀ t ∈ Set.Icc 0 T, v t < 2 * A := by
  intro t ht
  have h2 := conv_boot hv v0 B0 hC hB.le hA hs H t ht
  have h1 : v t ≤ 1 := by linarith
  have p : v t ^ C ≤ v t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (v0 t ht) h1 zero_le_one hC
  have := H t ht h1
  nlinarith [mul_le_mul_of_nonneg_left p B0, mul_le_mul_of_nonneg_right hB.le (v0 t ht)]

/-- The supremum over `t' ≤ t` of a continuous function is continuous in `t`. -/
theorem conv_runsup_cont {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousOn (fun t => sSup (w '' Set.Icc 0 t)) (Set.Ici 0) := by
  have h := isCompact_Icc.continuous_sSup (f := fun (t u : ℝ) => w (t * u)) (K := Set.Icc (0:ℝ) 1)
    (by simp only [Function.HasUncurry.uncurry, id]; fun_prop)
  refine h.continuousOn.congr fun t ht => ?_
  congr 1; ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.1 ht) with rfl | h0
    · exact ⟨0, by simp, by simp [le_antisymm hs.2 hs.1]⟩
    · exact ⟨s / t, ⟨by have := hs.1; positivity, (div_le_one h0).2 hs.2⟩, by simp only; rw [mul_div_cancel₀ _ h0.ne']⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t * u, ⟨mul_nonneg ht hu.1, mul_le_of_le_one_right ht hu.2⟩, rfl⟩

/-- Proposition B's form: `w` continuous, the inequality is known for the running supremum `v`. -/
theorem conv_boot_sup {T A B C : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (w0 : ∀ t, 0 ≤ w t)
    (B0 : 0 ≤ B) (hC : 1 ≤ C) (hB : 4 * B ≤ 1) (hA : 2 * A < 1) (hs : w 0 ≤ 2 * A)
    (H : ∀ t ∈ Set.Icc 0 T, ∀ v, v = sSup (w '' Set.Icc 0 t) → v ≤ 1 → v ≤ A + B * (v + v ^ C)) :
    ∀ t ∈ Set.Icc 0 T, w t ≤ 2 * A := by
  intro t ht
  have := conv_boot (v := fun t => sSup (w '' Set.Icc 0 t)) ((conv_runsup_cont hw).mono Set.Icc_subset_Ici_self)
    (fun t _ => Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact w0 s)) B0 hC hB hA (by simpa using hs)
    (fun t ht h => H t ht _ rfl h) t ht
  exact (le_csSup (isCompact_Icc.image hw).bddAbove ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩).trans this

end Boot
/-! ### Two measures that agree up to a constant on a set of almost full weight -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

lemma conv_cs (μ : Measure Ω) {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall f0) (Filter.Eventually.of_forall g0) (by simpa using hf) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow] using this

/-- **The combination of the two factors `F₁`, `F₂` of the domination, by Cauchy--Schwarz.** -/
theorem conv_combine (μ : Measure Ω) [IsProbabilityMeasure μ] {F1 F2 : Ω → ℝ} {Kc U1 U2 : Set Ω}
    (mK : MeasurableSet Kc) (m1 : MeasurableSet U1) (m2 : MeasurableSet U2) (h1 : MemLp F1 2 μ) (h2 : MemLp F2 2 μ)
    (g1 : ∀ x, 1 ≤ F1 x) (g2 : ∀ x, 1 ≤ F2 x) (hK : Kc ⊆ U1 ∪ U2) (hF : ∀ x ∉ U1, F1 x = 1) :
    ∫ x in Kc, F1 x * F2 x ∂μ ≤ (√(∫ x in U1, F1 x ^ 2 ∂μ) + √(μ.real U2)) * √(∫ x, F2 x ^ 2 ∂μ) := by
  have p1 : ∀ x, 0 ≤ F1 x := fun x => zero_le_one.trans (g1 x)
  have p2 : ∀ x, 0 ≤ F2 x := fun x => zero_le_one.trans (g2 x)
  have i12 : Integrable (fun x => F1 x * F2 x) μ := h1.integrable_mul h2
  have i2 : Integrable F2 μ := h2.integrable one_le_two
  have i22 : Integrable (fun x => F2 x ^ 2) μ := h2.integrable_sq
  have B1 : ∫ x in U1, F1 x * F2 x ∂μ ≤ √(∫ x in U1, F1 x ^ 2 ∂μ) * √(∫ x, F2 x ^ 2 ∂μ) := by
    refine (conv_cs (μ.restrict U1) (h1.restrict U1) (h2.restrict U1) p1 p2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact setIntegral_le_integral i22 (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have B2 : ∫ x in U2, F2 x ∂μ ≤ √(μ.real U2) * √(∫ x, F2 x ^ 2 ∂μ) := by
    have := conv_cs (μ.restrict U2) (memLp_const (1:ℝ)) (h2.restrict U2) (fun _ => zero_le_one) p2
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at this
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact setIntegral_le_integral i22 (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have S : ∫ x in Kc, F1 x * F2 x ∂μ ≤ ∫ x in U1, F1 x * F2 x ∂μ + ∫ x in U2, F2 x ∂μ := by
    rw [← integral_indicator mK, ← integral_indicator m1, ← integral_indicator m2,
      ← integral_add (i12.indicator m1) (i2.indicator m2)]
    refine integral_mono (i12.indicator mK) ((i12.indicator m1).add (i2.indicator m2)) fun x => ?_
    have q := mul_nonneg (p1 x) (p2 x)
    by_cases hx : x ∈ Kc
    · by_cases h : x ∈ U1
      · by_cases h' : x ∈ U2 <;> simp [hx, h, h', p2 x]
      · have h' : x ∈ U2 := (hK hx).resolve_left h
        simp [hx, h, h', hF x h]
    · simp only [Set.indicator_of_notMem hx]
      exact add_nonneg (Set.indicator_nonneg (fun x _ => mul_nonneg (p1 x) (p2 x)) x) (Set.indicator_nonneg (fun x _ => p2 x) x)
  rw [add_mul]; linarith

/-- The probability measure with density proportional to `F` relative to `μ`. -/
noncomputable def conv_true (μ : Measure Ω) (F : Ω → ℝ) : Measure Ω :=
  μ.withDensity fun x => ENNReal.ofReal (F x / ∫ y, F y ∂μ)

/-- `F = 1` off a set `Kc` on which both `F dμ` and `μ` have mass at most `e`. -/
theorem conv_close (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ} {Kc : Set Ω} (mK : MeasurableSet Kc)
    (iF : Integrable F μ) (F0 : ∀ x, 0 ≤ F x) (F1 : ∀ x ∉ Kc, F x = 1) {e : ℝ} (he : e ≤ 1 / 2)
    (h1 : ∫ x in Kc, F x ∂μ ≤ e) (h2 : μ.real Kc ≤ e) :
    |∫ x, F x ∂μ - 1| ≤ e ∧ |Real.log (∫ x, F x ∂μ)| ≤ 2 * e ∧ IsProbabilityMeasure (conv_true μ F) ∧
      ∀ A, MeasurableSet A → |(conv_true μ F).real A - μ.real A| ≤ 4 * e := by
  -- on every `A` the integral of `F - 1` lives on `Kc`
  have D : ∀ A, MeasurableSet A → |∫ x in A, F x ∂μ - μ.real A| ≤ e := fun A mA => by
    have e1 : ∫ x in A, F x ∂μ - μ.real A = ∫ x in A ∩ Kc, F x ∂μ - μ.real (A ∩ Kc) := by
      have a := integral_inter_add_sdiff (μ := μ) (s := A) (f := F) mK iF.integrableOn
      have b := measureReal_inter_add_sdiff (μ := μ) (s := A) mK
      have c : ∫ x in A \ Kc, F x ∂μ = μ.real (A \ Kc) := by
        rw [setIntegral_congr_fun (mA.diff mK) (g := fun _ => (1:ℝ)) fun x hx => F1 x hx.2]; simp
      linarith
    have a1 : ∫ x in A ∩ Kc, F x ∂μ ≤ ∫ x in Kc, F x ∂μ :=
      setIntegral_mono_set iF.integrableOn (Filter.Eventually.of_forall F0) (Filter.Eventually.of_forall fun x hx => hx.2)
    have a0 : 0 ≤ ∫ x in A ∩ Kc, F x ∂μ := integral_nonneg F0
    have b1 : μ.real (A ∩ Kc) ≤ μ.real Kc := measureReal_mono Set.inter_subset_right
    have b0 : 0 ≤ μ.real (A ∩ Kc) := measureReal_nonneg
    rw [e1, abs_le]; constructor <;> linarith
  have Z1 : |∫ x, F x ∂μ - 1| ≤ e := by simpa using D Set.univ MeasurableSet.univ
  set Z := ∫ x, F x ∂μ with hZ
  obtain ⟨z1, z2⟩ := abs_le.1 Z1
  have Zp : 0 < Z := by linarith
  have R : ∀ A, MeasurableSet A → (conv_true μ F).real A = (∫ x in A, F x ∂μ) / Z := fun A mA => by
    rw [conv_true, Measure.real, withDensity_apply _ mA, ← hZ,
      ← ofReal_integral_eq_lintegral_ofReal (iF.integrableOn.div_const Z) (Filter.Eventually.of_forall fun x => div_nonneg (F0 x) Zp.le),
      ENNReal.toReal_ofReal (integral_nonneg fun x => div_nonneg (F0 x) Zp.le), integral_div]
  refine ⟨Z1, ?_, ⟨?_⟩, fun A mA => ?_⟩
  · have l1 := Real.log_le_sub_one_of_pos Zp
    have l2 := Real.one_sub_inv_le_log_of_pos Zp
    have : -(2 * e) ≤ 1 - Z⁻¹ := by
      have e0 : 0 ≤ e := (abs_nonneg _).trans Z1
      have : Z⁻¹ ≤ 1 + 2 * e := by rw [inv_le_iff_one_le_mul₀ Zp]; nlinarith
      linarith
    rw [abs_le]; constructor <;> linarith
  · rw [conv_true, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← hZ,
      ← ofReal_integral_eq_lintegral_ofReal (iF.div_const Z) (Filter.Eventually.of_forall fun x => div_nonneg (F0 x) Zp.le),
      integral_div, ← hZ, div_self Zp.ne', ENNReal.ofReal_one]
  · rw [R A mA]
    obtain ⟨d1, d2⟩ := abs_le.1 (D A mA)
    have m0 : 0 ≤ μ.real A := measureReal_nonneg
    have m1 : μ.real A ≤ 1 := measureReal_le_one
    have e0 : 0 ≤ e := (abs_nonneg _).trans Z1
    have : (∫ x in A, F x ∂μ) / Z - μ.real A = ((∫ x in A, F x ∂μ - μ.real A) - (Z - 1) * μ.real A) / Z := by
      field_simp; ring
    rw [this, abs_div, abs_of_pos Zp, div_le_iff₀ Zp]
    have : |(∫ x in A, F x ∂μ - μ.real A) - (Z - 1) * μ.real A| ≤ 2 * e := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith

/-- **Proposition A as a measure lemma.** The density `F` of the true measure relative to `μ` (up to a
constant) is `1` on `Kcᶜ`, at most `F₁ F₂`, `F₁ = 1` off `U₁`, and `Kc ⊆ U₁ ∪ U₂`. With
`e = (E[F₁²; U₁]^{1/2} + μ(U₂)^{1/2}) (E F₂²)^{1/2} ≤ 1/2` the total variation distance is at most `4e`
and the logarithm of the normalisation at most `2e`. -/
theorem conv_propA (μ : Measure Ω) [IsProbabilityMeasure μ] {F F1 F2 : Ω → ℝ} {Kc U1 U2 : Set Ω}
    (mK : MeasurableSet Kc) (m1 : MeasurableSet U1) (m2 : MeasurableSet U2) (h1 : MemLp F1 2 μ) (h2 : MemLp F2 2 μ)
    (g1 : ∀ x, 1 ≤ F1 x) (g2 : ∀ x, 1 ≤ F2 x) (hK : Kc ⊆ U1 ∪ U2) (hF1 : ∀ x ∉ U1, F1 x = 1)
    (mF : AEStronglyMeasurable F μ) (F0 : ∀ x, 0 ≤ F x) (hF : ∀ x ∉ Kc, F x = 1) (dom : ∀ x, F x ≤ F1 x * F2 x) {e : ℝ}
    (hd : (√(∫ x in U1, F1 x ^ 2 ∂μ) + √(μ.real U2)) * √(∫ x, F2 x ^ 2 ∂μ) ≤ e) (he : e ≤ 1 / 2) :
    |Real.log (∫ x, F x ∂μ)| ≤ 2 * e ∧ IsProbabilityMeasure (conv_true μ F) ∧
      ∀ A, MeasurableSet A → |(conv_true μ F).real A - μ.real A| ≤ 4 * e := by
  have i12 : Integrable (fun x => F1 x * F2 x) μ := h1.integrable_mul h2
  have iF : Integrable F μ := i12.mono' mF (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (F0 x)]; exact dom x)
  have C := (conv_combine μ mK m1 m2 h1 h2 g1 g2 hK hF1).trans hd
  refine (conv_close μ mK iF F0 hF he ((integral_mono iF.integrableOn i12.integrableOn dom).trans C) ?_).2
  refine le_trans ?_ C
  have : μ.real Kc = ∫ x in Kc, (1:ℝ) ∂μ := by simp
  rw [this]
  exact integral_mono (integrable_const _) i12.integrableOn fun x => by
    have := mul_le_mul (g1 x) (g2 x) zero_le_one (zero_le_one.trans (g1 x))
    simpa using this

end Meas

/-! ### The interpolation identity -/

section Bonds

variable {d : ℕ}

/-- The vertex reached after the first `k` steps `π 0, …, π (k-1)`. -/
def conv_vert (π : Equiv.Perm (Fin d)) (k : ℕ) : Fin d → ℤ := fun i => if (π.symm i : ℕ) < k then 1 else 0

lemma conv_vert_succ (π : Equiv.Perm (Fin d)) (k : Fin d) :
    conv_vert π (k + 1) = conv_vert π k + Pi.single (π k) 1 := by
  ext i
  by_cases h : i = π k
  · subst h; simp [conv_vert]
  · have : π.symm i ≠ k := fun e => h (by rw [← e]; simp)
    have h' : ((π.symm i : Fin d) : ℕ) ≠ k := fun e => this (Fin.ext e)
    simp only [conv_vert, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    congr 1; apply propext; omega

/-- **Each bond has total weight one**, for one simplex type `π` already after the sum over the
lattice: the squared differences along the path of `π`, summed over all cubes, give the lattice energy. -/
theorem conv_simplex_path (π : Equiv.Perm (Fin d)) (ψ : (Fin d → ℤ) → ℝ) (hψ : (Function.support ψ).Finite) :
    ∑ᶠ x, ∑ k : Fin d, (ψ (x + conv_vert π (k + 1)) - ψ (x + conv_vert π k)) ^ 2
      = ∑ᶠ x, ∑ i : Fin d, (ψ (x + Pi.single i 1) - ψ x) ^ 2 := by
  have fs : ∀ v w : Fin d → ℤ, (Function.support fun x => (ψ (x + v) - ψ (x + w)) ^ 2).Finite := fun v w => by
    refine ((hψ.preimage (add_left_injective v).injOn).union (hψ.preimage (add_left_injective w).injOn)).subset fun x hx => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at h
    exact hx (by simp [h.1, h.2])
  have fs0 : ∀ v : Fin d → ℤ, (Function.support fun x => (ψ (x + v) - ψ x) ^ 2).Finite := fun v => by
    have := fs v 0; simp only [add_zero] at this; exact this
  rw [finsum_sum_comm _ _ fun k _ => fs _ _, finsum_sum_comm _ _ fun i _ => fs0 (Pi.single i 1)]
  refine Eq.trans ?_ (Equiv.sum_comp π fun i => ∑ᶠ x, (ψ (x + Pi.single i 1) - ψ x) ^ 2)
  refine sum_congr rfl fun k _ => ?_
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.addRight (conv_vert π k)) (f := fun x => (ψ (x + Pi.single (π k) 1) - ψ x) ^ 2))
  exact finsum_congr fun x => by rw [conv_vert_succ]; simp only [Equiv.coe_addRight]; rw [add_right_comm, add_assoc, add_comm (Pi.single (π k) (1:ℤ)) (conv_vert π k)]

/-- **The interpolation identity**: every one of the `d!` simplices of a cube has volume `1/d!`. The
weighted sum over all cubes and simplices of the squared gradient is the lattice energy. -/
theorem conv_simplices (ψ : (Fin d → ℤ) → ℝ) (hψ : (Function.support ψ).Finite) :
    ∑ π : Equiv.Perm (Fin d), (1 / (d.factorial : ℝ)) *
        ∑ᶠ x, ∑ k : Fin d, (ψ (x + conv_vert π (k + 1)) - ψ (x + conv_vert π k)) ^ 2
      = ∑ᶠ x, ∑ i : Fin d, (ψ (x + Pi.single i 1) - ψ x) ^ 2 := by
  simp only [conv_simplex_path _ ψ hψ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  field_simp

end Bonds
end Rg
