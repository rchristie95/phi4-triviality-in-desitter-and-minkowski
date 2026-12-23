module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Heavy fields: the steps around the cited theorems, and the mode sum on the four-sphere

The two deep inputs are hypotheses here, not theorems: Gaussianity of the flat critical limits, Aizenman--Duminil-Copin
(`crit`) and the monotonicity theorem of Camia--Jiang--Newman (`mono`).
-/

@[expose] public section

open Filter Topology Finset
open scoped Nat

namespace DSTriviality

/-- Stereographic conformal factor, as a function of `s = |x|²`. -/
noncomputable def conf (H s : ℝ) : ℝ := 2 / (1 + H ^ 2 * s)

lemma conf_deriv (H s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (conf H) (-2 * H ^ 2 / (1 + H ^ 2 * s) ^ 2) s := by
  have p : (1 + H ^ 2 * s) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s => 1 + H ^ 2 * s) (H ^ 2) s := by
    have h0 : HasDerivAt (fun s => H ^ 2 * s) (H ^ 2) s := by
      simpa only [mul_one, id] using (hasDerivAt_id s).const_mul (H ^ 2)
    exact h0.const_add 1
  have := (h1.inv p).const_mul 2
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [conf, div_eq_mul_inv]

lemma conf_deriv2 (H s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun s => -2 * H ^ 2 / (1 + H ^ 2 * s) ^ 2) (4 * H ^ 4 / (1 + H ^ 2 * s) ^ 3) s := by
  have p : (1 + H ^ 2 * s) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s => 1 + H ^ 2 * s) (H ^ 2) s := by
    have h0 : HasDerivAt (fun s => H ^ 2 * s) (H ^ 2) s := by
      simpa only [mul_one, id] using (hasDerivAt_id s).const_mul (H ^ 2)
    exact h0.const_add 1
  have := ((h1.pow 2).inv (pow_ne_zero 2 p)).const_mul (-2 * H ^ 2)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [Pi.pow_apply]; field_simp; ring
  · simp [div_eq_mul_inv]

/-- **Weyl map.**  For a function of `s = |x|²` on `ℝ⁴` the Laplacian is `4 s f'' + 8 f'`.  The conformal
factor obeys `ΔΩ = -2 H² Ω³`, which is why the flat field sees the potential `Ω² (M² - 2 H²)`. -/
theorem conformal_factor_eq (H s : ℝ) (hs : 0 ≤ s) :
    4 * s * (4 * H ^ 4 / (1 + H ^ 2 * s) ^ 3) + 8 * (-2 * H ^ 2 / (1 + H ^ 2 * s) ^ 2)
      = -2 * H ^ 2 * conf H s ^ 3 := by
  have p : (1 + H ^ 2 * s) ≠ 0 := by positivity
  unfold conf; field_simp; ring

/-- The potential is non-negative exactly when the field is at least as heavy as the conformal one. -/
theorem potential_nonneg_iff (H M2 s : ℝ) (hs : 0 ≤ s) :
    0 ≤ conf H s ^ 2 * (M2 - 2 * H ^ 2) ↔ 2 * H ^ 2 ≤ M2 := by
  have : 0 < conf H s ^ 2 := by unfold conf; positivity
  rw [mul_nonneg_iff_of_pos_left this, sub_nonneg]

/-- Griffiths--Simon block coupling `(1 - ã/√N)/N`: a larger mass parameter `ã` gives a smaller
ferromagnetic coupling. -/
theorem block_coupling_antitone (N : ℝ) (hN : 0 < N) :
    Antitone (fun a : ℝ => (1 - a / Real.sqrt N) / N) := by
  intro a b hab
  have := Real.sqrt_pos.mpr hN
  dsimp only
  gcongr

/-- **Theorem 1, final step.**  `κ4V n`, `κ4c n` are the fourth cumulants of the smeared field with and
without the extra mass, and `m n k` the `2k`-th moment with it.  `mono` is the comparison of
Camia, Jiang and Newman, `crit` follows from any proof that the flat critical limits are Gaussian, `aiz` is the moment
inequality of Aizenman.  Then every moment approaches its Gaussian value. -/
theorem heavy_moments_gaussian (κ4V κ4c : ℕ → ℝ) (m B : ℕ → ℕ → ℝ)
    (mono : ∀ n, |κ4V n| ≤ κ4c n)
    (crit : Tendsto κ4c atTop (𝓝 0))
    (aiz : ∀ n k, 2 ≤ k → |m n k - ((2 * k - 1)‼ : ℝ) * m n 1 ^ k|
      ≤ 3 / 2 * ((2 * k).choose 4) * B n (k - 2) * |κ4V n|)
    (bdd : ∀ k, ∃ D, ∀ n, |B n k| ≤ D) (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => m n k - ((2 * k - 1)‼ : ℝ) * m n 1 ^ k) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := bdd (k - 2)
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using crit.const_mul (3 / 2 * ((2 * k).choose 4 : ℝ) * D))
  rw [Real.norm_eq_abs]
  have hB : B n (k - 2) ≤ D := (le_abs_self _).trans (hD n)
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hD n)
  calc _ ≤ _ := aiz n k hk
    _ ≤ 3 / 2 * ((2 * k).choose 4) * D * |κ4V n| := by gcongr
    _ ≤ _ := by gcongr; exact mono n

/-- Multiplicity of the degree-`n` harmonics on the four-sphere. -/
noncomputable def mult (n : ℕ) : ℝ := (2 * n + 3) * (n + 1) * (n + 2) / 6

/-- **Mode sum.**  With `H = 1`, `V · ⟨ψ(x)²⟩ = ∑ d_n / (n(n+3))` grows at most like `L²`, so
`√λ G → 0` is implied by `λ L⁴ → 0`. -/
theorem mode_sum_le (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, mult n / ((n : ℝ) * (n + 3)) ≤ 5 / 4 * (L : ℝ) ^ 2 := by
  have h : ∀ L : ℕ, ∑ n ∈ Finset.Icc 1 L, mult n / ((n : ℝ) * (n + 3)) ≤ ((L : ℝ) ^ 2 + 4 * L) / 4 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have t : mult (L + 1) / (((L + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) + 3)) ≤ (2 * (L : ℝ) + 5) / 4 := by
        have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
        unfold mult; push_cast
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hL hL, mul_nonneg (mul_nonneg hL hL) hL]
      push_cast at t ⊢
      linarith
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [h L]

end DSTriviality
