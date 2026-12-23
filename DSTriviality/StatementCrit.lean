module

public import DSTriviality.StatementMink

/-!
# The scaling limits at the critical coupling, on two pages

This file states, with Mathlib, `Statement.lean` and `StatementMink.lean` only, what is proved at the critical coupling.

* `CritFree ρ`: at the critical coupling the characteristic functions of all smeared fields converge to those of the massless free field, along every
  sequence of scales `L_n → ∞` such that `⌊log₂ L_n⌋` avoids a set `E` of natural numbers of density zero, which may depend on `ρ` only.  No subsequence is taken.
  These are most scales counted logarithmically: one `j ∈ E` removes all `L` with `2^j ≤ L < 2^(j+1)`.
  **Nothing is said here about the scales in `E`**, and nothing about couplings that change with `n`.
* `MasslessFree`: the covariance of the massless free field, `∬ f(x) g(y)/|x - y|²` up to a factor, has all properties of `EuclidCov`, is invariant under all
  rotations, is strictly positive for nonnegative test functions (so the Hilbert space is more than the vacuum), and has a theory in real time (`RealTime`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `J` is the critical coupling: the largest coupling that is at most critical. -/
def Critical (ρ : Measure ℝ) (J : ℝ) : Prop := AtMostCritical ρ J ∧ ∀ J', J < J' → ¬ AtMostCritical ρ J'

/-- `1/|x - y|²`. -/
noncomputable def invSq (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := 1 / ∑ i, (z.1 i - z.2 i) ^ 2

/-- Pairs of points with all coordinates in `[-r, r]`. -/
def boxes (r : ℝ) : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := {z | ∀ i, |z.1 i| ≤ r ∧ |z.2 i| ≤ r}

/-- The covariance of the massless free field, `∬ f(x) g(y)/|x - y|² dx dy`, divided by the same integral over `[-1,1]⁴ × [-1,1]⁴`
(the averages `T` are normalised by the variance of the sum over this cube). -/
noncomputable def freeCov (f g : Test) : ℝ := (∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * g z.2 * invSq z) / ∫ z in boxes 1, invSq z

/-- An orthogonal matrix as a map of `ℝ⁴`. -/
noncomputable def rot (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) where
  toFun := O.mulVec
  invFun := O.transpose.mulVec
  left_inv y := by simp [h]
  right_inv y := by simp [mul_eq_one_comm.1 h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The set `E` of natural numbers has density zero. -/
def DensityZero (E : Set ℕ) : Prop := Tendsto (fun N : ℕ => ((E ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0)

/-- **The limit at the critical coupling is the massless free field**, for most scales, counted logarithmically. -/
def CritFree (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(freeCov f f) / 2)))

/-- **Properties of the massless free field.** -/
def MasslessFree : Prop :=
  -- the integrals in `freeCov` exist
  (∀ r, IntegrableOn invSq (boxes r)) ∧ 0 < ∫ z in boxes 1, invSq z ∧
  EuclidCov freeCov ∧
  -- all rotations
  (∀ O h f g, freeCov (f.comp (rot O h)) (g.comp (rot O h)) = freeCov f g) ∧
  -- not only the vacuum: the vector `k f` of the one-particle space in `RealTime` has norm `freeCov (timeRefl f) f > 0`
  (∀ f g : Test, (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ g y) → (∃ y, f y ≠ 0) → (∃ y, g y ≠ 0) → 0 < freeCov f g) ∧
  RealTime freeCov

end FlatTriviality
