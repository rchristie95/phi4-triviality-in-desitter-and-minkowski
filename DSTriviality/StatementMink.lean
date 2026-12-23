module

public import DSTriviality.Statement

/-!
# The scaling limits in real time, on two pages

This file states, with Mathlib and `Statement.lean` only, what is proved about the step from Euclidean space to real (Minkowski) time.

* `EuclidCov C`: `C` is the covariance of a Gaussian field on Euclidean `ℝ⁴` that is invariant under translations and under the symmetries of the cube, and
  reflection positive.  **Invariance under all rotations is not part of it and is not proved.**
* `RealTime C`: the quantum theory in real time that the reconstruction of Osterwalder and Schrader gives for such a covariance: a Hilbert space with a vacuum,
  a unitary time evolution with positive energy, unitary space translations, and no interaction (the last clause: coherent states over a one-particle space).
  Lorentz invariance would need the rotations.  **The Hilbert space may contain only the vacuum**: white noise satisfies `EuclidCov` too.
* `RealTimeLimits ρ`: every sequence of lattice models with single-spin measure `ρ` at or below the critical coupling has a subsequence with such a scaling limit.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace FlatTriviality

/-- Test functions: continuous with compact support on `ℝ⁴`.  Coordinate `0` is the time. -/
abbrev Test := C_c(Fin 4 → ℝ, ℝ)

/-- `f ∘ e`. -/
def Test.comp (f : Test) (e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ)) : Test := ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩, f.hasCompactSupport.comp_homeomorph e⟩

/-- The translate `f(y - a)`. -/
def shift (a : Fin 4 → ℝ) (f : Test) : Test := f.comp (Homeomorph.subRight a)

/-- The symmetries of the cube: `y ↦ (s_i y_σ(i))_i` with signs `s`. -/
def cubeSym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) where
  toFun y i := ((s i : ℤ) : ℝ) * y (σ i)
  invFun y i := ((s (σ.symm i) : ℤ) : ℝ) * y (σ.symm i)
  left_inv y := by
    ext i
    rcases Int.units_eq_one_or (s (σ.symm i)) with h | h <;> simp [h]
  right_inv y := by
    ext i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection of time, `y₀ ↦ -y₀`. -/
def timeRefl (f : Test) : Test := f.comp (cubeSym 1 (Function.update 1 0 (-1)))

/-- `f` lives at positive times. -/
def PosTime (f : Test) : Prop := ∀ y, f y ≠ 0 → 0 < y 0

/-- The covariance of a reflection-positive Gaussian field on Euclidean `ℝ⁴`, with the symmetries of the lattice and all translations. -/
structure EuclidCov (C : Test → Test → ℝ) : Prop where
  symm : ∀ f g, C f g = C g f
  add : ∀ f g h, C (f + g) h = C f h + C g h
  smul : ∀ (c : ℝ) f g, C (c • f) g = c * C f g
  nonneg : ∀ f, 0 ≤ C f f
  /-- `C` is continuous for uniform convergence with supports in a fixed box. -/
  bound : ∀ r : ℝ, ∃ B : ℝ, ∀ f g : Test, (∀ y, f y ≠ 0 → ‖y‖ ≤ r) → (∀ y, g y ≠ 0 → ‖y‖ ≤ r) → ∀ M N : ℝ, (∀ y, |f y| ≤ M) → (∀ y, |g y| ≤ N) → |C f g| ≤ B * M * N
  transl : ∀ a f g, C (shift a f) (shift a g) = C f g
  cube : ∀ σ s f g, C (f.comp (cubeSym σ s)) (g.comp (cubeSym σ s)) = C f g
  /-- Reflection positivity. -/
  refl_pos : ∀ f, PosTime f → 0 ≤ C (timeRefl f) f

/-- The translation by `t` in time. -/
def timeVec (t : ℝ) : Fin 4 → ℝ := Pi.single 0 t

/-- Unitary time evolution with positive energy on a Hilbert space `H`, for vectors `v f` labelled by test functions at positive times.
`E z` is `exp(-zH)` for `Re z ≥ 0`: Euclidean time for real `z`, real time `exp(-itH)` for `z = i t`.  That it is a contraction for all `Re z ≥ 0` says `H ≥ 0`. -/
structure Evolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : Test → H) (E : ℂ → H →L[ℂ] H) : Prop where
  dense : Dense (Submodule.span ℂ (v '' {f | PosTime f}) : Set H)
  euclid : ∀ t : ℝ, 0 ≤ t → ∀ f, PosTime f → E t (v f) = v (shift (timeVec t) f)
  zero : E 0 = 1
  add : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → E (z + w) = E z * E w
  contr : ∀ z : ℂ, 0 ≤ z.re → ∀ x, ‖E z x‖ ≤ ‖x‖
  adj : ∀ z : ℂ, 0 ≤ z.re → ∀ x y, inner ℂ (E z x) y = inner ℂ x (E (star z) y)
  holo : DifferentiableOn ℂ E {z | 0 < z.re}
  cont : ∀ x, ContinuousOn (fun z => E z x) {z | 0 ≤ z.re}
  unitary : ∀ t : ℝ, ∀ x y, inner ℂ (E (Complex.I * t) x) (E (Complex.I * t) y) = inner ℂ x y

/-- The quantum theory in real time that belongs to the Gaussian field with covariance `C`. -/
def RealTime (C : Test → Test → ℝ) : Prop :=
  -- the Hilbert space; `v f` is the vector of the functional `exp(i φ(f))`, `v 0` is the vacuum, `E` the time evolution, `W` the translations of space
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Test → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 4 → ℝ) → H →L[ℂ] H),
    -- the inner product is the reflected expectation `⟨exp(i φ(g) - i φ(θf))⟩` of the Euclidean field
    (∀ f g, PosTime f → PosTime g → inner ℂ (v f) (v g) = Real.exp (-(C (g - timeRefl f) (g - timeRefl f)) / 2)) ∧
    Evolution v E ∧ ‖v 0‖ = 1 ∧ (∀ z : ℂ, 0 ≤ z.re → E z (v 0) = v 0) ∧
    (∀ a, a 0 = 0 → (∀ f, PosTime f → W a (v f) = v (shift a f)) ∧ (∀ x y, inner ℂ (W a x) (W a y) = inner ℂ x y) ∧ (∀ z : ℂ, 0 ≤ z.re → W a * E z = E z * W a) ∧
      ∀ b, b 0 = 0 → W (a + b) = W a * W b) ∧
    (∀ x, ContinuousOn (fun a => W a x) {a | a 0 = 0}) ∧
    -- no interaction: `H` is the Fock space over a one-particle space `K` with evolution `E₁`, and `v f` is a multiple of the coherent state of `k f`
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (k : Test → K) (E₁ : ℂ → K →L[ℂ] K),
      (∀ f g, PosTime f → PosTime g → inner ℂ (k f) (k g) = C (timeRefl f) g) ∧ Evolution k E₁ ∧
      ∀ z : ℂ, 0 ≤ z.re → ∀ f g, PosTime f → PosTime g → inner ℂ (v f) (E z (v g)) = Real.exp (-(C f f + C g g) / 2) * Complex.exp (inner ℂ (k f) (E₁ z (k g)))

/-- **Scaling limits in real time.**  Along a subsequence `ns` the characteristic functions of all smeared fields converge to those of a Gaussian field whose
covariance `C` is reflection positive and not zero, and `C` has a quantum theory in real time without interaction. -/
def RealTimeLimits (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)), ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ EuclidCov C ∧
    (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) ∧
    (∀ f : Test, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) → 1 ≤ C f f) ∧ RealTime C

end FlatTriviality
