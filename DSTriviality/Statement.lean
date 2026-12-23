module

public import Mathlib

/-!
# The statements, with Mathlib only

This file states the results on flat space with Mathlib only and without the definitions of the rest of the project.  It has four parts.

1. **The flat theorem**, one page: the theorem of Aizenman and Duminil-Copin on flat space, in the version proved here.
2. **Real time**: the scaling limits at and below the critical coupling.
3. **The critical coupling**: the massless free field.
4. **Minkowski space**: the massless free field in real time.

In part 1 the definitions, `LimitsGaussian` and `LimitsNonzero` were written by another AI session than the one that wrote the proofs, except that `LimitsNonzero` was added by the latter.
`LimitsExist`, `StatesExist` and `HasCriticalCoupling` were added later.
Part 1 is proved in `Bridge.lean` and `Exist.lean`, part 2 in `BridgeMink.lean`, part 3 in `BridgeCrit.lean` and part 4 in `BridgeLorentz.lean`, for Ising spins and for `φ⁴` spins with any
`l > 0` and any real `b`.  `Challenge.lean` in the root folder repeats part 1, with the theorems, and `ChallengeMinkowski.lean` repeats what parts 3 and 4 need.  The parts are in one file because
`lake comparator` compares the names of auxiliary proofs too, and Lean shares these within a file.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal CompactlySupported RealInnerProductSpace Matrix SchwartzMap

namespace FlatTriviality

/-! ### The models -/

/-- The sites of the lattice `ℤ⁴`. -/
abbrev Site := Fin 4 → ℤ

/-- `x` and `y` are nearest neighbours: their `ℓ¹` distance is one. -/
def nbr (x y : Site) : Prop := ∑ i, (x i - y i).natAbs = 1

/-- The box `{-n, …, n}⁴`. -/
def cube (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

open Classical in
/-- The Boltzmann factor `exp(J ∑ φ_x φ_y)` in `V`, with the sum over the unordered pairs of nearest neighbours in `V`
(written as ordered pairs with a factor `1/2`). -/
noncomputable def boltz (J : ℝ) (V : Finset Site) (φ : V → ℝ) : ℝ :=
  Real.exp (J * ((1 / 2) * ∑ x : V, ∑ y : V, if nbr x y then φ x * φ y else 0))

/-- The Gibbs average of `F` in the finite set `V` with coupling `J`, free boundary conditions and single-spin measure `ρ`:
`∫ F(φ) boltz(φ) ∏ ρ(dφ_x) / ∫ boltz(φ) ∏ ρ(dφ_x)`.  The spins outside `V` are set to `0` in `F`. -/
noncomputable def gibbs (ρ : Measure ℝ) (J : ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) * boltz J V φ ∂Measure.pi fun _ => ρ) /
    ∫ φ : V → ℝ, boltz J V φ ∂Measure.pi fun _ => ρ

/-- The single-spin measure of the Ising model: mass one at `1` and at `-1`.  (The total mass cancels in `gibbs`.) -/
noncomputable def isingSpin : Measure ℝ := Measure.dirac 1 + Measure.dirac (-1)

/-- The single-spin measure `exp(-l s⁴ - b s²) ds` of the lattice `φ⁴` model.  (Not normalised: the total mass cancels in `gibbs`.) -/
noncomputable def phiSpin (l b : ℝ) : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (Real.exp (-(l * s ^ 4) - b * s ^ 2))

/-- `μ` is an infinite-volume state with coupling `J`: a limit in law of the Gibbs measures with free boundary conditions along a sequence of boxes
that grow to `ℤ⁴`. -/
def State (ρ : Measure ℝ) (J : ℝ) (μ : ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ,
    Tendsto (fun k => gibbs ρ J (cube (m k)) F) atTop (𝓝 (∫ φ, F φ ∂(μ : Measure (Site → ℝ))))

/-! ### The critical coupling -/

/-- Finite susceptibility: the sums `∑_{x ∈ cube n} ⟨φ_0 φ_x⟩`, with the average taken in the box `cube n`, are bounded in `n`. -/
def Subcrit (ρ : Measure ℝ) (J : ℝ) : Prop := ∃ C : ℝ, ∀ n, ∑ x ∈ cube n, gibbs ρ J (cube n) (fun φ => φ 0 * φ x) ≤ C

/-- `J` is positive and at most the critical coupling: every smaller coupling has finite susceptibility. -/
def AtMostCritical (ρ : Measure ℝ) (J : ℝ) : Prop := 0 < J ∧ ∀ J', 0 ≤ J' → J' < J → Subcrit ρ J'

/-! ### The averages -/

/-- `Σ_L`, the second moment `⟨(∑_{x ∈ cube L} φ_x)²⟩` of the sum of the spins in the box of size `L`. -/
noncomputable def Sig (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) : ℝ := ∫ φ, (∑ x ∈ cube L, φ x) ^ 2 ∂(μ : Measure (Site → ℝ))

/-- The rescaled average `T_f = Σ_L^(-1/2) ∑_x f(x/L) φ_x` of the field at scale `L`.  For `L > 0` and `f` with compact support the sum is finite. -/
noncomputable def T (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ :=
  (∑' x : Site, f (fun i => x i / L) * φ x) / √(Sig μ L)

/-! ### The statements, for a single-spin measure `ρ` -/

/-- **Every scaling limit is Gaussian.**  Take any couplings `J_n` with `0 < J_n ≤ J_c`, scales `L_n → ∞`, states `μ_n` with couplings `J_n`, and continuous
functions `f_1, …, f_k` with compact support.  If `(T_{f_1}, …, T_{f_k})` converges in law to `ν`, then `ν` is a centred Gaussian vector: under `ν` every
linear combination `∑ c_i x_i` has the law `gaussianReal 0 v` for some variance `v ≥ 0`.  Here `v = 0` is allowed; see `LimitsNonzero`. -/
def LimitsGaussian (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ)
  (_ : ∀ i, Continuous (f i)) (_ : ∀ i, HasCompactSupport (f i)) (ν : ProbabilityMeasure (Fin k → ℝ))
  (_ : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ),
  ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- **The limits are not zero.**  In the setting of `LimitsGaussian`, if `g = ∑ c_i f_i` is nonnegative, and at least `1` on `[-1,1]⁴`, then the variance
of `∑ c_i x_i` under the limit `ν` is at least `1`. -/
def LimitsNonzero (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ)
  (_ : ∀ i, Continuous (f i)) (_ : ∀ i, HasCompactSupport (f i)) (ν : ProbabilityMeasure (Fin k → ℝ))
  (_ : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ)
  (_ : ∀ y, 0 ≤ ∑ i, c i * f i y) (_ : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y),
  ∃ v : ℝ≥0, 1 ≤ v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- **Scaling limits exist.**  In the setting of `LimitsGaussian`, the vectors `(T_{f_1}, …, T_{f_k})` converge in law along a subsequence. -/
def LimitsExist (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ)
  (_ : ∀ i, Continuous (f i)) (_ : ∀ i, HasCompactSupport (f i)),
  ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ ν : ProbabilityMeasure (Fin k → ℝ), ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
    Tendsto (fun n => ∫ φ, F (fun i => T (μ (s n)) (L (s n)) (f i) φ) ∂(μ (s n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))

/-- **Infinite-volume states exist**, for every coupling `J ≥ 0`. -/
def StatesExist (ρ : Measure ℝ) : Prop := ∀ J : ℝ, 0 ≤ J → ∃ μ, State ρ J μ

/-- **The critical coupling is positive and finite**: there is a real number `J_c > 0` such that `AtMostCritical ρ J` means `0 < J ≤ J_c`. -/
def HasCriticalCoupling (ρ : Measure ℝ) : Prop := ∃ Jc : ℝ, 0 < Jc ∧ ∀ J, AtMostCritical ρ J ↔ 0 < J ∧ J ≤ Jc

/-! ## Real time

This part states what is proved about the step from Euclidean space to real (Minkowski) time.

* `EuclidCov C`: `C` is the covariance of a Gaussian field on Euclidean `ℝ⁴` that is invariant under translations and under the symmetries of the cube, and
  reflection positive.  **Invariance under all rotations is not part of it and is not proved in this part**; at the critical coupling see the next part.
* `RealTime C`: the quantum theory in real time that the reconstruction of Osterwalder and Schrader gives for such a covariance: a Hilbert space with a vacuum,
  a unitary time evolution with positive energy, unitary space translations, and no interaction (the last clause: coherent states over a one-particle space).
  Lorentz invariance would need the rotations.  **The Hilbert space may contain only the vacuum**: white noise satisfies `EuclidCov` too.
* `RealTimeLimits ρ`: every sequence of lattice models with single-spin measure `ρ` at or below the critical coupling has a subsequence with such a scaling limit.
-/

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

/-! ## The critical coupling

This part states what is proved at the critical coupling.

* `CritFree ρ`: at the critical coupling the characteristic functions of all smeared fields converge to those of the massless free field, along every
  sequence of scales `L_n → ∞` such that `⌊log₂ L_n⌋` avoids a set `E` of natural numbers of density zero, which may depend on `ρ` only.  No subsequence is taken.
  These are most scales counted logarithmically: one `j ∈ E` removes all `L` with `2^j ≤ L < 2^(j+1)`.
  **Nothing is said here about the scales in `E`**, and nothing about couplings that change with `n`.
* `MasslessFree`: the covariance of the massless free field, `∬ f(x) g(y)/|x - y|²` up to a factor, has all properties of `EuclidCov`, is invariant under all
  rotations, is strictly positive for nonnegative test functions (so the Hilbert space is more than the vacuum), and has a theory in real time (`RealTime`).
-/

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

/-! ## Minkowski space

The previous part says that at the critical coupling the limit is the Gaussian field on Euclidean `ℝ⁴` with covariance `freeCov`, that is `1/|x - y|²` up to a
factor.  This part states that the quantum theory which the reconstruction of Osterwalder and Schrader gives for
this covariance is the free massless scalar field on Minkowski space, with an explicit unitary representation of the Poincaré group.

* `OneParticle`: the one-particle space is `L²(d³p/2|p|)` on the forward light cone, with the Poincaré group acting by
  `(U(a, Λ) ψ)(p) = e^{i(a₀|p| - a·p)} ψ(Λ⁻¹p)`; energy `|p|` and momentum `p`.
* `FreeField`: the Hilbert space is the Fock space over it, with a unique vacuum, the Weyl operators `Φ h = exp(i φ(h))` of the field smeared with real Schwartz functions
  `h` on Minkowski space, covariance, commutation at spacelike separation, and cyclicity of the vacuum.
* `MinkowskiFree`: both exist, and the Hilbert space with its time evolution is the one reconstructed from `freeCov`.  The reconstruction uses the functionals
  `exp(i φ(f))` of the Euclidean field for real continuous `f` with compact support at positive times.

Coordinate `0` is the time, the metric is `diag(1, -1, -1, -1)`, `ħ = c = 1`.  Only Lorentz transformations that preserve the direction of time are considered (reflections
of space are included).  The field is normalised as in the first part, so its two-point function is `1/|x - y|²` divided by the constant `cubeInt`.
Not stated here: the unbounded operators `φ(h)` themselves (by Stone's theorem they are the generators of `t ↦ Φ (t h)`), and polynomials in them.
-/

/-! ### The light cone and the Lorentz group -/

/-- Three-dimensional momenta (and positions). -/
abbrev Mom := EuclideanSpace ℝ (Fin 3)

/-- The spatial part of a four-vector. -/
noncomputable def spatial (x : Fin 4 → ℝ) : Mom := WithLp.toLp 2 ![x 1, x 2, x 3]

/-- The invariant measure `d³p / 2|p|`. -/
noncomputable def cone : Measure Mom := volume.withDensity fun p => ENNReal.ofReal (1 / (2 * ‖p‖))

/-- The one-particle space `L²(d³p / 2|p|)`. -/
noncomputable abbrev OnePart := Lp ℂ 2 cone

/-- The metric. -/
def metric : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- Lorentz transformations that preserve the direction of time. -/
def Lorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * metric * Λ = metric ∧ 0 < Λ 0 0

/-- The Lorentz square `x₀² - x₁² - x₂² - x₃²`. -/
def lorentzSq (x : Fin 4 → ℝ) : ℝ := x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

/-- The four-momentum `(|p|, p)` of a massless particle. -/
noncomputable def fourMom (p : Mom) : Fin 4 → ℝ := ![‖p‖, p 0, p 1, p 2]

/-- The action of `Λ` on momenta: the spatial part of `Λ (|p|, p)`. -/
noncomputable def act (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Mom) : Mom := spatial (Λ *ᵥ fourMom p)

/-- The plane wave `e^{i(x₀|p| - x·p)}`. -/
noncomputable def wave (x : Fin 4 → ℝ) (p : Mom) : ℂ := Complex.exp (Complex.I * ((x 0 * ‖p‖ - ⟪spatial x, p⟫ : ℝ) : ℂ))

/-- The plane wave at the imaginary time `i y₀`: `e^{-y₀|p| - i y·p}`. -/
noncomputable def waveIm (y : Fin 4 → ℝ) (p : Mom) : ℂ := Complex.exp (-(y 0 : ℂ) * ‖p‖ - Complex.I * ⟪spatial y, p⟫)

/-- Real Schwartz functions on Minkowski space. -/
abbrev Schw := 𝓢(EuclideanSpace ℝ (Fin 4), ℝ)

/-- The value at the point `x`. -/
noncomputable def at' (h : Schw) (x : Fin 4 → ℝ) : ℝ := h (WithLp.toLp 2 x)

/-- The normalisation of `freeCov`: the integral of `1/|x - y|²` over `[-1,1]⁴ × [-1,1]⁴`. -/
noncomputable def cubeInt : ℝ := ∫ z in boxes 1, invSq z

/-- `h'` is `h` moved by the Poincaré transformation `x ↦ Λx + a`. -/
def Moved (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (h h' : Schw) : Prop := ∀ x, at' h' (Λ *ᵥ x + a) = at' h x

/-- The supports are compact and every point of the one is spacelike to every point of the other. -/
def Spacelike (h g : Schw) : Prop := HasCompactSupport h ∧ HasCompactSupport g ∧
  ∀ x y : Fin 4 → ℝ, WithLp.toLp 2 x ∈ tsupport h → WithLp.toLp 2 y ∈ tsupport g → lorentzSq (x - y) < 0

/-! ### One particle -/

/-- **The massless particle.**  `k f` is the vector of a Euclidean test function at positive times, `w h` the vector `φ(h)Ω` of a real test function on Minkowski
space, `U` the representation of the Poincaré group, `E z = exp(-z|p|)`. -/
structure OneParticle (k : Test → OnePart) (w : Schw → OnePart) (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (E : ℂ → OnePart →L[ℂ] OnePart) : Prop where
  /-- Euclidean test functions, with plane waves at imaginary time. -/
  k_eq : ∀ f, PosTime f → k f =ᵐ[cone] fun p => ((√(2 * Real.pi * cubeInt))⁻¹ : ℝ) * ∫ y, (f y : ℂ) * waveIm y p
  /-- Their inner products are the reflected covariance of the Euclidean field. -/
  k_inner : ∀ f g, PosTime f → PosTime g → inner ℂ (k f) (k g) = (freeCov (timeRefl f) g : ℂ)
  /-- They span a dense subspace, and `E` is the evolution reconstructed from Euclidean time translations. -/
  evol : Evolution k E
  /-- Test functions on Minkowski space, with plane waves at real time. -/
  w_eq : ∀ h, w h =ᵐ[cone] fun p => ((√(2 * Real.pi * cubeInt))⁻¹ : ℝ) * ∫ x, (at' h x : ℂ) * wave x p
  w_dense : Dense (Set.range w)
  /-- The Poincaré group: `(U(a, Λ) ψ)(p) = e^{i(a₀|p| - a·p)} ψ(Λ⁻¹p)`. -/
  U_eq : ∀ a Λ, Lorentz Λ → ∀ ψ, U a Λ ψ =ᵐ[cone] fun p => wave a p * ψ (act Λ⁻¹ p)
  U_unitary : ∀ a Λ, Lorentz Λ → ∀ φ ψ, inner ℂ (U a Λ φ) (U a Λ ψ) = inner ℂ φ ψ
  U_one : U 0 1 = 1
  U_mul : ∀ a b Λ M, Lorentz Λ → Lorentz M → U a Λ * U b M = U (a + Λ *ᵥ b) (Λ * M)
  U_cont : ∀ ψ, Continuous fun x : (Fin 4 → ℝ) × {Λ // Lorentz Λ} => U x.1 x.2.1 ψ
  /-- Translations of time are the evolution at imaginary `z`, translations of space are those of the Euclidean field. -/
  U_time : ∀ t : ℝ, U (timeVec (-t)) 1 = E (Complex.I * t)
  U_space : ∀ a, a 0 = 0 → ∀ f, PosTime f → U a 1 (k f) = k (shift a f)
  /-- Covariance.  Every Schwartz function can be moved by every Poincaré transformation. -/
  moved : ∀ a Λ h, Lorentz Λ → ∃ h', Moved a Λ h h'
  cov : ∀ a Λ h h', Lorentz Λ → Moved a Λ h h' → U a Λ (w h) = w h'
  /-- The two-point function `1/(|x - y|² - (x₀ - y₀ - iε)²)`, `ε → 0`: the continuation of `1/|x - y|²` to real time. -/
  two_point : ∀ h g, Tendsto (fun ε : ℝ => (cubeInt : ℂ)⁻¹ * ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ((at' h z.1 * at' g z.2 : ℝ) : ℂ) *
    (1 / (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2))) (𝓝[>] 0) (𝓝 (inner ℂ (w h) (w g)))

/-! ### The field -/

/-- **The free massless field.**  `H` is the Fock space with exponential vectors `e ψ`, vacuum `e 0`; `Γ` is the Poincaré group, `Φ h = exp(i φ(h))`, `E` the
time evolution at complex times. -/
structure FreeField {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (k : Test → OnePart) (w : Schw → OnePart)
    (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (e : OnePart → H) (E : ℂ → H →L[ℂ] H) (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H)
    (Φ : Schw → H →L[ℂ] H) : Prop where
  /-- Fock space. -/
  e_inner : ∀ φ ψ, inner ℂ (e φ) (e ψ) = Complex.exp (inner ℂ φ ψ)
  e_dense : Dense (Submodule.span ℂ (Set.range e) : Set H)
  /-- **`H` is the space reconstructed from the Euclidean field**: the vector of `exp(i φ(f))` is `exp(-freeCov f f / 2) e(i k f)` (as for `Φ h` below), the inner products are the reflected
  expectations `⟨exp(i φ(g) - i φ(θf))⟩`, these vectors are total and `E` is the evolution that translates them (all in `Evolution`). -/
  rec_inner : ∀ f g, PosTime f → PosTime g → inner ℂ ((Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • k f)) ((Real.exp (-(freeCov g g) / 2) : ℂ) • e (Complex.I • k g))
    = Real.exp (-(freeCov (g - timeRefl f) (g - timeRefl f)) / 2)
  rec_evol : Evolution (fun f => (Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • k f)) E
  /-- **The Poincaré group** acts by a strongly continuous unitary representation. -/
  Γ_e : ∀ a Λ, Lorentz Λ → ∀ ψ, Γ a Λ (e ψ) = e (U a Λ ψ)
  Γ_unitary : ∀ a Λ, Lorentz Λ → ∀ x y, inner ℂ (Γ a Λ x) (Γ a Λ y) = inner ℂ x y
  Γ_one : Γ 0 1 = 1
  Γ_mul : ∀ a b Λ M, Lorentz Λ → Lorentz M → Γ a Λ * Γ b M = Γ (a + Λ *ᵥ b) (Λ * M)
  Γ_cont : ∀ x, Continuous fun y : (Fin 4 → ℝ) × {Λ // Lorentz Λ} => Γ y.1 y.2.1 x
  /-- Translation in time is the reconstructed evolution, whose energy is `≥ 0` (`Evolution`). -/
  Γ_time : ∀ t : ℝ, Γ (timeVec (-t)) 1 = E (Complex.I * t)
  /-- **The vacuum** is invariant, normalised, and the only vector invariant under translations of space, up to factors. -/
  vac_norm : ‖e 0‖ = 1
  vac_inv : ∀ a Λ, Lorentz Λ → Γ a Λ (e 0) = e 0
  vac_unique : ∀ x, (∀ a, a 0 = 0 → Γ a 1 x = x) → ∃ c : ℂ, x = c • e 0
  /-- **The field**: `Φ h = exp(i φ(h))` is unitary, `Φ 0 = 1`, with the commutation relations in the form of Weyl; `t ↦ Φ (t h)` is a continuous group. -/
  Φ_unitary : ∀ h x y, inner ℂ (Φ h x) (Φ h y) = inner ℂ x y
  Φ_zero : Φ 0 = 1
  Φ_mul : ∀ h g, Φ h * Φ g = Complex.exp (-Complex.I * ((inner ℂ (w h) (w g)).im : ℂ)) • Φ (h + g)
  Φ_cont : ∀ h x, Continuous fun t : ℝ => Φ (t • h) x
  /-- The field creates the vectors `w h`, and its vacuum expectations are Gaussian: no interaction. -/
  Φ_e : ∀ h ψ, Φ h (e ψ) = Complex.exp (-(‖w h‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • w h) ψ) • e (ψ + Complex.I • w h)
  Φ_vac : ∀ h, inner ℂ (e 0) (Φ h (e 0)) = Complex.exp (-(‖w h‖ : ℂ) ^ 2 / 2)
  /-- **Covariance under the Poincaré group.** -/
  Φ_cov : ∀ a Λ h h', Lorentz Λ → Moved a Λ h h' → Γ a Λ * Φ h = Φ h' * Γ a Λ
  /-- **Locality**: fields at spacelike separation commute. -/
  Φ_local : ∀ h g, Spacelike h g → Φ h * Φ g = Φ g * Φ h
  /-- The vacuum is cyclic for the field. -/
  Φ_cyclic : Dense (Submodule.span ℂ (Set.range fun h => Φ h (e 0)) : Set H)

/-- **The theory in real time that belongs to `freeCov` is the free massless field on Minkowski space.** -/
def MinkowskiFree : Prop := ∃ (k : Test → OnePart) (w : Schw → OnePart) (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (E₁ : ℂ → OnePart →L[ℂ] OnePart),
  OneParticle k w U E₁ ∧ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : OnePart → H) (E : ℂ → H →L[ℂ] H)
    (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H) (Φ : Schw → H →L[ℂ] H), FreeField k w U e E Γ Φ

end FlatTriviality
