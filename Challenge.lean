module

public import Mathlib

/-!
# Triviality of the critical Ising and φ⁴ models on ℤ⁴

This file only states the results, with Mathlib only.  **Each `sorry` below is a placeholder, not a gap in a proof**: the format of the Palomar registry asks for
a file of statements without proofs.  `Solution.lean` proves all ten theorems, without `sorry`, and `lake comparator` checks that its statements are the same as here.

**The result.**  Take the nearest-neighbour model on `ℤ⁴` with free boundary conditions and either Ising spins `±1`, or real spins with single-spin density
`exp(-l s⁴ - b s²)`, `l > 0`, `b` real.  Take couplings `J_n` at or below the critical coupling, scales `L_n → ∞`, and the averages
`T_f = Σ^(-1/2) ∑_x f(x/L_n) φ_x` of the infinite-volume field, with `f` continuous with compact support and `Σ` the second moment of the sum of the spins in
the box of size `L_n`.  Then every limit in law of `(T_{f_1}, …, T_{f_k})` is a centred Gaussian vector.  For each of the two models there are five theorems:

* `…_gaussian`: every scaling limit is Gaussian;
* `…_nonzero`: the limits are not zero;
* `…_limits_exist`: along a subsequence the averages converge in law;
* `…_states_exist`: infinite-volume states exist;
* `…_critical_coupling`: the critical coupling is positive and finite.

The last three show that the hypotheses of the first two can be met.

**Source.**  This is a version of Theorem 1.2 of M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄
models*, Annals of Mathematics 194 (2021), 163–235, arXiv:1912.07973.  The theorem and the strategy of the proof are theirs.

**Differences from the source.**
* There the size `R` of the finite box and the scale `L` go to infinity together, with `R/L → ∞`.  Here the infinite-volume state is taken first, and then `L → ∞`.
* There the parameters of the single-spin measure may change along the sequence.  Here only the coupling `J_n` may; `l` and `b` are fixed.
* There the critical coupling is defined by the correlation length, here by the finiteness of the susceptibility (`Subcrit`).  That these agree is standard,
  but it is not proved here.
* There the deviation from a Gaussian law is bounded by a power of `log L`.  Here there is no rate.
* No relation between `L_n` and the correlation length is assumed here.

The limits are joint laws of finitely many averages; a random field on `ℝ⁴` is not constructed.  Everything is Euclidean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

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

/-! ### The theorems -/

/-- **Ising: every scaling limit at or below the critical coupling is Gaussian.** -/
theorem ising_gaussian : LimitsGaussian isingSpin := by
  sorry

/-- **`φ⁴`: every scaling limit at or below the critical coupling is Gaussian**, for any fixed `l > 0` and real `b`. -/
theorem phi_gaussian {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsGaussian (phiSpin l b) := by
  sorry

/-- Ising: the scaling limits are not zero. -/
theorem ising_nonzero : LimitsNonzero isingSpin := by
  sorry

/-- `φ⁴`: the scaling limits are not zero. -/
theorem phi_nonzero {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsNonzero (phiSpin l b) := by
  sorry

/-- Ising: scaling limits exist along subsequences. -/
theorem ising_limits_exist : LimitsExist isingSpin := by
  sorry

/-- `φ⁴`: scaling limits exist along subsequences. -/
theorem phi_limits_exist {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsExist (phiSpin l b) := by
  sorry

/-- Ising: infinite-volume states exist, for every coupling `J ≥ 0`. -/
theorem ising_states_exist : StatesExist isingSpin := by
  sorry

/-- `φ⁴`: infinite-volume states exist, for every coupling `J ≥ 0`. -/
theorem phi_states_exist {l : ℝ} (hl : 0 < l) (b : ℝ) : StatesExist (phiSpin l b) := by
  sorry

/-- Ising: the critical coupling is positive and finite. -/
theorem ising_critical_coupling : HasCriticalCoupling isingSpin := by
  sorry

/-- `φ⁴`: the critical coupling is positive and finite. -/
theorem phi_critical_coupling {l : ℝ} (hl : 0 < l) (b : ℝ) : HasCriticalCoupling (phiSpin l b) := by
  sorry

end FlatTriviality
