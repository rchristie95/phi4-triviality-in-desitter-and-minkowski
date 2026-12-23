module

public import DSTriviality.Statement

/-!
# Anti-de Sitter space, on two pages

Euclidean anti-de Sitter space in four dimensions is the half-space `z > 0` of `ℝ⁴` with the metric `(dx² + dz²)/z²`.  The lattice is the part `x₃ > 0` of `ℤ⁴`, with spacing `1/L`, so
that the site `x` is the point `y = x/L` with `z = x₃/L`; the hyperbolic length of an edge is about `1/x₃` and is not the same everywhere.  The lattice field `φ_x` is
the field of anti-de Sitter space divided by `z` (and by a constant).  In this variable the action of a field with bare mass `M²` (in units of the curvature radius) is the
nearest-neighbour action of flat space plus the term `½ J (M² + 2) φ_x²/x₃²`; the `2` comes from the curvature.  The spins outside the half-space are zero.

This file states, with Mathlib and `Statement.lean` only, what is proved in `BridgeAdS.lean`.

* `Ads ρ K`, with `K = phiK` for `φ⁴` spins and `K = isingK` for Ising spins, where the mass is in the couplings: **for bare masses `M² ≥ -2`, every scaling limit of the
  field smeared with test functions supported inside anti-de Sitter space is Gaussian** (`AdsGauss`).  The coupling `J_n` is at most the critical coupling of `ℤ⁴`, and `M²_n ≥ -2` may
  change along the sequence.  The parameters of the single-spin measure are fixed.
* `UrsellMono`: for finite Ising models `-U₄` increases with the couplings.  This is the inequality of Camia, Jiang and Newman for four points, on which the proof rests.

**What is not said.**  The fields are divided by the size `√(Sig μ L)` of the field on `ℤ⁴`, and a limit may be zero: nothing here excludes this.  `StatementAdS2.lean` excludes it for bounded bare masses.
Nothing is said about `M² < -2`, about other boundary conditions, about correlations at the boundary `z = 0`, about the symmetries of the limits, or about their mass.
`M²` is the parameter in the lattice action, not the mass of a limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace FlatTriviality

/-- Gibbs average on `V` with weight `exp(½ ∑ K(x,y) φ_x φ_y)`; the spins outside `V` are zero. -/
noncomputable def gibbsK (ρ : Measure ℝ) (K : Site → Site → ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) * Real.exp ((1 / 2) * ∑ x : V, ∑ y : V, K x y * φ x * φ y) ∂Measure.pi fun _ => ρ) /
    ∫ φ : V → ℝ, Real.exp ((1 / 2) * ∑ x : V, ∑ y : V, K x y * φ x * φ y) ∂Measure.pi fun _ => ρ

/-- The part of the cube in the half-space. -/
def half (n : ℕ) : Finset Site := (cube n).filter fun x => 0 < x 3

open Classical in
/-- `J` between neighbours, and the term `-½ J (M² + 2) φ_x²/x₃²` in the exponent. -/
noncomputable def phiK (J M2 : ℝ) (x y : Site) : ℝ := if nbr x y then J else if x = y then -(J * (M2 + 2) / (x 3 : ℝ) ^ 2) else 0

open Classical in
/-- For Ising spins `φ_x² = 1`, and the mass is in the couplings: `J (1 - (M² + 2)/(8 x₃ y₃))`, or `0` if this is negative. -/
noncomputable def isingK (J M2 : ℝ) (x y : Site) : ℝ := if nbr x y then J * max 0 (1 - (M2 + 2) / (8 * (x 3 : ℝ) * (y 3 : ℝ))) else 0

/-- Infinite-volume state on the half-space: limit in law along the half cubes. -/
def AdsState (ρ : Measure ℝ) (K : Site → Site → ℝ) (σ : ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ,
    Tendsto (fun k => gibbsK ρ K (half (m k)) F) atTop (𝓝 (∫ φ, F φ ∂(σ : Measure (Site → ℝ))))

/-- The field of anti-de Sitter space smeared with `f`, with the volume `d⁴y/z⁴`: `∑ z⁻⁴ f(y) (z φ_x)` with `y = x/L`, divided by `√S`. -/
noncomputable def TA (S : ℝ) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ :=
  (∑' x : Site, ((x 3 / L : ℝ) ^ 4)⁻¹ * f (fun i => x i / L) * ((x 3 / L : ℝ) * φ x)) / √S

/-- A test function inside anti-de Sitter space. -/
def Inside (f : (Fin 4 → ℝ) → ℝ) : Prop := Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ {y | 0 < y 3}

/-- A sequence of models: couplings, bare masses, scales, states `μ_n` on `ℤ⁴`, which only give the size of the field, and states `σ_n` on the half-space. -/
structure Seq (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) (J M2 : ℕ → ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  crit : ∀ n, AtMostCritical ρ (J n)
  mass : ∀ n, -2 ≤ M2 n
  scale : Tendsto L atTop atTop
  flat : ∀ n, State ρ (J n) (μ n)
  ads : ∀ n, AdsState ρ (K (J n) (M2 n)) (σ n)

/-- The vector `(T_{f_1}, …, T_{f_k})` converges in law to `ν`. -/
def ToLaw {k : ℕ} (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (f : Fin k → (Fin 4 → ℝ) → ℝ) (ν : ProbabilityMeasure (Fin k → ℝ)) : Prop :=
  ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => TA (Sig (μ n) (L n)) (L n) (f i) φ) ∂(σ n : Measure (Site → ℝ))) atTop
    (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))

/-- **Every scaling limit inside anti-de Sitter space is Gaussian** (possibly zero). -/
def AdsGauss (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) →
  ∀ ν, ToLaw L μ σ f ν → ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- The same without a limit: the variances are bounded, and the characteristic functions approach those of normal laws. -/
def AdsNear (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → ∀ f, Inside f →
  (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
  Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(σ n : Measure (Site → ℝ))
    - Real.exp (-(∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2)) atTop (𝓝 0)

/-- The objects exist: the states on `ℤ⁴` and on the half-space, and scaling limits along subsequences. -/
def AdsExist (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop :=
  (∀ J M2, AtMostCritical ρ J → -2 ≤ M2 → (∃ μ, State ρ J μ) ∧ ∃ σ, AdsState ρ (K J M2) σ) ∧
  ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) →
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLaw (fun n => L (s n)) (fun n => μ (s n)) (fun n => σ (s n)) f ν

/-- Triviality in anti-de Sitter space for bare masses `M² ≥ -2`, with the field zero at the boundary. -/
def Ads (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := AdsGauss ρ K ∧ AdsNear ρ K ∧ AdsExist ρ K

/-! ### The inequality for finite Ising models -/

/-- The spin `±1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Average in the Ising model on a finite set, with weight `exp(½ ∑ J(x,y) σ_x σ_y)`. -/
noncomputable def isAv {ι : Type} [Fintype ι] [DecidableEq ι] (J : ι → ι → ℝ) (F : (ι → ℝ) → ℝ) : ℝ :=
  (∑ s : ι → Bool, F (fun x => spin (s x)) * Real.exp ((1 / 2) * ∑ x, ∑ y, J x y * spin (s x) * spin (s y))) /
    ∑ s : ι → Bool, Real.exp ((1 / 2) * ∑ x, ∑ y, J x y * spin (s x) * spin (s y))

/-- The Ursell function of four spins, which need not be different. -/
noncomputable def ursell4 {ι : Type} [Fintype ι] [DecidableEq ι] (J : ι → ι → ℝ) (a b c d : ι) : ℝ :=
  isAv J (fun s => s a * s b * s c * s d) - isAv J (fun s => s a * s b) * isAv J (fun s => s c * s d) - isAv J (fun s => s a * s c) * isAv J (fun s => s b * s d)
    - isAv J (fun s => s a * s d) * isAv J (fun s => s b * s c)

/-- **`-U₄` increases with the couplings.** -/
def UrsellMono : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J J' : ι → ι → ℝ), (∀ x y, J x y = J y x) → (∀ x y, J' x y = J' y x) → (∀ x y, 0 ≤ J' x y) → (∀ x y, J' x y ≤ J x y) →
  ∀ a b c d, -ursell4 J' a b c d ≤ -ursell4 J a b c d

end FlatTriviality
