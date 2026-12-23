module

public import DSTriviality.StatementCrit
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The massless free field on Minkowski space, on three pages

`StatementCrit.lean` says that at the critical coupling the limit is the Gaussian field on Euclidean `ℝ⁴` with covariance `freeCov`, that is `1/|x - y|²` up to a
factor.  This file states, with Mathlib and the earlier statement files only, that the quantum theory which the reconstruction of Osterwalder and Schrader gives for
this covariance is the free massless scalar field on Minkowski space, with an explicit unitary representation of the Poincaré group.

* `OneParticle`: the one-particle space is `L²(d³p/2|p|)` on the forward light cone, with the Poincaré group acting by
  `(U(a, Λ) ψ)(p) = e^{i(a₀|p| - a·p)} ψ(Λ⁻¹p)`; energy `|p|` and momentum `p`.
* `FreeField`: the Hilbert space is the Fock space over it, with a unique vacuum, the Weyl operators `Φ h = exp(i φ(h))` of the field smeared with real Schwartz functions
  `h` on Minkowski space, covariance, commutation at spacelike separation, and cyclicity of the vacuum.
* `MinkowskiFree`: both exist, and the Hilbert space with its time evolution is the one reconstructed from `freeCov`.  The reconstruction uses the functionals
  `exp(i φ(f))` of the Euclidean field for real continuous `f` with compact support at positive times.

Coordinate `0` is the time, the metric is `diag(1, -1, -1, -1)`, `ħ = c = 1`.  Only Lorentz transformations that preserve the direction of time are considered (reflections
of space are included).  The field is normalised as in `Statement.lean`, so its two-point function is `1/|x - y|²` divided by the constant `cubeInt`.
Not stated here: the unbounded operators `φ(h)` themselves (by Stone's theorem they are the generators of `t ↦ Φ (t h)`), and polynomials in them.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix SchwartzMap

namespace FlatTriviality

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
