import RealTime.LatStatement
import RealTime.LatBump

/-!
# Fields at sharp times and words on anti-de Sitter space: definitions

The half-space `x₃ > 0` of `ℝ⁴` is Euclidean anti-de Sitter space in Poincaré coordinates; coordinate `0` is the time, and space is `{(x₁, x₂, x₃) : x₃ > 0} ⊂ ℝ³`.  As functions on `Fin 3 → ℝ`, the coordinate `2` is the distance `x₃` from the boundary.
-/

open MeasureTheory Filter Topology Finset

namespace RealTime.Lat

open FlatTriviality
open RealTime.AdsT (HTest PosT)

/-- Real continuous functions on space `{x₃ > 0}` with compact support *inside* the open half-space. -/
abbrev SpaceTest := {h : Test3 // tsupport h ⊆ {y | 0 < y 2}}

/-- **The field of anti-de Sitter space smeared with a test function `f` of Euclidean time and space**, at the lattice spacing `a`: the coefficients `q a³ y₃⁻³ f(y)`, `y = a x`, of `φ_x`.
With `q = √(J/s)` this is `∑ a⁴ y₃⁻⁴ f(y) (y₃ χ(y))/√s`, `χ = √J φ/a`, the field `y₃ χ` integrated with the volume `d⁴y/y₃⁴` (`Gap.chiH`). -/
noncomputable def smearA (q a : ℝ) (f : HTest) : Site →₀ ℝ := fs fun x => q * a ^ 3 * (((a * x 3) ^ 3)⁻¹ * f.1 fun i => a * x i)

/-- **The field of anti-de Sitter space at time zero, smeared with a function `h` of space only**: the coefficients `q a² y₃⁻³ h(y)`, `y = a p`, of `φ(0, p)`.  The factor `a` less than in `smearA` is the missing integration over time. -/
noncomputable def sharpA (q a : ℝ) (h : SpaceTest) : (Fin 3 → ℤ) →₀ ℝ := fs fun p => q * a ^ 2 * (((a * p 2) ^ 3)⁻¹ * h.1 fun i => a * p i)

/-- The test function `b_ε(y₀) h(y₁, y₂, y₃)` on the half-space, where `b_ε ≥ 0` is a tent function with support `[0, ε]` and integral one.  For `ε → 0` it concentrates at time zero. -/
noncomputable def tenA (ε : ℝ) (h : SpaceTest) : HTest := ⟨ten ε h.1, by
  have c : IsClosed ((fun y : Fin 4 → ℝ => Fin.tail y) ⁻¹' tsupport h.1) := (isClosed_tsupport _).preimage (by unfold Fin.tail; fun_prop)
  have s : Function.support (ten ε h.1) ⊆ (fun y : Fin 4 → ℝ => Fin.tail y) ⁻¹' tsupport h.1 := fun y hy => subset_tsupport _ (mul_ne_zero_iff.1 hy).2
  exact (closure_minimal s c).trans fun y hy => h.2 hy⟩

lemma tenA_pos (ε : ℝ) (h : SpaceTest) : PosT (tenA ε h) := ten_pos ε h.1

/-- **The one-particle vector `φ(h) Ω` of the field at the sharp time zero**: the limit of the vectors of the fields smeared with `b_ε(y₀) h`. -/
def IsAdsSharp {K : Type*} [NormedAddCommGroup K] (k : HTest → K) (h : SpaceTest) (ψ : K) : Prop := Tendsto (fun ε => k (tenA ε h)) (𝓝[>] 0) (𝓝 ψ)

/-- **The Fock space structure of a theory `AdsT.Theory`**: exponential vectors `e φ` for `φ` in the one-particle space, `⟨e φ, e ψ⟩ = exp ⟨φ, ψ⟩`, which span the Hilbert space;
the vector of `exp(i φ(f)) Ω` is `exp(-C(f,f)/2) e(i k f)`, and the evolution acts on exponential vectors by the evolution `E₁` of one particle. -/
structure Coherent (C : HTest → HTest → ℝ) {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (w : HTest → G) (EE : ℂ → G →L[ℂ] G) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (e : K → G) : Prop where
  ip : ∀ φ ψ, inner ℂ (e φ) (e ψ) = Complex.exp (inner ℂ φ ψ)
  dense : Dense (Submodule.span ℂ (Set.range e) : Set G)
  vec : ∀ f, PosT f → w f = (Real.exp (-(C f f) / 2) : ℂ) • e (Complex.I • k f)
  evo : ∀ z : ℂ, 0 ≤ z.re → ∀ φ, EE z (e φ) = e (E₁ z φ)

/-- `A` is the operator `exp(i φ(ψ))` on the Fock space with exponential vectors `e`: the Weyl operator of the one-particle vector `ψ`.  (`IsWeyl` for a general one-particle space.) -/
def IsWeylOp {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : K → G) (ψ : K) (A : G →L[ℂ] G) : Prop :=
  ∀ φ, A (e φ) = Complex.exp (-(‖ψ‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • ψ) φ) • e (φ + Complex.I • ψ)

section wick
variable {K X : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (E₁ : ℂ → K →L[ℂ] K) (ψ : X → K)

/-- The one-particle vector created by a word: `χ(z₁, h₁; l) = ψ(h₁) + E₁(z₁) χ(l)`. -/
def createdA : List (ℂ × X) → K
  | [] => 0
  | p :: l => ψ p.2 + E₁ p.1 (createdA l)

/-- Wick's theorem for exponentials: `∑_j ‖ψ_j‖²/2 + ∑_{i<j} ⟨ψ_i, E₁(z_i + ⋯ + z_{j-1}) ψ_j⟩`, `ψ_j = ψ(h_j)`. -/
noncomputable def wickA : List (ℂ × X) → ℂ
  | [] => 0
  | p :: l => (‖ψ p.2‖ : ℂ) ^ 2 / 2 + inner ℂ (ψ p.2) (E₁ p.1 (createdA E₁ ψ l)) + wickA l

end wick

end RealTime.Lat
