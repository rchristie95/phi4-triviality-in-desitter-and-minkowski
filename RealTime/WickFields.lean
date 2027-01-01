import RealTime.WickDefs

/-!
# Quantum fields as unbounded operators: definitions

`FieldOps Φ S Ω D φ Ω₀`: the field operators `φ h` that belong to the unitary operators `Φ h = exp(i φ(h))`, on a common dense invariant domain `D`, with Wick's theorem.
Used in `WickStatement.lean` for Minkowski, de Sitter and anti-de Sitter space.
-/

open Filter Topology
open scoped ComplexConjugate InnerProductSpace ComplexOrder

namespace RealTime.Wick

variable {T : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **Wightman function** `⟨Ω, φ(h₁) φ(h₂) ⋯ φ(hₙ) Ω⟩` for the list `[h₁, …, hₙ]` of test functions. -/
noncomputable def wightman {D : Submodule ℂ H} (φ : T → D →ₗ[ℂ] D) (Ω : D) (l : List T) : ℂ := inner ℂ (Ω : H) ((l.map φ).prod Ω : H)

/-- The Wightman function of the fields `φ(h i)` with `i` in the set `s`, in increasing order of `i`. -/
noncomputable def wightmanOn {D : Submodule ℂ H} (φ : T → D →ₗ[ℂ] D) (Ω : D) {n : ℕ} (h : Fin n → T) (s : Finset (Fin n)) : ℂ := wightman φ Ω (s.sort.map h)

variable [AddCommGroup T] [Module ℝ T] [CompleteSpace H]

/-- **The field operators.**  `Φ h` are unitary operators on `H`, labelled by test functions `h`, `Ω` is the vacuum, `S` the two-point function.  `φ h` is the field operator that belongs to `Φ h`, as a linear
map of the domain `D`; the vacuum as an element of `D` is `Ω₀`. -/
structure FieldOps (Φ : T → H →L[ℂ] H) (S : T → T → ℂ) (Ω : H) (D : Submodule ℂ H) (φ : T → D →ₗ[ℂ] D) (Ω₀ : D) : Prop where
  vac : (Ω₀ : H) = Ω
  /-- `D` is the set of polynomials in the fields applied to the vacuum.  It is mapped to itself by all `φ h` (this is in the type of `φ`), and it is dense: **the vacuum is cyclic for the polynomials
  in the fields**. -/
  span : D = Submodule.span ℂ (Set.range fun l : List T => ((l.map φ).prod Ω₀ : H))
  dense : Dense (D : Set H)
  /-- **`φ h` generates `Φ`**: on `D`, `d/dt Φ(t h) x = i φ(h) x` at `t = 0`. -/
  gen : ∀ h (x : D), HasDerivAt (fun t : ℝ => Φ (t • h) (x : H)) (Complex.I • (φ h x : H)) 0
  /-- Hermitian. -/
  symm : ∀ h (x y : D), inner ℂ (φ h x : H) (y : H) = inner ℂ (x : H) (φ h y : H)
  /-- **Essentially self-adjoint**: the closure of `φ h` is a self-adjoint operator `A` (in the sense of Mathlib), and `A` is the full generator of `t ↦ Φ(t h)`: a vector `x` is in the domain of `A`, with
  `A x = y`, if and only if `d/dt Φ(t h) x = i y` at `t = 0`. -/
  selfAdjoint : ∀ h, ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧ (A.graph : Set (H × H)) = closure (Set.range fun x : D => ((x : H), (φ h x : H))) ∧
    ∀ x y, (x, y) ∈ A.graph ↔ HasDerivAt (fun t : ℝ => Φ (t • h) x) (Complex.I • y) 0
  /-- Real linear in the test function. -/
  add : ∀ h g, φ (h + g) = φ h + φ g
  smul : ∀ (c : ℝ) h, φ (c • h) = (c : ℂ) • φ h
  /-- **The commutation relations** `[φ(h), φ(g)] = S(h, g) - S(g, h) = 2i Im S(h, g)`, a number. -/
  comm : ∀ h g, φ h * φ g - φ g * φ h = (2 * Complex.I * ((S h g).im : ℂ)) • 1
  /-- **Wick's theorem**: the Wightman functions are the sums over all pairings of products of two-point functions, with the two fields of a pair in the same order as in the product. -/
  wick : ∀ (n : ℕ) (h : Fin n → T), wightman φ Ω₀ (List.ofFn h) = pairSum (fun i j => S (h i) (h j)) Finset.univ
  /-- All functions of an odd number of fields are zero. -/
  odd : ∀ l : List T, Odd l.length → wightman φ Ω₀ l = 0
  /-- **The connected (truncated) functions vanish, except for those of two fields**, which are the two-point functions. -/
  connected : ∀ (n : ℕ) (h : Fin n → T) (C : Finset (Fin n) → ℂ), Connected (wightmanOn φ Ω₀ h) C ↔ ∀ s, s.Nonempty → C s = if s.card = 2 then pairVal (fun i j => S (h i) (h j)) s else 0
  /-- Hermiticity of the Wightman functions. -/
  hermitian : ∀ l : List T, conj (wightman φ Ω₀ l) = wightman φ Ω₀ l.reverse
  /-- **Positivity** of the Wightman functions. -/
  positive : ∀ (m : ℕ) (c : Fin m → ℂ) (l : Fin m → List T), 0 ≤ ∑ i, ∑ j, conj (c i) * c j * wightman φ Ω₀ ((l i).reverse ++ l j)

end RealTime.Wick
