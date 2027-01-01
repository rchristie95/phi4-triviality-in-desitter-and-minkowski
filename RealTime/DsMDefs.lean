import DSTriviality.StatementCurved

/-!
# De Sitter fields of every mass: the two-point function and the free theory

This file defines, for every `M² > 0`, the objects that `StatementCurved.lean` has for `M² = 2`:

* `dSW M2 r`: the two-point function as a function of `b = X·Y`, analytic outside of the cut `[1, ∞)` (where `X` and `Y` are timelike or lightlike to each other);
* `KGM`: the Klein-Gordon equation with mass `M²` in de Sitter space outside of this cut;
* `sphereM M2 r`: the sphere `S⁴` with the covariance `∬ f(p) g(q) dSW M2 r (p·q)`.  That this is `r (-Δ + M²)⁻¹` is the separate statement `GreenM`;
* `ContinuesM M2 W E`: the field on the sphere continues to the free field of mass `M` in real time.  The structures `Particle` and `FreeTheory` are those of `StatementCurved.lean`, unchanged.
-/

open MeasureTheory Filter Topology FlatTriviality
open scoped ComplexConjugate Matrix ContDiff

namespace RealTime.DsM

/-- `cosh(ν t)` with `ν² = 9/4 - M²`; for `M² > 9/4` this is a cosine. -/
noncomputable def massCos (M2 t : ℝ) : ℝ := if M2 ≤ 9 / 4 then Real.cosh (√(9 / 4 - M2) * t) else Real.cos (√(M2 - 9 / 4) * t)

/-- **The two-point function of mass `M` in de Sitter space** (radius one), times a constant `r`, as a function of `b = X·Y`:
`r/(16√2π²) ∫ cosh(ν t) (cosh t - b)^(-3/2) dt`.  For `M² = 2` it is `r/(8π²(1 - b)) = r/(4π²(X - Y)²)`. -/
noncomputable def dSW (M2 r : ℝ) (b : ℂ) : ℂ := r * (((16 * √2 * Real.pi ^ 2)⁻¹ : ℝ) * ∫ t : ℝ, (massCos M2 t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ))

/-- `W(X·Y)` solves `(□ - M²) W = 0` in de Sitter space, for all complex `b = X·Y` outside of the cut `[1, ∞)`. -/
def KGM (M2 : ℝ) (W : ℂ → ℂ) : Prop := ∃ W' W'' : ℂ → ℂ, ∀ b : ℂ, ¬(b.im = 0 ∧ 1 ≤ b.re) → HasDerivAt W (W' b) b ∧ HasDerivAt W' (W'' b) b ∧
  (1 - b ^ 2) * W'' b - 4 * b * W' b = M2 * W b

/-- The sphere with the covariance `∬ f(p) g(q) dSW M2 r (p·q) dp dq`.  Everything else is as in `sphereE`: the time is `p₀`, its reflection is `flipS`, and `p` is the point
`(i p₀, p₁, p₂, p₃, p₄)` of complex de Sitter space. -/
noncomputable def sphereM (M2 r : ℝ) : Euclid where
  Y := S4
  ν := area
  T := C(S4, ℝ)
  val f := f
  pos f := tsupport f ⊆ {p | 0 < (p : R5) 0}
  refl := turn flipS
  cov f g := ∫ z : S4 × S4, f z.1 * g z.2 * (dSW M2 r (inner ℝ (z.1 : R5) (z.2 : R5) : ℝ)).re ∂area.prod area
  pt p := ![Complex.I * (p : R5) 0, (p : R5) 1, (p : R5) 2, (p : R5) 3, (p : R5) 4]

/-- **The Euclidean field `E` continues to the free field of mass `M` on de Sitter space with two-point function `W`.**  (The number `0` has no meaning in de Sitter space.) -/
def ContinuesM (M2 : ℝ) (W : ℂ → ℂ) (E : Euclid) : Prop := KGM M2 W ∧
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K),
    Particle .dS W 0 E k w U q ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
    FreeTheory .dS E w U q e Γ Φ

/-- **The free field of every mass** `M² > 0`. -/
def DeSitterAllMasses : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ContinuesM M2 (dSW M2 r) (sphereM M2 r)

/-- **The covariance is the inverse of `-Δ + M²`** on the sphere: its kernel is the Green function. -/
def GreenM : Prop := ∀ M2 : ℝ, 0 < M2 → ∀ F : R5 → ℝ, ContDiff ℝ 2 F → ∀ q : S4,
  Integrable (fun p : S4 => (dSW M2 1 (inner ℝ (p : R5) (q : R5) : ℝ)).re * (-sphLap F p + M2 * F p)) area ∧
  ∫ p : S4, (dSW M2 1 (inner ℝ (p : R5) (q : R5) : ℝ)).re * (-sphLap F p + M2 * F p) ∂area = F q

end RealTime.DsM
