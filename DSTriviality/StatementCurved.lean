module

public import DSTriviality.StatementSphere
public import DSTriviality.StatementAdS3

/-!
# The free fields on de Sitter and anti-de Sitter space in real time

`StatementSphere.lean` and `StatementAdS3.lean` say that at the critical coupling and along most scales, counted logarithmically, the lattice models converge to Gaussian fields on the
sphere `S⁴` (covariance `sphCov`) and on the half-space, which is Euclidean anti-de Sitter space (covariances `covH greenHalf`, `covH green1`, `covH green2`).
This file states, with Mathlib and the earlier statement files only, that the quantum theories in real time that belong to these four covariances are free scalar fields:

* `DeSitterFree`: on de Sitter space, with `M² = 2H²`;
* `AntiDeSitterFree`: on anti-de Sitter space, with `M² = -2` in units of the radius: for `green1` the field with `Δ = 1`, for `green2` the field with `Δ = 2`, and for `greenHalf` the sum of the
  two independent ones divided by `√2`.

Both follow from `Continues S W Δ E`, which says the same for both spaces `S`:

* `Particle`: a one-particle Hilbert space `K` with a strongly continuous unitary representation of the isometries, and vectors for the points of a complex domain `Tube`, for real test functions
  in space-time and for Euclidean test functions at positive time.  All inner products come from one function `W(X·Y)`.  For Euclidean test functions they are the reflected covariance of
  the Euclidean limit.  In anti-de Sitter space the energy is positive.
* `FreeTheory`: the Hilbert space reconstructed from the Euclidean Gaussian field is the Fock space over `K`, with a unique invariant vector (the vacuum) and the Weyl operators `exp(i φ(f))`, which are
  covariant, commute at spacelike separation, and generate everything from the vacuum.

**Conventions.**  Both spaces are hyperboloids in `ℝ⁵` and have radius one.  Anti-de Sitter space is the hyperboloid itself, where time is an angle of period `2π`, and not its universal cover;
for integer `Δ` the fields are well defined there.  Only isometries that preserve the direction of time are considered (reflections of space are included).  The fields are normalised as in the
earlier files, so `W` is `1/(4π²(X - Y)²)` at short distance, divided by a positive constant.

**What is not stated.**  Other masses.  The model on the half-space with zero field at the boundary: its limit is not identified, see (c) in `StatementAdS3.lean`.  In de Sitter space that the vacuum is
a thermal state for a freely falling observer.  The energy on the Fock space in anti-de Sitter space (it is the sum of the energies of the particles).  The unbounded operators `φ(f)` themselves; by
Stone's theorem they are the generators of `t ↦ Φ (t f)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix ContDiff

namespace FlatTriviality

/-! ### The two spaces -/

/-- De Sitter space and anti-de Sitter space, both four-dimensional and of radius one. -/
inductive Space
  | dS
  | adS

/-- `1` for de Sitter space, `-1` for anti-de Sitter space. -/
def Space.sgn : Space → ℝ
  | dS => 1
  | adS => -1

/-- The bilinear form `-X₀Y₀ + X₁Y₁ + X₂Y₂ + X₃Y₃ ± X₄Y₄` of `ℝ⁵`. -/
def form (S : Space) (X Y : Fin 5 → ℝ) : ℝ := -(X 0 * Y 0) + X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3 + S.sgn * (X 4 * Y 4)

/-- The same form on `ℂ⁵`, complex linear in both arguments. -/
def formC (S : Space) (Z W : Fin 5 → ℂ) : ℂ := -(Z 0 * W 0) + Z 1 * W 1 + Z 2 * W 2 + Z 3 * W 3 + S.sgn * (Z 4 * W 4)

/-- The points of the space: the hyperboloid `X·X = 1` for de Sitter space, `X·X = -1` for anti-de Sitter space. -/
def Pt (S : Space) (X : Fin 5 → ℝ) : Prop := form S X X = S.sgn

/-- The matrix of the form. -/
def gm (S : Space) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![-1, 1, 1, 1, S.sgn]

/-- The isometries of the space that preserve the direction of time: a subgroup of `O(1,4)` for de Sitter space and of `O(2,3)` for anti-de Sitter space, where both `X₀` and `X₄` are times. -/
def Isom (S : Space) (Λ : Matrix (Fin 5) (Fin 5) ℝ) : Prop := Λᵀ * gm S * Λ = gm S ∧ match S with
  | .dS => 0 < Λ 0 0
  | .adS => 0 < Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0

/-- The invariant volume, as a measure on `ℝ⁵` carried by the hyperboloid: `vol B` is five times the Lebesgue measure of the cone `{rX : 0 < r < 1, X ∈ B}`. -/
noncomputable def vol (S : Space) : Measure (Fin 5 → ℝ) :=
  ((5 : ENNReal) • volume.restrict {Y | 0 < S.sgn * form S Y Y ∧ S.sgn * form S Y Y < 1}).map fun Y => (√(S.sgn * form S Y Y))⁻¹ • Y

/-- The complex points `Z = X + iY` of the space with `Y` timelike and pointing to the future. -/
def Tube (S : Space) (Z : Fin 5 → ℂ) : Prop := formC S Z Z = S.sgn ∧ form S (fun i => (Z i).im) (fun i => (Z i).im) < 0 ∧ match S with
  | .dS => 0 < (Z 0).im
  | .adS => 0 < (Z 0 * conj (Z 4)).im

/-- The isometry `Λ` on complex points. -/
noncomputable def mv (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Z : Fin 5 → ℂ) : Fin 5 → ℂ := Λ.map (fun x : ℝ => (x : ℂ)) *ᵥ Z

/-- Real test functions: smooth functions with compact support on `ℝ⁵`.  Only their values on the hyperboloid matter. -/
def TestFn : Submodule ℝ ((Fin 5 → ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left⟩

/-- A real point as a complex point. -/
def real (X : Fin 5 → ℝ) : Fin 5 → ℂ := fun i => (X i : ℂ)

/-- The complex conjugate point. -/
noncomputable def bar (Z : Fin 5 → ℂ) : Fin 5 → ℂ := fun i => conj (Z i)

/-- The points `X`, `Y` of the supports are spacelike to each other: `(X - Y)² > 0`. -/
def Apart (S : Space) (f g : TestFn) : Prop := ∀ X ∈ tsupport f.1, ∀ Y ∈ tsupport g.1, Pt S X → Pt S Y → 0 < form S (X - Y) (X - Y)

/-- `f'` is `f` moved by the isometry `Λ`. -/
def Carried (S : Space) (Λ : Matrix (Fin 5) (Fin 5) ℝ) (f f' : TestFn) : Prop := ∀ X, Pt S X → f'.1 (Λ *ᵥ X) = f.1 X

/-- The translation by `t` of the global time of anti-de Sitter space, which is an angle: `(X₀, X₄) = r (sin t, cos t)`. -/
noncomputable def clock (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Real.cos t, 0, 0, 0, Real.sin t; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; -Real.sin t, 0, 0, 0, Real.cos t]

/-! ### The two-point functions -/

/-- The two-point function in de Sitter space, as a function of `b = X·Y`: `1/(4π²(X - Y)²)`, normalised as `sphCov`. -/
noncomputable def wDS (b : ℂ) : ℂ := 1 / (8 * Real.pi ^ 2 * (1 - b)) / (∫ z : S4 × S4, green z.1 z.2 ∂area.prod area : ℝ)

/-- `green1`, `green2` and `greenHalf` at `cosh d = -b`, where `b = X·Y`, divided by `unit` as in `covH`. -/
noncomputable def w1 (b : ℂ) : ℂ := -b / (4 * Real.pi ^ 2 * (b ^ 2 - 1)) / (unit : ℝ)
noncomputable def w2 (b : ℂ) : ℂ := 1 / (4 * Real.pi ^ 2 * (b ^ 2 - 1)) / (unit : ℝ)
noncomputable def wHalf (b : ℂ) : ℂ := (w1 b + w2 b) / 2

/-- `W(X·Y)` solves the Klein–Gordon equation `(□ - M²) W = 0` with `M² = 2` in de Sitter space and `M² = -2` in anti-de Sitter space, away from the light cones of `Y` and `-Y`.
On functions of `b = X·Y` the operator `□` is `±((1 - b²) d²/db² - 4b d/db)`, with the sign `S.sgn`. -/
def KleinGordon (S : Space) (W : ℂ → ℂ) : Prop := ∃ W' W'' : ℂ → ℂ, ∀ b, b ^ 2 ≠ 1 → HasDerivAt W (W' b) b ∧ HasDerivAt W' (W'' b) b ∧
  S.sgn * ((1 - b ^ 2) * W'' b - 4 * b * W' b) = (2 * S.sgn) * W b

/-! ### The Euclidean limits -/

/-- What is used of a Euclidean Gaussian field: points `y` with a volume `ν`, test functions `f`, the covariance, a reflection `θ` of time, and the place `pt y` of the
Euclidean point `y` in complexified space-time. -/
structure Euclid where
  /-- The points. -/
  Y : Type
  [meas : MeasurableSpace Y]
  ν : Measure Y
  /-- The test functions and their values. -/
  T : Type
  [grp : AddCommGroup T]
  val : T → Y → ℝ
  /-- The support is at positive Euclidean time. -/
  pos : T → Prop
  /-- `f ∘ θ`. -/
  refl : T → T
  cov : T → T → ℝ
  pt : Y → Fin 5 → ℂ

attribute [instance] Euclid.meas Euclid.grp

/-- The reflection `p₀ ↦ -p₀` of the sphere. -/
noncomputable def flipS : R5 ≃ₗᵢ[ℝ] R5 := LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 5 => if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The sphere with the covariance `sphCov` of the limit in `StatementSphere.lean`.  The time is `p₀`, and `p` is the point `(i p₀, p₁, p₂, p₃, p₄)` of complex de Sitter space. -/
noncomputable def sphereE : Euclid where
  Y := S4
  ν := area
  T := C(S4, ℝ)
  val f := f
  pos f := tsupport f ⊆ {p | 0 < (p : R5) 0}
  refl := turn flipS
  cov := sphCov
  pt p := ![Complex.I * (p : R5) 0, (p : R5) 1, (p : R5) 2, (p : R5) 3, (p : R5) 4]

/-- The half-space `x₃ > 0` with the covariance `covH g` of the limits in `StatementAdS3.lean`.  The time is `x₀`, and `x` is the point with the coordinates `(i x₀, x₁, x₂, x₃)`
of complex anti-de Sitter space, where `X = (x₀, x₁, x₂, (1 - x·x)/2, (1 + x·x)/2)/x₃` with `x·x = -x₀² + x₁² + x₂² + x₃²`. -/
noncomputable def halfE (g : ℝ → ℝ) : Euclid where
  Y := Fin 4 → ℝ
  ν := volume.withDensity fun x => ENNReal.ofReal (x 3 ^ 4)⁻¹
  T := (Fin 4 → ℝ) → ℝ
  val f := f
  pos f := Inside f ∧ tsupport f ⊆ {x | 0 < x 0}
  refl f := fun x => f (Function.update x 0 (-x 0))
  cov := covH g
  pt x := ![Complex.I * (x 0 / x 3 : ℝ), (x 1 / x 3 : ℝ), (x 2 / x 3 : ℝ), ((1 - ∑ i, x i ^ 2) / (2 * x 3) : ℝ), ((1 + ∑ i, x i ^ 2) / (2 * x 3) : ℝ)]

/-! ### One particle -/

/-- **One particle.**  `k Z` is the vector `φ(Z)Ω` of a complex point, `w f` the vector `φ(f)Ω` of a real test function in space-time, `U` the representation of the isometries,
`q f` the vector `φ(f)Ω` of a Euclidean test function at positive times. -/
structure Particle (S : Space) (W : ℂ → ℂ) (Δ : ℤ) (E : Euclid) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K) : Prop where
  /-- The two-point function at complex points: it is analytic wherever `Z` and the conjugate of `V` are in the domain `Tube`. -/
  k_inner : ∀ V Z, Tube S V → Tube S Z → inner ℂ (k V) (k Z) = W (formC S Z (bar V))
  k_dense : Dense (Submodule.span ℂ (k '' {Z | Tube S Z}) : Set K)
  /-- One argument at a real point.  As the `k Z` are total, this determines `w f`. -/
  w_inner : ∀ f Z, Tube S Z → Integrable (fun X => (f.1 X : ℂ) * W (formC S (real X) (bar Z))) (vol S) ∧ inner ℂ (k Z) (w f) = ∫ X, (f.1 X : ℂ) * W (formC S (real X) (bar Z)) ∂vol S
  w_add : ∀ f g, w (f + g) = w f + w g
  w_smul : ∀ (c : ℝ) f, w (c • f) = (c : ℂ) • w f
  w_dense : Dense (Submodule.span ℂ (Set.range w) : Set K)
  /-- Both arguments at real points, for supports that are spacelike to each other. -/
  w_apart : ∀ f g, Apart S f g → inner ℂ (w f) (w g) = ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * W (form S z.1 z.2) ∂(vol S).prod (vol S)
  /-- **The isometries** act by a strongly continuous unitary representation. -/
  U_unitary : ∀ Λ, Isom S Λ → ∀ φ ψ, inner ℂ (U Λ φ) (U Λ ψ) = inner ℂ φ ψ
  U_one : U 1 = 1
  U_mul : ∀ Λ M, Isom S Λ → Isom S M → Isom S (Λ * M) ∧ U Λ * U M = U (Λ * M)
  U_cont : ∀ ψ, Continuous fun Λ : {Λ // Isom S Λ} => U Λ.1 ψ
  U_k : ∀ Λ Z, Isom S Λ → Tube S Z → Tube S (mv Λ Z) ∧ U Λ (k Z) = k (mv Λ Z)
  /-- Covariance.  Every test function can be moved by every isometry. -/
  carried : ∀ Λ f, Isom S Λ → ∃ f', Carried S Λ f f'
  cov : ∀ Λ f f', Isom S Λ → Carried S Λ f f' → U Λ (w f) = w f'
  /-- **Positive energy** in anti-de Sitter space: `U (clock t) = exp(iHt)` with period `2π`, and `H` has no eigenvalue below `Δ`.  (De Sitter space has no such time.) -/
  energy : S = .adS → (∀ t, Isom S (clock t)) ∧ ∀ (φ ψ : K) (n : ℤ), n < Δ → ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * inner ℂ φ (U (clock t) ψ) = 0
  /-- **The Euclidean limit.**  Euclidean points at positive time are complex points of space-time, the inner products are the reflected covariance, and these vectors are total. -/
  q_inner : ∀ f, E.pos f → (∀ y, E.val f y ≠ 0 → Tube S (E.pt y)) ∧ ∀ x, inner ℂ x (q f) = ∫ y, (E.val f y : ℂ) * inner ℂ x (k (E.pt y)) ∂E.ν
  q_cov : ∀ f g, E.pos f → E.pos g → inner ℂ (q f) (q g) = (E.cov (E.refl f) g : ℂ)
  q_dense : Dense (Submodule.span ℂ (q '' {f | E.pos f}) : Set K)

/-! ### The field -/

/-- **The free field.**  `H` is the Fock space with exponential vectors `e ψ` and vacuum `e 0`; `Γ` is the representation of the isometries, `Φ f = exp(i φ(f))`. -/
structure FreeTheory (S : Space) (E : Euclid) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K) (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H) : Prop where
  /-- Fock space. -/
  e_inner : ∀ φ ψ, inner ℂ (e φ) (e ψ) = Complex.exp (inner ℂ φ ψ)
  e_dense : Dense (Submodule.span ℂ (Set.range e) : Set H)
  /-- **`H` is the space reconstructed from the Euclidean field**: the vector of `exp(i φ(f))` is `exp(-cov f f / 2) e(i q f)`, the inner products are the reflected expectations
  `⟨exp(i φ(g) - i φ(f ∘ θ))⟩` of the Gaussian field with covariance `cov`, and these vectors are total. -/
  rec_inner : ∀ f g, E.pos f → E.pos g → inner ℂ ((Real.exp (-(E.cov f f) / 2) : ℂ) • e (Complex.I • q f)) ((Real.exp (-(E.cov g g) / 2) : ℂ) • e (Complex.I • q g))
    = Real.exp (-(E.cov (g - E.refl f) (g - E.refl f)) / 2)
  rec_dense : Dense (Submodule.span ℂ ((fun f => (Real.exp (-(E.cov f f) / 2) : ℂ) • e (Complex.I • q f)) '' {f | E.pos f}) : Set H)
  /-- **The isometries** act by a strongly continuous unitary representation. -/
  Γ_e : ∀ Λ, Isom S Λ → ∀ ψ, Γ Λ (e ψ) = e (U Λ ψ)
  Γ_unitary : ∀ Λ, Isom S Λ → ∀ x y, inner ℂ (Γ Λ x) (Γ Λ y) = inner ℂ x y
  Γ_one : Γ 1 = 1
  Γ_mul : ∀ Λ M, Isom S Λ → Isom S M → Γ Λ * Γ M = Γ (Λ * M)
  Γ_cont : ∀ x, Continuous fun Λ : {Λ // Isom S Λ} => Γ Λ.1 x
  /-- **The vacuum** is normalised, invariant, and the only invariant vector, up to factors. -/
  vac_norm : ‖e 0‖ = 1
  vac_inv : ∀ Λ, Isom S Λ → Γ Λ (e 0) = e 0
  vac_unique : ∀ x, (∀ Λ, Isom S Λ → Γ Λ x = x) → ∃ c : ℂ, x = c • e 0
  /-- **The field**: `Φ f = exp(i φ(f))` is unitary, `Φ 0 = 1`, with the commutation relations in the form of Weyl; `t ↦ Φ (t f)` is a continuous group. -/
  Φ_unitary : ∀ f x y, inner ℂ (Φ f x) (Φ f y) = inner ℂ x y
  Φ_zero : Φ 0 = 1
  Φ_mul : ∀ f g, Φ f * Φ g = Complex.exp (-Complex.I * ((inner ℂ (w f) (w g)).im : ℂ)) • Φ (f + g)
  Φ_cont : ∀ f x, Continuous fun t : ℝ => Φ (t • f) x
  /-- The field creates the vectors `w f`, and its vacuum expectations are Gaussian: no interaction. -/
  Φ_e : ∀ f ψ, Φ f (e ψ) = Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • w f) ψ) • e (ψ + Complex.I • w f)
  Φ_vac : ∀ f, inner ℂ (e 0) (Φ f (e 0)) = Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2)
  /-- **Covariance under the isometries.** -/
  Φ_cov : ∀ Λ f f', Isom S Λ → Carried S Λ f f' → Γ Λ * Φ f = Φ f' * Γ Λ
  /-- **Locality**: fields at spacelike separation commute. -/
  Φ_local : ∀ f g, Apart S f g → Φ f * Φ g = Φ g * Φ f
  /-- The vacuum is cyclic for the field. -/
  Φ_cyclic : Dense (Submodule.span ℂ (Set.range fun f => Φ f (e 0)) : Set H)

/-- **The Euclidean field `E` continues to the free field on `S` with two-point function `W`.** -/
def Continues (S : Space) (W : ℂ → ℂ) (Δ : ℤ) (E : Euclid) : Prop := KleinGordon S W ∧
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K),
    Particle S W Δ E k w U q ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
    FreeTheory S E w U q e Γ Φ

/-- **De Sitter space**: the limit on the sphere continues to the free field with `M² = 2H²`.  (The number `0` has no meaning here, see `Particle.energy`.) -/
def DeSitterFree : Prop := Continues .dS wDS 0 sphereE

/-- **Anti-de Sitter space**, `M² = -2`: the limits (a) and (b) of `AdsConf` in the half-space continue to free fields, with energies `≥ 1` for `greenHalf` and `green1` and `≥ 2` for `green2`. -/
def AntiDeSitterFree : Prop := Continues .adS wHalf 1 (halfE greenHalf) ∧ Continues .adS w1 1 (halfE green1) ∧ Continues .adS w2 2 (halfE green2)

end FlatTriviality
