import DSTriviality.StatementCurved
import RealTime.WickFields

/-!
# The real-time fields as unbounded operators, and all Wightman functions

`ChallengeMinkowski.lean` and `DSTriviality/StatementCurved.lean` describe the quantum theories in real time that belong to the scaling limits of the critical Ising and `φ⁴` models by the unitary operators
`Φ h = exp(i φ(h))`.  This file adds the field operators `φ(h)` themselves and their vacuum expectation values of any order.

* `FieldOps` (in `WickFields.lean`): on a common dense domain `D`, which is the set of polynomials in the fields applied to the vacuum, there are operators `φ(h) : D → D` that generate the groups
  `t ↦ Φ(t h)`; they are symmetric and essentially self-adjoint, and the closure is the full generator; they satisfy the commutation relations; **Wick's theorem** holds for the vacuum expectation values of all
  products, and the connected functions of `n ≠ 2` fields vanish; the vacuum expectation values are Hermitian and positive.
* `MinkowskiField`: for the field on Minkowski space in addition covariance, invariance, locality, the wave equation `φ(□h) = 0`, temperedness of all Wightman functions, the spectral condition in every Lorentz
  frame, and clustering.  Together with `FreeField`, these are the axioms of Wightman.
* `CurvedField`: for the fields on de Sitter and anti-de Sitter space in addition covariance, invariance, locality, the Klein–Gordon equation `φ((□ - M²)f) = 0`,
  continuity of all Wightman functions in the test functions, and clustering.
* `CritMinkowski`, `CritDeSitter`, `CritAntiDeSitter`: **one statement from the lattice to the Wightman field.**  At the critical coupling and along all sequences of scales that avoid a set of density zero the
  characteristic functions of the lattice fields converge, and the limits are the inner products in a Hilbert space on which these field operators act.  Along the same sequences **all `n`-point functions of the
  lattice fields converge** to the sums over pairings with the covariance of the Euclidean field, and the connected `n`-point functions with `n ≠ 2` converge to zero (`MomentsTo`).

**What is not said.**
* As in the earlier files: nothing about the exceptional scales, about couplings that change with the scale, or about a rate of convergence.
* The `n`-point functions of the lattice converge for smeared fields, in the Euclidean region.  They are not said to converge at fixed points in space-time.  The functions in real time are defined by the field
  operators on the limiting Hilbert space; there is no dynamics in real time on the lattice here.
* "Tempered" means: the Wightman function of `n` fields is a continuous multilinear function of `n` Schwartz functions.  That such a function is a distribution in `4n` variables is the nuclear theorem, which is not
  used.
* For the curved spaces: clustering along other sequences of isometries than the one-parameter groups conjugate to `trans`.
* Test functions are real.  The field operator for a complex test function is `φ(h₁) + i φ(h₂)`.
* The spectral condition is stated for translations in the directions `Λe₀`, `Λ` a Lorentz transformation, `e₀` the direction of time.  (These are all timelike unit vectors that point to the future; this fact is not
  stated.)  A joint spectral measure of energy and momentum is not constructed.
-/

open MeasureTheory Filter Topology FlatTriviality LineDeriv
open scoped ComplexConjugate InnerProductSpace Matrix SchwartzMap ContDiff Distributions

namespace RealTime.Wick

/-! ### The `n`-point functions of the lattice fields -/

/-- **All `n`-point functions of the random variables `X_n(f)`, `f ∈ D`, converge to those of a Gaussian field with covariance `C`.**  For all `f₁, …, f_k` in `D` and all sets `s` of indices:
the products `∏_{i ∈ s} X_n(f_i)` are integrable for large `n`; their averages converge to the sum over pairings; and their connected parts `U n s` (which are determined by `Connected`, see
`connected_unique` in `WickMom.lean`) converge to `C` if `s` has two elements and to `0` otherwise. -/
def MomentsTo {V : Type*} (D : Set V) (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (X : ℕ → V → (Site → ℝ) → ℝ) (C : V → V → ℝ) : Prop := ∀ (k : ℕ) (f : Fin k → V), (∀ i, f i ∈ D) →
  (∀ᶠ n in atTop, ∀ s : Finset (Fin k), Integrable (fun φ => ∏ i ∈ s, X n (f i) φ) (μ n : Measure (Site → ℝ))) ∧
  (∀ s : Finset (Fin k), Tendsto (fun n => ((∫ φ, ∏ i ∈ s, X n (f i) φ ∂(μ n : Measure (Site → ℝ)) : ℝ) : ℂ)) atTop (𝓝 (pairSum (fun i j => (C (f i) (f j) : ℂ)) s))) ∧
  ∃ U : ℕ → Finset (Fin k) → ℂ, (∀ n, Connected (fun s => ((∫ φ, ∏ i ∈ s, X n (f i) φ ∂(μ n : Measure (Site → ℝ)) : ℝ) : ℂ)) (U n)) ∧
    ∀ s : Finset (Fin k), s.Nonempty → Tendsto (fun n => U n s) atTop (𝓝 (if s.card = 2 then pairVal (fun i j => (C (f i) (f j) : ℂ)) s else 0))

/-! ### Minkowski space -/

/-- The unit vectors of the coordinate axes of `ℝ⁴`. -/
noncomputable def axis (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1

/-- The wave operator `□h = ∂₀²h - ∂₁²h - ∂₂²h - ∂₃²h`, on Schwartz functions. -/
noncomputable def box (h : Schw) : Schw :=
  ∂_{axis 0} (∂_{axis 0} h) - ∂_{axis 1} (∂_{axis 1} h) - ∂_{axis 2} (∂_{axis 2} h) - ∂_{axis 3} (∂_{axis 3} h)

/-- **The field operators on Minkowski space.**  The notation is that of `FreeField`: `w h` is the one-particle vector `φ(h)Ω`, `Γ` the representation of the Poincaré group, `Φ h = exp(i φ(h))`, `Ω` the vacuum.
`φ`, `D`, `Ω₀` are as in `FieldOps`. -/
structure MinkowskiField {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (w : Schw → OnePart) (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H)
    (Φ : Schw → H →L[ℂ] H) (Ω : H) (D : Submodule ℂ H) (φ : Schw → D →ₗ[ℂ] D) (Ω₀ : D) : Prop where
  /-- Field operators with Wick's theorem, for the two-point function `⟨w h, w g⟩`. -/
  ops : FieldOps Φ (fun h g => inner ℂ (w h) (w g)) Ω D φ Ω₀
  /-- The two-point function is `1/(|x - y|² - (x₀ - y₀ - iε)²)`, `ε → 0`, divided by `cubeInt`. -/
  two_point : ∀ h g, Tendsto (fun ε : ℝ => (cubeInt : ℂ)⁻¹ * ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ((at' h z.1 * at' g z.2 : ℝ) : ℂ) *
    (1 / (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2))) (𝓝[>] 0) (𝓝 (wightman φ Ω₀ [h, g]))
  /-- The Poincaré group maps the domain to itself. -/
  cov_dom : ∀ a Λ, Lorentz Λ → ∀ x ∈ D, Γ a Λ x ∈ D
  /-- **Covariance**: `Γ(a, Λ) φ(h) = φ(h') Γ(a, Λ)` on `D`, where `h'` is `h` moved by `(a, Λ)`. -/
  cov : ∀ a Λ h h', Lorentz Λ → Moved a Λ h h' → ∀ x y : D, Γ a Λ (x : H) = y → Γ a Λ (φ h x : H) = φ h' y
  /-- **Invariance of all Wightman functions** under the Poincaré group. -/
  invariant : ∀ a Λ (l l' : List Schw), Lorentz Λ → List.Forall₂ (Moved a Λ) l l' → wightman φ Ω₀ l = wightman φ Ω₀ l'
  /-- **Locality**: field operators at spacelike separation commute. -/
  local_comm : ∀ h g, Spacelike h g → φ h * φ g = φ g * φ h
  /-- **The field equation** `□φ = 0`. -/
  wave_eq : ∀ h, φ (box h) = 0
  /-- On every vector of the domain the field is continuous in the test function. -/
  cont : ∀ x : D, Continuous fun h => (φ h x : H)
  /-- **Temperedness**: every Wightman function is a continuous multilinear function of its test functions, for the topology of Schwartz space. -/
  tempered : ∀ n : ℕ, ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Schw) ℂ, ∀ h, M h = wightman φ Ω₀ (List.ofFn h)
  /-- **The spectral condition**: in every Lorentz frame the energy is positive.  The matrix elements of the translations `t Λe₀` in time are the boundary values of bounded analytic functions in the upper
  half-plane. -/
  spectrum : ∀ Λ, Lorentz Λ → ∀ x y : H, ∃ F : ℂ → ℂ, ContinuousOn F {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ F {z | 0 < z.im} ∧ (∀ z, 0 ≤ z.im → ‖F z‖ ≤ ‖x‖ * ‖y‖) ∧
    ∀ t : ℝ, F t = inner ℂ x (Γ (Λ *ᵥ timeVec t) 1 y)
  /-- **Clustering**: if some of the fields are moved to infinity in space by `v`, the Wightman functions factorise. -/
  cluster : ∀ (l m : List Schw) (m' : Mom → List Schw), (∀ v, List.Forall₂ (Moved ![0, v 0, v 1, v 2] 1) m (m' v)) →
    Tendsto (fun v => wightman φ Ω₀ (l ++ m' v)) (cocompact Mom) (𝓝 (wightman φ Ω₀ l * wightman φ Ω₀ m))

/-- The vector of the functional `exp(i φ(f))` of the Euclidean field, for a test function `f` at positive times. -/
noncomputable def eucVec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (k : Test → OnePart) (e : OnePart → H) (f : Test) : H :=
  (Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • k f)

/-- **The massless free field on Minkowski space, with its field operators.**  `OneParticle` and `FreeField` are the statements in `ChallengeMinkowski.lean`.  The last condition `L k e` is used in `CritMinkowski`. -/
def MinkowskiWightman (L : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H], (Test → OnePart) → (OnePart → H) → Prop) : Prop :=
  ∃ (k : Test → OnePart) (w : Schw → OnePart) (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (E₁ : ℂ → OnePart →L[ℂ] OnePart),
  OneParticle k w U E₁ ∧ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : OnePart → H) (E : ℂ → H →L[ℂ] H)
    (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H) (Φ : Schw → H →L[ℂ] H), FreeField k w U e E Γ Φ ∧
  (∃ (D : Submodule ℂ H) (φ : Schw → D →ₗ[ℂ] D) (Ω₀ : D), MinkowskiField w Γ Φ (e 0) D φ Ω₀) ∧ L k e

/-- **From the lattice to the Wightman field on Minkowski space.**  `ρ` is the single-spin measure (`isingSpin` or `phiSpin l b`).  There are a critical coupling, a set `E` of density zero, and a Wightman field
with all properties above, such that at the critical coupling and along every sequence of scales `L_n → ∞` with `⌊log₂ L_n⌋ ∉ E` the reflected characteristic functions `⟨exp(i T_g - i T_{θf})⟩` of the lattice
fields converge to the inner products `⟨v f, v g⟩` in the Hilbert space of the field; the vectors `v f = eucVec k e f`, `f` at positive times, are total (this is in `FreeField.rec_evol`).  Along the same sequences all `n`-point functions of the lattice fields converge to the sums over pairings
with the covariance `freeCov`. -/
def CritMinkowski (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  (∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    MomentsTo Set.univ μ (fun n (f : Test) => T (μ n) (L n) f) freeCov) ∧
  MinkowskiWightman fun k e =>
  ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    ∀ f g : Test, PosTime f → PosTime g →
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) (g - timeRefl f) φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (inner ℂ (eucVec k e f) (eucVec k e g)))

/-! ### De Sitter and anti-de Sitter space -/

/-- A smooth function on `ℝ⁵` with support in the compact set `B` as a test function.  `𝓓_{B}` is the space of these functions with the topology of uniform convergence of all derivatives (from Mathlib). -/
noncomputable def toTest {B : TopologicalSpace.Compacts (Fin 5 → ℝ)} (f : 𝓓_{B}(Fin 5 → ℝ, ℝ)) : TestFn := ⟨f, f.contDiff, f.compact_supp⟩

/-- The derivative `X ↦ df(X)(M X)` of `f` along the vector field `M X`.  If `M` generates isometries, this vector field is tangent to the hyperboloid. -/
noncomputable def along (M : Matrix (Fin 5) (Fin 5) ℝ) (f : TestFn) : TestFn := ⟨fun X => fderiv ℝ f.1 X (M *ᵥ X), by
  refine ⟨?_, ?_⟩
  · have a : ContDiff ℝ ∞ (fderiv ℝ f.1) := f.2.1.fderiv_right (m := ∞) (by simp)
    have b : ContDiff ℝ ∞ fun X : Fin 5 → ℝ => M *ᵥ X := (Matrix.toLin' M).toContinuousLinearMap.contDiff
    exact a.clm_apply b
  · exact (f.2.2.fderiv (𝕜 := ℝ)).mono fun X hX h => hX (by change fderiv ℝ f.1 X (M *ᵥ X) = 0; rw [h]; rfl)⟩

/-- The generator of the rotations or boosts in the plane of the coordinates `a`, `b`: `M X = g_bb X_b e_a - g_aa X_a e_b`. -/
noncomputable def planeGen (S : Space) (a b : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ := (Matrix.single a b 1 - Matrix.single b a 1) * gm S

/-- **The d'Alembert operator `□` of the hyperboloid** `X·X = S.sgn`, as the Casimir operator of its isometries: `S.sgn ∑_{a < b} g_aa g_bb L_ab²`, where `L_ab` is the derivative along `planeGen S a b`.
On functions of `X·Y` it is the operator in `KleinGordon`; in terms of derivatives in `ℝ⁵` it is given by `dAl_eq` in `WickBox.lean`. -/
noncomputable def dAl (S : Space) (f : TestFn) : TestFn := S.sgn • ∑ a : Fin 5, ∑ b ∈ Finset.Ioi a, (gm S a a * gm S b b) • along (planeGen S a b) (along (planeGen S a b) f)

/-- A one-parameter group of isometries: the translations of space by `a` in the direction of `X₁`, in the coordinates in which the metric is conformal to that of Minkowski space (the coordinates with flat slices
of de Sitter space, the Poincaré coordinates of anti-de Sitter space).  These translations are `exp(a N)` with `N³ = 0`. -/
noncomputable def trans (S : Space) (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := match S with
  | .dS => !![1 + a ^ 2 / 2, a, 0, 0, a ^ 2 / 2; a, 1, 0, 0, a; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; -(a ^ 2 / 2), -a, 0, 0, 1 - a ^ 2 / 2]
  | .adS => !![1, 0, 0, 0, 0; 0, 1, 0, a, a; 0, 0, 1, 0, 0; 0, -a, 0, 1 - a ^ 2 / 2, -(a ^ 2 / 2); 0, a, 0, a ^ 2 / 2, 1 + a ^ 2 / 2]

/-- **The field operators on de Sitter and anti-de Sitter space.**  The notation is that of `FreeTheory`: `w f` is the one-particle vector `φ(f)Ω`, `Γ` the representation of the isometries, `Φ f = exp(i φ(f))`,
`Ω` the vacuum.  `φ`, `D`, `Ω₀` are as in `FieldOps`. -/
structure CurvedField (S : Space) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (w : TestFn → K)
    (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H) (Ω : H) (D : Submodule ℂ H) (φ : TestFn → D →ₗ[ℂ] D) (Ω₀ : D) : Prop where
  /-- Field operators with Wick's theorem, for the two-point function `⟨w f, w g⟩` (see `Particle.w_apart`, `Particle.w_inner`). -/
  ops : FieldOps Φ (fun f g => inner ℂ (w f) (w g)) Ω D φ Ω₀
  /-- Only the values of the test function on the hyperboloid matter. -/
  surface : ∀ f g : TestFn, (∀ X, Pt S X → f.1 X = g.1 X) → φ f = φ g
  /-- The isometries map the domain to itself. -/
  cov_dom : ∀ Λ, Isom S Λ → ∀ x ∈ D, Γ Λ x ∈ D
  /-- **Covariance**: `Γ(Λ) φ(f) = φ(f') Γ(Λ)` on `D`, where `f'` is `f` moved by `Λ`. -/
  cov : ∀ Λ f f', Isom S Λ → Carried S Λ f f' → ∀ x y : D, Γ Λ (x : H) = y → Γ Λ (φ f x : H) = φ f' y
  /-- **Invariance of all Wightman functions** under the isometries. -/
  invariant : ∀ Λ (l l' : List TestFn), Isom S Λ → List.Forall₂ (Carried S Λ) l l' → wightman φ Ω₀ l = wightman φ Ω₀ l'
  /-- **Locality**: field operators at spacelike separation commute. -/
  local_comm : ∀ f g, Apart S f g → φ f * φ g = φ g * φ f
  /-- **The Klein–Gordon equation** `(□ - M²)φ = 0`, with `M² = 2` in de Sitter space and `M² = -2` in anti-de Sitter space. -/
  klein_gordon : ∀ f, φ (dAl S f - (2 * S.sgn) • f) = 0
  /-- On every vector of the domain the field is continuous in the test function. -/
  cont : ∀ (B : TopologicalSpace.Compacts (Fin 5 → ℝ)) (x : D), Continuous fun f : 𝓓_{B}(Fin 5 → ℝ, ℝ) => (φ (toTest f) x : H)
  /-- **All Wightman functions are continuous multilinear functions** of test functions with support in a fixed compact set.  Thus they are distributions in each variable. -/
  distr : ∀ (B : TopologicalSpace.Compacts (Fin 5 → ℝ)) (n : ℕ), ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin n => 𝓓_{B}(Fin 5 → ℝ, ℝ)) ℂ, ∀ f, M f = wightman φ Ω₀ (List.ofFn fun i => toTest (f i))
  /-- **Clustering**: if some of the fields are moved by the isometries `trans S a`, `a → ∞`, the Wightman functions factorise.  (`trans S a` is an isometry, and by `invariant` the same holds for all conjugate
  one-parameter groups.) -/
  cluster : (∀ a, Isom S (trans S a)) ∧ ∀ (l m : List TestFn) (m' : ℝ → List TestFn), (∀ a, List.Forall₂ (Carried S (trans S a)) m (m' a)) →
    Tendsto (fun a => wightman φ Ω₀ (l ++ m' a)) atTop (𝓝 (wightman φ Ω₀ l * wightman φ Ω₀ m))

/-- **The Euclidean field `E` continues to the free field on `S` with two-point function `W`, with its field operators.**  This is `Continues` of `StatementCurved.lean` with the field operators added.  `Z` is a set of
sequences of characteristic functionals of lattice fields; the reflected expectations converge to the inner products of the vectors `exp(-cov f f / 2) e(i q f)` of the functionals `exp(i φ(f))` of the Euclidean
field. -/
def ContinuesField (S : Space) (W : ℂ → ℂ) (Δ : ℤ) (E : Euclid) (Z : Set (ℕ → E.T → ℂ)) : Prop := KleinGordon S W ∧
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K),
    Particle S W Δ E k w U q ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
    FreeTheory S E w U q e Γ Φ ∧
  (∃ (D : Submodule ℂ H) (φ : TestFn → D →ₗ[ℂ] D) (Ω₀ : D), CurvedField S w Γ Φ (e 0) D φ Ω₀) ∧
  ∀ z ∈ Z, ∀ f g, E.pos f → E.pos g →
    Tendsto (fun n => z n (g - E.refl f)) atTop (𝓝 (inner ℂ ((Real.exp (-(E.cov f f) / 2) : ℂ) • e (Complex.I • q f)) ((Real.exp (-(E.cov g g) / 2) : ℂ) • e (Complex.I • q g))))

/-- **From the lattice to the Wightman field on de Sitter space**, `M² = 2H²`.  The sequences are the characteristic functions of the critical lattice fields on the sphere (see `StatementSphere.lean`), for spacings
`a_n → 0` with `⌊log₂ ⌊1/a_n⌋⌋ ∉ E`.  Along the same sequences all `n`-point functions of the lattice fields converge to the sums over pairings with the covariance `sphCov`. -/
def CritDeSitter (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  (∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    MomentsTo Set.univ μ (fun n => sphT (μ n) (a n)) sphCov) ∧
  ContinuesField .dS wDS 0 sphereE
  {z | ∃ J, Critical ρ J ∧ ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) ∧ ∃ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) ∧
    z = fun n h => ∫ φ, Complex.exp (Complex.I * sphT (μ n) (a n) h φ) ∂(μ n : Measure (Site → ℝ))}

/-- The characteristic functionals of the critical lattice fields in the half-space (see `StatementAdS3.lean`), for scales `L_n → ∞` with `⌊log₂ L_n⌋ ∉ E`.  `P φ` is the field `φ` itself, or its even or odd
part under the reflection `x₃ ↦ -x₃`. -/
def halfSeqs (ρ : Measure ℝ) (E : Set ℕ) (P : (Site → ℝ) → Site → ℝ) : Set (ℕ → ((Fin 4 → ℝ) → ℝ) → ℂ) :=
  {z | ∃ J, Critical ρ J ∧ ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ (∀ n, Nat.log 2 (L n) ∉ E) ∧ ∃ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) ∧
    z = fun n f => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f (P φ)) ∂(μ n : Measure (Site → ℝ))}

/-- **From the lattice to the Wightman fields on anti-de Sitter space**, `M² = -2`: for the field in the half-space without a wall, for its even part (`Δ = 1`) and for its odd part (`Δ = 2`).
Along the same sequences all `n`-point functions of the lattice fields converge to the sums over pairings.  For the even and the odd part this is stated for all joint `n`-point functions: a pair `(f, h)` stands
for the even part against `f` plus the odd part against `h`, and there are no correlations between the two. -/
def CritAntiDeSitter (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  (∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    MomentsTo {f | Inside f} μ (fun n => TA (Sig (μ n) (L n)) (L n)) (covH greenHalf) ∧
    MomentsTo {f : ((Fin 4 → ℝ) → ℝ) × ((Fin 4 → ℝ) → ℝ) | Inside f.1 ∧ Inside f.2} μ (fun n f φ => TA (Sig (μ n) (L n)) (L n) f.1 (fun x => (φ x + φ (flp x)) / √2)
      + TA (Sig (μ n) (L n)) (L n) f.2 (fun x => (φ x - φ (flp x)) / √2)) (fun f h => covH green1 f.1 h.1 + covH green2 f.2 h.2)) ∧
  ContinuesField .adS wHalf 1 (halfE greenHalf) (halfSeqs ρ E id) ∧
  ContinuesField .adS w1 1 (halfE green1) (halfSeqs ρ E fun φ x => (φ x + φ (flp x)) / √2) ∧
  ContinuesField .adS w2 2 (halfE green2) (halfSeqs ρ E fun φ x => (φ x - φ (flp x)) / √2)

/-! ### The abstract Fock space -/

/-- **Field operators on any Fock space.**  For every complex Hilbert space `H` with exponential vectors `e ψ`, `⟨e ψ, e χ⟩ = exp ⟨ψ, χ⟩`, that span a dense subspace, and for unitary operators `W ψ` with
`W ψ (e χ) = exp(-‖ψ‖²/2 - ⟨ψ, χ⟩) e(χ + ψ)` (Weyl operators) the generators of `t ↦ W(i t ψ)` are field operators `φ(ψ)`, labelled by the vectors `ψ` of the one-particle space `K`, with two-point function
`⟨ψ, χ⟩`. -/
def FockFields : Prop := ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (W : K → H →L[ℂ] H),
  (∀ ψ χ, inner ℂ (e ψ) (e χ) = Complex.exp (inner ℂ ψ χ)) → Dense (Submodule.span ℂ (Set.range e) : Set H) →
  (∀ ψ χ, W ψ (e χ) = Complex.exp (-(‖ψ‖ : ℂ) ^ 2 / 2 - inner ℂ ψ χ) • e (χ + ψ)) →
  ∃ (D : Submodule ℂ H) (φ : K → D →ₗ[ℂ] D) (Ω₀ : D), FieldOps (fun ψ => W (Complex.I • ψ)) (fun ψ χ => inner ℂ ψ χ) (e 0) D φ Ω₀

end RealTime.Wick
