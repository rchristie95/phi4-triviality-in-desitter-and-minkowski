import DSTriviality.Statement
import DSTriviality.StatementCurved
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Energy, momentum, and the two fields on anti-de Sitter space

Four statements about the free fields of `Statement.lean` (`OneParticle`, `FreeField`) and `StatementCurved.lean` (`Particle`, `FreeTheory`).  Each holds for **every** realisation of these
structures; that there are some is `minkowski_free`, `de_sitter_free` and `anti_de_sitter_free`.  The proofs are in `SpecMain.lean`.

* `MinkowskiSpectrum`: the joint spectrum of energy and momentum on the Fock space of the massless field on Minkowski space.
* `AdSEnergy`: the energy operator on the Fock space of the three fields on anti-de Sitter space, its eigenvalues and the mass gap.
* `AdSTwoFields`: the fields with `Δ = 1` and `Δ = 2` on one Fock space, where they commute and are independent, and where their sum divided by `√2` is the field of `greenHalf`.
* `BoundaryValues`: the two-point function of smeared fields at real points, with arbitrary supports, as the limit of integrals of the two-point function at complex points.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix

namespace RealTime.Spec

open FlatTriviality

/-! ### Energy and momentum on Minkowski space -/

/-- The Lorentz product `a₀p₀ - a₁p₁ - a₂p₂ - a₃p₃`. -/
def mdot (a p : Fin 4 → ℝ) : ℝ := a 0 * p 0 - a 1 * p 1 - a 2 * p 2 - a 3 * p 3

/-- The closed forward cone `p₀ ≥ |𝐩|`. -/
def Forward : Set (Fin 4 → ℝ) := {p | 0 ≤ p 0 ∧ 0 ≤ lorentzSq p}

/-- Its boundary, the light cone `p₀ = |𝐩|`. -/
def Light : Set (Fin 4 → ℝ) := {p | 0 ≤ p 0 ∧ lorentzSq p = 0}

/-- **The joint spectral measure** of the translations `T a = exp(i(a₀H - 𝐚·𝐏))`: orthogonal projections `P B` for the Borel sets `B` of energy-momentum space.
`diag` says that `B ↦ ‖P B x‖²` is a finite measure and gives its Fourier transform, `off` is the same for two vectors and a complex measure. -/
structure JointSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : (Fin 4 → ℝ) → H →L[ℂ] H) (P : Set (Fin 4 → ℝ) → H →L[ℂ] H) : Prop where
  symm : ∀ B, MeasurableSet B → ∀ x y, inner ℂ (P B x) y = inner ℂ x (P B y)
  inter : ∀ B C, MeasurableSet B → MeasurableSet C → P B * P C = P (B ∩ C)
  univ : P Set.univ = 1
  diag : ∀ x, ∃ m : Measure (Fin 4 → ℝ), IsFiniteMeasure m ∧ (∀ B, MeasurableSet B → m B = ENNReal.ofReal (‖P B x‖ ^ 2)) ∧
    ∀ a, inner ℂ x (T a x) = ∫ p, Complex.exp (Complex.I * mdot a p) ∂m
  off : ∀ x y, ∃ m : ComplexMeasure (Fin 4 → ℝ), (∀ B, MeasurableSet B → m B = inner ℂ x (P B y)) ∧
    ∀ a, inner ℂ x (T a y) = ∫ᵛ p, Complex.exp (Complex.I * mdot a p) ∂[ContinuousLinearMap.mul ℝ ℂ; m]

/-- The joint spectrum: the points `p` with `P O ≠ 0` for all neighbourhoods `O`. -/
def spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : Set (Fin 4 → ℝ) → H →L[ℂ] H) : Set (Fin 4 → ℝ) := {p | ∀ O, IsOpen O → p ∈ O → P O ≠ 0}

/-- **The joint spectrum of energy and momentum** of the free massless field on Minkowski space, for every realisation of `OneParticle` and `FreeField`.
For one particle the spectrum is the light cone.  On the Fock space there is a joint spectral measure, it is unique, and
* it is carried by the closed forward cone (`P Forward = 1`), and the spectrum is the whole closed forward cone;
* the point `0` carries the vacuum and nothing else;
* the light cone carries the vacuum and the vectors of one particle and nothing else: a state of two or more particles has positive mass.
Here `v` is the vector of one particle with wave function `ψ` if `⟨e χ, v⟩ = ⟨χ, ψ⟩` for all `χ`.

What is not said: that the measure is absolutely continuous on the interior of the cone; the spectrum in the subspaces with a fixed number `≥ 2` of particles. -/
def MinkowskiSpectrum : Prop := ∀ (k : Test → OnePart) (w : Schw → OnePart) (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (E₁ : ℂ → OnePart →L[ℂ] OnePart),
  OneParticle k w U E₁ →
    (∃ P, JointSpectrum (fun a => U a 1) P ∧ P Light = 1 ∧ P {0} = 0 ∧ spec P = Light) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : OnePart → H) (E : ℂ → H →L[ℂ] H)
      (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H) (Φ : Schw → H →L[ℂ] H), FreeField k w U e E Γ Φ →
      ∃ P, JointSpectrum (fun a => Γ a 1) P ∧ (∀ P', JointSpectrum (fun a => Γ a 1) P' → ∀ B, MeasurableSet B → P' B = P B) ∧
        P Forward = 1 ∧ spec P = Forward ∧
        (∀ x, P {0} x = inner ℂ (e 0) x • e 0) ∧
        ∀ x, P Light x = x ↔ ∃ (c : ℂ) (ψ : OnePart) (v : H), (∀ χ, inner ℂ (e χ) v = inner ℂ χ ψ) ∧ x = c • e 0 + v

/-! ### The energy on anti-de Sitter space -/

/-- **The energy operator** `A` and the projections `P n` onto its eigenspaces, for a unitary group `T t = exp(itA)` with period `2π` on a Hilbert space with the vacuum `Ω`. -/
structure Energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Δ : ℕ) (Ω : H) (T : ℝ → H →L[ℂ] H) (P : ℤ → H →L[ℂ] H) (A : H →ₗ.[ℂ] H) : Prop where
  /-- `P n` is the orthogonal projection onto the vectors with `T t x = e^{int} x`, and every vector is the orthogonal sum of its components. -/
  eig : ∀ n x, P n x = x ↔ ∀ t : ℝ, T t x = Complex.exp (Complex.I * n * t) • x
  symm : ∀ n x y, inner ℂ (P n x) y = inner ℂ x (P n y)
  proj : ∀ n m x, P m (P n x) = if n = m then P n x else 0
  sum : ∀ x, HasSum (fun n => P n x) x
  exp : ∀ (t : ℝ) x, HasSum (fun n : ℤ => Complex.exp (Complex.I * n * t) • P n x) (T t x)
  /-- Matrix elements of `P n` are Fourier coefficients. -/
  fourier : ∀ x y (n : ℤ), ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * inner ℂ x (T t y) = 2 * Real.pi * inner ℂ x (P n y)
  /-- **The spectrum** is `{0} ∪ {Δ, Δ + 1, Δ + 2, …}`, and only multiples of the vacuum have energy zero. -/
  vac : ∀ x, P 0 x = inner ℂ Ω x • Ω
  gap : ∀ n : ℤ, n ≠ 0 → n < Δ → P n = 0
  all : ∀ n : ℤ, Δ ≤ n → P n ≠ 0
  /-- `A` is self-adjoint and generates `T` (Stone): its domain are the vectors for which `t ↦ T t x` is differentiable. -/
  sa : IsSelfAdjoint A
  deriv : ∀ (x : A.domain) (t : ℝ), HasDerivAt (fun t => T t x) (Complex.I • T t (A x)) t
  dom : ∀ x d, HasDerivAt (fun t => T t x) d 0 → x ∈ A.domain
  A_eig : ∀ n x, P n x = x → ∃ h : x ∈ A.domain, A ⟨x, h⟩ = (n : ℂ) • x
  /-- **The mass gap**: `A ≥ Δ` on the vectors orthogonal to the vacuum. -/
  A_ge : ∀ x : A.domain, inner ℂ Ω (x : H) = 0 → Δ * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (A x)).re

/-- The energy on the Fock space over every one-particle space with the two-point function `W`, where time is `clock t`. -/
def HasEnergy (W : ℂ → ℂ) (Δ : ℕ) (E : Euclid) : Prop := ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K), Particle .adS W Δ E k w U q →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
    FreeTheory .adS E w U q e Γ Φ → ∃ P A, Energy Δ (e 0) (fun t => Γ (clock t)) P A

/-- **The energy on the Fock space in anti-de Sitter space.**  Its spectrum is `{0} ∪ {Δ, Δ + 1, …}` with `Δ = 1` for `greenHalf` and `green1` and `Δ = 2` for `green2`; the vacuum is the only
vector of energy zero.

What is not said: the multiplicities of the energies. -/
def AdSEnergy : Prop := HasEnergy wHalf 1 (halfE greenHalf) ∧ HasEnergy w1 1 (halfE green1) ∧ HasEnergy w2 2 (halfE green2)

/-! ### The two fields on anti-de Sitter space -/

/-- `f/√2`. -/
noncomputable def hf (f : TestFn) : TestFn := (√2)⁻¹ • f

/-- The vector of a pair of functionals `exp(i φ₁(f) + i φ₂(h))` of the two Euclidean fields at positive times. -/
noncomputable def pairVec {K₁ K₂ H : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q₁ : (halfE green1).T → K₁) (q₂ : (halfE green2).T → K₂) (e : WithLp 2 (K₁ × K₂) → H) (f h : (Fin 4 → ℝ) → ℝ) : H :=
  (Real.exp (-(covH green1 f f + covH green2 h h) / 2) : ℂ) • e (Complex.I • WithLp.toLp 2 (q₁ f, q₂ h))

/-- **The two fields `φ₁` and `φ₂` on one Fock space** `H`, over the orthogonal sum of the two one-particle spaces.  `Φ₁ f = exp(i φ₁(f))`, `Φ₂ f = exp(i φ₂(f))`. -/
structure TwoFields {K₁ K₂ H : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v₁ : TestFn → K₁) (U₁ : Matrix (Fin 5) (Fin 5) ℝ → K₁ →L[ℂ] K₁) (q₁ : (halfE green1).T → K₁) (v₂ : TestFn → K₂) (U₂ : Matrix (Fin 5) (Fin 5) ℝ → K₂ →L[ℂ] K₂) (q₂ : (halfE green2).T → K₂)
    (e : WithLp 2 (K₁ × K₂) → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ₁ Φ₂ : TestFn → H →L[ℂ] H) : Prop where
  /-- Fock space. -/
  e_inner : ∀ φ ψ, inner ℂ (e φ) (e ψ) = Complex.exp (inner ℂ φ ψ)
  e_dense : Dense (Submodule.span ℂ (Set.range e) : Set H)
  /-- One representation of the isometries, which acts on both fields. -/
  Γ_e : ∀ Λ, Isom .adS Λ → ∀ φ χ, Γ Λ (e (WithLp.toLp 2 (φ, χ))) = e (WithLp.toLp 2 (U₁ Λ φ, U₂ Λ χ))
  cov₁ : ∀ Λ f f', Isom .adS Λ → Carried .adS Λ f f' → Γ Λ * Φ₁ f = Φ₁ f' * Γ Λ
  cov₂ : ∀ Λ f f', Isom .adS Λ → Carried .adS Λ f f' → Γ Λ * Φ₂ f = Φ₂ f' * Γ Λ
  /-- The fields create the vectors `v₁ f` and `v₂ f`. -/
  Φ₁_e : ∀ f ψ, Φ₁ f (e ψ) = Complex.exp (-(‖v₁ f‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • WithLp.toLp 2 (v₁ f, (0 : K₂))) ψ) • e (ψ + Complex.I • WithLp.toLp 2 (v₁ f, (0 : K₂)))
  Φ₂_e : ∀ f ψ, Φ₂ f (e ψ) = Complex.exp (-(‖v₂ f‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • WithLp.toLp 2 ((0 : K₁), v₂ f)) ψ) • e (ψ + Complex.I • WithLp.toLp 2 ((0 : K₁), v₂ f))
  /-- **The two fields commute**, at all distances. -/
  comm : ∀ f h, Φ₁ f * Φ₂ h = Φ₂ h * Φ₁ f
  /-- **They are independent** in the vacuum: expectations factorise, for all operators `A` and `B` in the algebras generated by the one and the other field. -/
  indep : ∀ A ∈ Algebra.adjoin ℂ (Set.range Φ₁), ∀ B ∈ Algebra.adjoin ℂ (Set.range Φ₂), inner ℂ (e 0) ((A * B) (e 0)) = inner ℂ (e 0) (A (e 0)) * inner ℂ (e 0) (B (e 0))
  vac : ∀ f h, inner ℂ (e 0) ((Φ₁ f * Φ₂ h) (e 0)) = Complex.exp (-(‖v₁ f‖ : ℂ) ^ 2 / 2) * Complex.exp (-(‖v₂ h‖ : ℂ) ^ 2 / 2)
  /-- The vacuum is cyclic for the two fields together. -/
  cyclic : Dense (Submodule.span ℂ (Set.range fun f : TestFn × TestFn => (Φ₁ f.1 * Φ₂ f.2) (e 0)) : Set H)
  /-- **`H` is the space reconstructed from the two independent Euclidean fields** with the covariances `covH green1` and `covH green2`. -/
  rec_inner : ∀ f h f' h', (halfE green1).pos f → (halfE green2).pos h → (halfE green1).pos f' → (halfE green2).pos h' →
    inner ℂ (pairVec q₁ q₂ e f h) (pairVec q₁ q₂ e f' h') = Real.exp (-(covH green1 (f' - (halfE green1).refl f) (f' - (halfE green1).refl f)) / 2) *
      Real.exp (-(covH green2 (h' - (halfE green2).refl h) (h' - (halfE green2).refl h)) / 2)
  rec_dense : Dense (Submodule.span ℂ {x | ∃ f h, (halfE green1).pos f ∧ (halfE green2).pos h ∧ x = pairVec q₁ q₂ e f h} : Set H)

/-- **The inner products are limits of the lattice models.**  `μ n` are states of the critical model on `ℤ⁴` with the single-spin measure `ρ`, and `L n` scales outside a set of density zero.
The functionals `exp(i φ₁(f) + i φ₂(h))` of `φ₁ = (φ_x + φ_{θx})/√2` and `φ₂ = (φ_x - φ_{θx})/√2`, `θ` the reflection `x₃ ↦ -x₃`, have reflected expectations that converge to the inner products of
the vectors `pairVec`. -/
def PairLimit (ρ : Measure ℝ) {K₁ K₂ H : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q₁ : (halfE green1).T → K₁) (q₂ : (halfE green2).T → K₂) (e : WithLp 2 (K₁ × K₂) → H) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    ∀ f h f' h', (halfE green1).pos f → (halfE green2).pos h → (halfE green1).pos f' → (halfE green2).pos h' →
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (TA (Sig (μ n) (L n)) (L n) (f' - (halfE green1).refl f) (fun x => (φ x + φ (flp x)) / √2)
        + TA (Sig (μ n) (L n)) (L n) (h' - (halfE green2).refl h) (fun x => (φ x - φ (flp x)) / √2) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop
        (𝓝 (inner ℂ (pairVec q₁ q₂ e f h) (pairVec q₁ q₂ e f' h')))

/-- **The fields with `Δ = 1` and `Δ = 2` together.**  For every realisation of the two one-particle spaces there is a Fock space over their sum with both fields (`TwoFields`), whose inner
products are the limits of the critical Ising and `φ⁴` models on the lattice (`PairLimit`), and on the same space with the same vacuum and the same isometries `f ↦ Φ₁(f/√2) Φ₂(f/√2)`, that is
`(φ₁ + φ₂)/√2`, is the free field of `greenHalf` in the sense of `FreeTheory`, with everything that is said there; in particular the vacuum is cyclic already for the sum.
The two fields are given by the sum: `φ₁(f) = (φ(f) - φ(f⁻))/√2` and `φ₂(f) = (φ(f) + φ(f⁻))/√2` with `f⁻(X) = f(-X)`.

What is not said: that the two one-particle representations are irreducible or inequivalent; anything on the half-space model with a field that vanishes at the boundary. -/
def AdSTwoFields : Prop := ∀ (K₁ : Type) [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] (K₂ : Type) [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  (k₁ : (Fin 5 → ℂ) → K₁) (v₁ : TestFn → K₁) (U₁ : Matrix (Fin 5) (Fin 5) ℝ → K₁ →L[ℂ] K₁) (q₁ : (halfE green1).T → K₁)
  (k₂ : (Fin 5 → ℂ) → K₂) (v₂ : TestFn → K₂) (U₂ : Matrix (Fin 5) (Fin 5) ℝ → K₂ →L[ℂ] K₂) (q₂ : (halfE green2).T → K₂),
  Particle .adS w1 1 (halfE green1) k₁ v₁ U₁ q₁ → Particle .adS w2 2 (halfE green2) k₂ v₂ U₂ q₂ →
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : WithLp 2 (K₁ × K₂) → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ₁ Φ₂ : TestFn → H →L[ℂ] H),
    TwoFields v₁ U₁ q₁ v₂ U₂ q₂ e Γ Φ₁ Φ₂ ∧
    PairLimit isingSpin q₁ q₂ e ∧ (∀ l b : ℝ, 0 < l → PairLimit (phiSpin l b) q₁ q₂ e) ∧
    (∃ (k : (Fin 5 → ℂ) → WithLp 2 (K₁ × K₂)) (v : TestFn → WithLp 2 (K₁ × K₂)) (U : Matrix (Fin 5) (Fin 5) ℝ → WithLp 2 (K₁ × K₂) →L[ℂ] WithLp 2 (K₁ × K₂)) (q : (halfE greenHalf).T → WithLp 2 (K₁ × K₂)),
      (∀ Z, Tube .adS Z → k Z = ((√2 : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 (k₁ Z, k₂ Z)) ∧ (∀ f, v f = ((√2 : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 (v₁ f, v₂ f)) ∧
      (∀ f, (halfE greenHalf).pos f → q f = ((√2 : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 (q₁ f, q₂ f)) ∧
      Particle .adS wHalf 1 (halfE greenHalf) k v U q ∧ FreeTheory .adS (halfE greenHalf) v U q e Γ fun f => Φ₁ (hf f) * Φ₂ (hf f)) ∧
    ∀ f f' : TestFn, (∀ X, f'.1 X = f.1 (-X)) → Φ₁ f = (Φ₁ (hf (hf (f - f'))) * Φ₂ (hf (hf (f - f')))) ∧ Φ₂ f = (Φ₁ (hf (hf (f + f'))) * Φ₂ (hf (hf (f + f'))))

/-! ### The two-point function at real points -/

/-- **The prescription**: the real point `X` with its time moved by `iε`.  In anti-de Sitter space the time is the angle `t` in `(X₀, X₄) = r (sin t, cos t)`.  In de Sitter space it is the conformal
time `t` in `X₀ = tan t`, and the point is `(tan(t + iε), (X₁, X₂, X₃, X₄) cos t / cos(t + iε))`. -/
noncomputable def shiftT (S : Space) (ε : ℝ) (X : Fin 5 → ℝ) : Fin 5 → ℂ := match S with
  | .dS => fun i => (if i = 0 then X 0 * Real.cosh ε + Complex.I * Real.sinh ε else X i) / (Real.cosh ε - Complex.I * X 0 * Real.sinh ε)
  | .adS => ![X 0 * Real.cosh ε + Complex.I * X 4 * Real.sinh ε, X 1, X 2, X 3, X 4 * Real.cosh ε - Complex.I * X 0 * Real.sinh ε]

/-- The two-point function of the smeared fields is the boundary value of `W`, for every realisation of the one-particle space. -/
def BoundaryValue (S : Space) (W : ℂ → ℂ) (Δ : ℤ) (E : Euclid) : Prop :=
  -- the shifted points are in the domain of analyticity, and they converge to the real points
  (∀ ε, 0 < ε → ∀ X, Pt S X → Tube S (shiftT S ε X)) ∧ (∀ X, Tendsto (fun ε => shiftT S ε X) (𝓝[>] 0) (𝓝 (real X))) ∧
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : E.T → K), Particle S W Δ E k w U q →
    -- the vector of a test function is the limit of the vectors of the shifted points, in the norm of the Hilbert space
    (∀ g : TestFn, Tendsto (fun ε => ∫ Y, (g.1 Y : ℂ) • k (shiftT S ε Y) ∂vol S) (𝓝[>] 0) (𝓝 (w g))) ∧
    -- the two-point function, for arbitrary supports
    ∀ f g : TestFn, (∀ ε, 0 < ε → Integrable (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * W (formC S (real z.1) (shiftT S ε z.2))) ((vol S).prod (vol S))) ∧
      Tendsto (fun ε => ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * W (formC S (real z.1) (shiftT S ε z.2)) ∂(vol S).prod (vol S)) (𝓝[>] 0) (𝓝 (inner ℂ (w f) (w g)))

/-- **Boundary values at two real points**, for the four fields and for test functions with arbitrary supports:
`⟨w f, w g⟩ = lim_{ε → 0} ∬ f(X) g(Y) W(X·Y_ε) dX dY`, where `Y_ε` is `Y` with its time moved by `iε` (`shiftT`).

What is not said: that other ways to approach the real points give the same limit; the order of the singularity. -/
def BoundaryValues : Prop := BoundaryValue .dS wDS 0 sphereE ∧ BoundaryValue .adS wHalf 1 (halfE greenHalf) ∧ BoundaryValue .adS w1 1 (halfE green1) ∧ BoundaryValue .adS w2 2 (halfE green2)

end RealTime.Spec
