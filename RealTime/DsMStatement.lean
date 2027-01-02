import RealTime.DsMDefs
import RealTime.DsMThDefs
import RealTime.DsMM0Defs
import FixedCoupling.RgValDef

/-!
# Light scalar fields on de Sitter space in real time: the statements

The theorem on the limits at a small fixed coupling (`Rg.sh_MainClaimV` in `FixedCoupling/RgValDef.lean`) gives on the sphere `S⁴`, which is Euclidean de Sitter space of radius one, Gaussian
fields with every `M² ∈ (0, 2]` and the covariance `r (-Δ + M²)⁻¹`, where `r > 0` depends on the coupling.  `StatementCurved.lean` continues only the case `M² = 2` to real time.
This file says that all of them continue, and that the real-time theories are the free scalar fields of mass `M`:

* `DeSitterAllMasses` (`DsMDefs.lean`): for **every** `M² > 0` the field on the sphere with the covariance kernel `dSW M2 r (p·q)` continues to the free field of mass `M` on de Sitter space.  This contains a
  one-particle space with a strongly continuous unitary representation of the isometries, real test functions, the Fock space reconstructed from the Euclidean field, covariant Weyl operators
  that commute at spacelike separation, a cyclic vacuum, and uniqueness of the invariant vector.  In particular the covariance is positive under the reflection `p₀ ↦ -p₀`.
* `GreenM` (`DsMDefs.lean`): for every `M² > 0` the kernel `dSW M2 1 (p·q)` is the Green function of `-Δ + M²` on the sphere.
* `TwoPtTwo`: at `M² = 2` the two-point function is the one of `StatementCurved.lean`, up to the normalisation.
* `LatticeToRealTime`: **the link with the lattice.**  For every small bare coupling `l` there is `r > 0` such that for every `M² ∈ (0, 2]` and every sequence of spacings `a ≤ 1` with `a → 0` there
  are site terms with coefficients `t ≥ 0`, which lower `M²` from its value `2` in the critical model, for which the lattice fields, in every state, converge to the Gaussian field on the sphere with
  the covariance of `sphereM M2 r`, and this field continues to the free field of mass `M` on de Sitter space in real time, with the two-point function `dSW M2 r`.
* `LatticeInner`: in this situation the reflected expectations of the lattice fields converge to inner products in the Hilbert space of the real-time theory.

**The dynamics seen by an observer.**  A freely falling observer has the time translations `time Λ s` and the static patch `patch Λ` (`DsMThDefs.lean`, with the geometry in `Th.Observer`).  For every `M² > 0`, every
realisation of the theory and every observer:

* `ShortDistance`: the singularity of the two-point function at short distance does not depend on the mass;
* `ThermalAllMasses`: the vacuum is in equilibrium at the temperature `1/(2π)` and at no other;
* `RelaxAllMasses`: every state returns to this equilibrium at late times;
* `LateTimes`: the correlation functions decay like `e^{-(3/2 - √(9/4 - M²)) s}` for `M² < 9/4`, no faster and no slower, so slowly for light fields; for `M² ≥ 9/4` faster than `e^{-δs}`, for all `δ < 3/2`;
* `NoLowestEnergy`: the energy of the observer is not bounded below;
* `DetectorAllMasses`: the transition rates of a detector obey detailed balance at the temperature `1/(2π)`;
* `DetectorFormula`: these rates in closed form, as a product of four Gamma functions; they are positive at every energy;
* `RelaxRate`: for test functions in the static patch, and for the field operators `exp(iφ(f))`, an upper bound for the decay in both directions of time, for `M² < 9/4` with the rate `3/2 - √(9/4 - M²)`;
* `LateTail`: for `M² < 9/4` the exact leading term at late times for test functions, with its constant and its phase, which shows that this rate is optimal for one particle; `LateCommutator`: for `M² < 9/4` the
  leading term of the commutator of the fields; for `M² ≠ 2` it gives a tail inside the light cone, and for `M² = 2` it is zero;
* `HeavyRate`, `HeavyTail`: for `M² > 9/4` the decay with the exact rate `3/2`, and the leading term, a damped oscillation with the frequencies `± √(M² - 9/4)`;
* `CriticalTail`: for `M² = 9/4`, where the two regimes meet, the decay `s e^{-3s/2}` with its constant;
* `FieldTail`: the same leading terms for the correlation functions of the field operators `exp(iφ(f))` in Fock space, for every `M² > 0`, with an exact formula; the rates are optimal there as well;
* `SecondLaw`: no unitary operation in the static patch lowers the energy of the vacuum;
* `LatticeDynamics`: these correlation functions in real time are the analytic continuations of the limits of the lattice expectations, in the angle of rotation of the sphere.

**The limit `M² → 0`.**  The two-point functions have no limit, but the divergent part is a constant:

* `LightField`: `W_M(b) = 3r/(8π² M²) + r W0(b) + o(1)`, with an explicit function `W0` (`DsMM0Defs.lean`), which solves `□ W0 = 3/(8π²)`;
* `LightFieldSphere`: the same for the covariance on the sphere; `W0` is the Green function of `-Δ` on the functions with mean zero;
* `MasslessWalk`: in the limit the field seen by an observer performs a random walk: the mean square of its change in the time `s` is `~ r s/(4π²)`, while at a positive mass it tends to a constant, which is
  `~ 3r/(4π² M²)` for light fields;
* `SlowRelaxation`: the passage between the two, at times `s = τ/M²`: the correlations are `3r/(8π² M²) · e^{-M² s/3}`, those of an Ornstein–Uhlenbeck process.

**What is not said.**  The lattice models themselves have no real-time dynamics here: the limit is taken first, on the sphere, and then it is continued.  For `M² > 2` the free theory is constructed
here but not obtained from a lattice; `HeavyStatement.lean` does this for all `M² > 0`.  At `M² = 0` itself no theory is constructed; only the limit `M² → 0` of two-point functions is treated.  In the limit from the lattice the test functions on the sphere are smooth,
while `sphereM` uses all continuous ones.  The other cases of the main claim (intermediate and light window, where the constant mode is not Gaussian or diverges) are not continued.
As in `StatementCurved.lean` the field operators enter through the Weyl operators `exp(i φ(f))`.
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace RealTime.DsM

/-- At `M² = 2`: `dSW 2 r b = r/(8π²(1 - b))`, which is `wDS` up to its normalisation, for all `b` outside of the cut. -/
def TwoPtTwo : Prop := ∀ (r : ℝ) (b : ℂ), ¬(b.im = 0 ∧ 1 ≤ b.re) →
  dSW 2 r b = r / (8 * Real.pi ^ 2 * (1 - b)) ∧ dSW 2 r b = r * ((∫ z : S4 × S4, green z.1 z.2 ∂area.prod area : ℝ) : ℂ) * wDS b

/-- The lattice fields with spacings `a n` in the states `σ n` converge to the centred Gaussian field on the sphere with the covariance of `sphereM M2 r`, in law and with all moments, jointly for
finitely many smooth test functions.  The average of the lattice field against `h` is `a³ sphField a h φ`. -/
def ToSphere (M2 r : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ i, Rg.bx_Smooth (h i)) → ∃ ν : ProbabilityMeasure (Fin k → ℝ),
    (∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = gaussianReal 0 ((sphereM M2 r).cov (∑ i, e i • h i : C(S4, ℝ)) (∑ i, e i • h i : C(S4, ℝ))).toNNReal) ∧
    ∀ F : (Fin k → ℝ) → ℝ, Continuous F → (∃ (A : ℝ) (m : ℕ), ∀ x, |F x| ≤ A * (1 + ‖x‖) ^ m) →
      (∀ᶠ n in atTop, Integrable (fun φ => F fun i => a n ^ 3 * sphField (a n) (h i) φ) (σ n : Measure (Site → ℝ))) ∧
      Tendsto (fun n => ∫ φ, F (fun i => a n ^ 3 * sphField (a n) (h i) φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))

/-- **From the lattice to real time.**  The critical lattice model with the bare coupling `l` has the single-site weight `phiSpin (l/4) b`; `Rg.bx_IsSt l b a t σ` says that `σ` is a state of this
model on `aℤ⁴` with the site term `+½ t a² cf(x)² φ_x²` in the exponent of the Gibbs weight, where `cf` is the conformal factor of the sphere.  For `t ≥ 0` this term **lowers** the square of the
mass, in the bare parameters from `M² = 2` to `M² = 2 - t`.  For `t = 0` it is the critical flat model without any further term, whose limit on the sphere has `M² = 2`, the conformal value. -/
def LatticeToRealTime : Prop := ∃ ls : ℝ, 0 < ls ∧ ∃ Cr : ℝ, ∀ l, 0 < l → l ≤ ls →
  (∃! b, Critical (phiSpin (l / 4) b) 1) ∧ ∀ b, Critical (phiSpin (l / 4) b) 1 → ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ ∀ M2 : ℝ, 0 < M2 → M2 ≤ 2 →
    (∀ a : ℕ → ℝ, (∀ n, 0 < a n) → (∀ n, a n ≤ 1) → Tendsto a atTop (𝓝 0) → ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧ (∃ σ : ℕ → ProbabilityMeasure (Site → ℝ), ∀ n, Rg.bx_IsSt l b (a n) (t n) (σ n)) ∧
      ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, Rg.bx_IsSt l b (a n) (t n) (σ n)) → ToSphere M2 r a σ) ∧
    (∀ h : C(S4, ℝ), Rg.bx_Smooth h → (sphereM M2 r).cov h h = r * Rg.bx_sobo M2 fun p => h p) ∧
    ContinuesM M2 (dSW M2 r) (sphereM M2 r)

/-- **The reflected expectations of the lattice fields converge to inner products of the real-time theory.**  In the situation of `LatticeToRealTime`: for smooth `f`, `g` supported at positive
Euclidean time, `⟨cos(φ(g) - φ(f ∘ θ))⟩` on the lattice tends to `exp(-cov(g - f ∘ θ, g - f ∘ θ)/2)`, which by `FreeTheory.rec_inner` is the inner product of the vectors of `exp(i φ(f))` and
`exp(i φ(g))` in the Hilbert space `H` of the real-time theory. -/
def LatticeInner : Prop := ∀ (M2 r : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), 0 < M2 → M2 ≤ 2 → 0 < r → ToSphere M2 r a σ →
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K),
    Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H) (v : C(S4, ℝ) → H),
    FreeTheory .dS (sphereM M2 r) w U q e Γ Φ ∧ (∀ f, v f = (Real.exp (-((sphereM M2 r).cov f f) / 2) : ℂ) • e (Complex.I • q f)) ∧
    ∀ f g : C(S4, ℝ), Rg.bx_Smooth f → Rg.bx_Smooth g → tsupport f ⊆ {p | 0 < (p : R5) 0} → tsupport g ⊆ {p | 0 < (p : R5) 0} →
      Tendsto (fun n => ((∫ φ, Real.cos (a n ^ 3 * sphField (a n) (g - turn flipS f) φ) ∂(σ n : Measure (Site → ℝ)) : ℝ) : ℂ)) atTop (𝓝 (inner ℂ (v f) (v g)))

/-! ### The dynamics seen by an observer -/

/-- **The singularity at short distance does not depend on the mass**: `(1 - X·Y) W(X·Y) → r/(8π²)` as `X·Y → 1` from below, that is for spacelike separation.  As `(X - Y)² = 2(1 - X·Y)` this is the
singularity `r/(4π²(X - Y)²)` of the massless field on Minkowski space.  What is not said: the next term, which is logarithmic for `M² ≠ 2`. -/
def ShortDistance : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → Tendsto (fun b : ℝ => (1 - b) * (dSW M2 r b).re) (𝓝[<] 1) (𝓝 (r / (8 * Real.pi ^ 2)))

open Th in
/-- **De Sitter space is a thermal bath for the field of every mass.**  For every `M² > 0`, every realisation of the free field of mass `M` and every observer `Λ`:
* for one particle: for all test functions `f`, `g` supported in the static patch, which may overlap, `⟨φ(f) φ(g moved by the time s)⟩` continues to the strip `0 ≤ Im s ≤ 2π`, where at the upper
  boundary the order of the two fields is exchanged;
* for the field: the vacuum is a KMS state at the inverse temperature `2π` for the time translations of the observer, on the whole von Neumann algebra generated by the fields `exp(iφ(f))`,
  `f` supported in the static patch, and at no other temperature `1/β`, `β > 0`.

What is not said: that the restriction of the vacuum is the only KMS state. -/
def ThermalAllMasses : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ →
    (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, IsKMS (2 * Real.pi) (fun s => inner ℂ (w f) (U (time Λ s) (w g))) (fun s => inner ℂ (U (time Λ s) (w g)) (w f))) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → ThermalState (2 * Real.pi) (vN (Φ '' patch Λ)) (fun s => Γ (time Λ s)) (e 0) ∧
        ∀ β, 0 < β → ThermalState β (vN (Φ '' patch Λ)) (fun s => Γ (time Λ s)) (e 0) → β = 2 * Real.pi

open Th in
/-- **Return to equilibrium.**  For every `M² > 0` and every observer: the matrix elements of the time translations on the one-particle space vanish at late and at early times; and for all vectors `x`, `y` of
the Fock space and every operator `B` in the norm closure of the linear combinations of the `exp(iφ(f))`, for all test functions `f`, `⟨x, B(s) y⟩` with `B(s) = Γ(s) B Γ(-s)` tends to `⟨x, y⟩⟨Ω, B Ω⟩` as
the time `s` tends to `∞` or to `-∞`.  What is not said here: the speed (see `LateTimes` and `RelaxRate`); operators of the von Neumann algebra outside of the norm closure. -/
def RelaxAllMasses : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ →
    (∀ φ ψ : K, Tendsto (fun s => inner ℂ φ (U (time Λ s) ψ)) atTop (𝓝 0) ∧ Tendsto (fun s => inner ℂ φ (U (time Λ s) ψ)) atBot (𝓝 0)) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → ∀ B ∈ closure (Submodule.span ℂ (Set.range Φ) : Set (H →L[ℂ] H)), ∀ x y : H,
        Tendsto (fun s => inner ℂ x (Γ (time Λ s) (B (Γ (time Λ (-s)) y)))) atTop (𝓝 (inner ℂ x y * inner ℂ (e 0) (B (e 0)))) ∧
        Tendsto (fun s => inner ℂ x (Γ (time Λ s) (B (Γ (time Λ (-s)) y)))) atBot (𝓝 (inner ℂ x y * inner ℂ (e 0) (B (e 0))))

open Th in
/-- **The speed of the decay.**  Let `V`, `Z` be points of the complex domain `Tube`; their vectors `k V`, `k Z` are total in the one-particle space.  As the time `s` of any observer tends to `∞`:
* for `0 < M² < 9/4`, `e^{(3/2 - √(9/4 - M²)) s} ⟨k V, U(s) k Z⟩` tends to a number that is **not zero**, for all `V` and `Z`.  So the rate of the decay is exactly `3/2 - √(9/4 - M²)`, which is `1` for `M² = 2`
  and small for light fields;
* for every `M² > 0` and every `δ` with `0 < δ < 3/2 - Re √(9/4 - M²)` the correlation function is `O(e^{-δs})`.  (In Lean `√` of a negative number is `0`, so for `M² ≥ 9/4` this is `δ < 3/2`.)

What is not said: a rate that is uniform in the vectors; the asymptotic form of these matrix elements for `M² ≥ 9/4`.  For the vectors `w f` of test functions see `RelaxRate`, `LateTail`, `CriticalTail` and
`HeavyTail`. -/
def LateTimes : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ → ∀ V Z, Tube .dS V → Tube .dS Z →
    (M2 < 9 / 4 → ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℝ => (Real.exp ((3 / 2 - √(9 / 4 - M2)) * s) : ℂ) * inner ℂ (k V) (U (time Λ s) (k Z))) atTop (𝓝 c)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 3 / 2 - √(9 / 4 - M2) → ∃ C : ℝ, ∀ᶠ s : ℝ in atTop, ‖(inner ℂ (k V) (U (time Λ s) (k Z)) : ℂ)‖ ≤ C * Real.exp (-(δ * s))

open Th in
/-- **The energy of an observer is not bounded below**, neither for one particle nor for the field, for every `M² > 0`. -/
def NoLowestEnergy : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ →
    (∀ c, ¬EnergyBelow (fun s => U (time Λ s)) c) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → ∀ c, ¬EnergyBelow (fun s => Γ (time Λ s)) c

open Th in
/-- **The detector, for every mass.**  For every `M² > 0` there is a function `ρ` of the energy such that
* `ρ E` is the Fourier transform `∫ e^{-iEs} W(s) ds` of the two-point function `W(s) = dSW M2 r (cosh s)` along the world line.  The integral is taken at `s - iε`, where it converges absolutely, for every `ε` in `(0, 2π)`; it
  is `e^{εE} ρ E` there, and it tends to `ρ E` as `ε → 0`.  This is the rate of transitions of a detector (Unruh, DeWitt) with the energy `E`;
* `ρ E ≥ 0`, and `ρ` is not identically zero;
* **detailed balance**: `ρ(-E) = e^{2πE} ρ(E)`, the relation of a bath at the temperature `1/(2π)`;
* in every realisation the integrand at `s - iε` is the inner product of the vectors of the points of the world line at the complex times `s + iε/2` and `iε/2`.

For a closed formula for `ρ` see `DetectorFormula`.  What is not said: the response of a detector that is switched on for a finite time. -/
def DetectorAllMasses : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∃ ρ : ℝ → ℝ, (∀ E, 0 ≤ ρ E ∧ ρ (-E) = Real.exp (2 * Real.pi * E) * ρ E) ∧ (∃ E, ρ E ≠ 0) ∧
  (∀ ε, 0 < ε → ε < 2 * Real.pi → ∀ E : ℝ, Integrable (fun s : ℝ => Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε))) ∧
    ∫ s : ℝ, Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε)) = ((Real.exp (ε * E) * ρ E : ℝ) : ℂ)) ∧
  (∀ E : ℝ, Tendsto (fun ε : ℝ => ∫ s : ℝ, Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε))) (𝓝[>] 0) (𝓝 (ρ E))) ∧
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K),
    Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ → ∀ ε, 0 < ε → ε < 2 * Real.pi → ∀ s : ℝ, Tube .dS (path Λ (s + Complex.I * (ε / 2 : ℝ))) ∧
      inner ℂ (k (path Λ (s + Complex.I * (ε / 2 : ℝ)))) (k (path Λ (Complex.I * (ε / 2 : ℝ)))) = dSW M2 r (Complex.cosh (s - Complex.I * ε))

open Th in
/-- **The transition rate of the detector in closed form.**  Let `ν` be a square root of `9/4 - M²`, real for `M² ≤ 9/4` and imaginary for `M² ≥ 9/4`.  The function `ρ` of `DetectorAllMasses`, determined by the last
part, is
`ρ(E) = r/(4π³) · e^{-πE} · Γ(3/4 + ν/2 + iE/2) Γ(3/4 - ν/2 - iE/2) Γ(3/4 + ν/2 - iE/2) Γ(3/4 - ν/2 + iE/2)`,
and it is positive for every energy `E`: the vacuum excites and de-excites a detector at every energy.  (For `M² = 2`, where `ν = 1/2`, and `r = 1` this is Planck's formula of `KmsStatement.lean`; that is not
part of the statement.) -/
def DetectorFormula : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∃ ρ : ℝ → ℝ, (∀ E, 0 < ρ E) ∧
  (∀ ν : ℂ, ν ^ 2 = ((9 / 4 - M2 : ℝ) : ℂ) → ∀ E : ℝ, (ρ E : ℂ) = ((r / (4 * Real.pi ^ 3) * Real.exp (-(Real.pi * E)) : ℝ) : ℂ) *
    (Complex.Gamma (3 / 4 + ν / 2 + Complex.I * E / 2) * Complex.Gamma (3 / 4 - ν / 2 - Complex.I * E / 2) *
      (Complex.Gamma (3 / 4 + ν / 2 - Complex.I * E / 2) * Complex.Gamma (3 / 4 - ν / 2 + Complex.I * E / 2)))) ∧
  ∀ ε, 0 < ε → ε < 2 * Real.pi → ∀ E : ℝ, Integrable (fun s : ℝ => Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε))) ∧
    ∫ s : ℝ, Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε)) = ((Real.exp (ε * E) * ρ E : ℝ) : ℂ)

open Th in
/-- **The rate of the return to equilibrium, for every mass.**  Let `0 < δ < 3/2` and `δ ≤ 3/2 - Re √(9/4 - M²)`.  (So for `0 < M² < 9/4` the rate `δ = 3/2 - √(9/4 - M²)` itself is allowed.  In Lean `√` of a
negative number is `0`.)  For test functions `f`, `g`, `h` in the static patch of an observer there is a constant `C` such that for **all** times `s`, positive and negative, with `B = exp(iφ(g))` and
`B(s) = Γ(s) B Γ(-s)`:
* `|⟨φ(f) φ(g moved by s)⟩| ≤ C e^{-δ|s|}`;
* `|⟨x, B(s) y⟩ - ⟨x, y⟩⟨Ω, B Ω⟩| ≤ C e^{-δ|s|}` for the states `x = exp(iφ(f))Ω`, `y = exp(iφ(h))Ω`.

For `M² < 9/4` the rate cannot be improved, by `LateTail` for one particle and by `FieldTail` for the field.  What is not said: a rate for all vectors or all operators (`C` depends on `f`, `g`, `h`); the exact
decay for `M² ≥ 9/4`, for which see `CriticalTail` and `HeavyRate`. -/
def RelaxRate : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ → ∀ δ : ℝ, 0 < δ → δ < 3 / 2 → δ ≤ 3 / 2 - √(9 / 4 - M2) →
    (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-(δ * |s|))) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → ∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∀ h ∈ patch Λ, ∃ C : ℝ, ∀ s : ℝ,
        ‖(inner ℂ (Φ f (e 0)) (Γ (time Λ s) (Φ g (Γ (time Λ (-s)) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ ≤ C * Real.exp (-(δ * |s|))

/-- The constant `r Γ(Δ) Γ(3/2 - Δ)/(4 π^{5/2})` of the leading term at late times. -/
noncomputable def tailC (r Δ : ℝ) : ℝ := r * (Real.Gamma (3 / 2 - Δ) * Real.Gamma Δ / (4 * Real.pi ^ (5 / 2 : ℝ)))

open Th in
/-- **The leading term at late times.**  Let `0 < M² < 9/4` and `Δ = 3/2 - √(9/4 - M²)`, so that `Δ(3 - Δ) = M²` and `0 < Δ < 3/2`.  For test functions `f`, `g` in the static patch of an observer and `s → ∞`
`e^{Δs} ⟨φ(f) φ(g moved by s)⟩ → r Γ(Δ) Γ(3/2 - Δ)/(4 π^{5/2}) · e^{iπΔ} · ∫ f (X₄ - X₀)^(-Δ) · ∫ g (X₄ + X₀)^(-Δ)`,
with the coordinates of the observer and the invariant volume (`overlap`).  So the correlation function factorises at late times: `g` enters only through its overlap with one mode, which decays like `e^{-Δs}` in
the time of the observer.  The two overlaps are positive for test functions that are non-negative and do not vanish on de Sitter space.  Then the limit is not zero, and the rate of `RelaxRate` is optimal for one
particle.  What is not said: the next terms; `M² ≥ 9/4`, for which see `CriticalTail` and `HeavyTail`. -/
def LateTail : Prop := ∀ M2 r : ℝ, 0 < M2 → M2 < 9 / 4 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ → ∀ Δ : ℝ, Δ = 3 / 2 - √(9 / 4 - M2) →
    (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, Tendsto (fun s : ℝ => (Real.exp (Δ * s) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g))) atTop
      (𝓝 (((tailC r Δ * (overlap Λ Δ (-1) f * overlap Λ Δ 1 g) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * Δ : ℝ))))) ∧
    0 < tailC r Δ ∧ ∀ f ∈ patch Λ, (∀ X, Pt .dS X → 0 ≤ f.1 X) → (∃ X, Pt .dS X ∧ f.1 X ≠ 0) → 0 < overlap Λ Δ 1 f ∧ 0 < overlap Λ Δ (-1) f

open Th in
/-- **The commutator at late times.**  In the free field theory `exp(iφ(f)) B(s) = e^{-2i Im⟨φ(f) φ(g moved by s)⟩} B(s) exp(iφ(f))` with `B(s) = Γ(s) exp(iφ(g)) Γ(-s)`, so that `2 Im⟨φ(f) φ(g moved by s)⟩` is, up to the factor
`i`, the commutator of the fields.  For `0 < M² < 9/4`, with the notation of `LateTail`:
* `e^{Δs} Im⟨φ(f) φ(g moved by s)⟩ → r Γ(Δ) Γ(3/2 - Δ)/(4 π^{5/2}) · sin(πΔ) · ∫ f (X₄ - X₀)^(-Δ) · ∫ g (X₄ + X₀)^(-Δ)`.  For `M² = 2` the limit is `0`;
* **the tail inside the light cone**: if `M² ≠ 2`, and `f`, `g` are non-negative and do not vanish on de Sitter space, the commutator is not zero at any sufficiently late time.  A signal of the light field still
  arrives when the source is far inside the past light cone.

What is not said: that for `M² = 2` the commutator vanishes inside the light cone (it does, as the two-point function is a pole there). -/
def LateCommutator : Prop := ∀ M2 r : ℝ, 0 < M2 → M2 < 9 / 4 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ → ∀ Δ : ℝ, Δ = 3 / 2 - √(9 / 4 - M2) → ∀ f ∈ patch Λ, ∀ g ∈ patch Λ,
    Tendsto (fun s : ℝ => Real.exp (Δ * s) * (inner ℂ (w f) (U (time Λ s) (w g)) : ℂ).im) atTop (𝓝 (tailC r Δ * Real.sin (Real.pi * Δ) * (overlap Λ Δ (-1) f * overlap Λ Δ 1 g))) ∧
    (M2 = 2 → Real.sin (Real.pi * Δ) = 0) ∧
    (M2 ≠ 2 → (∀ X, Pt .dS X → 0 ≤ f.1 X) → (∃ X, Pt .dS X ∧ f.1 X ≠ 0) → (∀ X, Pt .dS X → 0 ≤ g.1 X) → (∃ X, Pt .dS X ∧ g.1 X ≠ 0) →
      ∀ᶠ s : ℝ in atTop, (inner ℂ (w f) (U (time Λ s) (w g)) : ℂ).im ≠ 0) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → ∀ (s : ℝ) (x : H), Φ f (Γ (time Λ s) (Φ g (Γ (time Λ (-s)) x))) =
        Complex.exp (-(Complex.I * (2 * (inner ℂ (w f) (U (time Λ s) (w g)) : ℂ).im : ℝ))) • Γ (time Λ s) (Φ g (Γ (time Λ (-s)) (Φ f x)))

open Th in
/-- **The rate for heavy fields.**  Let `M² > 9/4`.  With the notation of `RelaxRate`, for test functions in the static patch of an observer and for all times:
* `|⟨φ(f) φ(g moved by s)⟩| ≤ C e^{-3|s|/2}`;
* `|⟨x, B(s) y⟩ - ⟨x, y⟩⟨Ω, B Ω⟩| ≤ C e^{-3|s|/2}`.

The rate does not depend on the mass, and it cannot be improved, by `HeavyTail` for one particle and by `FieldTail` for the field.  What is not said: `C` depends on the test functions.  For `M² = 9/4` there is an
additional factor `|s|`, see `CriticalTail`. -/
def HeavyRate : Prop := ∀ M2 r : ℝ, 9 / 4 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ →
    (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-(3 / 2 * |s|))) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → ∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∀ h ∈ patch Λ, ∃ C : ℝ, ∀ s : ℝ,
        ‖(inner ℂ (Φ f (e 0)) (Γ (time Λ s) (Φ g (Γ (time Λ (-s)) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ ≤ C * Real.exp (-(3 / 2 * |s|))

/-- The constant `r Γ(ν) Γ(3/2 - ν)/(4 π^{5/2}) · e^{iπ(3/2 - ν)}` of a leading term for heavy fields. -/
noncomputable def ringC (r : ℝ) (ν : ℂ) : ℂ :=
  r * (Complex.Gamma ν * Complex.Gamma (3 / 2 - ν) / ((4 * Real.pi ^ (5 / 2 : ℝ) : ℝ) : ℂ)) * Complex.exp (Complex.I * (Real.pi * (3 / 2 - ν)))

open Th in
/-- **The ringing of a heavy field at late times.**  Let `M² > 9/4` and `μ = √(M² - 9/4)`.  For test functions `f`, `g` in the static patch of an observer put, for `ν = iμ` and `ν = -iμ`,
`A(ν) = r Γ(ν) Γ(3/2 - ν)/(4 π^{5/2}) · e^{iπ(3/2 - ν)} · ∫ f (X₄ - X₀)^(ν - 3/2) · ∫ g (X₄ + X₀)^(ν - 3/2)`,
with the coordinates of the observer and the invariant volume (`overlapC`).
* As `s → ∞`: `e^{3s/2} ⟨φ(f) φ(g moved by s)⟩ - (e^{iμs} A(iμ) + e^{-iμs} A(-iμ)) → 0`.  So the correlation function oscillates with the frequency `μ` and is damped with the rate `3/2`.
* If one of the two amplitudes `A(± iμ)` is not zero, `e^{3s/2} ⟨φ(f) φ(g moved by s)⟩` does not tend to zero.
* In every static patch there are `f`, `g` with both amplitudes different from zero.  So the rate `3/2` in `HeavyRate` is optimal for one particle.

What is not said: the next terms; that the amplitudes are different from zero for all positive test functions (a phase `(X₄ ± X₀)^{± iμ}` can cancel the integral). -/
def HeavyTail : Prop := ∀ M2 r : ℝ, 9 / 4 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ → ∀ μ : ℝ, μ = √(M2 - 9 / 4) →
    ∀ A : TestFn → TestFn → ℂ → ℂ, (∀ f g ν, A f g ν = ringC r ν * (overlapC Λ (3 / 2 - ν) (-1) f * overlapC Λ (3 / 2 - ν) 1 g)) →
    (∀ f ∈ patch Λ, ∀ g ∈ patch Λ,
      Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g)) -
        (Complex.exp (Complex.I * μ * s) * A f g (Complex.I * μ) + Complex.exp (-(Complex.I * μ) * s) * A f g (-(Complex.I * μ)))) atTop (𝓝 0) ∧
      (A f g (Complex.I * μ) ≠ 0 ∨ A f g (-(Complex.I * μ)) ≠ 0 → ¬ Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g))) atTop (𝓝 0))) ∧
    ∃ f ∈ patch Λ, ∃ g ∈ patch Λ, A f g (Complex.I * μ) ≠ 0 ∧ A f g (-(Complex.I * μ)) ≠ 0

open Th in
/-- **The critical mass `M² = 9/4`**, between the light fields, which decay without oscillation, and the heavy fields, which oscillate.  For test functions `f`, `g`, `h` in the static patch of an observer, with the
notation of `LateTail` and `RelaxRate`:
* `s⁻¹ e^{3s/2} ⟨φ(f) φ(g moved by s)⟩ → -i r/(4π²) · ∫ f (X₄ - X₀)^(-3/2) · ∫ g (X₄ + X₀)^(-3/2)` as `s → ∞`;
* the absolute value is `≤ C (1 + |s|) e^{-3|s|/2}` for all times `s`, and so is the deviation from equilibrium for `exp(iφ(g))` between the states of `exp(iφ(f))` and `exp(iφ(h))`;
* if `f`, `g` are non-negative and do not vanish on de Sitter space, the two overlaps are positive.  So the limit is not zero, the factor `s` is really there, and the commutator `2 Im⟨φ(f) φ(g moved by s)⟩` is negative
  at all late times.

What is not said: the next terms; `C` depends on the test functions.  The leading term for the field operators is in `FieldTail`. -/
def CriticalTail : Prop := ∀ r : ℝ, 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW (9 / 4) r) 0 (sphereM (9 / 4) r) k w U q → ∀ Λ, Isom .dS Λ →
    (∀ f ∈ patch Λ, ∀ g ∈ patch Λ,
      Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g))) atTop
        (𝓝 (((r / (4 * Real.pi ^ 2) * (overlap Λ (3 / 2) (-1) f * overlap Λ (3 / 2) 1 g) : ℝ) : ℂ) * -Complex.I)) ∧
      (∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * ((1 + |s|) * Real.exp (-(3 / 2 * |s|)))) ∧
      ((∀ X, Pt .dS X → 0 ≤ f.1 X) → (∃ X, Pt .dS X ∧ f.1 X ≠ 0) → (∀ X, Pt .dS X → 0 ≤ g.1 X) → (∃ X, Pt .dS X ∧ g.1 X ≠ 0) →
        0 < overlap Λ (3 / 2) (-1) f ∧ 0 < overlap Λ (3 / 2) 1 g ∧ ∀ᶠ s : ℝ in atTop, (inner ℂ (w f) (U (time Λ s) (w g)) : ℂ).im < 0)) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM (9 / 4) r) w U q e Γ Φ → ∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∀ h ∈ patch Λ, ∃ C : ℝ, ∀ s : ℝ,
        ‖(inner ℂ (Φ f (e 0)) (Γ (time Λ s) (Φ g (Γ (time Λ (-s)) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ ≤ C * ((1 + |s|) * Real.exp (-(3 / 2 * |s|)))

open Th in
/-- **The leading terms for the field operators.**  For every `M² > 0`, every realisation and every observer let `E = ⟨x, y⟩⟨Ω, B Ω⟩` be the value in equilibrium and `G(s) = ⟨x, B(s) y⟩`, for `B = exp(iφ(g))` and the states
`x = exp(iφ(f))Ω`, `y = exp(iφ(h))Ω` (`RelaxRate`).
* `E ≠ 0`, and for all test functions and all times `G(s) = E · exp(⟨φ(f) φ(g moved by s)⟩ - conj ⟨φ(h) φ(g moved by s)⟩)`.
* Let `f`, `g`, `h` be supported in the static patch and `s → ∞`.
  For `M² < 9/4`, with `Δ` and `tailC` of `LateTail`: `e^{Δs} (G(s) - E) → E tailC (e^{iπΔ} ∫ f (X₄ - X₀)^(-Δ) - e^{-iπΔ} ∫ h (X₄ - X₀)^(-Δ)) ∫ g (X₄ + X₀)^(-Δ)`.
  For `M² = 9/4`: `s⁻¹ e^{3s/2} (G(s) - E) → -i E r/(4π²) (∫ f (X₄ - X₀)^(-3/2) + ∫ h (X₄ - X₀)^(-3/2)) ∫ g (X₄ + X₀)^(-3/2)`.
  For `M² > 9/4`, with `μ` and `A` of `HeavyTail` and `R_f(s) = e^{iμs} A(f, g, iμ) + e^{-iμs} A(f, g, -iμ)`: `e^{3s/2} (G(s) - E) - E (R_f(s) - conj R_h(s)) → 0`.
* **The rates are optimal**: in every static patch there are `f`, `g` for which, with `h = 0`, so that `y = Ω` is the vacuum, the left hand side of the first two limits, and `e^{3s/2} (G(s) - E)` in the third case, do not
  tend to zero.

What is not said: the next terms; for which `f`, `g`, `h` the leading term vanishes; a leading term for other operators of the von Neumann algebra. -/
def FieldTail : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ →
    ∀ (E : TestFn → TestFn → TestFn → ℂ) (G : TestFn → TestFn → TestFn → ℝ → ℂ), (∀ f g h, E f g h = inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0))) →
      (∀ f g h s, G f g h s = inner ℂ (Φ f (e 0)) (Γ (time Λ s) (Φ g (Γ (time Λ (-s)) (Φ h (e 0)))))) →
    (∀ f g h, E f g h ≠ 0 ∧ ∀ s, G f g h s = E f g h * Complex.exp (inner ℂ (w f) (U (time Λ s) (w g)) - (starRingEnd ℂ) (inner ℂ (w h) (U (time Λ s) (w g))))) ∧
    (M2 < 9 / 4 → ∀ Δ : ℝ, Δ = 3 / 2 - √(9 / 4 - M2) →
      (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∀ h ∈ patch Λ, Tendsto (fun s : ℝ => (Real.exp (Δ * s) : ℂ) * (G f g h s - E f g h)) atTop (𝓝 (E f g h * (tailC r Δ *
        (Complex.exp (Complex.I * (Real.pi * Δ : ℝ)) * overlap Λ Δ (-1) f - Complex.exp (-(Complex.I * (Real.pi * Δ : ℝ))) * overlap Λ Δ (-1) h) * overlap Λ Δ 1 g)))) ∧
      ∃ f ∈ patch Λ, ∃ g ∈ patch Λ, ¬ Tendsto (fun s : ℝ => (Real.exp (Δ * s) : ℂ) * (G f g 0 s - E f g 0)) atTop (𝓝 0)) ∧
    (M2 = 9 / 4 →
      (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∀ h ∈ patch Λ, Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * (G f g h s - E f g h)) atTop (𝓝 (E f g h *
        (((r / (4 * Real.pi ^ 2) * ((overlap Λ (3 / 2) (-1) f + overlap Λ (3 / 2) (-1) h) * overlap Λ (3 / 2) 1 g) : ℝ) : ℂ) * -Complex.I)))) ∧
      ∃ f ∈ patch Λ, ∃ g ∈ patch Λ, ¬ Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * (G f g 0 s - E f g 0)) atTop (𝓝 0)) ∧
    (9 / 4 < M2 → ∀ μ : ℝ, μ = √(M2 - 9 / 4) → ∀ R : TestFn → TestFn → ℝ → ℂ,
      (∀ f g s, R f g s = Complex.exp (Complex.I * μ * s) * (ringC r (Complex.I * μ) * (overlapC Λ (3 / 2 - Complex.I * μ) (-1) f * overlapC Λ (3 / 2 - Complex.I * μ) 1 g)) +
        Complex.exp (-(Complex.I * μ) * s) * (ringC r (-(Complex.I * μ)) * (overlapC Λ (3 / 2 - -(Complex.I * μ)) (-1) f * overlapC Λ (3 / 2 - -(Complex.I * μ)) 1 g))) →
      (∀ f ∈ patch Λ, ∀ g ∈ patch Λ, ∀ h ∈ patch Λ, Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * (G f g h s - E f g h) - E f g h * (R f g s - (starRingEnd ℂ) (R h g s))) atTop (𝓝 0)) ∧
      ∃ f ∈ patch Λ, ∃ g ∈ patch Λ, ¬ Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * (G f g 0 s - E f g 0)) atTop (𝓝 0))

open Th in
/-- **The second law for an observer, for every mass.**  No unitary operation in the von Neumann algebra of the static patch lowers the mean energy of the vacuum (`Passive`).  For the operations `exp(iφ(f))`, `f`
supported in the static patch, the mean energy exists, so that it is a non-negative number.  What is not said: that the mean energy exists for the other unitary operators; for those for which it does not there is no
statement. -/
def SecondLaw : Prop := ∀ M2 r : ℝ, 0 < M2 → 0 < r → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
  (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q → ∀ Λ, Isom .dS Λ →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → Passive (vN (Φ '' patch Λ)) (fun s => Γ (time Λ s)) (e 0) ∧
        ∀ f ∈ patch Λ, Φ f ∈ vN (Φ '' patch Λ) ∧ Φ f ∈ unitary (H →L[ℂ] H) ∧
          ∃ E : ℝ, 0 ≤ E ∧ HasDerivAt (fun s : ℝ => inner ℂ (Φ f (e 0)) (Γ (time Λ s) (Φ f (e 0)))) (Complex.I * E) 0

open Th in
/-- **The real-time dynamics comes from the lattice.**  Suppose the lattice fields converge to the field on the sphere with the covariance of `sphereM M2 r` (`ToSphere`; by `LatticeToRealTime` there are such
states for every small bare coupling, every `M² ∈ (0, 2]` and the corresponding `r`).  In every realisation of the limit, with the vectors `v f` of `exp(iφ(f))` of `LatticeInner`:
* `v 0` is the vacuum, and the `v f` with `f` at positive Euclidean time span a dense subspace of `H`;
* let `f`, `g` be smooth functions on the sphere at positive Euclidean time, and let `g` stay there when it is moved by the angles `0 ≤ θ ≤ θ₀`.  Then there is one bounded continuous function on the strip
  `0 ≤ Im s ≤ θ₀`, holomorphic inside, whose value at `iθ` is the limit of the lattice expectations `⟨cos(φ(g moved by θ) - φ(f ∘ flip))⟩`, and whose value at real `s` is the correlation function
  `⟨v f, Γ(s) v g⟩` with the time evolution of the standard observer.

So the real time of the observer is the angle of rotation of the sphere, continued to imaginary values.  If `θ₀ > 0` the function is determined by its values at `iθ`, hence by the lattice.  By `ThermalAllMasses` the
vacuum of the same theory is thermal for this evolution.  What is not said: the lattice itself has no real time at positive spacing. -/
def LatticeDynamics : Prop := ∀ (M2 r : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), 0 < M2 → M2 ≤ 2 → 0 < r → ToSphere M2 r a σ →
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K),
    Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H) (v : C(S4, ℝ) → H),
    FreeTheory .dS (sphereM M2 r) w U q e Γ Φ → (∀ f, v f = (Real.exp (-((sphereM M2 r).cov f f) / 2) : ℂ) • e (Complex.I • q f)) →
    v 0 = e 0 ∧ Dense (Submodule.span ℂ (v '' {f | tsupport f ⊆ {p | 0 < (p : R5) 0}}) : Set H) ∧
    ∀ f g : C(S4, ℝ), Rg.bx_Smooth f → Rg.bx_Smooth g → tsupport f ⊆ {p | 0 < (p : R5) 0} → ∀ θ₀ : ℝ, 0 ≤ θ₀ → (∀ θ ∈ Set.Icc 0 θ₀, tsupport (turn (rotS θ) g) ⊆ {p | 0 < (p : R5) 0}) →
      ∃ 𝓕 : ℂ → ℂ, ContinuousOn 𝓕 (strip θ₀) ∧ DifferentiableOn ℂ 𝓕 (strip' θ₀) ∧ (∃ C : ℝ, ∀ z ∈ strip θ₀, ‖𝓕 z‖ ≤ C) ∧ (∀ s : ℝ, 𝓕 s = inner ℂ (v f) (Γ (time 1 s) (v g))) ∧
        ∀ θ ∈ Set.Icc 0 θ₀, Tendsto (fun n => ((∫ φ, Real.cos (a n ^ 3 * sphField (a n) (turn (rotS θ) g - turn flipS f) φ) ∂(σ n : Measure (Site → ℝ)) : ℝ) : ℂ)) atTop (𝓝 (𝓕 (Complex.I * θ)))

/-! ### The limit `M² → 0` -/

/-- **The two-point function of a light field.**  For all `b` outside of the cut `dSW M2 r b - 3r/(8π² M²) → r W0 b` as `M² → 0`, `M² > 0`.  So the two-point function diverges, but only by a constant.  The limit `W0` does not
solve the massless equation: `□ W0 = 3/(8π²)`, which is the inverse of the volume `8π²/3` of the sphere.

In `LatticeToRealTime` the number `r` does not depend on `M²`, so this is the limit `M² → 0` of the theories that come from the lattice models with one fixed bare coupling, taken after the limit of the lattice spacing.
What is not said: the limits in the other order; the size of the error term. -/
def LightField : Prop := (∀ (r : ℝ) (b : ℂ), ¬(b.im = 0 ∧ 1 ≤ b.re) → Tendsto (fun M2 : ℝ => dSW M2 r b - 3 * r / (8 * Real.pi ^ 2 * M2)) (𝓝[>] 0) (𝓝 (r * W0 b))) ∧
  ∃ W' W'' : ℂ → ℂ, ∀ b : ℂ, ¬(b.im = 0 ∧ 1 ≤ b.re) → HasDerivAt W0 (W' b) b ∧ HasDerivAt W' (W'' b) b ∧ (1 - b ^ 2) * W'' b - 4 * b * W' b = 3 / (8 * (Real.pi : ℂ) ^ 2)

/-- **The covariance of a light field on the sphere.**
* For all continuous `f`, `g`: `cov(f, g) - 3r/(8π² M²) ∫f ∫g → r ∬ f(p) g(p') W0(p·p')` as `M² → 0`.  So the covariance converges if `f` has mean zero; if `∫f ≠ 0` then `cov(f, f) → ∞`.
* The volume of the sphere is `8π²/3`, and `W0` is the Green function of `-Δ` on the functions with mean zero: `∫ W0(p·p') (-ΔF)(p) dp = F(p') - 3/(8π²) ∫F`.
* The form of `W0` is not negative on smooth functions with mean zero.

What is not said: a Gaussian field with the covariance `W0` is not constructed. -/
def LightFieldSphere : Prop := (∀ (r : ℝ) (f g : C(S4, ℝ)), Integrable (fun z : S4 × S4 => f z.1 * g z.2 * (W0 (inner ℝ (z.1 : R5) (z.2 : R5) : ℝ)).re) (area.prod area) ∧
    Tendsto (fun M2 : ℝ => (sphereM M2 r).cov f g - 3 * r / (8 * Real.pi ^ 2 * M2) * ((∫ p, f p ∂area) * ∫ p, g p ∂area)) (𝓝[>] 0)
      (𝓝 (r * ∫ z : S4 × S4, f z.1 * g z.2 * (W0 (inner ℝ (z.1 : R5) (z.2 : R5) : ℝ)).re ∂area.prod area))) ∧
  (∀ (r : ℝ) (f : C(S4, ℝ)), 0 < r → ∫ p, f p ∂area ≠ 0 → Tendsto (fun M2 : ℝ => (sphereM M2 r).cov f f) (𝓝[>] 0) atTop) ∧
  area.real (Set.univ : Set S4) = 8 * Real.pi ^ 2 / 3 ∧
  (∀ F : R5 → ℝ, ContDiff ℝ 2 F → ∀ q : S4, Integrable (fun p : S4 => (W0 (inner ℝ (p : R5) (q : R5) : ℝ)).re * -sphLap F p) area ∧
    ∫ p : S4, (W0 (inner ℝ (p : R5) (q : R5) : ℝ)).re * -sphLap F p ∂area = F q - 3 / (8 * Real.pi ^ 2) * ∫ p : S4, F p ∂area) ∧
  ∀ f : C(S4, ℝ), Rg.bx_Smooth f → ∫ p, f p ∂area = 0 → 0 ≤ ∫ z : S4 × S4, f z.1 * f z.2 * (W0 (inner ℝ (z.1 : R5) (z.2 : R5) : ℝ)).re ∂area.prod area

open Th in
/-- **The random walk of the massless field in real time.**  Let `V` be a point of the complex domain `Tube`, `k V` its vector `φ(V)Ω`, and `Λ` an observer with the time translations `U(s) = U (time Λ s)`.
* The expectation `‖k V‖²` is `3r/(8π² M²) + r Re W0(V·V̄) + o(1)` as `M² → 0`, and it diverges.
* The change `‖U(s) k V - k V‖²` of the field in the time `s` converges as `M² → 0`, for every `s`, to `spread r Λ V s`.  Both limits are uniform in the realisations.
* **The limit grows linearly**: `spread r Λ V s / s → r/(4π²)` as `s → ∞`, for every `V` and every observer.  This is the law of a random walk; for `r = 1` it is the known growth `H³ t/(4π²)` of the square of a massless field in the
  inflating universe with the Hubble constant `H = 1`.
* At a fixed `M² > 0` there is no such growth: `‖U(s) k V - k V‖² → 2 ‖k V‖²` as `s → ∞`.
* `W0` is positive up to constants: `∑ᵢⱼ c̄ᵢ cⱼ W0(Vⱼ·V̄ᵢ) ≥ 0` for all points `Vᵢ` of `Tube` and all `c` with `∑ᵢ cᵢ = 0`.

So the linear growth belongs to the limit; at each positive mass the change stays bounded.  For the passage from one to the other see `SlowRelaxation`.  What is not said: a theory at `M² = 0` is not constructed (the last part
is the positivity that is needed for a theory of the differences of the field); the same for the vectors `w f` of real test functions. -/
def MasslessWalk : Prop := (∀ r : ℝ, 0 < r → ∀ Λ, Isom .dS Λ → ∀ V, Tube .dS V →
    (∀ s ε : ℝ, 0 < ε → ∃ δ > 0, ∀ M2 : ℝ, 0 < M2 → M2 < δ → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
      (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q →
        |‖k V‖ ^ 2 - 3 * r / (8 * Real.pi ^ 2 * M2) - r * (W0 (formC .dS V (bar V))).re| < ε ∧ |‖U (time Λ s) (k V) - k V‖ ^ 2 - spread r Λ V s| < ε) ∧
    Tendsto (fun s : ℝ => spread r Λ V s / s) atTop (𝓝 (r / (4 * Real.pi ^ 2))) ∧
    ∀ M2 : ℝ, 0 < M2 → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
      (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q →
        Tendsto (fun s : ℝ => ‖U (time Λ s) (k V) - k V‖ ^ 2) atTop (𝓝 (2 * ‖k V‖ ^ 2))) ∧
  ∀ (n : ℕ) (V : Fin n → Fin 5 → ℂ) (c : Fin n → ℂ), (∀ i, Tube .dS (V i)) → ∑ i, c i = 0 → ∃ x : ℝ, 0 ≤ x ∧ ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * W0 (formC .dS (V j) (bar (V i))) = x

open Th in
/-- **The slow relaxation of a light field**: times of the order `1/M²`.  Let `V`, `Z` be points of `Tube`, `Λ` an observer and `τ ≥ 0`.  As `M² → 0`, uniformly in the realisations,
* `M² ⟨k V, U(τ/M²) k Z⟩ → 3r/(8π²) · e^{-τ/3}`;
* `M² ‖U(τ/M²) k V - k V‖² → 3r/(4π²) · (1 - e^{-τ/3})`.

So in the time `s` the correlations of a light field decay like `e^{-M² s/3}` from the value `3r/(8π² M²)`, and the points `V`, `Z` do not matter: this is the covariance of a stationary Ornstein–Uhlenbeck process, the known stochastic
picture of a light field in an inflating universe (for `H = 1`).  For small `τ` the second limit is `r τ/(4π²) + O(τ²)`, the random walk of `MasslessWalk`.  What is not said: higher correlation functions in this limit, which are
those of a Gaussian field; the same for the vectors `w f` of real test functions; an interaction. -/
def SlowRelaxation : Prop := ∀ r : ℝ, 0 < r → ∀ Λ, Isom .dS Λ → ∀ V Z, Tube .dS V → Tube .dS Z → ∀ τ : ℝ, 0 ≤ τ → ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ M2 : ℝ, 0 < M2 → M2 < δ →
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K),
    Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q →
      ‖(M2 : ℂ) * inner ℂ (k V) (U (time Λ (τ / M2)) (k Z)) - ((3 * r / (8 * Real.pi ^ 2) * Real.exp (-(τ / 3)) : ℝ) : ℂ)‖ < ε ∧
      |M2 * ‖U (time Λ (τ / M2)) (k V) - k V‖ ^ 2 - 3 * r / (4 * Real.pi ^ 2) * (1 - Real.exp (-(τ / 3)))| < ε

end RealTime.DsM
