import RealTime.GapStatement
import RealTime.ScaleStatement
import RealTime.AdsTStatement

/-!
# The quantum theory of the lattice model

The statements proved in `LatMain.lean`.  The lattice field theory with coupling `J` on `ℤ⁴` (Euclidean) has its own Hilbert space, Hamiltonian and unitary time evolution,
obtained from the transfer matrix `T`, the shift by one lattice step in time.  The operators are bounded throughout: fields enter as exponentials `exp(i φ(h))`, and
convergence of correlation functions means those of these exponentials.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

/-! ## The transfer matrix and its powers -/

section evo
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `E z = exp(-z h)` for `Re z ≥ 0`, where `h = -log T ≥ 0` is the energy per lattice step: a semigroup of contractions, holomorphic for `Re z > 0`, that is `T ^ n` at the
integers.  `E (i s) = exp(-i s h)` is the evolution in real time. -/
structure Evo (T : H →L[ℂ] H) (E : ℂ → H →L[ℂ] H) : Prop where
  pow : ∀ n : ℕ, E n = T ^ n
  add : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → E (z + w) = E z * E w
  contr : ∀ z : ℂ, 0 ≤ z.re → ∀ x, ‖E z x‖ ≤ ‖x‖
  adj : ∀ z : ℂ, 0 ≤ z.re → ∀ x y, inner ℂ (E z x) y = inner ℂ x (E (star z) y)
  holo : DifferentiableOn ℂ E {z | 0 < z.re}

/-- `Evo`, with the convention `E (i s) = 1` on the kernel of `T` (states of infinite energy, if there are any).  With it `T` determines `E` (`EvoUnique`). -/
structure EvoK (T : H →L[ℂ] H) (E : ℂ → H →L[ℂ] H) : Prop extends Evo T E where
  ker : ∀ (s : ℝ) (x : H), T x = 0 → E (Complex.I * s) x = x

end evo

/-! ## The Hilbert space of a lattice field -/

/-- The smeared field `∑ f_x φ_x`, for `f` with finite support. -/
noncomputable def pr (f : Site →₀ ℝ) (φ : Site → ℝ) : ℝ := f.sum fun x c => c * φ x

/-- The characteristic functional `∫ exp(i ∑ f_x φ_x) dμ`. -/
noncomputable def chr (μ : ProbabilityMeasure (Site → ℝ)) (f : Site →₀ ℝ) : ℂ := ∫ φ, Complex.exp ((pr f φ : ℂ) * Complex.I) ∂(μ : Measure (Site → ℝ))

/-- `f` moved by a permutation `e` of the sites. -/
abbrev mv (e : Site ≃ Site) (f : Site →₀ ℝ) : Site →₀ ℝ := Finsupp.equivMapDomain e f

/-- The reflection of time `x₀ ↦ -x₀`. -/
def th : Site ≃ Site := Function.Involutive.toPerm (fun x => Function.update x 0 (-x 0)) fun x => by
  ext i; by_cases h : i = 0 <;> simp [h]

/-- The translation by `b`. -/
def tr (b : Site) : Site ≃ Site := Equiv.addRight b

/-- One step in time. -/
def e0 : Site := Pi.single 0 1

/-- The site `y` at time `0`. -/
def now (y : Fin 3 → ℤ) : Site := Fin.cons 0 y

/-- Functions with finite support at the times `x₀ ≥ 0`. -/
abbrev Fut := {f : Site →₀ ℝ // ∀ x, f x ≠ 0 → 0 ≤ x 0}

/-- The zero function; `v nul` is the vacuum. -/
def nul : Fut := ⟨0, fun _ h => (h rfl).elim⟩

/-- A function of space as a function at time `0`. -/
noncomputable def atZero (h : (Fin 3 → ℤ) →₀ ℝ) : Site →₀ ℝ := h.mapDomain now

/-- **The quantum theory of the lattice field with law `μ`.**  `H` is its Hilbert space and `v f` the vector `exp(i ∑ f_x φ_x) Ω`, `f` at times `x₀ ≥ 0`:
* `ip`: the inner products are the expectations of the Euclidean theory, `⟨v f, v g⟩ = ∫ exp(i φ(g - θf)) dμ`, `θ` the reflection of time;  `dense`: these vectors span `H`;
* `T`: the transfer matrix, the shift by one lattice step in Euclidean time, `W h`: the operator `exp(i ∑_y h_y φ(0, y))` of the field at time zero;
* `evo`: `E (i s) = T ^ (i s) = exp(-i s h)` with `h = -log T` is the evolution by the real time `s`, in units of the lattice step; `cont`: it is strongly continuous.
The vacuum is `Ω = v nul`. -/
structure Theory (μ : ProbabilityMeasure (Site → ℝ)) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : Fut → H) (T : H →L[ℂ] H)
    (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H) : Prop where
  ip : ∀ f g : Fut, inner ℂ (v f) (v g) = chr μ (g.1 - mv th f.1)
  dense : DenseRange (Finsupp.linearCombination ℂ v)
  T_v : ∀ f g : Fut, g.1 = mv (tr e0) f.1 → T (v f) = v g
  W_v : ∀ (h : (Fin 3 → ℤ) →₀ ℝ) (f g : Fut), g.1 = atZero h + f.1 → W h (v f) = v g
  evo : EvoK T E
  cont : ∀ x, Continuous fun s : ℝ => E (Complex.I * s) x

/-! ## The field at a sharp time, on the lattice and in the continuum -/

open scoped CompactlySupported in
/-- Real continuous functions with compact support on space `ℝ³`. -/
abbrev Test3 := C_c(Fin 3 → ℝ, ℝ)

open Classical in
/-- `g` as a function with finite support (and `0` if its support is not finite). -/
noncomputable def fs {X : Type*} (g : X → ℝ) : X →₀ ℝ := if h : (Function.support g).Finite then Finsupp.ofSupportFinite g h else 0

/-- **The field at time zero, smeared with `h`**, on the lattice with spacing `a`, in units of `√z`: `∑_y a³ h(a y) χ(0, a y)/√z` with `χ = √J φ/a`.  These are the coefficients of `φ(0, y)`. -/
noncomputable def sharp (J z a : ℝ) (h : Test3) : (Fin 3 → ℤ) →₀ ℝ := fs fun y => √(J / z) * a ^ 2 * h fun i => a * y i

/-- **The one-particle vector of the field at time zero**: `ψ(p) = (2π)^(-3/2) ∫ h(x) e^{-i x·p} dx` in `L²(d³p/2|p|)`.  This is the vector `φ(h) Ω` of the free massless field with two-point function
`1/(4π²|x - y|²)` at equal times. -/
def IsSharp (h : Test3) (ψ : OnePart) : Prop := ψ =ᵐ[cone] fun p => (((√(2 * Real.pi))⁻¹ ^ 3 : ℝ) : ℂ) * ∫ x : Fin 3 → ℝ, (h x : ℂ) * Complex.exp (-Complex.I * ((∑ i, x i * p i : ℝ) : ℂ))

/-! ## The scales -/

/-- **A second condition on the scales**, besides the criterion `Slow`: `ζ(2^m a_n) ≤ C (3/2)^m ζ(a_n)` up to scales of order one.  It controls the two-point function at short distances, and with it the field at a
sharp time.  (For all scales `ζ(2k) ≤ 4 ζ(k)` is known.) -/
def Tame (ρ : Measure ℝ) (J : ℝ) (a : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, ∀ m : ℕ, 2 ^ m * a n ≤ 2 → Gap.zeta ρ J (2 ^ m * a n) ≤ C * (3 / 2) ^ m * Gap.zeta ρ J (a n)

/-! ## The lattice theory -/

/-- The word `exp(i φ(h₁)) E(z₁) exp(i φ(h₂)) E(z₂) ⋯` of fields at time zero and evolutions; `W h` stands for `exp(i φ(h))`. -/
def word {X K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (W : X → K →L[ℂ] K) (E : ℂ → K →L[ℂ] K) (l : List (ℂ × X)) : K →L[ℂ] K := (l.map fun p => W p.2 * E p.1).prod

/-- The Euclidean field that belongs to a word with the integer times `n₁, n₂, …`: `h₁` at the time `0`, `h₂` at the time `n₁`, `h₃` at the time `n₁ + n₂`, and so on. -/
noncomputable def euclid : List (ℕ × ((Fin 3 → ℤ) →₀ ℝ)) → (Site →₀ ℝ)
  | [] => 0
  | p :: l => atZero p.2 + mv (tr (Pi.single 0 (p.1 : ℤ))) (euclid l)

/-- The site `b` of space as a translation of `ℤ⁴`. -/
def spc (b : Fin 3 → ℤ) : Site := Fin.cons 0 b

/-- **Every lattice model has a quantum theory of its own.**  For every coupling `J ≥ 0` (also above the critical one) and every state `μ` of the infinite lattice that is obtained with free boundary conditions (`State`):
* there is a Hilbert space with the vectors `exp(i φ(f)) Ω`, a transfer matrix `T`, field operators and an evolution `E`, as described at `Theory`.

And for every such theory, whatever its realisation:
* `0 ≤ T ≤ 1`, `‖Ω‖ = 1`, `T Ω = Ω`, and the vacuum is invariant under the evolution;
* the evolution in real time is unitary, and the operators `exp(i φ(h))` are isometries;
* the evolution is determined by `T`: another family `E'` with the properties `EvoK` agrees with `E` for `Re z ≥ 0`;
* at imaginary integer times it gives back the Euclidean model: the vacuum expectation of `exp(i φ(h₁)) E(n₁) exp(i φ(h₂)) E(n₂) ⋯` is `∫ exp(i ∑ φ(h_j at time n₁ + ⋯ + n_{j-1})) dμ`;
* translations of space by lattice vectors act by unitary operators `P b` that commute with `T` and move the vectors `v f`.

`T` can have a kernel: for `J = 0` it is the projection onto `Ω`, and then `E (i s) = 1` by convention.  If `T x = 0` the energy of `x` is infinite; `E (i s) x = x` for such `x` is a convention.  That the kernel is zero for `J > 0`
is not proved.  Not stated either: that the vacuum is the only state invariant under `T`; above the critical coupling this is not expected for these states. -/
def LatticeTheory (ρ : Measure ℝ) : Prop := ∀ J : ℝ, 0 ≤ J → ∀ μ : ProbabilityMeasure (Site → ℝ), State ρ J μ →
  (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Fut → H) (T : H →L[ℂ] H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory μ v T W E) ∧
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : Fut → H) (T : H →L[ℂ] H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory μ v T W E →
    (0 ≤ T ∧ ‖T‖ ≤ 1 ∧ ‖v nul‖ = 1 ∧ T (v nul) = v nul ∧ ∀ z : ℂ, 0 ≤ z.re → E z (v nul) = v nul) ∧
    (∀ (s : ℝ) (x y : H), inner ℂ (E (Complex.I * s) x) (E (Complex.I * s) y) = inner ℂ x y) ∧
    (∀ h (x : H), ‖W h x‖ = ‖x‖) ∧
    (∀ E' : ℂ → H →L[ℂ] H, EvoK T E' → ∀ z : ℂ, 0 ≤ z.re → E' z = E z) ∧
    (∀ l : List (ℕ × ((Fin 3 → ℤ) →₀ ℝ)), inner ℂ (v nul) (word W E (l.map fun p => ((p.1 : ℂ), p.2)) (v nul)) = chr μ (euclid l)) ∧
    ∃ P : (Fin 3 → ℤ) → H →L[ℂ] H, (∀ b (f g : Fut), g.1 = mv (tr (spc b)) f.1 → P b (v f) = v g) ∧ (∀ b (x y : H), inner ℂ (P b x) (P b y) = inner ℂ x y) ∧ P 0 = 1 ∧ (∀ b c, P (b + c) = P b * P c) ∧
      ∀ b, P b * T = T * P b

/-! ## The limit -/

/-- The field `χ/√z`, smeared with a test function on `ℝ⁴`: `∑_x a⁴ f(a x) χ(a x)/√z` with `χ = √J φ/a`, as in `Gap.chi`.  These are the coefficients of `φ_x`. -/
noncomputable def smear (J z a : ℝ) (f : Test) : Site →₀ ℝ := fs fun x => √(J / z) * a ^ 3 * f fun i => a * x i

/-- `A` is the operator `exp(i φ(ψ))` of the free field on the Fock space with exponential vectors `e`: the Weyl operator of the one-particle vector `ψ`, as for `Φ h` in `FreeField`. -/
def IsWeyl {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (e : OnePart → G) (ψ : OnePart) (A : G →L[ℂ] G) : Prop :=
  ∀ φ, A (e φ) = Complex.exp (-(‖ψ‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • ψ) φ) • e (φ + Complex.I • ψ)

/-- The vector `exp(i φ(f)) Ω` of the free field with covariance `massless`, `1/(4π²|x - y|²)`, for a test function `f` at positive Euclidean times.  (`k` is normalised for `freeCov = massless/unit`.) -/
noncomputable def limVec {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (k : Test → OnePart) (e : OnePart → G) (f : Test) : G :=
  (Real.exp (-(Gap.massless f f) / 2) : ℂ) • e (Complex.I • k (√unit • f))

/-- The one-particle vector created by the word with real times `s_j`: `χ(s₁, h₁; l) = ψ(h₁) + e^{-i s₁ |p|} χ(l)`. -/
noncomputable def created (E₁ : ℂ → OnePart →L[ℂ] OnePart) (ψ : Test3 → OnePart) : List (ℝ × Test3) → OnePart
  | [] => 0
  | p :: l => ψ p.2 + E₁ (Complex.I * p.1) (created E₁ ψ l)

/-- Wick's theorem for exponentials: `∑_j ‖ψ_j‖²/2 + ∑_{i<j} ⟨ψ_i, e^{-i(s_i + ⋯ + s_{j-1})|p|} ψ_j⟩`, `ψ_j = ψ(h_j)`. -/
noncomputable def wick (E₁ : ℂ → OnePart →L[ℂ] OnePart) (ψ : Test3 → OnePart) : List (ℝ × Test3) → ℂ
  | [] => 0
  | p :: l => (‖ψ p.2‖ : ℂ) ^ 2 / 2 + inner ℂ (ψ p.2) (E₁ (Complex.I * p.1) (created E₁ ψ l)) + wick E₁ ψ l

/-- **The real-time correlation functions of the lattice models converge to those of the free massless field on Minkowski space.**  For the coupling `J` and the spacings `a_n → 0`, with `z_n = ζ(a_n)`:
for all states `μ_n`, all realisations of the lattice theories `H_n`, all realisations of the free massless field (`OneParticle`, `FreeField`), its time-zero one-particle vectors `ψ h` and Weyl operators `A h = exp(i φ(h))`,
* `⟨v_n f, exp(i φ_n(h₁)) E_n(z₁/a_n) exp(i φ_n(h₂)) E_n(z₂/a_n) ⋯ v_n g⟩ → ⟨exp(i φ(f))Ω, exp(i φ(h₁)) E(z₁) exp(i φ(h₂)) E(z₂) ⋯ exp(i φ(g))Ω⟩` for all complex times with `Re z_j ≥ 0`, in particular for **all real times** `z_j = i s_j`.
  Here `φ_n(h)` is the lattice field at the sharp time zero, smeared with `h` on space only, and the evolution by `z/a_n` lattice steps is the evolution by the physical time `z`;
* for `f = g = 0` and real times, that is for vacuum expectations of `exp(i φ_n(h₁)) e^{-i s₁ H_n} exp(i φ_n(h₂)) ⋯`, the limit is `exp(-wick)`, an explicit function of the one-particle vectors.

These are correlations of the bounded operators `exp(i φ(h))`, with `φ` divided by `√z_n`.  Not stated: convergence of correlations of `φ` itself (moments), rates, uniformity in the times. -/
def LatticeLimit (ρ : Measure ℝ) (J : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
  -- the lattice theories
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] (v : ∀ n, Fut → H n) (T : ∀ n, H n →L[ℂ] H n) (W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n)
    (E : ∀ n, ℂ → H n →L[ℂ] H n), (∀ n, Theory (μ n) (v n) (T n) (W n) (E n)) →
  -- the free massless field
  ∀ (k : Test → OnePart) (w : Schw → OnePart) (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (E₁ : ℂ → OnePart →L[ℂ] OnePart), OneParticle k w U E₁ →
  ∀ (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (e : OnePart → G) (EE : ℂ → G →L[ℂ] G) (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → G →L[ℂ] G) (Φ : Schw → G →L[ℂ] G),
    FreeField k w U e EE Γ Φ →
  ∀ (ψ : Test3 → OnePart) (A : Test3 → G →L[ℂ] G), (∀ h, IsSharp h (ψ h)) → (∀ h, IsWeyl e (ψ h) (A h)) →
  (∀ (f g : Test), PosTime f → PosTime g → ∀ (F F' : ℕ → Fut), (∀ n, (F n).1 = smear J (Gap.zeta ρ J (a n)) (a n) f) → (∀ n, (F' n).1 = smear J (Gap.zeta ρ J (a n)) (a n) g) →
    ∀ l : List (ℂ × Test3), (∀ p ∈ l, 0 ≤ p.1.re) →
      Tendsto (fun n => inner ℂ (v n (F n)) (word (fun h => W n (sharp J (Gap.zeta ρ J (a n)) (a n) h)) (fun z => E n (z / a n)) l (v n (F' n)))) atTop (𝓝 (inner ℂ (limVec k e f) (word A EE l (limVec k e g))))) ∧
  ∀ l : List (ℝ × Test3),
    Tendsto (fun n => inner ℂ (v n nul) (word (fun h => W n (sharp J (Gap.zeta ρ J (a n)) (a n) h)) (fun z => E n (z / a n)) (l.map fun p => (Complex.I * p.1, p.2)) (v n nul))) atTop (𝓝 (Complex.exp (-wick E₁ ψ l)))

/-- **The objects in `LatticeLimit` exist**: the free massless field, the one-particle vectors `ψ h` of the field at a sharp time, and the operators `exp(i φ(h))`. -/
def LimitExists : Prop := ∃ (k : Test → OnePart) (w : Schw → OnePart) (U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart) (E₁ : ℂ → OnePart →L[ℂ] OnePart), OneParticle k w U E₁ ∧
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G) (e : OnePart → G) (EE : ℂ → G →L[ℂ] G) (Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → G →L[ℂ] G)
    (Φ : Schw → G →L[ℂ] G), FreeField k w U e EE Γ Φ ∧ ∃ (ψ : Test3 → OnePart) (A : Test3 → G →L[ℂ] G), (∀ h, IsSharp h (ψ h)) ∧ ∀ h, IsWeyl e (ψ h) (A h)

/-- **Convergence at the critical coupling along most scales.**  There is a set `E` of density zero, which depends on the model only, such that the real-time correlation functions converge for every sequence `a_n → 0` whose scales
`⌊log₂(1/a_n)⌋` avoid `E`.  The states exist, so the statement is not empty. -/
def CritRealTime (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∀ J, Critical ρ J → (∃ μ, State ρ J μ) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) → LatticeLimit ρ J a

/-- **Convergence along every sequence of spacings at small fixed coupling.**  For `0 < l ≤ l₀` there is one critical `b` at the nearest-neighbour coupling `1`, and the real-time correlation functions converge for every `a_n → 0`.
Moreover `ζ(a) → r` with `0 < r ≤ 1`, so the factor by which the field is normalised tends to a constant, the field strength.  Nothing is said about `l > l₀`, for which `CritRealTime` applies. -/
def SmallRealTime : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧
  ∀ b, Critical (phiSpin l b) 1 → (∃ μ, State (phiSpin l b) 1 μ) ∧ (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r)) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → LatticeLimit (phiSpin l b) 1 a

/-! ## Anti-de Sitter space

A weaker statement for the models on the half-space `x₃ > 0`: matrix elements of the evolution between vectors of Euclidean fields, with one time and no field operators in between.  Here coordinate `0` is the Poincaré time of anti-de Sitter space.  The fields at the sites outside the half-space are zero. -/

/-- **The lattice evolution converges to the evolution in Poincaré time of the limit.**  `σ_n` are the states of the lattice models on the half-space, `L_n = 1/a_n` the scales.  Whenever the smeared Euclidean fields converge along a subsequence,
to the Gaussian field with covariance `C` (`FieldLim`), then for every realisation of the lattice theories of `σ_n` and every realisation of the theory in real time that belongs to `C` (`AdsT.Theory`):
`⟨v_n f, E_n(L_n z) v_n g⟩ → ⟨v f, E(z) v g⟩` for all `f, g` at positive Euclidean times and all `Re z ≥ 0`, in particular for real times `z = i s`.  Here `v_n f` is the vector `exp(i T_f) Ω` of the field `T_f = TA …` of anti-de Sitter space
smeared with `f` and normalised as in `AdsTime`, and `L_n z` lattice steps are the time `z`.

Not stated: convergence for fields at a sharp time and for words with several times; and the limit is not unique, because `C` may depend on the subsequence (`AdsTime`). -/
def AdsLatticeLimit (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] (v : ∀ n, Fut → H n) (T : ∀ n, H n →L[ℂ] H n) (W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n)
    (E : ∀ n, ℂ → H n →L[ℂ] H n), (∀ n, Theory (σ n) (v n) (T n) (W n) (E n)) →
  ∀ (ns : ℕ → ℕ) (C : AdsT.HTest → AdsT.HTest → ℝ), StrictMono ns → AdsT.FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C →
  ∀ (G K : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (w : AdsT.HTest → G) (EE : ℂ → G →L[ℂ] G) (P : (Fin 3 → ℝ) → G →L[ℂ] G)
    (k : AdsT.HTest → K) (E₁ : ℂ → K →L[ℂ] K) (P₁ : (Fin 3 → ℝ) → K →L[ℂ] K), AdsT.Theory C w EE P k E₁ P₁ →
  ∀ f g : AdsT.HTest, AdsT.PosT f → AdsT.PosT g → ∀ F F' : ℕ → Fut, (∀ n φ, pr (F n).1 φ = TA (Sig (μ n) (L n)) (L n) f.1 φ) → (∀ n φ, pr (F' n).1 φ = TA (Sig (μ n) (L n)) (L n) g.1 φ) →
    ∀ z : ℂ, 0 ≤ z.re → Tendsto (fun i => inner ℂ (v (ns i) (F (ns i))) (E (ns i) (L (ns i) * z) (v (ns i) (F' (ns i))))) atTop (𝓝 (inner ℂ (w f) (EE z (w g))))

/-- The smeared fields of anti-de Sitter space at positive times are fields of the lattice theory. -/
def AdsFields (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop := ∀ f : AdsT.HTest, AdsT.PosT f → ∃ F : ℕ → Fut, ∀ n φ, pr (F n).1 φ = TA (Sig (μ n) (L n)) (L n) f.1 φ

/-- **Lattice dynamics in anti-de Sitter space**, for all couplings at most critical and all bare masses `M²_n ≥ -2`, which may change with the scale: every lattice model on the half-space has its own quantum theory with a transfer matrix in
Poincaré time, and its real-time evolution converges along every subsequence along which the Euclidean fields converge.  By `AdsTime` such subsequences exist, and every limit `C` has a theory in real time.

If the couplings stay below some `J' < J_c` the limit is white noise, its Hilbert space contains only the vacuum (`AdsBelow`), and the convergence of the evolution has no content.  By `AdsParticle` there are particles at the critical
coupling on most scales, for bounded bare masses.  `C` is not shown here to have the symmetries of anti-de Sitter space. -/
def AdsLatticeTime (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ →
  (∀ n, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Fut → H) (T : H →L[ℂ] H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory (σ n) v T W E) ∧
  AdsFields L μ ∧ AdsLatticeLimit L μ σ

/-- The same for `φ⁴` models with parameters `l_n`, `b_n` that change with the scale. -/
def AdsLatticeTimeSeq (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J M2 L μ σ, SeqB K l b J M2 L μ σ →
  (∀ n, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Fut → H) (T : H →L[ℂ] H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory (σ n) v T W E) ∧
  AdsFields L μ ∧ AdsLatticeLimit L μ σ

end RealTime.Lat
