import DSTriviality.Statement
import DSTriviality.StatementRight
import DSTriviality.StatementSphere3
import FixedCoupling.StatementSphereLaw
import DSTriviality.StatementAdS3
import DSTriviality.StatementCritSeq
import DSTriviality.StatementPoint

/-!
# Statements: the critical two-point function at all scales, the lowest mode on the sphere, the reflection inequality, and the correlation length

The models are the nearest-neighbour models on `ℤ⁴` of `Statement.lean`, with a fixed single-spin measure `ρ`: Ising spins (`isingSpin`), or `φ⁴` spins (`phiSpin l b` with `l > 0` and any real `b`).
`J` is the critical coupling, unless said otherwise.  The proofs are in `GapMain.lean`.

* `Transform ρ`: the Fourier transform `Ĝ` of the critical two-point function, as the limit from smaller couplings, exists; it is continuous away from `0`, integrable, and its Fourier coefficients are the
  critical two-point function.  The function `ζ(k) = 4 sin²(k/2) J Ĝ(k, 0, 0, 0)` is positive, bounded, non-decreasing, with `ζ(2k) ≤ 4 ζ(k)`.
* `AllScales ρ` (Proposition `prop:rot` of the paper): every sequence `a → 0` has a subsequence along which `a² J Ĝ(a p)/ζ(a)` converges for all `p ≠ 0` to a continuous function of the Euclidean length `|p|` only.
  This function is a superposition of `1/(1 - v + v r²)`, `0 ≤ v ≤ 1`: for `v > 0` these are free propagators with masses `m² = (1 - v)/v`, and for `v = 0` a constant, that is a contact term `δ(x - y)` in position space.
* `RotAsym ρ`, `RotLaws ρ`, `RotLimits ρ`: the same in position space, for all sequences of couplings `0 < J_n ≤ J_c` and all sequences of scales.  The laws of a smeared field and of the rotated smeared field have the same
  limits; so every scaling limit is invariant under all rotations and reflections of `ℝ⁴`, not only those of the lattice, and along subsequences the limit has a quantum theory in real time.
  (As in `RealTimeLimits` of `Statement.lean`, this theory may be trivial: its Hilbert space may contain only the vacuum, see below.)
* `CritA ρ` (Theorem `thm:crit`(a), (c)): if `ζ(k a_n)/ζ(a_n) → 1` for all `k > 0`, then the critical two-point function in physical units, divided by `ζ(a_n)`, converges to `1/(4π²|x|²)`, in momentum space, at points of position space, and
  as a distribution, and the smeared fields in units of `ζ(a_n)^(1/2)` converge in law to the massless free field.
* `CritScales ρ` (Theorem `thm:crit`(b)): the criterion holds at most scales, and at all scales if `ζ` has a positive limit at `0`.
* `Comparable ρ c C`: `ζ(a)` is comparable to the sum `s` of the two-point function over the box of size one in physical units, and to the unit `unitS` of the sphere.
* `SphereCrit ρ K` (Theorem `thm:dSconf`): under the same criterion, with bare masses `M² = 2 - t_n` such that `t_n ζ(a_n) → 0`, the averages on the sphere in units of `ζ(a_n)^(1/2)` converge in law to the free field with `M² = 2`.
* `LowUnique`, `LightOne` (Theorem `thm:light`): the infinite lattice has at most one lowest mode, for all `l, J, a > 0`; along the sequences of Theorem `thm:light` it has exactly one for all large `n`, and the theorem holds with *the* lowest mode, for all test functions of class `C³`.
  (That every smooth function on the sphere is of the form `-Δ F + c` is `InvFacts` in `FixedCoupling/StatementSphereLaw.lean`.)
* `ReflPhi`, `ReflIsing` (Theorem `thm:refl`): the inequality `⟨φ_x φ_y⟩_V ≤ ⟨φ_x φ_y⟩_U + ⟨φ_x φ_{θy}⟩_V` on every finite set `V` with a reflection `θ`, for `φ⁴` spins whose parameters may depend on the site, and for Ising spins.
  `ReflMix` contains both, and systems with `φ⁴` spins at some sites and Ising spins at the others.
  The couplings are ferromagnetic, invariant under `θ`, and there is no bond between `U` and `θU`.
* `ReflHalf` (the inequality `G₀(x-y) - G₀(x-θy) ≤ G(x,y) ≤ G₀(x-y)`): for the infinite half-space lattice `x₃ > 0` with free boundary conditions, at every coupling `J ≥ 0` and for all pairs of sites.
* `ReflCont`: the same for the continuum limits, at any couplings `0 < J_n ≤ J_c` and along all scales.  Every sequence has a subsequence along which the model on the whole lattice converges to a Gaussian field on `ℝ⁴`
  with a covariance `C` that is invariant under all rotations and translations, and then every limit of the model on the half-space satisfies `C(f,h) - C(f,θh) ≤ ⟨φ(f) φ(h)⟩ ≤ C(f,h)` for test functions `f, h ≥ 0` inside the half-space,
  and `|⟨φ(f) φ(h)⟩ - C(f,h)| ≤ C(|f|, θ|h|)` for all test functions inside the half-space, of any sign.
* `ReflCrit`: the covariance bounds of Theorem `thm:conf`(c) in units of `ζ(a)`: at the critical coupling and under the criterion `Slow`, `C` is the massless covariance.  Only covariances are treated there; that the limits are Gaussian is part of `ConfCrit`.
* `ConfCrit` (Theorem `thm:conf`, all of it, in units of `ζ(a)^(1/2)` and for real spacings `a`): under the criterion `Slow`, (a) the critical model on the whole lattice, seen in the half-space, converges to the Gaussian field with covariance
  `½(G₁ + G₂)`; (b) its even and odd parts converge jointly to independent free fields with `Δ = 1` and `Δ = 2`; (c) for the model on the half-space with zero field at the boundary and `M² = -2`, limits in law exist along subsequences,
  every limit is a centred Gaussian vector, and its covariance lies between those of `G₂` and `½(G₁ + G₂)` for test functions `≥ 0`, with the corresponding bound for test functions of any sign.
* `ZetaBounds`: `c/(1 + log(1/a)) ≤ ζ(a) ≤ C` for `0 < a ≤ 1`, with constants that are the same for all models.  So `ζ` may tend to zero, but not faster than `1/log(1/a)`.
* `CritLaws`: Proposition `prop:rot` in momentum space, and Theorems `thm:crit`(a), (c) and `thm:dSconf` in units of `ζ(a)`, for `φ⁴` models whose parameters `l_n, b_n` change with the spacing in any way; and for `thm:crit`(b) the following.  The criterion holds outside
  exceptional scales, and the exceptional scales of a model are at most `C (1 + log N)³` below `N`,
  with one `C` for all models.
* `CorrLen`: the correlation length.  The two-point function decays exponentially along the axes, `invLen ρ J` is the exact rate, and `⟨φ_0 φ_x⟩ ≤ ⟨φ_0²⟩ exp(-invLen ρ J |x_i|)`.  The rate is positive for `J < J_c`, zero at `J_c`,
  continuous and non-increasing in `J`, and takes all values in `(0, ∞)`.  Exponential decay holds if and only if `J < J_c`: the critical coupling, which is defined by the susceptibility in `Statement.lean`, is the one defined by the correlation length.
* `GapLimits`, `MassiveLimits`: if the correlation length is at most `L_n/M` asymptotically, the scaling limits have a mass gap of at least `M` in real time; and for every `M > 0` there are couplings `J_n < J_c`, `J_n → J_c`, with correlation length
  exactly `L_n/M`, at any fixed bare parameters.  So the mass can be kept positive in the limit, but the limit is a free field all the same.

**What is not said.**  Nothing is said about a rate.  That `ζ` has a positive limit at `0` is not claimed; nor that the profile of `AllScales` is `1/r²` at all scales.  Different subsequences may have different profiles.
`RotAsym`, `RotLaws` and `RotLimits` do not say that the limit is the massless free field.  `RotLimits` does not identify the theory in real time, and does not exclude that its Hilbert space contains only the vacuum: for white noise, which has an invariant covariance, this is so.
That the measure `ν` of `AllScales` has no mass at `v = 0` (no white noise in the limit) is not claimed either, except under the criterion `Slow`, where the limit is the massless free field.
`LowUnique` does not say that a lowest mode exists; that is part of `LightOne`, along the sequences considered there.  It says nothing about eigenfunctions that change sign.
For the reflection inequality and in `ConfCrit` (c): nothing is said about which of the covariances between the two bounds occurs.
In `CorrLen`: `invLen` is not said to be strictly decreasing in `J`, and its behaviour near `J_c` (the exponent `1/2` with a logarithm) is not proved.
In `GapLimits` and `MassiveLimits`: the gap of the limit may be larger than `M`; it is not excluded that the limit is white noise, for which the Hilbert space contains only the vacuum and `MassGap C M` holds for every `M`.
The limit is not said to be the free field with mass `M`.
In `CritLaws` the exceptional set depends on the model; for a given sequence of models and spacings it is possible that all scales are exceptional, and then only the bounds for `ζ` and `SeqAllScales` apply.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal CompactlySupported

namespace RealTime.Gap

open FlatTriviality

/-! ### The transform -/

/-- The two-point function `⟨φ_0 φ_x⟩` in infinite volume: the limit of the averages in the boxes `cube n`.  (That the limit exists is part of `Transform`.) -/
noncomputable def twoPt (ρ : Measure ℝ) (J : ℝ) (x : Site) : ℝ := limUnder atTop fun n => gibbs ρ J (cube n) fun φ => φ 0 * φ x

/-- The Fourier transform of an even summable function on `ℤ⁴`. -/
noncomputable def transf (g : Site → ℝ) (p : Fin 4 → ℝ) : ℝ := ∑' x : Site, g x * Real.cos (∑ i, p i * x i)

/-- `Ĝ(p)` at the coupling `J`: the limit of the transforms at the couplings `J' < J`.  (That it exists for the critical `J` is part of `Transform`.) -/
noncomputable def critHat (ρ : Measure ℝ) (J : ℝ) (p : Fin 4 → ℝ) : ℝ := limUnder (𝓝[<] J) fun J' => transf (twoPt ρ J') p

/-- `ζ(k) = 4 sin²(k/2) J Ĝ(k, 0, 0, 0)`. -/
noncomputable def zeta (ρ : Measure ℝ) (J k : ℝ) : ℝ := 4 * Real.sin (k / 2) ^ 2 * (J * critHat ρ J ![k, 0, 0, 0])

/-- **The transform of the critical two-point function.** -/
def Transform (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∀ J, Critical ρ J →
  -- the two-point functions exist, and are summable below the critical coupling
  (∀ J', 0 ≤ J' → TwoPoint ρ J' (twoPt ρ J')) ∧ (∀ J', 0 ≤ J' → J' < J → Summable (twoPt ρ J')) ∧
  -- the limit from smaller couplings
  (∀ p : Fin 4 → ℝ, p ≠ 0 → (∀ i, |p i| < Real.pi) → Tendsto (fun J' => transf (twoPt ρ J') p) (𝓝[<] J) (𝓝 (critHat ρ J p))) ∧
  ContinuousOn (critHat ρ J) {p | p ≠ 0 ∧ ∀ i, |p i| < Real.pi} ∧
  -- there is no mass at `p = 0`
  IntegrableOn (critHat ρ J) (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) ∧
  (∀ x : Site, ∫ p in Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi, critHat ρ J p * Real.cos (∑ i, p i * x i) = (2 * Real.pi) ^ 4 * twoPt ρ J x) ∧
  -- the function `ζ`
  (∀ k, 0 < k → k < Real.pi → 0 < zeta ρ J k) ∧ (∃ C, ∀ k, 0 < k → k < Real.pi → zeta ρ J k ≤ C) ∧
  (∀ k k', 0 < k → k ≤ k' → k' < Real.pi → zeta ρ J k ≤ zeta ρ J k') ∧ ∀ k, 0 < k → 2 * k < Real.pi → zeta ρ J (2 * k) ≤ 4 * zeta ρ J k

/-- **All scales.** -/
def AllScales (ρ : Measure ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℝ → ℝ, ContinuousOn κ (Set.Ioi 0) ∧ κ 1 = 1 ∧
    (∃ ν : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure ν ∧ ∀ r : ℝ, 0 < r → κ r = ∫ v, 1 / (1 - (v : ℝ) + v * r ^ 2) ∂ν) ∧
    ∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a (φ n) ^ 2 * (J * critHat ρ J fun i => a (φ n) * p i) / zeta ρ J (a (φ n))) atTop (𝓝 (κ √(∑ i, p i ^ 2)))

/-! ### Rotations in position space -/

/-- **Asymptotic rotation invariance**: for couplings `0 < J_n ≤ J_c`, scales `L_n → ∞`, a test function `f` and an orthogonal matrix `O` the characteristic functions of the smeared fields `T_f` and `T_{f ∘ O}` have the same limits. -/
def RotAsym (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (f : Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1),
  Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) (f.comp (rot O h)) φ) ∂(μ n : Measure (Site → ℝ)) -
    ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 0)

/-- **Scaling limits are invariant under rotations**: if the vector `(T_{f_1}, …, T_{f_k})` converges in law to `ν` and the vector of the rotated functions to `ν'`, then `ν = ν'`. -/
def RotLaws (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (k : ℕ) (f : Fin k → Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) (ν ν' : ProbabilityMeasure (Fin k → ℝ)),
  (∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) →
  (∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) ((f i).comp (rot O h)) φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν' : Measure (Fin k → ℝ))))) →
  ν = ν'

/-- **Rotation-invariant scaling limits in real time**: the statement `RealTimeLimits`, with a covariance that is invariant under all orthogonal matrices.  The limit field is not zero, but as in `RealTimeLimits` it is not excluded
that it is white noise, for which the Hilbert space of `RealTime C` contains only the vacuum. -/
def RotLimits (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)), ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ EuclidCov C ∧
    (∀ O h f g, C (f.comp (rot O h)) (g.comp (rot O h)) = C f g) ∧
    (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) ∧
    (∀ f : Test, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) → 1 ≤ C f f) ∧ RealTime C

/-! ### The criterion -/

/-- **The criterion**: `ζ(k a_n)/ζ(a_n) → 1` for all `k > 0`. -/
def Slow (ρ : Measure ℝ) (J : ℝ) (a : ℕ → ℝ) : Prop := ∀ k : ℝ, 0 < k → Tendsto (fun n => zeta ρ J (k * a n) / zeta ρ J (a n)) atTop (𝓝 1)

/-- The covariance of the massless free field, `∬ f(x) g(y)/(4π²|x - y|²) dx dy`. -/
noncomputable def massless (f g : Test) : ℝ := ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * g z.2 * (1 / (4 * Real.pi ^ 2 * ∑ i, (z.1 i - z.2 i) ^ 2))

/-- The smeared field in physical units: `∑ a⁴ f(a x) χ(a x)` with `χ(a x) = √J φ_x/a`. -/
noncomputable def chi (J a : ℝ) (f : Test) (φ : Site → ℝ) : ℝ := √J * a ^ 3 * ∑' x : Site, f (fun i => a * x i) * φ x

/-- **The limit under the criterion.** -/
def CritA (ρ : Measure ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Slow ρ J a →
  -- momentum space
  (∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a n ^ 2 * (J * critHat ρ J fun i => a n * p i) / zeta ρ J (a n)) atTop (𝓝 (1 / ∑ i, p i ^ 2))) ∧
  -- position space, at points; since the sites `x n` are arbitrary, the convergence is uniform on compact sets without the origin
  (∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => a n * x n j) atTop (𝓝 (u j))) →
    Tendsto (fun n => (zeta ρ J (a n))⁻¹ * (J * twoPt ρ J (x n) / a n ^ 2)) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2)))) ∧
  -- position space, as a distribution
  (∀ f g : Test, Tendsto (fun n => (zeta ρ J (a n))⁻¹ * (a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * g (fun i => a n * y i) * (J * twoPt ρ J (x - y) / a n ^ 2))) atTop (𝓝 (massless f g))) ∧
  -- the smeared fields converge in law to the massless free field
  ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) → ∀ f : Test,
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (chi J (a n) f φ / √(zeta ρ J (a n)) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(massless f f) / 2)))

/-- **The criterion holds at most scales**, and at all scales if `ζ` has a positive limit. -/
def CritScales (ρ : Measure ℝ) : Prop := ∀ J, Critical ρ J →
  (∃ E : Set ℕ, DensityZero E ∧ ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) → Slow ρ J a) ∧
  ∀ z : ℝ, 0 < z → Tendsto (zeta ρ J) (𝓝[>] 0) (𝓝 z) → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Slow ρ J a

/-- **The constant `ζ(a)` is comparable to `s = ∫_{|v| ≤ 1} J G₀(v/a)/a² dv`**, here a sum over a cube, **and to the unit of the sphere.** -/
def Comparable (ρ : Measure ℝ) (c C : ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℝ, 0 < a → a ≤ 1 →
  (c * zeta ρ J a ≤ a ^ 4 * ∑ x ∈ cube ⌊1 / a⌋₊, J * twoPt ρ J x / a ^ 2 ∧ a ^ 4 * ∑ x ∈ cube ⌊1 / a⌋₊, J * twoPt ρ J x / a ^ 2 ≤ C * zeta ρ J a) ∧
  ∀ μ : ProbabilityMeasure (Site → ℝ), State ρ J μ → c * zeta ρ J a ≤ unitS J a μ ∧ unitS J a μ ≤ C * zeta ρ J a

/-- **The limit on the sphere under the criterion**, with bare masses `M² = 2 - t_n`, `t_n ζ(a_n) → 0`: the averages `∑ a⁴ Ω³ h χ` in units of `ζ(a_n)^(1/2)`
converge in law to those of the free field with covariance `∬ h h/(4π²|p - q|²)`, the kernel of `(-Δ + 2)⁻¹`. -/
def SphereCrit (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Slow ρ J a →
  ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Tendsto (fun n => t n * zeta ρ J (a n)) atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, StateK ρ (K J (a n) (2 - t n)) (σ n)) →
    ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (√J * a n ^ 3 * sphField (a n) h φ / √(zeta ρ J (a n)) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(∫ z : S4 × S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area) / 2)))

/-! ### The lowest mode -/

/-- **The infinite lattice has at most one lowest mode**, with one eigenvalue: for every `φ⁴` model on `a ℤ⁴` in stereographic coordinates, at any coupling `J > 0`.  Existence is not claimed here: the statement is empty for parameters for which
there is no lowest mode, for instance if the two-point function in infinite volume, which is part of `IsLowInf`, does not exist.  Existence for the models of Theorem `thm:light` is part of `LightOne`. -/
def LowUnique : Prop := ∀ l b J a : ℝ, 0 < l → 0 < J → 0 < a → ∀ (u w : Site → ℝ) (τ σ : ℝ), IsLowInf l b J a u τ → IsLowInf l b J a w σ → u = w ∧ τ = σ

/-- **Theorem `thm:light` with the lowest mode**: as `LightAll`, but the conclusions hold for the lowest modes `u_n`, whatever they are; the cubes, the masses and the numbers `c_n` do not depend on a choice. -/
def LightOne : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (M2 : ℝ → ℕ → ℝ) (c : ℕ → ℝ),
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ κ, Tendsto (M2 κ) atTop (𝓝 0)) ∧ Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧
    -- for all large `n` there is exactly one lowest mode
    (∀ᶠ n in atTop, ∃! p : (Site → ℝ) × ℝ, IsLowInf (l n) (b n) (J n) (a n) p.1 p.2) ∧
    ∀ (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) →
      Tendsto τ atTop (𝓝 (1 / 2)) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
      (∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε) ∧
      ∀ κ : ℝ, (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 κ n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ LawAll l b J a N u (M2 κ) κ ∧ LawVec l b J a N u (M2 κ) κ ∧
        LawAll l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ ∧ LawVec l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ

/-- The average of `F` on the finite set `V`, with the single-spin measures `ρ x` and the weight `exp(½ ∑ K(x,y) φ_x φ_y)`.  (The diagonal of `K` gives terms `½ K(x,x) φ_x²`.) -/
noncomputable def finAv {V : Type} [Fintype V] (ρ : V → Measure ℝ) (K : V → V → ℝ) (F : (V → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, F φ * Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) ∂Measure.pi ρ) / ∫ φ : V → ℝ, Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) ∂Measure.pi ρ

/-- `V = U ∪ P ∪ θU` with an involution `θ` that fixes the sites of `P`, and couplings `K` that are ferromagnetic and invariant under `θ`, with no bond between `U` and `θU`. -/
structure Mirror {V : Type} [DecidableEq V] (θ : V → V) (U P : Finset V) (K : V → V → ℝ) : Prop where
  inv : ∀ x, θ (θ x) = x
  fix : ∀ x ∈ P, θ x = x
  cover : ∀ x, x ∈ U ∨ x ∈ P ∨ θ x ∈ U
  disj : ∀ x ∈ U, θ x ∉ U ∧ x ∉ P
  symm : ∀ x y, K x y = K y x
  ferro : ∀ x y, x ≠ y → 0 ≤ K x y
  refl : ∀ x y, K (θ x) (θ y) = K x y
  noBond : ∀ x ∈ U, ∀ y ∈ U, K x (θ y) = 0

/-- **The reflection inequality for the single-spin measures `ρ x`**, at the sites `x, y` of `U`; on `U` the boundary conditions are free. -/
def ReflAt {V : Type} [Fintype V] [DecidableEq V] (θ : V → V) (U : Finset V) (K : V → V → ℝ) (ρ : V → Measure ℝ) : Prop := ∀ x y : U,
  finAv ρ K (fun φ => φ x * φ y) ≤ finAv (fun u : U => ρ u) (fun u v : U => K u v) (fun φ => φ x * φ y) + finAv ρ K (fun φ => φ x * φ (θ y))

/-- **Theorem `thm:refl` for `φ⁴` spins on finite sets**; the parameters `l x > 0`, `b x` of the single-spin measures may depend on the site, if they are invariant under the reflection. -/
def ReflPhi : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (θ : V → V) (U P : Finset V) (K : V → V → ℝ), Mirror θ U P K →
  ∀ l b : V → ℝ, (∀ x, 0 < l x) → (∀ x, l (θ x) = l x) → (∀ x, b (θ x) = b x) → ReflAt θ U K fun x => phiSpin (l x) (b x)

/-- **Theorem `thm:refl` for Ising spins on finite sets.** -/
def ReflIsing : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (θ : V → V) (U P : Finset V) (K : V → V → ℝ), Mirror θ U P K → ReflAt θ U K fun _ => isingSpin

/-- **Theorem `thm:refl` for mixed systems**: at each site there is an Ising spin or a `φ⁴` spin, with any parameters `l > 0` and `b`, and sites that are images of each other have the same single-spin measure. -/
def ReflMix : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (θ : V → V) (U P : Finset V) (K : V → V → ℝ), Mirror θ U P K →
  ∀ ρ : V → Measure ℝ, (∀ x, ρ x = isingSpin ∨ ∃ l b : ℝ, 0 < l ∧ ρ x = phiSpin l b) → (∀ x, ρ (θ x) = ρ x) → ReflAt θ U K ρ

/-! ### The half-space -/

/-- **The reflection inequality on the infinite half-space lattice**, for the single-spin measure `ρ`, every coupling `J ≥ 0`, all states `μ` on `ℤ⁴` and `σ` on the half-space `x₃ > 0` (with the couplings `K J (-2)`, which for
`K = phiK`, `isingK` are `J` between neighbours and zero otherwise), and all sites `x, y` of the half-space. -/
def ReflHalf (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J, 0 ≤ J → ∀ μ σ : ProbabilityMeasure (Site → ℝ), State ρ J μ → AdsState ρ (K J (-2)) σ → ∀ x y : Site, 0 < x 3 → 0 < y 3 →
  Integrable (fun φ => φ x * φ y) (σ : Measure (Site → ℝ)) ∧ Integrable (fun φ => φ x * φ y) (μ : Measure (Site → ℝ)) ∧ Integrable (fun φ => φ x * φ (flp y)) (μ : Measure (Site → ℝ)) ∧
  ∫ φ, φ x * φ y ∂(μ : Measure (Site → ℝ)) - ∫ φ, φ x * φ (flp y) ∂(μ : Measure (Site → ℝ)) ≤ ∫ φ, φ x * φ y ∂(σ : Measure (Site → ℝ)) ∧
  ∫ φ, φ x * φ y ∂(σ : Measure (Site → ℝ)) ≤ ∫ φ, φ x * φ y ∂(μ : Measure (Site → ℝ))

/-- The reflection `y₃ ↦ -y₃` of `ℝ⁴`. -/
def thR : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := cubeSym 1 (Function.update 1 3 (-1))

/-- A test function inside the half-space. -/
def In (f : Test) : Prop := tsupport f ⊆ {y | 0 < y 3}

/-- A test function inside the half-space that is not negative. -/
def PosIn (f : Test) : Prop := (∀ y, 0 ≤ f y) ∧ In f

/-- The test function `|f|`. -/
noncomputable def absT (f : Test) : Test := ⟨⟨fun y => |f y|, f.continuous.abs⟩, f.hasCompactSupport.abs⟩

/-- **The reflection inequality for continuum limits.**  The bound with `absT` is for all test functions inside the half-space, the two bounds after it for those that are not negative. -/
def ReflCont (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (_ : ∀ n, AdsState ρ (K (J n) (-2)) (σ n)), ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧
    -- the limit on `ℝ⁴`
    EuclidCov C ∧ (∀ O h f g, C (f.comp (rot O h)) (g.comp (rot O h)) = C f g) ∧
    (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) ∧
    -- the limits on the half-space: they exist, and satisfy the inequality
    ∀ f h : Test, In f → In h →
      (∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ ν : ProbabilityMeasure (Fin 2 → ℝ), ∀ F : BoundedContinuousFunction (Fin 2 → ℝ) ℂ,
        Tendsto (fun n => ∫ φ, F ![T (μ (ns (ms n))) (L (ns (ms n))) f φ, T (μ (ns (ms n))) (L (ns (ms n))) h φ] ∂(σ (ns (ms n)) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin 2 → ℝ))))) ∧
      ∀ ms : ℕ → ℕ, StrictMono ms → ∀ ν : ProbabilityMeasure (Fin 2 → ℝ), (∀ F : BoundedContinuousFunction (Fin 2 → ℝ) ℂ,
        Tendsto (fun n => ∫ φ, F ![T (μ (ns (ms n))) (L (ns (ms n))) f φ, T (μ (ns (ms n))) (L (ns (ms n))) h φ] ∂(σ (ns (ms n)) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin 2 → ℝ))))) →
        Integrable (fun x => x 0 * x 1) (ν : Measure (Fin 2 → ℝ)) ∧
        |∫ x, x 0 * x 1 ∂(ν : Measure (Fin 2 → ℝ)) - C f h| ≤ C (absT f) ((absT h).comp thR) ∧
        (PosIn f → PosIn h → C f h - C f (h.comp thR) ≤ ∫ x, x 0 * x 1 ∂(ν : Measure (Fin 2 → ℝ)) ∧ ∫ x, x 0 * x 1 ∂(ν : Measure (Fin 2 → ℝ)) ≤ C f h)

/-- **The half-space at the critical coupling, in units of `ζ(a)^(1/2)`**: the covariances lie between those of `1/(4π²|x-y|²) - 1/(4π²|x-θy|²)`, which is the free field that vanishes at the boundary,
and of `1/(4π²|x-y|²)`, up to errors that tend to zero.  The first bound is for all test functions inside the half-space, the other two for those that are not negative. -/
def ReflCrit (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Slow ρ J a →
  ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState ρ (K J (-2)) (σ n)) → ∀ f h : Test, In f → In h → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |(zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) - massless f h| ≤ massless (absT f) ((absT h).comp thR) + ε ∧
    (PosIn f → PosIn h → massless f h - massless f (h.comp thR) - ε ≤ (zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ∧
      (zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ massless f h + ε)

/-! ### The free fields on anti-de Sitter space, in units of `ζ(a)` -/

/-- The field `z χ` of anti-de Sitter space, `χ = √J φ/a`, smeared with `f` and the volume `d⁴y/z⁴`: the sum `∑ a⁴ z⁻⁴ f(y) z χ(y)` over the points `y = a x`, with `z = a x₃`. -/
noncomputable def chiH (J a : ℝ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ := a ^ 4 * ∑' x : Site, ((a * x 3) ^ 4)⁻¹ * f (fun i => a * x i) * (a * x 3 * (√J * φ x / a))

/-- The covariance `∬ f(x) h(y) g(cosh d(x,y))` with the volume `d⁴x/x₃⁴` of anti-de Sitter space; `dens` is its integrand. -/
noncomputable def covA (g : ℝ → ℝ) (f h : (Fin 4 → ℝ) → ℝ) : ℝ := ∫ z, dens g f h z

/-- **Theorem `thm:conf`**, for the single-spin measure `ρ` and the couplings `K` of the model on the half-space.  (`Inside f`: `f` is continuous, with compact support in `x₃ > 0`; `green1`, `green2`, `greenHalf` are the propagators of `StatementAdS3.lean`.) -/
def ConfCrit (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Slow ρ J a →
  (∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    -- (a)
    (∀ f, Inside f → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (chiH J (a n) f φ / √(zeta ρ J (a n)) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covA greenHalf f f) / 2)))) ∧
    -- (b): the joint law of the even part, smeared with `f`, and the odd part, smeared with `h`
    ∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((chiH J (a n) f (fun x => (φ x + φ (flp x)) / √2) + chiH J (a n) h (fun x => (φ x - φ (flp x)) / √2)) / √(zeta ρ J (a n)) : ℝ))
      ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covA green1 f f) / 2) * Real.exp (-(covA green2 h h) / 2)))) ∧
  -- (c)
  ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState ρ (K J (-2)) (σ n)) → ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) →
    -- limits in law exist along subsequences
    (∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ ν : ProbabilityMeasure (Fin k → ℝ), ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => chiH J (a (ms n)) (f i) φ / √(zeta ρ J (a (ms n)))) ∂(σ (ms n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) ∧
    -- every limit is Gaussian, with the bounds for the covariance
    ∀ ms : ℕ → ℕ, StrictMono ms → ∀ ν : ProbabilityMeasure (Fin k → ℝ), (∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => chiH J (a (ms n)) (f i) φ / √(zeta ρ J (a (ms n)))) ∂(σ (ms n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) →
      (∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = ProbabilityTheory.gaussianReal 0 v) ∧
      ∀ i j, Integrable (fun x => x i * x j) (ν : Measure (Fin k → ℝ)) ∧
        ((∀ y, 0 ≤ f i y) → (∀ y, 0 ≤ f j y) → covA green2 (f i) (f j) ≤ ∫ x, x i * x j ∂(ν : Measure (Fin k → ℝ)) ∧ ∫ x, x i * x j ∂(ν : Measure (Fin k → ℝ)) ≤ covA greenHalf (f i) (f j)) ∧
        |∫ x, x i * x j ∂(ν : Measure (Fin k → ℝ)) - covA greenHalf (f i) (f j)| ≤ covA greenHalf (fun y => |f i y|) (fun y => |f j y|) - covA green2 (fun y => |f i y|) fun y => |f j y|

/-! ### Models that change with the spacing -/

/-- **Bounds for `ζ`.** -/
def ZetaBounds (ρ : Measure ℝ) (c C : ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℝ, 0 < a → a ≤ 1 → c / (1 + Real.log (1 / a)) ≤ zeta ρ J a ∧ zeta ρ J a ≤ C

/-- The criterion for a sequence of `φ⁴` models, each with its own function `ζ`. -/
def SlowSeq (l b J a : ℕ → ℝ) : Prop := ∀ k : ℝ, 0 < k → Tendsto (fun n => zeta (phiSpin (l n) (b n)) (J n) (k * a n) / zeta (phiSpin (l n) (b n)) (J n) (a n)) atTop (𝓝 1)

/-- The massless free field on `ℝ⁴` as the limit of a sequence of critical models, in units of `ζ(a_n)`. -/
def SeqFlat (l b J a : ℕ → ℝ) : Prop :=
  -- momentum space
  (∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a n ^ 2 * (J n * critHat (phiSpin (l n) (b n)) (J n) fun i => a n * p i) / zeta (phiSpin (l n) (b n)) (J n) (a n)) atTop (𝓝 (1 / ∑ i, p i ^ 2))) ∧
  -- the two-point function at points
  (∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => a n * x n j) atTop (𝓝 (u j))) →
    Tendsto (fun n => (zeta (phiSpin (l n) (b n)) (J n) (a n))⁻¹ * (J n * twoPt (phiSpin (l n) (b n)) (J n) (x n) / a n ^ 2)) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2)))) ∧
  -- as a distribution
  (∀ f g : Test, Tendsto (fun n => (zeta (phiSpin (l n) (b n)) (J n) (a n))⁻¹ * (a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * g (fun i => a n * y i) *
    (J n * twoPt (phiSpin (l n) (b n)) (J n) (x - y) / a n ^ 2))) atTop (𝓝 (massless f g))) ∧
  -- the fields, in law
  ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)) → ∀ f : Test,
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (chi (J n) (a n) f φ / √(zeta (phiSpin (l n) (b n)) (J n) (a n)) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(massless f f) / 2)))

/-- The free field with `M² = 2` on the sphere as the limit of a sequence of critical models with bare masses `2 - t_n`, in units of `ζ(a_n)`. -/
def SeqSphere (K : ℝ → ℝ → ℝ → Site → Site → ℝ) (l b J a : ℕ → ℝ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Tendsto (fun n => t n * zeta (phiSpin (l n) (b n)) (J n) (a n)) atTop (𝓝 0) →
    ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, StateK (phiSpin (l n) (b n)) (K (J n) (a n) (2 - t n)) (σ n)) →
      ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (√(J n) * a n ^ 3 * sphField (a n) h φ / √(zeta (phiSpin (l n) (b n)) (J n) (a n)) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
        (𝓝 (Real.exp (-(∫ z : S4 × S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area) / 2)))

/-- Proposition `prop:rot` for a sequence of critical models, without any criterion: as `AllScales`. -/
def SeqAllScales (l b J a : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℝ → ℝ, ContinuousOn κ (Set.Ioi 0) ∧ κ 1 = 1 ∧
    (∃ ν : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure ν ∧ ∀ r : ℝ, 0 < r → κ r = ∫ v, 1 / (1 - (v : ℝ) + v * r ^ 2) ∂ν) ∧
    ∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a (φ n) ^ 2 * (J (φ n) * critHat (phiSpin (l (φ n)) (b (φ n))) (J (φ n)) fun i => a (φ n) * p i) / zeta (phiSpin (l (φ n)) (b (φ n))) (J (φ n)) (a (φ n)))
      atTop (𝓝 (κ √(∑ i, p i ^ 2)))

/-- **Critical `φ⁴` models that change with the spacing.** -/
def CritLaws : Prop := ∃ (C : ℝ) (E : ℝ → ℝ → Set ℕ),
  -- the exceptional sets are small, uniformly in the model
  (∀ l b, 0 < l → ∀ N : ℕ, 1 ≤ N → ((E l b ∩ Set.Iio N).ncard : ℝ) ≤ C * (1 + Real.log N) ^ 3) ∧
  ∀ l b J, CritSeq l b J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    -- at all scales the limits along subsequences depend only on the length of the momentum
    SeqAllScales l b J a ∧
    -- the criterion holds outside the exceptional sets
    ((∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E (l n) (b n)) → SlowSeq l b J a) ∧
    -- and it implies the limits
    (SlowSeq l b J a → SeqFlat l b J a ∧ SeqSphere siteK l b J a ∧ SeqSphere bondK l b J a)

/-! ### The correlation length, and limits with a mass gap -/

/-- **The inverse correlation length**: the rate at which the two-point function decays along an axis, `lim -log⟨φ_0 φ_(n,0,0,0)⟩/n`.  (That the limit exists for `0 < J ≤ J_c` is part of `CorrLen`.) -/
noncomputable def invLen (ρ : Measure ℝ) (J : ℝ) : ℝ := limUnder atTop fun n : ℕ => -Real.log (twoPt ρ J (onAxis n)) / n

/-- **The correlation length.**  `Jc` is the critical coupling, defined by the susceptibility. -/
def CorrLen (ρ : Measure ℝ) : Prop := ∀ Jc, Critical ρ Jc →
  -- the limit exists, and gives a bound without an additional constant in all directions
  (∀ J, 0 < J → J ≤ Jc → Tendsto (fun n : ℕ => -Real.log (twoPt ρ J (onAxis n)) / n) atTop (𝓝 (invLen ρ J)) ∧
    ∀ (x : Site) (i : Fin 4), twoPt ρ J x ≤ twoPt ρ J 0 * Real.exp (-(invLen ρ J * |(x i : ℝ)|))) ∧
  -- the inverse correlation length as a function of `J`
  (∀ J, 0 < J → J < Jc → 0 < invLen ρ J) ∧ invLen ρ Jc = 0 ∧ AntitoneOn (invLen ρ) (Set.Ioc 0 Jc) ∧ ContinuousOn (invLen ρ) (Set.Ioc 0 Jc) ∧ Tendsto (invLen ρ) (𝓝[>] 0) atTop ∧
  (∀ m, 0 < m → ∃ J, 0 < J ∧ J < Jc ∧ invLen ρ J = m) ∧
  -- the critical coupling is the one at which exponential decay ends
  ∀ J, 0 ≤ J → ((∃ C m : ℝ, 0 < m ∧ ∀ (x : Site) (i : Fin 4), twoPt ρ J x ≤ C * Real.exp (-(m * |(x i : ℝ)|))) ↔ J < Jc)

/-- **A mass gap**: in every realisation of the theory in real time that belongs to the covariance `C`, the energy is at least `M` on the one-particle space (first part), and at least `M` on the
vectors orthogonal to the vacuum `v 0` (second part).  As the evolution `E z` is `exp(-zH)`, this is said by `‖exp(-tH) x‖ ≤ exp(-M t) ‖x‖` for `t ≥ 0`.  The spaces and vectors are those of `RealTime C`. -/
def MassGap (C : Test → Test → ℝ) (M : ℝ) : Prop :=
  (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (k : Test → K) (E₁ : ℂ → K →L[ℂ] K), (∀ f g, PosTime f → PosTime g → inner ℂ (k f) (k g) = (C (timeRefl f) g : ℂ)) → Evolution k E₁ →
    ∀ t : ℝ, 0 ≤ t → ∀ x, ‖E₁ t x‖ ≤ Real.exp (-(M * t)) * ‖x‖) ∧
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : Test → H) (E : ℂ → H →L[ℂ] H),
    (∀ f g, PosTime f → PosTime g → inner ℂ (v f) (v g) = (Real.exp (-(C (g - timeRefl f) (g - timeRefl f)) / 2) : ℂ)) → Evolution v E →
    ∀ t : ℝ, 0 ≤ t → ∀ x, inner ℂ (v 0) x = 0 → ‖E t x‖ ≤ Real.exp (-(M * t)) * ‖x‖

/-- **Scaling limits near the critical coupling have a mass gap**: if the correlation length in units of the scale `L_n` is asymptotically at most `1/M`, then every Gaussian scaling limit has a gap of at least `M`. -/
def GapLimits (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (M : ℝ), (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M - ε ≤ invLen ρ (J n) * L n) →
  ∀ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns → EuclidCov C →
    (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) → MassGap C M

/-- **Theories with a mass gap `≥ M` for every `M > 0`, at any bare coupling.**  For all scales `L_n → ∞` there are couplings `J_n` below the critical one whose correlation length is exactly `L_n/M`.  For these, and all states, there are
scaling limits along subsequences; they are Gaussian, not zero, invariant under all Euclidean transformations, and have a theory in real time in which the energy is at least `M` above the vacuum. -/
def MassiveLimits (ρ : Measure ℝ) : Prop := ∀ M : ℝ, 0 < M → ∀ L : ℕ → ℕ, (∀ n, 1 ≤ L n) → Tendsto L atTop atTop →
  ∃ J : ℕ → ℝ, (∀ n, AtMostCritical ρ (J n) ∧ Subcrit ρ (J n) ∧ invLen ρ (J n) * L n = M) ∧ (∀ Jc, Critical ρ Jc → Tendsto J atTop (𝓝 Jc)) ∧ (∃ μ : ℕ → ProbabilityMeasure (Site → ℝ), ∀ n, State ρ (J n) (μ n)) ∧
    ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ (J n) (μ n)) → ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ EuclidCov C ∧
      (∀ O h f g, C (f.comp (rot O h)) (g.comp (rot O h)) = C f g) ∧
      (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) ∧
      (∀ f : Test, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) → 1 ≤ C f f) ∧ RealTime C ∧ MassGap C M

end RealTime.Gap
