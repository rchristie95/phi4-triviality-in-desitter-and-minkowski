import DSTriviality.StatementRight
import DSTriviality.StatementSphere3
import DSTriviality.StatementCurved
import DSTriviality.StatementSmallCoupling
import DSTriviality.StatementCritSeq
import DSTriviality.StatementSphereLogPaper

/-!
# The continuum limit at a small fixed bare coupling, along every sequence of spacings

The single-spin measure is `exp(-l s⁴ - b s²) ds` with `l > 0` small and fixed, the nearest neighbour coupling is `1`, and `b` is critical.  The lattice spacing `a` tends to zero.

For general critical laws the earlier files (`CritFree`, `PointLimit`, `SphereNear`, `AdsConf`) leave out a set `E` of scales of density zero.
Here it is stated that for small `l` there are no exceptional scales, and the field strength is identified:

* `ZetaLimit`: the dimensionless function `ζ(k) = 4 sin²(k/2) J Ĝ(k,0,0,0)` has a limit `r > 0` at the critical point as `k → 0`;
* `Decay`: the critical two-point function satisfies `G(x) 4π²|x|² → r` as `|x| → ∞`;
* `FlatLimit`: `a³ ∑ f(ax) φ_x` converges in law to the Gaussian field with covariance `r ∬ f f/(4π²|x-y|²)`.  There is no normalisation by a variance and no subsequence;
* `SphereLimit`, `SphereNearAll`: the same on the sphere, with the constant at `M² = 2`, and for bare masses `M² = 2 - t_n` with `0 ≤ t_n → 0`;
* `AdsAll`: the statements of `AdsConf` in the half-space (Euclidean anti-de Sitter space) along every sequence;
* `NoExceptionalScales`: all this holds for `0 < l ≤ l₀`, with `1 - C l ≤ r ≤ 1`.  So `r → 1` as `l → 0`;
* `WeakCoupling`: for critical models whose bare coupling tends to zero together with `a`, in any way, the limits hold along every sequence and the field strength is one;
* `LightLogZero`, `LightLogPaperZero`: the theorems on light fields with one logarithm (`LightLog`, `LightLogPaper`), now with bare masses that tend to zero and the eigenvalue `1/2` of the lowest mode;
* `EveryScaleRealTime`: `NoExceptionalScales` and `WeakCoupling` together with the theorems which identify the real-time theories of the limits on Minkowski, de Sitter and anti-de Sitter space as free fields.

**What is not said.**
* Nothing about couplings `l > l₀`; `l₀` and `C` are not computed.  For those, exceptional scales are not excluded.
* `l` and the nearest neighbour coupling are fixed while `a → 0`.  This is the critical theory, not a theory with a renormalised mass.
* On the sphere: nothing about a fixed `t > 0`, and nothing about light fields at a fixed coupling.  In `LightLogZero` and `LightLogPaperZero` the coupling tends to zero, and there is no rate for the masses.
* In anti-de Sitter space the model with zero field at the boundary has limits between two free covariances, as in `AdsConf`; its limit is not identified.
* The real-time theories are those reconstructed from the limits.  Nothing is said about a real-time evolution on the lattice, or about convergence of real-time correlations.
* There is no rate of convergence, in particular no logarithmic corrections.
-/

open MeasureTheory Filter Topology

namespace RealTime.Scale

open FlatTriviality

/-- `ζ(k) = 4 sin²(k/2) J Ĝ(k,0,0,0)` for a two-point function `g` at the coupling `J`; note `4 sin²(k/2) = 2(1 - cos k)`.  For the free field of mass zero with the same normalisation it is `1`. -/
noncomputable def zeta (J : ℝ) (g : Site → ℝ) (k : ℝ) : ℝ := J * (2 * (1 - Real.cos k)) * ∑' x : Site, g x * Real.cos (k * x 0)

/-- **`ζ(k) → r` as `k → 0`, at the coupling `1`.**  The sum in `ζ` converges absolutely below the critical coupling, so the value at the coupling `1` is taken as a limit from below:
for `k ≤ k₀`, all couplings `J < 1` close enough to `1`, depending on `k`, have `|ζ_J(k) - r| ≤ ε`. -/
def ZetaLimit (ρ : Measure ℝ) (r : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k : ℝ, 0 < k → k ≤ k₀ → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ J : ℝ, 1 - δ < J → J < 1 → ∃ g : Site → ℝ, TwoPoint ρ J g ∧ Summable g ∧ |zeta J g k - r| ≤ ε

/-- **`G(x) 4π²|x|² → r`** as `|x| → ∞` in `ℤ⁴`, for the two-point function at the coupling `1`. -/
def Decay (ρ : Measure ℝ) (r : ℝ) : Prop := ∃ g : Site → ℝ, TwoPoint ρ 1 g ∧ Tendsto (fun x => g x * (4 * Real.pi ^ 2 * ∑ i, (x i : ℝ) ^ 2)) cofinite (𝓝 r)

/-- **The limit on `ℝ⁴` along every sequence of spacings.** -/
def FlatLimit (ρ : Measure ℝ) (r : ℝ) : Prop := ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ 1 (μ n)) →
  ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * ∑' x : Site, f (fun i => a n * x i) * φ x : ℝ) : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop
    (𝓝 (Real.exp (-(r * masslessCov f f) / 2)))

/-- The statement `CritFree` without exceptional scales: the field divided by the standard deviation of its sum over a box. -/
def CritFreeAll (ρ : Measure ℝ) : Prop := ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
  ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(freeCov f f) / 2)))

/-- **The limit on the sphere at `M² = 2` along every sequence of spacings**: `a³ ∑ conf³ h φ`, the average of the field against `h`, is Gaussian with covariance `r ∬ h h green`. -/
def SphereLimit (ρ : Measure ℝ) (r : ℝ) : Prop := ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ 1 (μ n)) →
  ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop
    (𝓝 (Real.exp (-(r * greenCov h h) / 2)))

/-- The statement `SphereNear` without exceptional scales, for `M² = 2 - t_n` with `0 ≤ t_n → 0`; the unit is the variance of the average over the sphere, and tends to `r ∬ green`. -/
def SphereNearAll (ρ : Measure ℝ) (r : ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
  ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Tendsto t atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, StateK ρ (K 1 (a n) (2 - t n)) (σ n)) →
    Tendsto (fun n => a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * greenCov 1 1)) ∧
    ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

/-- The statement `AdsConf` without exceptional scales. -/
def AdsAll (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    -- (a) the critical model on the whole lattice, observed in the half-space
    (∀ f, Inside f → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH greenHalf f f) / 2)))) ∧
    -- (b) its even and odd parts: independent free fields with `Δ = 1` and `Δ = 2`
    (∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (TA (Sig (μ n) (L n)) (L n) f (fun x => (φ x + φ (flp x)) / √2)
        + TA (Sig (μ n) (L n)) (L n) h (fun x => (φ x - φ (flp x)) / √2) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH green1 f f) / 2) * Real.exp (-(covH green2 h h) / 2)))) ∧
    -- (c) the model on the half-space with zero field at the boundary: bounds for its covariance
    (∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState ρ (K J (-2)) (σ n)) → ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      covH green2 f h - ε ≤ ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ)) ∧
      ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ covH greenHalf f h + ε)

/-- The normalisation of `T` and `TA`: `⟨(∑_{|x_i| ≤ L} φ_x)²⟩/L⁶ → r unit`, along all `L`. -/
def UnitLimit (ρ : Measure ℝ) (r : ℝ) : Prop := ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ 1 (μ n)) → Tendsto (fun L : ℕ => Sig (μ L) L / (L : ℝ) ^ 6) atTop (𝓝 (r * unit))

/-- All statements at the critical point with the field strength `r`. -/
structure AllScales (ρ : Measure ℝ) (r : ℝ) : Prop where
  zeta : ZetaLimit ρ r
  decay : Decay ρ r
  flat : FlatLimit ρ r
  flat' : CritFreeAll ρ
  unit : UnitLimit ρ r
  sphere : SphereLimit ρ r
  /-- Both lattice forms of the mass. -/
  near : SphereNearAll ρ r siteK ∧ SphereNearAll ρ r bondK
  ads : AdsAll ρ phiK ∧ AdsAll ρ isingK

/-- **No exceptional scales at small fixed coupling.**  For `0 < l ≤ l₀` there is one critical `b`, and the critical model has all limits along every sequence of scales, with a field strength `r`
between `1 - C l` and `1`. -/
def NoExceptionalScales : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∃ C : ℝ, ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧
  ∀ b, Critical (phiSpin l b) 1 → ∃ r : ℝ, 0 < r ∧ 1 - C * l ≤ r ∧ r ≤ 1 ∧ AllScales (phiSpin l b) r

/-- **Weakly coupled critical models that change with the spacing**: if the bare coupling `l_n/J_n²` of the field `√J φ` tends to zero, in any way, then the critical scaling limits are those of the
free field with field strength **one**, along every sequence of scales.  (`CritFreeSeq` has exceptional scales and does not identify the field strength.) -/
def WeakCoupling : Prop := ∀ l b J, CritSeq l b J → Tendsto (fun n => l n / J n ^ 2) atTop (𝓝 0) →
  -- the smeared fields in flat space
  (∀ L : ℕ → ℕ, Tendsto L atTop atTop → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)) →
    ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(freeCov f f) / 2)))) ∧
  -- the two-point functions, point by point
  (∀ g : ℕ → Site → ℝ, (∀ n, TwoPoint (phiSpin (l n) (b n)) (J n) (g n)) → ∀ x : ℕ → Site, Tendsto x atTop cofinite →
    Tendsto (fun n => J n * g n (x n) * (4 * Real.pi ^ 2 * ∑ i, (x n i : ℝ) ^ 2)) atTop (𝓝 1)) ∧
  -- the sphere, for bare masses `2 - t_n`, `0 ≤ t_n → 0`, in both forms
  ∀ K ∈ ({siteK, bondK} : Set (ℝ → ℝ → ℝ → Site → Site → ℝ)), ∀ a t : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → Tendsto t atTop (𝓝 0) →
    ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, StateK (phiSpin (l n) (b n)) (K (J n) (a n) (2 - t n)) (σ n)) →
      Tendsto (fun n => J n * a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (greenCov 1 1)) ∧
      ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

/-- **Light fields with one logarithm: the bare masses tend to zero.**  This is `LightLog` with the additional conclusion `M²_n → 0`: if the couplings `l_n/J_n²` are so small that `(l_n/J_n²) log(1/a_n) → 0`,
then there are bare masses `M²_n → 0` with the second moment of the quartic law `∝ exp(-V (y⁴/4 + κ y²/2))`, and the average of the field over the sphere converges in law to the quartic law with `κ + θ` for the masses `M²_n + θ √λ_n`.
The second part says that there is no other choice: all bare masses `m_n ≤ 2` for which the second moment tends to that of the quartic law tend to zero. -/
def LightLogZero : Prop :=
  ∀ l b J a, SeqLog l b J a → ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ Λ : ℕ → Finset Site,
    -- the regions lie in the ball of radius `T_n` and exhaust the sphere
    (∀ n, ∀ x ∈ Λ n, ∀ i, |a n * x i| ≤ T n) → (∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → x ∈ Λ n) →
    ∀ κ : ℝ, (∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = meanL κ fun y => y ^ 2) ∧
      ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f))) ∧
      ∀ m : ℕ → ℝ, (∀ᶠ n in atTop, m n ≤ 2) → Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) atTop (𝓝 (meanL κ fun y => y ^ 2)) →
        Tendsto m atTop (𝓝 0)

/-- **Theorem `thm:lightlog` with bare masses that tend to zero.**  This is `LightLogPaper`, in which the average is taken with the lowest mode `u_n` of the infinite lattice, with three additional conclusions:
the eigenvalue `τ_n` of `u_n` tends to `1/2`, the masses `M²_n` in (a) tend to zero, and the masses `m_n` in (b) tend to zero. -/
def LightLogPaperZero : Prop :=
  ∀ l b J a, SeqLog l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧ Tendsto τ atTop (𝓝 (1 / 2)) ∧
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    -- (a)
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧ (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ LawY l b J a N u M2 κ) ∧
    -- (b)
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 0) ∧ ∀ κ : ℝ, LawY l b J a N u (fun n => m n + κ * √(lamL (l n) (J n))) κ

/-- The covariances with and without normalisation agree up to constants. -/
def Constants : Prop := (∀ f g : Test, masslessCov f g = FlatTriviality.unit * freeCov f g) ∧ (∀ f h : C(S4, ℝ), greenCov f h = 4 * Real.pi ^ 2 / 3 * sphCov f h)

/-- **The continuum limit at small fixed bare coupling exists along every sequence of spacings, and its real-time theories on Minkowski, de Sitter and anti-de Sitter space are free fields.**
The covariances `freeCov`, `sphCov` and `covH green` of the limits in `NoExceptionalScales` are those of the last six parts. -/
def EveryScaleRealTime : Prop := NoExceptionalScales ∧ WeakCoupling ∧ Constants ∧
  -- Minkowski space
  MasslessFree ∧ MinkowskiFree ∧
  -- de Sitter space, `M² = 2H²`
  ConformalField ∧ DeSitterFree ∧
  -- anti-de Sitter space, `M² = -2`
  Greens ∧ AntiDeSitterFree

end RealTime.Scale
