import DSTriviality.StatementSpherePaper
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Light fields on the sphere: all smooth test functions, and convergence in law

The setting is that of `StatementSpherePaper.lean`: `φ⁴` models on `aℤ⁴` in stereographic coordinates, `Y = λ^{1/4} V⁻¹∫uχ` the amplitude of the lowest mode `u` of the infinite lattice, `ψ(f) = ∫ f (χ - Φ̃ u)` the other modes.
There the test functions are those of the form `f = -Δ F + c`, and the laws are given by characteristic functions.  Here both restrictions are removed.

*The covariance.*  Every function `f` of class `C²` on the sphere is of the form `f = -Δ F + c`.  `invL f g = ∫ F (-Δ G)`, where `f = -Δ F + c` and `g = -Δ G + d`.
`InvFacts` says that this does not depend on the choice of `F`, `G`, `c`, `d`; that it is a covariance (symmetric, all matrices `invL (f_i) (f_j)` are positive semidefinite); and that `invL f f = 0` only for constant `f`.
So `invL` is the quadratic form of `(-Δ)⁻¹` on the functions of mean zero, applied to `f` and `g` without their means.

*All test functions.*  `LawAll` is `LawU` for every `f` of class `C³` on `ℝ⁵`, restricted to the sphere (so for every `f` of class `C^n`, `n ≥ 3`), with the variance `invL f f`.

*Convergence in law.*  `LawVec` says, for `f_1, …, f_k` of class `C³`: the random vector `(Y, ψ(f_1), …, ψ(f_k))` converges in law to `limitP κ f`, the product of the quartic law, with density `∝ exp(-V (y⁴/4 + κ y²/2))`, and of the centred Gaussian law on `ℝ^k`
with covariance `invL (f_i) (f_j)`.  "In law" means for all bounded continuous functions `G` of the vector.
* This holds uniformly in all finite regions that contain a cube (so in particular along the cubes).
* On the infinite lattice: for all large `n` the laws in finite regions converge, as the region grows to `ℤ⁴` along all finite regions ordered by inclusion, to a probability measure `ν_n`, and `ν_n` converges in law to `limitP κ f`.

`LightAll` is the theorem `LightPaper` with these laws.

**What is not said.**
* The coupling tends to zero.  Nothing at a fixed coupling.
* `ν_n` is the limit of the laws of the vector in finite regions.  It is not said that it is the law of a vector under an infinite-volume state.
* "For all large `n`" may depend on the test functions `f_1, …, f_k`, and for the uniform statement also on `G` and `ε`.  No rate.
* Nothing for test functions that are not of class `C³`, and no convergence of moments: `G` is bounded (except for `⟨Y²⟩`, as in `LightPaper`).
* As in `LightPaper`: it is not claimed that the infinite lattice has only one lowest mode, `c_n` is not computed, and Ising spins are not covered.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FlatTriviality

/-- `f = -Δ F + c` on the sphere, for some constant `c`. -/
def Solves (f : S4 → ℝ) (F : R5 → ℝ) : Prop := ContDiff ℝ 2 F ∧ ∃ c : ℝ, ∀ p : S4, f p = -sphLap F p + c

open Classical in
/-- `∫ F (-Δ G)` for `f = -Δ F + c` and `g = -Δ G + d`; the value does not depend on the choice, see `InvFacts`.  (Zero if there are no such `F` and `G`; for functions of class `C²` they exist.) -/
noncomputable def invL (f g : S4 → ℝ) : ℝ := if h : (∃ F, Solves f F) ∧ ∃ G, Solves g G then ∫ p : S4, h.1.choose p * -sphLap h.2.choose p ∂area else 0

/-- The matrix of the numbers `invL (f_i) (f_j)`. -/
noncomputable def covL {k : ℕ} (f : Fin k → R5 → ℝ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => invL (fun p => f i p) fun p => f j p

/-- **The covariance `(-Δ)⁻¹` is well defined.** -/
def InvFacts : Prop :=
  -- every smooth function is of the form `-Δ F + c`
  (∀ n : ℕ, 2 ≤ n → ∀ f : R5 → ℝ, ContDiff ℝ n f → ∃ F : R5 → ℝ, ContDiff ℝ n F ∧ ∃ c : ℝ, ∀ p : S4, f p = -sphLap F p + c) ∧
  -- the choice does not matter
  (∀ (f g : S4 → ℝ) (F G : R5 → ℝ), Solves f F → Solves g G → invL f g = ∫ p : S4, F p * -sphLap G p ∂area) ∧
  -- a covariance
  (∀ f g : S4 → ℝ, invL f g = invL g f) ∧
  (∀ (k : ℕ) (f : Fin k → R5 → ℝ), (∀ i, ContDiff ℝ 2 (f i)) → (covL f).PosSemidef) ∧
  -- it vanishes only on the constants
  ∀ f : R5 → ℝ, ContDiff ℝ 2 f → (invL (fun p => f p) (fun p => f p) = 0 ↔ ∃ c : ℝ, ∀ p : S4, f p = c)

/-- The quartic law: the density `quartL κ`, normalised. -/
noncomputable def quartP (κ : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (quartL κ y / ∫ y, quartL κ y)

/-- The limit law: the quartic law for `Y`, a centred Gaussian vector with covariance `invL`, independent. -/
noncomputable def limitP (κ : ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) : Measure (ℝ × EuclideanSpace ℝ (Fin k)) := (quartP κ).prod (multivariateGaussian 0 (covL f))

/-- The vector `(Y, ψ(f_1), …, ψ(f_k))` in the region `Λ`. -/
noncomputable def vecU (l J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) (φ : Site → ℝ) : ℝ × EuclideanSpace ℝ (Fin k) :=
  (ampY l J a Λ u φ, WithLp.toLp 2 fun i => psiL J a Λ u (fun p => f i p) φ)

/-- `⟨G(Y, ψ(f_1), …, ψ(f_k))⟩` in the region `Λ`. -/
noncomputable def meanU (l b J a m : ℝ) (u : Site → ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) (G : ℝ × EuclideanSpace ℝ (Fin k) → ℝ) (Λ : Finset Site) : ℝ :=
  gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => G (vecU l J a Λ u f φ)

/-- `LawU` for all test functions of class `C³`. -/
def LawAll (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ f : R5 → ℝ, ContDiff ℝ 3 f → ∀ s : ℝ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |cosU (l n) (b n) (J n) (a n) (m n) (u n) s (fun p => f p) Λ - Real.exp (-(invL (fun p => f p) fun p => f p) / 2) * meanL κ fun y => Real.cos (s * y)| < ε ∧
      sinU (l n) (b n) (J n) (a n) (m n) (u n) s (fun p => f p) Λ = 0) ∧
    ∃ L : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (cosU (l n) (b n) (J n) (a n) (m n) (u n) s fun p => f p) atTop (𝓝 (L n))) ∧
      Tendsto L atTop (𝓝 (Real.exp (-(invL (fun p => f p) fun p => f p) / 2) * meanL κ fun y => Real.cos (s * y)))

/-- Convergence in law of `(Y, ψ(f_1), …, ψ(f_k))`: in all regions that contain the cube, and on the infinite lattice. -/
def LawVec (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → R5 → ℝ), (∀ i, ContDiff ℝ 3 (f i)) → IsProbabilityMeasure (limitP κ f) ∧
    (∀ G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |meanU (l n) (b n) (J n) (a n) (m n) (u n) f G Λ - ∫ x, G x ∂limitP κ f| < ε) ∧
    ∃ ν : ℕ → ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ᶠ n in atTop, ∀ G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ, Tendsto (meanU (l n) (b n) (J n) (a n) (m n) (u n) f G) atTop (𝓝 (∫ x, G x ∂(ν n : Measure (ℝ × EuclideanSpace ℝ (Fin k)))))) ∧
      ∀ G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ, Tendsto (fun n => ∫ x, G x ∂(ν n : Measure (ℝ × EuclideanSpace ℝ (Fin k)))) atTop (𝓝 (∫ x, G x ∂limitP κ f))

/-- **Theorem `thm:light`, for all smooth test functions and with convergence in law.** -/
def LightAll : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧ Tendsto τ atTop (𝓝 (1 / 2)) ∧
    -- (b), the lowest mode tends to one
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    (∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε) ∧
    -- (a) and (b), the masses and the laws
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ LawAll l b J a N u M2 κ ∧ LawVec l b J a N u M2 κ) ∧
    -- (c)
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧
      ∀ κ : ℝ, LawAll l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ ∧ LawVec l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ

end FlatTriviality
