import RealTime.AdsTStatement
import RealTime.SpecStatement
import RealTime.GapStatement

/-!
# The half-space with zero field at the boundary at `M² = -2`: the statements

The critical model on the half-space `x₃ > 0` of `ℤ⁴`, with no spins at `x₃ ≤ 0`, is Euclidean anti-de Sitter space at the bare mass `M² = -2`.  It was known in this library (`AdsConf`, `ReflHalf`, `AdsConfTime`) that every scaling limit
is Gaussian with a covariance `C` between that of the free field with `Δ = 2` (`green2`, the method of images with a minus sign) and that of the field on the whole space: `green2 ≤ C ≤ greenHalf` on test functions `f, h ≥ 0`.
The lower bound is the reflection inequality `⟨φ_x φ_y⟩ - ⟨φ_x φ_{θy}⟩ ≤ ⟨φ_x φ_y⟩_{x₃ > 0}`, which is contained in the work of Duminil-Copin and Panis.  This file draws consequences.

**Proved without hypotheses, at a fixed critical coupling:**
* `WallBelow` (most scales, every `φ⁴` law and Ising spins), `WallBelowSmall` (all scales, `φ⁴` at small fixed coupling): `LowerDecay`, the limit field `z χ`, tested with functions `≥ 0`, vanishes at the boundary not faster than `z²`, and its correlations in Euclidean Poincaré time
  do not decay faster than `1/t⁴`; `Gapless`, every theory in real Poincaré time has one-particle energies arbitrarily close to zero.
* `WallCriterion`, `WallCriterionSmall`: the limit **is** the free field with `Δ = 2`, along the whole sequence, if and only if the variances of the field have the right upper bound for one test function on each compact set (`Upper`).
  `WallSlow` is the version for real spacings in units of `ζ(a)`.
* `TwoTheory`: what the free field with `Δ = 2` is in real time.

**Proved in the `Wall` files only under a hypothesis.**  The hypothesis is proved in `RealTime/SoftUpper.lean` (`Soft.half_upper`), so that `WallFree` holds without hypotheses (`Soft.wall_free`):
* `WallFree`: at a small fixed `φ⁴` coupling the half-space model has the limit `Δ = 2` along every sequence of spacings.  It follows from the upper bound `UpperSmall`.  `UpperSmall` is *not* proved in this file.

**What is not said.**  The matching upper bound is not proved here; for `φ⁴` at a small fixed coupling see `SoftUpper.lean`.  For Ising spins, and for `φ⁴` at a coupling that is not small, no proof of it is known to us.  `Gapless` is about Poincaré time; the energies in global time are
identified only together with the covariance.  The constants in `LowerDecay` depend on the test functions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace RealTime.Wall

open FlatTriviality RealTime.AdsT

/-- The covariance of the free field with `M² = -2`, `Δ = 2`, in units of the field on `ℤ⁴`. -/
noncomputable def two (f h : HTest) : ℝ := covH green2 f.1 h.1

/-! ### Consequences of the lower bound -/

/-- **Decay from below**: `C(f, h shifted by t) ≥ c/(1+t²)²` in Euclidean time, and `C(f(·/δ), h) ≥ c δ²` for the test function `f` moved to the boundary by the isometry `y ↦ δ y`, for nonnegative `f, h ≠ 0`.  The powers are those of `Δ = 2`. -/
def LowerDecay (C : HTest → HTest → ℝ) : Prop := ∀ f h : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h.1 y) → (∃ y, f.1 y ≠ 0) → (∃ y, h.1 y ≠ 0) → ∃ c : ℝ, 0 < c ∧
  (∀ t : ℝ, c / (1 + t ^ 2) ^ 2 ≤ C f (slide (tvec t) h)) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → c * δ ^ 2 ≤ C (dil 0 (Real.log δ) f) h

/-- **No mass gap in Poincaré time**: in every theory in real time with covariance `C` the operator `exp(-tH)` has norm one on the one-particle space for all `t ≥ 0`, so the energy `H ≥ 0` of one particle has the infimum zero.
(By `OneVacuum` zero is not an eigenvalue.) -/
def Gapless (C : HTest → HTest → ℝ) : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁ → ∀ t : ℝ, 0 ≤ t → ‖E₁ t‖ = 1

/-- Every limit has these two properties. -/
def Below (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop := ∀ C, FieldLim L μ σ C → LowerDecay C ∧ Gapless C

/-- **At the critical coupling, on most scales**, for the single-spin law `ρ`. -/
def WallBelow (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ L μ σ, Seq ρ K (fun _ => J) (fun _ => -2) L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) → Below L μ σ

/-- **At small fixed `φ⁴` coupling, on all scales.** -/
def WallBelowSmall (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧ ∀ b, Critical (phiSpin l b) 1 →
  ∀ L μ σ, Seq (phiSpin l b) K (fun _ => 1) (fun _ => -2) L μ σ → Below L μ σ

/-! ### The criterion -/

/-- **The upper bound**: for every compact part `‖y‖ ≤ r`, `y₃ ≥ 1/r` of the half-space there is one test function `f ≥ 0`, `f ≥ 1` on this part, for which the variance of the smeared field is asymptotically at most that of the free field with `Δ = 2`. -/
def Upper (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop := ∀ r : ℝ, 0 < r → ∃ f : HTest, (∀ y, 0 ≤ f.1 y) ∧ (∀ y, ‖y‖ ≤ r → 1 / r ≤ y 3 → 1 ≤ f.1 y) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ two f f + ε

/-- **The limit is the free field with `Δ = 2` exactly if the upper bound holds.**  `FieldLim L μ σ two`: the whole sequence converges, the two-point functions and the joint laws of all smeared fields. -/
def WallCriterion (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ L μ σ, Seq ρ K (fun _ => J) (fun _ => -2) L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) → (FieldLim L μ σ two ↔ Upper L μ σ)

/-- The same at small fixed `φ⁴` coupling, for all scales. -/
def WallCriterionSmall (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧ ∀ b, Critical (phiSpin l b) 1 →
  ∀ L μ σ, Seq (phiSpin l b) K (fun _ => 1) (fun _ => -2) L μ σ → (FieldLim L μ σ two ↔ Upper L μ σ)

/-- The fields `χ_n(f) = ∑ a⁴ z⁻⁴ f(y) z χ(y)`, `χ = √J φ/a`, of the half-space models `σ_n` at the spacings `a_n`, divided by `√s_n`, converge to the Gaussian field with covariance `r covA green2`: the two-point functions, and the
characteristic functions of all vectors `(χ_n(f_1), …, χ_n(f_k))`. -/
def TwoLim (J : ℝ) (a s : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (r : ℝ) : Prop :=
  (∀ f h, Inside f → Inside h → Tendsto (fun n => (s n)⁻¹ * ∫ φ, Gap.chiH J (a n) f φ * Gap.chiH J (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * Gap.covA green2 f h))) ∧
  ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) → ∀ c : Fin k → ℝ,
    Tendsto (fun n => ∫ φ, Complex.exp ((∑ i, c i * (Gap.chiH J (a n) (f i) φ / √(s n)) : ℝ) * Complex.I) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(r * ∑ i, ∑ j, c i * c j * Gap.covA green2 (f i) (f j)) / 2) : ℂ))

/-- The upper bound for real spacings. -/
def UpperLim (J : ℝ) (a s : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (r : ℝ) : Prop :=
  ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (s n)⁻¹ * ∫ φ, Gap.chiH J (a n) f φ * Gap.chiH J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ r * Gap.covA green2 f h + ε

/-- **The criterion for real spacings `a_n → 0`**, in units of `ζ(a_n)`, for every sequence with `Slow` (most scales, and all scales if `ζ` has a positive limit). -/
def WallSlow (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Gap.Slow ρ J a →
  ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState ρ (K J (-2)) (σ n)) → (TwoLim J a (fun n => Gap.zeta ρ J (a n)) σ 1 ↔ UpperLim J a (fun n => Gap.zeta ρ J (a n)) σ 1)

/-! ### The free field with `Δ = 2` -/

/-- **The theory of the limit**: `green2` is the propagator with `M² = -2` and boundary dimension `Δ = 2`, the only one; in Poincaré time the field has a Hilbert space with `H ≥ 0`, unitary translations and dilatations, and the vacuum as the only state of energy
zero; and it continues to the free scalar field on anti-de Sitter space, with a unitary representation of all isometries that preserve the direction of time, locality, and the energies `{0, 2, 3, 4, …}` in global time. -/
def TwoTheory : Prop := (IsGreen 2 green2 ∧ ∀ g, IsGreen 2 g → ∀ d, 0 < d → g (Real.cosh d) = green2 (Real.cosh d)) ∧ ScaleField 0 two ∧
  Continues .adS w2 2 (halfE green2) ∧ Spec.HasEnergy w2 2 (halfE green2)

/-! ### Small fixed coupling: the theorem that is conditional here -/

/-- **THE HYPOTHESIS: the upper bound at the wall at small fixed coupling.**  For `φ⁴` with the law `exp(-l s⁴ - b s²)`, `0 < l ≤ l₀`, the coupling `1` and the critical `b`, whenever `r` is the field strength of the model on the whole lattice
(`ζ(a) → r`), the half-space model satisfies `limsup ⟨χ(f) χ(h)⟩ ≤ r covA green2 f h` for `f, h ≥ 0` inside the half-space, along every sequence of spacings.  It is not proved here, but in `RealTime/SoftUpper.lean` (`Soft.half_upper`). -/
def UpperSmall : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ b, Critical (phiSpin l b) 1 → ∀ r : ℝ, Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r) →
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) → UpperLim 1 a (fun _ => 1) σ r

/-- **The half-space at `M² = -2` is the free field with `Δ = 2`** (a statement; `Soft.wall_free` proves it, `wall_free_of_upper` only from `UpperSmall`), for `φ⁴` at every small fixed coupling, along every sequence of scales: with the field strength `r` of the whole lattice, `1 - C l ≤ r ≤ 1`, for all real spacings `a_n → 0`
(`TwoLim`), and in the normalisation of the library at the scales `L_n` (`FieldLim`).  States exist. -/
def WallFree : Prop := TwoTheory ∧ ∃ l₀ C : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧ ∀ b, Critical (phiSpin l b) 1 →
  (∃ σ, AdsState (phiSpin l b) (phiK 1 (-2)) σ) ∧
  (∃ r : ℝ, 0 < r ∧ 1 - C * l ≤ r ∧ r ≤ 1 ∧ Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) → TwoLim 1 a (fun _ => 1) σ r) ∧
  ∀ L μ σ, Seq (phiSpin l b) phiK (fun _ => 1) (fun _ => -2) L μ σ → FieldLim L μ σ two

end RealTime.Wall
