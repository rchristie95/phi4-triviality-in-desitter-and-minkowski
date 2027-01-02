import DSTriviality.StatementSmallCoupling
/-!
# Renormalised masses on the sphere at a fixed small bare coupling: the statements

The model is the lattice `φ⁴` model on `ℤ⁴` with the single-spin measure `exp(-(g/4) s⁴ - b s²) ds`, nearest neighbour coupling `1`, and the site term of the sphere `S⁴` in stereographic coordinates
(de Sitter space after the Wick rotation): `siteK 1 a (2 - t)` adds `½ t a² Ω(ax)² φ_x²` to the exponent, `Ω(y) = 2/(1+|y|²)`.  So the bare mass is `M²_bare = 2 - t` in units of the radius; `2` is the conformal
value.  `a → 0` is the lattice spacing.  `b` is the critical value of the flat model (`Critical (phiSpin (g/4) b) 1`), which is fixed while `a → 0`.  `g` is fixed too: this is the strong form of triviality, no bare
coupling is sent to `0`.  The field is `a³ ∑_x Ω(ax)³ h(ax) φ_x` (`a ^ 3 * sphField a h φ`), and every state is a limit of the model in boxes.

Everything below is unconditional: no published theorem is a hypothesis.  The proofs are in `RealTime/MassMain.lean`.
-/
open MeasureTheory Filter Topology
namespace RealTime.Mass
open FlatTriviality

/-- **Bounded bare masses of either sign, unconditionally.**  For every small fixed bare coupling `g`:

* there is exactly one critical `b`;
* there is one constant `Z > 0` such that for every sequence `a_n → 0` and every *bounded* sequence `t_n` of either sign, and all states, the average of the field against every continuous `h` on the sphere converges in
  law to a Gaussian variable of variance `Z ∬ h(p)h(q)/(4π²|p-q|²)`, that is, to the free field with the conformal mass `M² = 2`: a bounded change of the bare mass is not seen in the limit;
* the critical model on flat space converges to the massless free field with the same `Z`;
* states exist for all `a`, `t`, and the response to the unit field is bounded.

`BoundedMassAt` is the predicate of `DSTriviality/StatementSmallCoupling.lean`, where the same conclusion was proved with a published theorem (`RGInput`) as a hypothesis.

*What is not said*: nothing for `g` above the unspecified `g₀`; no rate; nothing here about unbounded `t_n` (see `MassLaw` for `t_n ≥ 0`). -/
def BoundedMassSmall : Prop := ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → BoundedMass g

/-- `Zs(a)` is of the order `log(1/a)^{1/3}`, from above and below. -/
def OneThird (Zs : ℝ → ℝ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), c * Real.log (1 / a) ^ (1 / 3 : ℝ) ≤ Zs a ∧ Zs a ≤ C * Real.log (1 / a) ^ (1 / 3 : ℝ)

/-- The fields converge to `√r` times the free field of mass `M²` on the sphere: for a smooth `h = (-∇² + M²) F` with `F` smooth, the average against `h` converges in law to a centred Gaussian variable of variance
`r ∫ F h = r (h, (-∇² + M²)⁻¹ h)`.  For `M² > 0` every smooth `h` is of this form (`Solvable`).  Since `h` may be any linear combination, this contains the joint laws. -/
def FreeLimit (r M2 : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∀ (F H : R5 → ℝ) (h : C(S4, ℝ)), ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) → (∀ p : S4, H p = -sphLap F p + M2 * F p) →
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * ∫ p : S4, F p * h p ∂area) / 2)))

/-- For every `M² > 0` the equation `(-∇² + M²) F = H` on the sphere has a smooth solution for every smooth `H`. -/
def Solvable : Prop := ∀ M2 : ℝ, 0 < M2 → ∀ H : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) H → ∃ F : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ p : S4, H p = -sphLap F p + M2 * F p

/-- **Which bare mass gives which physical mass**, in the infinite lattice model at one coupling `g` and the critical `b`, with the field strength `r`.  There is a scale `Zs(a) ≍ log(1/a)^{1/3}` such that, for `a_n → 0`,
`t_n ≥ 0` and all states `σ_n` of the model with the bare mass `2 - t_n`:

* `law`: if `t_n / Zs(a_n) → τ < 1`, the limit is the free field of mass `M² = 2(1-τ)`;
* `conv`: conversely, if the second moment of the average over the whole sphere converges to the value `r (8π²/3)/M²` of a free field of some mass `M² > 0`, then `M² ≤ 2` and `t_n/Zs(a_n) → 1 - M²/2`;
* `reach`: every `M² ∈ (0, 2]` is reached, along every `a_n → 0`, with `t_n = (1 - M²/2) Zs(a_n)`.

So the bare mass is renormalised multiplicatively by a factor of the order `log(1/a)^{-1/3}`: `2 - M² = 2 t/Zs(a)`.  The exponent `1/3` is the one of the mass operator `φ²` of the model with one component.

*What is not said*: the limit `Zs(a)/log(1/a)^{1/3}` is not shown to exist here, only bounds above and below (`Soft.MassConst` gives this law with the scale exactly `A log(1/a)^{1/3}`); masses `M² > 2` (that is `t_n → -∞`) are not covered here, see `LargeMassAt`; `τ ≥ 1` is not covered either.  There the average over the sphere has to be
rescaled; this is the subject of `FixedCoupling` (`bx_Case2`: after division by the standard deviation the limit is Gaussian; `bx_Case3`, the light window: it is not Gaussian). -/
structure MassLawAt (g b r : ℝ) (Zs : ℝ → ℝ) : Prop where
  third : OneThird Zs
  law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ
  conv : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (M2 : ℝ), 0 < M2 → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    Tendsto (fun n => ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * (8 * Real.pi ^ 2 / 3) / M2)) → M2 ≤ 2 ∧ Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2))
  reach : ∀ M2 : ℝ, 0 < M2 → M2 ≤ 2 → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 ≤ t n) ∧ (∀ᶠ n in atTop, t n = (1 - M2 / 2) * Zs (a n)) ∧
    (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) ∧ FreeLimit r M2 a σ

/-- **The mass law and the bounded masses together**, with the same field strength `r = 1 + O(g)`, for every small fixed bare coupling. -/
def MassLaw : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ (r : ℝ) (Zs : ℝ → ℝ), 0 < r ∧ |r - 1| ≤ C * g ∧ MassLawAt g b r Zs ∧ BoundedMassAt g b r

/-- The average of the field over the whole sphere converges in law to the one of `√r` times the free field of mass `M²`, which is a centred Gaussian variable of variance `r (8π²/3) / M²`; the second moments converge too.
This is `FreeLimit` for constant `F` only. -/
def ZeroModeLimit (r M2 : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  (∀ c : ℝ, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((c * (a n ^ 3 * sphField (a n) 1 φ) : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(c ^ 2 * (r * (8 * Real.pi ^ 2 / 3) / M2)) / 2)))) ∧
  Tendsto (fun n => ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * (8 * Real.pi ^ 2 / 3) / M2))

/-- **Masses above the conformal one**: bare masses `2 - t_n` with `t_n ≤ 0`, also `t_n → -∞` at the rate `Zs(a_n)`.  For `a_n → 0`, `t_n ≤ 0` and all states `σ_n`:

* `gauss`: for every sequence `t_n ≤ 0`, with no bound, the average against every continuous `h` is asymptotically Gaussian: its characteristic function minus the one of the centred Gaussian variable with the same variance tends
  to `0`;
* `law`: if `t_n / Zs(a_n) → τ` with `-3/2 < τ ≤ 0`, the limit is the free field of mass `M² = 2(1-τ)`, so `2 ≤ M² < 5`, for every smooth test function (`FreeLimit`); for the average over the whole sphere the second moment
  converges too (`ZeroModeLimit`).  This range contains `M² = 9/4`, where the free field on de Sitter space changes
  from the complementary to the principal series;
* `conv`: conversely, if the second moment of this average converges to the value of a free field of mass `M² < 5`, then `M² ≥ 2` and `t_n/Zs(a_n) → 1 - M²/2`;
* `reach`: every `M² ∈ [2, 5)` is reached, along every `a_n → 0`, with `t_n = (1 - M²/2) Zs(a_n)`.

*What is not said*: `law` is about smooth test functions; for a merely continuous `h` only `gauss` is stated here (for bounded `t_n` see `BoundedMassAt`).  If the variance tends to `0`, `gauss` only says that the average does.
The bound `-3/2 < τ` comes from the range in which the flow is controlled; the limit is not identified here for `M² ≥ 5`; see `HeavyStatement.lean` for all `M² > 0`.  No rates are stated. -/
structure LargeMassAt (g b r : ℝ) (Zs : ℝ → ℝ) : Prop where
  gauss : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) → ∀ h : C(S4, ℝ),
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ)) -
      (Real.exp (-(∫ φ, (a n ^ 3 * sphField (a n) h φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2) : ℂ)) atTop (𝓝 0)
  law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    -(3 / 2) < τ → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ
  conv : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (M2 : ℝ), 0 < M2 → M2 < 5 → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) →
    (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    Tendsto (fun n => ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * (8 * Real.pi ^ 2 / 3) / M2)) → 2 ≤ M2 ∧ Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2))
  reach : ∀ M2 : ℝ, 2 ≤ M2 → M2 < 5 → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, t n ≤ 0) ∧ (∀ᶠ n in atTop, t n = (1 - M2 / 2) * Zs (a n)) ∧
    (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) ∧ FreeLimit r M2 a σ ∧ ZeroModeLimit r M2 a σ

/-- **All masses `0 < M² < 5` with one field strength and one scale**: `MassLawAt` for `t_n ≥ 0`, `LargeMassAt` for `t_n ≤ 0`, and the bounded masses, with the same `r = 1 + O(g)` and the same `Zs`, for every small fixed bare coupling.
In the whole range `0 < M² < 5` the limit is identified for every smooth test function (`FreeLimit`, `Solvable`). -/
def FullMassLaw : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ (r : ℝ) (Zs : ℝ → ℝ), 0 < r ∧ |r - 1| ≤ C * g ∧ MassLawAt g b r Zs ∧ LargeMassAt g b r Zs ∧ BoundedMassAt g b r
end RealTime.Mass
