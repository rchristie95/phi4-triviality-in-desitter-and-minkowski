import RealTime.SoftLawStatement
import RealTime.HeavyStatement
/-!
# The constant of the mass renormalisation at a small fixed bare coupling: the statement

Model and conventions as in `RealTime/MassStatement.lean`, `RealTime/HeavyStatement.lean` and `RealTime/SoftLawStatement.lean`: the critical lattice `φ⁴` model on `ℤ⁴` with a small **fixed** bare coupling `g` (the quartic term is `(g/4) φ⁴`),
nearest neighbour coupling `1`, spacing `a → 0`.  There the mass renormalisation `Zs(a)` is only known to be between two multiples of `log(1/a)^{1/3}`.  `MassConst` says that it can be taken to be **exactly** `A log(1/a)^{1/3}`, with a number
`A = A(g) > 0`.
-/
open MeasureTheory Filter Topology
namespace RealTime.Soft
open FlatTriviality

/-- `A log(1/a)^{1/3}`. -/
noncomputable def logScale (A a : ℝ) : ℝ := A * Real.log (1 / a) ^ (1 / 3 : ℝ)

/-- **The mass law with an explicit mass renormalisation**, for every small fixed bare coupling `g`.  There are the field strength `r = 1 + O(g)` of the critical flat model (`FlatLimit`) and a constant `A > 0`, both depending only on `g`, such that:

* the bare mass `2 - t_n` on the sphere `S⁴` gives the free field of mass `M² = 2 - 2 lim t_n / (A log(1/a_n)^{1/3})`, in all the senses of `Heavy.AllMassAt`, `Mass.MassLawAt` and `Mass.LargeMassAt`: for every `M² > 0`, with the converse, and with
  `t_n = (1 - M²/2) A log(1/a_n)^{1/3}` for large `n` in the clauses `reach`; the bounded bare masses have the same `r` (`BoundedMassAt`);
* the mass term `½ a² (A/2) log(1/a)^{1/3} ∑_x V(a x) φ_x²` gives the free field with covariance `(-Δ + V)⁻¹` on `ℝ⁴`, for every smooth `V ≥ 0` with compact support (`SoftLawAt`).  The factor `1/2` is there since in the first item `t` is compared with `M²/2`;
* `A` is determined by the model: **every** scale `Zs` for which the mass law `AllMassAt` holds, with any field strength `r' > 0`, has `r' = r` and `Zs(a) / log(1/a)^{1/3} → A`.  In particular this is so for the scale in `Heavy.AllMassLaw`;
* as `g → 0`, `A(g) = 2 (9 g / (8π²))^{1/3} (1 + O(g (1 + |log g|)))`.

*What is not said*: no rate for the limits `a → 0`; the uniqueness of the scale is stated for the mass law on the sphere, not for `SoftLawAt`; no formula for `A(g)` beyond the leading order; nothing for `t_n / (A log^{1/3}) → τ ≥ 1`; and for `V` what is said in `RealTime/SoftLawStatement.lean`. -/
def MassConst : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → (∃! b, Critical (phiSpin (g / 4) b) 1) ∧ ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ r A : ℝ, 0 < r ∧ |r - 1| ≤ C * g ∧ 0 < A ∧ |A / (2 * (9 * g / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) - 1| ≤ C * (g * (1 + |Real.log g|)) ∧
    FlatLimit g b r ∧ Heavy.AllMassAt g b r (logScale A) ∧ Mass.MassLawAt g b r (logScale A) ∧ Mass.LargeMassAt g b r (logScale A) ∧ BoundedMassAt g b r ∧ SoftLawAt g b r (logScale (A / 2)) ∧
    ∀ (r' : ℝ) (Zs : ℝ → ℝ), 0 < r' → Heavy.AllMassAt g b r' Zs → r' = r ∧ Tendsto (fun a => Zs a / Real.log (1 / a) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 A)

end RealTime.Soft
