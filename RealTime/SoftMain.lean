import RealTime.SoftLe
import RealTime.SoftMassMain
/-!
# Soft walls and the wall: the main theorems

Statements: `RealTime/SoftLawStatement.lean`, `RealTime/SoftStatement.lean`, `RealTime/WallStatement.lean`, `RealTime/SoftMassStatement.lean`.  Nothing is assumed.

* `RealTime.Soft.soft_law : SoftLaw`: the scaling limit of the critical model at a small fixed bare coupling with the mass term `½ a² Zs(a) ∑ V(a x) φ_x²` is `√r` times the free field with covariance `(-Δ + V)⁻¹`, for every smooth compactly supported `V ≥ 0`.
* `RealTime.Soft.half_upper : HalfUpper`: the upper bound by the Dirichlet Green function for the critical half-space model.
* `RealTime.Soft.wall_free : Wall.WallFree`: with the lower bound of `RealTime/WallSoft.lean`, the scaling limit of the critical half-space model.
* `RealTime.Soft.mass_const : MassConst`: the mass renormalisation can be taken to be `A(g) log(1/a)^{1/3}`, in the mass law on the sphere for every `M² > 0` and (with `A/2`) for soft walls; `A(g)` is unique and `A(g) = 2 (9 g / (8π²))^{1/3} (1 + O(g (1 + |log g|)))`.
-/
namespace RealTime.Soft

/-- The three results together. -/
theorem soft_main : SoftLaw ∧ HalfUpper ∧ Wall.WallFree := ⟨soft_law, half_upper, wall_free⟩

/-- All four results. -/
theorem soft_all : SoftLaw ∧ HalfUpper ∧ Wall.WallFree ∧ MassConst := ⟨soft_law, half_upper, wall_free, mass_const⟩

end RealTime.Soft
