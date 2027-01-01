import RealTime.DsMThDefs

/-!
# The massless limit of the field on de Sitter space: definitions
-/

open FlatTriviality

namespace RealTime.DsM

/-- The finite part of the two-point function of a light field as `M² → 0`, as a function of `b = X·Y`: `(8π²)⁻¹ (1/(1 - b) - log((1 - b)/2) - 7/3)`. -/
noncomputable def W0 (b : ℂ) : ℂ := (1 / (1 - b) - Complex.log ((1 - b) / 2) - 7 / 3) / (8 * Real.pi ^ 2)

/-- `2r Re (W0(V·V̄) - W0(V_s·V̄))`, where `V_s` is the point `V` moved by the time `s` of the observer `Λ`. -/
noncomputable def Th.spread (r : ℝ) (Λ : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → ℂ) (s : ℝ) : ℝ :=
  2 * r * (W0 (formC .dS V (bar V)) - W0 (formC .dS (mv (Th.time Λ s) V) (bar V))).re

end RealTime.DsM
