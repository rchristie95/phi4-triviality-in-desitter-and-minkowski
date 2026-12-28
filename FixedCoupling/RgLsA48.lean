import FixedCoupling.RgLsA47
import FixedCoupling.RgLsB24
/-!
Package S4b, the two halves together: `sh_LastThm`. (`lsB_main` is the second half, files RgLsB*.)
-/
namespace Rg
/-- The hypothesis of the second half. -/
theorem lsA_StepThm : lsB_StepThm := lsA_LastStep
/-- **The last step.** -/
theorem lsA_LastThm : sh_LastThm := lsB_main lsA_StepThm
end Rg
