import FixedCoupling.RgVal1
import FixedCoupling.RgAuBridge
/-!
# The claim in the words of an independent restatement

`RgAuStatement.lean` states the claim with Mathlib only. It was written from the text of the draft before the author of that file had read the project's
definitions. Here the theorem `Rg.main_claimV` is carried over by the bridge `RgAu.bridge`.
-/
namespace RgAu
/-- **The claim of `notes/small_coupling_revised.tex`, stated with Mathlib only.** No hypotheses. -/
theorem main_claim : MainClaim := bridge Rg.main_claimV
end RgAu
