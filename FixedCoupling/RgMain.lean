import FixedCoupling.RgMainOf
import FixedCoupling.RgSmaB1
import FixedCoupling.RgSmaB14
import FixedCoupling.RgSmaC9
import FixedCoupling.RgSmbA26
import FixedCoupling.RgSmbB23
import FixedCoupling.RgSmcB19
import FixedCoupling.RgSmcC37
import FixedCoupling.RgSmcC66
/-!
# The main claim

`sm_Parts` is proved package by package; with `mainOf_parts` this gives `sh_MainClaim` without hypotheses. What the claim says is in `RgShDef.lean` and `RgBxDef.lean`.
-/
namespace Rg
/-- The eight statements: the coarse field and its propagator (P1, P2), size and decay (P3, P4), estimates and equations for moments (P5 to P8). -/
theorem main_parts : sm_Parts := ⟨sma_P1, sma_P2, sma_P3, smb_P4, smb_P5, smc_P6, smc_P7, smc_P8⟩
/-- **The main claim of `notes/small_coupling_revised.tex`**, in the form `sh_MainClaim`. -/
theorem main_claim : sh_MainClaim := mainOf_parts main_parts
end Rg
