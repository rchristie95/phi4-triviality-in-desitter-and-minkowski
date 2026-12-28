import FixedCoupling.RgSmGl
import FixedCoupling.RgCrFin
import FixedCoupling.RgCrG2
import FixedCoupling.RgFlD3
import FixedCoupling.RgFlP14
import FixedCoupling.RgLsA48
import FixedCoupling.RgBxS15
/-!
# What is left of the main claim

The glue theorem `sm_main`, applied to everything that is proved: the critical flow, the flow with the mass term, the last cluster step and the comparison with
the torus. The one remaining hypothesis is `sm_Parts`, the eight packages of moment equations. They are proved in `RgSma*.lean`, `RgSmb*.lean`, `RgSmc*.lean` and
put together in `RgMain.lean`.
-/
namespace Rg
/-- The main claim follows from the moment equations `sm_Parts` alone. -/
theorem mainOf_parts : sm_Parts → sh_MainClaim :=
  sm_main crE_crit_a crF_c crF_lim crG_asy flD_OutThm flP_prod lsA_LastThm bxS_boxShort
end Rg
