import FixedCoupling.RgCrL12
import FixedCoupling.RgCrC5
import FixedCoupling.RgCrB11
import FixedCoupling.RgCrE12
/-!
# The critical flow: all statements of `RgCrDef2.lean`, without hypotheses

`crit_a` (existence) is `crE_crit_a`, `crit_b` (two-point function at the lowest momenta) is `crB_b`. Here the conditional theorems `crC_main` and `crL_lim`
are applied to them. Everything is on tori of side `L^N`, for masses `0 ≤ m² ≤ L^(-2N)`; there is no statement on `ℤ⁴` or at a fixed positive mass.
-/
namespace Rg
/-- The critical site mass of the lattice is the start of the flow, up to `C N³ L^(-2N)`. -/
theorem crF_c : crit_c := crC_main crB_b
/-- The start of the flow converges as `N → ∞`, with a limit that does not depend on `σ`. -/
theorem crF_lim : crit_lim := crL_lim crE_crit_a crB_b crF_c
end Rg
