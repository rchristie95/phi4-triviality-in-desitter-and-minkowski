import RealTime.ScaleLogPaper
import FixedCoupling.RgVal1
import DSTriviality.AdSGreen
import DSTriviality.BridgeSphere
import DSTriviality.BridgeCurved
import DSTriviality.BridgeLorentz

/-!
# Main theorems: no exceptional scales at small fixed bare coupling
-/

namespace RealTime.Scale

open FlatTriviality

/-- **No exceptional scales**: for small fixed `l` all limits at the critical point hold along every sequence of spacings, with the field strength `r ≤ 1`, `r → 1` as `l → 0`. -/
theorem no_exceptional_scales : NoExceptionalScales := no_exceptional_of Rg.main_claimV

/-- **Weakly coupled critical models that change with the spacing** have the free scaling limits with field strength one, along every sequence of scales. -/
theorem weak_coupling : WeakCoupling := weak_coupling_of (rg_prof Rg.main_claimV)

/-- **Light fields with one logarithm**: the bare masses tend to zero. -/
theorem light_log_zero : LightLogZero := light_log_zero_of (rg_prof Rg.main_claimV)

/-- **Theorem `thm:lightlog`**, with the lowest mode in the average: the bare masses tend to zero, and the eigenvalue of the lowest mode tends to `1/2`. -/
theorem light_log_paper_zero : LightLogPaperZero := light_log_paper_of (rg_prof Rg.main_claimV)

/-- **The continuum limit along every sequence of spacings, and its real-time theories.** -/
theorem every_scale_real_time : EveryScaleRealTime :=
  ⟨no_exceptional_scales, weak_coupling, constants_of Rg.bx_area, massless_free, minkowski_free, conformal_field, de_sitter_free, greens, anti_de_sitter_free⟩

end RealTime.Scale
