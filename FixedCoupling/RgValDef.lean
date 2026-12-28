import FixedCoupling.RgShDef
/-!
# The main claim with the values of `r` and `cg`: the statement

`cg = 8π²/(9 r²)`, and `r` is identified by the critical model of flat space: without the mass term (`t = 0`) Case 1 holds with `M² = 2`, so `S → r 𝗏/2`.
The left side of this limit does not contain `r`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg
/-- The main claim with the values of `r` and `cg`. -/
def sh_MainClaimV : Prop := ∃ ls : ℝ, 0 < ls ∧ ∃ Cr : ℝ, ∀ l, 0 < l → l ≤ ls →
  (∃! b, Critical (phiSpin (l / 4) b) 1) ∧ ∀ b, Critical (phiSpin (l / 4) b) 1 → ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ sh_MainAt l b r (8 * Real.pi ^ 2 / 9 / r ^ 2) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, bx_IsSt l b (a n) 0 (σ n)) →
      bx_Case1 r 2 fun n => bx_latSys (a n) (σ n)
end Rg
