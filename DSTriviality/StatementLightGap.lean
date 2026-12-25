module

public import DSTriviality.StatementFlatFree
public import DSTriviality.StatementSpherePaper

/-!
# Theorem `thm:lightgap`: weak couplings with `λ log^{3/2} → 0`

The bare coupling is `λ = l/J²` (part (a)) or `4l/J²` (part (b)), and `J` is the critical coupling of the flat `φ⁴` model.

*Part (a)*, `GapFlat`.  `IsFree h` says that `h` is the propagator `C₀` of the free massless field on `ℤ⁴`: `-Δh = δ₀`, and `h → 0` at infinity.  There is exactly one such function, and it is positive.  The critical two-point function,
in units with kinetic coefficient one, divided by `C₀`, is close to one **for all** `x` with `max_i |x_i| ≤ H`, if `λ² (1 + log(1 + H))³` is small, uniformly in all critical `φ⁴` models.

*Part (b)*, `GapLight`.  All statements of `LightPaper` hold for the sequences `SeqInf`, whose only condition on the size of the coupling is `λ log^{3/2}(1 + 1/a) → 0`.  For each sequence `a_n → 0` there are such models with `λ log² → ∞`.

**What is not said.**
* The bare coupling tends to zero.  Nothing at a fixed coupling, and nothing about the other modes for couplings that vanish like `1/log^{3/2}` or more slowly.
* No rate.  Ising spins are not covered.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `h` is the free massless propagator on `ℤ⁴`. -/
def IsFree (h : Site → ℝ) : Prop :=
  (∀ x, 8 * h x - ∑ i, (h (x + Pi.single i 1) + h (x - Pi.single i 1)) = if x = 0 then 1 else 0) ∧ Tendsto h cofinite (𝓝 0)

/-- **Part (a).** -/
def GapFlat : Prop := (∃! h, IsFree h) ∧ ∀ h, IsFree h → (∀ x, 0 < h x) ∧
  ∀ η : ℝ, 0 < η → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ l b J H : ℝ, 0 < l → Critical (phiSpin l b) J → (l / J ^ 2) ^ 2 * (1 + Real.log (1 + H)) ^ 3 ≤ κ₀ →
    ∀ g : Site → ℝ, TwoPoint (phiSpin l b) J g → ∀ x : Site, (∀ i, |(x i : ℝ)| ≤ H) → |J * g x / h x - 1| ≤ η

/-- **Part (b).** -/
def GapLight : Prop := LightPaper ∧
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ l b J, SeqInf l b J a ∧ Tendsto (fun n => l n / J n ^ 2 * Real.log (1 / a n) ^ 2) atTop atTop

/-- **Theorem `thm:lightgap`.** -/
def LightGap : Prop := GapFlat ∧ GapLight

end FlatTriviality
