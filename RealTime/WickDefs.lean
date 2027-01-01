import Mathlib

/-!
# Pairings and connected functions: definitions

* `pairSum c s`: the sum over all pairings of the finite set `s` of the products of `c i j` over the pairs `{i, j}`, `i < j` (the right side of Wick's theorem).
* `Connected W T`: `T` are the connected (truncated) parts of the functions `W`.
-/

open scoped InnerProductSpace

namespace RealTime.Wick

/-- For a pair `b = {i, j}` with `i < j` this is `c i j`. -/
def pairVal {ι : Type*} [LinearOrder ι] (c : ι → ι → ℂ) (b : Finset ι) : ℂ := ∑ i ∈ b, ∑ j ∈ b, if i < j then c i j else 0

/-- **The sum over all pairings** of `s`, that is, over all partitions of `s` into sets `b` with two elements, of the products `∏ c i j` over the pairs `b = {i, j}`, `i < j`.
It is `1` for the empty set and `0` if `s` has an odd number of elements (`pairSum_odd`). -/
def pairSum {ι : Type*} [LinearOrder ι] (c : ι → ι → ℂ) (s : Finset ι) : ℂ :=
  ∑ π : Finpartition s with ∀ b ∈ π.parts, b.card = 2, ∏ b ∈ π.parts, pairVal c b

/-- `T` are the **connected functions** of `W`: `W s` is the sum over all partitions of `s` of the products of `T b` over the parts `b`. -/
def Connected {ι : Type*} [DecidableEq ι] (W T : Finset ι → ℂ) : Prop := ∀ s, W s = ∑ π : Finpartition s, ∏ b ∈ π.parts, T b

end RealTime.Wick
