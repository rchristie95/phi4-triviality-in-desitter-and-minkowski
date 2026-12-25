module

public import DSTriviality.StatementFlatFree
public import DSTriviality.MomFlat
public import DSTriviality.BridgeSmall
public import DSTriviality.PhiBound

/-!
# The statement `FlatFree` from `flat_pt3`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS DSTriviality.Exit

namespace FlatTriviality

theorem flat_free : FlatFree := fun η η0 => by
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨r₀, κ0, r0, k0, h⟩ := Mom.flat_pt3 I η0
  refine ⟨r₀, κ0, r0, k0, fun l b J H hl hc hs g hg x hr hH => ?_⟩
  obtain ⟨e1, e2⟩ := crit_eq hl hc
  have G : g x = GJ (nphi l (2 * b)) (Jc (nphi l (2 * b))) x := by
    refine tendsto_nhds_unique (hg x) ((two_point (nphi_law (mu := 2 * b) hl) (fin_phi hl _) (Jc (nphi l (2 * b))) x).congr fun n => ?_)
    rw [gibbs_phi hl b, ← e1]
  obtain ⟨i, hi⟩ := hr
  have a1 : ∀ j, |(x j : ℝ)| = ((x j).natAbs : ℝ) := fun j => by rw [Nat.cast_natAbs, Int.cast_abs]
  have low : r₀ ≤ nrm x := hi.trans (by rw [a1]; exact_mod_cast le_nrm x i)
  have up : (nrm x : ℝ) ≤ H := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => (x j).natAbs
    have : nrm x = (x j).natAbs := hj
    rw [this, ← a1]; exact hH j
  have k := h (l := l) (mu := 2 * b) (H := H) hl (by rw [← e1]; exact hs) x low up
  have e : g0 l (2 * b) (Jc (nphi l (2 * b))) x * sq2 x = (∑ i, (x i : ℝ) ^ 2) * (J * g x) := by
    unfold g0 sq2; rw [← e1, G]; ring
  rwa [e, ← mul_assoc] at k

end FlatTriviality
