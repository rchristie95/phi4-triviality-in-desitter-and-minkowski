module

public import DSTriviality.StatementUnif
public import DSTriviality.UnifSmall
public import DSTriviality.BridgeRight

/-!
# Bounds with common constants: the proof

`unif_bounds`: the statement of `StatementUnif.lean`, from `facts_unif`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat

lemma nrm_norm (x : Site) : (nrm x : ℝ) = ‖x‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_)
  · have : (nrm x : ℕ) ≤ ⌊‖x‖⌋₊ := nrm_le.2 fun i => Nat.le_floor (by
      have := norm_le_pi_norm x i
      rwa [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)] at this)
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (norm_nonneg _))
  · rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    exact Nat.cast_le.2 (nrm_le.1 le_rfl i)

/-- **Bounds on the critical two-point function with constants common to all models.** -/
theorem unif_bounds : UnifBounds := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, -, h2, -, -, F⟩ := facts_unif
  have key : ∀ (ρ' : Measure ℝ) (J : ℝ) (g : Site → ℝ), Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc ρ') (fun x => (SS ρ' (Jc ρ') x).toReal) → J = Jc ρ' → (∀ x, g x = (SS ρ' (Jc ρ') x).toReal) →
      1 / 8 ≤ J * g 0 ∧ J * g 0 ≤ C₁ ∧ ∀ x : Site, x ≠ 0 → c₂ / ‖x‖ ^ 3 ≤ J * g x ∧ J * g x ≤ C₁ / ‖x‖ ^ 2 := by
    rintro ρ' _ g G rfl e
    simp only [e, ← nrm_norm]
    exact ⟨G.crit.C10, G.C1', fun x hx => ⟨G.C2 x hx, G.C1 x hx⟩⟩
  refine ⟨C₁, c₂, h2, fun ρ h => ?_⟩
  rcases h with rfl | ⟨l, b, hl, rfl⟩
  · have ci := crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising
    refine ⟨⟨_, (ci _).2 rfl⟩, fun J g hJ hg => ?_⟩
    have e := (ci J).1 hJ
    refine key (Spin.ising 1) J g (F (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising) e fun x => ?_
    rw [e] at hg
    exact tendsto_nhds_unique (hg x) (two_point (Spin.ising_law 1) fin_ising _ x)
  · refine ⟨⟨_, (crit_phi_eq hl b _).2 rfl⟩, fun J g hJ hg => ?_⟩
    have e := (crit_phi_eq hl b J).1 hJ
    refine key (GS.nphi l (2 * b)) J g (F (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)) e fun x => ?_
    rw [e] at hg
    have := tendsto_nhds_unique (hg x) (two_phi hl b _ (NNReal.coe_nonneg _) x)
    rwa [Real.toNNReal_coe] at this

end FlatTriviality
