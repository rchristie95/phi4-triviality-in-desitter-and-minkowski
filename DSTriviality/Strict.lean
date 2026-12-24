module

public import DSTriviality.StatementStrict
public import DSTriviality.BridgeRight

/-!
# The critical coupling increases strictly with the mass

At the critical coupling of the mass `μ` the susceptibility of the mass `μ + s` is finite for `0 < s ≤ 1` (`phi_fam`, from the growth inequality on tori and the infrared bound), and at its
own critical coupling the susceptibility is infinite.  So the two critical couplings differ.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open GS
open Spin (Law)

/-- The susceptibility is infinite at the critical coupling. -/
lemma Jc_inf {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) : ∑' x, SS ρ (Jc ρ) x = ∞ := by
  by_contra h
  obtain ⟨r, hr⟩ := Y_zero hρ h (ε := 1 / 2) (by norm_num)
  linarith [one_le_Y hρ hL fin bd r]

variable {l : ℝ}

lemma Jc_mono (hl : 0 < l) {m m' : ℝ} (h : m ≤ m') : Jc (nphi l m) ≤ Jc (nphi l m') :=
  csSup_le_csSup (bdd_phi hl m') ⟨0, lt_Jc (nphi_law hl) (lieb_phi hl m) (fin_phi hl m) (bdd_phi hl m) (Jc_pos (nphi_law hl) (lieb_phi hl m) (fin_phi hl m) (bdd_phi hl m))⟩ fun J hJ => ne_top_of_le_ne_top hJ (_root_.tsum_le_tsum fun x => SS_mass hl h J x)

/-- **The critical coupling increases strictly with the mass.** -/
theorem Jc_strict (hl : 0 < l) : StrictMono fun m => Jc (nphi l m) := fun m m' h => by
  obtain ⟨K, A, -, -, F, -⟩ := phi_fam hl m
  have s0 : 0 < min (m' - m) 1 := lt_min (sub_pos.2 h) one_pos
  have f := F.sum _ ⟨s0, min_le_right _ _⟩
  refine lt_of_lt_of_le (lt_of_le_of_ne (Jc_mono hl (le_add_of_nonneg_right s0.le)) fun e => f ?_) (Jc_mono hl (m := m + min (m' - m) 1) (by linarith [min_le_left (m' - m) 1]))
  change ∑' x, SS (nphi l (m + min (m' - m) 1)) (Jc (nphi l m)) x = ∞
  rw [show Jc (nphi l m) = _ from e]
  exact Jc_inf (nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)

end DSTriviality.Flat

namespace FlatTriviality

open DSTriviality DSTriviality.Flat

/-- **Lemma `lem:strict` of the paper.** -/
theorem strict_mass {l : ℝ} (hl : 0 < l) : StrictMass l := fun b b' J J' h hJ hJ' => by
  rw [crit_phi_eq hl] at hJ hJ'
  rw [hJ, hJ']
  exact_mod_cast Jc_strict hl (show 2 * b < 2 * b' by linarith)

lemma not_sub {ρ : Measure ℝ} (hρ : Spin.Law ρ) (h : ∑' x, SS ρ (Jc ρ) x = ∞) : ¬ Subcrit ρ (Jc ρ) := fun k => sub_of hρ _ k h

/-- The susceptibility is infinite at the critical coupling, for Ising spins. -/
theorem inf_ising : CritInfinite isingSpin := fun J hJ => by
  obtain rfl := (crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising J).1 hJ
  exact not_sub (Spin.ising_law 1) (Jc_inf (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising)

/-- The susceptibility is infinite at the critical coupling, for `φ⁴`. -/
theorem inf_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : CritInfinite (phiSpin l b) := fun J hJ => by
  obtain rfl := (crit_phi_eq hl b J).1 hJ
  have := not_sub (GS.nphi_law hl) (Jc_inf (GS.nphi_law hl) (GS.lieb_phi hl (2 * b)) (fin_phi hl _) (bdd_phi hl _))
  unfold Subcrit at this ⊢
  simpa only [gibbs_phi hl b] using this

end FlatTriviality
