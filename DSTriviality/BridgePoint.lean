module

public import DSTriviality.StatementPoint
public import DSTriviality.PointLim
public import DSTriviality.Strict

/-!
# The critical two-point function point by point

`point_ising`, `point_phi`: the statement `PointLimit` of `StatementPoint.lean`, for Ising spins and for all `φ⁴` models with `l > 0`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat

lemma point_crit {ρ : Measure ℝ} (hρ : Spin.Law ρ) (hL : GS.LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) (hD : DCPLaw ρ) :
    ∃ E : Set ℕ, Thin E ∧ ∀ g : Site → ℝ, TwoPoint ρ (Jc ρ) g → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
      (∀ n, 0 < g (onAxis (L n))) ∧ ∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) →
        Tendsto (fun n => g (x n) / g (onAxis (L n))) atTop (𝓝 (1 / ∑ j, u j ^ 2)) := by
  obtain ⟨E, thin, H⟩ := crit_blocks hρ hL fin bd hD
  refine ⟨E, thin, fun g hg L hL' hE => ?_⟩
  have e : g = GJ ρ (Jc ρ) := funext fun x => tendsto_nhds_unique (hg x) (two_point hρ fin (Jc ρ) x)
  subst e
  obtain ⟨N, N0, hN⟩ := H L hL' hE
  refine ⟨fun n => GJ_pos hρ hL fin bd _, fun x u u0 hx => ?_⟩
  have M : Mon (GJ ρ (Jc ρ)) := mon_of hρ (fin _)
  have a := point_lim M hL' N0 hN u0 hx
  have b := point_lim M hL' N0 hN (x := fun n => onAxis (L n)) (u := fun j => if j = 0 then 1 else 0) (fun h => by simpa using congrFun h 0) fun j => by
    by_cases h : j = 0
    · subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hL'.eventually_gt_atTop 0] with n hn
      have : (L n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [onAxis, this]
    · simp [onAxis, h]
  have s1 : ∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by simp
  rw [s1] at b
  have pi0 := Real.pi_pos
  have c := a.div b (by positivity)
  have v : 1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2) / (1 / (4 * Real.pi ^ 2 * 1)) = 1 / ∑ j, u j ^ 2 := by
    rw [mul_one, div_div_eq_mul_div, div_one, one_div_mul_eq_div, div_mul_cancel_left₀ (by positivity), one_div]
  rw [v] at c
  refine c.congr' ?_
  filter_upwards [hL'.eventually_gt_atTop 0] with n hn
  have L0 : (L n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have p := (GJ_pos hρ hL fin bd (onAxis (L n))).ne'
  have q := (N0 n).ne'
  simp only [Pi.div_apply]
  field_simp

/-- **Ising spins.** -/
theorem point_ising : PointLimit isingSpin := by
  have ci := crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising
  obtain ⟨E, thin, H⟩ := point_crit (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising dcp_ising
  refine ⟨⟨_, (ci _).2 rfl⟩, E, thin, fun J hJ => ?_⟩
  obtain rfl := (ci J).1 hJ
  exact H

/-- **`φ⁴` models**, for every strength `l > 0` of the interaction. -/
theorem point_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : PointLimit (phiSpin l b) := by
  obtain ⟨E, thin, H⟩ := point_crit (GS.nphi_law hl) (GS.lieb_phi hl (2 * b)) (fin_phi hl _) (bdd_phi hl _) (dcp_phi hl _)
  refine ⟨⟨_, (crit_phi_eq hl b _).2 rfl⟩, E, thin, fun J hJ g hg => H g ?_⟩
  obtain rfl := (crit_phi_eq hl b J).1 hJ
  unfold TwoPoint at hg ⊢
  simpa only [gibbs_phi hl b] using hg

end FlatTriviality
