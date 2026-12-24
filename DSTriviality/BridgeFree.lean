module

public import DSTriviality.StatementFree
public import DSTriviality.RCrit
public import DSTriviality.DomState

/-!
# Free boxes above the critical coupling: the statement of `StatementFree.lean`
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat

/-- The second moment of the sum over the box. -/
lemma gibbs_SM {ρ : Measure ℝ} (hρ : Spin.Law ρ) (J : ℝ≥0) (n : ℕ) : gibbs ρ J (cube n) (fun φ => (∑ x ∈ cube n, φ x) ^ 2) = SM ρ J (zb n) := by
  rw [cube_eq, ← gibbs_ev ρ J (zb n) (fl J) fun _ _ => rfl]
  have e : (fun φ : {x // x ∈ zb n} → ℝ => (∑ x ∈ zb n, if h : x ∈ zb n then φ ⟨x, h⟩ else 0) ^ 2) = fun φ => (∑ x, (1 : ℝ) * φ x) ^ 2 := by
    ext φ
    rw [← sum_coe_sort (zb n)]
    simp only [Subtype.coe_eta, coe_mem, dite_true, one_mul]
  refine (congrArg _ e).trans ((Dom.ev_two hρ _ _).trans ?_)
  simp only [one_mul]
  unfold SM
  rw [← sum_coe_sort (zb n)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort (zb n)]
  exact sum_congr rfl fun y _ => (gV_sub x y).symm

lemma grow_of {ρ : Measure ℝ} (hρ : Spin.Law ρ) {J : ℝ≥0} (h : ∀ K : ℝ, ∀ᶠ r : ℕ in atTop, K * (r : ℝ) ^ 6 ≤ SM ρ J (zb r)) :
    Tendsto (fun n : ℕ => gibbs ρ J (cube n) (fun φ => (∑ x ∈ cube n, φ x) ^ 2) / (n : ℝ) ^ 6) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h K, eventually_ge_atTop 1] with n hn n1
  have : (0 : ℝ) < n := by exact_mod_cast n1
  rw [gibbs_SM hρ, le_div_iff₀ (by positivity)]
  exact hn

/-- **Ising spins.** -/
theorem free_growth_ising : FreeGrowth isingSpin := fun Jc' J h hJ => by
  obtain rfl := (crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising Jc').1 h
  lift J to ℝ≥0 using (NNReal.coe_nonneg _).trans hJ.le
  exact grow_of (Spin.ising_law 1) (free_super (Spin.ising_law 1) GS.lieb_ising dcp_ising refl_ising GS.wick_ising fin_ising bdd_ising (by exact_mod_cast hJ))

/-- **`φ⁴` spins.** -/
theorem free_growth_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : FreeGrowth (phiSpin l b) := fun Jc' J h hJ => by
  obtain rfl := (crit_phi_eq hl b Jc').1 h
  lift J to ℝ≥0 using (NNReal.coe_nonneg _).trans hJ.le
  have := grow_of (GS.nphi_law (mu := 2 * b) hl) (phi_super hl (2 * b) (by exact_mod_cast hJ))
  simpa only [gibbs_phi hl b] using this

end FlatTriviality
