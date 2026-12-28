import FixedCoupling.RgStSpec9
/-! # Package 6: 6a, 6d. Maps 1, 2, 4, 5 do not change the partition function. -/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx

open Classical in
/-- The zero sum of `J` (first part of 3h), without any estimate. -/
theorem stF_J_sum {L N j : ℕ} [NeZero L] (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (b : st_Blk L N j) :
    ∑ X ∈ univ.filter (fun X => Small (st_G L N j) X ∧ b ∈ X), st_J w V K b X = 0 := by
  have hs : Small (st_G L N j) {b} := ⟨alg_conn_singleton b, by simp⟩
  have hb : ({b} : Finset (st_Blk L N j)) ∈ univ.filter (fun X => Small (st_G L N j) X ∧ b ∈ X) := by simp [hs]
  rw [← add_sum_erase _ _ hb, st_J, ite_eq_left rfl]
  rw [neg_add_eq_zero]
  refine sum_congr ?_ fun X hX => ?_
  · ext X; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
  · simp only [mem_filter, mem_univ, true_and, mem_erase] at hX
    rw [st_J, ite_eq_right hX.1, ite_eq_left hX.2]

theorem st_6a : Spec6a := by
  intro E _ V K
  rw [alg_circ_Rp_univ (G := E.G) (st_I E.w V) K (st_J E.w V K) (fun b => by convert stF_J_sum E.w V K b)]
  exact alg_circ_sub _ _ _ _

theorem st_6d (h6c : Spec6c) : Spec6d := by
  intro E hE A k
  rw [alg_circ_Rp_univ (G := E.Gp) (E.fItB A) (E.f3 A k) (st_vpi E.Γ A) (fun B => by
    classical
    rw [sum_filter]; convert h6c E hE A B)]
  exact alg_circ_sub _ _ _ _
end Rg
