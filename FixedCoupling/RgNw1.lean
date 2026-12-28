import DSTriviality.IsingCur
import DSTriviality.CurrentGraph
/-!
# Newman's n-point inequality for Ising spins

`nw_ising`: `⟨σ_x ∏_{i ∈ I} σ_{p i}⟩ ≤ ∑_{i ∈ I} ⟨σ_x σ_{p i}⟩ ⟨∏_{j ∈ I \ i} σ_{p j}⟩`, by the switching lemma. No parity hypothesis is needed, and the sites need not be distinct.
Proof: in a current with the sources of the left side `x` is connected to one of the `p i` (`nw_conn`); the sources `x`, `p i` are moved to the second current.
-/
open Finset MeasureTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open DSTriviality.Current

variable {S ι : Type*} [Fintype S] [DecidableEq S]

/-- The sources `∑ p i`. -/
def nw_so (I : Finset ι) (p : ι → S) : S → ZMod 2 := ∑ i ∈ I, dl (p i)

/-- `x` is connected to one of the other sources. -/
theorem nw_conn {m : Sym2 S → ℕ} {x : S} {I : Finset ι} {p : ι → S} (h : src inc m = dl x + nw_so I p) :
    ∃ i ∈ I, con (pos univ m) x (p i) := by
  classical
  by_contra hc
  push Not at hc
  set C : Finset S := {v | con (pos univ m) x v}
  have hx : x ∈ C := mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have one : ∀ v, ∑ u ∈ C, dl v u = if v ∈ C then 1 else 0 := fun v => by
    simp only [dl, Pi.single_apply]
    rw [sum_ite_eq' C v]
  have e1 : ∑ v ∈ C, src inc m v = 0 := by
    simp only [src, Finset.sum_apply, Pi.smul_apply]
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    rw [← smul_sum]
    by_cases h0 : m e = 0
    · rw [h0, zero_smul]
    · induction e using Sym2.ind with
      | _ a b =>
        have me : s(a, b) ∈ pos univ m := mem_filter.2 ⟨mem_univ _, h0⟩
        have : a ∈ C ↔ b ∈ C := by
          simp only [C, mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.tail me, fun h => h.tail (by rwa [Sym2.eq_swap])⟩
        simp only [inc_mk, Pi.add_apply, sum_add_distrib, one, this]
        rw [CharTwo.add_self_eq_zero, smul_zero]
  rw [h] at e1
  have z : ∑ v ∈ C, nw_so I p v = 0 := by
    simp only [nw_so, Finset.sum_apply]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [one, ite_eq_right fun k => hc i hi (mem_filter.1 k).2]
  simp only [Pi.add_apply, sum_add_distrib, one, hx, ite_true, z, add_zero] at e1
  exact one_ne_zero e1

omit [Fintype S] in
lemma nw_so_erase [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∈ I) (p : ι → S) : nw_so I p = dl (p i) + nw_so (I.erase i) p :=
  (add_sum_erase I (fun i => dl (p i)) hi).symm

/-- The inequality for the sums over currents. -/
theorem nw_Z [DecidableEq ι] (K : Sym2 S → ℝ≥0) (x : S) (I : Finset ι) (p : ι → S) :
    Z inc K ∅ (dl x + nw_so I p) * Z inc K ∅ 0 ≤ ∑ i ∈ I, Z inc K ∅ (dl x + dl (p i)) * Z inc K ∅ (nw_so (I.erase i) p) := by
  classical
  have o : ∀ n : Sym2 S → ℕ, off ∅ n = 1 := fun n => by simp [off]
  have P : ∀ A C, Z inc K ∅ A * Z inc K ∅ C = pr inc K A C fun _ _ => 1 := fun A C => by
    rw [← pr_off]; simp only [o]
  set A : S → ZMod 2 := dl x + nw_so I p with hA
  calc Z inc K ∅ A * Z inc K ∅ 0 = pr inc K A 0 fun _ _ => 1 := P _ _
    _ ≤ ∑ i ∈ I, pr inc K A 0 (fun n n' => if Cut inc ∅ ∅ (dl x + dl (p i)) (n + n') then 1 else 0) := by
        unfold pr
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine _root_.tsum_le_tsum fun q => ?_
        rw [← mul_sum]
        refine mul_le_mul_right ?_ _
        rw [← mul_sum]
        by_cases k : src inc q.1 = A ∧ src inc q.2 = 0
        · rw [ite_eq_left k, one_mul, one_mul]
          obtain ⟨i, hi, c⟩ := nw_conn (m := q.1 + q.2) (x := x) (I := I) (p := p) (by rw [src_add, k.1, k.2, add_zero])
          refine le_trans ?_ (single_le_sum (f := fun i => if Cut inc ∅ ∅ (dl x + dl (p i)) (q.1 + q.2) then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hi)
          dsimp only
          rw [ite_eq_left (con_cut (H := univ) (by simp) c)]
        · rw [ite_eq_right k, zero_mul]; exact zero_le
    _ ≤ ∑ i ∈ I, Z inc K ∅ (dl x + dl (p i)) * Z inc K ∅ (nw_so (I.erase i) p) := by
        refine sum_le_sum fun i hi => ?_
        have sw := switch_depleted inc K ∅ A 0 (dl x + dl (p i)) fun _ => 1
        simp only [o, one_mul, zero_add] at sw
        have e : A + (dl x + dl (p i)) = nw_so (I.erase i) p := by
          rw [hA, nw_so_erase hi]
          calc dl x + (dl (p i) + nw_so (I.erase i) p) + (dl x + dl (p i)) = (dl x + dl x) + (dl (p i) + dl (p i)) + nw_so (I.erase i) p := by abel
            _ = _ := by rw [two, two, zero_add, zero_add]
        rw [sw, e, mul_comm, P]
        exact pr_mono inc K _ _ fun n n' => by split_ifs <;> simp

lemma nw_chi (x : S) (I : Finset ι) (p : ι → S) (s : S → ZMod 2) : chi (dl x + nw_so I p) s = sg (s x) * ∏ i ∈ I, sg (s (p i)) ∧ chi (nw_so I p) s = ∏ i ∈ I, sg (s (p i)) := by
  classical
  have h : chi (nw_so I p) s = ∏ i ∈ I, sg (s (p i)) := by
    induction I using Finset.induction_on with
    | empty => simp [nw_so, chi, sg]
    | insert a I ha ih => rw [prod_insert ha, ← ih, nw_so, sum_insert ha, chi_add, chi_dl]; rfl
  exact ⟨by rw [chi_add, chi_dl, h], h⟩

/-- **Newman's inequality for Ising spins**, as an inequality in `[0, ∞]`. -/
theorem nw_cr [DecidableEq ι] (K : Sym2 S → ℝ≥0) (x : S) (I : Finset ι) (p : ι → S) :
    cr K (dl x + nw_so I p) ≤ ∑ i ∈ I, cr K (dl x + dl (p i)) * cr K (nw_so (I.erase i) p) := by
  have z0 := Z_pos inc K ∅
  have z1 := Z_ne_top inc K ∅ 0
  unfold cr
  have e : ∀ a b : ℝ≥0∞, a / Z inc K ∅ 0 * (b / Z inc K ∅ 0) = a * b / (Z inc K ∅ 0 * Z inc K ∅ 0) := fun a b => by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl z0) (Or.inl z1)]; ring
  simp only [e]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  refine le_trans ?_ (mul_le_mul_left (nw_Z K x I p) _)
  rw [ENNReal.mul_inv (Or.inl z0) (Or.inl z1), mul_assoc, ← mul_assoc (Z inc K ∅ 0), ENNReal.mul_inv_cancel z0 z1, one_mul]

end Rg
