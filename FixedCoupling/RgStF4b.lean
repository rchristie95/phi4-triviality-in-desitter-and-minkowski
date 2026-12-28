import FixedCoupling.RgStF4
/-! # Package 6: 6c, `∑ ϖ = 0` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx

/-- Neighbours in the box of radius 1. -/
theorem stF_box_one {n : ℕ} {b c : Fin 4 → ZMod n} (h : c ∈ bnd_box 1 b) (hne : c ≠ b) : (clos_torus n).Adj b c := by
  obtain ⟨z, hz, hc⟩ := bnd_mem_box.1 h
  refine ⟨hne.symm, fun i => ?_⟩
  have h1 : z i = -1 ∨ z i = 0 ∨ z i = 1 := by
    have := abs_le.1 (hz i)
    push_cast at this; omega
  rw [hc i]
  rcases h1 with e | e | e <;> rw [e] <;> simp
theorem stF_conn_pair {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α} (h : G.Adj x y) : Conn G {x, y} := by
  refine (alg_conn_iff _).2 ⟨⟨x, by simp⟩, fun S hS hne hsep => Subset.antisymm hS ?_⟩
  obtain ⟨z, hz⟩ := hne
  have hz' := hS hz
  simp only [mem_insert, mem_singleton] at hz'
  have mx : x ∈ S → y ∈ S := fun hx => by_contra fun hy => hsep x hx y (by simp) hy h
  have my : y ∈ S → x ∈ S := fun hy => by_contra fun hx => hsep y hy x (by simp) hx h.symm
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hz' with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
theorem stF_adj_of_conn {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α} (hne : x ≠ y) (h : Conn G {x, y}) : G.Adj x y := by
  by_contra hn
  have := ((alg_conn_iff _).1 h).2 {x} (by simp) (by simp) (fun a ha b hb hb' hab => by
    simp only [mem_singleton, mem_insert] at ha hb hb'
    subst ha
    rcases hb with rfl | rfl
    · exact hb' rfl
    · exact hn hab)
  have h2 : y ∈ ({x} : Finset α) := this ▸ (by simp)
  exact hne (mem_singleton.1 h2).symm

theorem st_6c (h1a : Spec1a) (h2a : Spec2a) : Spec6c := by
  classical
  intro E hE A B
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  set c : E.Bp → E.Fn := fun B' => (1 / 2 : ℂ) • st_Cv E.Γ (st_Vb A B) (st_Vb A B') with hc
  -- blocks that do not touch do not contribute
  have c0 : ∀ B', B' ≠ B → ¬ E.Gp.Adj B B' → c B' = 0 := fun B' h1 h2 => by
    simp only [hc]
    rw [st_Vb, st_Vb, stF_Cv_VX h1a hE]
    rw [sum_eq_zero fun x hx => sum_eq_zero fun y hy => stF_Cv_far h1a h2a hE A A fun hn => ?_, smul_zero]
    rw [(st_mem_bl hj).1 hx, st_mem_nb hj, (st_mem_bl hj).1 hy] at hn
    exact h2 (stF_box_one hn h1)
  have hs : Small E.Gp {B} := ⟨alg_conn_singleton B, by simp⟩
  rw [← sum_filter]
  have hb : ({B} : Finset E.Bp) ∈ univ.filter (fun X => Small E.Gp X ∧ B ∈ X) := by simp [hs]
  rw [← add_sum_erase _ _ hb]
  have e1 : st_vpi E.Γ A B {B} = -∑ B' ∈ univ.erase B, c B' := by
    rw [st_vpi, ite_eq_left rfl]
    have : (univ \ st_bl B : Finset E.Site) = st_sites (univ.erase B : Finset E.Bp) := by
      ext x; simp [st_sites, st_mem_bl hj]
    rw [this, st_VX_sites hj, stF_Cv_sum_right E.Γ _ (A := st_Vb A B) (stF_VX_pol h1a hE A _) (st_Vb A) fun b => stF_VX_pol h1a hE A _, smul_sum]
  have e2 : ∑ X ∈ (univ.filter (fun X => Small E.Gp X ∧ B ∈ X)).erase {B}, st_vpi E.Γ A B X = ∑ B' ∈ univ.erase B, c B' := by
    have e3 : ∑ X ∈ (univ.filter (fun X => Small E.Gp X ∧ B ∈ X)).erase {B}, st_vpi E.Γ A B X =
        ∑ B' ∈ (univ.erase B).filter (fun B' => E.Gp.Adj B B'), st_vpi E.Γ A B {B, B'} := by
      symm
      refine sum_of_injOn (fun B' => {B, B'}) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy h
        simp only [coe_filter, mem_erase, mem_univ, and_true, Set.mem_ofPred_eq] at hx hy h
        have : x ∈ ({B, y} : Finset E.Bp) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left hx.1
      · intro x hx
        simp only [coe_filter, mem_erase, mem_univ, and_true, Set.mem_ofPred_eq] at hx
        have hcard : ({B, x} : Finset E.Bp).card = 2 := card_pair (Ne.symm hx.1)
        simp only [coe_erase, coe_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨⟨⟨stF_conn_pair hx.2, by rw [hcard]; norm_num⟩, by simp⟩, fun h => ?_⟩
        rw [h, card_singleton] at hcard; omega
      · intro X hX hn
        simp only [mem_erase, mem_filter, mem_univ, true_and] at hX
        rw [st_vpi, ite_eq_right hX.1, ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
        simp only [mem_insert, mem_singleton] at h3
        refine hn ?_
        rcases h3 with rfl | rfl
        · exact ⟨y, by simp [Ne.symm hxy, stF_adj_of_conn hxy h1], rfl⟩
        · refine ⟨x, ?_, pair_comm _ _⟩
          rw [pair_comm] at h1
          simp [hxy, stF_adj_of_conn (Ne.symm hxy) h1]
    rw [e3, sum_filter]
    refine sum_congr rfl fun B' hB' => ?_
    have hne := (mem_erase.1 hB').1
    split_ifs with h
    · have hcard : ({B, B'} : Finset E.Bp).card = 2 := card_pair (Ne.symm hne)
      rw [st_vpi, ite_eq_right (fun h => by rw [h, card_singleton] at hcard; omega), ite_eq_left ⟨stF_conn_pair h, hcard, by simp⟩]
      have : ({B, B'} : Finset E.Bp).erase B = {B'} := by
        rw [erase_insert (by simpa using Ne.symm hne)]
      rw [this, st_VX_sites hj, sum_singleton]
    · exact (c0 B' hne h).symm
  rw [e1, e2, neg_add_cancel]
end Rg
