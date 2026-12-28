import FixedCoupling.RgCrT6
/-!
# Transport between two tori, part 7: Maps 1 and 2
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section
variable {L N N' : ℕ}
/-- Pairs of functions that agree at fields that agree on `D`. -/
def crT_Rs (L N N' : ℕ) (D : Finset (Fin 4 → ℤ)) : Subring (st_Fn L N × st_Fn L N') where
  carrier := {p | crT_R D p.1 p.2}
  mul_mem' h h' := crT_R.mul h h'
  one_mem' := fun _ _ _ => rfl
  add_mem' h h' := crT_R.add h h'
  zero_mem' := fun _ _ _ => rfl
  neg_mem' h := crT_R.neg h
/-- The same with smooth functions. -/
def crT_Cs (L N N' : ℕ) [NeZero L] (D : Finset (Fin 4 → ℤ)) : Subring (st_Fn L N × st_Fn L N') where
  carrier := {p | ContDiff ℝ ∞ p.1 ∧ ContDiff ℝ ∞ p.2 ∧ crT_R D p.1 p.2}
  mul_mem' h h' := ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, h.2.2.mul h'.2.2⟩
  one_mem' := ⟨contDiff_const, contDiff_const, fun _ _ _ => rfl⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, h.2.2.add h'.2.2⟩
  zero_mem' := ⟨contDiff_const, contDiff_const, fun _ _ _ => rfl⟩
  neg_mem' h := ⟨h.1.neg, h.2.1.neg, h.2.2.neg⟩
end
section
variable {L N N' m i : ℕ} [NeZero L] {w : st_Cov L N} {w' : st_Cov L N'} {V : st_Pot L N} {V' : st_Pot L N'} {K : st_Act L N i} {K' : st_Act L N' i} {r : ℤ}
  {D : Finset (Fin 4 → ℤ)}
/-- `V(b)` of `Loc_X (K/I)`. -/
theorem crT_VbL (H : crT_Hp m i r w w' V V' K K') {c : Fin 4 → ℤ} (hD : bnd_box (3 * m) (crT_co L i c) ⊆ D) {W : Finset (Fin 4 → ℤ)} (hW : W ⊆ bnd_box 15 c)
    (hc : Conn grid W) (hcW : c ∈ W) :
    (st_Vb (j := i) (st_LocX (j := i) (W.image (crT_p _)) (st_KI w V K (W.image (crT_p _)))) (crT_p (L ^ (N - i)) c : st_Blk L N i),
      st_Vb (j := i) (st_LocX (j := i) (W.image (crT_p _)) (st_KI w' V' K' (W.image (crT_p _)))) (crT_p (L ^ (N' - i)) c : st_Blk L N' i)) ∈ crT_Cs L N N' D :=
  ⟨crT_Vb_smooth _ _, crT_Vb_smooth _ _, crT_Vb_R H.B H.hi H.hi' (by have := H.hm; omega) (fun _ hx => crT_LX H hW hc hcW hx) hD⟩
theorem crT_single_iff {n : ℕ} (hn : 32 ≤ n) {c : Fin 4 → ℤ} {W : Finset (Fin 4 → ℤ)} (hW : W ⊆ bnd_box 15 c) :
    W.image (crT_p n) = {crT_p n c} ↔ W = {c} := by
  constructor
  · intro h
    have hc : ({c} : Finset (Fin 4 → ℤ)) ⊆ bnd_box 15 c := singleton_subset_iff.2 (crT_self_box _ c)
    exact image_injOn_powerset_of_injOn (crT_inj_blk hn (Subset.refl _)) (mem_powerset.2 hW) (mem_powerset.2 hc) (h.trans (image_singleton _ _).symm)
  · rintro rfl; exact image_singleton _ _
theorem crT_J_mem (H : crT_Hp m i r w w' V V' K K') {c : Fin 4 → ℤ} (hD : bnd_box (3 * m) (crT_co L i c) ⊆ D) {W : Finset (Fin 4 → ℤ)} (hs : Small grid W)
    (hcW : c ∈ W) : (st_J w V K (crT_p _ c) (W.image (crT_p _)), st_J w' V' K' (crT_p _ c) (W.image (crT_p _))) ∈ crT_Cs L N N' D := by
  classical
  have box : ∀ W, Small grid W → c ∈ W → W ⊆ bnd_box 15 c := fun W hs hc =>
    (bnd_conn_box bnd_step_grid hs.1 hc).trans (bnd_box_mono (by have := hs.2; omega) _)
  have hW := box W hs hcW
  have small : ∀ n, 32 ≤ n → Small (clos_torus n) (W.image (crT_p n)) ∧ crT_p n c ∈ W.image (crT_p n) := fun n _ =>
    ⟨⟨crT_Conn_map n hs.1, card_image_le.trans hs.2⟩, mem_image_of_mem _ hcW⟩
  by_cases h1 : W = {c}
  · obtain ⟨B, hB⟩ : ∃ B, B = bnd_box 15 c := ⟨_, rfl⟩
    have e : ∀ {N : ℕ} (_ : 32 ≤ L ^ (N - i)) (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N i),
        st_J w V K (crT_p _ c) (W.image (crT_p _)) = -∑ T ∈ B.powerset.filter (fun T => Small grid T ∧ c ∈ T),
          if T = {c} then 0 else st_Vb (j := i) (st_LocX (j := i) (T.image (crT_p _)) (st_KI w V K (T.image (crT_p _)))) (crT_p _ c) := fun {N} hn w V K => by
      rw [st_J, ite_eq_left ((crT_single_iff hn hW).2 h1)]
      congr 1
      have := crT_sum_small hn c (fun X : Finset (st_Blk L N i) => if X = {crT_p _ c} then 0 else st_Vb (j := i) (st_LocX X (st_KI w V K X)) (crT_p _ c))
      rw [← hB] at this
      rw [sum_congr rfl fun T hT => ite_congr (propext (crT_single_iff hn (hB ▸ mem_powerset.1 (mem_filter.1 hT).1))) (fun _ => rfl) fun _ => rfl] at this
      rw [← this, sum_ite, sum_const_zero, zero_add, filter_filter]
      exact sum_congr (filter_congr fun X _ => by tauto) fun _ _ => rfl
    rw [e H.n w V K, e H.n' w' V' K']
    refine (crT_Cs L N N' D).neg_mem (x := (_, _)) ?_
    have : ∀ s : Finset (Finset (Fin 4 → ℤ)), ∀ (f : _ → st_Fn L N) (f' : _ → st_Fn L N'), (∀ T ∈ s, (f T, f' T) ∈ crT_Cs L N N' D) →
        (∑ T ∈ s, f T, ∑ T ∈ s, f' T) ∈ crT_Cs L N N' D := fun s f f' h => by
      rw [show (∑ T ∈ s, f T, ∑ T ∈ s, f' T) = ∑ T ∈ s, (f T, f' T) from prod_mk_sum _ _ _]
      exact (crT_Cs L N N' D).sum_mem h
    refine this _ _ _ fun T hT => ?_
    rw [mem_filter] at hT
    by_cases h : T = {c}
    · simp only [h, ite_true]; exact (crT_Cs L N N' D).zero_mem
    · simp only [h, ite_false]; exact crT_VbL H hD (hB ▸ mem_powerset.1 hT.1) hT.2.1.1 hT.2.2
  · rw [st_J, st_J, ite_eq_right fun h => h1 ((crT_single_iff H.n hW).1 h), ite_eq_right fun h => h1 ((crT_single_iff H.n' hW).1 h),
      ite_eq_left (small _ H.n), ite_eq_left (small _ H.n')]
    exact crT_VbL H hD hW hs.1 hcW

/-- The window contains the neighbourhoods of the blocks of `Y`. -/
def crT_In (L i a : ℕ) (Y D : Finset (Fin 4 → ℤ)) : Prop := ∀ y ∈ Y, bnd_box a (crT_co L i y) ⊆ D
theorem crT_I_mem (H : crT_Hp m i r w w' V V' K K') {A : st_Pot L N} {A' : st_Pot L N'} (hA : crT_P A A') {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_CC m C C')
    {c : Fin 4 → ℤ} (hD : bnd_box (3 * m) (crT_co L i c) ⊆ D) :
    (st_I C A (crT_p _ c : st_Blk L N i), st_I C' A' (crT_p _ c : st_Blk L N' i)) ∈ crT_Cs L N N' D :=
  ⟨crT_I_smooth _ _ _, crT_I_smooth _ _ _, crT_I_R H.B hC H.hi H.hi' (by have := H.hm; omega) hA hD⟩
theorem crT_K1_mem (H : crT_Hp m i r w w' V V' K K') {Y : Finset (Fin 4 → ℤ)} (hY : crT_Sp r Y) (hn : r + 4 ≤ (L ^ (N - i) : ℕ)) (hn' : r + 4 ≤ (L ^ (N' - i) : ℕ))
    (hD : crT_In L i (3 * m) Y D) : (st_K1 w V K (Y.image (crT_p _)), st_K1 w' V' K' (Y.image (crT_p _))) ∈ crT_Cs L N N' D :=
  crT_Rp_mem (crT_Cs L N N' D) hY hn hn' (fun c hc => crT_I_mem H H.hV H.hw (hD c hc))
    (fun W hW hc => ⟨H.sK _ (crT_Conn_map _ hc), H.sK' _ (crT_Conn_map _ hc), H.hK W (hY.mono hW le_rfl) hc D fun y hy =>
      (bnd_box_mono (by have := H.hm; omega) _).trans (hD y (hW hy))⟩)
    fun W hW hs c hc => crT_J_mem H (hD c (hW hc)) hs hc
theorem crT_K2_mem (H : crT_Hp m i r w w' V V' K K') {Y : Finset (Fin 4 → ℤ)} (hY : crT_Sp r Y) (hn : r + 4 ≤ (L ^ (N - i) : ℕ)) (hn' : r + 4 ≤ (L ^ (N' - i) : ℕ))
    (hD : crT_In L i (3 * m) Y D) : (st_K2 w V K (Y.image (crT_p _)), st_K2 w' V' K' (Y.image (crT_p _))) ∈ crT_Cs L N N' D :=
  crT_circ_mem (crT_Cs L N N' D) hY (by omega) (by omega)
    (fun c hc => (crT_Cs L N N' D).sub_mem (crT_I_mem H H.hV H.hw (hD c hc)) (crT_I_mem H (crT_Vh H) H.hw (hD c hc)))
    fun _ hW _ => crT_K1_mem H (hY.mono hW le_rfl) hn hn' fun y hy => hD y (hW hy)
end
end Rg
