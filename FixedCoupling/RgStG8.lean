import FixedCoupling.RgStG7b
import FixedCoupling.RgLat5
/-!
# Package 7: 7d. Sums over sets of at most two blocks, and the covariance part of `ϖ` over pairs of small blocks
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

/-- Sets with one or two elements, as elements and ordered pairs. -/
theorem stG_sets12 {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] (up : α → β) {X : Finset β} (hX : X.Nonempty) (g : Finset α → ℂ) :
    ∑ Y ∈ univ.filter (fun Y : Finset α => Y.image up = X ∧ Y.card ≤ 2), g Y =
      ∑ b, (if {up b} = X then g {b} else 0) + ∑ b, ∑ b', if b ≠ b' ∧ {up b, up b'} = X then 1 / 2 * g {b, b'} else 0 := by
  have e1 : ∑ b, (if {up b} = X then g {b} else 0) = ∑ Y ∈ univ.filter (fun Y : Finset α => Y.image up = X ∧ Y.card = 1), g Y := by
    rw [← sum_filter]
    refine sum_bij (fun b _ => {b}) (fun b hb => ?_) (fun b _ b' _ h => singleton_injective h) (fun Y hY => ?_) (fun _ _ => rfl)
    · simp only [mem_filter, mem_univ, true_and, image_singleton, card_singleton, and_true] at hb ⊢; exact hb
    · simp only [mem_filter, mem_univ, true_and] at hY
      obtain ⟨b, rfl⟩ := card_eq_one.1 hY.2
      exact ⟨b, by simpa using hY.1, rfl⟩
  have e2 : ∑ b, ∑ b', (if b ≠ b' ∧ {up b, up b'} = X then 1 / 2 * g {b, b'} else 0) = ∑ Y ∈ univ.filter (fun Y : Finset α => Y.image up = X ∧ Y.card = 2), g Y := by
    have h := lat_pairs (univ : Finset α) (fun Y => Y.image up = X) (fun p => 1 / 2 * g {p.1, p.2})
    have k1 : ∑ b, ∑ b', (if b ≠ b' ∧ {up b, up b'} = X then 1 / 2 * g {b, b'} else 0) =
        ∑ p ∈ (univ : Finset α).offDiag.filter (fun p => ({p.1, p.2} : Finset α).image up = X), 1 / 2 * g {p.1, p.2} := by
      rw [← Finset.sum_product', ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext p; simp [image_insert]
    rw [k1, ← h]
    have k2 : (univ : Finset α).powersetCard 2 = univ.filter fun Y => Y.card = 2 := by ext Y; simp [mem_powersetCard]
    rw [k2, filter_filter]
    refine sum_congr (by ext Y; simp [and_comm]) fun Y hY => ?_
    simp only [mem_filter, mem_univ, true_and] at hY
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hY.2
    rw [show ({a, b} : Finset α).offDiag = {(a, b), (b, a)} by
      ext ⟨x, y⟩; simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy, h⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) h
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact absurd (hx.trans hy.symm) h
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨Or.inl hx, Or.inr hy, fun h => hab (hx.symm.trans (h.trans hy))⟩
        · exact ⟨Or.inr hx, Or.inl hy, fun h => hab (hy.symm.trans (h.symm.trans hx))⟩, sum_pair (by simp [hab]), pair_comm b a]
    ring
  rw [e1, e2, ← sum_union (disjoint_filter.2 fun Y _ h h' => by omega)]
  refine sum_congr ?_ fun _ _ => rfl
  ext Y
  simp only [mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    have : 0 < Y.card := by
      rw [card_pos]; by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, image_empty] at h1
      exact hX.ne_empty h1.symm
    rcases (by omega : Y.card = 1 ∨ Y.card = 2) with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h1, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩

/-- The covariance of two small blocks, at one field. -/
noncomputable def stG_c (E : st_Env) (A : E.Pot) (φ : E.Fld) (b b' : E.Bk) : ℂ := st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) φ

variable {E : st_Env}
theorem stG_Cv_blocks (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (φ : E.Fld) (b : E.Bk) (S : Finset E.Bk) :
    st_Cv E.Γ (st_Vb A b) (st_VX A (st_sites S)) φ = ∑ b' ∈ S, stG_c E A φ b b' := by
  have hj : E.j ≤ E.N := by have := stB_hjN hE; omega
  rw [st_VX_sites hj, stF_Cv_sum_right E.Γ _ (stG_pol_Vb h1a hE A b) (st_Vb A) fun b' => stG_pol_Vb h1a hE A b', Finset.sum_apply]
  rfl
theorem stG_bl_up (hE : E.Ok) (B : E.Bp) : st_bl B = st_sites (st_pre {B} : Finset E.Bk) := by
  have hN := stB_hjN hE
  ext x
  rw [st_mem_bl hN, ← st_up_bk hN]
  simp [st_sites, st_pre]
theorem stG_sites_up (hE : E.Ok) (X : Finset E.Bp) : st_sites X = st_sites (st_pre X : Finset E.Bk) := by
  have hN := stB_hjN hE
  ext x
  simp only [st_sites, st_pre, mem_filter, mem_univ, true_and]
  rw [← st_up_bk hN]
theorem stG_Cv_big (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (φ : E.Fld) (B : E.Bp) (S : Finset E.Bk) :
    st_Cv E.Γ (st_Vb A B) (st_VX A (st_sites S)) φ = ∑ b ∈ st_pre {B}, ∑ b' ∈ S, stG_c E A φ b b' := by
  have hj : E.j ≤ E.N := by have := stB_hjN hE; omega
  have e : st_Vb A B = ∑ b ∈ (st_pre {B} : Finset E.Bk), st_Vb A b := by
    rw [← st_VX_sites hj, ← stG_bl_up hE]; rfl
  rw [e, stF_Cv_sum_left E.Γ _ (stB_VX_pol h1a hE A _) (st_Vb A) fun b' => stG_pol_Vb h1a hE A b', Finset.sum_apply]
  exact sum_congr rfl fun b _ => stG_Cv_blocks h1a hE A φ b S

open Classical in
/-- The covariance part. -/
theorem stG_cov_part (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (φ : E.Fld) {X : Finset E.Bp} (hX : Conn E.Gp X) :
    E.fJ A X φ = (∏ b ∈ st_pre X, E.fIt A b φ) * (∑ b : E.Bk, (if {st_up b} = X then -(1 / 2 * st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) φ) else 0) +
      ∑ b : E.Bk, ∑ b' : E.Bk, if b ≠ b' ∧ {st_up b, st_up b'} = X then 1 / 2 * stG_c E A φ b b' else 0) := by
  have hj : E.j ≤ E.N := by have := stB_hjN hE; omega
  have hpr : (∏ B ∈ X, E.fItB A B : E.Fn) φ = ∏ b ∈ st_pre X, E.fIt A b φ := by
    rw [stG_pre_biUnion X, prod_biUnion (stG_pre_disj X _ fun B => Subset.rfl), Finset.prod_apply]
    exact prod_congr rfl fun B _ => by rw [fItB, Finset.prod_apply]
  have hJ : E.fJ A X φ = (∏ b ∈ st_pre X, E.fIt A b φ) * if Small E.Gp X then ∑ B ∈ X, st_vpi E.Γ A B X φ else 0 := by
    unfold fJ alg_J
    by_cases h : Small E.Gp X
    · rw [ite_eq_left h, ite_eq_left h, Finset.sum_apply, mul_sum]
      exact sum_congr rfl fun B _ => by rw [Pi.mul_apply, hpr]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]; rfl
  rw [hJ]
  congr 1
  have single : ∀ b : E.Bk, st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) φ = ∑ b' ∈ univ.erase b, stG_c E A φ b b' := fun b => by
    have : (univ \ st_bl b : Finset E.Site) = st_sites (univ.erase b : Finset E.Bk) := by ext x; simp [st_sites, st_mem_bl hj]
    rw [this, stG_Cv_blocks h1a hE]
  have hne := ((alg_conn_iff _).1 hX).1
  by_cases h1 : X.card = 1
  · obtain ⟨B, rfl⟩ := card_eq_one.1 h1
    have hs : Small E.Gp ({B} : Finset E.Bp) := ⟨alg_conn_singleton B, by simp⟩
    rw [ite_eq_left hs, sum_singleton, st_vpi, ite_eq_left rfl]
    have hU : (univ \ st_bl B : Finset E.Site) = st_sites (univ \ st_pre {B} : Finset E.Bk) := by
      rw [stG_bl_up hE]; ext x; simp [st_sites]
    have t : -((1 / 2 : ℂ) • st_Cv E.Γ (st_Vb A B) (st_VX A (univ \ st_bl B))) φ = -(1 / 2 * ∑ b ∈ st_pre {B}, ∑ b' ∈ univ \ st_pre {B}, stG_c E A φ b b') := by
      rw [hU, ← stG_Cv_big h1a hE]; rfl
    refine t.trans ?_
    have m1 : ∀ b : E.Bk, ({st_up b} : Finset E.Bp) = {B} ↔ b ∈ (st_pre {B} : Finset E.Bk) := fun b => by rw [stG_mem_pre, mem_singleton, singleton_inj]
    have m2 : ∀ b b' : E.Bk, ({st_up b, st_up b'} : Finset E.Bp) = {B} ↔ b ∈ (st_pre {B} : Finset E.Bk) ∧ b' ∈ (st_pre {B} : Finset E.Bk) := fun b b' => by
      rw [stG_mem_pre, stG_mem_pre, mem_singleton, mem_singleton]
      constructor
      · intro h
        exact ⟨mem_singleton.1 (h ▸ mem_insert_self _ _), mem_singleton.1 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
      · rintro ⟨h, h'⟩; rw [h, h']; simp
    simp only [m1, m2]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have m3 : ∑ b : E.Bk, ∑ b' : E.Bk, (if b ≠ b' ∧ b ∈ (st_pre {B} : Finset E.Bk) ∧ b' ∈ (st_pre {B} : Finset E.Bk) then 1 / 2 * stG_c E A φ b b' else 0) =
        ∑ b ∈ st_pre {B}, 1 / 2 * ∑ b' ∈ (st_pre {B}).erase b, stG_c E A φ b b' := by
      rw [← sum_filter_add_sum_filter_not univ (fun b => b ∈ (st_pre {B} : Finset E.Bk)), filter_mem_eq_inter, univ_inter, sum_eq_zero (s := filter (fun b => ¬ b ∈ (st_pre {B} : Finset E.Bk)) univ), add_zero]
      · refine sum_congr rfl fun b hb => ?_
        rw [mul_sum, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext b'; simp only [mem_filter, mem_univ, true_and, mem_erase, hb]; exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
      · intro b hb
        exact sum_eq_zero fun b' _ => ite_eq_right fun h => (mem_filter.1 hb).2 h.2.1
    rw [m3, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [single]
    have : (univ.erase b : Finset E.Bk) = (univ \ st_pre {B}) ∪ (st_pre {B}).erase b := by
      ext b'; simp only [mem_erase, mem_univ, and_true, mem_union, mem_sdiff, true_and]
      by_cases h : b' = b
      · subst h; simp [hb]
      · simp [h, em']
    rw [this, sum_union (disjoint_left.2 fun x h h' => (mem_sdiff.1 h).2 (mem_erase.1 h').2)]
    ring
  · have z1 : ∀ b : E.Bk, ({st_up b} : Finset E.Bp) ≠ X := fun b h => h1 (by rw [← h, card_singleton])
    rw [sum_eq_zero (fun b _ => ite_eq_right (z1 b)), zero_add]
    by_cases h2 : X.card = 2
    · obtain ⟨B, B', hB, rfl⟩ := card_eq_two.1 h2
      have hs : Small E.Gp ({B, B'} : Finset E.Bp) := ⟨hX, by rw [h2]; norm_num⟩
      rw [ite_eq_left hs, sum_pair hB]
      have v : ∀ B₁ B₂ : E.Bp, B₁ ≠ B₂ → ({B, B'} : Finset E.Bp) = {B₁, B₂} → st_vpi E.Γ A B₁ {B, B'} φ = 1 / 2 * ∑ b ∈ st_pre {B₁}, ∑ b' ∈ st_pre {B₂}, stG_c E A φ b b' := fun B₁ B₂ h e => by
        have n1 : ({B, B'} : Finset E.Bp) ≠ {B₁} := fun h' => by rw [h', card_singleton] at h2; omega
        rw [st_vpi, ite_eq_right n1, ite_eq_left ⟨hX, h2, by rw [e]; simp⟩]
        have : (({B, B'} : Finset E.Bp).erase B₁) = {B₂} := by rw [e, erase_insert (by simpa using h)]
        rw [this, stG_sites_up hE, ← stG_Cv_big h1a hE]; rfl
      rw [v B B' hB rfl, v B' B hB.symm (pair_comm _ _)]
      have m2 : ∀ b b' : E.Bk, (if b ≠ b' ∧ ({st_up b, st_up b'} : Finset E.Bp) = {B, B'} then 1 / 2 * stG_c E A φ b b' else 0) =
          (if b ∈ (st_pre {B} : Finset E.Bk) then (if b' ∈ (st_pre {B'} : Finset E.Bk) then 1 / 2 * stG_c E A φ b b' else 0) else 0) +
          (if b ∈ (st_pre {B'} : Finset E.Bk) then (if b' ∈ (st_pre {B} : Finset E.Bk) then 1 / 2 * stG_c E A φ b b' else 0) else 0) := fun b b' => by
        simp only [stG_mem_pre, mem_singleton]
        have k : (b ≠ b' ∧ ({st_up b, st_up b'} : Finset E.Bp) = {B, B'}) ↔ (st_up b = B ∧ st_up b' = B') ∨ (st_up b = B' ∧ st_up b' = B) := by
          constructor
          · rintro ⟨-, h⟩
            have a1 : B ∈ ({st_up b, st_up b'} : Finset E.Bp) := h ▸ (by simp)
            have a2 : B' ∈ ({st_up b, st_up b'} : Finset E.Bp) := h ▸ (by simp)
            simp only [mem_insert, mem_singleton] at a1 a2
            rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
            · exact absurd (a1.trans a2.symm) hB
            · exact Or.inl ⟨a1.symm, a2.symm⟩
            · exact Or.inr ⟨a2.symm, a1.symm⟩
            · exact absurd (a1.trans a2.symm) hB
          · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
            · exact ⟨fun e => hB (by rw [← h, ← h', e]), by rw [h, h']⟩
            · exact ⟨fun e => hB (by rw [← h, ← h', e]), by rw [h, h', pair_comm]⟩
        simp only [k]
        by_cases a : st_up b = B
        · have a' : st_up b ≠ B' := fun h => hB (a.symm.trans h)
          simp [a, a', hB]
        · by_cases a' : st_up b = B' <;> simp [a, a', hB.symm]
      simp only [m2, sum_add_distrib]
      have m4 : ∀ B₁ B₂ : E.Bp, ∑ b : E.Bk, ∑ b' : E.Bk, (if b ∈ (st_pre {B₁} : Finset E.Bk) then (if b' ∈ (st_pre {B₂} : Finset E.Bk) then 1 / 2 * stG_c E A φ b b' else 0) else 0) =
          1 / 2 * ∑ b ∈ st_pre {B₁}, ∑ b' ∈ st_pre {B₂}, stG_c E A φ b b' := fun B₁ B₂ => by
        have : ∀ b : E.Bk, ∑ b' : E.Bk, (if b ∈ (st_pre {B₁} : Finset E.Bk) then (if b' ∈ (st_pre {B₂} : Finset E.Bk) then 1 / 2 * stG_c E A φ b b' else 0) else 0) =
            if b ∈ (st_pre {B₁} : Finset E.Bk) then 1 / 2 * ∑ b' ∈ st_pre {B₂}, stG_c E A φ b b' else 0 := fun b => by
          split_ifs
          · rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
          · simp
        rw [sum_congr rfl fun b _ => this b, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
      rw [m4, m4]
    · have z2 : ∀ b b' : E.Bk, ¬ (b ≠ b' ∧ ({st_up b, st_up b'} : Finset E.Bp) = X) := fun b b' h => by
        have := card_le_two (a := st_up b) (b := st_up b')
        rw [h.2] at this
        have := card_pos.2 hne; omega
      rw [sum_eq_zero fun b _ => sum_eq_zero fun b' _ => ite_eq_right (z2 b b')]
      split_ifs
      · refine sum_eq_zero fun B _ => ?_
        rw [st_vpi, ite_eq_right (fun h => h1 (by rw [h, card_singleton])), ite_eq_right (fun h => h2 h.2.1)]; rfl
      · rfl
end Rg
