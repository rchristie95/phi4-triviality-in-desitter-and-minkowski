import FixedCoupling.RgStH2c
/-!
# Package 8, file 2d: 8d. The linear part of `K ↦ K⁽²⁾` at `K = 0`
Derivatives at `t = 0` are computed in the dual numbers: `stH_dual` is a ring homomorphism from the functions differentiable at `0`.
-/
open Finset
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section nil
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {R : Type*} [CommRing R] {𝔞 : Ideal R} (h𝔞 : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, a * b = 0)
include h𝔞
theorem stH_prod_nil {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, f i ∈ 𝔞) (hs : 2 ≤ s.card) : ∏ i ∈ s, f i = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hs
  rw [← mul_prod_erase s f ha, ← mul_prod_erase _ f (mem_erase.2 ⟨hab.symm, hb⟩), ← mul_assoc, h𝔞 _ (h a ha) _ (h b hb), zero_mul]
theorem stH_prod_mem {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, f i ∈ 𝔞) (hs : s.Nonempty) : ∏ i ∈ s, f i ∈ 𝔞 := by
  obtain ⟨a, ha⟩ := hs
  rw [← mul_prod_erase s f ha]; exact 𝔞.mul_mem_right _ (h a ha)
/-- `circ` to first order. -/
theorem stH_circ_nil {I : α → R} {K : Finset α → R} {X : Finset α} (hX : Conn G X) (hI : ∀ b, I b ∈ 𝔞) (hK : ∀ W, Conn G W → K W ∈ 𝔞) :
    circ G I K X = K X + if X.card = 1 then ∏ b ∈ X, I b else 0 := by
  have hne : X.Nonempty := by obtain ⟨⟨x, hx⟩⟩ := hX.nonempty; exact ⟨x, by simpa using hx⟩
  classical
  have hm : ∀ Y, ∀ W ∈ comps G Y, K W ∈ 𝔞 := fun Y W hW => hK W (mem_filter.1 hW).2.1
  unfold circ
  rw [← add_sum_erase _ _ (mem_powerset_self X), ← add_sum_erase _ _ (mem_erase.2 ⟨hne.ne_empty.symm, empty_mem_powerset X⟩), sum_eq_zero, add_zero]
  · congr 1
    · simp [ext, bnd_comps_conn hX]
    · simp only [sdiff_empty, ext, bnd_comps_empty, prod_empty, mul_one]
      split_ifs with h
      · rfl
      · exact stH_prod_nil h𝔞 (fun b _ => hI b) (by have := hne.card_pos; omega)
  · intro Y hY
    simp only [mem_erase, mem_powerset] at hY
    obtain ⟨h1, h2, h3⟩ := hY
    refine h𝔞 _ (stH_prod_mem h𝔞 (fun b _ => hI b) ?_) _ (stH_prod_mem h𝔞 (hm Y) ?_)
    · exact sdiff_nonempty.2 fun h => h2 (subset_antisymm h3 h)
    · exact bnd_comps_nonempty (ne_empty_iff_nonempty.1 h1)
/-- `alg_Rp` to first order: only `Y = X`, no marked polymer. -/
theorem stH_Rp_nil {Λ : Finset α} {I : α → R} {K : Finset α → R} {J : α → Finset α → R} {X : Finset α} (hX : Conn G X)
    (hK : ∀ W, Conn G W → K W ∈ 𝔞) (hJ : ∀ b W, J b W ∈ 𝔞) : alg_Rp G (Small G) Λ I K J X = K X - alg_J (Small G) I J X := by
  classical
  have hA : ∀ W, alg_J (Small G) I J W ∈ 𝔞 := fun W => by
    unfold alg_J; split_ifs
    · exact 𝔞.sum_mem fun b _ => 𝔞.mul_mem_left _ (hJ b W)
    · exact 𝔞.zero_mem
  have hm : ∀ Y, ∀ W ∈ comps G Y, K W - alg_J (Small G) I J W ∈ 𝔞 := fun Y W hW => 𝔞.sub_mem (hK W (mem_filter.1 hW).2.1) (hA W)
  have hne : X.Nonempty := by obtain ⟨⟨x, hx⟩⟩ := hX.nonempty; exact ⟨x, by simpa using hx⟩
  rw [alg_Rp_eq fun _ h => h.1, sum_eq_single (X, ∅)]
  · simp [alg_term, alg_val, ext, bnd_comps_conn hX]
  · rintro ⟨Y, S⟩ hq hn
    simp only [mem_filter, alg_mem_D] at hq
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := hq
    simp only [alg_term, alg_val]
    have hs : ∀ s ∈ S, (∏ c ∈ s.1, I c) * J s.2 s.1 ∈ 𝔞 := fun s _ => 𝔞.mul_mem_left _ (hJ _ _)
    by_cases hY : Y = ∅
    · rw [stH_prod_nil h𝔞 hs, mul_zero]
      by_contra h; exact h6 ⟨hY, by omega⟩
    · have a1 : ext G (fun W => K W - alg_J (Small G) I J W) Y ∈ 𝔞 := stH_prod_mem h𝔞 (hm Y) (bnd_comps_nonempty (ne_empty_iff_nonempty.1 hY))
      by_cases hS : S = ∅
      · have : Y = X := by subst hS; simpa [alg_H] using h5
        exact absurd (by rw [this, hS]) hn
      · rw [mul_assoc, h𝔞 _ a1 _ (stH_prod_mem h𝔞 hs (ne_empty_iff_nonempty.1 hS)), mul_zero]
  · intro h
    refine absurd ?_ h
    simp [alg_mem_D, alg_Valid, alg_H, alg_far_empty_right, hne.ne_empty]
end nil

/-! ### Dual numbers -/
/-- Functions of `t` differentiable at `0`. -/
def stH_Df : Subring (ℂ → ℂ) where
  carrier := {f | DifferentiableAt ℂ f 0}
  mul_mem' := fun h h' => DifferentiableAt.mul h h'
  one_mem' := differentiableAt_const _
  add_mem' := fun h h' => DifferentiableAt.add h h'
  zero_mem' := differentiableAt_const _
  neg_mem' := fun h => DifferentiableAt.neg h
/-- Value and derivative at `0`. -/
noncomputable def stH_dual : stH_Df →+* TrivSqZeroExt ℂ ℂ where
  toFun f := (f.1 0, deriv f.1 0)
  map_one' := Prod.ext rfl (deriv_const (0 : ℂ) (1 : ℂ))
  map_zero' := Prod.ext rfl (deriv_const (0 : ℂ) (0 : ℂ))
  map_add' f g := Prod.ext rfl (deriv_add f.2 g.2)
  map_mul' f g := Prod.ext rfl (by
    refine (deriv_mul f.2 g.2).trans ?_
    change _ = f.1 0 • deriv g.1 0 + MulOpposite.op (g.1 0) • deriv f.1 0
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
/-- The ideal of the elements without constant part. -/
noncomputable def stH_eps : Ideal (TrivSqZeroExt ℂ ℂ) := RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
theorem stH_eps_mem {a : TrivSqZeroExt ℂ ℂ} : a ∈ stH_eps ↔ a.fst = 0 := Iff.rfl
theorem stH_eps_sq : ∀ a ∈ stH_eps, ∀ b ∈ stH_eps, a * b = 0 := fun a ha b hb => by
  rw [stH_eps_mem] at ha hb
  exact TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb])
end Rg
