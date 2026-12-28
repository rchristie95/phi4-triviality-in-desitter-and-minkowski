import FixedCoupling.RgAlg
/-!
Package S4b (first half), part 1: algebra of **Lemma 1** of `laststep.md`. Small blocks `β` with the graph `g`, big blocks `α` with the graph `G`, `π : β → α`
the big block of a small block. `lsA_m T = ∑_{X ⊂ pre T} ∏_{a ∈ T∖πX} x_a ∏_{a ∈ πX} d_a ∏_{b ∈ pre(πX)∖X} I_b K^{[X]}`, `d_a ∏_{πb=a} I_b = 1 + x_a`.
* `lsA_expand`: `(∏_a d_a) (I∘K)(Λ) = ∑_T lsA_m T`;
* `lsA_m_union`: `lsA_m` is multiplicative over far unions.
-/
open Finset
namespace Rg
variable {α β R : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {G : SimpleGraph α} {g : SimpleGraph β} {π : β → α}

/-- The small blocks in the big blocks of `T`. -/
def lsA_pre (π : β → α) (T : Finset α) : Finset β := univ.filter fun b => π b ∈ T
omit [DecidableEq β] [Fintype α] in
lemma lsA_mem_pre {T : Finset α} {b : β} : b ∈ lsA_pre π T ↔ π b ∈ T := by simp [lsA_pre]
omit [Fintype α] in
lemma lsA_pre_union (A B : Finset α) : lsA_pre π (A ∪ B) = lsA_pre π A ∪ lsA_pre π B := by ext b; simp [lsA_mem_pre]
omit [DecidableEq β] [Fintype α] in
lemma lsA_pre_far (hπ : ∀ b b', g.Adj b b' → π b = π b' ∨ G.Adj (π b) (π b')) {A B : Finset α} (h : alg_Far G A B) : alg_Far g (lsA_pre π A) (lsA_pre π B) :=
  fun x hx y hy => ⟨fun e => (h _ (lsA_mem_pre.1 hx) _ (lsA_mem_pre.1 hy)).1 (by rw [e]), fun e => by
    have q := h _ (lsA_mem_pre.1 hx) _ (lsA_mem_pre.1 hy)
    rcases hπ _ _ e with h1 | h1
    · exact q.1 h1
    · exact q.2 h1⟩
omit [Fintype α] in
lemma lsA_sub_pre_image (X : Finset β) : X ⊆ lsA_pre π (X.image π) := fun _ hb => lsA_mem_pre.2 (mem_image_of_mem _ hb)
omit [Fintype α] in
lemma lsA_image_sub {T : Finset α} {X : Finset β} : X.image π ⊆ T ↔ X ⊆ lsA_pre π T := by
  rw [image_subset_iff]; exact ⟨fun h b hb => lsA_mem_pre.2 (h b hb), fun h b hb => lsA_mem_pre.1 (h hb)⟩

variable [CommSemiring R]
/-- One term. -/
noncomputable def lsA_tm (g : SimpleGraph β) (π : β → α) (x d : α → R) (I : β → R) (K : Finset β → R) (T : Finset α) (X : Finset β) : R :=
  (∏ a ∈ T \ X.image π, x a) * ((∏ a ∈ X.image π, d a) * ((∏ b ∈ lsA_pre π (X.image π) \ X, I b) * ext g K X))
/-- The activity before the expectation. -/
noncomputable def lsA_m (g : SimpleGraph β) (π : β → α) (x d : α → R) (I : β → R) (K : Finset β → R) (T : Finset α) : R :=
  ∑ X ∈ (lsA_pre π T).powerset, lsA_tm g π x d I K T X

variable {x d : α → R} {I : β → R} {K : Finset β → R}
theorem lsA_expand (hx : ∀ a, d a * ∏ b ∈ lsA_pre π {a}, I b = 1 + x a) :
    (∏ a, d a) * circ g I K univ = ∑ T : Finset α, lsA_m g π x d I K T := by
  have h1 : ∀ X : Finset β, (∏ a, d a) * ((∏ b ∈ univ \ X, I b) * ext g K X) = ∑ T ∈ univ.filter (fun T : Finset α => X.image π ⊆ T), lsA_tm g π x d I K T X := by
    intro X
    set V := X.image π with hV
    have e1 : univ \ X = (lsA_pre π V \ X) ∪ lsA_pre π Vᶜ := by
      ext b
      have : b ∈ X → π b ∈ V := fun h => mem_image_of_mem _ h
      simp only [mem_sdiff, mem_univ, true_and, mem_union, lsA_mem_pre, mem_compl]; tauto
    have e2 : Disjoint (lsA_pre π V \ X) (lsA_pre π Vᶜ) := by
      rw [disjoint_left]; intro b h1 h2
      simp only [mem_sdiff, lsA_mem_pre, mem_compl] at h1 h2; tauto
    have e3 : ∏ b ∈ lsA_pre π Vᶜ, I b = ∏ a ∈ Vᶜ, ∏ b ∈ lsA_pre π {a}, I b := by
      rw [← prod_biUnion]
      · refine prod_congr ?_ fun _ _ => rfl
        ext b; simp [lsA_mem_pre]
      · intro a _ a' _ h
        rw [Function.onFun, disjoint_left]; intro b h1 h2
        simp only [lsA_mem_pre, mem_singleton] at h1 h2; exact h (h1.symm.trans h2)
    have e4 : (∏ a ∈ Vᶜ, d a) * ∏ a ∈ Vᶜ, ∏ b ∈ lsA_pre π {a}, I b = ∑ W ∈ Vᶜ.powerset, ∏ a ∈ W, x a := by
      rw [← prod_mul_distrib, prod_congr rfl fun a _ => hx a, prod_one_add]
    rw [e1, prod_union e2, e3, ← prod_mul_prod_compl V d]
    calc _ = ((∏ a ∈ Vᶜ, d a) * ∏ a ∈ Vᶜ, ∏ b ∈ lsA_pre π {a}, I b) * ((∏ a ∈ V, d a) * ((∏ b ∈ lsA_pre π V \ X, I b) * ext g K X)) := by ring
      _ = ∑ W ∈ Vᶜ.powerset, (∏ a ∈ W, x a) * ((∏ a ∈ V, d a) * ((∏ b ∈ lsA_pre π V \ X, I b) * ext g K X)) := by rw [e4, sum_mul]
      _ = _ := by
        refine sum_bij' (fun W _ => V ∪ W) (fun T _ => T \ V) ?_ ?_ ?_ ?_ ?_
        · intro W _; simp
        · intro T _; rw [mem_powerset]; intro a ha; simp only [mem_sdiff, mem_compl] at ha ⊢; exact ha.2
        · intro W hW
          rw [mem_powerset] at hW
          exact union_sdiff_cancel_left (disjoint_left.2 fun a h1 h2 => (mem_compl.1 (hW h2)) h1)
        · intro T hT; exact union_sdiff_of_subset (mem_filter.1 hT).2
        · intro W hW
          rw [mem_powerset] at hW
          rw [lsA_tm, ← hV, union_sdiff_cancel_left (disjoint_left.2 fun a h1 h2 => (mem_compl.1 (hW h2)) h1)]
  rw [circ, mul_sum, sum_congr rfl fun X _ => h1 X]
  simp only [sum_filter, lsA_m]
  rw [powerset_univ, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext X; simp [lsA_image_sub]

theorem lsA_m_empty : lsA_m g π x d I K ∅ = 1 := by
  have : lsA_pre π (∅ : Finset α) = ∅ := by ext b; simp [lsA_mem_pre]
  simp [lsA_m, lsA_tm, this, alg_ext_empty]

theorem lsA_m_union (hπ : ∀ b b', g.Adj b b' → π b = π b' ∨ G.Adj (π b) (π b')) {A B : Finset α} (h : alg_Far G A B) :
    lsA_m g π x d I K (A ∪ B) = lsA_m g π x d I K A * lsA_m g π x d I K B := by
  have hf := lsA_pre_far (g := g) hπ h
  have hd := disjoint_left.1 hf.disjoint
  have hD := disjoint_left.1 h.disjoint
  rw [lsA_m, lsA_m, lsA_m, sum_mul_sum, ← sum_product', lsA_pre_union]
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun Y _ => (Y ∩ lsA_pre π A, Y ∩ lsA_pre π B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro Y _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · rintro ⟨X, Y⟩ hp
    simp only [mem_product, mem_powerset] at hp
    simp only [Prod.mk.injEq]
    constructor <;> ext z <;> simp only [mem_inter, mem_union] <;> have h1 := @hp.1 z <;> have h2 := @hp.2 z <;> have h3 := @hd z <;> tauto
  · intro Y hY
    rw [mem_powerset] at hY
    rw [← inter_union_distrib_left, inter_eq_left.2 hY]
  · rintro ⟨X, Y⟩ hp
    simp only [mem_product, mem_powerset] at hp
    have iX := lsA_image_sub.2 hp.1
    have iY := lsA_image_sub.2 hp.2
    simp only [lsA_tm]
    have hiD : Disjoint (X.image π) (Y.image π) := h.disjoint.mono iX iY
    have e1 : (A ∪ B) \ (X ∪ Y).image π = (A \ X.image π) ∪ (B \ Y.image π) := by
      rw [image_union]; ext z; simp only [mem_sdiff, mem_union]
      have h1 := @iX z; have h2 := @iY z; have h3 := @hD z; tauto
    have e2 : lsA_pre π ((X ∪ Y).image π) \ (X ∪ Y) = (lsA_pre π (X.image π) \ X) ∪ (lsA_pre π (Y.image π) \ Y) := by
      rw [image_union, lsA_pre_union]; ext z; simp only [mem_sdiff, mem_union]
      have h1 := @hp.1 z; have h2 := @hp.2 z; have h3 := @hd z
      have h4 : z ∈ lsA_pre π (X.image π) → z ∈ lsA_pre π A := fun q => lsA_mem_pre.2 (iX (lsA_mem_pre.1 q))
      have h5 : z ∈ lsA_pre π (Y.image π) → z ∈ lsA_pre π B := fun q => lsA_mem_pre.2 (iY (lsA_mem_pre.1 q))
      tauto
    have d1 : Disjoint (lsA_pre π (X.image π) \ X) (lsA_pre π (Y.image π) \ Y) := by
      rw [disjoint_left]; intro z q1 q2
      exact hd (lsA_mem_pre.2 (iX (lsA_mem_pre.1 (mem_sdiff.1 q1).1))) (lsA_mem_pre.2 (iY (lsA_mem_pre.1 (mem_sdiff.1 q2).1)))
    rw [e1, e2, prod_union (h.disjoint.mono sdiff_subset sdiff_subset), prod_union d1, image_union, prod_union hiD, alg_ext_union K (hf.mono hp.1 hp.2)]
    ring
end Rg
