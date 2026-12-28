import FixedCoupling.RgLsA1
/-!
Package S4b (first half), part 2: combinatorics of **Lemma 7(b)**, simplified. All terms with `X ≠ ∅`: one component `X₁` is marked, a factor `lam` per
block pays for the big blocks that `X` meets, and the rest is one circle product. No minimal covers, no closure lemma.
-/
open Finset
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {G : SimpleGraph α} {g : SimpleGraph β} {π : β → α}

/-- The sum over the marked component. -/
noncomputable def lsA_mk (g : SimpleGraph β) (I : β → ℝ≥0∞) (K : Finset β → ℝ≥0∞) (B : Finset β) : ℝ≥0∞ :=
  open Classical in ∑ X₁ ∈ B.powerset.filter (Conn g), K X₁ * circ g I K (B \ X₁)

omit [Fintype β] in
lemma lsA_mark_one (I : β → ℝ≥0∞) (K : Finset β → ℝ≥0∞) (B : Finset β) (s : Finset (Finset β)) (hs : ∀ X ∈ s, X ⊆ B ∧ X.Nonempty) :
    ∑ X ∈ s, (∏ b ∈ B \ X, I b) * ext g K X ≤ lsA_mk g I K B := by
  classical
  have h1 : ∀ X ∈ s, (∏ b ∈ B \ X, I b) * ext g K X ≤
      ∑ X₁ ∈ B.powerset.filter (Conn g), if X₁ ⊆ X then K X₁ * ((∏ b ∈ (B \ X₁) \ (X \ X₁), I b) * ext g K (X \ X₁)) else 0 := by
    intro X hX
    obtain ⟨hB, x, hx⟩ := hs X hX
    obtain ⟨X₁, h1, -⟩ := alg_exists_comp (G := g) hx
    obtain ⟨h2, h3, h4⟩ := alg_mem_comps.1 h1
    refine le_trans ?_ (single_le_sum (f := fun X₁ => if X₁ ⊆ X then K X₁ * ((∏ b ∈ (B \ X₁) \ (X \ X₁), I b) * ext g K (X \ X₁)) else 0)
      (fun _ _ => zero_le) (mem_filter.2 ⟨mem_powerset.2 (h2.trans hB), h3⟩))
    have hf : alg_Far g X₁ (X \ X₁) := fun a ha b hb => ⟨fun e => (mem_sdiff.1 hb).2 (e ▸ ha), h4 a ha b (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2⟩
    have e1 : ext g K X = K X₁ * ext g K (X \ X₁) := by
      rw [← alg_ext_conn (G := g) K h3, ← alg_ext_union K hf, union_sdiff_of_subset h2]
    have e2 : (B \ X₁) \ (X \ X₁) = B \ X := by
      ext z; simp only [mem_sdiff]; have := @h2 z; tauto
    simp only [h2, ite_true]
    rw [e1, e2]; exact le_of_eq (by ring)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, lsA_mk]
  refine sum_le_sum fun X₁ hX₁ => ?_
  rw [circ, mul_sum, ← sum_filter]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (s := (s.filter (X₁ ⊆ ·)).image (· \ X₁)) ?_)
  · rw [sum_image]
    intro X hX Y hY h
    rw [← union_sdiff_of_subset (mem_filter.1 hX).2, ← union_sdiff_of_subset (mem_filter.1 hY).2]; exact congrArg (X₁ ∪ ·) h
  · intro Z hZ
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hZ
    exact mem_powerset.2 (sdiff_subset_sdiff (hs X (mem_filter.1 hX).1).1 Subset.rfl)

omit [DecidableEq β] [Fintype β] in
lemma lsA_ext_lam [DecidableEq β] {lam : ℝ≥0∞} (h1 : 1 ≤ lam) (h2 : lam ≠ ⊤) (K : Finset β → ℝ≥0∞) (X : Finset β) {n : ℕ} (hn : n ≤ X.card) :
    ext g K X ≤ (lam⁻¹) ^ n * ext g (fun Y => lam ^ Y.card * K Y) X := by
  have e : ext g (fun Y => lam ^ Y.card * K Y) X = lam ^ X.card * ext g K X := by
    rw [ext, prod_mul_distrib, prod_pow_eq_pow_sum, ext]
    congr 2
    have := alg_sup_comps (G := g) X
    conv_rhs => rw [← this, sup_eq_biUnion]
    rw [card_biUnion]
    · rfl
    · intro Y hY Y' hY' h; exact (alg_comps_far hY hY' h).disjoint
  have h0 : lam ≠ 0 := (zero_lt_one.trans_le h1).ne'
  rw [e, ← mul_assoc]
  refine le_mul_of_one_le_left zero_le ?_
  calc (1 : ℝ≥0∞) = (lam⁻¹) ^ n * lam ^ n := by rw [← mul_pow, ENNReal.inv_mul_cancel h0 h2, one_pow]
    _ ≤ _ := by gcongr

omit [Fintype α] in
theorem lsA_mark {lam : ℝ≥0∞} (h1 : 1 ≤ lam) (h2 : lam ≠ ⊤) (x d : α → ℝ≥0∞) (I : β → ℝ≥0∞) (K : Finset β → ℝ≥0∞) (T : Finset α) :
    ∑ X ∈ (lsA_pre π T).powerset.erase ∅, lsA_tm g π x d I K T X ≤
      ∑ V ∈ T.powerset.erase ∅, (∏ a ∈ T \ V, x a) * ((∏ a ∈ V, d a) * ((lam⁻¹) ^ V.card * lsA_mk g I (fun Y => lam ^ Y.card * K Y) (lsA_pre π V))) := by
  classical
  have hm : ∀ X ∈ (lsA_pre π T).powerset.erase ∅, X.image π ∈ T.powerset.erase ∅ := fun X hX => by
    obtain ⟨h3, h4⟩ := mem_erase.1 hX
    exact mem_erase.2 ⟨fun e => h3 (image_eq_empty.1 e), mem_powerset.2 (lsA_image_sub.2 (mem_powerset.1 h4))⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun V _ => ?_
  calc _ ≤ ∑ X ∈ (lsA_pre π T).powerset.erase ∅ with X.image π = V, (∏ a ∈ T \ V, x a) * ((∏ a ∈ V, d a) * ((lam⁻¹) ^ V.card *
        ((∏ b ∈ lsA_pre π V \ X, I b) * ext g (fun Y => lam ^ Y.card * K Y) X))) := by
        refine sum_le_sum fun X hX => ?_
        obtain ⟨-, rfl⟩ := mem_filter.1 hX
        rw [lsA_tm]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        refine (mul_le_mul_right (lsA_ext_lam (g := g) h1 h2 K X (n := (X.image π).card) card_image_le) _).trans (le_of_eq ?_)
        ring
    _ ≤ _ := by
        rw [← mul_sum, ← mul_sum, ← mul_sum]
        gcongr
        refine lsA_mark_one _ _ _ _ fun X hX => ?_
        obtain ⟨h3, rfl⟩ := mem_filter.1 hX
        exact ⟨lsA_sub_pre_image X, nonempty_iff_ne_empty.2 (mem_erase.1 h3).1⟩
end Rg
