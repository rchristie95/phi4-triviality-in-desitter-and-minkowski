import FixedCoupling.RgStF1
/-! # Package 6: 6b, the reblocking identity (Map 3) -/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
namespace Rg

section comb
variable {L N j : ℕ} [NeZero L]
/-- Splitting a set of blocks along far sets of blocks of the next scale. -/
theorem stF_sum_split {R : Type*} [CommRing R] (hL : 81 ≤ L) (hj : j + 1 < N) (It : st_Blk L N j → R) (a : Finset (st_Blk L N j) → R)
    (ha : ∀ X₁ X₂ : Finset (st_Blk L N (j + 1)), alg_Far (st_G L N (j + 1)) X₁ X₂ → ∀ Y₁ ⊆ st_pre X₁, ∀ Y₂ ⊆ st_pre X₂,
      a (Y₁ ∪ Y₂) = a Y₁ * a Y₂) {X₁ X₂ : Finset (st_Blk L N (j + 1))} (h : alg_Far (st_G L N (j + 1)) X₁ X₂) :
    ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X₁ ∪ X₂), (∏ b ∈ st_pre (X₁ ∪ X₂) \ Y, It b) * a Y =
      (∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X₁), (∏ b ∈ st_pre X₁ \ Y, It b) * a Y) *
      ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X₂), (∏ b ∈ st_pre X₂ \ Y, It b) * a Y := by
  have hd := (stF_far_pre hL hj h).disjoint
  have hd' := h.disjoint
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 ∪ p.2) (fun Y => (Y ∩ st_pre X₁, Y ∩ st_pre X₂)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Y₁, Y₂⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    rw [image_union, hp.1, hp.2]
  · intro Y hY
    simp only [mem_product, mem_filter, mem_univ, true_and] at hY ⊢
    constructor
    · ext B; simp only [mem_image, mem_inter, stF_mem_pre]
      constructor
      · rintro ⟨b, ⟨-, h2⟩, rfl⟩; exact h2
      · intro hB
        have : B ∈ Y.image st_up := hY ▸ mem_union_left _ hB
        obtain ⟨b, hb, rfl⟩ := mem_image.1 this
        exact ⟨b, ⟨hb, hB⟩, rfl⟩
    · ext B; simp only [mem_image, mem_inter, stF_mem_pre]
      constructor
      · rintro ⟨b, ⟨-, h2⟩, rfl⟩; exact h2
      · intro hB
        have : B ∈ Y.image st_up := hY ▸ mem_union_right _ hB
        obtain ⟨b, hb, rfl⟩ := mem_image.1 this
        exact ⟨b, ⟨hb, hB⟩, rfl⟩
  · rintro ⟨Y₁, Y₂⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    have s1 := stF_sub_pre hp.1.subset
    have s2 := stF_sub_pre hp.2.subset
    have d1 : ∀ b ∈ Y₁, b ∉ (st_pre X₂ : Finset (st_Blk L N j)) := fun b hb => disjoint_left.1 hd (s1 hb)
    have d2 : ∀ b ∈ Y₂, b ∉ (st_pre X₁ : Finset (st_Blk L N j)) := fun b hb hc => disjoint_left.1 hd hc (s2 hb)
    refine Prod.ext ?_ ?_
    · ext b; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩; · exact h1
        · exact absurd h2 (d2 b h1)
      · exact fun h1 => ⟨Or.inl h1, s1 h1⟩
    · ext b; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩; · exact absurd h2 (d1 b h1)
        · exact h1
      · exact fun h1 => ⟨Or.inr h1, s2 h1⟩
  · intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY
    have := stF_sub_pre hY.subset
    rw [stF_pre_union] at this
    dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.2 this]
  · rintro ⟨Y₁, Y₂⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    have s1 := stF_sub_pre hp.1.subset
    have s2 := stF_sub_pre hp.2.subset
    dsimp only
    rw [ha X₁ X₂ h Y₁ s1 Y₂ s2, stF_pre_union]
    have e : (st_pre X₁ ∪ st_pre X₂) \ (Y₁ ∪ Y₂) = (st_pre X₁ \ Y₁) ∪ (st_pre X₂ \ Y₂) := by
      ext b; simp only [mem_sdiff, mem_union]
      have a1 : b ∈ Y₁ → b ∈ st_pre X₁ := @s1 b
      have a2 : b ∈ Y₂ → b ∈ st_pre X₂ := @s2 b
      have a3 : b ∈ st_pre X₁ → b ∉ st_pre X₂ := fun h => disjoint_left.1 hd h
      tauto
    rw [e, prod_union (hd.mono sdiff_subset sdiff_subset)]; ring

/-- **Reblocking**, the algebra: `∑_Y It^{Λ∖Y} a(Y) = (It ∘₊ M)(Λ)`, if `a` factorises over far sets. -/
theorem stF_reblock {R : Type*} [CommRing R] (hL : 81 ≤ L) (hj : j + 1 < N) (It : st_Blk L N j → R) (a : Finset (st_Blk L N j) → R)
    (h0 : a ∅ = 1)
    (ha : ∀ X₁ X₂ : Finset (st_Blk L N (j + 1)), alg_Far (st_G L N (j + 1)) X₁ X₂ → ∀ Y₁ ⊆ st_pre X₁, ∀ Y₂ ⊆ st_pre X₂,
      a (Y₁ ∪ Y₂) = a Y₁ * a Y₂) :
    ∑ Y : Finset (st_Blk L N j), (∏ b ∈ univ \ Y, It b) * a Y = circ (st_G L N (j + 1)) (fun B => ∏ b ∈ st_pre {B}, It b)
      (fun X => ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X), (∏ b ∈ st_pre X \ Y, It b) * a Y) univ := by
  set F : Finset (st_Blk L N (j + 1)) → R := fun X =>
    ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X), (∏ b ∈ st_pre X \ Y, It b) * a Y with hF
  have F0 : F ∅ = 1 := by
    simp only [hF, image_eq_empty]
    rw [filter_eq' univ ∅, ite_eq_left (mem_univ _), sum_singleton, h0]
    have : (st_pre (∅ : Finset (st_Blk L N (j + 1))) : Finset (st_Blk L N j)) = ∅ := by ext b; simp [stF_mem_pre]
    rw [this]; simp
  have Fm : ∀ X, F X = ext (st_G L N (j + 1)) F X := fun X =>
    alg_eq_ext_of_mul F0 (Λ := X) (fun X₁ X₂ _ h => stF_sum_split hL hj It a ha h) Subset.rfl
  unfold circ
  simp only [← Fm]
  rw [powerset_univ, ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun Y : Finset (st_Blk L N j) => Y.image st_up)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun X _ => ?_
  rw [hF, mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  have hY' := stF_sub_pre (mem_filter.1 hY).2.subset
  rw [← mul_assoc]
  congr 1
  have e1 : ∏ B ∈ univ \ X, ∏ b ∈ (st_pre {B} : Finset (st_Blk L N j)), It b = ∏ b ∈ univ \ st_pre X, It b := by
    rw [← prod_fiberwise_of_maps_to (s := univ \ st_pre X) (t := univ \ X) (g := st_up)
      (fun b hb => by simpa [stF_mem_pre] using hb)]
    refine prod_congr rfl fun B hB => prod_congr ?_ fun _ _ => rfl
    ext b; simp only [stF_mem_pre, mem_singleton, mem_filter, mem_sdiff, mem_univ, true_and] at hB ⊢
    exact ⟨fun h => ⟨h ▸ hB, h⟩, fun h => h.2⟩
  rw [e1, ← prod_union (disjoint_left.2 fun b h1 h2 => (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1)]
  refine prod_congr ?_ fun _ _ => rfl
  ext b; simp only [mem_union, mem_sdiff, mem_univ, true_and]
  have a1 : b ∈ Y → b ∈ st_pre X := @hY' b
  tauto
end comb

theorem st_6b (h5e : Spec5e) : Spec6b := by
  intro E hE It Ih k hI hk hint
  have hL := hE.sc.hL
  have hj := hE.sc.hj
  funext φ
  set c : Finset E.Bk → E.Fld → ℂ := fun Y ζ =>
    circ E.G (fun b => Ih b (φ + ζ) - It b φ) (fun Z => k Z (φ + ζ)) Y with hc
  -- `c Y` as a function of the field
  have hI' : ∀ b, st_Reg (Ih b) (st_nb 15 b) := hI
  have ce : ∀ Y ζ, c Y ζ = circ E.G (fun b => Ih b - fun _ => It b φ) k Y (φ + ζ) := fun Y ζ => by
    rw [← st_circ_eval]; rfl
  have creg : ∀ Y, st_Reg (circ E.G (fun b => Ih b - fun _ => It b φ) k Y) (st_sq Y) := fun Y =>
    stF_circ_reg (fun b => stF_Reg_sub (hI b) (stF_Reg_const _)) hk Y
  have cm : ∀ Y, Measurable (c Y) := fun Y => by
    have : c Y = fun ζ => circ E.G (fun b => Ih b - fun _ => It b φ) k Y (φ + ζ) := funext (ce Y)
    rw [this]
    exact ((creg Y).smooth.continuous.comp (continuous_const.add continuous_id)).measurable
  have cd : ∀ Y, norm_Dep (c Y) (st_sq Y) := fun Y ζ ζ' h => by
    rw [ce, ce]; exact (creg Y).dep _ _ fun x hx => by simp [h x hx]
  have c0 : ∀ ζ, c ∅ ζ = 1 := fun ζ => alg_circ_empty _ _
  have cmul : ∀ (Y : Finset E.Bk) (X₁ X₂ : Finset E.Bp), alg_Far E.Gp X₁ X₂ → ∀ ζ,
      c (Y ∩ st_pre (X₁ ∪ X₂)) ζ = c (Y ∩ st_pre X₁) ζ * c (Y ∩ st_pre X₂) ζ := fun Y X₁ X₂ h ζ => by
    rw [stF_pre_union, inter_union_distrib_left]
    exact alg_circ_union _ _ ((stF_far_pre hL hj h).mono inter_subset_right inter_subset_right)
  have pre0 : (st_pre (∅ : Finset E.Bp) : Finset E.Bk) = ∅ := by ext b; simp [stF_mem_pre]
  have cext : ∀ (Y : Finset E.Bk) (X : Finset E.Bp) ζ, c (Y ∩ st_pre X) ζ = ∏ Z ∈ comps E.Gp X, c (Y ∩ st_pre Z) ζ := fun Y X ζ =>
    alg_eq_ext_of_mul (F := fun X => c (Y ∩ st_pre X) ζ) (Λ := X) (by rw [pre0, inter_empty, c0])
      (fun X₁ X₂ _ h => cmul Y X₁ X₂ h ζ) Subset.rfl
  set a : Finset E.Bk → ℂ := fun Y => ∫ ζ, c Y (WithLp.ofLp ζ) ∂(st_P E.Γ) with ha
  have aext : ∀ (Y : Finset E.Bk) (X : Finset E.Bp), a (Y ∩ st_pre X) = ext E.Gp (fun Z => a (Y ∩ st_pre Z)) X := fun Y X => by
    simp only [ha, cext Y X]
    exact h5e E hE X (fun Z => c (Y ∩ st_pre Z)) fun Z _ => ⟨cm _, stF_dep_mono (cd _) (stF_sq_mono inter_subset_right)⟩
  have a0 : a ∅ = 1 := by
    have := aext ∅ ∅
    simpa [ext, alg_comps_empty] using this
  have key := stF_reblock hL hj (fun b => It b φ) a a0 (fun X₁ X₂ h Y₁ h1 Y₂ h2 => by
    have hd := (stF_far_pre hL hj h).disjoint
    have e1 : (Y₁ ∪ Y₂) ∩ st_pre X₁ = Y₁ := by
      ext b; simp only [mem_inter, mem_union]
      have a1 : b ∈ Y₁ → b ∈ st_pre X₁ := @h1 b
      have a2 : b ∈ Y₂ → b ∈ st_pre X₂ := @h2 b
      have a3 : b ∈ st_pre X₁ → b ∉ st_pre X₂ := fun h => disjoint_left.1 hd h
      tauto
    have e2 : (Y₁ ∪ Y₂) ∩ st_pre X₂ = Y₂ := by
      ext b; simp only [mem_inter, mem_union]
      have a1 : b ∈ Y₁ → b ∈ st_pre X₁ := @h1 b
      have a2 : b ∈ Y₂ → b ∈ st_pre X₂ := @h2 b
      have a3 : b ∈ st_pre X₁ → b ∉ st_pre X₂ := fun h => disjoint_left.1 hd h
      tauto
    have e3 : (Y₁ ∪ Y₂) ∩ st_pre (X₁ ∪ X₂) = Y₁ ∪ Y₂ := by rw [stF_pre_union, inter_eq_left]; exact union_subset_union h1 h2
    rw [← e3, aext, alg_ext_union _ h, ← aext, ← aext, e1, e2])
  have ci : ∀ Y, Integrable (fun ζ => c Y (WithLp.ofLp ζ)) (st_P E.Γ) := fun Y => by
    simp only [hc]; unfold circ
    refine integrable_finsetSum _ fun W hW => ?_
    simp only [st_ext_eval]
    exact hint φ Y W (mem_powerset.1 hW)
  have e1 : ∀ ψ : E.Fld, circ E.G Ih k univ ψ = ∑ Y ∈ (univ : Finset E.Bk).powerset, (∏ b ∈ univ \ Y, It b φ) *
      circ E.G (fun b => Ih b ψ - It b φ) (fun Z => k Z ψ) Y := fun ψ => by
    rw [← st_circ_eval, alg_circ_sub (fun b => Ih b ψ) (fun b => It b φ)]
    exact sum_congr rfl fun Y _ => by rw [← alg_circ_eq_ext]
  have lhs : st_E E.Γ (circ E.G Ih k univ) φ = ∑ Y : Finset E.Bk, (∏ b ∈ univ \ Y, It b φ) * a Y := by
    simp only [st_E, e1]
    rw [integral_finsetSum _ fun Y _ => (ci Y).const_mul _, powerset_univ]
    exact sum_congr rfl fun Y _ => integral_const_mul _ _
  rw [lhs, key, ← st_circ_eval]
  congr 1
  funext B; simp
end Rg
