import FixedCoupling.RgBnd2
import FixedCoupling.RgAlg2
import FixedCoupling.RgClos2

/-!
# The true `b^sq` on `ℤ⁴` and on the torus, and Lemma 5 for the `Rp` of Lemma 3

* `Rg.bnd_Rp_eq`: the `Rp` of `RgAlg2` (for which `I ∘ K = I ∘ Rp` is proved there) is the `Rp` of
  `RgBnd2`, with `b^sq = alg_hull (Small G) Λ b`, the union of the small polymers in `Λ` that
  contain `b`.
* `Rg.bnd_card_hull`: `|b^sq| ≤ 31^4` on `ℤ⁴` and on every torus (T6 note, Section 2).
* `Rg.bnd_hull_grid`, `Rg.bnd_card_hull_grid`: on `ℤ⁴`, `b^sq` is exactly the set of the blocks at sup
  distance at most `15` from `b`, and it has `31^4` elements (`small_coupling_revised.tex`,
  (T6)(b)), if `Λ` contains this cube.
* `Rg.bnd_lemma5_grid`, `Rg.bnd_lemma5_torus`: Lemma 5, both claims, with `s = 31^4` and no
  hypothesis on `b^sq`.

Differences from the text: as in `RgBnd2`. `Λ` is any finite set of blocks (`univ` on the torus
gives the text). On a torus with fewer than 31 blocks in a direction `b^sq` has fewer than `31^4`
elements, so there only the upper bound is stated.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Rg

section link
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {R : Type*} [CommRing R]

theorem bnd_J_eq (I : α → R) (J : α → Finset α → R) (X : Finset α) :
    alg_J (Small G) I J X = bnd_J G I J X := rfl

/-- The two definitions of `Rp` agree. -/
theorem bnd_Rp_eq (Λ : Finset α) (I : α → R) (K : Finset α → R) (J : α → Finset α → R)
    (X : Finset α) :
    alg_Rp G (Small G) Λ I K J X = bnd_Rp G (alg_hull (Small G) Λ) I K J X := by
  classical
  unfold alg_Rp bnd_Rp bnd_pairs
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun Y _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  have hiff : (alg_Far G Y Z ∧ ∀ Z' ∈ comps G Z, Small G Z') ↔
      (Disjoint Y Z ∧ (∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z) ∧ ∀ W ∈ comps G Z, Small G W) := by
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h.disjoint, fun y hy z hz => (h y hy z hz).2, h'⟩
    · rintro ⟨h, h', h''⟩
      exact ⟨fun x hx y hy => ⟨fun e => disjoint_left.1 h hx (e ▸ hy), h' x hx y hy⟩, h''⟩
  simp only [hiff]
  split_ifs with h
  · unfold bnd_RpInner
    rw [sum_filter]
    refine sum_congr rfl fun f _ => ?_
    simp only [sup_eq_biUnion, eq_comm (a := X), bnd_J_eq]
  · rfl

end link

/-! ### The size of `b^sq` -/

section box
variable {A : Type*} [CommRing A] [DecidableEq A]

/-- The blocks at distance at most `n` from `b`. -/
def bnd_box (n : ℕ) (b : Fin 4 → A) : Finset (Fin 4 → A) :=
  (Fintype.piFinset fun _ : Fin 4 => Icc (-(n : ℤ)) n).image fun z i => b i + (z i : A)

theorem bnd_mem_box {n : ℕ} {b x : Fin 4 → A} :
    x ∈ bnd_box n b ↔ ∃ z : Fin 4 → ℤ, (∀ i, |z i| ≤ n) ∧ ∀ i, x i = b i + (z i : A) := by
  simp only [bnd_box, mem_image, Fintype.mem_piFinset, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, fun _ => rfl⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, funext fun i => (h i).symm⟩

theorem bnd_card_box (n : ℕ) (b : Fin 4 → A) : (bnd_box n b).card ≤ (2 * n + 1) ^ 4 := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

/-- Neighbours differ by `-1`, `0` or `1` in every coordinate. -/
def bnd_Step (G : SimpleGraph (Fin 4 → A)) : Prop :=
  ∀ x y, G.Adj x y → ∀ i, ∃ e : ℤ, |e| ≤ 1 ∧ y i = x i + (e : A)

theorem bnd_box_mono {m n : ℕ} (h : m ≤ n) (b : Fin 4 → A) : bnd_box m b ⊆ bnd_box n b := by
  intro x hx
  obtain ⟨z, hz, hx⟩ := bnd_mem_box.1 hx
  exact bnd_mem_box.2 ⟨z, fun i => (hz i).trans (by exact_mod_cast h), hx⟩

/-- A connected polymer that contains `b` lies in the box of radius `|W| - 1` around `b`. -/
theorem bnd_conn_box {G : SimpleGraph (Fin 4 → A)} (hG : bnd_Step G) {W : Finset (Fin 4 → A)}
    (hW : Conn G W) {b : Fin 4 → A} (hb : b ∈ W) : W ⊆ bnd_box (W.card - 1) b := by
  classical
  have key : ∀ u v : (W : Set (Fin 4 → A)), ∀ p : (G.induce (W : Set (Fin 4 → A))).Walk u v,
      ∀ n, u.1 ∈ bnd_box n b → v.1 ∈ bnd_box (n + p.length) b := by
    intro u v p
    induction p with
    | nil => intro n h; simpa using h
    | @cons u v w h p ih =>
      intro n hu
      have h1 : v.1 ∈ bnd_box (n + 1) b := by
        obtain ⟨z, hz, hu⟩ := bnd_mem_box.1 hu
        choose e he he' using hG u.1 v.1 (by simpa using h)
        refine bnd_mem_box.2 ⟨fun i => z i + e i, fun i => ?_, fun i => ?_⟩
        · refine (abs_add_le _ _).trans ?_
          push_cast
          exact add_le_add (hz i) (he i)
        · rw [he' i, hu i]; push_cast; ring
      have := ih (n + 1) h1
      rwa [SimpleGraph.Walk.length_cons, show n + (p.length + 1) = n + 1 + p.length by ring]
  intro c hc
  obtain ⟨p⟩ := hW.preconnected ⟨b, by simpa using hb⟩ ⟨c, by simpa using hc⟩
  have hlt := p.toPath.2.length_lt
  have h0 : b ∈ bnd_box 0 b := bnd_mem_box.2 ⟨0, by simp, by simp⟩
  have h1 := key _ _ p.toPath.1 0 h0
  refine bnd_box_mono ?_ b h1
  have h2 : Fintype.card (W : Set (Fin 4 → A)) = W.card := by simp
  omega

/-- `b^sq` lies in the cube of radius `15`. -/
theorem bnd_hull_subset {G : SimpleGraph (Fin 4 → A)} (hG : bnd_Step G)
    (Λ : Finset (Fin 4 → A)) (b : Fin 4 → A) : alg_hull (Small G) Λ b ⊆ bnd_box 15 b := by
  classical
  unfold alg_hull
  rw [sup_eq_biUnion]
  refine biUnion_subset.2 fun W hW => ?_
  rw [mem_filter] at hW
  refine (bnd_conn_box hG hW.2.1.1 hW.2.2).trans (bnd_box_mono ?_ b)
  have := hW.2.1.2
  omega

theorem bnd_card_hull {G : SimpleGraph (Fin 4 → A)} (hG : bnd_Step G)
    (Λ : Finset (Fin 4 → A)) (b : Fin 4 → A) : (alg_hull (Small G) Λ b).card ≤ 31 ^ 4 :=
  (card_le_card (bnd_hull_subset hG Λ b)).trans (bnd_card_box 15 b)

end box

theorem bnd_step_grid : bnd_Step (A := ℤ) grid := fun x y h i =>
  ⟨y i - x i, by rw [abs_sub_comm]; exact h.2 i, by simp⟩

theorem bnd_step_torus (M : ℕ) : bnd_Step (A := ZMod M) (clos_torus M) := fun x y h i => by
  rcases h.2 i with h | h | h
  · exact ⟨0, by simp, by simp [h]⟩
  · exact ⟨-1, by simp, by simp [h]⟩
  · exact ⟨1, by simp, by simp [h]⟩

/-! ### On `ℤ⁴` the cube is attained -/

theorem bnd_box_conn (n : ℕ) (b : Fin 4 → ℤ) : ∀ c ∈ bnd_box n b, ∃ W : Finset (Fin 4 → ℤ),
    Conn grid W ∧ b ∈ W ∧ c ∈ W ∧ W.card ≤ n + 1 ∧ W ⊆ bnd_box n b := by
  induction n with
  | zero =>
    intro c hc
    obtain ⟨z, hz, h⟩ := bnd_mem_box.1 hc
    have hcb : c = b := funext fun i => by
      have h1 : z i = 0 := by simpa using hz i
      rw [h i, h1]; simp
    subst hcb
    exact ⟨{c}, bnd_conn_singleton c, by simp, by simp, by simp, by simpa using hc⟩
  | succ n ih =>
    intro c hc
    obtain ⟨z, hz, h⟩ := bnd_mem_box.1 hc
    have hs : ∀ i, |(z i).sign| ≤ 1 ∧ |z i - (z i).sign| ≤ n := fun i => by
      have := hz i
      push_cast at this
      rw [abs_le] at this ⊢
      rw [abs_le]
      rcases lt_trichotomy (z i) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; omega
      · rw [h]; simp
      · rw [Int.sign_eq_one_of_pos h]; omega
    have hc' : (fun i => c i - (z i).sign) ∈ bnd_box n b :=
      bnd_mem_box.2 ⟨fun i => z i - (z i).sign, fun i => (hs i).2, fun i => by
        have := h i
        simp only [Int.cast_id] at this ⊢
        omega⟩
    obtain ⟨W, hW, hbW, hcW, hcard, hsub⟩ := ih _ hc'
    have hsub' := hsub.trans (bnd_box_mono n.le_succ b)
    by_cases heq : c ∈ W
    · exact ⟨W, hW, hbW, heq, by omega, hsub'⟩
    · refine ⟨W ∪ {c}, bnd_conn_union hW (bnd_conn_singleton c) hcW (mem_singleton_self c) ?_,
        mem_union_left _ hbW, by simp, (card_union_le _ _).trans (by simpa using hcard),
        union_subset hsub' (by simpa using hc)⟩
      refine ⟨fun e => heq (e ▸ hcW), fun i => ?_⟩
      have := (hs i).1
      rwa [show c i - (z i).sign - c i = -(z i).sign by ring, abs_neg]

/-- On `ℤ⁴`, `b^sq` is the cube of the blocks at distance at most `15` from `b`. -/
theorem bnd_hull_grid {Λ : Finset (Fin 4 → ℤ)} {b : Fin 4 → ℤ}
    (hΛ : (Fintype.piFinset fun i => Icc (b i - 15) (b i + 15)) ⊆ Λ) :
    alg_hull (Small grid) Λ b = Fintype.piFinset fun i => Icc (b i - 15) (b i + 15) := by
  have hbox : bnd_box 15 b = Fintype.piFinset fun i => Icc (b i - 15) (b i + 15) := by
    ext x
    rw [bnd_mem_box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨z, hz, h⟩ i
      have h1 := abs_le.1 (hz i)
      have h2 := h i
      simp only [Int.cast_id] at h2
      push_cast at h1
      rw [mem_Icc]
      omega
    · intro h
      refine ⟨fun i => x i - b i, fun i => ?_, fun i => by simp⟩
      have := mem_Icc.1 (h i)
      rw [abs_le]
      push_cast
      omega
  rw [← hbox] at hΛ ⊢
  refine Subset.antisymm (bnd_hull_subset bnd_step_grid Λ b) fun c hc => ?_
  have hall := bnd_box_conn 15 b
  have hex := hall c hc
  obtain ⟨W, hW, hbW, hcW, hcard, hsub⟩ := hex
  exact alg_subset_hull (sm := Small grid) ⟨hW, hcard⟩ (hsub.trans hΛ) hbW hcW

theorem bnd_card_hull_grid {Λ : Finset (Fin 4 → ℤ)} {b : Fin 4 → ℤ}
    (hΛ : (Fintype.piFinset fun i => Icc (b i - 15) (b i + 15)) ⊆ Λ) :
    (alg_hull (Small grid) Λ b).card = 31 ^ 4 := by
  rw [bnd_hull_grid hΛ, Fintype.card_piFinset]
  have : ∀ i : Fin 4, (Icc (b i - 15) (b i + 15)).card = 31 := fun i => by
    rw [Int.card_Icc]
    have : b i + 15 + 1 - (b i - 15) = 31 := by ring
    rw [this]; rfl
  rw [prod_congr rfl fun i _ => this i, prod_const, card_univ, Fintype.card_fin]

/-! ### Lemma 5 on the lattice and on the torus -/

section final
variable {R : Type*} [CommRing R] {N : RingSeminorm R}

theorem bnd_lemma5_step {A : Type*} [CommRing A] [DecidableEq A] {G : SimpleGraph (Fin 4 → A)}
    (hG : bnd_Step G) {I : (Fin 4 → A) → R} {K : Finset (Fin 4 → A) → R}
    {J : (Fin 4 → A) → Finset (Fin 4 → A) → R} {g : (Fin 4 → A) → ℝ} {ρ a δ C α₁ α₂ : ℝ}
    (h : bnd_Hyp5 G N (31 ^ 4) I K J g ρ a δ C α₁ α₂) (Λ : Finset (Fin 4 → A))
    {X : Finset (Fin 4 → A)} (hX : Conn G X) :
    N (alg_Rp G (Small G) Λ I K J X) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₂) * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b ∧
    N (alg_Rp G (Small G) Λ I K J X - (K X - bnd_J G I J X)) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₁ ^ (1 / 2 : ℝ) * α₂) *
        wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  rw [bnd_Rp_eq]
  exact ⟨bnd_lemma5_first h (bnd_card_hull hG Λ) hX, bnd_lemma5_second h (bnd_card_hull hG Λ) hX⟩

/-- **Lemma 5 on `ℤ⁴`**, both claims. -/
theorem bnd_lemma5_grid {I : (Fin 4 → ℤ) → R} {K : Finset (Fin 4 → ℤ) → R}
    {J : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ) → R} {g : (Fin 4 → ℤ) → ℝ} {ρ a δ C α₁ α₂ : ℝ}
    (h : bnd_Hyp5 grid N (31 ^ 4) I K J g ρ a δ C α₁ α₂) (Λ : Finset (Fin 4 → ℤ))
    {X : Finset (Fin 4 → ℤ)} (hX : Conn grid X) :
    N (alg_Rp grid (Small grid) Λ I K J X) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₂) * wt grid ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b ∧
    N (alg_Rp grid (Small grid) Λ I K J X - (K X - bnd_J grid I J X)) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₁ ^ (1 / 2 : ℝ) * α₂) *
        wt grid ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b :=
  bnd_lemma5_step bnd_step_grid h Λ hX

/-- **Lemma 5 on the torus** with `M` blocks in each direction, both claims. -/
theorem bnd_lemma5_torus (M : ℕ) {I : (Fin 4 → ZMod M) → R} {K : Finset (Fin 4 → ZMod M) → R}
    {J : (Fin 4 → ZMod M) → Finset (Fin 4 → ZMod M) → R} {g : (Fin 4 → ZMod M) → ℝ}
    {ρ a δ C α₁ α₂ : ℝ}
    (h : bnd_Hyp5 (clos_torus M) N (31 ^ 4) I K J g ρ a δ C α₁ α₂) (Λ : Finset (Fin 4 → ZMod M))
    {X : Finset (Fin 4 → ZMod M)} (hX : Conn (clos_torus M) X) :
    N (alg_Rp (clos_torus M) (Small (clos_torus M)) Λ I K J X) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₂) * wt (clos_torus M) ρ X ^ (a * (1 - δ)) *
        ∏ b ∈ X, g b ∧
    N (alg_Rp (clos_torus M) (Small (clos_torus M)) Λ I K J X -
        (K X - bnd_J (clos_torus M) I J X)) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₁ ^ (1 / 2 : ℝ) * α₂) *
        wt (clos_torus M) ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b :=
  bnd_lemma5_step (bnd_step_torus M) h Λ hX

end final

end Rg
