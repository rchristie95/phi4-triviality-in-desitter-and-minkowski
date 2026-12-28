import FixedCoupling.RgCrT1
import FixedCoupling.RgCrT2
/-!
# Transport between two tori, part 3: polymers of `ℤ⁴` and their images
`crT_Rp_mem`, `crT_circ_mem`: the pair of the values of `Rp` (`circ`) on two tori. `crT_sum_small`: sums over the small polymers that contain a block.
-/
open Finset
set_option linter.unusedSectionVars false
namespace Rg

/-- All coordinates of `Y` differ by at most `r`. -/
def crT_Sp (r : ℤ) (Y : Finset (Fin 4 → ℤ)) : Prop := ∀ c ∈ Y, ∀ c' ∈ Y, ∀ i, |c i - c' i| ≤ r
theorem crT_Sp.mono {r r' : ℤ} {Y Y' : Finset (Fin 4 → ℤ)} (h : crT_Sp r Y) (hY : Y' ⊆ Y) (hr : r ≤ r') : crT_Sp r' Y' :=
  fun c hc c' hc' i => (h c (hY hc) c' (hY hc') i).trans hr
theorem crT_box {n : ℕ} {b x : Fin 4 → ℤ} : x ∈ bnd_box n b ↔ ∀ i, |x i - b i| ≤ n := by
  rw [bnd_mem_box]
  constructor
  · rintro ⟨z, hz, h⟩ i; rw [h i]; simpa using hz i
  · exact fun h => ⟨fun i => x i - b i, h, fun i => by simp⟩
theorem crT_self_box (n : ℕ) (b : Fin 4 → ℤ) : b ∈ bnd_box n b := crT_box.2 fun i => by simp
theorem crT_Sp_box (n : ℕ) (b : Fin 4 → ℤ) : crT_Sp (2 * n) (bnd_box n b) := fun c hc c' hc' i => by
  have h1 := abs_le.1 (crT_box.1 hc i); have h2 := abs_le.1 (crT_box.1 hc' i)
  exact abs_le.2 ⟨by omega, by omega⟩
theorem crT_zero {n : ℕ} {x : ℤ} (h : |x| < n) (hx : (x : ZMod n) = 0) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x n).1 hx) h
theorem crT_inj {n : ℕ} {r : ℤ} (hn : r + 1 ≤ n) {a b : Fin 4 → ℤ} (h : ∀ i, |a i - b i| ≤ r) (e : crT_p n a = crT_p n b) : a = b := funext fun i => by
  have := congrFun e i
  simp only [crT_p] at this
  exact sub_eq_zero.1 (crT_zero ((h i).trans_lt (by omega : r < (n : ℤ))) (by push_cast; rw [this, sub_self]))
theorem crT_adj {n : ℕ} {r : ℤ} (hn : r + 2 ≤ n) {a b : Fin 4 → ℤ} (h : ∀ i, |a i - b i| ≤ r) :
    (clos_torus n).Adj (crT_p n a) (crT_p n b) ↔ grid.Adj a b := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => h1 (e ▸ rfl), fun i => ?_⟩
    have hi := abs_le.1 (h i)
    have key : ∀ e : ℤ, |e| ≤ 1 → (a i : ZMod n) - b i = e → a i - b i = e := fun e he hh => by
      have := abs_le.1 he
      exact sub_eq_zero.1 (crT_zero (n := n) (abs_lt.2 ⟨by omega, by omega⟩) (by push_cast; rw [hh, sub_self]))
    rcases h2 i with h | h | h <;> simp only [crT_p] at h
    · rw [key 0 (by simp) (by rw [h]; simp)]; simp
    · rw [key 1 (by simp) (by rw [h]; simp)]; simp
    · rw [key (-1) (by simp) (by rw [h]; simp)]; simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => h1 (crT_inj (by omega) h e), fun i => ?_⟩
    have := abs_le.1 (h2 i)
    rcases (by omega : a i = b i ∨ a i = b i + 1 ∨ b i = a i + 1) with e | e | e
    · exact Or.inl (by simp [crT_p, e])
    · exact Or.inr (Or.inl (by simp [crT_p, e]))
    · exact Or.inr (Or.inr (by simp [crT_p, e]))

/-- The embedding of a finite set of blocks. -/
def crT_tau {n : ℕ} {r : ℤ} {D : Finset (Fin 4 → ℤ)} (h : crT_Sp r D) (hn : r + 2 ≤ n) : D ↪ (Fin 4 → ZMod n) :=
  ⟨fun c => crT_p n c, fun a b e => Subtype.ext (crT_inj (by omega) (h a a.2 b b.2) e)⟩
theorem crT_tau_adj {n : ℕ} {r : ℤ} {D : Finset (Fin 4 → ℤ)} (h : crT_Sp r D) (hn : r + 2 ≤ n) (a b : D) :
    (clos_torus n).Adj (crT_tau h hn a) (crT_tau h hn b) ↔ (grid.comap ((↑) : D → Fin 4 → ℤ)).Adj a b := crT_adj hn (h a a.2 b b.2)
theorem crT_sub_image {β : Type*} [DecidableEq β] {D W : Finset (Fin 4 → ℤ)} (h : W ⊆ D) (f : (Fin 4 → ℤ) → β) :
    (W.subtype (· ∈ D)).image (fun x : D => f x) = W.image f := by
  ext y; simp only [mem_image, mem_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, h1, h2⟩ => ⟨a, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h h1, h1, h2⟩⟩
theorem crT_val_adj {D : Finset (Fin 4 → ℤ)} (a b : D) :
    grid.Adj (Function.Embedding.subtype (· ∈ D) a) (Function.Embedding.subtype (· ∈ D) b) ↔ (grid.comap ((↑) : D → Fin 4 → ℤ)).Adj a b := Iff.rfl
theorem crT_ConnP {n : ℕ} {r : ℤ} {W : Finset (Fin 4 → ℤ)} (h : crT_Sp r W) (hn : r + 2 ≤ n) : Conn (clos_torus n) (W.image (crT_p n)) ↔ Conn grid W := by
  have h1 := crT_Conn (crT_tau h hn) (crT_tau_adj h hn) (W.subtype (· ∈ W))
  have h2 := crT_Conn (Function.Embedding.subtype (· ∈ W)) crT_val_adj (W.subtype (· ∈ W))
  rw [← h2] at h1
  have e1 : (W.subtype (· ∈ W)).image (crT_tau h hn) = W.image (crT_p n) := crT_sub_image (Subset.refl W) (crT_p n)
  have e2 : (W.subtype (· ∈ W)).image (Function.Embedding.subtype (· ∈ W)) = W := (crT_sub_image (Subset.refl W) id).trans image_id
  rwa [e1, e2] at h1
theorem crT_cardP {n : ℕ} {r : ℤ} {W : Finset (Fin 4 → ℤ)} (h : crT_Sp r W) (hn : r + 2 ≤ n) : (W.image (crT_p n)).card = W.card :=
  card_image_of_injOn fun a ha b hb e => crT_inj (by omega) (h a ha b hb) e
theorem crT_SmallP {n : ℕ} {r : ℤ} {W : Finset (Fin 4 → ℤ)} (h : crT_Sp r W) (hn : r + 2 ≤ n) : Small (clos_torus n) (W.image (crT_p n)) ↔ Small grid W := by
  rw [Small, Small, crT_ConnP h hn, crT_cardP h hn]
/-- The image of a connected polymer is connected, on any torus. -/
theorem crT_Conn_map (n : ℕ) {W : Finset (Fin 4 → ℤ)} (h : Conn grid W) : Conn (clos_torus n) (W.image (crT_p n)) := by
  rw [alg_conn_iff] at h ⊢
  refine ⟨h.1.image _, fun S hS hn hs => ?_⟩
  have hT : W.filter (fun x => crT_p n x ∈ S) = W := h.2 _ (filter_subset _ _) (by
      obtain ⟨y, hy⟩ := hn
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS hy)
      exact ⟨x, mem_filter.2 ⟨hx, hy⟩⟩) fun x hx y hy hyn hadj => by
    rw [mem_filter] at hx hyn
    have hy' : crT_p n y ∉ S := fun e => hyn ⟨hy, e⟩
    refine hs _ hx.2 _ (mem_image_of_mem _ hy) hy' ⟨fun e => hy' (e ▸ hx.2), fun i => ?_⟩
    have := abs_le.1 (hadj.2 i)
    rcases (by omega : x i = y i ∨ x i = y i + 1 ∨ y i = x i + 1) with e | e | e
    · exact Or.inl (by simp [crT_p, e])
    · exact Or.inr (Or.inl (by simp [crT_p, e]))
    · exact Or.inr (Or.inr (by simp [crT_p, e]))
  refine Subset.antisymm hS fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  rw [← hT] at hx; exact (mem_filter.1 hx).2
theorem crT_box_p (n k : ℕ) (c : Fin 4 → ℤ) : bnd_box k (crT_p n c) = (bnd_box k c).image (crT_p n) := by
  ext y; rw [bnd_mem_box, mem_image]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨c + z, crT_box.2 fun i => by simpa using hz i, funext fun i => by simp [crT_p, h i]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => x i - c i, crT_box.1 hx, fun i => by simp [crT_p]⟩
/-- `b^□` on a torus of any size. -/
theorem crT_hull (n : ℕ) [NeZero n] (c : Fin 4 → ℤ) : alg_hull (Small (clos_torus n)) univ (crT_p n c) = (bnd_box 15 c).image (crT_p n) := by
  refine Subset.antisymm ((bnd_hull_subset (bnd_step_torus n) univ _).trans (crT_box_p n 15 c).subset) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  have hall := bnd_box_conn 15 c
  have hex := hall x hx
  obtain ⟨W, h1, h2, h3, h4, _⟩ := hex
  exact alg_subset_hull (sm := Small (clos_torus n)) ⟨crT_Conn_map n h1, card_image_le.trans h4⟩ (subset_univ _) (mem_image_of_mem _ h2) (mem_image_of_mem _ h3)
theorem crT_box_succ {n : ℕ} {b c : Fin 4 → ℤ} (h : c ∈ bnd_box (n + 1) b) : ∃ c' ∈ bnd_box n b, c ∈ bnd_box 1 c' := by
  refine ⟨fun i => c i - (c i - b i).sign, crT_box.2 fun i => ?_, crT_box.2 fun i => ?_⟩ <;> have := abs_le.1 (crT_box.1 h i) <;> push_cast at this <;>
    rcases lt_trichotomy (c i - b i) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;> refine abs_le.2 ⟨?_, ?_⟩ <;> push_cast <;> omega

/-- `Y` with its neighbours. -/
def crT_nb (Y : Finset (Fin 4 → ℤ)) : Finset (Fin 4 → ℤ) := Y.biUnion (bnd_box 1)
theorem crT_nb_sub (Y : Finset (Fin 4 → ℤ)) : Y ⊆ crT_nb Y := fun c hc => mem_biUnion.2 ⟨c, hc, crT_box.2 fun i => by simp⟩
theorem crT_nb_Sp {r : ℤ} {Y : Finset (Fin 4 → ℤ)} (h : crT_Sp r Y) : crT_Sp (r + 2) (crT_nb Y) := fun c hc c' hc' i => by
  obtain ⟨a, ha, ha'⟩ := mem_biUnion.1 hc
  obtain ⟨b, hb, hb'⟩ := mem_biUnion.1 hc'
  have h1 := abs_le.1 (crT_box.1 ha' i); have h2 := abs_le.1 (crT_box.1 hb' i); have h3 := abs_le.1 (h a ha b hb i)
  push_cast at h1 h2
  exact abs_le.2 ⟨by omega, by omega⟩

section
variable {n n' : ℕ} [NeZero n] [NeZero n'] {r : ℤ} {Y : Finset (Fin 4 → ℤ)} {R R' : Type*} [CommRing R] [CommRing R'] (S : Subring (R × R'))
theorem crT_hh (hY : crT_Sp r Y) (hn : r + 4 ≤ n) : ∀ b ∈ Y.subtype (· ∈ crT_nb Y),
    alg_hull (Small (clos_torus n)) univ (crT_tau (crT_nb_Sp hY) (n := n) (by omega) b) ⊆ (Y.subtype (· ∈ crT_nb Y)).image (crT_tau (crT_nb_Sp hY) (by omega)) ∨
      (bnd_box 15 b.1).subtype (· ∈ crT_nb Y) ⊆ Y.subtype (· ∈ crT_nb Y) →
    alg_hull (Small (clos_torus n)) univ (crT_tau (crT_nb_Sp hY) (n := n) (by omega) b) =
      ((bnd_box 15 b.1).subtype (· ∈ crT_nb Y)).image (crT_tau (crT_nb_Sp hY) (by omega)) := by
  intro b hb h
  have hb := mem_subtype.1 hb
  have e1 : alg_hull (Small (clos_torus n)) univ (crT_tau (crT_nb_Sp hY) (n := n) (by omega) b) = (bnd_box 15 b.1).image (crT_p n) := crT_hull n b.1
  have e2 : (Y.subtype (· ∈ crT_nb Y)).image (crT_tau (crT_nb_Sp hY) (n := n) (by omega)) = Y.image (crT_p n) := crT_sub_image (crT_nb_sub Y) (crT_p n)
  rw [e1, e2] at h
  have key : ∀ m ≤ 15, bnd_box m b.1 ⊆ Y := fun m => by
    induction m with
    | zero =>
      intro _ c hc
      have e : c = b.1 := funext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (crT_box.1 hc i))
      rwa [e]
    | succ m ih =>
      intro hm c hc
      obtain ⟨c', h1, h2⟩ := crT_box_succ hc
      have hD : c ∈ crT_nb Y := mem_biUnion.2 ⟨c', ih (by omega) h1, h2⟩
      have hc' := bnd_box_mono hm _ hc
      rcases h with h | h
      · obtain ⟨y, hy, e⟩ := mem_image.1 (h (mem_image_of_mem _ hc'))
        rwa [← crT_inj (r := r + 2) (by omega) (crT_nb_Sp hY y (crT_nb_sub Y hy) c hD) e]
      · exact mem_subtype.1 (h (mem_subtype.2 hc' : (⟨c, hD⟩ : crT_nb Y) ∈ _))
  rw [e1]; exact (crT_sub_image ((key 15 le_rfl).trans (crT_nb_sub Y)) (crT_p n)).symm
theorem crT_image_tau {D : Finset (Fin 4 → ℤ)} {r : ℤ} (h : crT_Sp r D) (hn : r + 2 ≤ n) (W : Finset D) :
    W.image (crT_tau h hn) = (W.image Subtype.val).image (crT_p n) := by rw [image_image]; rfl
/-- **`Rp` on two tori.** -/
theorem crT_Rp_mem (hY : crT_Sp r Y) (hn : r + 4 ≤ n) (hn' : r + 4 ≤ n') {I : (Fin 4 → ZMod n) → R} {I' : (Fin 4 → ZMod n') → R'}
    {K : Finset (Fin 4 → ZMod n) → R} {K' : Finset (Fin 4 → ZMod n') → R'} {J : (Fin 4 → ZMod n) → Finset (Fin 4 → ZMod n) → R}
    {J' : (Fin 4 → ZMod n') → Finset (Fin 4 → ZMod n') → R'} (hI : ∀ c ∈ Y, (I (crT_p n c), I' (crT_p n' c)) ∈ S)
    (hK : ∀ W ⊆ Y, Conn grid W → (K (W.image (crT_p n)), K' (W.image (crT_p n'))) ∈ S)
    (hJ : ∀ W ⊆ Y, Small grid W → ∀ c ∈ W, (J (crT_p n c) (W.image (crT_p n)), J' (crT_p n' c) (W.image (crT_p n'))) ∈ S) :
    (alg_Rp (clos_torus n) (Small (clos_torus n)) univ I K J (Y.image (crT_p n)),
      alg_Rp (clos_torus n') (Small (clos_torus n')) univ I' K' J' (Y.image (crT_p n'))) ∈ S := by
  have hD := crT_nb_Sp hY
  let h : crT_nb Y → Finset (crT_nb Y) := fun b => (bnd_box 15 b.1).subtype (· ∈ crT_nb Y)
  let X := Y.subtype (· ∈ crT_nb Y)
  let G₀ := grid.comap ((↑) : crT_nb Y → Fin 4 → ℤ)
  let τ := crT_tau (n := n) hD (by omega)
  let τ' := crT_tau (n := n') hD (by omega)
  have sX : ∀ W ⊆ X, W.image Subtype.val ⊆ Y := fun W hW c hc => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc; exact mem_subtype.1 (hW hx)
  have e1 := crT_Rp τ (crT_tau_adj hD (by omega)) univ h I K J X (crT_hh hY hn)
  have e2 := crT_Rp τ' (crT_tau_adj hD (by omega)) univ h I' K' J' X (crT_hh hY hn')
  have i1 : X.image τ = Y.image (crT_p n) := crT_sub_image (crT_nb_sub Y) (crT_p n)
  have i2 : X.image τ' = Y.image (crT_p n') := crT_sub_image (crT_nb_sub Y) (crT_p n')
  rw [i1] at e1; rw [i2] at e2
  let I₀ : crT_nb Y → R × R' := fun b => (I (τ b), I' (τ' b))
  let K₀ : Finset (crT_nb Y) → R × R' := fun W => (K (W.image τ), K' (W.image τ'))
  let J₀ : crT_nb Y → Finset (crT_nb Y) → R × R' := fun b W => (J (τ b) (W.image τ), J' (τ' b) (W.image τ'))
  have key := crT_S_mem (G := G₀) S h (I := I₀) (K := K₀) (J := J₀) (X := X) (fun b hb => hI b (mem_subtype.1 hb))
    (fun W hW hc => by
      simp only [K₀, τ, τ', crT_image_tau]
      exact hK _ (sX W hW) ((crT_Conn (Function.Embedding.subtype (· ∈ crT_nb Y)) crT_val_adj W).2 hc))
    (fun W hW hc b hb => by
      simp only [J₀, τ, τ', crT_image_tau]
      exact hJ _ (sX W hW) ((crT_Small (Function.Embedding.subtype (· ∈ crT_nb Y)) crT_val_adj W).2 hc) b (mem_image_of_mem _ hb))
  convert key using 1
  refine Prod.ext ?_ ?_
  · rw [e1]
    refine Eq.trans ?_ (map_sum (RingHom.fst R R') _ _).symm
    exact sum_congr rfl fun q _ => crT_term_map (RingHom.fst R R') G₀ I₀ K₀ J₀ X q
  · rw [e2]
    refine Eq.trans ?_ (map_sum (RingHom.snd R R') _ _).symm
    exact sum_congr rfl fun q _ => crT_term_map (RingHom.snd R R') G₀ I₀ K₀ J₀ X q
/-- **`circ` on two tori.** -/
theorem crT_circ_mem (hY : crT_Sp r Y) (hn : r + 2 ≤ n) (hn' : r + 2 ≤ n') {I : (Fin 4 → ZMod n) → R} {I' : (Fin 4 → ZMod n') → R'}
    {K : Finset (Fin 4 → ZMod n) → R} {K' : Finset (Fin 4 → ZMod n') → R'} (hI : ∀ c ∈ Y, (I (crT_p n c), I' (crT_p n' c)) ∈ S)
    (hK : ∀ W ⊆ Y, Conn grid W → (K (W.image (crT_p n)), K' (W.image (crT_p n'))) ∈ S) :
    (circ (clos_torus n) I K (Y.image (crT_p n)), circ (clos_torus n') I' K' (Y.image (crT_p n'))) ∈ S := by
  let τ := crT_tau (n := n) hY hn
  let τ' := crT_tau (n := n') hY hn'
  let X := Y.subtype (· ∈ Y)
  have i1 : X.image τ = Y.image (crT_p n) := crT_sub_image (Subset.refl Y) (crT_p n)
  have i2 : X.image τ' = Y.image (crT_p n') := crT_sub_image (Subset.refl Y) (crT_p n')
  rw [← i1, ← i2, crT_circ τ (crT_tau_adj hY hn), crT_circ τ' (crT_tau_adj hY hn'), crT_circ_prod]
  refine crT_circ_mem' S (fun b _ => hI b b.2) fun W _ hc => ?_
  simp only [τ, τ', crT_image_tau]
  exact hK _ (fun c hc => by obtain ⟨x, _, rfl⟩ := mem_image.1 hc; exact x.2) ((crT_Conn (Function.Embedding.subtype (· ∈ Y)) crT_val_adj W).2 hc)
end

open Classical in
/-- The small polymers that contain a block, as polymers of `ℤ⁴`. -/
theorem crT_small_eq {n : ℕ} [NeZero n] (hn : 32 ≤ n) (c : Fin 4 → ℤ) :
    univ.filter (fun X => Small (clos_torus n) X ∧ crT_p n c ∈ X) = ((bnd_box 15 c).powerset.filter fun W => Small grid W ∧ c ∈ W).image fun W => W.image (crT_p n) := by
  have hB : crT_Sp 30 (bnd_box 15 c) := (crT_Sp_box 15 c).mono (Subset.refl _) (by norm_num)
  ext X
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    have hX : X ⊆ (bnd_box 15 c).image (crT_p n) := by
      rw [← crT_box_p]; exact (bnd_conn_box (bnd_step_torus n) h1.1 h2).trans (bnd_box_mono (by have := h1.2; omega) _)
    obtain ⟨W, hW, rfl⟩ := subset_image_iff.1 hX
    have hW' : W ⊆ bnd_box 15 c := by exact_mod_cast hW
    refine ⟨W, ⟨hW', (crT_SmallP (hB.mono hW' le_rfl) (by push_cast; omega)).1 h1, ?_⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := mem_image.1 h2
    rwa [← crT_inj (r := 30) (by omega) (hB y (hW' hy) c (crT_self_box 15 c)) e]
  · rintro ⟨W, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(crT_SmallP (hB.mono h1 le_rfl) (by push_cast; omega)).2 h2, mem_image_of_mem _ h3⟩
open Classical in
theorem crT_sum_small {n : ℕ} [NeZero n] (hn : 32 ≤ n) (c : Fin 4 → ℤ) {A : Type*} [AddCommMonoid A] (f : Finset (Fin 4 → ZMod n) → A) :
    ∑ X ∈ univ.filter (fun X => Small (clos_torus n) X ∧ crT_p n c ∈ X), f X =
      ∑ W ∈ (bnd_box 15 c).powerset.filter (fun W => Small grid W ∧ c ∈ W), f (W.image (crT_p n)) := by
  rw [crT_small_eq hn, sum_image]
  intro W hW W' hW' e
  have h1 := mem_powerset.1 (mem_filter.1 hW).1; have h2 := mem_powerset.1 (mem_filter.1 hW').1
  have hB : crT_Sp 30 (bnd_box 15 c) := (crT_Sp_box 15 c).mono (Subset.refl _) (by norm_num)
  have : Set.InjOn (crT_p n) (bnd_box 15 c : Set _) := fun a ha b hb e => crT_inj (by push_cast; omega) (hB a ha b hb) e
  exact (image_injOn_powerset_of_injOn this) (mem_powerset.2 h1) (mem_powerset.2 h2) e
end Rg
