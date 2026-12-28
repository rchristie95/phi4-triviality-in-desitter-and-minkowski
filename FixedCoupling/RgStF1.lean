import FixedCoupling.RgStSpec9
/-! # Package 6: geometry of blocks (shared by the files RgStF*)
* `stF_nb_up`: neighbourhoods of a block in those of the block of the next scale.
* `stF_nb_add`, `stF_nb_box`, `stF_nb_mono`: neighbourhoods of neighbourhoods.
* `stF_far_pre`: far polymers of scale `j+1` consist of far polymers of scale `j`.
* `stF_pre_union`, `stF_image_pre`, ...: `st_pre`. -/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx
section
set_option linter.unusedSectionVars false
variable {L N j : ℕ} [NeZero L]

theorem stF_mem_pre {X : Finset (st_Blk L N (j + 1))} {b : st_Blk L N j} : b ∈ st_pre X ↔ st_up b ∈ X := by simp [st_pre]
theorem stF_pre_union (X Y : Finset (st_Blk L N (j + 1))) : (st_pre (X ∪ Y) : Finset (st_Blk L N j)) = st_pre X ∪ st_pre Y := by
  ext b; simp [stF_mem_pre]
theorem stF_sub_pre {Y : Finset (st_Blk L N j)} {X : Finset (st_Blk L N (j + 1))} (h : Y.image st_up ⊆ X) : Y ⊆ st_pre X := fun _ hb =>
  stF_mem_pre.2 (h (mem_image_of_mem _ hb))
theorem stF_pre_mono {X Y : Finset (st_Blk L N (j + 1))} (h : X ⊆ Y) : (st_pre X : Finset (st_Blk L N j)) ⊆ st_pre Y := fun _ hb =>
  stF_mem_pre.2 (h (stF_mem_pre.1 hb))

/-- Neighbours at scale `j` have equal or neighbouring images, so far sets have far preimages. -/
theorem stF_far_pre (hL : 81 ≤ L) (hj : j + 1 < N) {X₁ X₂ : Finset (st_Blk L N (j + 1))} (h : alg_Far (st_G L N (j + 1)) X₁ X₂) :
    alg_Far (st_G L N j) (st_pre X₁) (st_pre X₂) := by
  have hp := st_if_pow (L := L) hj
  have hc := (st_if_closure hp.1 (hp.2.2 (by omega)) hL).2.2
  intro x hx y hy
  rw [stF_mem_pre] at hx hy
  have h1 := h _ hx _ hy
  refine ⟨fun e => h1.1 (by rw [e]), fun hxy => ?_⟩
  have h2 : Conn (st_G L N j) {x, y} := by
    by_contra hn
    have hs : ∀ S : Finset (st_Blk L N j), S ⊆ {x, y} → S.Nonempty → Sep (st_G L N j) {x, y} S → S = {x, y} := fun S hS hne hsep => by
      refine Subset.antisymm hS ?_
      obtain ⟨z, hz⟩ := hne
      have hz' := hS hz
      simp only [mem_insert, mem_singleton] at hz'
      have mx : x ∈ S → y ∈ S := fun hx => by_contra fun hy => hsep x hx y (by simp) hy hxy
      have my : y ∈ S → x ∈ S := fun hy => by_contra fun hx => hsep y hy x (by simp) hx hxy.symm
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hz' with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
    exact hn ((alg_conn_iff _).2 ⟨⟨x, by simp⟩, hs⟩)
  have h3 := hc _ h2
  have h4 : ({x, y} : Finset (st_Blk L N j)).image st_up ⊆ X₁ ∪ X₂ := by
    intro z hz
    simp only [mem_image, mem_insert, mem_singleton] at hz
    obtain ⟨w, rfl | rfl, rfl⟩ := hz
    · exact mem_union_left _ hx
    · exact mem_union_right _ hy
  rcases alg_conn_split h h3 h4 with h5 | h5
  · exact (h _ (h5 (mem_image_of_mem st_up (by simp))) _ hy).1 rfl
  · exact (h _ hx _ (h5 (mem_image_of_mem st_up (by simp)))).1 rfl

omit [NeZero L] in
theorem stF_nb_mono {k m : ℕ} (h : k ≤ m) (b : st_Blk L N j) : st_nb k b ⊆ st_nb m b := sob_nb_mono _ _ h
theorem stF_nb_box (hj : j ≤ N) {k m : ℕ} {b b' : st_Blk L N j} (h : b' ∈ bnd_box m b) : st_nb k b' ⊆ st_nb (m + k) b := by
  intro x hx
  rw [st_mem_nb hj, bnd_mem_box] at *
  obtain ⟨z, hz, h1⟩ := h
  obtain ⟨u, hu, h2⟩ := hx
  refine ⟨z + u, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (hz i) (hu i)), fun i => ?_⟩
  rw [h2, h1]; simp [add_assoc]
/-- The blocks of `b^□` in terms of the blocks of the next scale. -/
theorem stF_nb_up (hj : j + 1 ≤ N) {k m : ℕ} (h : k ≤ m * L) (b : st_Blk L N j) : st_nb k b ⊆ st_nb m (st_up b) := by
  have h1 := sob_co_sub ((st_up_iff hj b (st_up b)).1 rfl)
  rintro x ⟨n, hn, rfl⟩
  refine ⟨n, fun i => ?_, rfl⟩
  have h2 := hn i
  have h3 := h1 i
  rw [← st_co_eq, ← st_co_eq] at h3
  simp only [sob_sh] at h2 ⊢
  have e : L ^ (j + 1) = L * L ^ j := by ring
  rw [e]
  have h4 : k * L ^ j ≤ m * (L * L ^ j) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h
  have h4' : ((k * L ^ j : ℕ) : ℤ) ≤ (m * (L * L ^ j) : ℕ) := by exact_mod_cast h4
  push_cast at *
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
/-- A point close to a point of a neighbourhood. -/
theorem stF_nb_add {k m : ℕ} {b : st_Blk L N j} {x y : norm_Site 4 (L ^ N)} (hx : x ∈ st_nb k b) (z : Fin 4 → ℤ)
    (hz : ∀ i, |z i| ≤ (m * L ^ j : ℕ)) (hy : ∀ i, y i = x i + (z i : ZMod (L ^ N))) : y ∈ st_nb (k + m) b := by
  obtain ⟨n, hn, rfl⟩ := hx
  refine ⟨n + z, fun i => ?_, ?_⟩
  · have h1 := hn i
    have h2 := abs_le.1 (hz i)
    simp only [sob_sh, Pi.add_apply] at h1 ⊢
    push_cast at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · funext i; rw [hy i]; simp [sob_pi]
theorem stF_self_nb (hj : j ≤ N) (k : ℕ) (x : norm_Site 4 (L ^ N)) : x ∈ st_nb k (st_bk j x : st_Blk L N j) :=
  (st_mem_nb hj k).2 (bnd_mem_box.2 ⟨0, by simp, by simp⟩)
/-- The support of a monomial. -/
theorem stF_near_nb (hj : j ≤ N) {x y : norm_Site 4 (L ^ N)} (h : ∀ i, |st_ctr x y i| ≤ 1) : y ∈ st_nb 1 (st_bk j x : st_Blk L N j) := by
  refine stF_nb_add (k := 0) (m := 1) (stF_self_nb hj 0 x) (fun i => (y i - x i).valMinAbs) (fun i => ?_) fun i => ?_
  · have h1 := h i
    simp only [st_ctr] at h1
    have h2 : |(y i - x i).valMinAbs| ≤ 1 := by exact_mod_cast h1
    refine h2.trans ?_
    rw [one_mul]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  · rw [ZMod.coe_valMinAbs]; ring
end

/-! ### `Rp` has its values in a subring -/
section
variable {α R : Type*} [DecidableEq α] [CommRing R] {G : SimpleGraph α}
/-- If the arguments that belong to subsets of `X` lie in a subring, so does `Rp X`. -/
theorem stF_Rp_mem {S : Subring R} {sm : Finset α → Prop} {Λ X : Finset α} {I : α → R} {K : Finset α → R} {J : α → Finset α → R}
    (hI : ∀ b ∈ X, I b ∈ S) (hK : ∀ W ⊆ X, Conn G W → K W ∈ S) (hJ : ∀ W ⊆ X, sm W → ∀ b ∈ W, J b W ∈ S) :
    alg_Rp G sm Λ I K J X ∈ S := by
  unfold alg_Rp
  refine S.sum_mem fun Y hY => S.sum_mem fun Z hZ => S.sum_mem fun b hb => ?_
  classical
  have hY' := mem_powerset.1 hY
  have hZ' := mem_powerset.1 (mem_filter.1 hZ).1
  have hs := (mem_filter.1 hZ).2.2
  split_ifs
  · refine S.mul_mem (S.mul_mem (S.prod_mem fun c hc => hI c (mem_sdiff.1 hc).1) (S.prod_mem fun W hW => ?_)) (S.prod_mem fun z _ => ?_)
    · have hW' := (alg_mem_comps.1 hW).1.trans hY'
      refine S.sub_mem (hK W hW' (alg_mem_comps.1 hW).2.1) ?_
      unfold alg_J; split_ifs with h
      · exact S.sum_mem fun b hb => S.mul_mem (S.prod_mem fun c hc => hI c (hW' hc)) (hJ W hW' h b hb)
      · exact S.zero_mem
    · have hz : z.1 ⊆ X := (alg_mem_comps.1 z.2).1.trans hZ'
      have hbz : b z.1 z.2 ∈ z.1 := mem_pi.1 hb z.1 z.2
      exact S.mul_mem (S.prod_mem fun c hc => hI c (hz hc)) (hJ _ hz (hs _ z.2) _ hbz)
  · exact S.zero_mem
end

/-! ### Dependence, `st_Reg` -/
section
set_option linter.unusedSectionVars false
variable {L N j : ℕ} {Y Y' : Set (norm_Site 4 (L ^ N))} {F G : st_Fn L N}
theorem stF_dep_mono (h : norm_Dep F Y) (hY : Y ⊆ Y') : norm_Dep F Y' := fun φ ψ e => h φ ψ fun x hx => e x (hY hx)
variable [NeZero L]
theorem stF_Reg_mono (h : st_Reg F Y) (hY : Y ⊆ Y') : st_Reg F Y' := ⟨h.smooth, h.even, stF_dep_mono h.dep hY⟩
theorem stF_Reg_const (c : ℂ) : st_Reg (fun _ => c : st_Fn L N) Y := ⟨contDiff_const, fun _ => rfl, fun _ _ _ => rfl⟩
theorem stF_Reg_zero : st_Reg (0 : st_Fn L N) Y := stF_Reg_const 0
theorem stF_Reg_one : st_Reg (1 : st_Fn L N) Y := stF_Reg_const 1
theorem stF_Reg_add (hF : st_Reg F Y) (hG : st_Reg G Y) : st_Reg (F + G) Y :=
  ⟨hF.smooth.add hG.smooth, fun φ => by simp [hF.even φ, hG.even φ], fun φ ψ h => by simp [hF.dep φ ψ h, hG.dep φ ψ h]⟩
theorem stF_Reg_mul (hF : st_Reg F Y) (hG : st_Reg G Y) : st_Reg (F * G) Y :=
  ⟨hF.smooth.mul hG.smooth, fun φ => by simp [hF.even φ, hG.even φ], fun φ ψ h => by simp [hF.dep φ ψ h, hG.dep φ ψ h]⟩
theorem stF_Reg_neg (hF : st_Reg F Y) : st_Reg (-F) Y :=
  ⟨hF.smooth.neg, fun φ => by simp [hF.even φ], fun φ ψ h => by simp [hF.dep φ ψ h]⟩
theorem stF_Reg_sub (hF : st_Reg F Y) (hG : st_Reg G Y) : st_Reg (F - G) Y := by
  rw [sub_eq_add_neg]; exact stF_Reg_add hF (stF_Reg_neg hG)
theorem stF_Reg_smul (c : ℂ) (hF : st_Reg F Y) : st_Reg (c • F) Y := by
  have : c • F = (fun _ => c) * F := by funext φ; simp
  rw [this]; exact stF_Reg_mul (stF_Reg_const c) hF
theorem stF_Reg_exp (hF : st_Reg F Y) : st_Reg (fun φ => Complex.exp (F φ)) Y :=
  ⟨hF.smooth.cexp, fun φ => by simp [hF.even φ], fun φ ψ h => by simp [hF.dep φ ψ h]⟩
theorem stF_Reg_sum {ι : Type*} (s : Finset ι) (F : ι → st_Fn L N) (h : ∀ i ∈ s, st_Reg (F i) Y) : st_Reg (∑ i ∈ s, F i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact stF_Reg_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact stF_Reg_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))
theorem stF_Reg_prod {ι : Type*} (s : Finset ι) (F : ι → st_Fn L N) (h : ∀ i ∈ s, st_Reg (F i) Y) : st_Reg (∏ i ∈ s, F i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact stF_Reg_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact stF_Reg_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-! ### Activities under `ext`, `circ`, `Rp` -/
theorem stF_sq_mono {X X' : Finset (st_Blk L N j)} (h : X ⊆ X') : st_sq X ⊆ st_sq X' := fun _ ⟨b, hb, hx⟩ => ⟨b, h hb, hx⟩
theorem stF_nb_sq {X : Finset (st_Blk L N j)} {b : st_Blk L N j} (h : b ∈ X) : st_nb 15 b ⊆ st_sq X := fun _ hx => ⟨b, h, hx⟩
theorem stF_adm_reg {K : st_Act L N j} (h : st_Adm K) {W : Finset (st_Blk L N j)} (hW : Conn (st_G L N j) W) : st_Reg (K W) (st_sq W) :=
  ⟨h.smooth W hW, h.even W hW, h.dep W hW⟩
theorem stF_reg_adm {K : st_Act L N j} (h : ∀ W, Conn (st_G L N j) W → st_Reg (K W) (st_sq W)) : st_Adm K :=
  ⟨fun W hW => (h W hW).smooth, fun W hW => (h W hW).even, fun W hW => (h W hW).dep⟩
theorem stF_ext_reg {K : st_Act L N j} (h : st_Adm K) (X : Finset (st_Blk L N j)) : st_Reg (ext (st_G L N j) K X) (st_sq X) :=
  stF_Reg_prod _ _ fun _ hW => stF_Reg_mono (stF_adm_reg h (alg_mem_comps.1 hW).2.1) (stF_sq_mono (alg_mem_comps.1 hW).1)
theorem stF_circ_reg {I : st_Blk L N j → st_Fn L N} {K : st_Act L N j} (hI : ∀ b, st_Reg (I b) (st_nb 15 b)) (h : st_Adm K)
    (X : Finset (st_Blk L N j)) : st_Reg (circ (st_G L N j) I K X) (st_sq X) :=
  stF_Reg_sum _ _ fun _ hW => stF_Reg_mul (stF_Reg_prod _ _ fun b hb => stF_Reg_mono (hI b) (stF_nb_sq (mem_sdiff.1 hb).1))
    (stF_Reg_mono (stF_ext_reg h _) (stF_sq_mono (mem_powerset.1 hW)))
/-- The functions with `st_Reg _ Y` as a subring. -/
def stF_Rg (Y : Set (norm_Site 4 (L ^ N))) : Subring (st_Fn L N) where
  carrier := {F | st_Reg F Y}
  mul_mem' h h' := stF_Reg_mul h h'
  one_mem' := stF_Reg_one
  add_mem' h h' := stF_Reg_add h h'
  zero_mem' := stF_Reg_zero
  neg_mem' h := stF_Reg_neg h
theorem stF_Rp_reg {I : st_Blk L N j → st_Fn L N} {K : st_Act L N j} {J : st_Blk L N j → st_Act L N j} (hI : ∀ b, st_Reg (I b) (st_nb 15 b))
    (h : st_Adm K) (hJ : ∀ X, Small (st_G L N j) X → ∀ b ∈ X, st_Reg (J b X) (st_nb 15 b)) (Λ X : Finset (st_Blk L N j)) :
    st_Reg (alg_Rp (st_G L N j) (Small (st_G L N j)) Λ I K J X) (st_sq X) :=
  stF_Rp_mem (S := stF_Rg (st_sq X)) (fun c hc => stF_Reg_mono (hI c) (stF_nb_sq hc))
    (fun W hW hc => stF_Reg_mono (stF_adm_reg h hc) (stF_sq_mono hW))
    (fun W hW hs b hb => stF_Reg_mono (hJ W hs b hb) (stF_nb_sq (hW hb)))
end
end Rg
