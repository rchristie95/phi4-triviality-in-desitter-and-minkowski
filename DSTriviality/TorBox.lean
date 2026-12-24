module

public import DSTriviality.PhiHom
public import DSTriviality.CritPoint
public import DSTriviality.AddBonds

/-!
# Large tori and the infinite lattice

The torus `(ℤ/n)⁴` with couplings `J` between nearest neighbours.  `sum_torus`, `sq_torus`: if `Y_r ≤ 1/2`, then for `n > 2 r + 1` the susceptibility and the sum of
squares of the two-point function are at most `2` and `4` times those of the infinite lattice.  They follow from an inequality for the two-point
function when couplings are added (`AddLaw`).  `box_torus`: the two-point function in a box is at most that of the torus.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Flat

open Current Src GS
open PhiFour (nsq pair)
open Spin (Tm G gV ising ising_law Law gInf)

/-! ### Adding couplings -/

/-- The inequality for added couplings. -/
def AddLaw (ρ : Measure ℝ) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (J₁ J₂ : V → V → ℝ≥0) (_ : ∀ u v, J₁ u v = J₁ v u) (_ : ∀ u v, J₂ u v = J₂ v u)
  (_ : ∀ u, J₁ u u = 0) (_ : ∀ u, J₂ u u = 0) (x y : V),
  G ρ (mJ fun u v => J₁ u v + J₂ u v) x y ≤ G ρ (mJ J₁) x y + ∑ u, ∑ v, G ρ (mJ J₁) x u * J₂ u v * G ρ (mJ fun u v => J₁ u v + J₂ u v) v y

theorem add_law_ising : AddLaw (ising 1) := fun {V} _ _ J₁ J₂ s₁ s₂ d₁ d₂ x y => by
  let K₁ : Sym2 V → ℝ≥0 := Sym2.lift ⟨J₁, s₁⟩
  let K₂ : Sym2 V → ℝ≥0 := Sym2.lift ⟨J₂, s₂⟩
  have := add_ising K₁ K₂ d₁ d₂ x y
  have e : (mJ fun u v => J₁ u v + J₂ u v) = fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q) := by
    ext p q; exact NNReal.coe_add _ _
  rw [e]; exact this

theorem add_law_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : AddLaw (nphi l mu) := fun {V} _ _ J₁ J₂ s₁ s₂ _ _ x y => add_phi hl mu J₁ J₂ s₁ s₂ x y

/-! ### The torus -/

/-- The torus. -/
abbrev To (n : ℕ) := Fin 4 → ZMod n

variable {n : ℕ}

/-- Nearest neighbours on the torus. -/
def tnn (x y : To n) : Prop := ∃ j, (x j - y j = 1 ∨ y j - x j = 1) ∧ ∀ l, l ≠ j → x l = y l

lemma tnn_symm {x y : To n} : tnn x y ↔ tnn y x :=
  ⟨fun ⟨j, h, k⟩ => ⟨j, h.symm, fun l hl => (k l hl).symm⟩, fun ⟨j, h, k⟩ => ⟨j, h.symm, fun l hl => (k l hl).symm⟩⟩

lemma tnn_ne (hn : 1 < n) {x : To n} : ¬ tnn x x := fun ⟨j, h, _⟩ => by
  have : Fact (1 < n) := ⟨hn⟩
  rcases h with h | h <;> simp at h

lemma tnn_add (a x y : To n) : tnn (x + a) (y + a) ↔ tnn x y := by unfold tnn; simp only [Pi.add_apply, add_sub_add_right_eq_sub, add_left_inj]

open Classical in
/-- The adjacency matrix. -/
noncomputable def tA (x y : To n) : ℝ≥0 := if tnn x y then 1 else 0

lemma tA_symm (x y : To n) : tA x y = tA y x := by unfold tA; rw [tnn_symm]
lemma tA_diag (hn : 1 < n) (x : To n) : tA x x = 0 := by unfold tA; rw [ite_eq_right (tnn_ne hn)]
lemma tA_add (a x y : To n) : tA (x + a) (y + a) = tA x y := by
  unfold tA
  by_cases h : tnn x y
  · rw [ite_eq_left h, ite_eq_left ((tnn_add a x y).2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (tnn_add a x y).1 h)]

variable [NeZero n]

lemma tA_row (x : To n) : ∑ y, tA x y ≤ 8 := by
  classical
  unfold tA
  rw [sum_ite, sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have sub : univ.filter (tnn x) ⊆ (univ : Finset (Fin 4 × Bool)).image fun q => Function.update x q.1 (x q.1 + if q.2 then 1 else -1) := fun y hy => by
    obtain ⟨j, h, k⟩ := (mem_filter.1 hy).2
    refine mem_image.2 ?_
    rcases h with h | h
    · refine ⟨(j, false), mem_univ _, ?_⟩
      ext l
      by_cases e : l = j
      · subst e; simp only [Function.update_self, Bool.false_eq_true, ite_false]; rw [← h]; ring
      · rw [Function.update_of_ne e]; exact k l e
    · refine ⟨(j, true), mem_univ _, ?_⟩
      ext l
      by_cases e : l = j
      · subst e; simp only [Function.update_self, ite_true]; rw [← h]; ring
      · rw [Function.update_of_ne e]; exact k l e
  have := (card_le_card sub).trans card_image_le
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  exact_mod_cast this

/-- The couplings on the torus. -/
noncomputable def tJ (J : ℝ≥0) (x y : To n) : ℝ≥0 := J * tA x y

lemma tJ_symm (J : ℝ≥0) (x y : To n) : tJ J x y = tJ J y x := by unfold tJ; rw [tA_symm]

lemma shift_pres (J : ℝ≥0) (x : To n) : (Equiv.addRight x) 0 = x ∧ (∀ a b : To n, mJ (tJ J) (Equiv.addRight x a) (Equiv.addRight x b) = mJ (tJ J) a b) ∧
    ∀ a b : To n, mJ tA (Equiv.addRight x a) (Equiv.addRight x b) = mJ tA a b := by
  refine ⟨by simp, fun a b => ?_, fun a b => ?_⟩
  · unfold mJ tJ; simp only [Equiv.coe_addRight, tA_add]
  · unfold mJ; simp only [Equiv.coe_addRight, tA_add]

/-- The torus with a mass term. -/
lemma hom_one (J : ℝ≥0) (S : ℝ) : Hom (mJ (tJ (n := n) J)) 1 0 1 S where
  tr x := ⟨Equiv.addRight x, (shift_pres J x).1, (shift_pres J x).2.1, fun a b => by simp [Matrix.one_apply]⟩
  Q0 x y := by rw [Matrix.one_apply]; split_ifs <;> norm_num
  sy x y := by simp only [Matrix.one_apply, eq_comm]
  row x := by simp [Matrix.one_apply]
  off s _ x y h := by
    simp only [Ks, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, add_zero]
    exact NNReal.coe_nonneg _

/-- The torus with a change of the coupling. -/
lemma hom_adj (J : ℝ≥0) {S : ℝ} (hS : S ≤ J) : Hom (mJ (tJ (n := n) J)) (mJ tA) 0 8 S where
  tr x := ⟨Equiv.addRight x, (shift_pres J x).1, (shift_pres J x).2.1, (shift_pres J x).2.2⟩
  Q0 x y := NNReal.coe_nonneg _
  sy x y := congrArg _ (tA_symm x y)
  row x := by have := tA_row x; unfold mJ; exact_mod_cast this
  off s hs x y _ := by
    simp only [Ks, Matrix.add_apply, Matrix.smul_apply, mJ, tJ, NNReal.coe_mul, smul_eq_mul]
    have := mul_nonneg (sub_nonneg.2 (hs.trans hS)) (NNReal.coe_nonneg (tA x y))
    linarith

/-! ### The projection -/

/-- The projection. -/
def pr (n : ℕ) (x : Z4) : To n := fun i => (x i : ZMod n)

lemma pr_zero : pr n 0 = 0 := by ext i; simp [pr]

lemma pr_nn {x y : Z4} (h : Spin.nn x y) : tnn (pr n x) (pr n y) := by
  obtain ⟨j, h, k⟩ := h
  refine ⟨j, ?_, fun l hl => by unfold pr; rw [k l hl]⟩
  unfold pr
  rcases h with h | h
  · left; rw [← Int.cast_sub, h, Int.cast_one]
  · right; rw [← Int.cast_sub, h, Int.cast_one]

lemma lift_nn {x : Z4} {v : To n} (h : tnn (pr n x) v) : ∃ w, Spin.nn x w ∧ pr n w = v := by
  obtain ⟨j, h, k⟩ := h
  rcases h with h | h
  · refine ⟨Function.update x j (x j - 1), ⟨j, Or.inl (by simp), fun l hl => by rw [Function.update_of_ne hl]⟩, ?_⟩
    ext l
    by_cases e : l = j
    · subst e; unfold pr at h ⊢; rw [Function.update_self, Int.cast_sub, Int.cast_one, ← h]; ring
    · unfold pr at k ⊢; rw [Function.update_of_ne e]; exact k l e
  · refine ⟨Function.update x j (x j + 1), ⟨j, Or.inr (by simp), fun l hl => by rw [Function.update_of_ne hl]⟩, ?_⟩
    ext l
    by_cases e : l = j
    · subst e; unfold pr at h ⊢; rw [Function.update_self, Int.cast_add, Int.cast_one, ← h]; ring
    · unfold pr at k ⊢; rw [Function.update_of_ne e]; exact k l e

lemma pr_inj {r : ℕ} (hn : 2 * r + 1 < n) {x y : Z4} (hx : nrm x ≤ r + 1) (hy : nrm y ≤ r) (h : pr n x = pr n y) : x = y := by
  ext i
  have e := congrFun h i
  unfold pr at e
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have a := nrm_le.1 hx i
  have b := nrm_le.1 hy i
  have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; constructor <;> omega)
  omega

lemma nn_step {x w : Z4} (h : Spin.nn x w) : nrm w ≤ nrm x + 1 := (nn_nrm ((nn_iff _ _).1 h)).1

/-- Neighbours in the image of a box. -/
lemma nn_box {r : ℕ} (hn : 2 * r + 1 < n) {x y : Z4} (hx : nrm x ≤ r) (hy : nrm y ≤ r) : tnn (pr n x) (pr n y) ↔ Spin.nn x y := by
  refine ⟨fun h => ?_, pr_nn⟩
  obtain ⟨w, h1, h2⟩ := lift_nn h
  rwa [← pr_inj hn ((nn_step h1).trans (by omega)) hy h2]

/-- Edges that leave the image of a box. -/
lemma edge_box {r : ℕ} {x : Z4} (hx : nrm x ≤ r) {v : To n} (hv : v ∉ (zb r).image (pr n)) (h : tnn (pr n x) v) : ∃ w, (x, w) ∈ edges r ∧ pr n w = v := by
  obtain ⟨w, h1, h2⟩ := lift_nn h
  refine ⟨w, mem_edges ((nn_iff _ _).1 h1) hx ?_, h2⟩
  by_contra k
  exact hv (mem_image.2 ⟨w, mem_zb.2 (not_lt.1 k), h2⟩)

/-- The box inside the torus. -/
def bxe {r : ℕ} (hn : 2 * r + 1 < n) : (zb r : Finset Z4) ↪ To n :=
  ⟨fun x => pr n x, fun x y h => Subtype.ext (pr_inj hn ((mem_zb.1 x.2).trans (Nat.le_succ _)) (mem_zb.1 y.2) h)⟩

lemma bxe_mem {r : ℕ} (hn : 2 * r + 1 < n) (v : To n) : v ∈ univ.map (bxe hn) ↔ v ∈ (zb r).image (pr n) := by
  rw [Finset.mem_map, mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩

lemma fl_box (J : ℝ≥0) {r : ℕ} (hn : 2 * r + 1 < n) (x y : (zb r : Finset Z4)) : mJ (tJ J) (bxe hn x) (bxe hn y) = fl J x y := by
  change ((tJ J (pr n x) (pr n y) : ℝ≥0) : ℝ) = _
  have k := nn_box hn (mem_zb.1 x.2) (mem_zb.1 y.2)
  unfold tJ tA fl
  by_cases h : Spin.nn x.1 y.1
  · rw [ite_eq_left h, ite_eq_left (k.2 h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt k.1 h), mul_zero, NNReal.coe_zero]

variable {ρ : Measure ℝ} (hρ : Law ρ) (J : ℝ≥0)

/-- The two-point function of the torus. -/
noncomputable def gT (ρ : Measure ℝ) (J : ℝ≥0) (n : ℕ) [NeZero n] (x y : To n) : ℝ := G ρ (mJ (tJ J)) x y

include hρ

lemma gT_nonneg (x y : To n) : 0 ≤ gT ρ J n x y := Spin.G_nonneg hρ (fun _ _ => NNReal.coe_nonneg _) _ _

/-- The two-point function in a box. -/
lemma box_torus {r : ℕ} (hn : 2 * r + 1 < n) {x y : Z4} (hx : x ∈ zb r) (hy : y ∈ zb r) : gV ρ (fl J) (zb r) x y ≤ gT ρ J n (pr n x) (pr n y) := by
  have := Spin.G_embed hρ (bxe hn) (K := mJ (tJ J)) (fun _ _ => NNReal.coe_nonneg _) ⟨x, hx⟩ ⟨y, hy⟩
  simp only [fl_box] at this
  unfold gV
  rw [dite_eq_left ⟨hx, hy⟩]
  exact this

lemma gT_sum (x : To n) : ∑ y, gT ρ J n x y = ∑ y, gT ρ J n 0 y := by
  have := G_sum_eq hρ (hom_one J 0) 0 x
  rw [← G_sum_eq hρ (hom_one J 0) 0 0, Ks0] at this
  exact this

lemma gT_sq (x : To n) : ∑ y, gT ρ J n x y ^ 2 = ∑ y, gT ρ J n 0 y ^ 2 := by
  have := G2_sum_eq hρ (hom_one J 0) 0 x
  rw [Ks0] at this
  exact this

/-- The box, cut out of the torus. -/
lemma cut_in {r : ℕ} (hn : 2 * r + 1 < n) {x : Z4} (hx : x ∈ zb r) : G ρ (mJ (Jin (tJ J) ((zb r).image (pr n)))) 0 (pr n x) = gV ρ (fl J) (zb r) 0 x := by
  have z : (0 : Z4) ∈ zb r := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  have ex : mJ (Jin (tJ J) ((zb r).image (pr n))) = Spin.ext0 (bxe hn) (mJ (tJ J)) := by
    ext a b
    unfold mJ Jin Spin.ext0
    simp only [bxe_mem]
    split_ifs <;> rfl
  have g := Spin.G_ext0 hρ (bxe hn) (mJ (tJ J)) ⟨0, z⟩ ⟨x, hx⟩
  simp only [fl_box] at g
  rw [ex]
  unfold gV
  rw [dite_eq_left ⟨z, hx⟩, ← g]
  change _ = G ρ _ (pr n 0) (pr n x)
  rw [pr_zero]

lemma cut_out (hL : LiebLaw ρ) (n1 : 1 < n) {r : ℕ} {v : To n} (hv : v ∉ (zb r).image (pr n)) : G ρ (mJ (Jin (tJ J) ((zb r).image (pr n)))) 0 v = 0 := by
  set B := (zb r).image (pr n)
  have z : (0 : To n) ∈ B := mem_image.2 ⟨0, mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _), pr_zero⟩
  refine le_antisymm ?_ (Spin.G_nonneg hρ (fun _ _ => NNReal.coe_nonneg _) _ _)
  refine (hL (Jin (tJ J) B) (fun a b => ?_) (fun a => ?_) B z hv).trans_eq ?_
  · unfold Jin; rw [tJ_symm]; simp only [and_comm]
  · unfold Jin tJ; rw [tA_diag n1, mul_zero, ite_self]
  · refine sum_eq_zero fun u _ => sum_eq_zero fun v hv => ?_
    have : Jin (tJ J) B u v = 0 := ite_eq_right fun h => (mem_compl.1 hv) h.2
    rw [this, NNReal.coe_zero, mul_zero, zero_mul]

/-- **The torus and the box.** -/
theorem torus_step (hA : AddLaw ρ) (hL : LiebLaw ρ) {r : ℕ} (hn : 2 * r + 1 < n) (y : To n) :
    gT ρ J n 0 y ≤ G ρ (mJ (Jin (tJ J) ((zb r).image (pr n)))) 0 y + ∑ q ∈ edges r, J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y := by
  classical
  have n1 : 1 < n := by omega
  set B := (zb r).image (pr n) with hB
  set J₂ : To n → To n → ℝ≥0 := fun u v => if u ∈ B ∧ v ∈ B then 0 else tJ J u v with hJ₂
  have sm : (fun u v => Jin (tJ J) B u v + J₂ u v) = tJ (n := n) J := by
    ext u v; simp only [Jin, hJ₂]; split_ifs <;> simp
  have a := hA (Jin (tJ J) B) J₂ (fun a b => by unfold Jin; rw [tJ_symm]; simp only [and_comm]) (fun a b => by simp only [hJ₂]; rw [tJ_symm]; simp only [and_comm])
    (fun a => by unfold Jin tJ; rw [tA_diag n1, mul_zero, ite_self]) (fun a => by simp only [hJ₂, tJ]; rw [tA_diag n1, mul_zero, ite_self]) 0 y
  rw [sm] at a
  refine a.trans (add_le_add le_rfl ?_)
  have g0 : ∀ v, 0 ≤ gT ρ J n v y := fun v => gT_nonneg hρ J v y
  have w0 : ∀ x : Z4, 0 ≤ gV ρ (fl J) (zb r) 0 x := fun x => Spin.gV_nonneg hρ fl_nonneg _ _ _
  -- only the sites of the box count
  have s1 : ∑ u, ∑ v, G ρ (mJ (Jin (tJ J) B)) 0 u * J₂ u v * G ρ (mJ (tJ J)) v y = ∑ x ∈ zb r, ∑ v, gV ρ (fl J) (zb r) 0 x * J₂ (pr n x) v * gT ρ J n v y := by
    rw [← sum_subset (subset_univ B) fun u _ hu => sum_eq_zero fun v _ => by rw [cut_out hρ J hL n1 hu, zero_mul, zero_mul], hB,
      sum_image fun x hx y hy h => pr_inj hn ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h]
    exact sum_congr rfl fun x hx => sum_congr rfl fun v _ => by rw [cut_in hρ J hn hx]; rfl
  rw [s1]
  have s2 : ∀ x ∈ zb r, ∑ v, gV ρ (fl J) (zb r) 0 x * J₂ (pr n x) v * gT ρ J n v y ≤ ∑ q ∈ (edges r).filter fun q => q.1 = x, J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y := fun x hx => by
    have xr := mem_zb.1 hx
    set N : Finset (To n) := ((edges r).filter fun q => q.1 = x).image fun q => pr n q.2 with hN
    have t1 : ∑ v, gV ρ (fl J) (zb r) 0 x * J₂ (pr n x) v * gT ρ J n v y ≤ ∑ v ∈ N, J * gV ρ (fl J) (zb r) 0 x * gT ρ J n v y := by
      rw [← sum_subset (subset_univ N)]
      · refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (g0 v)
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (w0 x)
        have : J₂ (pr n x) v ≤ J := by
          simp only [hJ₂, tJ, tA]; split_ifs <;> simp
        exact_mod_cast this
      · intro v _ hv
        have : J₂ (pr n x) v = 0 := by
          by_contra k
          have k1 : v ∉ B := fun h => k (by simp only [hJ₂]; rw [ite_eq_left ⟨mem_image.2 ⟨x, hx, rfl⟩, h⟩])
          have k2 : tnn (pr n x) v := by
            by_contra k2
            refine k ?_
            simp only [hJ₂, tJ, tA, k2, ite_false, mul_zero, ite_self]
          obtain ⟨w, h1, h2⟩ := edge_box xr k1 k2
          exact hv (mem_image.2 ⟨(x, w), mem_filter.2 ⟨h1, rfl⟩, h2⟩)
        rw [this, NNReal.coe_zero, mul_zero, zero_mul]
    refine t1.trans ?_
    have t2 : ∀ (s : Finset (Z4 × Z4)) (F : To n → ℝ), (∀ v, 0 ≤ F v) → ∑ v ∈ s.image (fun q => pr n q.2), F v ≤ ∑ q ∈ s, F (pr n q.2) := fun s F F0 => by
      rw [← sum_fiberwise_of_maps_to (g := fun q : Z4 × Z4 => pr n q.2) (t := s.image fun q => pr n q.2) (fun q hq => mem_image_of_mem _ hq)]
      refine sum_le_sum fun v hv => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact single_le_sum (f := fun q : Z4 × Z4 => F (pr n q.2)) (fun q _ => F0 _) (mem_filter.2 ⟨hq, rfl⟩)
    refine (t2 _ (fun v => J * gV ρ (fl J) (zb r) 0 x * gT ρ J n v y) fun v => mul_nonneg (mul_nonneg J.2 (w0 x)) (g0 v)).trans_eq ?_
    exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
  refine (sum_le_sum s2).trans ?_
  have := sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := edges r) (t := zb r) (g := fun q : Z4 × Z4 => q.1) (f := fun q => J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y)
    (fun x _ => sum_nonneg fun q _ => mul_nonneg (mul_nonneg J.2 (w0 _)) (g0 _))
  exact this

/-- Sums over the part inside the box. -/
lemma cut_sum (hL : LiebLaw ρ) {r : ℕ} (hn : 2 * r + 1 < n) {F : ℝ → ℝ} (F0 : F 0 = 0) :
    ∑ y, F (G ρ (mJ (Jin (tJ J) ((zb r).image (pr n)))) 0 y) = ∑ x ∈ zb r, F (gV ρ (fl J) (zb r) 0 x) := by
  rw [← sum_subset (subset_univ ((zb r).image (pr n))) fun u _ hu => by rw [cut_out hρ J hL (by omega) hu, F0],
    sum_image fun x hx y hy h => pr_inj hn ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h]
  exact sum_congr rfl fun x hx => by rw [cut_in hρ J hn hx]

/-- The susceptibility of the torus. -/
theorem sum_torus (hA : AddLaw ρ) (hL : LiebLaw ρ) {r : ℕ} (hn : 2 * r + 1 < n) (hY : Yf ρ J r ≤ 1 / 2) :
    ∑ y, gT ρ J n 0 y ≤ 2 * ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x := by
  have X0 : 0 ≤ ∑ y, gT ρ J n 0 y := sum_nonneg fun y _ => gT_nonneg hρ J _ _
  have h := sum_le_sum fun y (_ : y ∈ univ) => torus_step hρ J hA hL hn y
  have c := cut_sum hρ J hL hn (F := id) rfl
  simp only [id] at c
  rw [sum_add_distrib, c, sum_comm] at h
  simp only [← mul_sum, gT_sum hρ J (pr n _), ← sum_mul] at h
  change _ ≤ _ + Yf ρ J r * _ at h
  nlinarith

/-- The sum of squares on the torus. -/
theorem sq_torus (hA : AddLaw ρ) (hL : LiebLaw ρ) {r : ℕ} (hn : 2 * r + 1 < n) (hY : Yf ρ J r ≤ 1 / 2) :
    ∑ y, gT ρ J n 0 y ^ 2 ≤ 4 * ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x ^ 2 := by
  have X0 : 0 ≤ ∑ y, gT ρ J n 0 y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
  have w0 : ∀ x : Z4, 0 ≤ (J : ℝ) * gV ρ (fl J) (zb r) 0 x := fun x => mul_nonneg J.2 (Spin.gV_nonneg hρ fl_nonneg _ _ _)
  have eY : ∑ q ∈ edges r, (J : ℝ) * gV ρ (fl J) (zb r) 0 q.1 = Yf ρ J r := by unfold Yf; rw [mul_sum]
  have Y0 : 0 ≤ Yf ρ J r := by rw [← eY]; exact sum_nonneg fun q _ => w0 _
  have cs : ∀ y, (∑ q ∈ edges r, J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y) ^ 2 ≤ Yf ρ J r * ∑ q ∈ edges r, J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y ^ 2 := fun y => by
    have := sum_mul_sq_le_sq_mul_sq (edges r) (fun q => √(J * gV ρ (fl J) (zb r) 0 q.1)) fun q => √(J * gV ρ (fl J) (zb r) 0 q.1) * gT ρ J n (pr n q.2) y
    simp only [← mul_assoc, Real.mul_self_sqrt (w0 _), Real.sq_sqrt (w0 _), mul_pow, eY] at this
    exact this
  have h : ∀ y, gT ρ J n 0 y ^ 2 ≤ 2 * G ρ (mJ (Jin (tJ J) ((zb r).image (pr n)))) 0 y ^ 2 + 2 * (Yf ρ J r * ∑ q ∈ edges r, J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y ^ 2) := fun y => by
    have a := torus_step hρ J hA hL hn y
    have b := gT_nonneg hρ J 0 y
    have c := cs y
    set P := G ρ (mJ (Jin (tJ J) ((zb r).image (pr n)))) 0 y
    set R := ∑ q ∈ edges r, J * gV ρ (fl J) (zb r) 0 q.1 * gT ρ J n (pr n q.2) y
    have := pow_le_pow_left₀ b a 2
    nlinarith [sq_nonneg (P - R)]
  have h := sum_le_sum fun y (_ : y ∈ univ) => h y
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, cut_sum hρ J hL hn (F := fun x => x ^ 2) (by norm_num), sum_comm] at h
  simp only [← mul_sum, gT_sq hρ J (pr n _), ← sum_mul] at h
  simp only [mul_sum, eY] at h
  simp only [← mul_sum] at h
  nlinarith [mul_le_mul hY hY Y0 (by norm_num : (0:ℝ) ≤ 1 / 2), mul_nonneg Y0 X0]

end DSTriviality.Flat
