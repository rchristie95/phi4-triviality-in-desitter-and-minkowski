module

public import DSTriviality.StatementWallLim
public import DSTriviality.WallIsing
public import DSTriviality.WallPhi
public import DSTriviality.BridgeAdS3

/-!
# The box and its mirror image

`G_place`: the two copies of `half m` with the wall bonds are the box `sym m` of the lattice.  `box_eq`: the difference in the exact formulas, in terms of the two-point functions `gV` of the two boxes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)

namespace FlatTriviality

lemma mirr_app (x : Site) (i : Fin 4) : mirr x i = if i = 3 then 1 - x 3 else x i := by
  unfold mirr; by_cases h : i = 3
  · subst h; simp
  · simp [h]

lemma mirr_mirr (x : Site) : mirr (mirr x) = x := by
  ext i; by_cases h : i = 3
  · subst h; simp [mirr_app]
  · simp [mirr_app, h]

lemma half_mem {m : ℕ} {x : Site} : x ∈ half m ↔ nrm x ≤ m ∧ 0 < x 3 := by
  unfold half
  rw [Finset.mem_filter]
  exact and_congr_left fun _ => mem_zb

/-- The symmetric box. -/
def sym (m : ℕ) : Finset Site := half m ∪ (half m).image mirr

lemma place_mem {m : ℕ} (a : half m ⊕ half m) : place m a ∈ sym m := by
  rcases a with u | u
  · exact Finset.mem_union_left _ u.2
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ u.2)

lemma place_bij (m : ℕ) : Function.Bijective fun a : half m ⊕ half m => (⟨place m a, place_mem a⟩ : sym m) := by
  constructor
  · intro a b h
    have h := congrArg Subtype.val h
    rcases a with u | u <;> rcases b with v | v
    · exact congrArg _ (Subtype.ext h)
    · have a1 := (half_mem.1 u.2).2; have a2 := (half_mem.1 v.2).2
      have := congrFun h 3
      simp only [place, mirr_app, ite_true] at this; omega
    · have a1 := (half_mem.1 u.2).2; have a2 := (half_mem.1 v.2).2
      have := congrFun h 3
      simp only [place, mirr_app, ite_true] at this; omega
    · have := congrArg mirr h
      simp only [place, mirr_mirr] at this
      exact congrArg _ (Subtype.ext this)
  · rintro ⟨x, hx⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨.inl ⟨x, h⟩, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      exact ⟨.inr ⟨u, hu⟩, rfl⟩

lemma zb_sym {m n : ℕ} (h : n + 1 ≤ m) : zb n ⊆ sym m := fun x hx => by
  have hx : ∀ i, (x i).natAbs ≤ n := nrm_le.1 (mem_zb.1 hx)
  by_cases p : 0 < x 3
  · exact Finset.mem_union_left _ (half_mem.2 ⟨nrm_le.2 fun i => (hx i).trans (Nat.le_of_succ_le h), p⟩)
  · have h3 : 0 < mirr x 3 := by simp only [mirr_app, ite_true]; omega
    have hn : nrm (mirr x) ≤ m := nrm_le.2 fun i => by
      have := hx i
      by_cases k : i = 3
      · subst k; simp only [mirr_app, ite_true]; omega
      · simp only [mirr_app, k, ite_false]; omega
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨mirr x, half_mem.2 ⟨hn, h3⟩, mirr_mirr x⟩)

/-! ### The couplings -/

open Classical in
/-- The wall bonds are at the sites with `x₃ = 1`. -/
noncomputable def wbd (J : ℝ) (m : ℕ) (u : half m) : ℝ := if (u : Site) 3 = 1 then J else 0

lemma nbr_wall {u v : Site} (hu : 0 < u 3) (hv : 0 < v 3) : nbr u (mirr v) ↔ u = v ∧ u 3 = 1 := by
  unfold nbr
  simp only [Fin.sum_univ_four, mirr_app, ite_true, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, ite_false]
  constructor
  · intro h
    refine ⟨funext fun i => ?_, by omega⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨rfl, h⟩; omega

lemma nbr_mirr {u v : Site} : nbr (mirr u) (mirr v) ↔ nbr u v := by
  unfold nbr
  simp only [Fin.sum_univ_four, mirr_app, ite_true, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, ite_false]
  omega

open Classical in
lemma dbl_place {J : ℝ} (m : ℕ) (a b : half m ⊕ half m) :
    dbl (fun u v : half m => if nbr u v then J else 0) (wbd J m) 1 a b = if nbr (place m a) (place m b) then J else 0 := by
  have p : ∀ u : half m, 0 < (u : Site) 3 := fun u => (half_mem.1 u.2).2
  have w : ∀ u v : half m, (if u = v then 1 * wbd J m u else 0) = if nbr (u : Site) (mirr v) then J else 0 := fun u v => by
    unfold wbd
    rw [one_mul, ← ite_and]
    exact if_congr (by rw [nbr_wall (p u) (p v), Subtype.ext_iff]) rfl rfl
  rcases a with u | u <;> rcases b with v | v
  · rfl
  · exact w u v
  · change (if u = v then 1 * wbd J m u else 0) = if nbr (mirr u) (v : Site) then J else 0
    rw [w u v]
    refine if_congr ?_ rfl rfl
    rw [← nbr_mirr, mirr_mirr]
  · exact (if_congr nbr_mirr rfl rfl).symm

open Classical in
lemma fl_nbr {J : ℝ} (hJ : 0 ≤ J) (x y : Site) : fl J.toNNReal x y = if nbr x y then J else 0 := by
  unfold fl
  rw [Real.coe_toNNReal _ hJ]
  exact if_congr (nbr_iff x y).symm rfl rfl

section box
variable {ρ : Measure ℝ} (hρ : Spin.Law ρ) {J : ℝ} (hJ : 0 ≤ J) {m : ℕ}
include hρ hJ

open Classical in
/-- The two copies are the symmetric box. -/
lemma G_place (a b : half m ⊕ half m) :
    Spin.G ρ (dbl (fun u v : half m => if nbr u v then J else 0) (wbd J m) 1) a b = Spin.gV ρ (fl J.toNNReal) (sym m) (place m a) (place m b) := by
  rw [gV_in (place_mem a) (place_mem b)]
  have := Spin.ev_equiv hρ (Equiv.ofBijective _ (place_bij m)) (fun x y : sym m => fl J.toNNReal x y) fun φ => φ a * φ b
  refine Eq.trans ?_ this.symm
  unfold Spin.G
  congr 1
  ext c d
  rw [dbl_place]
  exact (fl_nbr hJ _ _).symm

/-- The difference in the exact formulas. -/
noncomputable def boxD (ρ : Measure ℝ) (J : ℝ) (m : ℕ) (x y : Site) : ℝ :=
  Spin.gV ρ (fl J.toNNReal) (half m) x y - (Spin.gV ρ (fl J.toNNReal) (sym m) x y - Spin.gV ρ (fl J.toNNReal) (sym m) x (mirr y))

open Classical in
lemma box_eq {x y : Site} (hx : x ∈ half m) (hy : y ∈ half m) :
    Spin.G ρ (fun u v : half m => if nbr u v then J else 0) ⟨x, hx⟩ ⟨y, hy⟩ - (Spin.G ρ (dbl (fun u v : half m => if nbr u v then J else 0) (wbd J m) 1) (.inl ⟨x, hx⟩) (.inl ⟨y, hy⟩)
      - Spin.G ρ (dbl (fun u v : half m => if nbr u v then J else 0) (wbd J m) 1) (.inl ⟨x, hx⟩) (.inr ⟨y, hy⟩)) = boxD ρ J m x y := by
  rw [G_place hρ hJ, G_place hρ hJ]
  unfold boxD
  rw [gV_in hx hy]
  congr 2
  unfold Dom.res
  ext c d
  exact (fl_nbr hJ _ _).symm

end box

/-! ### `φ⁴` spins -/

/-- The formula for `φ⁴` spins in the box. -/
lemma boxW_eq {ρ : Measure ℝ} (hρ : Spin.Law ρ) {J : ℝ} (hJ : 0 ≤ J) {m : ℕ} {x y : Site} (hx : x ∈ half m) (hy : y ∈ half m) : boxW ρ J m x y = boxD ρ J m x y := by
  classical
  unfold boxW
  rw [dite_eq_left ⟨hx, hy⟩, ← box_eq hρ hJ hx hy]
  have := hρ.fin
  have := (wall ρ hρ.ne hρ.even hρ.gauss (half m) (fun u v : half m => if nbr u v then J else 0) (wbd J m) ⟨x, hx⟩ ⟨y, hy⟩).2
  simp only [twoW_G] at this
  rw [this]
  refine intervalIntegral.integral_congr fun ε _ => ?_
  congr!

/-! ### Ising spins -/

/-- A coupling matrix that lives on the first copy. -/
lemma G_inl {ρ : Measure ℝ} (hρ : Spin.Law ρ) {S : Type} [Fintype S] [DecidableEq S] {K : S → S → ℝ} {M : S ⊕ S → S ⊕ S → ℝ} (h1 : ∀ u v, M (.inl u) (.inl v) = K u v)
    (h2 : ∀ a v, M a (.inr v) = 0) (h3 : ∀ u b, M (.inr u) b = 0) (x y : S) : Spin.G ρ M (.inl x) (.inl y) = Spin.G ρ K x y := by
  classical
  have e := Spin.ev_ext0 hρ (Function.Embedding.inl : S ↪ S ⊕ S) M fun φ => φ x * φ y
  have m : Spin.ext0 (Function.Embedding.inl : S ↪ S ⊕ S) M = M := by
    ext a b
    unfold Spin.ext0
    rcases a with u | u <;> rcases b with v | v <;> simp [h2, h3]
  have k : (fun u v : S => M ((Function.Embedding.inl : S ↪ S ⊕ S) u) ((Function.Embedding.inl : S ↪ S ⊕ S) v)) = K := funext fun u => funext fun v => h1 u v
  rw [m, k] at e
  exact e

open IsingWall in
/-- The two-point function as a sum over configurations. -/
lemma twoI_G {V : Type} [Fintype V] [DecidableEq V] (k : Sym2 V → ℝ≥0) (R : Finset (Sym2 V)) (x y : V) :
    twoI k R x y = Spin.G (Spin.ising 1) (fun a b => (Current.kl k R s(a, b) : ℝ)) x y := by
  unfold Spin.G twoI
  rw [LeeYang.ev_sum _ (by fun_prop), isingSum_pair, isingSum_pair]
  simp only [one_mul]
  rfl

lemma boxK_mk {J : ℝ} {m : ℕ} (a b : half m ⊕ half m) [Decidable (nbr (place m a) (place m b))] : boxK J m s(a, b) = if nbr (place m a) (place m b) then J.toNNReal else 0 := by
  classical
  unfold boxK
  refine if_congr ⟨?_, fun h => ⟨a, b, rfl, h⟩⟩ rfl rfl
  rintro ⟨c, d, e, h⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact nbr_symm.1 h

lemma nbr_self (x : Site) : ¬ nbr x x := by simp [nbr]

open IsingWall in
/-- The formula for Ising spins in the box. -/
lemma boxAB {J : ℝ} (hJ : 0 ≤ J) {m : ℕ} {nx : Orders} (hn : ∀ m, Order (nx m)) {x y : Site} (hx : x ∈ half m) (hy : y ∈ half m) (ne : x ≠ y) :
    boxA nx J m x y + boxB nx J m x y = boxD (Spin.ising 1) J m x y := by
  classical
  have key := (wall_ising (half m) (boxK J m) (fun v => by rw [boxK_mk, if_neg (nbr_self _)]) (fun u v => by rw [boxK_mk, boxK_mk]; exact if_congr nbr_mirr.symm rfl rfl)
    (fun u v h => by rw [boxK_mk]; exact if_neg fun q => h (Subtype.ext ((nbr_wall (half_mem.1 u.2).2 (half_mem.1 v.2).2).1 q).1)) (nx m) (hn m) ⟨x, hx⟩ ⟨y, hy⟩ fun h => ne (congrArg Subtype.val h)).1
  have full : (fun a b => (Current.kl (boxK J m) ∅ s(a, b) : ℝ)) = dbl (fun u v : half m => if nbr u v then J else 0) (wbd J m) 1 := by
    ext a b
    rw [dbl_place]
    simp only [Current.kl, Finset.notMem_empty, if_false, boxK_mk]
    split_ifs
    · exact Real.coe_toNNReal _ hJ
    · rfl
  have cut : ∀ a b, (Current.kl (boxK J m) (outer (half m)) s(a, b) : ℝ) = if (∃ v, a = Sum.inr v) ∨ ∃ v, b = Sum.inr v then 0 else if nbr (place m a) (place m b) then J else 0 := fun a b => by
    simp only [Current.kl, mem_outer, boxK_mk]
    have : (∃ v : half m, Sum.inr v ∈ s(a, b)) ↔ (∃ v, a = Sum.inr v) ∨ ∃ v, b = Sum.inr v := by
      simp only [Sym2.mem_iff, exists_or, eq_comm]
    rw [if_congr this rfl rfl]
    split_ifs
    · rfl
    · exact Real.coe_toNNReal _ hJ
    · rfl
  have hf : twoI (boxK J m) (outer (half m)) (.inl ⟨x, hx⟩) (.inl ⟨y, hy⟩) = Spin.G (Spin.ising 1) (fun u v : half m => if nbr u v then J else 0) ⟨x, hx⟩ ⟨y, hy⟩ := by
    rw [twoI_G]
    exact G_inl (Spin.ising_law 1) (fun u v => by rw [cut, if_neg (by simp)]; rfl) (fun a v => by rw [cut, if_pos (Or.inr ⟨v, rfl⟩)]) (fun u b => by rw [cut, if_pos (Or.inl ⟨u, rfl⟩)]) _ _
  rw [hf, twoI_G, twoI_G, full] at key
  rw [← box_eq (Spin.ising_law 1) hJ hx hy, key]
  unfold boxA boxB
  rw [dite_eq_left ⟨⟨hx, hy⟩, ne⟩, dite_eq_left ⟨⟨hx, hy⟩, ne⟩]
  ring

open IsingWall in
lemma boxAB_nonneg {J : ℝ} {nx : Orders} (hn : ∀ m, Order (nx m)) (m : ℕ) (x y : Site) : 0 ≤ boxA nx J m x y ∧ 0 ≤ boxB nx J m x y := by
  classical
  by_cases h : (x ∈ half m ∧ y ∈ half m) ∧ x ≠ y
  · have key := (wall_ising (half m) (boxK J m) (fun v => by rw [boxK_mk, if_neg (nbr_self _)]) (fun u v => by rw [boxK_mk, boxK_mk]; exact if_congr nbr_mirr.symm rfl rfl)
      (fun u v h => by rw [boxK_mk]; exact if_neg fun q => h (Subtype.ext ((nbr_wall (half_mem.1 u.2).2 (half_mem.1 v.2).2).1 q).1)) (nx m) (hn m) ⟨x, h.1.1⟩ ⟨y, h.1.2⟩ fun q => h.2 (congrArg Subtype.val q)).2
    unfold boxA boxB
    rw [dite_eq_left h, dite_eq_left h]
    exact key
  · unfold boxA boxB
    rw [dite_eq_right h, dite_eq_right h]
    exact ⟨le_rfl, le_rfl⟩

/-- On the diagonal. -/
lemma ising_one (V : Finset Z4) (K : Z4 → Z4 → ℝ) {x : Z4} (hx : x ∈ V) : Spin.gV (Spin.ising 1) K V x x = 1 := by
  rw [gV_in hx hx]
  refine (LeeYang.ev_sum (ι := V) (Dom.res K V) (f := fun φ => φ ⟨x, hx⟩ * φ ⟨x, hx⟩) (by fun_prop)).trans ?_
  have q := LeeYang.part_ising_pos (ι := V) (Dom.res K V)
  refine (congrArg (· / _) (Finset.sum_congr rfl fun s _ => ?_)).trans (div_self q.ne')
  change Current.sg (s ⟨x, hx⟩) * Current.sg (s ⟨x, hx⟩) * _ = _
  have e : ∀ a : ZMod 2, Current.sg a * Current.sg a = 1 := fun a => by unfold Current.sg; split_ifs <;> norm_num
  rw [e, one_mul]

end FlatTriviality
