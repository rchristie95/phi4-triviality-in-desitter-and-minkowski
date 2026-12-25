module

public import DSTriviality.UrsellMono

/-!
# Clusters of spins

For Ising spins `σ = ±1` on a finite set and couplings `J ≥ 0`, let `Kk J T f` be the sum of `f(σ) exp(∑_{x, y ∈ T} J x y σ_x σ_y)` over all configurations.
`cluster`: if `f` is a polynomial with nonnegative coefficients in the spins in `B`, then `Kk J T f = ∑_U κ_U Kk J (T \ U) 1` for all `T ⊇ B`, with weights `κ_U ≥ 0` that do not depend on `T`
and vanish unless `B ⊆ U`.  (`U` is the cluster of `B`.)  This is the combinatorial part of Lemma 1 of the erratum of Camia, Jiang and Newman (arXiv:2611.09151), without currents.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Current (sg)

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sg_sq (a : ZMod 2) : sg a * sg a = 1 := by unfold Current.sg; split_ifs <;> norm_num

/-! ### Functions of some of the spins -/

/-- `f` depends only on the spins in `B`. -/
def Dep {R : Type*} (B : Finset V) (f : (V → ZMod 2) → R) : Prop := ∀ s t, (∀ x ∈ B, s x = t x) → f s = f t

/-- Exchange two configurations outside `B`. -/
def swp (B : Finset V) (p : (V → ZMod 2) × (V → ZMod 2)) : (V → ZMod 2) × (V → ZMod 2) := (fun x => if x ∈ B then p.1 x else p.2 x, fun x => if x ∈ B then p.2 x else p.1 x)

lemma swp_inv (B : Finset V) : Function.Involutive (swp B) := fun p => by
  ext x <;> simp only [swp] <;> split_ifs <;> rfl

/-- **Independence.** -/
lemma factor {R : Type*} [CommRing R] {B : Finset V} {f g : (V → ZMod 2) → R} (hf : Dep B f) (hg : Dep Bᶜ g) :
    (Fintype.card (V → ZMod 2) : R) * ∑ s, f s * g s = (∑ s, f s) * ∑ s, g s := by
  have h1 : (∑ s, f s) * ∑ s, g s = ∑ p : (V → ZMod 2) × (V → ZMod 2), f p.1 * g p.2 := by rw [sum_mul_sum, Fintype.sum_prod_type]
  have h2 : ∑ p : (V → ZMod 2) × (V → ZMod 2), f p.1 * g p.2 = ∑ p : (V → ZMod 2) × (V → ZMod 2), f p.1 * g p.1 := by
    rw [← Equiv.sum_comp (swp_inv B).toPerm]
    refine sum_congr rfl fun p _ => ?_
    change f (swp B p).1 * g (swp B p).2 = _
    rw [hf (swp B p).1 p.1 fun x hx => by simp [swp, hx], hg (swp B p).2 p.1 fun x hx => by simp [swp, mem_compl.1 hx]]
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]

/-- Polynomials with nonnegative coefficients in the spins in `B`. -/
inductive Cn (B : Finset V) : ((V → ZMod 2) → ℝ) → Prop
  | const {a : ℝ} (h : 0 ≤ a) : Cn B fun _ => a
  | coord {x : V} (h : x ∈ B) : Cn B fun s => sg (s x)
  | add {f g} : Cn B f → Cn B g → Cn B fun s => f s + g s
  | mul {f g} : Cn B f → Cn B g → Cn B fun s => f s * g s

variable {B : Finset V} {f : (V → ZMod 2) → ℝ}

lemma Cn.mono {B' : Finset V} (h : B ⊆ B') (hf : Cn B f) : Cn B' f := by
  induction hf with
  | const h => exact .const h
  | coord hx => exact .coord (h hx)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2

lemma Cn.dep (hf : Cn B f) : Dep B f := by
  induction hf with
  | const h => exact fun _ _ _ => rfl
  | coord hx => exact fun s t e => by dsimp only; rw [e _ hx]
  | add _ _ h1 h2 => exact fun s t e => by dsimp only; rw [h1 s t e, h2 s t e]
  | mul _ _ h1 h2 => exact fun s t e => by dsimp only; rw [h1 s t e, h2 s t e]

lemma Cn.prod {α : Type*} [DecidableEq α] (t : Finset α) {F : α → (V → ZMod 2) → ℝ} (h : ∀ a ∈ t, Cn B (F a)) : Cn B fun s => ∏ a ∈ t, F a s := by
  induction t using Finset.induction_on with
  | empty => simpa using Cn.const (B := B) zero_le_one
  | insert a t ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun b hb => h b (mem_insert_of_mem hb))

/-- `∏ (1 + g) - 1`. -/
lemma Cn.prod_sub {α : Type*} [DecidableEq α] (t : Finset α) {F : α → (V → ZMod 2) → ℝ} (h : ∀ a ∈ t, Cn B (F a)) : Cn B fun s => ∏ a ∈ t, (1 + F a s) - 1 := by
  induction t using Finset.induction_on with
  | empty => simpa using Cn.const (B := B) le_rfl
  | insert a t ha ih =>
    have h1 := h a (mem_insert_self _ _)
    have h2 := ih fun b hb => h b (mem_insert_of_mem hb)
    have := (h1.add h2).add (h1.mul h2)
    refine (congrArg (Cn B) (funext fun s => ?_)).mp this
    rw [prod_insert ha]; ring

lemma Cn.poly (hf : Cn B f) : ∃ p : MvPolynomial V NNReal, ∀ s, f s = MvPolynomial.eval₂ NNReal.toRealHom (fun x => sg (s x)) p := by
  induction hf with
  | @const a h => exact ⟨MvPolynomial.C a.toNNReal, fun s => by rw [MvPolynomial.eval₂_C]; exact (Real.coe_toNNReal a h).symm⟩
  | coord hx => exact ⟨MvPolynomial.X _, fun s => by rw [MvPolynomial.eval₂_X]⟩
  | add _ _ h1 h2 => obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2; exact ⟨p + q, fun s => by rw [MvPolynomial.eval₂_add, ← hp, ← hq]⟩
  | mul _ _ h1 h2 => obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2; exact ⟨p * q, fun s => by rw [MvPolynomial.eval₂_mul, ← hp, ← hq]⟩

/-- **Griffiths' first inequality.** -/
lemma Cn.sum_nonneg (hf : Cn B f) : 0 ≤ ∑ s, f s := by
  obtain ⟨p, hp⟩ := hf.poly
  simp only [hp, MvPolynomial.eval₂_eq']
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [← Finset.mul_sum]
  refine mul_nonneg (NNReal.coe_nonneg _) ?_
  have := Fintype.prod_sum fun (x : V) (u : ZMod 2) => sg u ^ m x
  rw [← this]
  refine prod_nonneg fun x _ => ?_
  have e : ∑ u : ZMod 2, sg u ^ m x = 1 + (-1) ^ m x := by
    have : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, sum_pair (by decide)]; simp [Current.sg]
  rw [e]
  rcases neg_one_pow_eq_or ℝ (m x) with h | h <;> rw [h] <;> norm_num

/-! ### Couplings -/

/-- The weight of the couplings in `T`. -/
noncomputable def wt (J : V → V → ℝ) (T : Finset V) (s : V → ZMod 2) : ℝ := Real.exp (∑ x ∈ T, ∑ y ∈ T, J x y * (sg (s x) * sg (s y)))

lemma wt_dep (J : V → V → ℝ) (T : Finset V) : Dep T (wt J T) := fun s t e => by
  unfold wt; congr 1
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [e x hx, e y hy]

lemma Dep.mono {R : Type*} {B B' : Finset V} (h : B ⊆ B') {f : (V → ZMod 2) → R} (hf : Dep B f) : Dep B' f := fun s t e => hf s t fun x hx => e x (h hx)

/-- `exp(a σ σ') = 1 + (a polynomial with nonnegative coefficients)`. -/
lemma exp_ss (a : ℝ) (u v : ZMod 2) : Real.exp (a * (sg u * sg v)) = 1 + ((Real.cosh a - 1) + Real.sinh a * (sg u * sg v)) := by
  have h : sg u * sg v = 1 ∨ sg u * sg v = -1 := by unfold Current.sg; split_ifs <;> norm_num
  rcases h with h | h <;> rw [h]
  · rw [mul_one, mul_one, ← Real.cosh_add_sinh]; ring
  · rw [mul_neg_one, mul_neg_one, ← Real.cosh_sub_sinh]; ring

lemma wt_cn {J : V → V → ℝ} (J0 : ∀ x y, 0 ≤ J x y) (T : Finset V) : Cn T (wt J T) := by
  have e : wt J T = fun s => ∏ x ∈ T, ∏ y ∈ T, (1 + ((Real.cosh (J x y) - 1) + Real.sinh (J x y) * (sg (s x) * sg (s y)))) := by
    ext s; unfold wt; rw [Real.exp_sum]
    refine prod_congr rfl fun x _ => ?_
    rw [Real.exp_sum]; exact prod_congr rfl fun y _ => exp_ss _ _ _
  rw [e]
  refine Cn.prod _ fun x hx => Cn.prod _ fun y hy => (Cn.const zero_le_one).add ((Cn.const (sub_nonneg.2 (Real.one_le_cosh _))).add ((Cn.const (Real.sinh_nonneg_iff.2 (J0 x y))).mul ((Cn.coord hx).mul (Cn.coord hy))))

/-- The sum over all configurations. -/
noncomputable def Kk (J : V → V → ℝ) (T : Finset V) (f : (V → ZMod 2) → ℝ) : ℝ := ∑ s, f s * wt J T s

/-- The factor for the couplings between `B` and `v`, minus one. -/
noncomputable def Gv (J : V → V → ℝ) (B : Finset V) (v : V) (s : V → ZMod 2) : ℝ := ∏ b ∈ B, (1 + ((Real.cosh (J b v + J v b) - 1) + Real.sinh (J b v + J v b) * (sg (s b) * sg (s v)))) - 1

lemma Gv_cn {J : V → V → ℝ} (J0 : ∀ x y, 0 ≤ J x y) (B : Finset V) {v : V} {B' : Finset V} (h : B ⊆ B') (hv : v ∈ B') : Cn B' (Gv J B v) :=
  Cn.prod_sub _ fun b hb => (Cn.const (sub_nonneg.2 (Real.one_le_cosh _))).add ((Cn.const (Real.sinh_nonneg_iff.2 (add_nonneg (J0 _ _) (J0 _ _)))).mul ((Cn.coord (h hb)).mul (Cn.coord hv)))

/-- The couplings without those between `B` and its complement. -/
def cutJ (J : V → V → ℝ) (B : Finset V) (x y : V) : ℝ := if (x ∈ B ↔ y ∈ B) then J x y else 0

lemma wt_split (J : V → V → ℝ) {B T : Finset V} (h : B ⊆ T) (s : V → ZMod 2) : wt J T s = wt J B s * wt J (T \ B) s * ∏ v ∈ T \ B, (1 + Gv J B v s) := by
  have e : ∀ v, 1 + Gv J B v s = Real.exp (∑ b ∈ B, (J b v + J v b) * (sg (s b) * sg (s v))) := fun v => by
    unfold Gv; rw [Real.exp_sum, add_sub_cancel]; exact prod_congr rfl fun b _ => (exp_ss _ _ _).symm
  simp only [e]
  unfold wt
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have d : ∀ F : V → ℝ, ∑ x ∈ T, F x = ∑ x ∈ B, F x + ∑ x ∈ T \ B, F x := fun F => by rw [add_comm, sum_sdiff h]
  simp only [d, sum_add_distrib, add_mul]
  rw [sum_comm (s := T \ B) (t := B) (f := fun v b => J b v * (sg (s b) * sg (s v)))]
  have : ∑ x ∈ T \ B, ∑ y ∈ B, J x y * (sg (s x) * sg (s y)) = ∑ x ∈ T \ B, ∑ y ∈ B, J x y * (sg (s y) * sg (s x)) := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this]; ring

lemma wt_cut (J : V → V → ℝ) {B T : Finset V} (h : B ⊆ T) (s : V → ZMod 2) : wt (cutJ J B) T s = wt J B s * wt J (T \ B) s := by
  unfold wt
  rw [← Real.exp_add]
  congr 1
  have d : ∀ F : V → ℝ, ∑ x ∈ T, F x = ∑ x ∈ B, F x + ∑ x ∈ T \ B, F x := fun F => by rw [add_comm, sum_sdiff h]
  simp only [d, sum_add_distrib]
  have a1 : ∑ x ∈ B, ∑ y ∈ B, cutJ J B x y * (sg (s x) * sg (s y)) = ∑ x ∈ B, ∑ y ∈ B, J x y * (sg (s x) * sg (s y)) := sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [cutJ, hx, hy]
  have a2 : ∑ x ∈ B, ∑ y ∈ T \ B, cutJ J B x y * (sg (s x) * sg (s y)) = 0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [cutJ, hx, (mem_sdiff.1 hy).2]
  have a3 : ∑ x ∈ T \ B, ∑ y ∈ B, cutJ J B x y * (sg (s x) * sg (s y)) = 0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [cutJ, hy, (mem_sdiff.1 hx).2]
  have a4 : ∑ x ∈ T \ B, ∑ y ∈ T \ B, cutJ J B x y * (sg (s x) * sg (s y)) = ∑ x ∈ T \ B, ∑ y ∈ T \ B, J x y * (sg (s x) * sg (s y)) := sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [cutJ, (mem_sdiff.1 hx).2, (mem_sdiff.1 hy).2]
  rw [a1, a2, a3, a4]; ring

lemma wt_off (J : V → V → ℝ) {B T : Finset V} (h : Disjoint B T) : wt (cutJ J B) T = wt J T := by
  ext s; unfold wt; congr 1
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [cutJ, disjoint_right.1 h hx, disjoint_right.1 h hy]

/-- **The cluster of `B`.** -/
theorem cluster : ∀ (n : ℕ) (B : Finset V), Bᶜ.card = n → ∀ (J : V → V → ℝ), (∀ x y, 0 ≤ J x y) → ∀ h : (V → ZMod 2) → ℝ, Cn B h →
    ∃ κ : Finset V → ℝ, (∀ U, 0 ≤ κ U) ∧ (∀ U, κ U ≠ 0 → B ⊆ U) ∧ ∀ T, B ⊆ T → Kk J T h = ∑ U ∈ T.powerset, κ U * Kk J (T \ U) fun _ => 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hn J J0 h hh
  have J0' : ∀ x y, 0 ≤ cutJ J B x y := fun x y => by unfold cutJ; split_ifs <;> [exact J0 x y; exact le_rfl]
  have ex : ∀ C : Finset V, ∃ κ : Finset V → ℝ, C ∈ Bᶜ.powerset.erase ∅ → (∀ U, 0 ≤ κ U) ∧ (∀ U, κ U ≠ 0 → B ∪ C ⊆ U) ∧
      ∀ T, B ∪ C ⊆ T → Kk (cutJ J B) T (fun s => h s * ∏ v ∈ C, Gv J B v s) = ∑ U ∈ T.powerset, κ U * Kk (cutJ J B) (T \ U) fun _ => 1 := fun C => by
    by_cases hC : C ∈ Bᶜ.powerset.erase ∅
    · obtain ⟨c1, c2⟩ := mem_erase.1 hC
      rw [mem_powerset] at c2
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 c1
      have lt : (B ∪ C)ᶜ.card < n := by
        rw [← hn]
        refine card_lt_card ⟨compl_subset_compl.2 subset_union_left, fun k => ?_⟩
        have := k (c2 hv)
        simp [hv] at this
      obtain ⟨κ, a⟩ := ih _ lt (B ∪ C) rfl (cutJ J B) J0' (fun s => h s * ∏ v ∈ C, Gv J B v s)
        ((hh.mono subset_union_left).mul (Cn.prod _ fun v hv => Gv_cn J0 B subset_union_left (mem_union_right _ hv)))
      exact ⟨κ, fun _ => a⟩
    · exact ⟨0, fun k => (hC k).elim⟩
  choose κ hκ using ex
  set c : ℝ := ((Fintype.card (V → ZMod 2) : ℕ) : ℝ) with hc
  have c0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hB : 0 ≤ ∑ s, h s * wt J B s := (hh.mul (wt_cn J0 B)).sum_nonneg
  refine ⟨fun U => (if U = B then (∑ s, h s * wt J B s) / c else 0) + ∑ C ∈ Bᶜ.powerset.erase ∅, κ C U, fun U => ?_, fun U hU => ?_, fun T hT => ?_⟩
  · refine add_nonneg ?_ (Finset.sum_nonneg fun C hC => (hκ C hC).1 U)
    split_ifs <;> [positivity; exact le_rfl]
  · by_contra k
    refine hU ?_
    dsimp only
    rw [ite_eq_right (fun e : U = B => k (by rw [e])), zero_add]
    refine sum_eq_zero fun C hC => ?_
    by_contra k2
    exact k (subset_union_left.trans ((hκ C hC).2.1 U k2))
  · -- the first step of the exploration
    have e1 : Kk J T h = ∑ C ∈ (T \ B).powerset, Kk (cutJ J B) T fun s => h s * ∏ v ∈ C, Gv J B v s := by
      unfold Kk
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [wt_split J hT, prod_one_add, mul_sum, mul_sum]
      refine sum_congr rfl fun C _ => ?_
      rw [wt_cut J hT]; ring
    have e2 : Kk (cutJ J B) T (fun s => h s * ∏ v ∈ (∅ : Finset V), Gv J B v s) = (∑ s, h s * wt J B s) / c * Kk J (T \ B) fun _ => 1 := by
      have f := factor (B := B) (f := fun s => h s * wt J B s) (g := wt J (T \ B)) ((hh.mul (wt_cn J0 B)).dep) ((wt_dep J _).mono fun x hx => mem_compl.2 (mem_sdiff.1 hx).2)
      unfold Kk
      simp only [prod_empty, mul_one, one_mul, wt_cut J hT, ← mul_assoc]
      rw [div_mul_eq_mul_div, eq_div_iff c0.ne', mul_comm]; exact f
    have e3 : ∀ C ∈ (T \ B).powerset.erase ∅, Kk (cutJ J B) T (fun s => h s * ∏ v ∈ C, Gv J B v s) = ∑ U ∈ T.powerset, κ C U * Kk J (T \ U) fun _ => 1 := fun C hC => by
      obtain ⟨c1, c2⟩ := mem_erase.1 hC
      rw [mem_powerset] at c2
      have k := hκ C (mem_erase.2 ⟨c1, mem_powerset.2 fun x hx => mem_compl.2 (mem_sdiff.1 (c2 hx)).2⟩)
      rw [k.2.2 T (union_subset hT (c2.trans sdiff_subset))]
      refine sum_congr rfl fun U _ => ?_
      by_cases z : κ C U = 0
      · rw [z, zero_mul, zero_mul]
      · have : B ⊆ U := subset_union_left.trans (k.2.1 U z)
        unfold Kk
        rw [wt_off J (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (this hx))]
    rw [e1, ← add_sum_erase _ _ (empty_mem_powerset _), e2, sum_congr rfl e3, sum_comm]
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_powerset, hT, ite_true, sum_mul]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    refine sum_subset (fun C hC => ?_) fun C hC hC' => ?_
    · obtain ⟨c1, c2⟩ := mem_erase.1 hC
      exact mem_erase.2 ⟨c1, mem_powerset.2 fun x hx => mem_compl.2 (mem_sdiff.1 (mem_powerset.1 c2 hx)).2⟩
    · by_cases z : κ C U = 0
      · rw [z, zero_mul]
      · obtain ⟨c1, c2⟩ := mem_erase.1 hC
        have k := (hκ C hC).2.1 U z
        exact (hC' (mem_erase.2 ⟨c1, mem_powerset.2 fun x hx => mem_sdiff.2 ⟨mem_powerset.1 hU (k (mem_union_right _ hx)), mem_compl.1 (mem_powerset.1 c2 hx)⟩⟩)).elim

end DSTriviality.Urs
