import FixedCoupling.RgAlg
/-!
Package S4a, Lemma 8 of `laststep.md`, algebra: the polymer gas `Ξ_V = ∑ ∏ w(Y)`, its recursion, the logarithm
`L_V = ∑_{b ∈ V} Log(Ξ_{V ≤ b}/Ξ_{V < b})` for a fixed order of the blocks and `F_Y = ∑_{V ⊆ Y} (-1)^{|Y∖V|} L_V`.
-/
open Finset
namespace Rg
variable {α : Type*}

section comb
variable [DecidableEq α] (G : SimpleGraph α)

/-- The partition function of the gas in `V`. -/
noncomputable def ln_Xi {R : Type*} [CommRing R] (w : Finset α → R) (V : Finset α) : R := circ G (fun _ => 1) w V

lemma ln_Xi_eq {R : Type*} [CommRing R] (w : Finset α → R) (V : Finset α) : ln_Xi G w V = ∑ Z ∈ V.powerset, ext G w Z := by
  simp [ln_Xi, circ]

lemma ln_Xi_empty {R : Type*} [CommRing R] (w : Finset α → R) : ln_Xi G w ∅ = 1 := alg_circ_empty _ _

open Classical in
/-- The blocks of `V` that neither lie in `Y` nor touch it. -/
noncomputable def ln_far (Y V : Finset α) : Finset α := V.filter fun v => v ∉ Y ∧ ∀ y ∈ Y, ¬ G.Adj y v

open Classical in
/-- The polymers in `V` through `b`. -/
noncomputable def ln_thr (b : α) (V : Finset α) : Finset (Finset α) := V.powerset.filter fun Y => b ∈ Y ∧ Conn G Y

variable {G}
lemma ln_mem_far {Y V : Finset α} {v : α} : v ∈ ln_far G Y V ↔ v ∈ V ∧ v ∉ Y ∧ ∀ y ∈ Y, ¬ G.Adj y v := by classical simp [ln_far]
lemma ln_mem_thr {b : α} {V Y : Finset α} : Y ∈ ln_thr G b V ↔ Y ⊆ V ∧ b ∈ Y ∧ Conn G Y := by classical simp [ln_thr]

lemma ln_far_far {Y V Z : Finset α} (hZ : Z ⊆ ln_far G Y V) : alg_Far G Y Z := fun y hy z hz => by
  have h := (ln_mem_far.1 (hZ hz)).2
  exact ⟨fun e => h.1 (e ▸ hy), h.2 y hy⟩

/-- The recursion. -/
theorem ln_Xi_rec {R : Type*} [CommRing R] (w : Finset α → R) {V : Finset α} {b : α} (hb : b ∈ V) :
    ln_Xi G w V = ln_Xi G w (V.erase b) + ∑ Y ∈ ln_thr G b V, w Y * ln_Xi G w (ln_far G Y V) := by
  simp only [ln_Xi_eq]
  rw [← sum_filter_add_sum_filter_not V.powerset (fun Z => b ∉ Z)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext Z; simp only [mem_filter, mem_powerset, subset_erase]
  · simp only [mul_sum]
    rw [sum_sigma']
    symm
    have hcomp : ∀ p : (Σ _ : Finset α, Finset α), p ∈ ((ln_thr G b V).sigma fun Y => (ln_far G Y V).powerset) → p.1 ∈ comps G (p.1 ∪ p.2) := by
      rintro ⟨Y, Z⟩ hp
      obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      rw [alg_comps_union (ln_far_far (mem_powerset.1 h2)), alg_comps_conn (ln_mem_thr.1 h1).2.2]
      exact mem_union_left _ (mem_singleton_self _)
    refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨Y, Z⟩ hp
      obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      have h1 := ln_mem_thr.1 h1
      refine mem_filter.2 ⟨mem_powerset.2 (union_subset h1.1 fun z hz => (ln_mem_far.1 (mem_powerset.1 h2 hz)).1), ?_⟩
      exact not_not.2 (mem_union_left _ h1.2.1)
    · rintro ⟨Y, Z⟩ hp ⟨Y', Z'⟩ hp' h
      have h1 := hcomp _ hp; have h2 := hcomp _ hp'
      simp only at h h1 h2
      rw [← h] at h2
      have hY : Y = Y' := alg_comps_eq_of_inter h1 h2 ⟨b, mem_inter.2 ⟨(ln_mem_thr.1 (mem_sigma.1 hp).1).2.1, (ln_mem_thr.1 (mem_sigma.1 hp').1).2.1⟩⟩
      subst hY
      have d1 := (ln_far_far (mem_powerset.1 (mem_sigma.1 hp).2)).disjoint
      have d2 := (ln_far_far (mem_powerset.1 (mem_sigma.1 hp').2)).disjoint
      simp only at d1 d2
      have : Z = Z' := by
        rw [← union_sdiff_cancel_left d1, ← union_sdiff_cancel_left d2]
        exact congrArg (· \ Y) h
      rw [this]
    · intro Z hZ
      obtain ⟨h1, h2⟩ := mem_filter.1 hZ
      have h1 := mem_powerset.1 h1
      obtain ⟨Y, hY, hbY⟩ := alg_exists_comp (G := G) (not_not.1 h2)
      obtain ⟨a1, a2, a3⟩ := alg_mem_comps.1 hY
      refine ⟨⟨Y, Z \ Y⟩, mem_sigma.2 ⟨ln_mem_thr.2 ⟨a1.trans h1, hbY, a2⟩, mem_powerset.2 fun z hz => ?_⟩, union_sdiff_of_subset a1⟩
      have hz := mem_sdiff.1 hz
      exact ln_mem_far.2 ⟨h1 hz.1, hz.2, fun y hy => a3 y hy z hz.1 hz.2⟩
    · rintro ⟨Y, Z⟩ hp
      obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      rw [alg_ext_union _ (ln_far_far (mem_powerset.1 h2)), alg_ext_conn _ (ln_mem_thr.1 h1).2.2]

lemma ln_Xi_congr {R : Type*} [CommRing R] {w w' : Finset α → R} {V : Finset α} (h : ∀ Y ⊆ V, w Y = w' Y) : ln_Xi G w V = ln_Xi G w' V :=
  alg_circ_congr (fun _ _ => rfl) fun Y hY _ => h Y hY

lemma ln_Xi_union {R : Type*} [CommRing R] (w : Finset α → R) {A B : Finset α} (h : alg_Far G A B) : ln_Xi G w (A ∪ B) = ln_Xi G w A * ln_Xi G w B :=
  alg_circ_union _ _ h

/-- If all polymers through `b` have activity zero, `b` may be removed. -/
lemma ln_Xi_erase {R : Type*} [CommRing R] {w : Finset α → R} {b : α} {V : Finset α} (h : ∀ Y ⊆ V, b ∈ Y → w Y = 0) :
    ln_Xi G w (V.erase b) = ln_Xi G w V := by
  by_cases hb : b ∈ V
  · rw [ln_Xi_rec w hb, sum_eq_zero, add_zero]
    intro Y hY
    obtain ⟨h1, h2, _⟩ := ln_mem_thr.1 hY
    rw [h Y h1 h2, zero_mul]
  · rw [erase_eq_of_notMem hb]

/-- An alternating sum over subsets vanishes if one element does not matter. -/
lemma ln_alt {Y : Finset α} {b : α} (hb : b ∈ Y) {g : Finset α → ℂ} (hg : ∀ V ⊆ Y, g (V.erase b) = g V) :
    ∑ V ∈ Y.powerset, (-1 : ℂ) ^ (Y \ V).card * g V = 0 := by
  refine sum_involution (fun V _ => if b ∈ V then V.erase b else insert b V) ?_ ?_ ?_ ?_
  · intro V hV
    have hV := mem_powerset.1 hV
    by_cases h : b ∈ V
    · simp only [h, ite_true]
      have e : Y \ V.erase b = insert b (Y \ V) := by ext x; simp only [mem_sdiff, mem_erase, mem_insert]; grind
      rw [hg V hV, e, card_insert_of_notMem (by simp [h]), pow_succ]; ring
    · simp only [h, ite_false]
      have e : Y \ V = insert b (Y \ insert b V) := by ext x; simp only [mem_sdiff, mem_insert]; grind
      have h1 := hg (insert b V) (insert_subset hb hV)
      rw [erase_insert h] at h1
      rw [e, card_insert_of_notMem (by simp), pow_succ, h1]; ring
  · intro V _ _ h
    by_cases hbV : b ∈ V
    · simp only [hbV, ite_true] at h; have := h ▸ hbV; simp at this
    · simp only [hbV, ite_false] at h; exact hbV (h ▸ mem_insert_self b V)
  · intro V hV
    have hV := mem_powerset.1 hV
    split_ifs
    · exact mem_powerset.2 ((erase_subset _ _).trans hV)
    · exact mem_powerset.2 (insert_subset hb hV)
  · intro V _
    by_cases h : b ∈ V <;> simp [h, insert_erase, erase_insert]

/-- Möbius inversion. -/
lemma ln_moeb (g : Finset α → ℂ) (X : Finset α) : ∑ Y ∈ X.powerset, ∑ V ∈ Y.powerset, (-1 : ℂ) ^ (Y \ V).card * g V = g X := by
  rw [sum_comm' (t' := X.powerset) (s' := fun V => X.powerset.filter (V ⊆ ·))]
  · have h : ∀ V ∈ X.powerset, ∑ Y ∈ X.powerset.filter (V ⊆ ·), (-1 : ℂ) ^ (Y \ V).card * g V = if V = X then g X else 0 := by
      intro V hV
      have hV := mem_powerset.1 hV
      rw [← sum_mul]
      have e : ∑ Y ∈ X.powerset.filter (V ⊆ ·), (-1 : ℂ) ^ (Y \ V).card = ∑ S ∈ (X \ V).powerset, (-1 : ℂ) ^ S.card := by
        refine sum_nbij' (fun Y => Y \ V) (fun S => V ∪ S) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
        · intro Y hY; exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hY).1) Subset.rfl)
        · intro S hS
          exact mem_filter.2 ⟨mem_powerset.2 (union_subset hV ((mem_powerset.1 hS).trans sdiff_subset)), subset_union_left⟩
        · intro Y hY; exact union_sdiff_of_subset (mem_filter.1 hY).2
        · intro S hS
          exact union_sdiff_cancel_left (disjoint_of_subset_right (mem_powerset.1 hS) disjoint_sdiff)
      have h2 := sum_powerset_neg_one_pow_card (x := X \ V)
      have h3 : ∑ S ∈ (X \ V).powerset, (-1 : ℂ) ^ S.card = if X \ V = ∅ then 1 else 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h2
      rw [e, h3]
      by_cases hVX : V = X
      · subst hVX; simp
      · rw [ite_eq_right hVX, ite_eq_right fun h => hVX (Subset.antisymm hV (sdiff_eq_empty_iff_subset.1 h)), zero_mul]
    rw [sum_congr rfl h, sum_ite_eq' X.powerset X fun _ => g X]; simp
  · intro Y V
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => h.1⟩
end comb

section log
variable [LinearOrder α] (G : SimpleGraph α)

/-- The logarithm of the gas in `V`, one block after the other. -/
noncomputable def ln_L (w : Finset α → ℂ) (V : Finset α) : ℂ :=
  ∑ b ∈ V, Complex.log (ln_Xi G w (V.filter (· ≤ b)) / ln_Xi G w (V.filter (· < b)))
/-- The cluster function. -/
noncomputable def ln_F (w : Finset α → ℂ) (Y : Finset α) : ℂ := ∑ V ∈ Y.powerset, (-1 : ℂ) ^ (Y \ V).card * ln_L G w V

variable {G}
lemma ln_F_sum (w : Finset α → ℂ) (X : Finset α) : ∑ Y ∈ X.powerset, ln_F G w Y = ln_L G w X := ln_moeb _ X

lemma ln_L_congr {w w' : Finset α → ℂ} {V : Finset α} (h : ∀ Y ⊆ V, w Y = w' Y) : ln_L G w V = ln_L G w' V :=
  sum_congr rfl fun b _ => by
    rw [ln_Xi_congr fun Y hY => h Y (hY.trans (filter_subset _ _)), ln_Xi_congr fun Y hY => h Y (hY.trans (filter_subset _ _))]

/-- `F_Y` depends on the activities in `Y` only. -/
theorem ln_F_congr {w w' : Finset α → ℂ} {Y : Finset α} (h : ∀ Z ⊆ Y, w Z = w' Z) : ln_F G w Y = ln_F G w' Y :=
  sum_congr rfl fun V hV => by rw [ln_L_congr fun Z hZ => h Z (hZ.trans (mem_powerset.1 hV))]

lemma ln_L_exp {w : Finset α → ℂ} : ∀ {V : Finset α}, (∀ V' ⊆ V, ln_Xi G w V' ≠ 0) → Complex.exp (ln_L G w V) = ln_Xi G w V := by
  intro V
  induction V using Finset.induction_on_max with
  | empty => intro _; simp [ln_L, ln_Xi_empty]
  | insert b V hb ih =>
    intro h
    have hbV : b ∉ V := fun h => lt_irrefl _ (hb b h)
    have e1 : (insert b V).filter (· ≤ b) = insert b V := filter_true_of_mem fun x hx => by
      rcases mem_insert.1 hx with rfl | h; exacts [le_rfl, (hb x h).le]
    have e2 : (insert b V).filter (· < b) = V := by
      ext x; simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, hb x h⟩⟩
    have hA : Complex.log (ln_Xi G w ((insert b V).filter (· ≤ b)) / ln_Xi G w ((insert b V).filter (· < b))) =
        Complex.log (ln_Xi G w (insert b V) / ln_Xi G w V) := by rw [e1, e2]
    have hB : ∑ c ∈ V, Complex.log (ln_Xi G w ((insert b V).filter (· ≤ c)) / ln_Xi G w ((insert b V).filter (· < c))) = ln_L G w V :=
      sum_congr rfl fun c hc => by
        have hcb := hb c hc
        rw [filter_insert, filter_insert, ite_eq_right (not_le.2 hcb), ite_eq_right (not_lt.2 hcb.le)]
    have h1 : ln_L G w (insert b V) = Complex.log (ln_Xi G w (insert b V) / ln_Xi G w V) + ln_L G w V := by
      rw [← hA, ← hB]; exact sum_insert hbV
    rw [h1, Complex.exp_add, ih fun V' hV' => h V' (hV'.trans (subset_insert _ _)),
      Complex.exp_log (div_ne_zero (h _ Subset.rfl) (h V (subset_insert _ _))), div_mul_cancel₀ _ (h V (subset_insert _ _))]

/-- `Ξ_X = exp ∑_{Y ⊆ X} F_Y`. -/
theorem ln_exp_F {w : Finset α → ℂ} {X : Finset α} (h : ∀ V' ⊆ X, ln_Xi G w V' ≠ 0) :
    ln_Xi G w X = Complex.exp (∑ Y ∈ X.powerset, ln_F G w Y) := by rw [ln_F_sum, ln_L_exp h]

lemma ln_ratio_far {w : Finset α → ℂ} {A B : Finset α} (hf : alg_Far G A B) {b : α} (hb : b ∈ A) (h : ln_Xi G w (B.filter (· < b)) ≠ 0) :
    ln_Xi G w ((A ∪ B).filter (· ≤ b)) / ln_Xi G w ((A ∪ B).filter (· < b)) = ln_Xi G w (A.filter (· ≤ b)) / ln_Xi G w (A.filter (· < b)) := by
  have e : B.filter (· ≤ b) = B.filter (· < b) := by
    ext x; simp only [mem_filter]
    exact ⟨fun hx => ⟨hx.1, lt_of_le_of_ne hx.2 fun e => (hf b hb x hx.1).1 e.symm⟩, fun hx => ⟨hx.1, hx.2.le⟩⟩
  have h1 : ln_Xi G w ((A ∪ B).filter (· ≤ b)) = ln_Xi G w (A.filter (· ≤ b)) * ln_Xi G w (B.filter (· < b)) := by
    rw [filter_union, ln_Xi_union w (hf.mono (filter_subset _ _) (filter_subset _ _)), e]
  have h2 : ln_Xi G w ((A ∪ B).filter (· < b)) = ln_Xi G w (A.filter (· < b)) * ln_Xi G w (B.filter (· < b)) := by
    rw [filter_union, ln_Xi_union w (hf.mono (filter_subset _ _) (filter_subset _ _))]
  rw [h1, h2]
  exact mul_div_mul_right _ _ h

lemma ln_L_union {w : Finset α → ℂ} {A B : Finset α} (hf : alg_Far G A B) (h : ∀ V' ⊆ A ∪ B, ln_Xi G w V' ≠ 0) :
    ln_L G w (A ∪ B) = ln_L G w A + ln_L G w B := by
  have h1 : ∑ b ∈ A, Complex.log (ln_Xi G w ((A ∪ B).filter (· ≤ b)) / ln_Xi G w ((A ∪ B).filter (· < b))) = ln_L G w A :=
    sum_congr rfl fun b hb => congrArg _ (ln_ratio_far hf hb (h _ ((filter_subset _ _).trans subset_union_right)))
  have h2 : ∑ b ∈ B, Complex.log (ln_Xi G w ((B ∪ A).filter (· ≤ b)) / ln_Xi G w ((B ∪ A).filter (· < b))) = ln_L G w B :=
    sum_congr rfl fun b hb => congrArg _ (ln_ratio_far hf.symm hb (h _ ((filter_subset _ _).trans subset_union_left)))
  rw [union_comm B A] at h2
  rw [← h1, ← h2]
  exact sum_union hf.disjoint

/-- `F_Y = 0` for `Y` not connected. -/
theorem ln_F_conn {w : Finset α → ℂ} {Y : Finset α} (h : ∀ V' ⊆ Y, ln_Xi G w V' ≠ 0) (hY : ¬ Conn G Y) : ln_F G w Y = 0 := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp [ln_F, ln_L]
  obtain ⟨S, hS, hSne, hsep, hSY⟩ : ∃ S ⊆ Y, S.Nonempty ∧ Sep G Y S ∧ S ≠ Y := by
    by_contra hc; push_neg at hc; exact hY ((alg_conn_iff Y).2 ⟨hne, hc⟩)
  have hf : alg_Far G S (Y \ S) := fun s hs y hy => by
    have hy := mem_sdiff.1 hy
    exact ⟨fun e => hy.2 (e ▸ hs), hsep s hs y hy.1 hy.2⟩
  obtain ⟨c, hc⟩ : (Y \ S).Nonempty := sdiff_nonempty.2 fun h => hSY (Subset.antisymm hS h)
  obtain ⟨s, hs⟩ := hSne
  have h1 : ∀ V ∈ Y.powerset, (-1 : ℂ) ^ (Y \ V).card * ln_L G w V =
      (-1 : ℂ) ^ (Y \ V).card * ln_L G w (V ∩ S) + (-1 : ℂ) ^ (Y \ V).card * ln_L G w (V \ S) := fun V hV => by
    have hV := mem_powerset.1 hV
    have e : V = V ∩ S ∪ V \ S := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    conv_lhs => rw [e]
    rw [ln_L_union (hf.mono inter_subset_right (sdiff_subset_sdiff hV Subset.rfl)) (by rw [← e]; exact fun V' h' => h V' (h'.trans hV)), ← e, mul_add]
  rw [ln_F, sum_congr rfl h1, sum_add_distrib,
    ln_alt (mem_sdiff.1 hc).1 (g := fun V => ln_L G w (V ∩ S)) (fun V _ => by
      congr 1; ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => (mem_sdiff.1 hc).2 (e ▸ h.2), h.1⟩, h.2⟩⟩),
    ln_alt (hS hs) (g := fun V => ln_L G w (V \ S)) (fun V _ => by
      congr 1; ext x; simp only [mem_sdiff, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (e ▸ hs), h.1⟩, h.2⟩⟩), add_zero]

/-- `F_Y = 0` if all polymers through some block of `Y` have activity zero. -/
theorem ln_F_zero {w : Finset α → ℂ} {Y : Finset α} {b : α} (hb : b ∈ Y) (h : ∀ V' ⊆ Y, ln_Xi G w V' ≠ 0) (h0 : ∀ Z ⊆ Y, b ∈ Z → w Z = 0) :
    ln_F G w Y = 0 := by
  refine ln_alt hb fun V hV => ?_
  have h1 : ∀ p : α → Prop, ∀ [DecidablePred p], ln_Xi G w ((V.erase b).filter p) = ln_Xi G w (V.filter p) := fun p _ => by
    rw [filter_erase]
    exact ln_Xi_erase fun Z hZ hbZ => h0 Z (hZ.trans ((filter_subset _ _).trans hV)) hbZ
  unfold ln_L
  simp only [h1]
  by_cases hbV : b ∈ V
  · rw [← add_sum_erase V _ hbV]
    have h2 : ln_Xi G w (V.filter (· < b)) = ln_Xi G w (V.filter (· ≤ b)) := by
      rw [← ln_Xi_erase (b := b) (V := V.filter (· ≤ b)) fun Z hZ hbZ => h0 Z (hZ.trans ((filter_subset _ _).trans hV)) hbZ]
      congr 1; ext x; simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.2.ne, h.1, h.2.le⟩, fun h => ⟨h.2.1, lt_of_le_of_ne h.2.2 h.1⟩⟩
    rw [h2, div_self (h _ ((filter_subset _ _).trans hV)), Complex.log_one, zero_add]
  · rw [erase_eq_of_notMem hbV]
end log
end Rg
