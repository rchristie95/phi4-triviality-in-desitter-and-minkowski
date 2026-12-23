import DSTriviality.Scales

/-!
# `prop:clust`: the clusters of the sources meet in many annuli
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ}
  {L : ℕ} {η C₁ c₂ : ℝ}

/-- What is used about the critical homogeneous model besides (C1), (C2) for `v ≠ 0`: (C5), (C6), and `J G₀(0) ≥ 1/8`, which is part
of (C1). -/
structure Crit (G₀ : Z4 → ℝ) (J : ℝ) (P c₀ c₅ c₆ : ℝ) : Prop where
  hP : 0 ≤ P
  hc₀ : 0 < c₀
  hc₅ : 0 < c₅
  hc₆ : 0 ≤ c₆
  C5 : Many G₀ P c₀ c₅
  C6 : Grow G₀ c₆
  C10 : 1 / 8 ≤ J * G₀ 0

lemma ite_one_le (P : Prop) [Decidable P] : (if P then (1 : ℝ≥0∞) else 0) ≤ 1 := by split_ifs <;> simp

lemma pow_gap {n e m : ℕ} (hn : 2 ≤ n) (h : n ^ (e + 1) ≤ m) : n ^ e ≤ m - 1 := by
  have : 1 ≤ n ^ e := Nat.one_le_pow _ _ (by omega)
  have : n ^ (e + 1) = n ^ e * n := pow_succ _ _
  have : n ^ e * 2 ≤ n ^ e * n := Nat.mul_le_mul_left _ hn
  omega

lemma ring_within {r s N : ℕ} (h : N < r) : ring (rad p b) r s ⊆ within (bk b (bx p N)ᶜ) := fun e he => by
  refine mem_filter.2 ⟨mem_univ _, fun v hv => mem_product.2 ⟨mem_compl.2 fun k => ?_, mem_univ _⟩⟩
  have := ((mem_filter.1 he).2 v hv).1
  have := mem_bx.1 k
  simp only [rad] at *; omega

lemma ring_within' {r s n : ℕ} (h : s ≤ n) : ring (rad p b) r s ⊆ within (bk b (bx p n)) := fun e he => by
  refine mem_filter.2 ⟨mem_univ _, fun v hv => mem_product.2 ⟨mem_bx.2 ?_, mem_univ _⟩⟩
  exact ((mem_filter.1 he).2 v hv).2.trans h

open Classical in
/-- **The induction in the proof of `prop:clust`.** -/
theorem miss_le {P c₀ c₅ c₆ : ℝ} (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J) (hp : Function.Injective p)
    (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z) (A : Prop4 p K Q J G₀ L η C₁ c₂) (R : Crit G₀ J P c₀ c₅ c₆)
    {Δ : ℝ} (hΔ : 2 * (1 + 32 * c₆) * (1 + 16 * c₆) ≤ Δ) {ℓ : ℕ → ℕ} {T : ℕ} (S : Scales G₀ Δ L ℓ T) (hΔ1 : 1 < Δ)
    (h1 : 1 ≤ T → 2 ≤ ℓ 1) (gr : ∀ k, 1 ≤ k → k < T → ℓ k ^ (768 * 128 + 1) ≤ ℓ (k + 1))
    (big : ∀ k, 2 ≤ k → k < T → 47775744 * 66 * C₁ ^ 2 ≤ cInt c₆ * 2 * ℓ k)
    (err : ∀ k, 2 ≤ k → k < T → cThm C₁ c₂ P c₀ c₅ 2 4 * (1 / √(Real.log (ℓ k - 1 : ℕ)) + √η) ≤ cInt c₆ * (1 - cInt c₆) ^ k)
    {wt : Fin 2 → V → ℝ≥0} (hw : ∀ i y, wt i y ≠ 0 → L < nrm (p y))
    (H2 : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L →
      |(hh K Q univ (wt i) u).toReal / (hh K Q univ (wt i) v).toReal - 1| ≤ η) {x : Fin 2 → V} (hx : ∀ i, p (x i) = 0)
    (s : Finset ℕ) (hs : ∀ k ∈ s, Even k ∧ 2 ≤ k ∧ k < T) :
    (Puh K Q wt (Fin 2) x fun n => if ∀ k ∈ s, ¬ IK p (ℓ k) (ℓ (k + 1)) n then 1 else 0).toReal ≤ (1 - cInt c₆) ^ s.card := by
  have cp := cInt_pos R.hc₆
  have cl := cInt_le R.hc₆
  have g0 : G₀ 0 ≠ 0 := fun k => by have := R.C10; rw [k] at this; norm_num at this
  have x0 : ∀ i, nrm (p (x i)) = 0 := fun i => by rw [hx i, nrm_zero]
  have h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0 := fun i => pos_of_H2 A.η1 (by rw [x0]; omega) (H2 i)
  induction s using Finset.induction_on_max with
  | empty => simp [Puh_one h0]
  | insert a s ha ih =>
    have ih := ih fun k hk => hs k (mem_insert_of_mem hk)
    obtain ⟨ev, a2, aT⟩ := hs a (mem_insert_self _ _)
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have mono := fun {j k : ℕ} (h : j ≤ k) (h' : k ≤ T) => S.mono g0 hΔ1 h h'
    have l2 : 2 ≤ ℓ c := (h1 (by omega)).trans (mono (by omega) (by omega))
    have g1 := gr c (by omega) (by omega)
    have g2 := gr (c + 1) (by omega) aT
    have l3 : ℓ c ≤ ℓ (c + 1) := mono (by omega) (by omega)
    have L1 := S.le (c + 1) (by omega)
    have L2 := S.le (c + 1 + 1) (by omega)
    -- the event for the last scale
    have low := inter_lower hK hN hp hV A R.hc₆ R.C6 hΔ (ℓ := ℓ (c + 1)) (ℓ' := ℓ (c + 1 + 1)) (by omega) (big _ a2 aT)
      (by rw [← pow_mul]; exact (Nat.pow_le_pow_right (by omega) (by norm_num)).trans g2) (S.next _ aT).1 L2 hw H2 hx
    set I : Fam V (Fin 2) (Fin 2) b → Prop := IK p (ℓ (c + 1)) (ℓ (c + 1 + 1)) with hI
    have sumone : Puh K Q wt (Fin 2) x (fun n => if ¬ I n then 1 else 0) + Puh K Q wt (Fin 2) x (fun n => if I n then 1 else 0) = 1 := by
      rw [← EJ_fst, ← EJ_fst,
        ← EJ_add K Q wt x (fun _ n _ => if ¬ I n then 1 else 0) fun _ n _ => if I n then 1 else 0]
      refine Eq.trans ?_ (EJ_one (κ := Fin 2) h0)
      congr 1
      funext _ n _
      by_cases k : I n <;> simp [k]
    have F1 : ∀ n, (if ¬ I n then (1 : ℝ≥0∞) else 0) ≤ 1 := fun n => by split_ifs <;> simp
    have I1 : ∀ n, (if I n then (1 : ℝ≥0∞) else 0) ≤ 1 := fun n => by split_ifs <;> simp
    have E1 : ∀ n : Fam V (Fin 2) (Fin 2) b, (if ∀ k ∈ s, ¬ IK p (ℓ k) (ℓ (k + 1)) n then (1 : ℝ≥0∞) else 0) ≤ 1 := fun n => ite_one_le _
    have t1 := ((Puh_le (κ := Fin 2) h0 F1).trans_lt ENNReal.one_lt_top).ne
    have t2 := ((Puh_le (κ := Fin 2) h0 I1).trans_lt ENNReal.one_lt_top).ne
    have qF : (Puh K Q wt (Fin 2) x fun n => if ¬ I n then 1 else 0).toReal ≤ 1 - 2 * cInt c₆ := by
      have e := congrArg ENNReal.toReal sumone
      rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_one] at e
      have := (ENNReal.ofReal_le_iff_le_toReal t2).1 low
      linarith
    have mx := mixing_theorem (κ := Fin 2) hK hN hp hV A R.hP R.hc₀ R.hc₅ R.C5 (n := ℓ c) (N := ℓ (c + 1) - 1) l2
      (by rw [← pow_mul]; exact pow_gap l2 g1) (by omega) (wt := wt) (fun i y h => by have := hw i y h; omega) H2 (x := x)
      (fun i => by rw [x0]; omega) (E := fun n => if ∀ k ∈ s, ¬ IK p (ℓ k) (ℓ (k + 1)) n then 1 else 0) (F := fun n => if ¬ I n then 1 else 0)
      (fun n k h => by
        have : ∀ j ∈ s, (IK p (ℓ j) (ℓ (j + 1)) n ↔ IK p (ℓ j) (ℓ (j + 1)) k) := fun j hj => IK_loc _ _ fun c' e he =>
          h c' e (ring_within' (mono (by
            have := ha j hj
            obtain ⟨u, hu⟩ := ev
            obtain ⟨v, hv⟩ := (hs j (mem_insert_of_mem hj)).1
            omega) (by omega)) he)
        have : (∀ j ∈ s, ¬ IK p (ℓ j) (ℓ (j + 1)) n) ↔ ∀ j ∈ s, ¬ IK p (ℓ j) (ℓ (j + 1)) k :=
          forall₂_congr fun j hj => not_congr (this j hj)
        simp only [this])
      (fun n k h => by
        have : I n ↔ I k := IK_loc _ _ fun c' e he => h c' e (ring_within (by omega) he)
        simp only [this]) E1 F1
    have pr : (fun n => if ∀ k ∈ insert (c + 1) s, ¬ IK p (ℓ k) (ℓ (k + 1)) n then (1 : ℝ≥0∞) else 0)
        = fun n => (if ∀ k ∈ s, ¬ IK p (ℓ k) (ℓ (k + 1)) n then 1 else 0) * if ¬ I n then 1 else 0 := by
      funext n
      by_cases k1 : I n
      · rw [ite_eq_right fun k => k _ (mem_insert_self _ _) k1, ite_eq_right (not_not.2 k1), mul_zero]
      · rw [ite_eq_left k1, mul_one]
        have : (∀ k ∈ insert (c + 1) s, ¬ IK p (ℓ k) (ℓ (k + 1)) n) ↔ ∀ k ∈ s, ¬ IK p (ℓ k) (ℓ (k + 1)) n := by
          rw [forall_mem_insert]; exact ⟨fun h => h.2, fun h => ⟨k1, h⟩⟩
        simp only [this]
    rw [pr, card_insert_of_notMem fun k => (ha _ k).false]
    have e := err (c + 1) a2 aT
    have cs : s.card ≤ c + 1 := by
      have : s ⊆ range (c + 1) := fun k hk => mem_range.2 (ha k hk)
      simpa using card_le_card this
    have γ0 : 0 ≤ 1 - cInt c₆ := by linarith
    have mo : (1 - cInt c₆) ^ (c + 1) ≤ (1 - cInt c₆) ^ s.card := pow_le_pow_of_le_one γ0 (by linarith) cs
    have m1 := (abs_le.1 mx).2
    have cd : Fintype.card (Fin 2) = 2 := rfl
    have cd' : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := rfl
    rw [cd, cd'] at m1
    have m2 := mul_le_mul ih qF ENNReal.toReal_nonneg (by positivity)
    have m3 := mul_le_mul_of_nonneg_left mo cp.le
    rw [pow_succ]
    linarith

/-! ## The sites met by both clusters -/

open Classical in
/-- `𝒯'` misses the annulus from `ℓ` to `ℓ'`: no site there is met by the clusters of all sources. -/
def Miss (p : V → Z4) (x : Fin 2 → V) (a : Fin 2 → Fin b) (n : Fam V (Fin 2) (Fin 2) b) (ℓ ℓ' : ℕ) : Prop :=
  ¬ ∃ v : V, ℓ ≤ nrm (p v) ∧ nrm (p v) ≤ ℓ' ∧ ∀ i, ∃ j, con (pos univ (n (Sum.inl i) + n (Sum.inr i))) (x i, a i) (v, j)

lemma con_ring {ρ : V × Fin b → ℕ} {r s : ℕ} {m : Sym2 (V × Fin b) → ℕ} {u v : V × Fin b} (c : con (pos (ring ρ r s) m) u v)
    (hu : r ≤ ρ u ∧ ρ u ≤ s) : r ≤ ρ v ∧ ρ v ≤ s := by
  induction c with
  | refl => exact hu
  | tail _ e _ => exact (mem_filter.1 (mem_filter.1 e).1).2 _ (Sym2.mem_mk_right _ _)

lemma start_ring {ρ : V × Fin b → ℕ} {r s : ℕ} {m : Sym2 (V × Fin b) → ℕ} {u v : V × Fin b} (c : con (pos (ring ρ r s) m) u v)
    (hu : u ≠ v) : r ≤ ρ u ∧ ρ u ≤ s := by
  rcases Relation.ReflTransGen.cases_head c with h | ⟨_, e, _⟩
  · exact absurd h hu
  · exact (mem_filter.1 (mem_filter.1 e).1).2 _ (Sym2.mem_mk_left _ _)

/-- If `𝓘` occurs, then `𝒯'` meets the annulus. -/
lemma not_miss (hN : Near K Q (fun v w => nn (p v) (p w)) J) {x : Fin 2 → V} {a : Fin 2 → Fin b} {Y : Fin 2 → V × Fin b}
    {n : Fam V (Fin 2) (Fin 2) b} {ℓ ℓ' : ℕ} (hl : ℓ < ℓ') (hx : ∀ i, nrm (p (x i)) < ℓ) (hY : ∀ i, ℓ' < nrm (p (Y i).1))
    (hs : ∀ c, src inc (n c) = srcs (Fin 2) (sp x a) Y c) (h0 : ∀ c, w K (n c) ≠ 0) (h : IK p ℓ ℓ' n) : ¬ Miss p x a n ℓ ℓ' := by
  obtain ⟨h1, v, hv⟩ := h
  refine not_not.2 ⟨v, ?_⟩
  have key : ∀ i, (ℓ ≤ nrm (p v) ∧ nrm (p v) ≤ ℓ') ∧ ∃ j, con (pos univ (n (Sum.inl i) + n (Sum.inr i))) (x i, a i) (v, j) := fun i => by
    have st := stp_of hN (h0 (Sum.inl i)) (h0 (Sum.inr i))
    have cY : con (pos univ (n (Sum.inl i) + n (Sum.inr i))) (x i, a i) (Y i) := src_con (hs (Sum.inl i))
    obtain ⟨q, r, c1, c2⟩ := crs_of (ρ := rad p b) st hl.le (hx i) (hY i) cY
    obtain ⟨q', r', c3, j, c4⟩ := hv i
    have c5 := (h1 i).2 q r q' r' c1 c3
    have c6 := c5.trans c4
    have q0 : q' ≠ r' := fun k => by have := c3.1; have := c3.2.1; rw [k] at *; omega
    exact ⟨con_ring c4 (start_ring c3.2.2 q0), j, c2.trans (con_mono (fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩) c6)⟩
  exact ⟨(key 0).1.1, (key 0).1.2, fun i => (key i).2⟩

open Classical in
/-- `miss_le` for `𝒯'`. -/
theorem miss_le' {P c₀ c₅ c₆ : ℝ} (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J) (hp : Function.Injective p)
    (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z) (A : Prop4 p K Q J G₀ L η C₁ c₂) (R : Crit G₀ J P c₀ c₅ c₆)
    {Δ : ℝ} (hΔ : 2 * (1 + 32 * c₆) * (1 + 16 * c₆) ≤ Δ) {ℓ : ℕ → ℕ} {T : ℕ} (S : Scales G₀ Δ L ℓ T) (hΔ1 : 1 < Δ)
    (h1 : 1 ≤ T → 2 ≤ ℓ 1) (gr : ∀ k, 1 ≤ k → k < T → ℓ k ^ (768 * 128 + 1) ≤ ℓ (k + 1))
    (big : ∀ k, 2 ≤ k → k < T → 47775744 * 66 * C₁ ^ 2 ≤ cInt c₆ * 2 * ℓ k)
    (err : ∀ k, 2 ≤ k → k < T → cThm C₁ c₂ P c₀ c₅ 2 4 * (1 / √(Real.log (ℓ k - 1 : ℕ)) + √η) ≤ cInt c₆ * (1 - cInt c₆) ^ k)
    {wt : Fin 2 → V → ℝ≥0} (hw : ∀ i y, wt i y ≠ 0 → L < nrm (p y))
    (H2 : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L →
      |(hh K Q univ (wt i) u).toReal / (hh K Q univ (wt i) v).toReal - 1| ≤ η) {x : Fin 2 → V} (hx : ∀ i, p (x i) = 0)
    (s : Finset ℕ) (hs : ∀ k ∈ s, Even k ∧ 2 ≤ k ∧ k < T) :
    EJ K Q wt (κ := Fin 2) x (fun a n _ => if ∀ k ∈ s, Miss p x a n (ℓ k) (ℓ (k + 1)) then 1 else 0)
      ≤ ENNReal.ofReal ((1 - cInt c₆) ^ s.card) := by
  have g0 : G₀ 0 ≠ 0 := fun k => by have := R.C10; rw [k] at this; norm_num at this
  have x0 : ∀ i, nrm (p (x i)) = 0 := fun i => by rw [hx i, nrm_zero]
  have h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0 := fun i => pos_of_H2 A.η1 (by rw [x0]; omega) (H2 i)
  have m := miss_le hK hN hp hV A R hΔ S hΔ1 h1 gr big err hw H2 hx s hs
  have E1 : ∀ n : Fam V (Fin 2) (Fin 2) b, (if ∀ k ∈ s, ¬ IK p (ℓ k) (ℓ (k + 1)) n then (1 : ℝ≥0∞) else 0) ≤ 1 := fun n => ite_one_le _
  have t := ((Puh_le (κ := Fin 2) h0 E1).trans_lt ENNReal.one_lt_top).ne
  refine le_trans ?_ (ENNReal.le_ofReal_iff_toReal_le t (pow_nonneg (by linarith [cInt_le R.hc₆]) _) |>.2 m)
  rw [← EJ_fst]
  refine EJ_mono_w K Q wt x fun a Y n _ hY h2 h3 => ?_
  by_cases k : ∀ k ∈ s, Miss p x a n (ℓ k) (ℓ (k + 1))
  · rw [ite_eq_left k, ite_eq_left]
    intro j hj hI
    obtain ⟨_, j2, jT⟩ := hs j hj
    have l1 := h1 (by omega)
    have l2 := S.mono g0 hΔ1 (show 1 ≤ j by omega) jT.le
    have l3 := S.lt g0 hΔ1 jT
    have l4 := S.le (j + 1) jT
    exact not_miss hN l3 (fun i => by rw [x0]; omega) (fun i => by have := hw i _ (hY i); omega) h2 h3 hI (k j hj)
  · rw [ite_eq_right k]; exact zero_le

/-! ## The choice of `Δ` -/

/-- The error of the mixing theorem, summed over the scales, is small. -/
lemma err_arith {cT c X : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hX : 1 ≤ X) (hX' : 4 * cT ≤ c * X) {β : ℝ} (hβ : 4 * X ≤ β) {e : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (he0 : 0 ≤ e) (he : e ≤ 4 / β ^ j) : cT * e ≤ c * (1 - c) ^ (j + 1) := by
  have β0 : 0 < β := by linarith
  have h1 : (1 / 4 : ℝ) ^ j ≤ (1 - c) ^ (j + 1) := by
    calc (1 / 4 : ℝ) ^ j = (1 / 2) ^ (2 * j) := by rw [pow_mul]; norm_num
      _ ≤ (1 / 2) ^ (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hc.le)
  rcases le_total cT 0 with k | k
  · exact (mul_nonpos_of_nonpos_of_nonneg k he0).trans (by positivity)
  have h2 : 4 ^ j * X ≤ β ^ j := by
    calc 4 ^ j * X ≤ 4 ^ j * X ^ j := mul_le_mul_of_nonneg_left (le_self_pow₀ hX (by omega)) (by positivity)
      _ = (4 * X) ^ j := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hβ _
  calc cT * e ≤ cT * (4 / β ^ j) := mul_le_mul_of_nonneg_left he k
    _ = 4 * cT / β ^ j := by ring
    _ ≤ c * X / (4 ^ j * X) := div_le_div₀ (by positivity) hX' (by positivity) h2
    _ = _ := by rw [one_div, inv_pow]; field_simp

/-- **All constants of `prop:clust` depend only on those in (C1), (C2), (C5), (C6).**  It is enough that `η ≤ 1 / log L`. -/
theorem delta_ex {C₁ c₂ P c₀ c₅ c₆ : ℝ} (h6 : 0 ≤ c₆) :
    ∃ Δ : ℝ, 1 < Δ ∧ 2 * (1 + 32 * c₆) * (1 + 16 * c₆) ≤ Δ ∧
      ∀ {G₀ : Z4 → ℝ} {J η : ℝ} {L T : ℕ} {ℓ : ℕ → ℕ}, 0 < J → Crit G₀ J P c₀ c₅ c₆ →
        (∀ v, v ≠ 0 → 0 ≤ J * G₀ v ∧ J * G₀ v ≤ C₁) → η ≤ 1 / Real.log L → Scales G₀ Δ L ℓ T →
        (1 ≤ T → 3 ≤ ℓ 1) ∧ (∀ k, 1 ≤ k → k < T → ℓ k ^ (768 * 128 + 1) ≤ ℓ (k + 1)) ∧
        (∀ k, 2 ≤ k → k < T → 47775744 * 66 * C₁ ^ 2 ≤ cInt c₆ * 2 * ℓ k) ∧
        ∀ k, 2 ≤ k → k < T → cThm C₁ c₂ P c₀ c₅ 2 4 * (1 / √(Real.log (ℓ k - 1 : ℕ)) + √η) ≤ cInt c₆ * (1 - cInt c₆) ^ k := by
  have cp := cInt_pos h6
  have cl := cInt_le h6
  set c := cInt c₆
  set cT := cThm C₁ c₂ P c₀ c₅ 2 4
  set X : ℝ := max 1 (4 * cT / c) with hX
  have X1 : 1 ≤ X := le_max_left _ _
  have X2 : 4 * cT ≤ c * X := by
    have : 4 * cT / c ≤ X := le_max_right _ _
    rw [div_le_iff₀ cp] at this; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 768 * 128 + 1 := ⟨_, rfl⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨β, hβ⟩ := exists_nat_ge (4 * X + 47775744 * 66 * C₁ ^ 2 / (c * 2) + m)
  have t0 : 0 ≤ 47775744 * 66 * C₁ ^ 2 / (c * 2) := by positivity
  have β1 : 4 * X ≤ β := by linarith
  have β2 : 47775744 * 66 * C₁ ^ 2 / (c * 2) ≤ β := by linarith
  have β3 : 768 * 128 + 1 ≤ β := by
    have : (m : ℝ) ≤ β := by linarith
    rw [← hm]; exact_mod_cast this
  set α := β ^ 2 with hα
  have βα : β ≤ α := Nat.le_self_pow (by norm_num) β
  have n1 : 0 ≤ c₆ * (α : ℝ) := by positivity
  have n2 : 0 ≤ 625 * 64 * C₁ ^ 2 := by positivity
  have n3 : 0 ≤ 2 * (1 + 32 * c₆) * (1 + 16 * c₆) := by positivity
  refine ⟨2 + 2 * (1 + 32 * c₆) * (1 + 16 * c₆) + c₆ * α + 625 * 64 * C₁ ^ 2, by linarith, by linarith, ?_⟩
  intro G₀ J η L T ℓ hJ R C1 hη S
  have g0 : G₀ 0 ≠ 0 := fun k => by have := R.C10; rw [k] at this; norm_num at this
  have o := S.one hJ R.C10 C1 (by linarith)
  have mono := fun {j k : ℕ} (h : j ≤ k) (h' : k ≤ T) => S.mono g0 (by linarith) h h'
  have pw := fun (h : 1 ≤ T) k (h1 : 1 ≤ k) (h2 : k < T) => S.pow g0 h6 R.C6 α (by linarith) (by have := o h; omega) h1 h2
  have lg := fun (h : 1 ≤ T) k (h1 : k + 1 ≤ T) => S.log g0 h6 R.C6 α (by linarith) (by have := o h; omega) (k := k) h1
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  -- the square root of the logarithm of a scale
  have rt : ∀ y : ℝ, ∀ j : ℕ, (α : ℝ) ^ j / 4 ≤ y → 1 / √y ≤ 2 / (β : ℝ) ^ j := fun y j h => by
    have βp : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
    have : (β : ℝ) ^ j / 2 ≤ √y := by
      refine Real.le_sqrt_of_sq_le ?_
      refine le_trans (le_of_eq ?_) h
      rw [hα]; push_cast; rw [div_pow, ← pow_mul, ← pow_mul, mul_comm j 2]; norm_num
    refine (one_div_le_one_div_of_le (by positivity) this).trans_eq ?_
    rw [one_div_div]
  refine ⟨o, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · refine (Nat.pow_le_pow_right ?_ (β3.trans βα)).trans (pw (by omega) k h1 h2)
    have := o (by omega); have := mono h1 h2.le; omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have a1 := pw (by omega) j (by omega) (by omega)
    have a2 : 2 ≤ ℓ j := by have := o (by omega); have := mono (show 1 ≤ j by omega) (by omega); omega
    have a3 : β ≤ ℓ (j + 1) := by
      calc β ≤ α := βα
        _ ≤ 2 ^ α := Nat.lt_two_pow_self.le
        _ ≤ ℓ j ^ α := Nat.pow_le_pow_left a2 _
        _ ≤ _ := a1
    have a4 : (β : ℝ) ≤ ℓ (j + 1) := by exact_mod_cast a3
    have := β2.trans a4
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have a1 := lg (by omega) j (by omega)
    have a2 : 3 ≤ ℓ (j + 1) := (o (by omega)).trans (mono (show 1 ≤ j + 1 by omega) h2.le)
    have αp : (0 : ℝ) ≤ (α : ℝ) ^ j := by positivity
    have a3 : (α : ℝ) ^ j / 4 ≤ Real.log (ℓ (j + 1) - 1 : ℕ) := by
      have e : ℓ (j + 1) ≤ (ℓ (j + 1) - 1) ^ 2 := by
        obtain ⟨s, hs⟩ : ∃ s, ℓ (j + 1) = s + 3 := ⟨ℓ (j + 1) - 3, by omega⟩
        rw [hs, show s + 3 - 1 = s + 2 by omega]; nlinarith
      have e' : Real.log (ℓ (j + 1)) ≤ 2 * Real.log (ℓ (j + 1) - 1 : ℕ) := by
        have := Real.log_le_log (by exact_mod_cast (by omega : 0 < ℓ (j + 1))) (by exact_mod_cast e : (ℓ (j + 1) : ℝ) ≤ ((ℓ (j + 1) - 1 : ℕ) : ℝ) ^ 2)
        rw [Real.log_pow] at this; exact_mod_cast this
      nlinarith
    have a4 : (α : ℝ) ^ j / 4 ≤ Real.log L := by
      have : Real.log (ℓ (j + 1)) ≤ Real.log L := Real.log_le_log (by exact_mod_cast (by omega : 0 < ℓ (j + 1)))
        (by exact_mod_cast (by have := S.le (j + 1) h2.le; omega : ℓ (j + 1) ≤ L))
      nlinarith
    have a5 : √η ≤ 2 / (β : ℝ) ^ j := by
      refine le_trans ?_ (rt _ j a4)
      exact (Real.sqrt_le_sqrt hη).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
    refine err_arith cp cl X1 X2 β1 (by omega) (by positivity) ((add_le_add (rt _ j a3) a5).trans_eq (by ring))

/-! ## The number of annuli that are met -/

/-- The even `k` with `2 ≤ k < T`. -/
def evs (T : ℕ) : Finset ℕ := {k ∈ range T | Even k ∧ 2 ≤ k}

lemma evs_card (T : ℕ) : (T : ℝ) / 2 - 1 ≤ (evs T).card := by
  have h : (Icc 1 ((T - 1) / 2)).image (fun j => 2 * j) ⊆ evs T := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    have := mem_Icc.1 hj
    exact mem_filter.2 ⟨mem_range.2 (by omega), even_two_mul j, by omega⟩
  have h1 := card_le_card h
  rw [card_image_of_injective _ fun a b (h : 2 * a = 2 * b) => by omega, Nat.card_Icc] at h1
  have h2 : T ≤ 2 * (evs T).card + 2 := by omega
  have : (T : ℝ) ≤ 2 * (evs T).card + 2 := by exact_mod_cast h2
  linarith

/-- The constant `δ` of `prop:clust`, as a function of `c₀`. -/
noncomputable def dCl (c : ℝ) : ℝ := -Real.log (1 - c / 2) / (2 * Real.log (4 / c))

lemma dCl_pos {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) : 0 < dCl c := by
  have h1 : Real.log (1 - c / 2) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : 0 < Real.log (4 / c) := Real.log_pos (by rw [lt_div_iff₀ hc]; linarith)
  unfold dCl
  exact div_pos (by linarith) (by linarith)

/-- The sum over the sets of annuli is at most `2 · 2^{-δ T}`. -/
lemma dCl_le {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (T : ℕ) :
    (c / 2) ^ (-(dCl c * T)) * ((1 - c / 2) * (1 - c) + c / 2) ^ (evs T).card ≤ 2 * 2 ^ (-(dCl c * T)) := by
  set g := 1 - c / 2 with hg
  have g0 : 0 < g := by linarith
  have g1 : g ≤ 1 := by linarith
  have h1 : g * (1 - c) + c / 2 ≤ g := by nlinarith
  have h2 : (g * (1 - c) + c / 2) ^ (evs T).card ≤ g ^ ((T : ℝ) / 2) * 2 := by
    calc (g * (1 - c) + c / 2) ^ (evs T).card ≤ g ^ (evs T).card := pow_le_pow_left₀ (by nlinarith) h1 _
      _ = g ^ (((evs T).card : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ g ^ ((T : ℝ) / 2 - 1) := Real.rpow_le_rpow_of_exponent_ge g0 g1 (evs_card T)
      _ = g ^ ((T : ℝ) / 2) / g := by rw [Real.rpow_sub g0, Real.rpow_one]
      _ ≤ _ := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_le_comm₀ g0 (by norm_num)]; linarith
  have h3 : (c / 2) ^ (-(dCl c * T)) * g ^ ((T : ℝ) / 2) = 2 ^ (-(dCl c * T)) := by
    have l : 0 < Real.log (4 / c) := Real.log_pos (by rw [lt_div_iff₀ hc]; linarith)
    have e : dCl c * Real.log (4 / c) * 2 = -Real.log g := by unfold dCl; rw [← hg]; field_simp
    have e4 : Real.log (4 / c) = Real.log 2 - Real.log (c / 2) := by
      rw [← Real.log_div (by norm_num) (by positivity)]; congr 1; field_simp; norm_num
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos g0, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1
    rw [e4] at e
    linear_combination ((T : ℝ) / 2) * e
  calc _ ≤ (c / 2) ^ (-(dCl c * T)) * (g ^ ((T : ℝ) / 2) * 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (c / 2) ^ (-(dCl c * T)) * g ^ ((T : ℝ) / 2) * 2 := by ring
    _ = _ := by rw [h3]; ring

open Classical in
/-- From sets of annuli to the number of annuli, for any functional that is monotone, additive and homogeneous.  Only even `k` count. -/
lemma few_ev {Ω : Type*} (𝔼 : (Ω → ℝ≥0∞) → ℝ≥0∞) (mo : ∀ f g, (∀ ω, f ω ≤ g ω) → 𝔼 f ≤ 𝔼 g)
    (ad : ∀ (t : Finset (Finset ℕ)) (r : Finset ℕ → ℝ≥0∞) (f : Finset ℕ → Ω → ℝ≥0∞), 𝔼 (fun ω => ∑ s ∈ t, r s * f s ω) ≤ ∑ s ∈ t, r s * 𝔼 (f s))
    (miss : ℕ → Ω → Prop) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (T : ℕ) {κ : ℝ≥0∞}
    (h : ∀ s ⊆ evs T, 𝔼 (fun ω => if ∀ k ∈ s, miss k ω then 1 else 0) ≤ κ * ENNReal.ofReal ((1 - c) ^ s.card)) :
    𝔼 (fun ω => if (((evs T).filter fun k => ¬ miss k ω).card : ℝ) < dCl c * T then 1 else 0)
      ≤ κ * ENNReal.ofReal (2 * 2 ^ (-(dCl c * T))) := by
  set θ := c / 2 with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : 0 ≤ 1 - θ := by linarith
  set r : Finset ℕ → ℝ := fun s => θ ^ (-(dCl c * T)) * ((1 - θ) ^ s.card * θ ^ (evs T \ s).card) with hr
  have r0 : ∀ s, 0 ≤ r s := fun s => by positivity
  have pt : ∀ ω, (if (((evs T).filter fun k => ¬ miss k ω).card : ℝ) < dCl c * T then (1 : ℝ≥0∞) else 0)
      ≤ ∑ s ∈ (evs T).powerset, ENNReal.ofReal (r s) * if ∀ k ∈ s, miss k ω then 1 else 0 := fun ω => by
    split_ifs with k
    · have m := count_le (evs T) (fun k => ¬ miss k ω) θ0 (by linarith) (D := dCl c * T) (by convert k)
      have e : ∑ s ∈ (evs T).powerset, ENNReal.ofReal (r s) * (if ∀ k ∈ s, miss k ω then 1 else 0)
          = ENNReal.ofReal (∑ s ∈ (evs T).powerset, r s * if ∀ k ∈ s, miss k ω then 1 else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (r0 s) (by split_ifs <;> norm_num)]
        refine sum_congr rfl fun s _ => ?_
        rw [ENNReal.ofReal_mul (r0 s)]
        split_ifs <;> simp
      rw [e, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (m.trans_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [not_not, hr]; ring
    · exact zero_le
  refine (mo _ _ pt).trans ((ad _ _ _).trans ?_)
  calc ∑ s ∈ (evs T).powerset, ENNReal.ofReal (r s) * 𝔼 (fun ω => if ∀ k ∈ s, miss k ω then 1 else 0)
      ≤ ∑ s ∈ (evs T).powerset, κ * ENNReal.ofReal (r s * (1 - c) ^ s.card) := sum_le_sum fun s hs => by
        rw [ENNReal.ofReal_mul (r0 s)]
        refine (mul_le_mul_right (h s (mem_powerset.1 hs)) _).trans_eq (by ring)
    _ = κ * ENNReal.ofReal (∑ s ∈ (evs T).powerset, r s * (1 - c) ^ s.card) := by
        rw [← mul_sum, ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (r0 s) (pow_nonneg (by linarith) _)]
    _ ≤ _ := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (dCl_le hc hc' T))) _
        rw [← count_sum, mul_sum]
        exact sum_congr rfl fun s _ => by simp only [hr]; ring

open Classical in
/-- The same with all `k`. -/
lemma few_le {Ω : Type*} (𝔼 : (Ω → ℝ≥0∞) → ℝ≥0∞) (mo : ∀ f g, (∀ ω, f ω ≤ g ω) → 𝔼 f ≤ 𝔼 g)
    (ad : ∀ (t : Finset (Finset ℕ)) (r : Finset ℕ → ℝ≥0∞) (f : Finset ℕ → Ω → ℝ≥0∞), 𝔼 (fun ω => ∑ s ∈ t, r s * f s ω) ≤ ∑ s ∈ t, r s * 𝔼 (f s))
    (miss : ℕ → Ω → Prop) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (T : ℕ) {κ : ℝ≥0∞}
    (h : ∀ s ⊆ evs T, 𝔼 (fun ω => if ∀ k ∈ s, miss k ω then 1 else 0) ≤ κ * ENNReal.ofReal ((1 - c) ^ s.card)) :
    𝔼 (fun ω => if (((Ico 1 T).filter fun k => ¬ miss k ω).card : ℝ) < dCl c * T then 1 else 0)
      ≤ κ * ENNReal.ofReal (2 * 2 ^ (-(dCl c * T))) := by
  refine (mo _ _ fun ω => ?_).trans (few_ev 𝔼 mo ad miss hc hc' T h)
  by_cases k : (((Ico 1 T).filter fun k => ¬ miss k ω).card : ℝ) < dCl c * T
  · have sub : (evs T).filter (fun k => ¬ miss k ω) ⊆ (Ico 1 T).filter fun k => ¬ miss k ω := fun j hj => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      obtain ⟨h3, _, h4⟩ := mem_filter.1 h1
      exact mem_filter.2 ⟨mem_Ico.2 ⟨by omega, mem_range.1 h3⟩, h2⟩
    rw [ite_eq_left k, ite_eq_left (lt_of_le_of_lt (by exact_mod_cast card_le_card sub) k)]
  · rw [ite_eq_right k]; exact zero_le

open Classical in
/-- **`prop:clust`.**  The constants `Δ`, `δ` depend only on those in (C1), (C2), (C5), (C6).  With probability at least
`1 - 2 · 2^{-δ T}` the clusters of the two sources have common sites in at least `δ T` of the annuli `ℓ_k ≤ |v| ≤ ℓ_{k+1}`. -/
theorem clustering {C₁ c₂ P c₀ c₅ c₆ : ℝ} (h6 : 0 ≤ c₆) : ∃ Δ δ : ℝ, 1 < Δ ∧ 0 < δ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ}
      {η : ℝ} (_ : Exch K) (_ : Near K Q (fun v w => nn (p v) (p w)) J) (_ : Function.Injective p)
      (_ : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z) (_ : Prop4 p K Q J G₀ L η C₁ c₂) (_ : Crit G₀ J P c₀ c₅ c₆)
      (_ : η ≤ 1 / Real.log L) {ℓ : ℕ → ℕ} {T : ℕ} (_ : Scales G₀ Δ L ℓ T) {wt : Fin 2 → V → ℝ≥0}
      (_ : ∀ i y, wt i y ≠ 0 → L < nrm (p y))
      (_ : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L →
        |(hh K Q univ (wt i) u).toReal / (hh K Q univ (wt i) v).toReal - 1| ≤ η) {x : Fin 2 → V} (_ : ∀ i, p (x i) = 0),
      EJ K Q wt (κ := Fin 2) x (fun a n _ =>
          if (((Ico 1 T).filter fun k => ¬ Miss p x a n (ℓ k) (ℓ (k + 1))).card : ℝ) < δ * T then 1 else 0)
        ≤ ENNReal.ofReal (2 * 2 ^ (-(δ * T))) := by
  obtain ⟨Δ, d1, d2, d3⟩ := delta_ex (C₁ := C₁) (c₂ := c₂) (P := P) (c₀ := c₀) (c₅ := c₅) h6
  refine ⟨Δ, dCl (cInt c₆), d1, dCl_pos (cInt_pos h6) (cInt_le h6), ?_⟩
  intro V _ _ b K Q J p G₀ L η hK hN hp hV A R hη ℓ T S wt hw H2 x hx
  have hJ : (0 : ℝ) < J := by exact_mod_cast A.J0
  obtain ⟨e1, e2, e3, e4⟩ := d3 hJ R (fun v hv => by
    have n1 : (1 : ℝ) ≤ nrm v := by exact_mod_cast nrm_pos hv
    refine ⟨(div_nonneg A.c0.le (by positivity)).trans (A.C2 v hv), (A.C1 v hv).trans (div_le_self A.C0 (one_le_pow₀ n1))⟩) hη S
  have := few_le (Ω := (Fin 2 → Fin b) × Fam V (Fin 2) (Fin 2) b) (fun f => EJ K Q wt (κ := Fin 2) x fun a n _ => f (a, n))
    (fun f g h => EJ_mono K Q wt x fun a n _ => h (a, n))
    (fun t r f => le_of_eq (by
      rw [EJ_sum K Q wt t x fun s a n _ => r s * f s (a, n)]
      exact sum_congr rfl fun s _ => EJ_mulc K Q wt x (r s) fun a n _ => f s (a, n)))
    (fun k ω => Miss p x ω.1 ω.2 (ℓ k) (ℓ (k + 1))) (cInt_pos h6) (cInt_le h6) T (κ := 1) fun s hs => by
      rw [one_mul]
      exact miss_le' hK hN hp hV A R d2 S d1 (fun h => by have := e1 h; omega) e2 e3 e4 hw H2 hx s fun k hk => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 (hs hk)
        exact ⟨h2, h3, mem_range.1 h1⟩
  rwa [one_mul] at this

end DSTriviality.Current
