import Mathlib
/-!
# Sums over pairings

* `nw_pairs I`: the partitions of `I` into pairs; `nw_W G I = ∑_{P} ∏_{e ∈ P} G e`.
* `nw_W_insert`: `W(I ∪ {x}) = ∑_{i ∈ I} G(x,i) W(I \ i)`.
* `nw_Sub`: functions of finite sets that satisfy this recursion with `≤`. They are at most `W` (`nw_Sub.le_W`), and they are closed under
  `F * H (I) = ∑_{J ⊆ I} F(J) H(I \ J)`, where the kernels are added (`nw_Sub.conv`).
* `nw_W_const`: for a constant kernel, `(n-1)!! c^(n/2)`.
-/
open Finset
open scoped Nat
namespace Rg

variable {ι : Type*} [DecidableEq ι]

/-- The partitions of `I` into pairs. -/
def nw_pairs (I : Finset ι) : Finset (Finset (Sym2 ι)) :=
  I.sym2.powerset.filter fun P => (∀ e ∈ P, ¬ e.IsDiag) ∧ ∀ i ∈ I, (P.filter fun e => i ∈ e).card = 1

/-- The sum over all pairings of the product of `G` over the pairs. -/
def nw_W (G : Sym2 ι → ℝ) (I : Finset ι) : ℝ := ∑ P ∈ nw_pairs I, ∏ e ∈ P, G e

lemma nw_mem {I : Finset ι} {P : Finset (Sym2 ι)} :
    P ∈ nw_pairs I ↔ (∀ e ∈ P, ∀ j ∈ e, j ∈ I) ∧ (∀ e ∈ P, ¬ e.IsDiag) ∧ ∀ i ∈ I, ∃ e ∈ P, i ∈ e ∧ ∀ e' ∈ P, i ∈ e' → e' = e := by
  unfold nw_pairs
  rw [mem_filter, mem_powerset]
  refine and_congr ⟨fun h e he j hj => mem_sym2_iff.1 (h he) j hj, fun h e he => mem_sym2_iff.2 (h e he)⟩ (and_congr Iff.rfl (forall₂_congr fun i _ => ?_))
  rw [card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    have h1 : e ∈ P.filter fun e => i ∈ e := by rw [he]; exact mem_singleton_self e
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    exact ⟨e, h1, h2, fun e' h3 h4 => mem_singleton.1 (he ▸ mem_filter.2 ⟨h3, h4⟩)⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨e, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨h1, h2⟩, fun e' h => h3 e' (mem_filter.1 h).1 (mem_filter.1 h).2⟩⟩

lemma nw_pairs_empty : nw_pairs (∅ : Finset ι) = {∅} := by
  ext P
  rw [nw_mem, mem_singleton]
  constructor
  · rintro ⟨h, -, -⟩
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e using Sym2.ind with
    | _ a b => exact absurd (h _ he a (Sym2.mem_mk_left a b)) (notMem_empty a)
  · rintro rfl; simp

lemma nw_W_empty (G : Sym2 ι → ℝ) : nw_W G ∅ = 1 := by simp [nw_W, nw_pairs_empty]

/-- A pairing of `I ∪ {x}` is a partner `i` of `x` and a pairing of the rest. -/
theorem nw_W_insert (G : Sym2 ι → ℝ) {x : ι} {I : Finset ι} (hx : x ∉ I) : nw_W G (insert x I) = ∑ i ∈ I, G s(x, i) * nw_W G (I.erase i) := by
  unfold nw_W
  simp only [mul_sum]
  rw [sum_sigma']
  have nx : ∀ {i : ι} {P : Finset (Sym2 ι)}, P ∈ nw_pairs (I.erase i) → ∀ e ∈ P, x ∉ e ∧ i ∉ e := fun hP e he =>
    ⟨fun h => hx (mem_of_mem_erase ((nw_mem.1 hP).1 e he _ h)), fun h => (mem_erase.1 ((nw_mem.1 hP).1 e he _ h)).1 rfl⟩
  symm
  refine sum_bij (fun q _ => insert s(x, q.1) q.2) (fun q hq => ?_) (fun q hq r hr h => ?_) (fun P hP => ?_) (fun q hq => ?_)
  · obtain ⟨i, P⟩ := q
    obtain ⟨hi, hP⟩ := mem_sigma.1 hq
    dsimp only at hi hP ⊢
    have ne : x ≠ i := fun h => hx (h ▸ hi)
    obtain ⟨a1, a2, a3⟩ := nw_mem.1 hP
    refine nw_mem.2 ⟨fun e he j hj => ?_, fun e he => ?_, fun j hj => ?_⟩
    · rcases mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hj with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hi
      · exact mem_insert_of_mem (mem_of_mem_erase (a1 e he j hj))
    · rcases mem_insert.1 he with rfl | he
      · simpa using ne
      · exact a2 e he
    · by_cases k : j ∈ s(x, i)
      · refine ⟨s(x, i), mem_insert_self _ _, k, fun e' he' hj' => ?_⟩
        rcases mem_insert.1 he' with h | h4
        · exact h
        · rcases Sym2.mem_iff.1 k with rfl | rfl
          · exact absurd hj' (nx hP e' h4).1
          · exact absurd hj' (nx hP e' h4).2
      · have k' := not_or.1 (mt Sym2.mem_iff.2 k)
        obtain ⟨e, b1, b2, b3⟩ := a3 j (mem_erase.2 ⟨k'.2, (mem_insert.1 hj).resolve_left k'.1⟩)
        refine ⟨e, mem_insert_of_mem b1, b2, fun e' he' hj' => ?_⟩
        rcases mem_insert.1 he' with rfl | he'
        · exact absurd hj' k
        · exact b3 e' he' hj'
  · obtain ⟨i, P⟩ := q
    obtain ⟨j, Q⟩ := r
    obtain ⟨hi, hP⟩ := mem_sigma.1 hq
    obtain ⟨hj, hQ⟩ := mem_sigma.1 hr
    dsimp only at hi hP hj hQ h
    have e : s(x, i) = s(x, j) := by
      have := h ▸ mem_insert_self s(x, i) P
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd (Sym2.mem_mk_left x i) (nx hQ _ h).1
    obtain rfl : i = j := Sym2.congr_right.1 e
    have n1 : s(x, i) ∉ P := fun h => (nx hP _ h).1 (Sym2.mem_mk_left x i)
    have n2 : s(x, i) ∉ Q := fun h => (nx hQ _ h).1 (Sym2.mem_mk_left x i)
    have : P = Q := by rw [← erase_insert n1, h, erase_insert n2]
    rw [this]
  · obtain ⟨a1, a2, a3⟩ := nw_mem.1 hP
    obtain ⟨e, b1, b2, b3⟩ := a3 x (mem_insert_self _ _)
    obtain ⟨i, rfl⟩ := Sym2.mem_iff_exists.1 b2
    have ne : i ≠ x := fun h => a2 _ b1 (by simp [h])
    have hi : i ∈ I := (mem_insert.1 (a1 _ b1 i (Sym2.mem_mk_right x i))).resolve_left ne
    obtain ⟨e₁, c1, c2, c3⟩ := a3 i (mem_insert_of_mem hi)
    have ce := c3 _ b1 (Sym2.mem_mk_right x i)
    refine ⟨⟨i, P.erase s(x, i)⟩, mem_sigma.2 ⟨hi, nw_mem.2 ⟨fun e he j hj => ?_, fun e he => a2 e (mem_of_mem_erase he), fun j hj => ?_⟩⟩, insert_erase b1⟩
    · obtain ⟨d1, d2⟩ := mem_erase.1 he
      refine mem_erase.2 ⟨fun h => d1 ?_, (mem_insert.1 (a1 e d2 j hj)).resolve_left fun h => d1 ?_⟩
      · rw [c3 e d2 (by have h : j = i := h; exact h ▸ hj), ce]
      · exact b3 e d2 (by rw [← h]; exact hj)
    · obtain ⟨d1, d2⟩ := mem_erase.1 hj
      obtain ⟨e, f1, f2, f3⟩ := a3 j (mem_insert_of_mem d2)
      refine ⟨e, mem_erase.2 ⟨fun h => ?_, f1⟩, f2, fun e' he' => f3 e' (mem_of_mem_erase he')⟩
      rw [h] at f2
      rcases Sym2.mem_iff.1 f2 with rfl | rfl
      · exact hx d2
      · exact d1 rfl
  · obtain ⟨i, P⟩ := q
    obtain ⟨-, hP⟩ := mem_sigma.1 hq
    exact (prod_insert fun h => (nx hP _ h).1 (Sym2.mem_mk_left x i)).symm

lemma nw_W_nonneg {G : Sym2 ι → ℝ} (h : ∀ e, 0 ≤ G e) (I : Finset ι) : 0 ≤ nw_W G I := sum_nonneg fun _ _ => prod_nonneg fun e _ => h e

lemma nw_W_mono {G G' : Sym2 ι → ℝ} (h : ∀ e, 0 ≤ G e) (h' : ∀ e, G e ≤ G' e) (I : Finset ι) : nw_W G I ≤ nw_W G' I :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun e _ => h e) fun e _ => h' e

/-- Only pairs of different elements of `I` matter. -/
lemma nw_W_congr {G G' : Sym2 ι → ℝ} {I : Finset ι} (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → G s(i, j) = G' s(i, j)) : nw_W G I = nw_W G' I := by
  refine sum_congr rfl fun P hP => prod_congr rfl fun e he => ?_
  obtain ⟨a1, a2, -⟩ := nw_mem.1 hP
  have a1 := a1 e he
  have a2 := a2 e he
  induction e using Sym2.ind with
  | _ a b => exact h a (a1 a (Sym2.mem_mk_left a b)) b (a1 b (Sym2.mem_mk_right a b)) (by simpa using a2)

/-! ### Functions that satisfy the recursion with an inequality -/

structure nw_Sub (G : Sym2 ι → ℝ) (F : Finset ι → ℝ) : Prop where
  ker : ∀ e, 0 ≤ G e
  nonneg : ∀ I, 0 ≤ F I
  empty : F ∅ ≤ 1
  step : ∀ x I, x ∉ I → F (insert x I) ≤ ∑ i ∈ I, G s(x, i) * F (I.erase i)

theorem nw_Sub.le_W {G : Sym2 ι → ℝ} {F : Finset ι → ℝ} (h : nw_Sub G F) (I : Finset ι) : F I ≤ nw_W G I := by
  induction k : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [nw_W_empty]; exact h.empty
    · rw [← insert_erase hx, nw_W_insert G (notMem_erase x I)]
      refine (h.step x _ (notMem_erase x I)).trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ ?_ _ rfl) (h.ker _))
      have c1 := card_erase_of_mem hi
      have c2 := card_erase_of_mem hx
      have c3 := card_pos.2 ⟨x, hx⟩
      omega

lemma nw_Sub.of_W {G : Sym2 ι → ℝ} (h : ∀ e, 0 ≤ G e) : nw_Sub G (nw_W G) := ⟨h, nw_W_nonneg h, (nw_W_empty G).le, fun _ _ hx => (nw_W_insert G hx).le⟩

/-- **Convolution adds the kernels.** -/
theorem nw_Sub.conv {G G' : Sym2 ι → ℝ} {F H : Finset ι → ℝ} (hF : nw_Sub G F) (hH : nw_Sub G' H) :
    nw_Sub (fun e => G e + G' e) fun I => ∑ J ∈ I.powerset, F J * H (I \ J) where
  ker e := add_nonneg (hF.ker e) (hH.ker e)
  nonneg I := sum_nonneg fun J _ => mul_nonneg (hF.nonneg _) (hH.nonneg _)
  empty := by
    simp only [powerset_empty, sum_singleton, sdiff_self, bot_eq_empty]
    exact (mul_le_mul hF.empty hH.empty (hH.nonneg _) zero_le_one).trans_eq (one_mul 1)
  step x I hx := by
    rw [sum_powerset_insert hx]
    simp only [add_mul, sum_add_distrib]
    rw [add_comm]
    refine add_le_add ?_ ?_
    · -- `x` in the first set
      have e1 : ∀ J ∈ I.powerset, F (insert x J) * H (insert x I \ insert x J) ≤ ∑ i ∈ J, G s(x, i) * (F (J.erase i) * H (I \ J)) := fun J hJ => by
        have hJ := mem_powerset.1 hJ
        have : insert x I \ insert x J = I \ J := by
          ext j; simp only [mem_sdiff, mem_insert, not_or]
          exact ⟨fun h => ⟨h.1.resolve_left h.2.1, h.2.2⟩, fun h => ⟨Or.inr h.1, fun k => hx (k ▸ h.1), h.2⟩⟩
        rw [this]
        refine (mul_le_mul_of_nonneg_right (hF.step x J fun h => hx (hJ h)) (hH.nonneg _)).trans_eq ?_
        rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      refine (sum_le_sum e1).trans_eq ?_
      rw [sum_comm' (t' := I) (s' := fun i => I.powerset.filter fun J => i ∈ J) fun J i => by
        simp only [mem_powerset, mem_filter]; exact ⟨fun h => ⟨h, h.1 h.2⟩, fun h => h.1⟩]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine sum_bij' (fun J _ => J.erase i) (fun J _ => insert i J) (fun J hJ => ?_) (fun J hJ => ?_) (fun J hJ => ?_) (fun J hJ => ?_) fun J hJ => ?_
      · exact mem_powerset.2 (erase_subset_erase i (mem_powerset.1 (mem_filter.1 hJ).1))
      · exact mem_filter.2 ⟨mem_powerset.2 (insert_subset hi ((mem_powerset.1 hJ).trans (erase_subset _ _))), mem_insert_self _ _⟩
      · exact insert_erase (mem_filter.1 hJ).2
      · exact erase_insert fun h => (mem_erase.1 (mem_powerset.1 hJ h)).1 rfl
      · have hj := (mem_filter.1 hJ).2
        have : I \ J = I.erase i \ J.erase i := by
          ext j; simp only [mem_sdiff, mem_erase, not_and]
          exact ⟨fun h => ⟨⟨fun k => h.2 (k ▸ hj), h.1⟩, fun _ => h.2⟩, fun h => ⟨h.1.2, h.2 h.1.1⟩⟩
        rw [this]
    · have e1 : ∀ J ∈ I.powerset, F J * H (insert x I \ J) ≤ ∑ i ∈ I \ J, G' s(x, i) * (F J * H ((I.erase i) \ J)) := fun J hJ => by
        have hJ := mem_powerset.1 hJ
        rw [insert_sdiff_of_notMem _ fun h => hx (hJ h)]
        refine (mul_le_mul_of_nonneg_left (hH.step x (I \ J) fun h => hx (mem_sdiff.1 h).1) (hF.nonneg _)).trans_eq ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [erase_sdiff_comm]; ring
      refine (sum_le_sum e1).trans_eq ?_
      rw [sum_comm' (t' := I) (s' := fun i => (I.erase i).powerset) fun J i => by
        simp only [mem_powerset, mem_sdiff, subset_erase]; tauto]
      exact sum_congr rfl fun i _ => by rw [mul_sum]

/-! ### Constant kernels -/

/-- The number of pairings is `(n-1)!!`. -/
theorem nw_W_const (c : ℝ) (I : Finset ι) : nw_W (fun _ => c) I = if Even I.card then ((I.card - 1)‼ : ℝ) * c ^ (I.card / 2) else 0 := by
  induction k : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [card_empty] at k; subst k; simp [nw_W_empty]
    · have c3 := card_pos.2 ⟨x, hx⟩
      have c2 := card_erase_of_mem hx
      have r : ∀ i ∈ I.erase x, c * nw_W (fun _ => c) ((I.erase x).erase i) = c * if Even (n - 2) then ((n - 2 - 1)‼ : ℝ) * c ^ ((n - 2) / 2) else 0 := fun i hi => by
        have c1 := card_erase_of_mem hi
        have c0 := card_pos.2 ⟨i, hi⟩
        rw [ih (n - 2) (by omega) _ (by omega)]
      rw [← insert_erase hx, nw_W_insert _ (notMem_erase x I), sum_congr rfl r, sum_const, nsmul_eq_mul, c2, k]
      rcases Nat.lt_or_ge n 2 with h | h
      · obtain rfl : n = 1 := by omega
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have ev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
        simp only [ev, Nat.add_sub_cancel]
        split_ifs with hm
        · rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ, show m + 2 - 1 = m + 1 by omega]
          rcases m with _ | m
          · simp
          · rw [Nat.doubleFactorial_add_two, show m + 1 - 1 = m by omega]; push_cast; ring
        · simp

end Rg
