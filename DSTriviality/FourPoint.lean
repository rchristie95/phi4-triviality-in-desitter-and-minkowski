import DSTriviality.Clust

/-!
# The four-point function through random currents

* `u4_eq`: `⟨XY⟩⟨ZT⟩ + ⟨XZ⟩⟨YT⟩ + ⟨XT⟩⟨YZ⟩ - ⟨XYZT⟩ = 2 ⟨XY⟩⟨ZT⟩ P^{XY,ZT}[X ↔ Z]`.
* `four_le`: the last probability is at most `P^{XY,ZT,∅,∅}[C_{n₁+n₃}(X) ∩ C_{n₂+n₄}(Z) ≠ ∅]`.
* `drop_sources`: the source pair of the second current can be removed on the event that the cluster of a set avoids it.

The first two are (3.11) and (A.4) of Aizenman and Duminil-Copin, the third is their Lemma A.1.  All are proved here.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ## The cluster of a set -/

open Classical in
/-- The sites connected to `W`. -/
noncomputable def cls (W : Finset S) (m : Sym2 S → ℕ) : Finset S := {x | ∃ v ∈ W, con (pos univ m) v x}

lemma mem_cls {W : Finset S} {x : S} {m : Sym2 S → ℕ} : x ∈ cls W m ↔ ∃ v ∈ W, con (pos univ m) v x := by simp [cls]

lemma sub_cls (W : Finset S) (m : Sym2 S → ℕ) : W ⊆ cls W m := fun v hv => mem_cls.2 ⟨v, hv, Relation.ReflTransGen.refl⟩

lemma cls_closed {W : Finset S} {a b : S} {m : Sym2 S → ℕ} (h : m s(a, b) ≠ 0) (ha : a ∈ cls W m) : b ∈ cls W m := by
  obtain ⟨v, hv, c⟩ := mem_cls.1 ha
  exact mem_cls.2 ⟨v, hv, c.tail (mem_filter.2 ⟨mem_univ _, h⟩)⟩

lemma cls_loc {W T : Finset S} {m k : Sym2 S → ℕ} (h : ∀ e ∈ touch T, m e = k e) (hm : cls W m = T) : cls W k = T := by
  have hW : W ⊆ T := hm ▸ sub_cls W m
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, c⟩ := mem_cls.1 hx
    clear hx
    induction c with
    | refl => exact hW hv
    | @tail b c hb hc ih =>
      have t : s(b, c) ∈ touch T := mem_touch.2 ⟨b, ih, Sym2.mem_mk_left _ _⟩
      have := (mem_filter.1 hc).2
      rw [← h _ t] at this
      rw [← hm] at ih ⊢
      exact cls_closed this ih
  · intro hx
    rw [← hm] at hx
    obtain ⟨v, hv, c⟩ := mem_cls.1 hx
    clear hx
    induction c with
    | refl => exact sub_cls W k hv
    | @tail b c hb hc ih =>
      have hbT : b ∈ T := hm ▸ mem_cls.2 ⟨v, hv, hb⟩
      have t : s(b, c) ∈ touch T := mem_touch.2 ⟨b, hbT, Sym2.mem_mk_left _ _⟩
      have := (mem_filter.1 hc).2
      rw [h _ t] at this
      exact cls_closed this ih

lemma srcs_res {W T : Finset S} {n m : Sym2 S → ℕ} (hn : ∀ e, n e ≤ m e) (hm : cls W m = T) (x : S) :
    src inc (res (touch T) n) x = if x ∈ T then src inc n x else 0 := by
  rw [src_apply, src_apply]
  split_ifs with hx
  · refine sum_congr rfl fun e _ => ?_
    unfold res
    split_ifs with he
    · rfl
    · rw [inc_off fun k => he (mem_touch.2 ⟨x, hx, k⟩), smul_zero, smul_zero]
  · refine sum_eq_zero fun e _ => ?_
    unfold res
    split_ifs with he
    · by_cases h0 : n e = 0
      · rw [h0, zero_smul]
      · rw [inc_off fun k => hx ?_, smul_zero]
        obtain ⟨v, hv, hve⟩ := mem_touch.1 he
        have hme : m e ≠ 0 := fun k => h0 (Nat.le_zero.1 (k ▸ hn e))
        by_cases hvx : v = x
        · exact hvx ▸ hv
        · rw [(Sym2.mem_and_mem_iff hvx).1 ⟨hve, k⟩] at hme
          rw [← hm] at hv ⊢
          exact cls_closed hme hv
    · rw [zero_smul]

lemma srcs_cl {W T : Finset S} {n m : Sym2 S → ℕ} (hn : ∀ e, n e ≤ m e) (hm : cls W m = T) : ∑ x ∈ T, src inc n x = 0 := by
  have h := src_even (res (touch T) n)
  simp only [srcs_res hn hm] at h
  rwa [sum_ite_mem, univ_inter] at h

lemma cl_eq_cls (V : S) (m : Sym2 S → ℕ) : cl V m = cls {V} m := by ext x; simp [mem_cl, mem_cls]

variable (K : Sym2 S → ℝ≥0)

open Classical in
/-- Pairs of currents for which the cluster of `W` is `T`. -/
noncomputable def LS (W T : Finset S) (A B : S → ZMod 2) : ℝ≥0∞ := pr inc K A B fun n n' => if cls W (n + n') = T then 1 else 0

lemma LS_comm (W T : Finset S) (A B : S → ZMod 2) : LS K W T A B = LS K W T B A := by
  unfold LS
  rw [pr_comm]
  simp only [add_comm]

lemma LS_move (W : Finset S) {T : Finset S} {A : S → ZMod 2} (hA : Good T A) (B : S → ZMod 2) :
    LS K W T A B * Z inc K (touch T) 0 = LS K W T 0 B * Z inc K (touch T) A := by
  classical
  rcases hA with hA | hA
  · unfold LS
    rw [pr_fst, pr_fst, ZS_mul, ZS_mul]
    congr 1
    ext n'
    have key : ∀ {C : S → ZMod 2}, (∀ x ∈ T, C x = 0) → ∀ n, (if cls W (n + n') = T then (1:ℝ≥0∞) else 0) ≠ 0 →
        src inc n = C → src inc (res (touch T) n) = 0 := fun {C} hC n h1 h2 => by
      have h3 : cls W (n + n') = T := by by_contra k; exact h1 (ite_eq_right k)
      ext x
      rw [srcs_res (fun e => Nat.le_add_right _ _) h3, h2]
      split_ifs with hx
      · exact hC x hx
      · rfl
    refine ZS_swap K (touch T) (fun n k h => ?_) (key hA) (key fun _ _ => rfl)
    have h' : ∀ e ∈ touch T, (n + n') e = (k + n') e := fun e he => by simp only [Pi.add_apply, h e he]
    have : cls W (n + n') = T ↔ cls W (k + n') = T := ⟨cls_loc h', cls_loc fun e he => (h' e he).symm⟩
    simp only [this]
  · have z1 : LS K W T A B = 0 := by
      refine tsum_eq_zero_iff.2 fun p => ?_
      by_cases h1 : src inc p.1 = A
      · have : cls W (p.1 + p.2) ≠ T := fun k => hA (h1 ▸ srcs_cl (fun e => Nat.le_add_right _ _) k)
        simp [this]
      · simp [h1]
    have z2 : Z inc K (touch T) A = 0 := by
      obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_sum_ne_zero hA
      refine tsum_eq_zero_iff.2 fun n => ite_eq_right fun ⟨h0, hs⟩ => hx' ?_
      rw [← hs, src_apply]
      refine sum_eq_zero fun e _ => ?_
      by_cases he : x ∈ e
      · rw [h0 e (mem_touch.2 ⟨x, hx, he⟩), zero_smul]
      · rw [inc_off he, smul_zero]
    rw [z1, z2, zero_mul, mul_zero]

/-- Given the cluster, the sources `A` of the first current sit on the rest of the graph. -/
lemma LS_fst (W : Finset S) {T : Finset S} {A : S → ZMod 2} (hA : Good T A) (B : S → ZMod 2) :
    LS K W T A B = LS K W T 0 B * cT K T A := by
  rw [cT, ← mul_div_assoc, ← LS_move K W hA B, mul_div_assoc, ENNReal.div_self (Z_pos inc K (touch T)) (Z_ne_top inc K (touch T) 0), mul_one]

lemma LS_snd (W : Finset S) {T : Finset S} {B : S → ZMod 2} (hB : Good T B) (A : S → ZMod 2) :
    LS K W T A B = LS K W T A 0 * cT K T B := by
  rw [LS_comm, LS_fst K W hB, LS_comm]

/-! ## Smaller graphs have smaller correlations -/

/-- The couplings off `R`. -/
def Kof (R : Finset (Sym2 S)) : Sym2 S → ℝ≥0 := fun e => if e ∈ R then 0 else K e

lemma Z_Kof {R R' : Finset (Sym2 S)} (h : R ⊆ R') (A : S → ZMod 2) : Z inc (Kof K R) R' A = Z inc K R' A := by
  refine tsum_congr fun n => ?_
  split_ifs with k
  · unfold w
    congr 1
    refine prod_congr rfl fun e _ => ?_
    unfold Kof
    split_ifs with he
    · rw [k.1 e (h he), pow_zero, pow_zero]
    · rfl
  · rfl

lemma Z_Kof_empty (R : Finset (Sym2 S)) (A : S → ZMod 2) : Z inc (Kof K R) ∅ A = Z inc K R A := by
  rw [← Z_Kof K (subset_refl R)]
  refine tsum_congr fun n => ?_
  by_cases k : ∀ e ∈ R, n e = 0
  · have e1 : ((∀ e ∈ (∅ : Finset (Sym2 S)), n e = 0) ∧ src inc n = A) ↔ ((∀ e ∈ R, n e = 0) ∧ src inc n = A) :=
      ⟨fun h => ⟨k, h.2⟩, fun h => ⟨by simp, h.2⟩⟩
    simp only [e1]
  · have : w (Kof K R) n = 0 := by
      push Not at k
      obtain ⟨e, he, h0⟩ := k
      unfold w
      rw [prod_eq_zero (mem_univ e), ENNReal.coe_zero]
      simp [Kof, he, h0]
    simp [this]

lemma cT_anti {T T' : Finset S} (h : T ⊆ T') (A : S → ZMod 2) : cT K T' A ≤ cT K T A := by
  have sub : touch T ⊆ touch T' := fun e he => by
    obtain ⟨v, hv, hve⟩ := mem_touch.1 he
    exact mem_touch.2 ⟨v, h hv, hve⟩
  have d := depleted_le inc (Kof K (touch T)) (touch T') A
  rw [Z_Kof K sub, Z_Kof K sub, Z_Kof_empty, Z_Kof_empty] at d
  unfold cT
  rw [ENNReal.div_le_iff (Z_pos inc K _) (Z_ne_top inc K _ _), ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (Z_pos inc K _)) (Or.inl (Z_ne_top inc K _ _))]
  rwa [mul_comm (Z inc K (touch T) A)]

/-! ## Expectations with the weight `⟨σ_A⟩⟨σ_C⟩` -/

/-- `⟨σ_A⟩ ⟨σ_C⟩ E^{A,C}[Ψ]`. -/
noncomputable def ep (A C : S → ZMod 2) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ := pr inc K A C Ψ / (Z inc K ∅ 0 * Z inc K ∅ 0)

lemma z_ne : Z inc K ∅ 0 * Z inc K ∅ 0 ≠ 0 := mul_ne_zero (Z_pos inc K ∅) (Z_pos inc K ∅)
lemma z_top : Z inc K ∅ 0 * Z inc K ∅ 0 ≠ ∞ := ENNReal.mul_ne_top (Z_ne_top inc K ∅ 0) (Z_ne_top inc K ∅ 0)

lemma ep_one (A C : S → ZMod 2) : ep K A C (fun _ _ => 1) = cr K A * cr K C := by
  rw [ep, pr_one, mul_comm, mul_div_assoc, ENNReal.div_self (z_ne K) (z_top K), mul_one]

lemma ep_mono {A C : S → ZMod 2} {Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', src inc n = A → src inc n' = C → Ψ n n' ≤ Ψ' n n') :
    ep K A C Ψ ≤ ep K A C Ψ' := by
  refine ENNReal.div_le_div_right (tsum_le_tsum fun q => mul_le_mul_right ?_ _) _
  split_ifs with h3
  · rw [one_mul, one_mul]; exact h _ _ h3.1 h3.2
  · simp

lemma ep_congr {A C : S → ZMod 2} {Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', src inc n = A → src inc n' = C → Ψ n n' = Ψ' n n') :
    ep K A C Ψ = ep K A C Ψ' := le_antisymm (ep_mono K fun n n' a c => (h n n' a c).le) (ep_mono K fun n n' a c => (h n n' a c).ge)

lemma ep_add (A C : S → ZMod 2) (Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A C (fun n n' => Ψ n n' + Ψ' n n') = ep K A C Ψ + ep K A C Ψ' := by
  unfold ep pr
  rw [← ENNReal.add_div, ← tsum_add]
  congr 1
  exact tsum_congr fun p => by rw [mul_add, mul_add]

lemma ep_sum {α : Type*} (s : Finset α) (A C : S → ZMod 2) (Ψ : α → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A C (fun n n' => ∑ i ∈ s, Ψ i n n') = ∑ i ∈ s, ep K A C (Ψ i) := by
  unfold ep
  rw [pr_fsum]
  simp only [div_eq_mul_inv, sum_mul]

lemma ep_mulc (A C : S → ZMod 2) (c : ℝ≥0∞) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A C (fun n n' => c * Ψ n n') = c * ep K A C Ψ := by
  unfold ep
  rw [pr_mulc, mul_div_assoc]

lemma cr_top (A : S → ZMod 2) : cr K A ≠ ∞ := ENNReal.div_ne_top (Z_ne_top inc K ∅ A) (Z_pos inc K ∅)

lemma ep_top {A C : S → ZMod 2} {Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', Ψ n n' ≤ 1) : ep K A C Ψ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (cr_top K A) (cr_top K C)) ((ep_mono K fun n n' _ _ => h n n').trans_eq (ep_one K A C))

open Classical in
lemma ep_compl (A C : S → ZMod 2) (φ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → Prop) :
    ep K A C (fun n n' => if φ n n' then 1 else 0) + ep K A C (fun n n' => if φ n n' then 0 else 1) = cr K A * cr K C := by
  rw [← ep_add, ← ep_one]
  congr 1
  funext n n'
  split_ifs <;> simp

open Classical in
/-- Splitting according to the cluster of `W`. -/
lemma ep_cls (W : Finset S) (𝒟 : Finset (Finset S)) (A C : S → ZMod 2) :
    ep K A C (fun n n' => if cls W (n + n') ∈ 𝒟 then 1 else 0) = ∑ T ∈ 𝒟, LS K W T A C / (Z inc K ∅ 0 * Z inc K ∅ 0) := by
  change _ = ∑ T ∈ 𝒟, ep K A C fun n n' => if cls W (n + n') = T then 1 else 0
  rw [← ep_sum]
  congr 1
  funext n n'
  rw [sum_ite_eq]

/-! ## The four-point function -/

open Classical in
/-- Switching for a pair among four sources. -/
lemma sw4 (X Y Z' T : S) (h : (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K (dl X + dl Y + (dl Z' + dl T)) 0 (fun n n' => h (n + n') * if con (pos univ (n + n')) X Y then 1 else 0)
      = ep K (dl X + dl Y) (dl Z' + dl T) (fun n n' => h (n + n')) := by
  have sw := switch_depleted inc K ∅ (dl X + dl Y + (dl Z' + dl T)) 0 (dl X + dl Y) h
  have a1 : (dl X + dl Y + (dl Z' + dl T) : S → ZMod 2) + (dl X + dl Y) = dl Z' + dl T := by
    rw [add_comm (dl X + dl Y : S → ZMod 2) (dl Z' + dl T), add_assoc, two, add_zero]
  have o : ∀ n : Sym2 S → ℕ, off ∅ n = 1 := fun n => by simp [off]
  simp only [o, one_mul, a1, zero_add] at sw
  have eq : ∀ m : Sym2 S → ℕ, con (pos univ m) X Y ↔ Cut inc ∅ ∅ (dl X + dl Y) m := fun m =>
    ⟨fun c => con_cut (H := univ) (by simp) c, fun ⟨k, k1, k2, _, _⟩ => cut_con k1 k2⟩
  unfold ep
  congr 1
  simp only [eq]
  rw [sw, pr_comm]
  unfold pr
  refine tsum_congr fun p => ?_
  by_cases k : src inc p.1 = dl X + dl Y ∧ src inc p.2 = dl Z' + dl T
  · have : Cut inc ∅ ∅ (dl X + dl Y) (p.2 + p.1) := ⟨p.1, fun e => Nat.le_add_left _ _, k.1, by simp, by simp⟩
    dsimp only
    rw [ite_eq_left this, mul_one, add_comm p.2]
  · simp [k]

open Classical in
/-- **`-U₄ = 2 ⟨XY⟩⟨ZT⟩ P^{XY,ZT}[X ↔ Z]`.** -/
theorem u4_eq (X Y Z' T : S) :
    cr K (dl X + dl Y) * cr K (dl Z' + dl T) + cr K (dl X + dl Z') * cr K (dl Y + dl T) + cr K (dl X + dl T) * cr K (dl Y + dl Z')
      = cr K (dl X + dl Y + (dl Z' + dl T))
        + 2 * ep K (dl X + dl Y) (dl Z' + dl T) (fun n n' => if con (pos univ (n + n')) X Z' then 1 else 0) := by
  set D : S → ZMod 2 := dl X + dl Y + (dl Z' + dl T) with hD
  have d2 : D = dl X + dl Z' + (dl Y + dl T) := by rw [hD]; abel
  have d3 : D = dl X + dl T + (dl Y + dl Z') := by rw [hD]; abel
  have s1 := sw4 K X Y Z' T fun _ => 1
  have s2 := sw4 K X Z' Y T fun _ => 1
  have s3 := sw4 K X T Y Z' fun _ => 1
  have s4 := sw4 K X Y Z' T fun m => if con (pos univ m) X Z' then 1 else 0
  rw [← hD] at s1 s4
  rw [← d2] at s2
  rw [← d3] at s3
  simp only [one_mul] at s1 s2 s3
  rw [ep_one] at s1 s2 s3
  rw [← s1, ← s2, ← s3, ← s4]
  have t : cr K D = ep K D 0 fun _ _ => 1 := by rw [ep_one, cr_zero, mul_one]
  rw [t, ← ep_add, ← ep_add, ← ep_mulc, ← ep_add]
  refine ep_congr K fun n n' h1 h2 => ?_
  -- the number of sources in the cluster of `X` is even
  have ev := src_cl (V := X) (n := n + n') (m := n + n') (fun e => le_rfl) rfl
  rw [src_add, h1, h2, add_zero, hD] at ev
  have one : ∀ v : S, ∑ u ∈ cl X (n + n'), dl v u = if con (pos univ (n + n')) X v then 1 else 0 := fun v => by
    simp only [dl, Pi.single_apply]
    rw [sum_ite_eq' _ v]
    simp only [mem_cl]
  simp only [Pi.add_apply, sum_add_distrib, one] at ev
  have xx : con (pos univ (n + n')) X X := Relation.ReflTransGen.refl
  rw [ite_eq_left xx] at ev
  by_cases a1 : con (pos univ (n + n')) X Y <;> by_cases a2 : con (pos univ (n + n')) X Z' <;> by_cases a3 : con (pos univ (n + n')) X T <;>
    simp only [a1, a2, a3, ite_true, ite_false] at ev ⊢ <;> first | (exact absurd ev (by decide)) | norm_num

/-- Subtraction in a common total. -/
lemma le_of_compl {a c a' c' t : ℝ≥0∞} (h : a + c = t) (h' : a' + c' = t) (hc : c' ≤ c) (ht : t ≠ ∞) : a ≤ a' := by
  have c1 : c ≠ ∞ := ne_top_of_le_ne_top ht (h ▸ le_add_self)
  refine (ENNReal.add_le_add_iff_right c1).1 ?_
  rw [h, ← h']
  exact add_le_add le_rfl hc

open Classical in
/-- The cluster of `Z` avoids the set `C` with probability at most `⟨ZT⟩_{C^c} / ⟨ZT⟩`. -/
lemma avoid_le (Z' T : S) (C : Finset S) :
    ep K (dl Z' + dl T) 0 (fun n n' => if Disjoint C (cl Z' (n + n')) then 1 else 0) ≤ if Z' ∈ C then 0 else cT K C (dl Z' + dl T) := by
  split_ifs with hz
  · refine le_of_eq ?_
    have : (fun n n' : Sym2 S → ℕ => if Disjoint C (cl Z' (n + n')) then (1 : ℝ≥0∞) else 0) = fun _ _ => 0 * 1 := by
      funext n n'
      rw [ite_eq_right fun d => disjoint_left.1 d hz (cl_self Z' _), zero_mul]
    rw [this, ep_mulc, zero_mul]
  · set 𝒟 : Finset (Finset S) := {T | Z' ∉ T}
    have e : ∀ m, Disjoint C (cl Z' m) ↔ cls C m ∈ 𝒟 := fun m => by
      simp only [𝒟, mem_filter, mem_univ, true_and, mem_cls, disjoint_left, mem_cl]
      push Not
      exact forall₂_congr fun v _ => not_congr ⟨con_symm, con_symm⟩
    simp only [e]
    rw [ep_cls]
    have tot : ∑ D ∈ 𝒟, LS K C D 0 0 / (Z inc K ∅ 0 * Z inc K ∅ 0) ≤ 1 := by
      rw [← ep_cls]
      refine (ep_mono K (Ψ' := fun _ _ => 1) fun n n' _ _ => by split_ifs <;> simp).trans_eq ?_
      rw [ep_one, cr_zero, mul_one]
    calc _ ≤ ∑ D ∈ 𝒟, LS K C D 0 0 / (Z inc K ∅ 0 * Z inc K ∅ 0) * cT K C (dl Z' + dl T) := by
          refine sum_le_sum fun D hD => ?_
          have gd : Good D (dl Z' + dl T) := by rw [add_comm]; exact good_pair (mem_filter.1 hD).2 T
          rw [LS_fst K C gd, ENNReal.mul_div_right_comm]
          by_cases sub : C ⊆ D
          · exact mul_le_mul_right (cT_anti K sub _) _
          · have z0 : LS K C D 0 0 = 0 := by
              refine tsum_eq_zero_iff.2 fun p => ?_
              have : cls C (p.1 + p.2) ≠ D := fun k => sub (k ▸ sub_cls C _)
              simp [this]
            rw [z0]; simp
      _ = (∑ D ∈ 𝒟, LS K C D 0 0 / (Z inc K ∅ 0 * Z inc K ∅ 0)) * cT K C (dl Z' + dl T) := by rw [sum_mul]
      _ ≤ 1 * _ := mul_le_mul_left tot _
      _ = _ := one_mul _

open Classical in
/-- **Two sourceless currents are added** ((A.4) of Aizenman and Duminil-Copin). -/
theorem four_le (X Y Z' T : S) :
    ep K (dl X + dl Y) (dl Z' + dl T) (fun n n' => if con (pos univ (n + n')) X Z' then 1 else 0)
      ≤ ep K (dl X + dl Y) 0 fun n₁ n₃ => ep K (dl Z' + dl T) 0 fun n₂ n₄ => if Disjoint (cl X (n₁ + n₃)) (cl Z' (n₂ + n₄)) then 0 else 1 := by
  have h1 := ep_compl K (dl X + dl Y) (dl Z' + dl T) fun n n' => con (pos univ (n + n')) X Z'
  have h2 : ep K (dl X + dl Y) 0 (fun n₁ n₃ => ep K (dl Z' + dl T) 0 fun n₂ n₄ => if Disjoint (cl X (n₁ + n₃)) (cl Z' (n₂ + n₄)) then 0 else 1)
      + ep K (dl X + dl Y) 0 (fun n₁ n₃ => ep K (dl Z' + dl T) 0 fun n₂ n₄ => if Disjoint (cl X (n₁ + n₃)) (cl Z' (n₂ + n₄)) then 1 else 0)
      = cr K (dl X + dl Y) * cr K (dl Z' + dl T) := by
    rw [← ep_add]
    have : ∀ n₁ n₃ : Sym2 S → ℕ, ep K (dl Z' + dl T) 0 (fun n₂ n₄ => if Disjoint (cl X (n₁ + n₃)) (cl Z' (n₂ + n₄)) then 0 else 1)
        + ep K (dl Z' + dl T) 0 (fun n₂ n₄ => if Disjoint (cl X (n₁ + n₃)) (cl Z' (n₂ + n₄)) then 1 else 0)
        = cr K (dl Z' + dl T) * 1 := fun n₁ n₃ => by
      have h := ep_compl K (dl Z' + dl T) 0 fun n₂ n₄ => Disjoint (cl X (n₁ + n₃)) (cl Z' (n₂ + n₄))
      rw [cr_zero] at h
      rw [add_comm]
      convert h
    simp only [this]
    rw [ep_mulc, ep_one, cr_zero, mul_one, mul_comm]
  refine le_of_compl h1 h2 ?_ (ENNReal.mul_ne_top (cr_top K _) (cr_top K _))
  -- given the cluster of `X`
  set 𝒟 : Finset (Finset S) := {T | Z' ∉ T}
  have e1 : ep K (dl X + dl Y) (dl Z' + dl T) (fun n n' => if con (pos univ (n + n')) X Z' then 0 else 1)
      = ∑ C ∈ 𝒟, LS K {X} C (dl X + dl Y) 0 / (Z inc K ∅ 0 * Z inc K ∅ 0) * cT K C (dl Z' + dl T) := by
    have : ∀ n n' : Sym2 S → ℕ, (if con (pos univ (n + n')) X Z' then (0 : ℝ≥0∞) else 1) = if cls {X} (n + n') ∈ 𝒟 then 1 else 0 :=
      fun n n' => by
        have : cls {X} (n + n') ∈ 𝒟 ↔ ¬ con (pos univ (n + n')) X Z' := by simp [𝒟, mem_cls]
        by_cases k : con (pos univ (n + n')) X Z' <;> simp [this, k]
    simp only [this]
    rw [ep_cls]
    refine sum_congr rfl fun C hC => ?_
    have gd : Good C (dl Z' + dl T) := by rw [add_comm]; exact good_pair (mem_filter.1 hC).2 T
    rw [LS_snd K {X} gd, ENNReal.mul_div_right_comm]
  rw [e1]
  refine (ep_mono K (Ψ' := fun n₁ n₃ => ∑ C ∈ 𝒟, cT K C (dl Z' + dl T) * if cls {X} (n₁ + n₃) = C then 1 else 0) fun n₁ n₃ _ _ => ?_).trans ?_
  · refine (avoid_le K Z' T _).trans ?_
    split_ifs with k
    · exact zero_le
    · rw [cl_eq_cls] at k ⊢
      have m : cls {X} (n₁ + n₃) ∈ 𝒟 := mem_filter.2 ⟨mem_univ _, k⟩
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun C => cT K C (dl Z' + dl T) * if cls {X} (n₁ + n₃) = C then 1 else 0)
        (fun _ _ => zero_le) m)
      simp
  · rw [ep_sum]
    refine sum_le_sum fun C _ => le_of_eq ?_
    rw [ep_mulc, mul_comm]
    rfl

open Classical in
/-- **Removal of the sources of the second current** (Lemma A.1 of Aizenman and Duminil-Copin, for the event used in `thm:tree`): the
cluster of `W` avoids `a` and `a'`. -/
theorem drop_sources (W : Finset S) (X a a' Y : S) :
    ep K (dl X + dl a) (dl a' + dl Y) (fun n n' => if a ∉ cls W (n + n') ∧ a' ∉ cls W (n + n') then 1 else 0)
      ≤ cr K (dl a' + dl Y) * ep K (dl X + dl a) 0 (fun n n' => if a ∉ cls W (n + n') then 1 else 0) := by
  set 𝒟 : Finset (Finset S) := {T | a ∉ T ∧ a' ∉ T}
  have e : ∀ m, (a ∉ cls W m ∧ a' ∉ cls W m) ↔ cls W m ∈ 𝒟 := fun m => by simp [𝒟]
  simp only [e]
  rw [ep_cls]
  calc _ ≤ ∑ T ∈ 𝒟, cr K (dl a' + dl Y) * (LS K W T (dl X + dl a) 0 / (Z inc K ∅ 0 * Z inc K ∅ 0)) := by
        refine sum_le_sum fun T hT => ?_
        have gd : Good T (dl a' + dl Y) := by rw [add_comm]; exact good_pair (mem_filter.1 hT).2.2 Y
        rw [LS_snd K W gd, ENNReal.mul_div_right_comm, mul_comm]
        exact mul_le_mul_left (cT_le K T _) _
    _ = cr K (dl a' + dl Y) * ep K (dl X + dl a) 0 (fun n n' => if cls W (n + n') ∈ 𝒟 then 1 else 0) := by rw [← mul_sum, ← ep_cls]
    _ ≤ _ := mul_le_mul_right (ep_mono K fun n n' _ _ => by
        by_cases k : cls W (n + n') ∈ 𝒟
        · rw [ite_eq_left k, ite_eq_left ((e _).2 k).1]
        · rw [ite_eq_right k]; exact zero_le) _

end DSTriviality.Current
