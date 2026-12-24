module

public import DSTriviality.UrsellMono
public import DSTriviality.Growth
public import DSTriviality.IsingCur

/-!
# Random currents with a magnetic field

The field is carried by one more spin `g`.  For sources `y, u` the weight of "`y` is not connected to `g`" is the truncated function
`⟨σ_y σ_u⟩ - ⟨σ_y⟩⟨σ_u⟩` (`tr_eq`).

* `tri_le`: an upper bound for `⟨σ_y; σ_u σ_v; σ_k σ_l⟩` by products `⟨σ_y; σ_a⟩ ⟨σ_b σ_c⟩₀ ⟨σ_d⟩`, with `b, c` from different pairs and `⟨·⟩₀` without the field
  (after Aizenman and Fernández, J. Stat. Phys. 44 (1986), Proposition 5.2).
* `two_vis`: the weight of "`o` is joined to `x`, the cluster contains `u` and `k` and not `g`".
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

/-! ### Sources off a cluster -/

open Classical in
/-- Sources off the cluster are carried by currents off the cluster. -/
lemma ep_off (w : S) {T : Finset S} {A : S → ZMod 2} (hA : Good T A) (B : S → ZMod 2) :
    ep K A B (fun n n' => if cl w (n + n') = T then 1 else 0) = ep K 0 B (fun n n' => if cl w (n + n') = T then 1 else 0) * cT K T A := by
  have z0 := Z_pos inc K (touch T)
  have zt := Z_ne_top inc K (touch T) 0
  have h : LT K w T A B = LT K w T 0 B * cT K T A := by
    rw [cT, ← mul_div_assoc, ← LT_move K w hA B, mul_div_assoc, ENNReal.div_self z0 zt, mul_one]
  change LT K w T A B / _ = LT K w T 0 B / _ * _
  rw [h, div_eq_mul_inv, div_eq_mul_inv]; ring

lemma cT_Kof (T : Finset S) (A : S → ZMod 2) : cT K T A = cr (Kof K (touch T)) A := by unfold cT cr; rw [Z_Kof_empty, Z_Kof_empty]

/-- A function of the sites `a, b` with `a` inside the set. -/
lemma cT_in {T : Finset S} {A : S → ZMod 2} {x : S} (hx : x ∈ T) (h : A x ≠ 0) : cT K T A = 0 := by
  unfold cT
  have : Z inc K (touch T) A = 0 := by
    refine tsum_eq_zero_iff.2 fun n => ite_eq_right fun ⟨h0, hs⟩ => h ?_
    rw [← hs, src_apply]
    refine sum_eq_zero fun e _ => ?_
    by_cases he : x ∈ e
    · rw [h0 e (mem_touch.2 ⟨x, hx, he⟩), zero_smul]
    · rw [inc_off he, smul_zero]
  rw [this, ENNReal.zero_div]

lemma cT_le_one (T : Finset S) (A : S → ZMod 2) : cT K T A ≤ 1 := by rw [cT_Kof]; exact cr_le_one _ _

open Classical in
lemma ep_offs (W : Finset S) {T : Finset S} {A : S → ZMod 2} (hA : Good T A) (B : S → ZMod 2) :
    ep K A B (fun n n' => if cls W (n + n') = T then 1 else 0) = ep K 0 B (fun n n' => if cls W (n + n') = T then 1 else 0) * cT K T A := by
  have h := LS_fst K W hA B
  change LS K W T A B / _ = LS K W T 0 B / _ * _
  rw [h, div_eq_mul_inv, div_eq_mul_inv]; ring

open Classical in
/-- Expectation without sources, by clusters of `W`. -/
lemma ep_dep (W : Finset S) (𝒟 : Finset (Finset S)) {A C : S → ZMod 2} (hA : ∀ T ∈ 𝒟, Good T A) (hC : ∀ T ∈ 𝒟, Good T C) (h : Finset S → ℝ≥0∞) :
    ep K A C (fun n n' => if cls W (n + n') ∈ 𝒟 then h (cls W (n + n')) else 0)
      = ep K 0 0 (fun n n' => if cls W (n + n') ∈ 𝒟 then h (cls W (n + n')) * (cT K (cls W (n + n')) A * cT K (cls W (n + n')) C) else 0) := by
  have e : ∀ (f : Finset S → ℝ≥0∞) (m : Sym2 S → ℕ), (if cls W m ∈ 𝒟 then f (cls W m) else 0) = ∑ T ∈ 𝒟, f T * if cls W m = T then 1 else 0 := fun f m => by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
  simp only [e h, e fun T => h T * (cT K T A * cT K T C)]
  rw [ep_sum, ep_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [ep_mulc, ep_mulc, ep_offs K W (hA T hT), ep_comm K 0 C fun m => if cls W m = T then 1 else 0, ep_offs K W (hC T hT)]
  ring

/-- The currents without sources form a probability. -/
lemma ep_prob : ep K 0 0 (fun _ _ => 1) = 1 := by rw [ep_one, cr_zero, one_mul]

section field
variable (g : S)

/-- The correlation without the field. -/
noncomputable def G0 (A : S → ZMod 2) : ℝ≥0∞ := cT K {g} A

open Classical in
/-- `⟨σ_y; σ_u⟩`. -/
noncomputable def tr (y u : S) : ℝ≥0∞ := ep K (dl y + dl u) 0 fun n n' => if con (pos univ (n + n')) y g then 0 else 1

lemma G0_le (A : S → ZMod 2) : G0 K g A ≤ cr K A := cT_le K _ A

lemma cT_G0 {T : Finset S} (h : g ∈ T) (A : S → ZMod 2) : cT K T A ≤ G0 K g A := cT_anti K (singleton_subset_iff.2 h) A

open Classical in
/-- A pair of sources that is connected can be moved. -/
lemma ep_con (y v : S) (A : S → ZMod 2) :
    ep K (dl y + dl v + A) 0 (fun n n' => if con (pos univ (n + n')) y v then 1 else 0) = cr K (dl y + dl v) * cr K A := by
  have t := tog K y v (dl y + dl v + A) 0 fun _ => 1
  simp only [one_mul] at t
  rw [t, show (dl y + dl v + A + (dl y + dl v) : S → ZMod 2) = A by rw [add_right_comm, two, zero_add], zero_add, mul_comm, ← ep_one]
  refine ep_congr K fun n n' _ h2 => ite_eq_left ?_
  exact cut_con (fun e => Nat.le_add_left _ _) h2

open Classical in
/-- Connected or not. -/
lemma sep (y : S) (A : S → ZMod 2) :
    ep K (dl y + dl g + A) 0 (fun n n' => if con (pos univ (n + n')) y g then 0 else 1) + cr K (dl y + dl g) * cr K A = cr K (dl y + dl g + A) := by
  have c := ep_compl K (dl y + dl g + A) 0 fun n n' => con (pos univ (n + n')) y g
  rw [ep_con, cr_zero, mul_one, add_comm] at c
  exact c

lemma tr_eq (y u : S) : tr K g y u + cr K (dl y + dl g) * cr K (dl u + dl g) = cr K (dl y + dl u) := by
  have s := sep K g y (dl g + dl u)
  have e : (dl y + dl g + (dl g + dl u) : S → ZMod 2) = dl y + dl u := by
    rw [add_assoc, ← add_assoc (dl g), two, zero_add]
  rw [e, add_comm (dl g) (dl u)] at s
  exact s

/-- The clusters without `g`. -/
def nog : Finset (Finset S) := {T | g ∉ T}

lemma mem_nog {T : Finset S} : T ∈ nog g ↔ g ∉ T := by simp [nog]

open Classical in
/-- The truncated function by the cluster of the field. -/
lemma tr_dep (y u : S) : tr K g y u = ep K 0 0 fun n n' => if y ∈ cl g (n + n') then 0 else cT K (cl g (n + n')) (dl y + dl u) := by
  have h := ep_dep K {g} {T | y ∉ T} (A := dl y + dl u) (C := 0) (fun T hT => by rw [add_comm]; exact good_pair (mem_filter.1 hT).2 u) (fun T _ => good_zero T) fun _ => 1
  simp only [mem_filter, mem_univ, true_and, one_mul, cT_zero, mul_one, ← cl_eq_cls] at h
  have e : ∀ (m : Sym2 S → ℕ) (c : ℝ≥0∞), (if y ∉ cl g m then c else 0) = if y ∈ cl g m then 0 else c := fun m c => by by_cases k : y ∈ cl g m <;> simp [k]
  simp only [e] at h
  rw [← h]
  unfold tr
  congr 1; funext n n'
  have : con (pos univ (n + n')) y g ↔ y ∈ cl g (n + n') := ⟨fun h => mem_cl.2 (con_symm h), fun h => con_symm (mem_cl.1 h)⟩
  simp only [this]

lemma tr_le (y u : S) : tr K g y u ≤ G0 K g (dl y + dl u) := by
  rw [tr_dep]
  calc _ ≤ ep K 0 0 fun _ _ => G0 K g (dl y + dl u) * 1 := ep_mono K fun n n' _ _ => by
        split_ifs
        · exact zero_le
        · rw [mul_one]; exact cT_G0 K g (cl_self g _) _
    _ = _ := by rw [ep_mulc, ep_prob, mul_one]

lemma tr_comm (y u : S) : tr K g y u = tr K g u y := by
  have a := tr_eq K g y u
  have b := tr_eq K g u y
  rw [mul_comm, add_comm (dl u) (dl y), ← a] at b
  exact ((ENNReal.add_left_inj (ENNReal.mul_ne_top (cr_top K _) (cr_top K _))).1 b).symm

/-- The parity of the sources in a cluster of `y`, for the sources `y, a, b, c, d`. -/
lemma parity4 {A : S → ZMod 2} {y : S} {n n' : Sym2 S → ℕ} (h1 : src inc n = A) (h2 : src inc n' = 0) : ∑ x ∈ cl y (n + n'), A x = 0 := by
  have ev := src_cl (V := y) (n := n + n') (m := n + n') (fun e => le_rfl) rfl
  rwa [src_add, h1, h2, add_zero] at ev

omit [Fintype S] in
lemma dl_sum (v : S) (T : Finset S) : ∑ u ∈ T, dl v u = if v ∈ T then 1 else 0 := by
  simp only [dl, Pi.single_apply]; rw [sum_ite_eq' _ v]

open Classical in
/-- One source `a` with `y`, and the others off the cluster. -/
lemma one_in (y a : S) (B : S → ZMod 2) (𝒟 : Finset (Finset S)) (hB : ∀ T ∈ 𝒟, ∀ x ∈ T, B x = 0) :
    ep K (dl y + dl a + B) 0 (fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0)
      = ep K (dl y + dl a) 0 fun n n' => if cl y (n + n') ∈ 𝒟 then cT K (cl y (n + n')) B else 0 := by
  have e : ∀ (f : Finset S → ℝ≥0∞) (m : Sym2 S → ℕ), (if cl y m ∈ 𝒟 then f (cl y m) else 0) = ∑ T ∈ 𝒟, f T * if cl y m = T then 1 else 0 := fun f m => by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
  rw [show (fun n n' : Sym2 S → ℕ => if cl y (n + n') ∈ 𝒟 then (1:ℝ≥0∞) else 0) = fun n n' => ∑ T ∈ 𝒟, 1 * if cl y (n + n') = T then 1 else 0 from by funext n n'; exact e (fun _ => 1) _]
  simp only [e (fun T => cT K T B)]
  rw [ep_sum, ep_sum]
  refine sum_congr rfl fun T hT => ?_
  simp only [one_mul]
  rw [ep_mulc, add_comm (dl y) (dl a), ep_cluster K a y (B := 0) (hB T hT) fun _ _ => rfl]
  have b := ep_cluster K a y (T := T) (A := 0) (B := 0) (fun _ _ => rfl) fun _ _ => rfl
  rw [add_zero] at b
  rw [b, cT_zero]; ring

omit [Fintype S] in
lemma zero2 {T : Finset S} {a b : S} (ha : a ∉ T) (hb : b ∉ T) : ∀ x ∈ T, (dl a + dl b : S → ZMod 2) x = 0 := fun x hx => by
  have h1 : x ≠ a := fun h => ha (h ▸ hx)
  have h2 : x ≠ b := fun h => hb (h ▸ hx)
  simp [dl, h1, h2]

open Classical in
/-- **The truncated function of one spin and a pair**, `⟨σ_v; σ_k σ_l⟩ ≤ ⟨σ_v; σ_k⟩⟨σ_l⟩ + ⟨σ_v; σ_l⟩⟨σ_k⟩`. -/
lemma pair_le (v k l : S) : cr K (dl v + dl g + (dl k + dl l)) ≤ cr K (dl v + dl g) * cr K (dl k + dl l)
    + (tr K g v k * cr K (dl l + dl g) + tr K g v l * cr K (dl k + dl g)) := by
  rw [← sep, add_comm]
  refine add_le_add le_rfl ?_
  -- one of `k`, `l` is in the cluster
  have part : ∀ k l : S, ep K (dl v + dl g + (dl k + dl l)) 0 (fun n n' => if cl v (n + n') ∈ ({T | g ∉ T ∧ l ∉ T} : Finset (Finset S)) then 1 else 0) ≤ tr K g v k * cr K (dl l + dl g) := fun k l => by
    rw [show (dl v + dl g + (dl k + dl l) : S → ZMod 2) = dl v + dl k + (dl l + dl g) by abel, one_in K v k _ _ fun T hT => by
      have := (mem_filter.1 hT).2; exact zero2 this.2 this.1]
    unfold tr
    rw [mul_comm, ← ep_mulc]
    refine ep_mono K fun n n' _ _ => ?_
    by_cases h : con (pos univ (n + n')) v g
    · have : g ∈ cl v (n + n') := mem_cl.2 h
      simp [this]
    · rw [ite_eq_right h, mul_one]
      split_ifs
      · exact cT_le K _ _
      · exact zero_le
  have p1 := part k l
  have p2 := part l k
  rw [add_comm (dl l) (dl k)] at p2
  refine le_trans ?_ (add_le_add p1 p2)
  rw [← ep_add]
  refine ep_mono K fun n n' h1 h2 => ?_
  have ev := parity4 (y := v) h1 h2
  simp only [Pi.add_apply, sum_add_distrib, dl_sum, cl_self, ite_true] at ev
  simp only [mem_filter, mem_univ, true_and, ← mem_cl]
  by_cases a : g ∈ cl v (n + n') <;> by_cases b : k ∈ cl v (n + n') <;> by_cases c : l ∈ cl v (n + n') <;> simp [a, b, c] at ev ⊢
  exact absurd ev (by decide)

/-- `pair_le` off a set. -/
lemma pair_off (T : Finset S) (v k l : S) : cT K T (dl v + dl g + (dl k + dl l)) ≤ cT K T (dl v + dl g) * cr K (dl k + dl l)
    + (G0 K g (dl v + dl k) * cr K (dl l + dl g) + G0 K g (dl v + dl l) * cr K (dl k + dl g)) := by
  have m : ∀ A, G0 (Kof K (touch T)) g A ≤ G0 K g A := fun A => by
    have : Kof (Kof K (touch T)) (touch {g}) = Kof K (touch (T ∪ {g})) := by
      ext e
      have : e ∈ touch (T ∪ {g}) ↔ e ∈ touch T ∨ e ∈ touch {g} := by simp only [mem_touch, mem_union, or_and_right, exists_or]
      simp only [Kof, this]
      by_cases a : e ∈ touch T <;> by_cases b : e ∈ touch {g} <;> simp only [a, b, or_true, or_false, ite_true, ite_false]
    unfold G0
    rw [cT_Kof, this, ← cT_Kof]
    exact cT_anti K subset_union_right A
  have h := pair_le (Kof K (touch T)) g v k l
  simp only [← cT_Kof] at h
  refine h.trans ?_
  gcongr
  · exact cT_le K T _
  · exact (tr_le _ g _ _).trans (m _)
  · exact cT_le K T _
  · exact (tr_le _ g _ _).trans (m _)
  · exact cT_le K T _

open Classical in
/-- `⟨σ_y; σ_A⟩`. -/
noncomputable def Tg (y : S) (A : S → ZMod 2) : ℝ≥0∞ := ep K (dl y + dl g + A) 0 fun n n' => if con (pos univ (n + n')) y g then 0 else 1

open Classical in
/-- One source `u` in the cluster of `y`. -/
lemma single_le (y u v k l : S) : ep K (dl y + dl g + (dl u + dl v + (dl k + dl l))) 0
      (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ v ∉ T ∧ k ∉ T ∧ l ∉ T} : Finset (Finset S)) then 1 else 0)
    ≤ ep K (dl y + dl g + (dl u + dl v)) 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ v ∉ T} : Finset (Finset S)) then 1 else 0) * cr K (dl k + dl l)
      + tr K g y u * (G0 K g (dl v + dl k) * cr K (dl l + dl g) + G0 K g (dl v + dl l) * cr K (dl k + dl g)) := by
  rw [show (dl y + dl g + (dl u + dl v + (dl k + dl l)) : S → ZMod 2) = dl y + dl u + (dl v + dl g + (dl k + dl l)) by abel, one_in K y u _ _ fun T hT x hx => by
      have := (mem_filter.1 hT).2
      rw [Pi.add_apply, zero2 this.2.1 this.1 x hx, zero2 this.2.2.1 this.2.2.2 x hx, add_zero],
    show (dl y + dl g + (dl u + dl v) : S → ZMod 2) = dl y + dl u + (dl v + dl g) by abel, one_in K y u _ _ fun T hT => by
      have := (mem_filter.1 hT).2; exact zero2 this.2 this.1]
  unfold tr
  rw [mul_comm, ← ep_mulc, mul_comm, ← ep_mulc, ← ep_add]
  refine ep_mono K fun n n' _ _ => ?_
  by_cases h : g ∈ cl y (n + n')
  · simp [h]
  by_cases hv : v ∈ cl y (n + n')
  · simp [hv]
  have hc : ¬ con (pos univ (n + n')) y g := fun k => h (mem_cl.2 k)
  have q := pair_off K g (cl y (n + n')) v k l
  simp only [mem_filter, mem_univ, true_and, h, hv, hc, not_false_iff, ite_true, ite_false, mul_one]
  split_ifs
  · rw [mul_comm (cr K _)]; exact q
  · exact zero_le

open Classical in
/-- Three sources `u, v, k` in the cluster of `y`. -/
lemma triple_le (y u v k l : S) : ep K (dl y + dl g + (dl u + dl v + (dl k + dl l))) 0
      (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ l ∉ T ∧ u ∈ T ∧ v ∈ T ∧ k ∈ T} : Finset (Finset S)) then 1 else 0)
    ≤ tr K g y u * (G0 K g (dl v + dl k) * cr K (dl l + dl g)) := by
  set 𝒟 : Finset (Finset S) := {T | g ∉ T ∧ l ∉ T ∧ u ∈ T ∧ v ∈ T ∧ k ∈ T} with h𝒟
  have mem : ∀ m, cl y m ∈ 𝒟 ↔ g ∉ cl y m ∧ l ∉ cl y m ∧ u ∈ cl y m ∧ v ∈ cl y m ∧ k ∈ cl y m := fun m => by simp [h𝒟]
  -- the event gives the two connections
  have e1 : ∀ m : Sym2 S → ℕ, (if cl y m ∈ 𝒟 then 1 else 0 : ℝ≥0∞) = (if cl y m ∈ 𝒟 then 1 else 0) * if con (pos univ m) v k then 1 else 0 := fun m => by
    by_cases h : cl y m ∈ 𝒟
    · have c := (mem m).1 h
      have c' : con (pos univ m) v k := (con_symm (mem_cl.1 c.2.2.2.1)).trans (mem_cl.1 c.2.2.2.2)
      rw [ite_eq_left c', mul_one]
    · simp [h]
  have e2 : ∀ m : Sym2 S → ℕ, (if cl y m ∈ 𝒟 then 1 else 0 : ℝ≥0∞) = (if cl y m ∈ 𝒟 then 1 else 0) * if con (pos univ m) y u then 1 else 0 := fun m => by
    by_cases h : cl y m ∈ 𝒟
    · rw [ite_eq_left (mem_cl.1 ((mem m).1 h).2.2.1), mul_one]
    · simp [h]
  have t1 : ∀ A C : S → ZMod 2, ep K A C (fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0) = ep K (A + (dl v + dl k)) (C + (dl v + dl k)) fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0 := fun A C => by
    have t := tog K v k A C fun m => if cl y m ∈ 𝒟 then 1 else 0
    simp only [← e1] at t; exact t
  have t2 : ∀ A C : S → ZMod 2, ep K A C (fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0) = ep K (A + (dl y + dl u)) (C + (dl y + dl u)) fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0 := fun A C => by
    have t := tog K y u A C fun m => if cl y m ∈ 𝒟 then 1 else 0
    simp only [← e2] at t; exact t
  rw [t1, t2, show (dl y + dl g + (dl u + dl v + (dl k + dl l)) + (dl v + dl k) + (dl y + dl u) : S → ZMod 2) = dl l + dl g by
    have : (dl y + dl g + (dl u + dl v + (dl k + dl l)) + (dl v + dl k) + (dl y + dl u) : S → ZMod 2) = (dl y + dl y) + (dl u + dl u) + (dl v + dl v) + (dl k + dl k) + (dl l + dl g) := by abel
    rw [this]; simp only [two, zero_add]]
  have o : ep K (dl l + dl g) (0 + (dl v + dl k) + (dl y + dl u)) (fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0)
      ≤ cr K (dl l + dl g) * ep K 0 (0 + (dl v + dl k) + (dl y + dl u)) (fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0) := by
    have e : ∀ m : Sym2 S → ℕ, (if cl y m ∈ 𝒟 then (1:ℝ≥0∞) else 0) = ∑ T ∈ 𝒟, if cl y m = T then 1 else 0 := fun m => by rw [sum_ite_eq]
    simp only [e]
    rw [ep_sum, ep_sum, mul_sum]
    refine sum_le_sum fun T hT => ?_
    have h := (mem_filter.1 hT).2
    rw [ep_off K y (Or.inl (zero2 h.2.1 h.1)), mul_comm]
    gcongr; exact cT_le K T _
  refine o.trans ?_
  rw [t2 0, zero_add, zero_add, add_assoc, two, add_zero]
  have p : ep K (dl y + dl u) (dl v + dl k) (fun n n' => if cl y (n + n') ∈ 𝒟 then 1 else 0) ≤ G0 K g (dl v + dl k) * tr K g y u := by
    calc _ ≤ ep K (dl y + dl u) (dl v + dl k) (fun n n' => if cls {g} (n + n') ∈ ({T | y ∉ T ∧ v ∉ T} : Finset (Finset S)) then 1 else 0) := by
          refine ep_mono K fun n n' _ _ => ?_
          by_cases h : cl y (n + n') ∈ 𝒟
          · have c := (mem _).1 h
            rw [ite_eq_left h, ite_eq_left]
            rw [← cl_eq_cls]
            simp only [mem_filter, mem_univ, true_and, mem_cl]
            exact ⟨fun q => c.1 (mem_cl.2 (con_symm q)), fun q => c.1 (mem_cl.2 ((mem_cl.1 c.2.2.2.1).trans (con_symm q)))⟩
          · rw [ite_eq_right h]; exact zero_le
      _ = _ := ep_dep K {g} _ (fun T hT => by rw [add_comm]; exact good_pair (mem_filter.1 hT).2.1 u) (fun T hT => by rw [add_comm]; exact good_pair (mem_filter.1 hT).2.2 k) fun _ => 1
      _ ≤ _ := by
          rw [tr_dep, ← ep_mulc]
          refine ep_mono K fun n n' _ _ => ?_
          rw [← cl_eq_cls]
          by_cases h : y ∈ cl g (n + n')
          · simp [h]
          · rw [ite_eq_right h]
            split_ifs
            · rw [one_mul, mul_comm]; gcongr; exact cT_G0 K g (cl_self g _) _
            · exact zero_le
  calc _ ≤ cr K (dl l + dl g) * (G0 K g (dl v + dl k) * tr K g y u) := mul_le_mul_right p _
    _ = _ := by ring

open Classical in
/-- **The truncated function of one spin and two pairs.** -/
theorem tri_le (y u v k l : S) : Tg K g y (dl u + dl v + (dl k + dl l)) ≤ Tg K g y (dl u + dl v) * cr K (dl k + dl l) + Tg K g y (dl k + dl l) * cr K (dl u + dl v)
    + 2 * (tr K g y u * (G0 K g (dl v + dl k) * cr K (dl l + dl g) + G0 K g (dl v + dl l) * cr K (dl k + dl g))
      + tr K g y v * (G0 K g (dl u + dl k) * cr K (dl l + dl g) + G0 K g (dl u + dl l) * cr K (dl k + dl g))
      + tr K g y k * (G0 K g (dl l + dl u) * cr K (dl v + dl g) + G0 K g (dl l + dl v) * cr K (dl u + dl g))
      + tr K g y l * (G0 K g (dl k + dl u) * cr K (dl v + dl g) + G0 K g (dl k + dl v) * cr K (dl u + dl g))) := by
  set D : S → ZMod 2 := dl y + dl g + (dl u + dl v + (dl k + dl l)) with hD
  have q1 := single_le K g y u v k l
  have q2 := single_le K g y v u k l
  have q3 := single_le K g y k l u v
  have q4 := single_le K g y l k u v
  have r1 := triple_le K g y u v k l
  have r2 := triple_le K g y u v l k
  have r3 := triple_le K g y k l u v
  have r4 := triple_le K g y k l v u
  rw [show (dl y + dl g + (dl v + dl u + (dl k + dl l)) : S → ZMod 2) = D by rw [hD]; abel] at q2
  rw [show (dl y + dl g + (dl k + dl l + (dl u + dl v)) : S → ZMod 2) = D by rw [hD]; abel] at q3 r3
  rw [show (dl y + dl g + (dl l + dl k + (dl u + dl v)) : S → ZMod 2) = D by rw [hD]; abel] at q4
  rw [show (dl y + dl g + (dl u + dl v + (dl l + dl k)) : S → ZMod 2) = D by rw [hD]; abel] at r2
  rw [show (dl y + dl g + (dl k + dl l + (dl v + dl u)) : S → ZMod 2) = D by rw [hD]; abel] at r4
  rw [← hD] at q1 r1
  -- the two halves of `Tg`
  have half : ∀ u v : S, ep K (dl y + dl g + (dl u + dl v)) 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ v ∉ T} : Finset (Finset S)) then 1 else 0)
      + ep K (dl y + dl g + (dl v + dl u)) 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ u ∉ T} : Finset (Finset S)) then 1 else 0) ≤ Tg K g y (dl u + dl v) := fun u v => by
    rw [add_comm (dl v) (dl u), ← ep_add]
    refine ep_mono K fun n n' h1 h2 => ?_
    have ev := parity4 (y := y) h1 h2
    simp only [Pi.add_apply, sum_add_distrib, dl_sum, cl_self, ite_true] at ev
    simp only [mem_filter, mem_univ, true_and, ← mem_cl]
    by_cases a : g ∈ cl y (n + n') <;> by_cases b : u ∈ cl y (n + n') <;> by_cases c : v ∈ cl y (n + n') <;> simp [a, b, c] at ev ⊢
  have h1 := mul_le_mul_left (half u v) (cr K (dl k + dl l))
  have h2 := mul_le_mul_left (half k l) (cr K (dl u + dl v))
  have cov : Tg K g y (dl u + dl v + (dl k + dl l)) ≤
      ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ v ∉ T ∧ k ∉ T ∧ l ∉ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ u ∉ T ∧ k ∉ T ∧ l ∉ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ l ∉ T ∧ u ∉ T ∧ v ∉ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ k ∉ T ∧ u ∉ T ∧ v ∉ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ l ∉ T ∧ u ∈ T ∧ v ∈ T ∧ k ∈ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ k ∉ T ∧ u ∈ T ∧ v ∈ T ∧ l ∈ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ v ∉ T ∧ k ∈ T ∧ l ∈ T ∧ u ∈ T} : Finset (Finset S)) then 1 else 0)
      + ep K D 0 (fun n n' => if cl y (n + n') ∈ ({T | g ∉ T ∧ u ∉ T ∧ k ∈ T ∧ l ∈ T ∧ v ∈ T} : Finset (Finset S)) then 1 else 0) := by
    simp only [← ep_add]
    refine ep_mono K fun n n' h1 h2 => ?_
    have ev := parity4 (y := y) h1 h2
    simp only [Pi.add_apply, sum_add_distrib, dl_sum, cl_self, ite_true] at ev
    simp only [mem_filter, mem_univ, true_and, ← mem_cl]
    by_cases a : g ∈ cl y (n + n')
    · simp [a]
    by_cases b : u ∈ cl y (n + n') <;> by_cases c : v ∈ cl y (n + n') <;> by_cases d : k ∈ cl y (n + n') <;> by_cases e : l ∈ cl y (n + n') <;> simp [a, b, c, d, e] at ev ⊢
    all_goals exact absurd ev (by decide)
  refine cov.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add q1 q2) q3) q4) r1) r2) r3) r4).trans ?_)
  rw [add_mul] at h1 h2
  have e : ∀ {a b c d x y z w p q r s : ℝ≥0∞}, a * (x + y) + b * (p + q) + c * (z + w) + d * (r + s) + (a * x + a * y + c * z + c * w)
      ≤ 2 * (a * (x + y) + b * (p + q) + c * (z + w) + d * (r + s)) := fun {a b c d x y z w p q r s} => by
    rw [two_mul]
    refine add_le_add le_rfl ?_
    calc _ = a * (x + y) + 0 + c * (z + w) + 0 := by ring
      _ ≤ _ := by gcongr <;> exact zero_le
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h1 h2) e)
  ring

open Classical in
/-- **Two sites in the cluster**, which does not meet the field. -/
theorem two_vis (o x u k : S) : ep K (dl o + dl x) 0 (fun n n' => (if con (pos univ (n + n')) o g then 0 else 1) * ((if con (pos univ (n + n')) o u then 1 else 0) * if con (pos univ (n + n')) o k then 1 else 0))
    ≤ G0 K g (dl o + dl k) * G0 K g (dl k + dl u) * G0 K g (dl u + dl x) + G0 K g (dl o + dl u) * (G0 K g (dl u + dl k) * G0 K g (dl k + dl x)) := by
  -- the sources at `u`
  set R := ep K (dl o + dl u) (dl u + dl x) (fun n n' => (if con (pos univ (n + n')) u g then 0 else 1) * if con (pos univ (n + n')) u k then 1 else 0) with hR
  have s1 : ep K (dl o + dl x) 0 (fun n n' => (if con (pos univ (n + n')) o g then 0 else 1) * ((if con (pos univ (n + n')) o u then 1 else 0) * if con (pos univ (n + n')) o k then 1 else 0)) ≤ R := by
    have t := tog K o u (dl o + dl x) 0 fun m => (if con (pos univ m) u g then 0 else 1) * if con (pos univ m) u k then 1 else 0
    have e : ∀ m : Sym2 S → ℕ, ((if con (pos univ m) o g then 0 else 1) * ((if con (pos univ m) o u then 1 else 0) * if con (pos univ m) o k then 1 else 0) : ℝ≥0∞)
        = ((if con (pos univ m) u g then 0 else 1) * if con (pos univ m) u k then 1 else 0) * if con (pos univ m) o u then 1 else 0 := fun m => by
      by_cases h : con (pos univ m) o u
      · have a : ∀ v, con (pos univ m) o v ↔ con (pos univ m) u v := fun v => ⟨fun q => (con_symm h).trans q, fun q => h.trans q⟩
        simp [h, a]
      · simp [h]
    simp only [e]
    rw [t, show (dl o + dl x + (dl o + dl u) : S → ZMod 2) = dl u + dl x by
      have : (dl o + dl x + (dl o + dl u) : S → ZMod 2) = (dl o + dl o) + (dl u + dl x) := by abel
      rw [this, two, zero_add], zero_add, ep_comm K _ _ fun m => ((if con (pos univ m) u g then 0 else 1) * if con (pos univ m) u k then 1 else 0) * if con (pos univ m) o u then 1 else 0]
    exact ep_mono K fun _ _ _ _ => mul_le_of_le_one_right' (by split_ifs <;> simp)
  refine s1.trans ?_
  -- the clusters of `{g}` and `{g, k}`
  let Φ : Finset S → (S → ZMod 2) → (S → ZMod 2) → ℝ≥0∞ := fun W A C => ep K A C fun n n' => if cls W (n + n') ∈ ({T | u ∉ T} : Finset (Finset S)) then 1 else 0
  have spl : ∀ A C, ep K A C (fun n n' => (if con (pos univ (n + n')) u g then 0 else 1) * if con (pos univ (n + n')) u k then 1 else 0) + Φ {g, k} A C = Φ {g} A C := fun A C => by
    simp only [Φ]
    rw [← ep_add]
    refine ep_congr K fun n n' _ _ => ?_
    have a : ∀ v, con (pos univ (n + n')) v u ↔ con (pos univ (n + n')) u v := fun v => ⟨con_symm, con_symm⟩
    simp only [mem_filter, mem_univ, true_and, mem_cls, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, a]
    by_cases h1 : con (pos univ (n + n')) u g <;> by_cases h2 : con (pos univ (n + n')) u k <;> simp [h1, h2]
  let a : (S → ZMod 2) → Finset S → ℝ≥0∞ := fun A T => if u ∈ T then 0 else cT K T A
  have gd : ∀ v : S, ∀ T ∈ ({T | u ∉ T} : Finset (Finset S)), Good T (dl v + dl u) := fun v T hT => good_pair (mem_filter.1 hT).2 v
  have dep : ∀ W, ∀ A C : S → ZMod 2, (∀ T ∈ ({T | u ∉ T} : Finset (Finset S)), Good T A) → (∀ T ∈ ({T | u ∉ T} : Finset (Finset S)), Good T C) →
      Φ W A C = ep K 0 0 fun n n' => a A (cls W (n + n')) * a C (cls W (n + n')) := fun W A C hA hC => by
    refine (ep_dep K W _ hA hC fun _ => 1).trans ?_
    congr 1; funext n n'
    by_cases h : u ∈ cls W (n + n') <;> simp [a, h]
  have hA := gd o
  have hC := gd x
  rw [add_comm (dl x) (dl u)] at hC
  have h0 : ∀ T ∈ ({T | u ∉ T} : Finset (Finset S)), Good T (0 : S → ZMod 2) := fun T _ => good_zero T
  set A : S → ZMod 2 := dl o + dl u with eA
  set C : S → ZMod 2 := dl u + dl x with eC
  have a_le : ∀ (B : S → ZMod 2) {T : Finset S}, g ∈ T → a B T ≤ G0 K g B := fun B T hT => by
    simp only [a]; split_ifs
    · exact zero_le
    · exact cT_G0 K g hT B
  have a_mono : ∀ (B : S → ZMod 2) {T T' : Finset S}, T ⊆ T' → a B T' ≤ a B T := fun B T T' hT => by
    simp only [a]
    by_cases h : u ∈ T'
    · rw [ite_eq_left h]; exact zero_le
    · rw [ite_eq_right h, ite_eq_right fun k => h (hT k)]; exact cT_anti K hT B
  have key : Φ {g} A C + Φ {g, k} A 0 * G0 K g C + G0 K g A * Φ {g, k} 0 C ≤ Φ {g, k} A C + Φ {g} A 0 * G0 K g C + G0 K g A * Φ {g} 0 C := by
    rw [dep _ _ _ hA hC, dep _ _ _ hA hC, dep _ _ _ hA h0, dep _ _ _ hA h0, dep _ _ _ h0 hC, dep _ _ _ h0 hC]
    rw [mul_comm _ (G0 K g C), mul_comm _ (G0 K g C)]
    simp only [← ep_mulc, ← ep_add]
    refine ep_mono K fun n n' _ _ => ?_
    have t1 : g ∈ cls {g} (n + n') := sub_cls _ _ (mem_singleton_self g)
    have t12 : cls {g} (n + n') ⊆ cls {g, k} (n + n') := fun v hv => by
      obtain ⟨w, hw, c⟩ := mem_cls.1 hv
      exact mem_cls.2 ⟨w, by rw [mem_singleton.1 hw]; exact mem_insert_self _ _, c⟩
    have z : ∀ (B : S → ZMod 2) T, a B T * a 0 T = a B T ∧ a 0 T * a B T = a B T := fun B T => by
      simp only [a]; split_ifs <;> simp [cT_zero]
    rw [(z A _).1, (z A _).1, (z C _).2, (z C _).2]
    obtain ⟨r, hr⟩ := exists_add_of_le (a_mono A t12)
    obtain ⟨s, hs⟩ := exists_add_of_le (a_mono C t12)
    obtain ⟨x', hx⟩ := exists_add_of_le (a_le A t1)
    obtain ⟨y', hy⟩ := exists_add_of_le (a_le C t1)
    rw [hx, hy, hr, hs]
    generalize a A (cls {g, k} (n + n')) = p
    generalize a C (cls {g, k} (n + n')) = q
    calc _ ≤ (p + r) * (q + s) + (q + s + y') * p + (p + r + x') * q + (r * y' + r * s + x' * s) := le_self_add
      _ = _ := by ring
  -- one site, by switching
  have one : ∀ v : S, ep K (dl v + dl u) 0 (fun n n' => (if con (pos univ (n + n')) u g then 0 else 1) * if con (pos univ (n + n')) u k then 1 else 0) ≤ G0 K g (dl v + dl k) * G0 K g (dl k + dl u) := fun v => by
    rw [tog K u k (dl v + dl u) 0 fun m => if con (pos univ m) u g then 0 else 1, show (dl v + dl u + (dl u + dl k) : S → ZMod 2) = dl v + dl k by
      rw [add_assoc, ← add_assoc (dl u), two, zero_add], zero_add, add_comm (dl u) (dl k)]
    have gk : ∀ v : S, ∀ T ∈ ({T | k ∉ T} : Finset (Finset S)), Good T (dl v + dl k) := fun v T hT => good_pair (mem_filter.1 hT).2 v
    calc _ ≤ ep K (dl v + dl k) (dl k + dl u) (fun n n' => if cls {g} (n + n') ∈ ({T | k ∉ T} : Finset (Finset S)) then 1 else 0) := by
          refine ep_mono K fun n n' _ _ => ?_
          by_cases h1 : con (pos univ (n + n')) u g
          · simp [h1]
          by_cases h2 : con (pos univ (n + n')) u k
          · rw [ite_eq_left (show cls {g} (n + n') ∈ ({T | k ∉ T} : Finset (Finset S)) from ?_)]
            · split_ifs <;> simp
            · simp only [mem_filter, mem_univ, true_and, mem_cls, mem_singleton, exists_eq_left]
              exact fun q => h1 (h2.trans (con_symm q))
          · simp [h2]
      _ = _ := ep_dep K {g} _ (gk v) (fun T hT => by rw [add_comm]; exact gk u T hT) fun _ => 1
      _ ≤ ep K 0 0 fun _ _ => G0 K g (dl v + dl k) * G0 K g (dl k + dl u) * 1 := by
          refine ep_mono K fun n n' _ _ => ?_
          have t1 : g ∈ cls {g} (n + n') := sub_cls _ _ (mem_singleton_self g)
          split_ifs
          · rw [one_mul, mul_one]; gcongr; exacts [cT_G0 K g t1 _, cT_G0 K g t1 _]
          · exact zero_le
      _ = _ := by rw [ep_mulc, ep_prob, mul_one]
  have o1 := one o
  have o2 := one x
  rw [ep_comm K (dl x + dl u) 0 fun m => (if con (pos univ m) u g then 0 else 1) * if con (pos univ m) u k then 1 else 0, add_comm (dl x) (dl u)] at o2
  rw [← spl A C, ← spl A 0, ← spl 0 C] at key
  have ft : ∀ W A C, Φ W A C ≠ ∞ := fun W A C => ep_top K fun _ _ => by split_ifs <;> simp
  have gt : ∀ A, G0 K g A ≠ ∞ := fun A => ne_top_of_le_ne_top (cr_top K A) (G0_le K g A)
  set P := ep K A 0 (fun n n' => (if con (pos univ (n + n')) u g then 0 else 1) * if con (pos univ (n + n')) u k then 1 else 0)
  set Q := ep K 0 C (fun n n' => (if con (pos univ (n + n')) u g then 0 else 1) * if con (pos univ (n + n')) u k then 1 else 0)
  have fin : Φ {g, k} A C + Φ {g, k} A 0 * G0 K g C + G0 K g A * Φ {g, k} 0 C ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ft _ _ _, ENNReal.mul_ne_top (ft _ _ _) (gt _)⟩, ENNReal.mul_ne_top (gt _) (ft _ _ _)⟩
  have r : R ≤ P * G0 K g C + G0 K g A * Q := by
    refine (ENNReal.add_le_add_iff_right fin).1 ?_
    calc _ = R + Φ {g, k} A C + Φ {g, k} A 0 * G0 K g C + G0 K g A * Φ {g, k} 0 C := by ring
      _ ≤ _ := key
      _ = _ := by ring
  refine r.trans (add_le_add (mul_le_mul_left o1 _) (mul_le_mul_right ?_ _))
  rw [add_comm (dl u) (dl k), add_comm (dl k) (dl x), mul_comm]
  exact o2

end field

end DSTriviality.Current
