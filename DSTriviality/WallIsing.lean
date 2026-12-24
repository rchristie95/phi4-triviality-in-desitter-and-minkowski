module

public import DSTriviality.WallGin

/-!
# The wall formula for Ising spins

Proof of `FlatTriviality.IsingWall.WallIsing`.
* `far_eq`: a backbone from `v` in the upper half to `θy` has a first wall bond, so the sum over pieces gives the whole correlation.
* `near_eq`: for the target `y` the sum over pieces gives the currents whose backbone uses a wall bond.
* `stay`: if the backbone uses no wall bond, `x` and `y` are connected in the upper half.
* `in_half`: the switching lemma for the upper half.
-/

@[expose] public section

open Finset
open scoped NNReal ENNReal
open DSTriviality DSTriviality.GS DSTriviality.Current

namespace FlatTriviality.IsingWall

section conv
variable {V : Type} [Fintype V] [DecidableEq V] {k : Sym2 V → ℝ≥0}

lemma isingSum_pair (R : Finset (Sym2 V)) (f : (V → ZMod 2) → ℝ) :
    isingSum k R f = ∑ s, f s * Real.exp (PhiFour.pair (fun a b => (kl k R s(a, b) : ℝ)) fun a => sg (s a)) := by
  unfold isingSum PhiFour.pair
  refine sum_congr rfl fun s _ => ?_
  congr 3
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change _ = ((kl k R s(u, v) : ℝ≥0) : ℝ) * spin (s u) * spin (s v)
  by_cases h : s(u, v) ∈ R <;> simp [kl, h]

lemma isingSum_eq (h : ∀ v, k s(v, v) = 0) (R : Finset (Sym2 V)) (f : (V → ZMod 2) → ℝ) : isingSum k R f = ∑ s, f s * ∏ e ∈ Rᶜ, Real.exp (k e * chi (inc e) s) := by
  rw [isingSum_pair]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [pair_edges (kl k R) (fun v => by unfold kl; split_ifs <;> simp [h]) s,
    ← prod_compl_mul_prod R, prod_congr rfl fun e he => by rw [show kl k R e = k e from if_neg (mem_compl.1 he)],
    prod_congr (s₁ := R) rfl fun e he => by rw [show kl k R e = 0 from if_pos he, NNReal.coe_zero, zero_mul, Real.exp_zero], prod_const_one, mul_one]

lemma isingSum_one (h : ∀ v, k s(v, v) = 0) (R : Finset (Sym2 V)) : isingSum k R (fun _ => 1) = isum inc k R 0 := by
  rw [isingSum_eq h]; unfold isum
  exact sum_congr rfl fun s _ => by simp [chi, sg]

lemma isingSum_two (h : ∀ v, k s(v, v) = 0) (R : Finset (Sym2 V)) (x y : V) : isingSum k R (fun s => spin (s x) * spin (s y)) = isum inc k R (dl x + dl y) := by
  rw [isingSum_eq h]; unfold isum
  exact sum_congr rfl fun s _ => by rw [chi_add, chi_dl, chi_dl]; rfl

lemma isum_pos (R : Finset (Sym2 V)) : 0 < isum inc k R 0 := by
  unfold isum
  refine sum_pos (fun s _ => ?_) univ_nonempty
  have : chi (0 : V → ZMod 2) s = 1 := by simp [chi, sg]
  rw [this, one_mul]
  exact prod_pos fun e _ => Real.exp_pos _

/-- No unexamined bond at a source. -/
lemma isum_stop {R : Finset (Sym2 V)} {v w : V} (hv : v ≠ w) (hu : ∀ u, s(v, u) ∈ R) : isum inc k R (dl v + dl w) = 0 := by
  have z : Z inc k R (dl v + dl w) = 0 := by
    refine tsum_eq_zero_iff.2 fun n => ite_eq_right fun ⟨h0, hs⟩ => ?_
    have e1 := congrFun hs v
    rw [src_zero fun e he => by
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 he
      exact h0 _ (hu u)] at e1
    simp [dl, hv] at e1
  obtain ⟨p, q⟩ := ising_eq inc k R (dl v + dl w)
  rw [q, ENNReal.ofReal_eq_zero] at z
  have c : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have := (div_le_iff₀ c).1 z
  rw [zero_mul] at this
  exact le_antisymm this p

lemma order_rule {nx : V → Finset (Sym2 V) → Option V} (h : Order nx) : Rule nx := ⟨h.new, h.stop⟩

/-- Such an order exists. -/
lemma order_exists (V : Type) [Fintype V] [DecidableEq V] : ∃ nx : V → Finset (Sym2 V) → Option V, Order nx := by
  classical
  refine ⟨fun v R => if h : ∃ u, s(v, u) ∉ R then some h.choose else none, fun v R u e => ?_, fun v R e u => ?_⟩
  · by_cases h : ∃ u, s(v, u) ∉ R
    · simp only [h, dite_true, Option.some.injEq] at e
      exact e ▸ h.choose_spec
    · simp [h] at e
  · by_contra q
    simp [show ∃ u, s(v, u) ∉ R from ⟨u, q⟩] at e

/-- The two descriptions of the sources. -/
lemma sources_src (n : Sym2 V → ℕ) (v : V) : src inc n v = ((∑ u with u ≠ v, n s(v, u) : ℕ) : ZMod 2) := by
  rw [src_apply, Nat.cast_sum]
  have e : ∑ e : Sym2 V, n e • inc e v = ∑ e with v ∈ e, n e • inc e v := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by split_ifs with h; · rfl
                                      · rw [inc_off h, smul_zero]
  have im : (univ.filter fun e : Sym2 V => v ∈ e) = univ.image fun u => s(v, u) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_image, Sym2.mem_iff_exists, eq_comm]
  rw [e, im, sum_image fun a _ b _ h => Sym2.congr_right.1 h, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [inc_mk]
  by_cases h : u = v
  · subst h; rw [Current.two]; simp
  · simp [dl, h, Ne.symm h, Pi.single_apply]

lemma sources_iff (n : Sym2 V → ℕ) (T : Finset V) : Sources n T ↔ src inc n = ∑ x ∈ T, dl x := by
  unfold Sources
  rw [funext_iff]
  refine forall_congr' fun v => ?_
  rw [sources_src, ← ZMod.natCast_eq_one_iff_odd]
  have : (∑ x ∈ T, dl x : V → ZMod 2) v = if v ∈ T then 1 else 0 := by
    rw [Finset.sum_apply]
    simp [dl, Pi.single_apply]
  rw [this]
  have t : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  split_ifs with h
  · simp [h]
  · rcases t ((∑ u with u ≠ v, n s(v, u) : ℕ) : ZMod 2) with a | a <;> rw [a] <;> simp [h]

lemma wtI_w (n : Sym2 V → ℕ) : wtI k n = (w k n).toReal := by
  unfold wtI w
  rw [ENNReal.coe_toReal, NNReal.coe_prod]
  exact prod_congr rfl fun e _ => by push_cast; rfl

lemma w_top (n : Sym2 V → ℕ) : w k n ≠ ∞ := ENNReal.coe_ne_top

lemma ZP_le (R : Finset (Sym2 V)) (A : V → ZMod 2) (φ : (Sym2 V → ℕ) → Prop) : ZP k R A φ ≤ Z inc k R A := by
  classical
  unfold ZP Z
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs <;> simp

lemma ZP_top (R : Finset (Sym2 V)) (A : V → ZMod 2) (φ : (Sym2 V → ℕ) → Prop) : ZP k R A φ ≠ ∞ := ne_top_of_le_ne_top (Z_ne_top inc k R A) (ZP_le R A φ)

end conv

variable {S : Type} [Fintype S] [DecidableEq S] {k : Sym2 (S ⊕ S) → ℝ≥0} {nx : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Option (S ⊕ S)}

lemma left_of {u : S ⊕ S} (h : ¬ u.isRight = true) : ∃ b, u = .inl b := by
  rcases u with b | b
  · exact ⟨b, rfl⟩
  · exact absurd rfl h

/-- Pieces are additive in the last factor. -/
lemma pieces_lin (y : S) (g₁ g₂ g : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Bool → ℝ) (c : ℝ) (h : ∀ u R b, g u R b = c * (g₁ u R b - g₂ u R b)) (m : ℕ) (v : S ⊕ S) (R : Finset (Sym2 (S ⊕ S))) (b : Bool) :
    pieces nx k y g m v R b = c * (pieces nx k y g₁ m v R b - pieces nx k y g₂ m v R b) := by
  induction m generalizing v R b with
  | zero => simp [pieces]
  | succ m ih =>
    simp only [pieces]
    rcases nx v R with _ | u
    · simp
    · simp only [ih, h]
      split_ifs <;> ring

/-- The target `θy`. -/
lemma far_eq (hr : Order nx) (y : S) (m : ℕ) (a : S) (R : Finset (Sym2 (S ⊕ S))) (b : Bool) (hm : Rᶜ.card ≤ m) :
    pieces nx k y (fun u R _ => isum inc k R (dl u + dl (.inr y))) m (.inl a) R b = isum inc k R (dl (.inl a) + dl (.inr y)) := by
  have ne : ∀ a : S, (Sum.inl a : S ⊕ S) ≠ .inr y := fun a => by simp
  induction m generalizing a R b with
  | zero =>
    have : R = univ := by rwa [Nat.le_zero, card_eq_zero, compl_eq_empty_iff] at hm
    rw [isum_stop (ne a) fun u => by rw [this]; exact mem_univ _]; rfl
  | succ m ih =>
    simp only [pieces]
    rcases hx : nx (.inl a) R with _ | u
    · rw [isum_stop (ne a) (hr.stop _ _ hx)]
    · have hf := hr.new _ _ _ hx
      have hc : (insert s(.inl a, u) R)ᶜ.card ≤ m := by
        obtain ⟨j, hj⟩ : ∃ j, Rᶜ.card = j + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem (mem_compl.2 hf))
        rw [card_insert_compl hf hj]; omega
      simp only
      rw [isum_rec inc k hf, dl_move, ih a _ b hc]
      congr 2
      split_ifs with hu
      · rfl
      · obtain ⟨c, rfl⟩ := left_of hu
        exact ih c _ _ hc

/-- A piece that has visited `y` does not count. -/
lemma near_seen (y : S) (f : S ⊕ S → Finset (Sym2 (S ⊕ S)) → ℝ) (m : ℕ) (v : S ⊕ S) (R : Finset (Sym2 (S ⊕ S))) :
    pieces nx k y (fun u R b => if b then 0 else f u R) m v R true = 0 := by
  induction m generalizing v R with
  | zero => rfl
  | succ m ih =>
    simp only [pieces]
    rcases nx v R with _ | u
    · rfl
    · simp [ih]

/-- The event reads unexamined bonds only. -/
lemma cross_loc (hr : Order nx) (y : S) (m : ℕ) (v : S ⊕ S) (R : Finset (Sym2 (S ⊕ S))) {n n' : Sym2 (S ⊕ S) → ℕ} (h : ∀ e ∉ R, n e = n' e) :
    crosses nx y n m v R ↔ crosses nx y n' m v R := by
  induction m generalizing v R with
  | zero => rfl
  | succ m ih =>
    simp only [crosses]
    rcases hx : nx v R with _ | u
    · rfl
    · simp only
      have i := fun w => ih w (insert s(v, u) R) fun e he => h e fun q => he (mem_insert_of_mem q)
      rw [h _ (hr.new _ _ _ hx), i v, i u]

/-- The target `y`. -/
lemma near_eq (hr : Order nx) (y : S) (m : ℕ) (a : S) (hy : a ≠ y) (R : Finset (Sym2 (S ⊕ S))) :
    pieces nx k y (fun u R b => if b then 0 else isum inc k R (dl u + dl (.inl y))) m (.inl a) R false
      = 2 ^ Fintype.card (S ⊕ S) * (ZP k R (dl (.inl a) + dl (.inl y)) fun n => crosses nx y n m (.inl a) R).toReal := by
  have c2 : (0 : ℝ) < 2 ^ Fintype.card (S ⊕ S) := by positivity
  induction m generalizing a R with
  | zero =>
    have z : (ZP k R (dl (.inl a) + dl (.inl y)) fun n => crosses nx y n 0 (.inl a) R) = 0 := ZP_false k R _
    rw [z]; simp [pieces]
  | succ m ih =>
    have ny : (Sum.inl a : S ⊕ S) ≠ .inl y := fun q => hy (Sum.inl_injective q)
    simp only [pieces]
    rcases hx : nx (.inl a) R with _ | u
    · rw [ZP_congr k R _ (ψ' := fun _ => False) fun n => by simp [crosses, hx], ZP_false]
      simp
    · have hf := hr.new _ _ _ hx
      have up : ∀ (n : Sym2 (S ⊕ S) → ℕ) (j : ℕ), ∀ e ∉ insert s(Sum.inl a, u) R, Function.update n s(Sum.inl a, u) j e = n e := fun n j e he =>
        Function.update_of_ne (fun q => he (by rw [q]; exact mem_insert_self _ _)) _ _
      rw [ZP_rec k hf _ (a := fun n => crosses nx y n m (.inl a) (insert s(.inl a, u) R)) (b := fun n => u.isRight = true ∨ crosses nx y n m u (insert s(.inl a, u) R)) fun n j _ => by
        simp only [crosses, hx, Function.update_self, ne_eq, ny, not_false_eq_true, true_and, cross_loc hr y m _ _ (up n j)]]
      rw [dl_move, ENNReal.toReal_add (ENNReal.mul_ne_top (by rw [(ev_eq _).1]; exact ENNReal.ofReal_ne_top) (ZP_top _ _ _)) (ENNReal.mul_ne_top (by rw [(ev_eq _).2]; exact ENNReal.ofReal_ne_top) (ZP_top _ _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, (ev_eq _).1, (ev_eq _).2, ENNReal.toReal_ofReal (Real.cosh_pos _).le, ENNReal.toReal_ofReal (Real.sinh_nonneg_iff.2 (NNReal.coe_nonneg _))]
      simp only
      rw [ih a hy]
      have last : (if u.isRight = true then (if false = true then 0 else isum inc k (insert s(.inl a, u) R) (dl u + dl (.inl y)))
          else pieces nx k y (fun u R b => if b = true then 0 else isum inc k R (dl u + dl (.inl y))) m u (insert s(.inl a, u) R) (false || decide (u = .inl y)))
          = 2 ^ Fintype.card (S ⊕ S) * (ZP k (insert s(.inl a, u) R) (dl u + dl (.inl y)) fun n => u.isRight = true ∨ crosses nx y n m u (insert s(.inl a, u) R)).toReal := by
        split_ifs with hu q
        · exact absurd q (by simp)
        · rw [ZP_congr k _ _ (ψ' := fun _ => True) fun n => by simp [hu], ZP_true, (ising_eq inc k _ _).2, ENNReal.toReal_ofReal (div_nonneg (ising_eq inc k _ _).1 c2.le)]
          field_simp
        · obtain ⟨c, rfl⟩ := left_of hu
          rw [ZP_congr k _ _ (ψ' := fun n => crosses nx y n m (.inl c) (insert s(.inl a, .inl c) R)) fun n => by simp]
          by_cases hc : c = y
          · subst hc
            rw [ZP_congr k _ _ (ψ' := fun _ => False) fun n => by cases m <;> simp [crosses], ZP_false]
            have d : (false || decide ((Sum.inl c : S ⊕ S) = .inl c)) = true := by simp
            have nz := near_seen (k := k) (nx := nx) c (fun u R => isum inc k R (dl u + dl (.inl c))) m (.inl c) (insert s(.inl a, .inl c) R)
            rw [d, ENNReal.toReal_zero, mul_zero]
            exact nz
          · have : decide ((Sum.inl c : S ⊕ S) = .inl y) = false := decide_eq_false fun q => hc (Sum.inl_injective q)
            rw [this, Bool.or_false]
            exact ih c hc _
      rw [last]
      ring

/-- A backbone without a wall bond connects its ends in the upper half. -/
lemma stay (hr : Order nx) (y : S) (n : Sym2 (S ⊕ S) → ℕ) (m : ℕ) (a : S) (R : Finset (Sym2 (S ⊕ S))) (hm : Rᶜ.card ≤ m)
    (hs : src inc (fun e => if e ∈ R then 0 else n e) = dl (.inl a) + dl (.inl y)) (hn : ¬ crosses nx y n m (.inl a) R) : joined n a y := by
  have stop : ∀ (a : S) (R : Finset (Sym2 (S ⊕ S))), (∀ u, s(Sum.inl a, u) ∈ R) → src inc (fun e => if e ∈ R then 0 else n e) = dl (.inl a) + dl (.inl y) → a = y := fun a R hu hs => by
    by_contra hv
    have e1 := congrFun hs (.inl a)
    rw [src_zero fun e he => by
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 he
      exact if_pos (hu u)] at e1
    simp [dl, hv] at e1
  induction m generalizing a R with
  | zero =>
    have : R = univ := by rwa [Nat.le_zero, card_eq_zero, compl_eq_empty_iff] at hm
    rw [stop a R (fun u => by rw [this]; exact mem_univ _) hs]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    by_cases hy : a = y
    · rw [hy]; exact Relation.ReflTransGen.refl
    rcases hx : nx (.inl a) R with _ | u
    · exact absurd (stop a R (hr.stop _ _ hx) hs) hy
    · have hf := hr.new _ _ _ hx
      have hc : (insert s(.inl a, u) R)ᶜ.card ≤ m := by
        obtain ⟨j, hj⟩ : ∃ j, Rᶜ.card = j + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem (mem_compl.2 hf))
        rw [card_insert_compl hf hj]; omega
      have ny : (Sum.inl a : S ⊕ S) ≠ .inl y := fun q => hy (Sum.inl_injective q)
      simp only [crosses, hx, ne_eq, ny, not_false_eq_true, true_and] at hn
      have e : (fun e => if e ∈ R then 0 else n e) = Function.update (fun e => if e ∈ insert s(.inl a, u) R then 0 else n e) s(.inl a, u) (n s(.inl a, u)) := by
        ext e
        by_cases h : e = s(.inl a, u)
        · subst h; simp [hf]
        · simp [h]
      rw [e, src_update inc _ _ (by simp)] at hs
      by_cases hk : Even (n s(.inl a, u))
      · rw [if_pos hk] at hn
        rw [if_pos hk, add_zero] at hs
        exact ih a _ hc hs hn
      · rw [if_neg hk] at hn
        rw [if_neg hk, mv, dl_move] at hs
        push Not at hn
        obtain ⟨b, rfl⟩ := left_of hn.1
        exact Relation.ReflTransGen.head (fun q => hk (by rw [q]; exact Even.zero)) (ih b _ hc hs hn.2)

/-! ### The switching lemma for the upper half -/

lemma mem_outer {e : Sym2 (S ⊕ S)} : e ∈ outer S ↔ ∃ v : S, Sum.inr v ∈ e := by simp [outer]

lemma joined_cut {m : Sym2 (S ⊕ S) → ℕ} {x y : S} : Cut inc (outer S) ∅ (dl (.inl x) + dl (.inl y)) m ↔ joined m x y := by
  constructor
  · rintro ⟨j, h1, h2, h3, -⟩
    have P : ∀ w, con (pos univ j) (.inl x) w → ∃ b : S, w = .inl b ∧ joined m x b := fun w hw => by
      induction hw with
      | refl => exact ⟨x, rfl, Relation.ReflTransGen.refl⟩
      | @tail b c _ hb ih =>
        obtain ⟨b, rfl, ih⟩ := ih
        have jb : j s(Sum.inl b, c) ≠ 0 := mem_pos.1 hb
        rcases c with c | c
        · exact ⟨c, rfl, ih.tail fun q => jb (Nat.le_zero.1 (q ▸ h1 _))⟩
        · exact absurd (h3 _ (mem_outer.2 ⟨c, Sym2.mem_mk_right _ _⟩)) jb
    obtain ⟨b, e, h⟩ := P _ (cut_con (fun _ => le_rfl) h2)
    rwa [Sum.inl_injective e]
  · intro h
    refine con_cut (H := (outer S)ᶜ) (fun e he q => mem_compl.1 q he) (Relation.ReflTransGen.lift (p := fun a b => s(a, b) ∈ pos (outer S)ᶜ m) Sum.inl (fun a b hab => ?_) _ _ h)
    refine mem_filter.2 ⟨mem_compl.2 fun q => ?_, hab⟩
    obtain ⟨v, hv⟩ := mem_outer.1 q
    simp at hv

lemma joined_mono {n m : Sym2 (S ⊕ S) → ℕ} (h : ∀ e, n e ≤ m e) {x y : S} (c : joined n x y) : joined m x y :=
  Relation.ReflTransGen.mono (r := fun a b : S => n s(.inl a, .inl b) ≠ 0) (fun a b (hab : n s(.inl a, .inl b) ≠ 0) (q : m s(.inl a, .inl b) = 0) => hab (Nat.le_zero.1 ((h _).trans q.le))) _ _ c

section pairs
variable {V : Type} [Fintype V] [DecidableEq V] (K : Sym2 V → ℝ≥0)

lemma pr_same {A C : V → ZMod 2} {Ψ Ψ' : (Sym2 V → ℕ) → (Sym2 V → ℕ) → ℝ≥0∞} (h : ∀ n n', src inc n = A → src inc n' = C → Ψ n n' = Ψ' n n') : pr inc K A C Ψ = pr inc K A C Ψ' := by
  unfold pr
  refine tsum_congr fun p => ?_
  by_cases j : src inc p.1 = A ∧ src inc p.2 = C
  · rw [h _ _ j.1 j.2]
  · simp [j]

lemma pr_plus (A C : V → ZMod 2) (Ψ Ψ' : (Sym2 V → ℕ) → (Sym2 V → ℕ) → ℝ≥0∞) : pr inc K A C (fun n n' => Ψ n n' + Ψ' n n') = pr inc K A C Ψ + pr inc K A C Ψ' := by
  unfold pr
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun p => by ring

open Classical in
lemma pr_times (R : Finset (Sym2 V)) (A C : V → ZMod 2) (φ : (Sym2 V → ℕ) → Prop) :
    pr inc K A C (fun n n' => off R n * if φ n' then 1 else 0) = Z inc K R A * ZP K ∅ C φ := by
  unfold pr Z ZP
  rw [mul_tsum2]
  refine tsum_congr fun p => ?_
  unfold off
  by_cases h1 : ∀ e ∈ R, p.1 e = 0 <;> by_cases h2 : src inc p.1 = A <;> by_cases h3 : src inc p.2 = C <;> by_cases h4 : φ p.2 <;> simp [h1, h2, h3, h4]

open Classical in
lemma ZP_not (R : Finset (Sym2 V)) (A : V → ZMod 2) (φ : (Sym2 V → ℕ) → Prop) : ZP K R A φ + ZP K R A (fun n => ¬ φ n) = Z inc K R A := by
  unfold ZP Z
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  by_cases h : φ n <;> simp [h]

end pairs

open Classical in
/-- Pairs of currents whose backbone uses a wall bond, and which connect `x` and `y` in the upper half. -/
noncomputable def bsum (nx : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Option (S ⊕ S)) (k : Sym2 (S ⊕ S) → ℝ≥0) (x y : S) : ℝ≥0∞ :=
  pr inc k 0 (dl (.inl x) + dl (.inl y)) fun n n' => off (outer S) n * if joined (n + n') x y ∧ crosses nx y n' (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅ then 1 else 0

lemma in_half (hr : Order nx) (x y : S) :
    Z inc k (outer S) (dl (.inl x) + dl (.inl y)) * Z inc k ∅ 0 = bsum nx k x y
      + Z inc k (outer S) 0 * ZP k ∅ (dl (.inl x) + dl (.inl y)) fun n => ¬ crosses nx y n (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅ := by
  classical
  have sw := switch_depleted inc k (outer S) (dl (.inl x) + dl (.inl y)) 0 (dl (.inl x) + dl (.inl y)) fun _ => 1
  simp only [mul_one, Current.two, zero_add, joined_cut] at sw
  rw [← pr_off, pr_same k (Ψ' := fun n n' => off (outer S) n * if joined (n + n') x y then 1 else 0) fun n n' h _ => ?_, sw, ← pr_times]
  · unfold bsum
    rw [← pr_plus]
    refine pr_same k fun n n' _ h' => ?_
    rw [← mul_add]
    congr 1
    by_cases c : crosses nx y n' (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅
    · simp [c]
    · have := stay hr y n' _ x ∅ (card_le_univ _) (by simpa using h') c
      have j : joined (n + n') x y := joined_mono (m := n + n') (fun e => Nat.le_add_left (n' e) (n e)) this
      simp [c, j]
  · by_cases o : ∀ e ∈ outer S, n e = 0
    · have j : joined (n + n') x y := joined_cut.1 ⟨n, fun e => Nat.le_add_right _ _, h, o, by simp⟩
      rw [if_pos j, mul_one]
    · simp [off, o]

/-! ### Signs -/

lemma pieces_nonneg (hr : Order nx) (y : S) {g : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Bool → ℝ}
    (hg : ∀ w R b, (∀ e ∈ R, ∃ a : S, Sum.inl a ∈ e) → 0 ≤ g (.inr w) R b) (m : ℕ) (a : S) (R : Finset (Sym2 (S ⊕ S))) (b : Bool) (hR : ∀ e ∈ R, ∃ a : S, Sum.inl a ∈ e) :
    0 ≤ pieces nx k y g m (.inl a) R b := by
  induction m generalizing a R b with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [pieces]
    rcases nx (.inl a) R with _ | u
    · exact le_rfl
    · have hR' : ∀ e ∈ insert s(Sum.inl a, u) R, ∃ a : S, Sum.inl a ∈ e := fun e he => by
        rcases mem_insert.1 he with rfl | he
        · exact ⟨a, Sym2.mem_mk_left _ _⟩
        · exact hR e he
      refine add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih a _ _ hR')) (mul_nonneg (Real.sinh_nonneg_iff.2 (k _).2) ?_)
      split_ifs with hu
      · rcases u with c | c
        · simp at hu
        · exact hg c _ _ hR'
      · obtain ⟨c, rfl⟩ := left_of hu
        exact ih c _ _ hR'

lemma two_nonneg (h : ∀ v, k s(v, v) = 0) (R : Finset (Sym2 (S ⊕ S))) (a b : S ⊕ S) : 0 ≤ twoI k R a b := by
  unfold twoI
  rw [isingSum_two h, isingSum_one h]
  exact div_nonneg (ising_eq inc k R _).1 (isum_pos R).le

lemma mirror_le (h : ∀ v, k s(v, v) = 0) (hm : ∀ u v : S, k s(.inl u, .inl v) = k s(.inr u, .inr v)) (ho : ∀ u v : S, u ≠ v → k s(.inl u, .inr v) = 0)
    {R : Finset (Sym2 (S ⊕ S))} (hR : ∀ e ∈ R, ∃ a : S, Sum.inl a ∈ e) (w y : S) : twoI k R (.inr w) (.inl y) ≤ twoI k R (.inr w) (.inr y) := by
  unfold twoI
  refine div_le_div_of_nonneg_right ?_ (by rw [isingSum_one h]; exact (isum_pos R).le)
  rw [← sub_nonneg, isingSum_pair, isingSum_pair, ← sum_sub_distrib]
  refine (gin_mat (M := fun a b => (kl k R s(a, b) : ℝ)) (fun a b => by rw [Sym2.eq_swap]) (fun u v => NNReal.coe_nonneg _) (fun u v => ?_) (fun u v huv => ?_) w y).trans_eq
    (sum_congr rfl fun s _ => ?_)
  · have : s(Sum.inr u, Sum.inr v) ∉ R := fun q => by
      obtain ⟨a, ha⟩ := hR _ q
      simp at ha
    refine NNReal.coe_le_coe.2 ?_
    unfold kl
    rw [if_neg this, hm]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · unfold kl
    rw [ho u v huv]; simp
  · change _ = sg _ * sg _ * _ - sg _ * sg _ * _
    ring

/-! ### The theorem -/

lemma cur_real {V : Type} [Fintype V] [DecidableEq V] {k : Sym2 V → ℝ≥0} (R : Finset (Sym2 V)) {P : (Sym2 V → ℕ) → Prop} [DecidablePred P] (h : ∀ n, P n ↔ (∀ e ∈ R, n e = 0) ∧ src inc n = 0) :
    (∑' n, if P n then wtI k n else 0) = isum inc k R 0 / 2 ^ Fintype.card V := by
  have z := (ising_eq inc k R 0).2
  rw [← ENNReal.toReal_ofReal (div_nonneg (isum_pos (k := k) R).le (by positivity)), ← z]
  unfold Z
  rw [ENNReal.tsum_toReal_eq fun n => by split_ifs; exacts [w_top n, ENNReal.zero_ne_top]]
  refine tsum_congr fun n => ?_
  by_cases q : P n
  · rw [if_pos q, if_pos ((h n).1 q), wtI_w]
  · rw [if_neg q, if_neg fun j => q ((h n).2 j), ENNReal.toReal_zero]

lemma src_none {V : Type} [Fintype V] [DecidableEq V] (n : Sym2 V → ℕ) : Sources n ∅ ↔ src inc n = 0 := by rw [sources_iff, sum_empty]

lemma termB_eq (x y : S) (hxy : x ≠ y) :
    termB nx k x y = (bsum nx k x y).toReal / (isum inc k ∅ 0 / 2 ^ Fintype.card (S ⊕ S) * (isum inc k (outer S) 0 / 2 ^ Fintype.card (S ⊕ S))) := by
  classical
  unfold termB
  rw [cur_real ∅ fun n => by simp [src_none], cur_real (outer S) fun n => by rw [src_none, and_comm]]
  congr 1
  unfold bsum pr
  have fin : ∀ p : (Sym2 (S ⊕ S) → ℕ) × (Sym2 (S ⊕ S) → ℕ), w k p.1 * w k p.2 * ((if src inc p.1 = 0 ∧ src inc p.2 = dl (.inl x) + dl (.inl y) then 1 else 0)
      * (off (outer S) p.1 * if joined (p.1 + p.2) x y ∧ crosses nx y p.2 (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅ then 1 else 0)) ≠ ∞ := fun p => by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (w_top _) (w_top _)) (ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ?_ ?_))
    · split_ifs <;> simp
    · unfold off; split_ifs <;> simp
    · split_ifs <;> simp
  rw [ENNReal.tsum_toReal_eq fin, ← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p => ?_
  have so : Sources p.2 {Sum.inl x, Sum.inl y} ↔ src inc p.2 = dl (.inl x) + dl (.inl y) := by rw [sources_iff, sum_pair fun q => hxy (Sum.inl_injective q)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, so, src_none, wtI_w, off, add_comm p.2 p.1]
  by_cases h1 : src inc p.1 = 0 <;> by_cases h2 : src inc p.2 = dl (.inl x) + dl (.inl y) <;> by_cases h3 : ∀ e ∈ outer S, p.1 e = 0 <;>
    by_cases h4 : joined (p.1 + p.2) x y <;> by_cases h5 : crosses nx y p.2 (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅ <;> simp [h1, h2, h4, h5, mul_comm] <;> split_ifs <;> simp [mul_comm]

/-- **The wall formula for Ising spins.** -/
theorem wall_ising : WallIsing := by
  intro S _ _ k h0 hm ho nx hr x y hxy
  have c2 : (0 : ℝ) < 2 ^ Fintype.card (S ⊕ S) := by positivity
  have p0 := isum_pos (k := k) ∅
  have p1 := isum_pos (k := k) (outer S)
  have zr : ∀ R A, (Z inc k R A).toReal = isum inc k R A / 2 ^ Fintype.card (S ⊕ S) := fun R A => by
    rw [(ising_eq inc k R A).2, ENNReal.toReal_ofReal (div_nonneg (ising_eq inc k R A).1 c2.le)]
  refine ⟨?_, ?_, ?_⟩
  · have A : termA nx k x y = (isum inc k ∅ 0)⁻¹ * (isum inc k ∅ (dl (.inl x) + dl (.inr y))
        - 2 ^ Fintype.card (S ⊕ S) * (ZP k ∅ (dl (.inl x) + dl (.inl y)) fun n => crosses nx y n (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅).toReal) := by
      rw [← near_eq hr y _ x hxy ∅, ← far_eq (nx := nx) hr y (Fintype.card (Sym2 (S ⊕ S))) x ∅ false (card_le_univ _)]
      refine pieces_lin y _ _ _ _ (fun u R b => ?_) _ _ _ _
      have := isum_pos (k := k) R
      unfold twoI
      simp only [isingSum_one h0, isingSum_two h0]
      split_ifs <;> field_simp <;> ring
    have H := congrArg ENNReal.toReal (in_half (k := k) hr x y)
    have N := congrArg ENNReal.toReal (ZP_not k ∅ (dl (.inl x) + dl (.inl y)) fun n => crosses nx y n (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅)
    have bt : bsum nx k x y ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (Z_ne_top inc k _ _) (Z_ne_top inc k _ _)) (le_self_add.trans_eq (in_half (k := k) hr x y).symm)
    rw [ENNReal.toReal_add bt (ENNReal.mul_ne_top (Z_ne_top inc k _ _) (ZP_top _ _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul, zr, zr, zr] at H
    rw [ENNReal.toReal_add (ZP_top _ _ _) (ZP_top _ _ _), zr] at N
    rw [A, termB_eq x y hxy]
    unfold twoI
    simp only [isingSum_one h0, isingSum_two h0]
    rw [← eq_sub_iff_add_eq'] at N
    rw [N, ← sub_eq_iff_eq_add] at H
    rw [← H]
    field_simp
    ring
  · refine pieces_nonneg hr y (fun w R b hR => ?_) _ x ∅ false (by simp)
    refine mul_nonneg (by rw [isingSum_one h0, isingSum_one h0]; exact div_nonneg (isum_pos R).le p0.le) ?_
    split_ifs
    · rw [sub_zero]; exact two_nonneg h0 R _ _
    · exact sub_nonneg.2 (mirror_le h0 hm ho hR w y)
  · rw [termB_eq x y hxy]
    positivity

end FlatTriviality.IsingWall
