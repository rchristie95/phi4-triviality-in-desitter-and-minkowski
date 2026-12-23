module

public import DSTriviality.FourPoint

/-!
# A switching identity for six sources

The inequality behind the monotonicity of the four-point Ursell function in the couplings (Camia, Jiang and Newman, arXiv:2207.12247).
This is the four-point case of the proof in the erratum of Camia, Jiang and Newman (arXiv:2611.09151), written out with double currents.  For four points, the
Lebowitz and Griffiths inequalities replace the induction.

For spins `u, w` and `a, b, c, d` let `P` be the sum of `⟨σ_u σ_w σ_B⟩⟨σ_{M∖B}⟩` over the even subsets `B` of `M = {a, b, c, d}`, and `Q` the sum of `⟨σ_u σ_B⟩⟨σ_w σ_{M∖B}⟩`
over the odd ones.

* `PP_split`: `P - Q` is the contribution to `P` of the pairs of currents in which `w` is not connected to `M`.  If `w` is connected to `a`, switching the
  sources `w, a` exchanges the terms of `P` and of `Q`.
* `six_le`: given the cluster of `w`, the inequalities of Lebowitz and Griffiths off the cluster give an upper bound for `P - Q`.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

open Classical in
/-- Switching two sources that are connected. -/
lemma tog (X Y : S) (A C : S → ZMod 2) (h : (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A C (fun n n' => h (n + n') * if con (pos univ (n + n')) X Y then 1 else 0)
      = ep K (A + (dl X + dl Y)) (C + (dl X + dl Y)) (fun n n' => h (n + n') * if con (pos univ (n + n')) X Y then 1 else 0) := by
  have sw := switch_depleted inc K ∅ A C (dl X + dl Y) h
  have o : ∀ n : Sym2 S → ℕ, off ∅ n = 1 := fun n => by simp [off]
  simp only [o, one_mul] at sw
  have eq : ∀ m : Sym2 S → ℕ, con (pos univ m) X Y ↔ Cut inc ∅ ∅ (dl X + dl Y) m := fun m =>
    ⟨fun c => con_cut (H := univ) (by simp) c, fun ⟨k, k1, k2, _, _⟩ => cut_con k1 k2⟩
  unfold ep
  congr 1
  simp only [eq]
  exact sw

/-- Identities between sources. -/
macro "srcs" u:ident w:ident a:ident b:ident c:ident d:ident : tactic =>
  `(tactic| (ext x; simp only [Pi.add_apply, Pi.zero_apply]; generalize dl $u x = u'; generalize dl $w x = w'; generalize dl $a x = a'; generalize dl $b x = b'
             generalize dl $c x = c'; generalize dl $d x = d'; revert u' w' a' b' c' d'; decide))

section six
variable (u w a b c d : S)

/-- The even terms. -/
noncomputable def PP (h : (Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ep K (dl u + dl w) (dl a + dl b + (dl c + dl d)) (fun n n' => h (n + n')) + ep K (dl u + dl w + (dl a + dl b)) (dl c + dl d) (fun n n' => h (n + n'))
    + ep K (dl u + dl w + (dl a + dl c)) (dl b + dl d) (fun n n' => h (n + n')) + ep K (dl u + dl w + (dl a + dl d)) (dl b + dl c) (fun n n' => h (n + n'))
    + ep K (dl u + dl w + (dl b + dl c)) (dl a + dl d) (fun n n' => h (n + n')) + ep K (dl u + dl w + (dl b + dl d)) (dl a + dl c) (fun n n' => h (n + n'))
    + ep K (dl u + dl w + (dl c + dl d)) (dl a + dl b) (fun n n' => h (n + n')) + ep K (dl u + dl w + (dl a + dl b + (dl c + dl d))) 0 (fun n n' => h (n + n'))

/-- The odd terms. -/
noncomputable def QQ (h : (Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ep K (dl u + dl a) (dl w + dl b + (dl c + dl d)) (fun n n' => h (n + n')) + ep K (dl u + dl b) (dl w + dl a + (dl c + dl d)) (fun n n' => h (n + n'))
    + ep K (dl u + dl c) (dl w + dl a + (dl b + dl d)) (fun n n' => h (n + n')) + ep K (dl u + dl d) (dl w + dl a + (dl b + dl c)) (fun n n' => h (n + n'))
    + ep K (dl u + dl b + (dl c + dl d)) (dl w + dl a) (fun n n' => h (n + n')) + ep K (dl u + dl a + (dl c + dl d)) (dl w + dl b) (fun n n' => h (n + n'))
    + ep K (dl u + dl a + (dl b + dl d)) (dl w + dl c) (fun n n' => h (n + n')) + ep K (dl u + dl a + (dl b + dl c)) (dl w + dl d) (fun n n' => h (n + n'))

lemma PP_add (h h' : (Sym2 S → ℕ) → ℝ≥0∞) : PP K u w a b c d (fun m => h m + h' m) = PP K u w a b c d h + PP K u w a b c d h' := by
  unfold PP; simp only [ep_add]; ring

lemma QQ_add (h h' : (Sym2 S → ℕ) → ℝ≥0∞) : QQ K u w a b c d (fun m => h m + h' m) = QQ K u w a b c d h + QQ K u w a b c d h' := by
  unfold QQ; simp only [ep_add]; ring

open Classical in
lemma PQ_a (h : (Sym2 S → ℕ) → ℝ≥0∞) : PP K u w a b c d (fun m => h m * if con (pos univ m) w a then 1 else 0) = QQ K u w a b c d (fun m => h m * if con (pos univ m) w a then 1 else 0) := by
  have t := fun A C => tog K w a A C h
  unfold PP QQ
  rw [t (dl u + dl w), t (dl u + dl w + (dl a + dl b)), t (dl u + dl w + (dl a + dl c)), t (dl u + dl w + (dl a + dl d)), t (dl u + dl w + (dl b + dl c)), t (dl u + dl w + (dl b + dl d)),
    t (dl u + dl w + (dl c + dl d)), t (dl u + dl w + (dl a + dl b + (dl c + dl d)))]
  rw [show (dl u + dl w + (dl w + dl a) : S → ZMod 2) = dl u + dl a by srcs u w a b c d,
    show (dl a + dl b + (dl c + dl d) + (dl w + dl a) : S → ZMod 2) = dl w + dl b + (dl c + dl d) by srcs u w a b c d,
    show (dl u + dl w + (dl a + dl b) + (dl w + dl a) : S → ZMod 2) = dl u + dl b by srcs u w a b c d,
    show (dl c + dl d + (dl w + dl a) : S → ZMod 2) = dl w + dl a + (dl c + dl d) by srcs u w a b c d,
    show (dl u + dl w + (dl a + dl c) + (dl w + dl a) : S → ZMod 2) = dl u + dl c by srcs u w a b c d,
    show (dl b + dl d + (dl w + dl a) : S → ZMod 2) = dl w + dl a + (dl b + dl d) by srcs u w a b c d,
    show (dl u + dl w + (dl a + dl d) + (dl w + dl a) : S → ZMod 2) = dl u + dl d by srcs u w a b c d,
    show (dl b + dl c + (dl w + dl a) : S → ZMod 2) = dl w + dl a + (dl b + dl c) by srcs u w a b c d,
    show (dl u + dl w + (dl b + dl c) + (dl w + dl a) : S → ZMod 2) = dl u + dl a + (dl b + dl c) by srcs u w a b c d,
    show (dl a + dl d + (dl w + dl a) : S → ZMod 2) = dl w + dl d by srcs u w a b c d,
    show (dl u + dl w + (dl b + dl d) + (dl w + dl a) : S → ZMod 2) = dl u + dl a + (dl b + dl d) by srcs u w a b c d,
    show (dl a + dl c + (dl w + dl a) : S → ZMod 2) = dl w + dl c by srcs u w a b c d,
    show (dl u + dl w + (dl c + dl d) + (dl w + dl a) : S → ZMod 2) = dl u + dl a + (dl c + dl d) by srcs u w a b c d,
    show (dl a + dl b + (dl w + dl a) : S → ZMod 2) = dl w + dl b by srcs u w a b c d,
    show (dl u + dl w + (dl a + dl b + (dl c + dl d)) + (dl w + dl a) : S → ZMod 2) = dl u + dl b + (dl c + dl d) by srcs u w a b c d,
    show (0 + (dl w + dl a) : S → ZMod 2) = dl w + dl a by srcs u w a b c d]
  ring

lemma PP_ab (h : (Sym2 S → ℕ) → ℝ≥0∞) : PP K u w a b c d h = PP K u w b a c d h := by
  unfold PP
  rw [show (dl b + dl a : S → ZMod 2) = dl a + dl b by srcs u w a b c d]
  ring

lemma PP_ac (h : (Sym2 S → ℕ) → ℝ≥0∞) : PP K u w a b c d h = PP K u w c b a d h := by
  unfold PP
  rw [show (dl c + dl b + (dl a + dl d) : S → ZMod 2) = dl a + dl b + (dl c + dl d) by srcs u w a b c d, show (dl c + dl b : S → ZMod 2) = dl b + dl c by srcs u w a b c d,
    show (dl c + dl a : S → ZMod 2) = dl a + dl c by srcs u w a b c d, show (dl b + dl a : S → ZMod 2) = dl a + dl b by srcs u w a b c d]
  ring

lemma PP_ad (h : (Sym2 S → ℕ) → ℝ≥0∞) : PP K u w a b c d h = PP K u w d b c a h := by
  unfold PP
  rw [show (dl d + dl b + (dl c + dl a) : S → ZMod 2) = dl a + dl b + (dl c + dl d) by srcs u w a b c d, show (dl d + dl b : S → ZMod 2) = dl b + dl d by srcs u w a b c d,
    show (dl d + dl c : S → ZMod 2) = dl c + dl d from add_comm _ _, show (dl d + dl a : S → ZMod 2) = dl a + dl d by srcs u w a b c d,
    show (dl c + dl a : S → ZMod 2) = dl a + dl c by srcs u w a b c d, show (dl b + dl a : S → ZMod 2) = dl a + dl b by srcs u w a b c d]
  ring

lemma QQ_ab (h : (Sym2 S → ℕ) → ℝ≥0∞) : QQ K u w a b c d h = QQ K u w b a c d h := by
  unfold QQ
  rw [show (dl w + dl b + (dl a + dl d) : S → ZMod 2) = dl w + dl a + (dl b + dl d) by srcs u w a b c d, show (dl w + dl b + (dl a + dl c) : S → ZMod 2) = dl w + dl a + (dl b + dl c) by srcs u w a b c d,
    show (dl u + dl b + (dl a + dl d) : S → ZMod 2) = dl u + dl a + (dl b + dl d) by srcs u w a b c d, show (dl u + dl b + (dl a + dl c) : S → ZMod 2) = dl u + dl a + (dl b + dl c) by srcs u w a b c d]
  ring

lemma QQ_ac (h : (Sym2 S → ℕ) → ℝ≥0∞) : QQ K u w a b c d h = QQ K u w c b a d h := by
  unfold QQ
  rw [show (dl w + dl b + (dl a + dl d) : S → ZMod 2) = dl w + dl a + (dl b + dl d) by srcs u w a b c d, show (dl w + dl c + (dl a + dl d) : S → ZMod 2) = dl w + dl a + (dl c + dl d) by srcs u w a b c d,
    show (dl w + dl c + (dl b + dl d) : S → ZMod 2) = dl w + dl b + (dl c + dl d) by srcs u w a b c d, show (dl w + dl c + (dl b + dl a) : S → ZMod 2) = dl w + dl a + (dl b + dl c) by srcs u w a b c d,
    show (dl u + dl b + (dl a + dl d) : S → ZMod 2) = dl u + dl a + (dl b + dl d) by srcs u w a b c d, show (dl u + dl c + (dl a + dl d) : S → ZMod 2) = dl u + dl a + (dl c + dl d) by srcs u w a b c d,
    show (dl u + dl c + (dl b + dl d) : S → ZMod 2) = dl u + dl b + (dl c + dl d) by srcs u w a b c d, show (dl u + dl c + (dl b + dl a) : S → ZMod 2) = dl u + dl a + (dl b + dl c) by srcs u w a b c d]
  ring

lemma QQ_ad (h : (Sym2 S → ℕ) → ℝ≥0∞) : QQ K u w a b c d h = QQ K u w d b c a h := by
  unfold QQ
  rw [show (dl w + dl b + (dl c + dl a) : S → ZMod 2) = dl w + dl a + (dl b + dl c) by srcs u w a b c d, show (dl w + dl d + (dl c + dl a) : S → ZMod 2) = dl w + dl a + (dl c + dl d) by srcs u w a b c d,
    show (dl w + dl d + (dl b + dl a) : S → ZMod 2) = dl w + dl a + (dl b + dl d) by srcs u w a b c d, show (dl w + dl d + (dl b + dl c) : S → ZMod 2) = dl w + dl b + (dl c + dl d) by srcs u w a b c d,
    show (dl u + dl b + (dl c + dl a) : S → ZMod 2) = dl u + dl a + (dl b + dl c) by srcs u w a b c d, show (dl u + dl d + (dl c + dl a) : S → ZMod 2) = dl u + dl a + (dl c + dl d) by srcs u w a b c d,
    show (dl u + dl d + (dl b + dl a) : S → ZMod 2) = dl u + dl a + (dl b + dl d) by srcs u w a b c d, show (dl u + dl d + (dl b + dl c) : S → ZMod 2) = dl u + dl b + (dl c + dl d) by srcs u w a b c d]
  ring

open Classical in
/-- `w` is not connected to `a, b, c, d`. -/
noncomputable def NO (m : Sym2 S → ℕ) : ℝ≥0∞ := if a ∉ cl w m ∧ b ∉ cl w m ∧ c ∉ cl w m ∧ d ∉ cl w m then 1 else 0

/-- An odd number of sources cannot sit in a cluster. -/
lemma ep_odd {A C : S → ZMod 2} {h : (Sym2 S → ℕ) → ℝ≥0∞} (H : ∀ m, h m ≠ 0 → ∑ x ∈ cl w m, C x ≠ 0) : ep K A C (fun n n' => h (n + n')) = 0 := by
  have : ep K A C (fun n n' => h (n + n')) = ep K A C fun _ _ => 0 := ep_congr K fun n n' _ h2 => by
    by_contra k
    exact H _ k (h2 ▸ src_cl (fun e => Nat.le_add_left _ _) rfl)
  rw [this]
  have := ep_mulc K A C 0 fun _ _ => 1
  simpa using this

omit [Fintype S] in
lemma dl_out {v : S} {T : Finset S} (h : v ∉ T) : ∑ x ∈ T, dl v x = 0 := sum_eq_zero fun x hx => by simp [dl, show x ≠ v from fun k => h (k ▸ hx)]
omit [Fintype S] in
lemma dl_in {v : S} {T : Finset S} (h : v ∈ T) : ∑ x ∈ T, dl v x = 1 := by simp [dl, Pi.single_apply, h]

lemma QQ_NN : QQ K u w a b c d (NO w a b c d) = 0 := by
  have z : ∀ m, NO w a b c d m ≠ 0 → a ∉ cl w m ∧ b ∉ cl w m ∧ c ∉ cl w m ∧ d ∉ cl w m := fun m h => by
    by_contra k; exact h (ite_eq_right k)
  unfold QQ
  simp only [add_eq_zero]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
  · refine ep_odd K w fun m h => ?_
    obtain ⟨h1, h2, h3, h4⟩ := z m h
    simp only [Pi.add_apply, sum_add_distrib, dl_out h1, dl_out h2, dl_out h3, dl_out h4, dl_in (cl_self w m)]
    decide

open Classical in
/-- **The switching identity.** -/
theorem PP_split : PP K u w a b c d (fun _ => 1) = QQ K u w a b c d (fun _ => 1) + PP K u w a b c d (NO w a b c d) := by
  set e : S → (Sym2 S → ℕ) → ℝ≥0∞ := fun x m => if con (pos univ m) w x then 1 else 0 with he
  set o : S → (Sym2 S → ℕ) → ℝ≥0∞ := fun x m => if con (pos univ m) w x then 0 else 1 with ho
  have one : (fun _ => 1 : (Sym2 S → ℕ) → ℝ≥0∞) = fun m => (((1 * e a m + o a m * e b m) + o a m * o b m * e c m) + o a m * o b m * o c m * e d m) + NO w a b c d m := by
    ext m
    simp only [he, ho, NO, mem_cl]
    split_ifs <;> simp_all
  have q : ∀ h : (Sym2 S → ℕ) → ℝ≥0∞, PP K u w a b c d (fun m => h m * e a m) = QQ K u w a b c d (fun m => h m * e a m) := fun h => PQ_a K u w a b c d h
  have qb : ∀ h : (Sym2 S → ℕ) → ℝ≥0∞, PP K u w a b c d (fun m => h m * e b m) = QQ K u w a b c d (fun m => h m * e b m) := fun h => by
    rw [PP_ab, QQ_ab]; exact PQ_a K u w b a c d h
  have qc : ∀ h : (Sym2 S → ℕ) → ℝ≥0∞, PP K u w a b c d (fun m => h m * e c m) = QQ K u w a b c d (fun m => h m * e c m) := fun h => by
    rw [PP_ac, QQ_ac]; exact PQ_a K u w c b a d h
  have qd : ∀ h : (Sym2 S → ℕ) → ℝ≥0∞, PP K u w a b c d (fun m => h m * e d m) = QQ K u w a b c d (fun m => h m * e d m) := fun h => by
    rw [PP_ad, QQ_ad]; exact PQ_a K u w d b c a h
  rw [one]
  simp only [PP_add, QQ_add]
  rw [QQ_NN, add_zero, q, qb, qc, qd]

end six

/-! ### The cluster of `w` -/

open Classical in
/-- The weight of the cluster `T ∋ u, w`. -/
noncomputable def ell (u w : S) (T : Finset S) : ℝ≥0∞ := LT K w T 0 (dl u + dl w) / (Z inc K ∅ 0 * Z inc K ∅ 0)

open Classical in
/-- **Given the cluster of `w`**, the other sources are carried by independent currents off the cluster. -/
lemma ep_cluster (u w : S) {T : Finset S} {A B : S → ZMod 2} (hA : ∀ x ∈ T, A x = 0) (hB : ∀ x ∈ T, B x = 0) :
    ep K (dl u + dl w + A) B (fun n n' => if cl w (n + n') = T then 1 else 0) = ell K u w T * (cT K T A * cT K T B) := by
  have z0 := Z_pos inc K (touch T)
  have zt := Z_ne_top inc K (touch T) 0
  have mv1 : ∀ {A : S → ZMod 2}, (∀ x ∈ T, A x = 0) → ∀ B, LT K w T A B = LT K w T 0 B * cT K T A := fun {A} hA B => by
    rw [cT, ← mul_div_assoc, ← LT_move K w (Or.inl hA) B, mul_div_assoc, ENNReal.div_self z0 zt, mul_one]
  by_cases hu : u ∈ T
  · -- the sources `u, w` can be switched
    have sw : ∀ C D : S → ZMod 2, LT K w T C D / (Z inc K ∅ 0 * Z inc K ∅ 0) = LT K w T (C + (dl u + dl w)) (D + (dl u + dl w)) / (Z inc K ∅ 0 * Z inc K ∅ 0) := fun C D => by
      have t := tog K w u C D fun m => if cl w m = T then 1 else 0
      have e : ∀ m : Sym2 S → ℕ, ((if cl w m = T then 1 else 0) * if con (pos univ m) w u then 1 else 0 : ℝ≥0∞) = if cl w m = T then 1 else 0 := fun m => by
        by_cases k : cl w m = T
        · rw [ite_eq_left k, ite_eq_left (mem_cl.1 (k ▸ hu)), one_mul]
        · rw [ite_eq_right k, zero_mul]
      simp only [e] at t
      rw [add_comm (dl w) (dl u)] at t
      exact t
    have c2 : (dl u + dl w + (dl u + dl w) : S → ZMod 2) = 0 := two _
    change LT K w T (dl u + dl w + A) B / _ = _
    unfold ell
    have q1 : LT K w T (dl u + dl w + A) B / (Z inc K ∅ 0 * Z inc K ∅ 0) = LT K w T 0 (B + (dl u + dl w)) / (Z inc K ∅ 0 * Z inc K ∅ 0) * cT K T A := by
      rw [sw, show (dl u + dl w + A + (dl u + dl w) : S → ZMod 2) = A by rw [add_right_comm, c2, zero_add], mv1 hA, div_eq_mul_inv, div_eq_mul_inv]; ring
    have q2 : LT K w T 0 (B + (dl u + dl w)) / (Z inc K ∅ 0 * Z inc K ∅ 0) = LT K w T 0 (dl u + dl w) / (Z inc K ∅ 0 * Z inc K ∅ 0) * cT K T B := by
      rw [sw, add_assoc, c2, add_zero, zero_add, LT_comm, mv1 hB, div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [q1, q2]; ring
  · have odd : ∑ x ∈ T, (dl u + dl w : S → ZMod 2) x ≠ 0 ∨ w ∉ T := by
      by_cases hw : w ∈ T
      · left; simp only [Pi.add_apply, sum_add_distrib, dl_out hu, dl_in hw]; decide
      · exact Or.inr hw
    have e1 : ell K u w T = 0 := by
      unfold ell
      have : LT K w T 0 (dl u + dl w) = 0 := by
        refine tsum_eq_zero_iff.2 fun p => ?_
        by_cases h1 : src inc p.2 = dl u + dl w
        · have : cl w (p.1 + p.2) ≠ T := fun k => odd.elim (fun o => o (h1 ▸ src_cl (fun e => Nat.le_add_left _ _) k)) fun o => o (k ▸ cl_self w _)
          simp [this]
        · simp [h1]
      rw [this, ENNReal.zero_div]
    rw [e1, zero_mul]
    have : LT K w T (dl u + dl w + A) B = 0 := by
      refine tsum_eq_zero_iff.2 fun p => ?_
      by_cases h1 : src inc p.1 = dl u + dl w + A
      · have : cl w (p.1 + p.2) ≠ T := fun k => odd.elim (fun o => o (by
          have := src_cl (n := p.1) (fun e => Nat.le_add_right _ _) k
          rw [h1] at this
          simp only [Pi.add_apply, sum_add_distrib, sum_eq_zero hA, add_zero] at this ⊢
          exact this)) fun o => o (k ▸ cl_self w _)
        simp [this]
      · simp [h1]
    change LT K w T (dl u + dl w + A) B / _ = 0
    rw [this, ENNReal.zero_div]

/-- Lebowitz' inequality off a set. -/
lemma cT_leb (T : Finset S) (a b c d : S) : cT K T (dl a + dl b + (dl c + dl d))
    ≤ cT K T (dl a + dl b) * cT K T (dl c + dl d) + cT K T (dl a + dl c) * cT K T (dl b + dl d) + cT K T (dl a + dl d) * cT K T (dl b + dl c) := by
  have e : ∀ A, cT K T A = cr (Kof K (touch T)) A := fun A => by unfold cT cr; rw [Z_Kof_empty, Z_Kof_empty]
  simp only [e]
  rw [u4_eq]; exact le_self_add

section six
variable (u w a b c d : S)

open Classical in
/-- `⟨σ_u σ_w⟩⟨σ_a σ_b⟩ P[w not connected to b]`. -/
noncomputable def av (u w a b : S) : ℝ≥0∞ := ep K (dl u + dl w) (dl a + dl b) fun n n' => if con (pos univ (n + n')) w b then 0 else 1

lemma av_eq : cr K (dl u + dl w) * cr K (dl a + dl b) + cr K (dl u + dl w + (dl a + dl b))
    = cr K (dl w + dl b) * cr K (dl u + dl a) + cr K (dl w + dl a) * cr K (dl u + dl b) + 2 * av K u w a b := by
  classical
  have h1 := u4_eq K w u b a
  have h2 := ep_compl K (dl u + dl w) (dl a + dl b) fun n n' => con (pos univ (n + n')) w b
  rw [add_comm (dl w) (dl u), add_comm (dl b) (dl a)] at h1
  change _ + av K u w a b = _ at h2
  have f1 : ep K (dl u + dl w) (dl a + dl b) (fun n n' => if con (pos univ (n + n')) w b then 1 else 0) ≠ ∞ := ep_top K fun _ _ => by split_ifs <;> simp
  set E := ep K (dl u + dl w) (dl a + dl b) (fun n n' => if con (pos univ (n + n')) w b then 1 else 0)
  refine (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofNat_ne_top f1 : 2 * E ≠ ∞)).1 ?_
  calc _ = cr K (dl u + dl w) * cr K (dl a + dl b) + (cr K (dl u + dl w + (dl a + dl b)) + 2 * E) := by ring
    _ = 2 * (cr K (dl u + dl w) * cr K (dl a + dl b)) + (cr K (dl w + dl b) * cr K (dl u + dl a) + cr K (dl w + dl a) * cr K (dl u + dl b)) := by rw [← h1]; ring
    _ = _ := by rw [← h2]; ring

/-- **The upper bound for `P - Q`.** -/
theorem six_le : PP K u w a b c d (fun _ => 1) ≤ QQ K u w a b c d (fun _ => 1)
    + 4 * (av K u w a b * cr K (dl c + dl d) + av K u w a c * cr K (dl b + dl d) + av K u w a d * cr K (dl b + dl c)) := by
  classical
  rw [PP_split]
  refine add_le_add le_rfl ?_
  set 𝒟 : Finset (Finset S) := {T | a ∉ T ∧ b ∉ T ∧ c ∉ T ∧ d ∉ T} with h𝒟
  have spl : ∀ A B : S → ZMod 2, ep K A B (fun n n' => NO w a b c d (n + n')) = ∑ T ∈ 𝒟, ep K A B fun n n' => if cl w (n + n') = T then 1 else 0 := fun A B => by
    rw [← ep_sum]
    congr 1
    funext n n'
    rw [sum_ite_eq]
    simp [h𝒟, NO]
  have tm : ∀ A B : S → ZMod 2, (∀ T ∈ 𝒟, ∀ x ∈ T, A x = 0) → (∀ T ∈ 𝒟, ∀ x ∈ T, B x = 0) →
      ep K (dl u + dl w + A) B (fun n n' => NO w a b c d (n + n')) = ∑ T ∈ 𝒟, ell K u w T * (cT K T A * cT K T B) := fun A B hA hB => by
    rw [spl]
    exact sum_congr rfl fun T hT => ep_cluster K u w (hA T hT) (hB T hT)
  have z : ∀ v ∈ ({a, b, c, d} : Finset S), ∀ T ∈ 𝒟, ∀ x ∈ T, dl v x = 0 := fun v hv T hT x hx => by
    have m := (mem_filter.1 hT).2
    have : x ≠ v := by
      rintro rfl
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h | h <;> (subst h; tauto)
    simp [dl, this]
  have za := z a (by simp)
  have zb := z b (by simp)
  have zc := z c (by simp)
  have zd := z d (by simp)
  have z2 : ∀ {A B : S → ZMod 2}, (∀ T ∈ 𝒟, ∀ x ∈ T, A x = 0) → (∀ T ∈ 𝒟, ∀ x ∈ T, B x = 0) → ∀ T ∈ 𝒟, ∀ x ∈ T, (A + B) x = 0 := fun hA hB T hT x hx => by
    rw [Pi.add_apply, hA T hT x hx, hB T hT x hx, add_zero]
  have z0 : ∀ T ∈ 𝒟, ∀ x ∈ T, (0 : S → ZMod 2) x = 0 := fun _ _ _ _ => rfl
  have first := tm 0 _ z0 (z2 (z2 za zb) (z2 zc zd))
  rw [add_zero] at first
  -- the bound for one pair
  have pr1 : ∀ x y y' : S, (∀ T ∈ 𝒟, ∀ z ∈ T, dl x z = 0) → (∀ T ∈ 𝒟, x ∉ T) → ∑ T ∈ 𝒟, ell K u w T * (cT K T (dl a + dl x) * cT K T (dl y + dl y')) ≤ av K u w a x * cr K (dl y + dl y') := fun x y y' zx nx => by
    calc _ ≤ ∑ T ∈ 𝒟, ell K u w T * (cT K T 0 * cT K T (dl a + dl x)) * cr K (dl y + dl y') := sum_le_sum fun T _ => by
          rw [cT_zero, one_mul, mul_assoc]; gcongr; exact cT_le K T _
      _ = (∑ T ∈ 𝒟, ell K u w T * (cT K T 0 * cT K T (dl a + dl x))) * cr K (dl y + dl y') := by rw [sum_mul]
      _ ≤ _ := by
        gcongr
        rw [← tm 0 _ z0 (z2 za zx), add_zero]
        refine ep_mono K fun n n' _ _ => ?_
        unfold NO
        by_cases k : a ∉ cl w (n + n') ∧ b ∉ cl w (n + n') ∧ c ∉ cl w (n + n') ∧ d ∉ cl w (n + n')
        · have m : cl w (n + n') ∈ 𝒟 := by simp only [h𝒟, mem_filter, mem_univ, true_and]; exact k
          have : ¬ con (pos univ (n + n')) w x := fun h => nx _ m (mem_cl.2 h)
          rw [ite_eq_left k, ite_eq_right this]
        · rw [ite_eq_right k]; exact zero_le
  have nn : ∀ T ∈ 𝒟, a ∉ T ∧ b ∉ T ∧ c ∉ T ∧ d ∉ T := fun T hT => (mem_filter.1 hT).2
  unfold PP
  rw [first, tm _ _ (z2 za zb) (z2 zc zd), tm _ _ (z2 za zc) (z2 zb zd), tm _ _ (z2 za zd) (z2 zb zc), tm _ _ (z2 zb zc) (z2 za zd), tm _ _ (z2 zb zd) (z2 za zc), tm _ _ (z2 zc zd) (z2 za zb),
    tm _ 0 (z2 (z2 za zb) (z2 zc zd)) z0]
  simp only [← sum_add_distrib]
  calc _ ≤ ∑ T ∈ 𝒟, 4 * (ell K u w T * (cT K T (dl a + dl b) * cT K T (dl c + dl d)) + ell K u w T * (cT K T (dl a + dl c) * cT K T (dl b + dl d))
          + ell K u w T * (cT K T (dl a + dl d) * cT K T (dl b + dl c))) := sum_le_sum fun T _ => by
        have l := cT_leb K T a b c d
        rw [cT_zero]
        set F := cT K T (dl a + dl b + (dl c + dl d))
        calc _ = ell K u w T * (2 * F + 2 * (cT K T (dl a + dl b) * cT K T (dl c + dl d) + cT K T (dl a + dl c) * cT K T (dl b + dl d) + cT K T (dl a + dl d) * cT K T (dl b + dl c))) := by ring
          _ ≤ ell K u w T * (2 * (cT K T (dl a + dl b) * cT K T (dl c + dl d) + cT K T (dl a + dl c) * cT K T (dl b + dl d) + cT K T (dl a + dl d) * cT K T (dl b + dl c))
              + 2 * (cT K T (dl a + dl b) * cT K T (dl c + dl d) + cT K T (dl a + dl c) * cT K T (dl b + dl d) + cT K T (dl a + dl d) * cT K T (dl b + dl c))) := by gcongr
          _ = _ := by ring
    _ = 4 * (∑ T ∈ 𝒟, ell K u w T * (cT K T (dl a + dl b) * cT K T (dl c + dl d)) + ∑ T ∈ 𝒟, ell K u w T * (cT K T (dl a + dl c) * cT K T (dl b + dl d))
          + ∑ T ∈ 𝒟, ell K u w T * (cT K T (dl a + dl d) * cT K T (dl b + dl c))) := by rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ _ := by
      gcongr
      · exact pr1 b c d zb fun T hT => (nn T hT).2.1
      · exact pr1 c b d zc fun T hT => (nn T hT).2.2.1
      · exact pr1 d b c zd fun T hT => (nn T hT).2.2.2

end six

end DSTriviality.Current
