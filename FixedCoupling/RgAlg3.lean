import FixedCoupling.RgAlg2

/-!
# The repaired sixth map, and why the printed formula fails

Source: `notes/small_coupling_revised.tex`, Lemma `lem:repair` (Lemma 5.9 of [P], repaired) with
the definitions (map6), and the counterexample at the end of its proof; also the last sentence of
Lemma 3 in `notes/t6_combinatorics.md`.

* `alg_repair`: the identity `(I⁺ ∘ K⁽⁵⁾)(Λ) = e^{-δu(Λ)} (I₊ ∘ K₊)(Λ)` in a commutative ring,
  with `e` any map from an additive group to the ring with `e 0 = 1`, `e (a+b) = e a * e b`.
* `alg_repair_field`: the same for functions of a field `φ` on a finite abelian group of sites
  (a torus) with the complex exponential and `n = γ N`, `N_x = gv_x + φ_x Δφ_x`. Here
  `∑_x N_x = 0` is proved (`alg_sum_N`), not assumed.
* `alg_ring_exact`, `alg_ring_printed`: the ring of four blocks, `1 - 2t² + t⁴` against
  `1 - 4t² + t⁴`.
* `alg_printed_iff_clique`: with `I₊ = 1`, `K̃ = 0` the printed formula is right for all `D` of sum
  zero if and only if any two blocks of `Λ` touch.
* `alg_circ_Rp_subset_fails`: Lemma 3 fails for a proper subset in place of `Λ`.

How the formal statements differ from the text:
* the functionals `W₊[U]`, `W₊[V₊]` enter through arbitrary values `wU`, `wV` (in
  `alg_repair_field` through an arbitrary functional `W`), `K⁽⁵⁾` is arbitrary, and `δu` need not
  be the constant part of `U`: neither property is used in the text either;
* `U`, `δu`, `N` are arbitrary functions of the field, so nothing is said about bounds;
* `K₊` is defined by `D ∘ K̃` on all finite sets, the text needs it on connected ones only
  (`alg_circ_congr` shows that no other value enters);
* the lattice is an arbitrary finite abelian group with an arbitrary finite set `E` of steps
  (text: the torus, and the eight unit steps), and the blocks are the fibres of an arbitrary map;
* formula (5.52) of [P] is taken as the draft describes it: on single blocks a "leading part" `D₁`
  is subtracted. [P] itself was not consulted. In the examples `D₁ = D`.
-/

open Finset

namespace Rg

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-! ### The identity -/

section repair
variable {R A : Type*} [CommRing R] [AddCommGroup A]

/-- `V₊ = U - δu - n`, where `n = γ N`. -/
def alg_Vp (U du n : α → A) (B : α) : A := U B - du B - n B

/-- `K̃(X) = e^{(δu + n)(X)} K⁽⁵⁾(X)`. -/
def alg_Kt (e : A → R) (du n : α → A) (K5 : Finset α → R) (X : Finset α) : R :=
  e (∑ B ∈ X, (du B + n B)) * K5 X

/-- `D(B) = e^{-V₊(B)} (W₊[U] - W₊[V₊])(B)`. -/
def alg_Dp (e : A → R) (V : α → A) (wU wV : α → R) (B : α) : R := e (-V B) * (wU B - wV B)

/-- `e^{-V(B)} (1 + W(B))`. -/
def alg_I (e : A → R) (V : α → A) (w : α → R) (B : α) : R := e (-V B) * (1 + w B)

/-- The repaired `K₊ = D ∘ K̃`. -/
noncomputable def alg_Kp (G : SimpleGraph α) (e : A → R) (U du n : α → A) (wU wV : α → R)
    (K5 : Finset α → R) : Finset α → R :=
  circ G (alg_Dp e (alg_Vp U du n) wU wV) (alg_Kt e du n K5)

theorem alg_exp_sum {e : A → R} (h0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
    (f : α → A) (X : Finset α) : e (∑ b ∈ X, f b) = ∏ b ∈ X, e (f b) := by
  induction X using Finset.induction_on with
  | empty => simpa using h0
  | insert b X hb ih => rw [sum_insert hb, prod_insert hb, hadd, ih]

theorem alg_ext_mul {F : Type*} [CommMonoid F] (K K' : Finset α → F) (X : Finset α) :
    ext G (fun Y => K Y * K' Y) X = ext G K X * ext G K' X := prod_mul_distrib

/-- `K̃^[X] = e^{(δu + n)(X)} K⁽⁵⁾^[X]`. -/
theorem alg_ext_Kt {e : A → R} (h0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
    (du n : α → A) (K5 : Finset α → R) (X : Finset α) :
    ext G (alg_Kt e du n K5) X = e (∑ B ∈ X, (du B + n B)) * ext G K5 X := by
  have h := alg_eq_ext_of_mul (G := G) (F := fun X => e (∑ B ∈ X, (du B + n B)))
    (by simpa using h0) (Λ := X)
    (fun X₁ X₂ _ hf => by simp only [sum_union hf.disjoint, hadd]) Subset.rfl
  rw [h, ← alg_ext_mul]; rfl

/-- **Lemma `lem:repair`**, as an identity in a commutative ring. -/
theorem alg_repair {e : A → R} (h0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
    (Λ : Finset α) (U du n : α → A) (hn : ∑ B ∈ Λ, n B = 0) (wU wV : α → R)
    (K5 : Finset α → R) :
    circ G (alg_I e U wU) K5 Λ
      = e (-∑ B ∈ Λ, du B) *
        circ G (alg_I e (alg_Vp U du n) wV) (alg_Kp G e U du n wU wV K5) Λ := by
  have h1 : (fun B => alg_I e (alg_Vp U du n) wV B + alg_Dp e (alg_Vp U du n) wU wV B)
      = alg_I e (alg_Vp U du n) wU := by
    funext B; simp only [alg_I, alg_Dp]; ring
  rw [alg_Kp, ← alg_circ_add, h1, circ, circ, mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  rw [mem_powerset] at hY
  rw [alg_ext_Kt h0 hadd]
  simp only [alg_I, prod_mul_distrib]
  rw [← alg_exp_sum h0 hadd (fun b => -U b), ← alg_exp_sum h0 hadd (fun b => -alg_Vp U du n b)]
  have h2 : ∑ b ∈ Λ \ Y, -U b
      = -(∑ B ∈ Λ, du B) + ∑ b ∈ Λ \ Y, -alg_Vp U du n b + ∑ B ∈ Y, (du B + n B) := by
    have a1 := sum_sdiff (f := du) hY
    have a2 := sum_sdiff (f := n) hY
    rw [hn] at a2
    have a3 : ∑ B ∈ Λ \ Y, n B = -∑ B ∈ Y, n B := eq_neg_of_add_eq_zero_left a2
    simp only [alg_Vp, sum_neg_distrib, sum_sub_distrib, sum_add_distrib, a3, ← a1]
    abel
  rw [h2, hadd, hadd]
  ring

end repair

/-! ### Functions of a field on a finite lattice -/

section field
variable {T : Type*} [AddCommGroup T] [Fintype T]

/-- The lattice Laplacian with steps `E`. -/
def alg_lap (E : Finset T) (f : T → ℂ) (x : T) : ℂ := ∑ e ∈ E, (f (x + e) - f x)

/-- `gv_x`: half the sum of the squared differences over the steps. -/
noncomputable def alg_gv (E : Finset T) (φ : T → ℂ) (x : T) : ℂ :=
  (1 / 2) * ∑ e ∈ E, (φ (x + e) - φ x) ^ 2

/-- `N_x = gv_x + φ_x (Δφ)_x`. -/
noncomputable def alg_N (E : Finset T) (φ : T → ℂ) (x : T) : ℂ :=
  alg_gv E φ x + φ x * alg_lap E φ x

theorem alg_N_eq (E : Finset T) (φ : T → ℂ) (x : T) :
    alg_N E φ x = (1 / 2) * alg_lap E (fun y => φ y ^ 2) x := by
  simp only [alg_N, alg_gv, alg_lap, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

/-- `∑_x N_x = 0`. -/
theorem alg_sum_N (E : Finset T) (φ : T → ℂ) : ∑ x, alg_N E φ x = 0 := by
  simp only [alg_N_eq, alg_lap, ← mul_sum]
  rw [sum_comm, sum_eq_zero, mul_zero]
  intro e _
  rw [sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl

variable [Fintype α]

/-- `f(B) = ∑_{x ∈ B} f_x`; the block of `x` is `cell x`. -/
def alg_blk (cell : T → α) (f : T → (T → ℂ) → ℂ) (B : α) : (T → ℂ) → ℂ :=
  ∑ x ∈ univ.filter (fun x => cell x = B), f x

/-- Pointwise exponential of a function of the field. -/
noncomputable def alg_exp (F : (T → ℂ) → ℂ) : (T → ℂ) → ℂ := fun φ => Complex.exp (F φ)

/-- **Lemma `lem:repair`** for functions of the field. `U`, `δu` are given site by site, `γ` is one
constant, `V₊ = U - δu - γ N`, and `W` is any functional that maps a potential and a block to a
function of the field. -/
theorem alg_repair_field (cell : T → α) (E : Finset T) (γ : ℂ) (U : T → (T → ℂ) → ℂ)
    (du : T → ℂ) (W : (T → (T → ℂ) → ℂ) → α → (T → ℂ) → ℂ)
    (K5 : Finset α → (T → ℂ) → ℂ) (Vp : T → (T → ℂ) → ℂ)
    (hVp : ∀ x φ, Vp x φ = U x φ - du x - γ * alg_N E φ x)
    (Kt : Finset α → (T → ℂ) → ℂ)
    (hKt : ∀ X φ, Kt X φ = Complex.exp (∑ B ∈ X, ∑ x ∈ univ.filter (fun x => cell x = B),
      (du x + γ * alg_N E φ x)) * K5 X φ)
    (D : α → (T → ℂ) → ℂ)
    (hD : ∀ B φ, D B φ = Complex.exp (-alg_blk cell Vp B φ) * (W U B φ - W Vp B φ))
    (φ : T → ℂ) :
    circ G (fun B φ => Complex.exp (-alg_blk cell U B φ) * (1 + W U B φ)) K5 univ φ
      = Complex.exp (-∑ x, du x) *
        circ G (fun B φ => Complex.exp (-alg_blk cell Vp B φ) * (1 + W Vp B φ))
          (circ G D Kt) univ φ := by
  have hblk : ∀ (f : T → (T → ℂ) → ℂ) (B : α) (ψ : T → ℂ),
      alg_blk cell f B ψ = ∑ x ∈ univ.filter (fun x => cell x = B), f x ψ := fun f B ψ => by
    simp [alg_blk, Finset.sum_apply]
  have htot : ∀ f : T → ℂ, ∑ B, ∑ x ∈ univ.filter (fun x => cell x = B), f x = ∑ x, f x :=
    fun f => sum_fiberwise univ cell f
  have key := alg_repair (G := G) (e := (alg_exp : ((T → ℂ) → ℂ) → (T → ℂ) → ℂ))
    (by funext ψ; simp [alg_exp]) (by intro a b; funext ψ; simp [alg_exp, Complex.exp_add])
    univ (alg_blk cell U) (alg_blk cell fun x _ => du x)
    (alg_blk cell fun x ψ => γ * alg_N E ψ x)
    (by
      funext ψ
      simp only [Finset.sum_apply, hblk, htot, ← mul_sum, alg_sum_N, mul_zero, Pi.zero_apply])
    (W U) (W Vp) K5
  have hV : alg_Vp (alg_blk cell U) (alg_blk cell fun x _ => du x)
      (alg_blk cell fun x ψ => γ * alg_N E ψ x) = alg_blk cell Vp := by
    funext B ψ
    simp only [alg_Vp, Pi.sub_apply, hblk, hVp, sum_sub_distrib]
  have hK : alg_Kt alg_exp (alg_blk cell fun x _ => du x)
      (alg_blk cell fun x ψ => γ * alg_N E ψ x) K5 = Kt := by
    funext X ψ
    simp only [alg_Kt, Pi.mul_apply, alg_exp, Finset.sum_apply, Pi.add_apply, hblk, hKt,
      sum_add_distrib]
  have hDD : alg_Dp alg_exp (alg_blk cell Vp) (W U) (W Vp) = D := by
    funext B ψ
    simp only [alg_Dp, Pi.mul_apply, alg_exp, Pi.neg_apply, Pi.sub_apply, hD]
  rw [alg_Kp, hV, hK, hDD] at key
  have := congrFun key φ
  rw [Pi.mul_apply] at this
  have h3 : alg_exp (-∑ B, alg_blk cell (fun x _ => du x) B) φ = Complex.exp (-∑ x, du x) := by
    simp only [alg_exp, Pi.neg_apply, Finset.sum_apply, hblk, htot]
  rw [h3] at this
  exact this

end field

/-! ### The printed formula -/

section printed
variable {R : Type*} [CommRing R]

/-- The printed definition (5.52) of [P] with the sign of `D` that its proof uses, (5.57) and (5.63): `K₊ = D ∘ K̃`, except that on a single block
the leading part `D₁` of `D` is subtracted. As printed, (5.52) has `-D` in place of `D` (see `pk_map` in `RgPkM1.lean`). -/
noncomputable def alg_printed (G : SimpleGraph α) (D D₁ : α → R) (Kt : Finset α → R)
    (X : Finset α) : R := circ G D Kt X - if X.card = 1 then ∑ b ∈ X, D₁ b else 0

theorem alg_ext_zero {X : Finset α} (h : X.Nonempty) : ext G (fun _ => (0 : R)) X = 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨Y, hY, -⟩ := alg_exists_comp (G := G) hx
  exact prod_eq_zero hY rfl

theorem alg_circ_zero (D : α → R) (X : Finset α) :
    circ G D (fun _ => (0 : R)) X = ∏ b ∈ X, D b := by
  rw [circ, sum_eq_single ∅]
  · simp [alg_ext_empty]
  · intro Y _ hY
    rw [alg_ext_zero (ne_empty_iff_nonempty.1 hY), mul_zero]
  · simp

/-- The exact value for `I₊ = 1`, `K̃ = 0` is `∏ (1 + D(B))`, and the repaired formula gives it. -/
theorem alg_exact (D : α → R) (Λ : Finset α) :
    circ G (fun _ => (1 : R)) (circ G D fun _ => 0) Λ = ∏ b ∈ Λ, (1 + D b) := by
  rw [← alg_circ_add, alg_circ_zero]

theorem alg_isolated {Y : Finset α} {b : α} (hb : b ∈ Y) (h : ∀ c ∈ Y, ¬ G.Adj b c) :
    {b} ∈ comps G Y :=
  alg_mem_comps.2 ⟨singleton_subset_iff.2 hb, alg_conn_singleton b, fun x hx y hy _ => by
    rw [mem_singleton] at hx; subst hx; exact h y hy⟩

/-- What the printed formula gives for `I₊ = 1`, `K̃ = 0`, `D₁ = D`: only the sets without an
isolated block are left. -/
theorem alg_printed_value (D : α → R) (Λ : Finset α)
    [DecidablePred fun Y : Finset α => ∀ b ∈ Y, ∃ c ∈ Y, G.Adj b c] :
    circ G (fun _ => (1 : R)) (alg_printed G D D fun _ => 0) Λ
      = ∑ Y ∈ Λ.powerset.filter (fun Y => ∀ b ∈ Y, ∃ c ∈ Y, G.Adj b c), ∏ b ∈ Y, D b := by
  rw [circ, sum_filter]
  refine sum_congr rfl fun Y _ => ?_
  rw [prod_const_one, one_mul]
  split_ifs with h
  · rw [← alg_circ_zero (G := G) D Y, alg_circ_eq_ext]
    refine prod_congr rfl fun Z hZ => ?_
    rw [alg_mem_comps] at hZ
    have : Z.card ≠ 1 := by
      intro hc
      obtain ⟨b, rfl⟩ := card_eq_one.1 hc
      have hb := hZ.1 (mem_singleton_self b)
      obtain ⟨c, hc, hbc⟩ := h b hb
      exact hZ.2.2 b (mem_singleton_self b) c hc
        (fun e => hbc.ne (mem_singleton.1 e).symm) hbc
    simp [alg_printed, this]
  · push Not at h
    obtain ⟨b, hb, hc⟩ := h
    exact prod_eq_zero (alg_isolated hb hc) (by simp [alg_printed, alg_circ_zero])

/-- Four blocks on a ring, `D = (t, -t, t, -t)`: the exact value. -/
theorem alg_ring_exact (t : R) :
    circ (SimpleGraph.cycleGraph 4) (fun _ => (1 : R))
      (circ (SimpleGraph.cycleGraph 4) ![t, -t, t, -t] fun _ => 0) univ = 1 - 2 * t ^ 2 + t ^ 4 := by
  rw [alg_exact, Fin.prod_univ_four]
  simp
  ring

/-- Four blocks on a ring, `D = (t, -t, t, -t)`: the printed formula. -/
theorem alg_ring_printed (t : R) :
    circ (SimpleGraph.cycleGraph 4) (fun _ => (1 : R))
      (alg_printed (SimpleGraph.cycleGraph 4) ![t, -t, t, -t] ![t, -t, t, -t] fun _ => 0) univ
      = 1 - 4 * t ^ 2 + t ^ 4 := by
  rw [alg_printed_value]
  have h : (univ : Finset (Fin 4)).powerset.filter
      (fun Y => ∀ b ∈ Y, ∃ c ∈ Y, (SimpleGraph.cycleGraph 4).Adj b c)
      = {∅, {0, 1}, {1, 2}, {2, 3}, {0, 3}, {0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3},
          {0, 1, 2, 3}} := by
    ext Y
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    revert Y
    decide
  rw [h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp
  ring

/-- The two values differ, although `∑ D = 0`: the printed formula does not reproduce the partition
function. -/
theorem alg_ring_differ :
    circ (SimpleGraph.cycleGraph 4) (fun _ => (1 : ℤ))
      (alg_printed (SimpleGraph.cycleGraph 4) ![1, -1, 1, -1] ![1, -1, 1, -1] fun _ => 0) univ
    ≠ circ (SimpleGraph.cycleGraph 4) (fun _ => (1 : ℤ))
      (circ (SimpleGraph.cycleGraph 4) ![1, -1, 1, -1] fun _ => 0) univ := by
  rw [alg_ring_printed, alg_ring_exact]; norm_num

/-- With `I₊ = 1`, `K̃ = 0`, `D₁ = D` the printed formula is right for all `D` with sum zero if and
only if any two blocks of `Λ` touch. So on rings four blocks are the smallest example. -/
theorem alg_printed_iff_clique (Λ : Finset α) :
    (∀ D : α → ℤ, ∑ b ∈ Λ, D b = 0 →
      circ G (fun _ => (1 : ℤ)) (alg_printed G D D fun _ => 0) Λ
        = circ G (fun _ => (1 : ℤ)) (circ G D fun _ => 0) Λ)
    ↔ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → G.Adj a b := by
  classical
  constructor
  · intro h a ha b hb hab
    by_contra hn
    let D : α → ℤ := fun c => if c = a then 1 else if c = b then -1 else 0
    have hD : ∑ c ∈ Λ, D c = 0 := by
      have : ∀ c, D c = (if c = a then 1 else 0) + (if c = b then -1 else 0) := by
        intro c
        by_cases h1 : c = a
        · subst h1; simp [D, hab]
        · simp [D, h1]
      simp [this, sum_add_distrib, ha, hb]
    have hDb : D b = -1 := by simp [D, hab.symm]
    have h1 := h D hD
    rw [alg_exact, alg_printed_value, prod_eq_zero hb (by rw [hDb]; norm_num),
      sum_eq_single ∅] at h1
    · simp at h1
    · intro Y hY hne
      obtain ⟨c, hc⟩ := ne_empty_iff_nonempty.1 hne
      obtain ⟨d, hd, hcd⟩ := (mem_filter.1 hY).2 c hc
      by_contra hp
      rw [prod_eq_zero_iff] at hp
      push Not at hp
      have key : ∀ c ∈ Y, c = a ∨ c = b := by
        intro c hc
        by_contra hh
        push Not at hh
        exact hp c hc (by simp [D, hh.1, hh.2])
      rcases key c hc with rfl | rfl <;> rcases key d hd with rfl | rfl
      · exact hcd.ne rfl
      · exact hn hcd
      · exact hn hcd.symm
      · exact hcd.ne rfl
    · intro hh; simp at hh
  · intro h D hD
    rw [alg_exact, alg_printed_value]
    have e : ∏ b ∈ Λ, (1 + D b) = ∑ Y ∈ Λ.powerset, ∏ b ∈ Y, D b := by
      rw [prod_congr rfl fun b _ => add_comm 1 (D b), prod_add]
      exact sum_congr rfl fun Y _ => by simp
    have e2 : ∑ Y ∈ Λ.powerset.filter (fun Y => ¬ ∀ b ∈ Y, ∃ c ∈ Y, G.Adj b c), ∏ b ∈ Y, D b
        = 0 := by
      rw [← hD]
      have : Λ.powerset.filter (fun Y => ¬ ∀ b ∈ Y, ∃ c ∈ Y, G.Adj b c)
          = Λ.image fun b => {b} := by
        ext Y
        simp only [mem_filter, mem_powerset, mem_image]
        constructor
        · rintro ⟨hY, hn⟩
          push Not at hn
          obtain ⟨b, hb, hc⟩ := hn
          refine ⟨b, hY hb, ?_⟩
          symm
          refine eq_singleton_iff_unique_mem.2 ⟨hb, fun c hcY => ?_⟩
          by_contra hne
          exact hc c hcY (h b (hY hb) c (hY hcY) (Ne.symm hne))
        · rintro ⟨b, hb, rfl⟩
          refine ⟨singleton_subset_iff.2 hb, ?_⟩
          simp
      rw [this, sum_image fun _ _ _ _ h => singleton_injective h]
      simp
    rw [e, ← sum_filter_add_sum_filter_not Λ.powerset (fun Y => ∀ b ∈ Y, ∃ c ∈ Y, G.Adj b c)]
    symm
    refine add_eq_left.2 ?_
    convert e2

end printed

/-! ### Lemma 3 is false for a proper subset -/

theorem alg_circ_singleton {R : Type*} [CommRing R] (I : α → R) (K : Finset α → R) (b : α) :
    circ G I K {b} = I b + K {b} := by
  have h : ({b} : Finset α).powerset = {∅, {b}} := by
    ext Y; simp [subset_singleton_iff]
  rw [circ, h, sum_pair (singleton_nonempty b).ne_empty.symm]
  simp [alg_ext_empty, alg_ext_conn K (alg_conn_singleton b)]

/-- `J_0({0}) = -1`, `J_0({0,1}) = 1`, all others zero. -/
def alg_Jex (b : Fin 2) (X : Finset (Fin 2)) : ℤ :=
  if b = 0 then (if X = {0} then -1 else if X = univ then 1 else 0) else 0

open Classical in
/-- Two blocks that touch, `I = 1`, `K = 0`. The condition of Lemma 3 holds, but on the set `{0}`
the two sides are `1` and `2`. `Rp` is built from all blocks, as in the text. -/
theorem alg_circ_Rp_subset_fails :
    (∀ b, ∑ X ∈ (univ : Finset (Finset (Fin 2))).filter
      (fun X => Small (⊤ : SimpleGraph (Fin 2)) X ∧ b ∈ X), alg_Jex b X = 0) ∧
    circ (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℤ)) (fun _ => 0) {0} = 1 ∧
    circ (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℤ))
      (alg_Rp ⊤ (Small ⊤) univ (fun _ => 1) (fun _ => 0) alg_Jex) {0} = 2 := by
  classical
  have hs : ∀ X : Finset (Fin 2), X.Nonempty → Small (⊤ : SimpleGraph (Fin 2)) X := by
    intro X hX
    refine ⟨(alg_conn_iff X).2 ⟨hX, fun S hS ⟨s, hs⟩ hsep => ?_⟩, (card_le_univ X).trans (by simp)⟩
    refine Subset.antisymm hS fun x hx => ?_
    by_contra hn
    exact hsep s hs x hx hn (by rw [SimpleGraph.top_adj]; rintro rfl; exact hn hs)
  refine ⟨fun b => ?_, ?_, ?_⟩
  · have : (univ : Finset (Finset (Fin 2))).filter
        (fun X => Small (⊤ : SimpleGraph (Fin 2)) X ∧ b ∈ X) = univ.filter (fun X => b ∈ X) :=
      filter_congr fun X _ => ⟨fun h => h.2, fun h => ⟨hs X ⟨b, h⟩, h⟩⟩
    rw [this]
    clear this
    revert b
    decide
  · rw [alg_circ_singleton]; norm_num
  · rw [alg_circ_singleton, alg_Rp_eq fun _ h => h.1]
    have hD : (alg_D (⊤ : SimpleGraph (Fin 2)) (Small ⊤) univ {0}).filter
        (fun q => ¬ (q.1 = ∅ ∧ q.2.card ≤ 1)) = {({0}, ∅)} := by
      ext ⟨Y, S⟩
      rw [mem_filter, alg_mem_D, mem_singleton]
      constructor
      · rintro ⟨⟨⟨h1, h2, h3⟩, -, h5⟩, -⟩
        have hSe : S = ∅ := by
          refine eq_empty_of_forall_notMem fun s hsS => ?_
          have h0 : s.2 = 0 := mem_singleton.1 (h2 s hsS (h3.1 s hsS).2)
          have h6 : (univ : Finset (Fin 2)) ⊆ {0} := by
            rw [← h5]
            refine (alg_subset_hull (sm := Small (⊤ : SimpleGraph (Fin 2))) (b := s.2)
              (hs univ univ_nonempty) Subset.rfl (mem_univ _)).trans ?_
            exact (le_sup (f := fun s : Finset (Fin 2) × Fin 2 =>
              alg_hull (Small ⊤) univ s.2) hsS).trans subset_union_right
          exact absurd h6 (by decide)
        subst hSe
        simp only [alg_H, sup_empty, bot_eq_empty, union_empty] at h5
        rw [h5]
      · intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨⟨⟨Subset.rfl, by simp, by simp [alg_Valid]⟩, alg_far_empty_right _,
          by simp [alg_H]⟩, by simp⟩
    rw [hD, sum_singleton]
    simp only [alg_term, alg_val, sup_empty, bot_eq_empty, union_empty, sdiff_self,
      prod_empty, alg_ext_conn _ (alg_conn_singleton (0 : Fin 2)), alg_J,
      ite_eq_left (hs {0} (singleton_nonempty _)), sum_singleton, prod_const_one]
    norm_num [alg_Jex]

end Rg
