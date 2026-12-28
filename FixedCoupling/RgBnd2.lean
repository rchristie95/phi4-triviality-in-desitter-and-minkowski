import FixedCoupling.RgBnd

/-!
# Bound of the reapportioned activity `Rp` (T6 note, Lemma 5; `small_coupling_revised.tex`, (T6)(d))

Main results.
* `Rg.bnd_Rp`: formula (2) of the note, as a definition; `Rg.bnd_J` is `J`.
* `Rg.bnd_lemma5_first`: `‖Rp(X)‖ ≤ (4 C_I)^16 (α₁^(3/2) + α₂) A^(a(1-δ))(X) G(X)`.
* `Rg.bnd_lemma5_second`: `‖Rp(X) - (K - J)(X)‖ ≤ (4 C_I)^16 (α₁^(3/2) + α₁^(1/2) α₂) ...`.
* `Rg.bnd_lemma5_without`, `Rg.bnd_lemma5_with`: the sentence "`α₁^(3/2)` bounds the terms without a
  factor `K - J`, and `α₁^(1/2) α₂` the others", with `Rg.bnd_Rp_split`.
The true `b^sq` on `ℤ⁴` and on the torus, with `s = 31^4`, is in `RgBnd3`.

How the formal statements differ from the written ones.
* Any graph `G` of blocks, any commutative ring with a `RingSeminorm`; `G(X) = ∏ b ∈ X, g b`,
  `g ≥ 0`, as in `RgBnd`. `0 ≤ α₁, α₂` are explicit.
* In the general theorems `sq : α → Finset α` is ANY map with `|sq b| ≤ s`. `RgBnd3` proves
  this for the true `b^sq` on `ℤ⁴` and on the torus.
* The choice of the `b_i` is a function `f ∈ (comps G Z).pi id`, as in the text.
* The identity of Lemma 3 (`I ∘ K = I ∘ Rp`) is not used here (it is in `RgAlg2`; `RgBnd3` shows that the two
  definitions of `Rp` agree).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Rg

variable {α : Type*} [DecidableEq α]

/-- `J(X) = ∑_{b ∈ X} I^X J_b(X)` for small `X`, and `0` otherwise. -/
noncomputable def bnd_J (G : SimpleGraph α) {R : Type*} [CommRing R] (I : α → R)
    (J : α → Finset α → R) (X : Finset α) : R :=
  open Classical in if Small G X then ∑ b ∈ X, (∏ c ∈ X, I c) * J b X else 0

/-- The sum over the choices `b_i ∈ Z_i`, where `C` is the set of the components `Z_i` of `Z`.
`D` stands for `K - J`. -/
noncomputable def bnd_RpInner (G : SimpleGraph α) {R : Type*} [CommRing R] (sq : α → Finset α)
    (I : α → R) (D : Finset α → R) (J : α → Finset α → R) (X Y Z : Finset α)
    (C : Finset (Finset α)) : R :=
  ∑ f ∈ (C.pi fun W => W).filter (fun f =>
      X = Y ∪ C.attach.biUnion (fun W => sq (f W.1 W.2)) ∧ ¬ (Y = ∅ ∧ C.card ≤ 1)),
    ((∏ b ∈ X \ (Y ∪ Z), I b) * ext G D Y) *
      ∏ W ∈ C.attach, ((∏ c ∈ W.1, I c) * J (f W.1 W.2) W.1)

/-- The admissible pairs `(Y, Z)`: parts of `X` that do not meet or touch, all components of `Z`
small. -/
noncomputable def bnd_pairs (G : SimpleGraph α) (X : Finset α) : Finset (Finset α × Finset α) :=
  open Classical in (X.powerset ×ˢ X.powerset).filter fun p =>
    Disjoint p.1 p.2 ∧ (∀ y ∈ p.1, ∀ z ∈ p.2, ¬ G.Adj y z) ∧ ∀ W ∈ comps G p.2, Small G W

/-- The part of the sum (2) with `P (Y, Z)`. -/
noncomputable def bnd_RpPart (G : SimpleGraph α) {R : Type*} [CommRing R] (sq : α → Finset α)
    (I : α → R) (K : Finset α → R) (J : α → Finset α → R)
    (P : Finset α × Finset α → Prop) (X : Finset α) : R :=
  open Classical in ∑ p ∈ (bnd_pairs G X).filter P,
    bnd_RpInner G sq I (fun W => K W - bnd_J G I J W) J X p.1 p.2 (comps G p.2)

/-- Formula (2) of the note. -/
noncomputable def bnd_Rp (G : SimpleGraph α) {R : Type*} [CommRing R] (sq : α → Finset α)
    (I : α → R) (K : Finset α → R) (J : α → Finset α → R) (X : Finset α) : R :=
  ∑ p ∈ bnd_pairs G X,
    bnd_RpInner G sq I (fun W => K W - bnd_J G I J W) J X p.1 p.2 (comps G p.2)

variable {G : SimpleGraph α} {R : Type*} [CommRing R]

/-- `Rp` is the sum of the terms without and with a factor `K - J`. -/
theorem bnd_Rp_split (sq : α → Finset α) (I : α → R) (K : Finset α → R) (J : α → Finset α → R)
    (X : Finset α) : bnd_Rp G sq I K J X =
      bnd_RpPart G sq I K J (fun p => p.1 = ∅) X + bnd_RpPart G sq I K J (fun p => p.1 ≠ ∅) X := by
  classical
  unfold bnd_Rp bnd_RpPart
  rw [← sum_filter_add_sum_filter_not (bnd_pairs G X) (fun p => p.1 = ∅)]
  congr!

theorem bnd_mem_pairs {X : Finset α} {p : Finset α × Finset α} : p ∈ bnd_pairs G X ↔
    (p.1 ⊆ X ∧ p.2 ⊆ X) ∧ Disjoint p.1 p.2 ∧ (∀ y ∈ p.1, ∀ z ∈ p.2, ¬ G.Adj y z) ∧
      ∀ W ∈ comps G p.2, Small G W := by
  classical
  simp only [bnd_pairs, mem_filter, mem_product, mem_powerset]

theorem bnd_RpInner_empty (sq : α → Finset α) (I : α → R) (D : Finset α → R)
    (J : α → Finset α → R) (X Y Z : Finset α) : bnd_RpInner G sq I D J X Y Z ∅ =
      if X = Y ∧ Y ≠ ∅ then (∏ b ∈ X \ (Y ∪ Z), I b) * ext G D Y else 0 := by
  unfold bnd_RpInner
  rw [pi_empty, sum_filter, sum_singleton]
  simp

/-- The terms with `Y ≠ ∅` and `Z = ∅` are the single term `(K - J)(X)`. -/
theorem bnd_Rp_single (sq : α → Finset α) (I : α → R) (K : Finset α → R)
    (J : α → Finset α → R) {X : Finset α} (hX : Conn G X) :
    bnd_RpPart G sq I K J (fun p => p.1 ≠ ∅) X = (K X - bnd_J G I J X) +
      bnd_RpPart G sq I K J (fun p => p.1 ≠ ∅ ∧ p.2 ≠ ∅) X := by
  classical
  have hXne := (bnd_conn_nonempty hX).ne_empty
  unfold bnd_RpPart
  refine (sum_filter_add_sum_filter_not _ (fun p => p.2 = ∅) _).symm.trans ?_
  congr 1
  · rw [sum_eq_single (X, ∅)]
    · dsimp only
      rw [bnd_comps_empty, bnd_RpInner_empty, ite_eq_left ⟨rfl, hXne⟩]
      simp [bnd_ext_conn _ hX]
    · rintro ⟨Y, Z⟩ hp hne
      simp only [mem_filter] at hp
      obtain ⟨_, rfl⟩ := hp
      dsimp only
      rw [bnd_comps_empty, bnd_RpInner_empty, ite_eq_right]
      rintro ⟨h, _⟩
      exact hne (by rw [h])
    · intro h
      exfalso
      apply h
      simpa [bnd_mem_pairs, bnd_comps_empty] using bnd_conn_nonempty hX
  · rw [filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter]

variable (N : RingSeminorm R)

theorem bnd_prod3_le {ι κ μ : Type*} {s : Finset ι} {t : Finset κ} {u : Finset μ}
    (h : s.Nonempty ∨ t.Nonempty ∨ u.Nonempty) (f : ι → R) (k : κ → R) (l : μ → R) :
    N (((∏ i ∈ s, f i) * ∏ i ∈ t, k i) * ∏ i ∈ u, l i) ≤
      ((∏ i ∈ s, N (f i)) * ∏ i ∈ t, N (k i)) * ∏ i ∈ u, N (l i) := by
  have h' : (s.disjSum t).Nonempty ∨ u.Nonempty := by
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ | h
    · exact Or.inl ⟨Sum.inl x, by simpa using hx⟩
    · exact Or.inl ⟨Sum.inr x, by simpa using hx⟩
    · exact Or.inr h
  have := bnd_prod_mul_le N h' (Sum.elim f k) l
  simpa [prod_disjSum] using this

/-- There are at most `2 ^ |Z|` choices of the `b_i`. -/
theorem bnd_card_choices (Z : Finset α) :
    ((comps G Z).pi fun W => W).card ≤ 2 ^ Z.card := by
  rw [card_pi, ← bnd_card_comps (G := G) Z, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun W _ => Nat.lt_two_pow_self.le

/-- There are at most `4 ^ |X|` terms. -/
theorem bnd_card_terms (X : Finset α) (S : Finset (Finset α × Finset α))
    (hS : S ⊆ bnd_pairs G X) :
    ∑ p ∈ S, ((comps G p.2).pi fun W => W).card ≤ 4 ^ X.card := by
  classical
  have hsub : S ⊆ (X.powerset.sigma fun Y => (X \ Y).powerset).image fun q => (q.1, q.2) := by
    intro p hp
    have h := bnd_mem_pairs.1 (hS hp)
    refine mem_image.2 ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_powerset]
    exact ⟨h.1.1, subset_sdiff.2 ⟨h.1.2, h.2.1.symm⟩⟩
  calc ∑ p ∈ S, ((comps G p.2).pi fun W => W).card ≤ ∑ p ∈ S, 2 ^ p.2.card :=
        sum_le_sum fun p _ => bnd_card_choices p.2
    _ ≤ ∑ p ∈ (X.powerset.sigma fun Y => (X \ Y).powerset).image fun q => (q.1, q.2),
          2 ^ p.2.card := sum_le_sum_of_subset hsub
    _ = ∑ q ∈ X.powerset.sigma fun Y => (X \ Y).powerset, 2 ^ q.2.card := by
        rw [sum_image]
        rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        simpa using h
    _ = ∑ Y ∈ X.powerset, 3 ^ (X \ Y).card := by
        rw [sum_sigma]
        refine sum_congr rfl fun Y _ => ?_
        have := sum_pow_mul_eq_add_pow (2 : ℕ) 1 (X \ Y)
        simpa using this
    _ = 4 ^ X.card := by
        have := sum_pow_mul_eq_add_pow (1 : ℕ) 3 X
        simp only [one_pow, one_mul] at this
        rw [← show 1 + 3 = 4 from rfl, ← this]
        exact sum_congr rfl fun Y hY => by rw [card_sdiff_of_subset (mem_powerset.1 hY)]

section bound
variable {I : α → R} {K : Finset α → R} {J : α → Finset α → R} {g : α → ℝ} {sq : α → Finset α}
  {A₁ A₂ C r q : ℝ} {s : ℕ}

/-- The common part of the bounds: if every term with `P (Y, Z)` obeys the count of powers, then
the sum obeys the bound. `r = ρ ^ a`, `q = ρ ^ (a (1 - δ))`. -/
theorem bnd_Rp_core (hg : ∀ b, 0 ≤ g b) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (hC : 1 ≤ C) (hr : 0 ≤ r)
    (hq : 4 * C * r ≤ q) (hI : ∀ b, N (I b) ≤ C * g b)
    (hJ : ∀ W, Small G W → ∀ b ∈ W, N ((∏ c ∈ W, I c) * J b W) ≤ A₁ * ∏ c ∈ W, g c)
    (hD : ∀ W, Conn G W → N (K W - bnd_J G I J W) ≤ A₂ * r ^ (W.card - 16) * ∏ c ∈ W, g c)
    (hsq : ∀ b, (sq b).card ≤ s) {X : Finset α} (hX : X.Nonempty) {B : ℝ} (hB : 0 ≤ B)
    {P : Finset α × Finset α → Prop}
    (hcount : ∀ Y Z : Finset α, P (Y, Z) → X.card ≤ Y.card + s * (comps G Z).card →
      ¬ (Y = ∅ ∧ (comps G Z).card ≤ 1) →
      A₂ ^ (comps G Y).card * r ^ (∑ W ∈ comps G Y, (W.card - 16)) * A₁ ^ (comps G Z).card ≤
        B * r ^ (X.card - 16)) :
    N (bnd_RpPart G sq I K J P X) ≤ (4 * C) ^ 16 * B * q ^ (X.card - 16) * ∏ b ∈ X, g b := by
  classical
  have hgX : 0 ≤ ∏ b ∈ X, g b := prod_nonneg fun b _ => hg b
  have hC0 : 0 ≤ C := by linarith
  have hterm : ∀ p ∈ (bnd_pairs G X).filter P,
      N (bnd_RpInner G sq I (fun W => K W - bnd_J G I J W) J X p.1 p.2 (comps G p.2)) ≤
        ((comps G p.2).pi fun W => W).card • (C ^ X.card * (B * r ^ (X.card - 16)) *
          ∏ b ∈ X, g b) := by
    rintro ⟨Y, Z⟩ hp
    rw [mem_filter, bnd_mem_pairs] at hp
    obtain ⟨⟨⟨hY, hZ⟩, hdis, -, hsm⟩, hP⟩ := hp
    simp only at hY hZ hdis hsm ⊢
    refine (bnd_sum_le N _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (C ^ X.card * (B * r ^ (X.card - 16)) * ∏ b ∈ X, g b) ?_).trans
      (nsmul_le_nsmul_left (by positivity) (card_filter_le _ _))
    intro f hf
    rw [mem_filter, mem_pi] at hf
    obtain ⟨hf, hXeq, hex⟩ := hf
    have hcard : X.card ≤ Y.card + s * (comps G Z).card := by
      calc X.card ≤ Y.card + ((comps G Z).attach.biUnion fun W => sq (f W.1 W.2)).card := by
            conv_lhs => rw [hXeq]
            exact card_union_le _ _
        _ ≤ Y.card + (comps G Z).attach.card * s := by
            gcongr
            exact card_biUnion_le_card_mul _ _ _ fun W _ => hsq _
        _ = _ := by rw [card_attach, mul_comm]
    have hne : (X \ (Y ∪ Z)).Nonempty ∨ (comps G Y).Nonempty ∨ (comps G Z).attach.Nonempty := by
      by_cases h : (X \ (Y ∪ Z)).Nonempty
      · exact Or.inl h
      · right
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
        obtain ⟨x, hx⟩ := hX
        rcases mem_union.1 (h hx) with h | h
        · exact Or.inl (bnd_comps_nonempty ⟨x, h⟩)
        · exact Or.inr (attach_nonempty_iff.2 (bnd_comps_nonempty ⟨x, h⟩))
    refine (bnd_prod3_le N hne I (fun W => K W - bnd_J G I J W) _).trans ?_
    have e1 : ∏ b ∈ X \ (Y ∪ Z), N (I b) ≤ C ^ (X \ (Y ∪ Z)).card * ∏ b ∈ X \ (Y ∪ Z), g b := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => apply_nonneg N _) fun b _ => hI b
    have e2 : ∏ W ∈ comps G Y, N (K W - bnd_J G I J W) ≤
        A₂ ^ (comps G Y).card * r ^ (∑ W ∈ comps G Y, (W.card - 16)) * ∏ b ∈ Y, g b := by
      rw [← prod_const, ← prod_pow_eq_pow_sum, ← bnd_prod_comps (G := G) g Y, ← prod_mul_distrib,
        ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => apply_nonneg N _) fun W hW => hD W (bnd_mem_comps.1 hW).2.1
    have e3 : ∏ W ∈ (comps G Z).attach, N ((∏ c ∈ W.1, I c) * J (f W.1 W.2) W.1) ≤
        A₁ ^ (comps G Z).card * ∏ b ∈ Z, g b := by
      have : A₁ ^ (comps G Z).card * ∏ b ∈ Z, g b =
          ∏ W ∈ (comps G Z).attach, (A₁ * ∏ c ∈ W.1, g c) := by
        rw [prod_mul_distrib, prod_const, card_attach,
          prod_attach (comps G Z) (fun W => ∏ c ∈ W, g c), bnd_prod_comps]
      rw [this]
      exact prod_le_prod₀ (fun _ _ => apply_nonneg N _) fun W _ =>
        hJ W.1 (hsm _ W.2) _ (hf _ W.2)
    have p1 : 0 ≤ ∏ b ∈ X \ (Y ∪ Z), g b := prod_nonneg fun b _ => hg b
    have p2 : 0 ≤ ∏ b ∈ Y, g b := prod_nonneg fun b _ => hg b
    have p3 : 0 ≤ ∏ b ∈ Z, g b := prod_nonneg fun b _ => hg b
    have n2 : 0 ≤ ∏ W ∈ comps G Y, N (K W - bnd_J G I J W) :=
      prod_nonneg fun _ _ => apply_nonneg N _
    have n3 : 0 ≤ ∏ W ∈ (comps G Z).attach, N ((∏ c ∈ W.1, I c) * J (f W.1 W.2) W.1) :=
      prod_nonneg fun _ _ => apply_nonneg N _
    refine (mul_le_mul (mul_le_mul e1 e2 n2 (by positivity)) e3 n3 (by positivity)).trans ?_
    have hprod : (∏ b ∈ X \ (Y ∪ Z), g b) * ((∏ b ∈ Y, g b) * ∏ b ∈ Z, g b) = ∏ b ∈ X, g b := by
      rw [← prod_union hdis, prod_sdiff (union_subset hY hZ)]
    rw [← hprod]
    calc _ = C ^ (X \ (Y ∪ Z)).card *
          (A₂ ^ (comps G Y).card * r ^ (∑ W ∈ comps G Y, (W.card - 16)) *
            A₁ ^ (comps G Z).card) *
          ((∏ b ∈ X \ (Y ∪ Z), g b) * ((∏ b ∈ Y, g b) * ∏ b ∈ Z, g b)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hcount Y Z hP hcard hex)
          (by positivity) (by positivity)) (by positivity)
        exact pow_le_pow_right₀ hC (card_le_card sdiff_subset)
  calc N (bnd_RpPart G sq I K J P X) ≤ _ := bnd_sum_le N _ _
    _ ≤ _ := sum_le_sum hterm
    _ = (∑ p ∈ (bnd_pairs G X).filter P, ((comps G p.2).pi fun W => W).card : ℕ) •
          (C ^ X.card * (B * r ^ (X.card - 16)) * ∏ b ∈ X, g b) := by rw [sum_nsmul_assoc]
    _ ≤ (4 ^ X.card) • (C ^ X.card * (B * r ^ (X.card - 16)) * ∏ b ∈ X, g b) :=
        nsmul_le_nsmul_left (by positivity) (bnd_card_terms X _ (filter_subset _ _))
    _ = ((4 * C) ^ X.card * r ^ (X.card - 16)) * (B * ∏ b ∈ X, g b) := by
        rw [nsmul_eq_mul]; push_cast; rw [mul_pow]; ring
    _ ≤ ((4 * C) ^ 16 * q ^ (X.card - 16)) * (B * ∏ b ∈ X, g b) :=
        mul_le_mul_of_nonneg_right (bnd_absorb hr (by linarith) hq _) (by positivity)
    _ = _ := by ring

/-- The factors `K - J`: `α₂^c ∏ r^((|Y_i| - 16)₊) ≤ α₂ r^((|Y| - 16)₊)` if `c ≥ 1`. -/
theorem bnd_count_Y (h2 : 0 ≤ A₂) (hr : 0 ≤ r) (hr1 : r ≤ 1) (h2r : A₂ ≤ r ^ 16) {Y : Finset α}
    (hY : Y.Nonempty) :
    A₂ ^ (comps G Y).card * r ^ (∑ W ∈ comps G Y, (W.card - 16)) ≤ A₂ * r ^ (Y.card - 16) := by
  have hc := (bnd_comps_nonempty (G := G) hY).card_pos
  have hl := bnd_card_le (G := G) Y
  obtain ⟨n, hn⟩ : ∃ n, (comps G Y).card = n + 1 := ⟨_, (Nat.sub_add_cancel hc).symm⟩
  rw [hn] at hl ⊢
  calc A₂ ^ (n + 1) * r ^ (∑ W ∈ comps G Y, (W.card - 16))
      = A₂ * (A₂ ^ n * r ^ (∑ W ∈ comps G Y, (W.card - 16))) := by ring
    _ ≤ A₂ * ((r ^ 16) ^ n * r ^ (∑ W ∈ comps G Y, (W.card - 16))) := by gcongr
    _ = A₂ * r ^ (16 * n + ∑ W ∈ comps G Y, (W.card - 16)) := by rw [pow_add, pow_mul]
    _ ≤ A₂ * r ^ (Y.card - 16) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) h2

end bound

/-! ### The statements with real powers -/

/-- The hypotheses of Lemma 5, collected, except `|b^sq| ≤ s`. -/
structure bnd_Hyp5 (G : SimpleGraph α) (N : RingSeminorm R) (s : ℕ)
    (I : α → R) (K : Finset α → R) (J : α → Finset α → R) (g : α → ℝ)
    (ρ a δ C α₁ α₂ : ℝ) : Prop where
  g_nonneg : ∀ b, 0 ≤ g b
  rho_pos : 0 < ρ
  rho_lt : ρ < 1
  a_pos : 0 < a
  C_ge : 1 ≤ C
  C_le : 4 * C ≤ ρ ^ (-(a * δ))
  a1_nonneg : 0 ≤ α₁
  a1_le : α₁ ≤ ρ ^ (4 * a * s)
  a2_nonneg : 0 ≤ α₂
  a2_le : α₂ ≤ ρ ^ (16 * a)
  bound_I : ∀ b, N (I b) ≤ C * g b
  bound_J : ∀ W, Small G W → ∀ b ∈ W, N ((∏ c ∈ W, I c) * J b W) ≤ α₁ * ∏ c ∈ W, g c
  bound_D : ∀ W, Conn G W →
    N (K W - bnd_J G I J W) ≤ α₂ * wt G ρ W ^ a * ∏ c ∈ W, g c

section final
variable {N} {sq : α → Finset α} {s : ℕ} {I : α → R} {K : Finset α → R} {J : α → Finset α → R}
  {g : α → ℝ} {ρ a δ C α₁ α₂ : ℝ}

/-- `u = α₁ ^ (1/4)`. -/
theorem bnd_fourth (h : bnd_Hyp5 G N s I K J g ρ a δ C α₁ α₂) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ (ρ ^ a) ^ s ∧ u ≤ 1 ∧ α₁ = u ^ 4 ∧ α₁ ^ (3 / 2 : ℝ) = u ^ 6 ∧
      α₁ ^ (1 / 2 : ℝ) = u ^ 2 := by
  have h0 := h.a1_nonneg
  have hr : 0 ≤ ρ ^ a := Real.rpow_nonneg h.rho_pos.le _
  have hr1 : ρ ^ a ≤ 1 := Real.rpow_le_one h.rho_pos.le h.rho_lt.le h.a_pos.le
  have hu : α₁ ^ (1 / 4 : ℝ) ≤ (ρ ^ a) ^ s := by
    calc α₁ ^ (1 / 4 : ℝ) ≤ (ρ ^ (4 * a * s)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow h0 h.a1_le (by norm_num)
      _ = (ρ ^ a) ^ s := by
          rw [← Real.rpow_mul h.rho_pos.le, ← bnd_rpow_mul_nat h.rho_pos]
          congr 1
          ring
  refine ⟨α₁ ^ (1 / 4 : ℝ), by positivity, hu, hu.trans (pow_le_one₀ hr hr1), ?_, ?_, ?_⟩ <;>
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

/-- The terms of `Rp` without a factor `K - J`. -/
theorem bnd_lemma5_without (h : bnd_Hyp5 G N s I K J g ρ a δ C α₁ α₂)
    (hsq : ∀ b, (sq b).card ≤ s) {X : Finset α} (hX : Conn G X) :
    N (bnd_RpPart G sq I K J (fun p => p.1 = ∅) X) ≤
      (4 * C) ^ 16 * α₁ ^ (3 / 2 : ℝ) * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  obtain ⟨u, hu0, hu, hu1, e4, e6, -⟩ := bnd_fourth h
  have hr : 0 ≤ ρ ^ a := Real.rpow_nonneg h.rho_pos.le _
  have hr1 : ρ ^ a ≤ 1 := Real.rpow_le_one h.rho_pos.le h.rho_lt.le h.a_pos.le
  rw [bnd_wt_rpow h.rho_pos, bnd_wt_conn _ hX, e6]
  refine bnd_Rp_core N h.g_nonneg h.a1_nonneg h.a2_nonneg h.C_ge hr
    (bnd_room h.rho_pos h.C_le) h.bound_I h.bound_J (fun W hW => ?_) hsq
    (bnd_conn_nonempty hX) (by positivity) ?_
  · have := h.bound_D W hW
    rwa [bnd_wt_rpow h.rho_pos, bnd_wt_conn _ hW] at this
  · rintro Y Z hY hc hex
    simp only at hY
    subst hY
    simp only [card_empty, zero_add, true_and, not_le] at hc hex
    simp only [bnd_comps_empty, card_empty, pow_zero, sum_empty, one_mul]
    obtain ⟨n, hn⟩ : ∃ n, (comps G Z).card = n + 2 := ⟨_, (Nat.sub_add_cancel hex).symm⟩
    rw [hn] at hc ⊢
    calc α₁ ^ (n + 2) = u ^ 6 * (u ^ (3 * n) * u ^ (n + 2)) := by rw [e4]; ring
      _ ≤ u ^ 6 * (1 * ((ρ ^ a) ^ s) ^ (n + 2)) := by
          gcongr
          exact pow_le_one₀ hu0 hu1
      _ = u ^ 6 * (ρ ^ a) ^ (s * (n + 2)) := by rw [one_mul, pow_mul]
      _ ≤ u ^ 6 * (ρ ^ a) ^ (X.card - 16) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) (by positivity)

/-- The terms with a factor `K - J`, other than `(K - J)(X)`. -/
theorem bnd_lemma5_with (h : bnd_Hyp5 G N s I K J g ρ a δ C α₁ α₂)
    (hsq : ∀ b, (sq b).card ≤ s) {X : Finset α} (hX : Conn G X) :
    N (bnd_RpPart G sq I K J (fun p => p.1 ≠ ∅) X - (K X - bnd_J G I J X)) ≤
      (4 * C) ^ 16 * (α₁ ^ (1 / 2 : ℝ) * α₂) * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  obtain ⟨u, hu0, hu, hu1, e4, -, e2⟩ := bnd_fourth h
  have hr : 0 ≤ ρ ^ a := Real.rpow_nonneg h.rho_pos.le _
  have hr1 : ρ ^ a ≤ 1 := Real.rpow_le_one h.rho_pos.le h.rho_lt.le h.a_pos.le
  have h20 := h.a2_nonneg
  rw [bnd_Rp_single sq I K J hX, add_sub_cancel_left, bnd_wt_rpow h.rho_pos, bnd_wt_conn _ hX, e2]
  refine bnd_Rp_core N h.g_nonneg h.a1_nonneg h20 h.C_ge hr
    (bnd_room h.rho_pos h.C_le) h.bound_I h.bound_J (fun W hW => ?_) hsq
    (bnd_conn_nonempty hX) (by positivity) ?_
  · have := h.bound_D W hW
    rwa [bnd_wt_rpow h.rho_pos, bnd_wt_conn _ hW] at this
  · rintro Y Z ⟨hY, hZ⟩ hc -
    simp only at hY hZ
    have hz := (bnd_comps_nonempty (G := G) (ne_empty_iff_nonempty.1 hZ)).card_pos
    obtain ⟨n, hn⟩ : ∃ n, (comps G Z).card = n + 1 := ⟨_, (Nat.sub_add_cancel hz).symm⟩
    rw [hn] at hc ⊢
    have h16 : α₂ ≤ (ρ ^ a) ^ 16 :=
      h.a2_le.trans_eq (by exact_mod_cast bnd_rpow_mul_nat h.rho_pos a 16)
    have hu' : α₁ ^ (n + 1) ≤ u ^ 2 * (ρ ^ a) ^ (s * (n + 1)) := by
      calc α₁ ^ (n + 1) = u ^ 2 * (u ^ (3 * n + 1) * u ^ (n + 1)) := by rw [e4]; ring
        _ ≤ u ^ 2 * (1 * ((ρ ^ a) ^ s) ^ (n + 1)) := by
            gcongr
            exact pow_le_one₀ hu0 hu1
        _ = _ := by rw [one_mul, pow_mul]
    calc _ ≤ (α₂ * (ρ ^ a) ^ (Y.card - 16)) * (u ^ 2 * (ρ ^ a) ^ (s * (n + 1))) :=
          mul_le_mul (bnd_count_Y h20 hr hr1 h16 (ne_empty_iff_nonempty.1 hY)) hu'
            (pow_nonneg h.a1_nonneg _) (by positivity)
      _ = u ^ 2 * α₂ * (ρ ^ a) ^ (Y.card - 16 + s * (n + 1)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) (by positivity)

/-- All terms with a factor `K - J`. -/
theorem bnd_lemma5_with' (h : bnd_Hyp5 G N s I K J g ρ a δ C α₁ α₂)
    (hsq : ∀ b, (sq b).card ≤ s) {X : Finset α} (hX : Conn G X) :
    N (bnd_RpPart G sq I K J (fun p => p.1 ≠ ∅) X) ≤
      (4 * C) ^ 16 * α₂ * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  obtain ⟨u, hu0, hu, hu1, e4, -, -⟩ := bnd_fourth h
  have hr : 0 ≤ ρ ^ a := Real.rpow_nonneg h.rho_pos.le _
  have hr1 : ρ ^ a ≤ 1 := Real.rpow_le_one h.rho_pos.le h.rho_lt.le h.a_pos.le
  have h20 := h.a2_nonneg
  rw [bnd_wt_rpow h.rho_pos, bnd_wt_conn _ hX]
  refine bnd_Rp_core N h.g_nonneg h.a1_nonneg h20 h.C_ge hr
    (bnd_room h.rho_pos h.C_le) h.bound_I h.bound_J (fun W hW => ?_) hsq
    (bnd_conn_nonempty hX) h20 ?_
  · have := h.bound_D W hW
    rwa [bnd_wt_rpow h.rho_pos, bnd_wt_conn _ hW] at this
  · rintro Y Z hY hc -
    simp only at hY
    have h16 : α₂ ≤ (ρ ^ a) ^ 16 :=
      h.a2_le.trans_eq (by exact_mod_cast bnd_rpow_mul_nat h.rho_pos a 16)
    have hu' : α₁ ^ (comps G Z).card ≤ (ρ ^ a) ^ (s * (comps G Z).card) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ h.a1_nonneg ?_ _
      calc α₁ = u * u ^ 3 := by rw [e4]; ring
        _ ≤ u * 1 := by
            gcongr
            exact pow_le_one₀ hu0 hu1
        _ ≤ _ := by rwa [mul_one]
    calc _ ≤ (α₂ * (ρ ^ a) ^ (Y.card - 16)) * (ρ ^ a) ^ (s * (comps G Z).card) :=
          mul_le_mul (bnd_count_Y h20 hr hr1 h16 (ne_empty_iff_nonempty.1 hY)) hu'
            (pow_nonneg h.a1_nonneg _) (by positivity)
      _ = α₂ * (ρ ^ a) ^ (Y.card - 16 + s * (comps G Z).card) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) (by positivity)

/-- **Lemma 5, first claim.** -/
theorem bnd_lemma5_first (h : bnd_Hyp5 G N s I K J g ρ a δ C α₁ α₂)
    (hsq : ∀ b, (sq b).card ≤ s) {X : Finset α} (hX : Conn G X) :
    N (bnd_Rp G sq I K J X) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₂) * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  rw [bnd_Rp_split]
  refine (map_add_le_add N _ _).trans
    ((add_le_add (bnd_lemma5_without h hsq hX) (bnd_lemma5_with' h hsq hX)).trans_eq ?_)
  ring

/-- **Lemma 5, second claim.** -/
theorem bnd_lemma5_second (h : bnd_Hyp5 G N s I K J g ρ a δ C α₁ α₂)
    (hsq : ∀ b, (sq b).card ≤ s) {X : Finset α} (hX : Conn G X) :
    N (bnd_Rp G sq I K J X - (K X - bnd_J G I J X)) ≤
      (4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₁ ^ (1 / 2 : ℝ) * α₂) *
        wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  rw [bnd_Rp_split, add_sub_assoc]
  refine (map_add_le_add N _ _).trans
    ((add_le_add (bnd_lemma5_without h hsq hX) (bnd_lemma5_with h hsq hX)).trans_eq ?_)
  ring

end final

end Rg
