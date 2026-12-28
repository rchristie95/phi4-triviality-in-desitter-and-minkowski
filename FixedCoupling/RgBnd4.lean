import FixedCoupling.RgBnd

/-!
# Reblocking (T6 note, Lemma 6; `small_coupling_revised.tex`, (T6)(e))

Main results, for `X` = closure of `Y`, `X` connected, `Z ⊆ Y`, `β = a (1 + ξ)` and
`F(Y, Z) = ε^|Z| ∏_{S component of Y \ Z} λ A^a(S)` (`Rg.bnd_F`):
* `Rg.bnd_lemma6_none`: `c = 0`, `|Z| ≥ k`, `k ≤ 16`: `F ≤ ε^k A₊^β(X)`;
* `Rg.bnd_lemma6_one`: `c ≥ 1`: `F ≤ λ A₊^β(X)`;
* `Rg.bnd_lemma6_one_Z`: `c ≥ 1`, `|Z| ≥ 1`: `F ≤ ρ^(-β) ε λ A₊^β(X)`;
* `Rg.bnd_lemma6_two`: `c ≥ 2`: `F ≤ λ^(3/2) A₊^β(X)`;
* `Rg.bnd_lemma6_count`: at most `3^m` pairs, if the preimage of `X` has at most `m` blocks;
* `Rg.bnd_lemma6_absorb`: `E^|X| A₊^β(X) ≤ E^16 A₊^(β - aδ)(X)`;
* `Rg.bnd_lemma6_sum`: these together, for the sum over any family of pairs.

How the formal statements differ from the written ones.
* `cl : α → β'` is any map from the blocks of one scale to those of the next, `G` and `H` any graphs.
  The closure of `Y` is `Y.image cl`. For `ℤ⁴` this is `clos L Y`.
* The conclusion of Lemma 1 (c), `(1 + ξ) (|S'| - 16)₊ ≤ (|S| - 16)₊` for connected `S`, is the
  EXPLICIT hypothesis `bnd_Closure G cl ξ`. `RgBnd5` removes it on `ℤ⁴` and on the torus for
  `L ≥ 81`, `ξ = 1/625`, by the theorems of `RgClos2`.
* `ξ ≥ 0` is explicit, as are `0 ≤ ε` and `0 ≤ λ`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Rg

variable {α β' : Type*} [DecidableEq α] [DecidableEq β'] {G : SimpleGraph α} {H : SimpleGraph β'}

/-- The conclusion of Lemma 1 (c), for the closure map `cl`. -/
def bnd_Closure (G : SimpleGraph α) (cl : α → β') (ξ : ℝ) : Prop :=
  ∀ S : Finset α, Conn G S →
    (1 + ξ) * (((S.image cl).card - 16 : ℕ) : ℝ) ≤ ((S.card - 16 : ℕ) : ℝ)

/-- `F(Y, Z) = ε^|Z| ∏ λ A^a(S_i)`, over the components `S_i` of `Y \ Z`. -/
noncomputable def bnd_F (G : SimpleGraph α) (ρ a ε l : ℝ) (Y Z : Finset α) : ℝ :=
  ε ^ Z.card * ∏ S ∈ comps G (Y \ Z), l * wt G ρ S ^ a

theorem bnd_F_nonneg {ρ a ε l : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) (hl : 0 ≤ l) (Y Z : Finset α) :
    0 ≤ bnd_F G ρ a ε l Y Z := by
  unfold bnd_F
  refine mul_nonneg (pow_nonneg hε _) (prod_nonneg fun S _ => mul_nonneg hl ?_)
  rw [bnd_wt_eq]
  positivity

/-- `|X| ≤ ∑ |S_i'| + |Z|`. -/
theorem bnd_card_closure (cl : α → β') {Y Z : Finset α} (hZ : Z ⊆ Y) :
    (Y.image cl).card ≤ ∑ S ∈ comps G (Y \ Z), (S.image cl).card + Z.card := by
  have h1 : Y.image cl = ((comps G (Y \ Z)).biUnion fun S => S.image cl) ∪ Z.image cl := by
    conv_lhs => rw [← sdiff_union_of_subset hZ, image_union, ← bnd_biUnion_comps (G := G) (Y \ Z),
      biUnion_image]
    rfl
  rw [h1]
  exact (card_union_le _ _).trans (add_le_add card_biUnion_le card_image_le)

theorem bnd_card_closure' (cl : α → β') {Y Z : Finset α} (hZ : Z ⊆ Y) :
    (Y.image cl).card ≤ 16 * (comps G (Y \ Z)).card +
      ∑ S ∈ comps G (Y \ Z), ((S.image cl).card - 16) + Z.card := by
  refine (bnd_card_closure (G := G) cl hZ).trans (Nat.add_le_add_right ?_ _)
  have h : ∑ S ∈ comps G (Y \ Z), (S.image cl).card ≤
      ∑ S ∈ comps G (Y \ Z), (16 + ((S.image cl).card - 16)) := sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  omega

section
variable {cl : α → β'} {ρ a ξ ε l : ℝ}

/-- By Lemma 1 (c), `A^a(S) ≤ ρ^(β (|S'| - 16)₊)` for connected `S`. -/
theorem bnd_wt_closure (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    {S : Finset α} (hS : Conn G S) :
    wt G ρ S ^ a ≤ (ρ ^ (a * (1 + ξ))) ^ ((S.image cl).card - 16) := by
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hS, ← bnd_rpow_mul_nat hρ, ← bnd_rpow_mul_nat hρ]
  apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
  have := mul_le_mul_of_nonneg_left (hc S hS) ha.le
  linarith

/-- `F ≤ ε^|Z| λ^c R^(∑ (|S_i'| - 16)₊)` with `R = ρ^β`. -/
theorem bnd_F_le (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (Y Z : Finset α) :
    bnd_F G ρ a ε l Y Z ≤ ε ^ Z.card * (l ^ (comps G (Y \ Z)).card *
      (ρ ^ (a * (1 + ξ))) ^ (∑ S ∈ comps G (Y \ Z), ((S.image cl).card - 16))) := by
  unfold bnd_F
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε _)
  rw [← prod_const, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun S _ => mul_nonneg hl ?_) fun S hS =>
    mul_le_mul_of_nonneg_left (bnd_wt_closure hc hρ hρ1 ha (bnd_mem_comps.1 hS).2.1) hl
  rw [bnd_wt_eq]
  positivity

/-- `λ = t²` with `t ≤ R^16`. -/
theorem bnd_sqrt_l (hρ : 0 < ρ) {b : ℝ} (hlρ : l ≤ ρ ^ (32 * b)) :
    Real.sqrt l ≤ (ρ ^ b) ^ 16 := by
  rw [Real.sqrt_le_left (by positivity)]
  refine hlρ.trans_eq ?_
  rw [← pow_mul]
  exact_mod_cast bnd_rpow_mul_nat hρ b 32

/-- **Lemma 6, `c = 0`.** -/
theorem bnd_lemma6_none (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (hξ : 0 ≤ ξ) (hερ : ε ≤ ρ ^ (a * (1 + ξ))) {Y Z : Finset α}
    (hZ : Z ⊆ Y) (hX : Conn H (Y.image cl)) (h0 : (comps G (Y \ Z)).card = 0) {k : ℕ}
    (hk : k ≤ Z.card) (hk16 : k ≤ 16) :
    bnd_F G ρ a ε l Y Z ≤ ε ^ k * wt H ρ (Y.image cl) ^ (a * (1 + ξ)) := by
  have hR : 0 ≤ ρ ^ (a * (1 + ξ)) := Real.rpow_nonneg hρ.le _
  have hR1 : ρ ^ (a * (1 + ξ)) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by positivity)
  have hcard := bnd_card_closure' (G := G) cl hZ
  refine (bnd_F_le hc hρ hρ1 ha hε hl Y Z).trans ?_
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hX]
  rw [card_eq_zero] at h0
  rw [h0] at hcard ⊢
  simp only [card_empty, sum_empty, pow_zero, mul_one, mul_zero, zero_add] at hcard ⊢
  calc ε ^ Z.card = ε ^ k * ε ^ (Z.card - k) := by rw [← pow_add]; congr 1; omega
    _ ≤ ε ^ k * (ρ ^ (a * (1 + ξ))) ^ (Z.card - k) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR hR1 (by omega)) (by positivity)

/-- **Lemma 6, `c ≥ 1`.** -/
theorem bnd_lemma6_one (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (hξ : 0 ≤ ξ) (hερ : ε ≤ ρ ^ (a * (1 + ξ)))
    (hlρ : l ≤ ρ ^ (32 * (a * (1 + ξ)))) {Y Z : Finset α}
    (hZ : Z ⊆ Y) (hX : Conn H (Y.image cl)) (h1 : 1 ≤ (comps G (Y \ Z)).card) :
    bnd_F G ρ a ε l Y Z ≤ l * wt H ρ (Y.image cl) ^ (a * (1 + ξ)) := by
  have hR : 0 ≤ ρ ^ (a * (1 + ξ)) := Real.rpow_nonneg hρ.le _
  have hR1 : ρ ^ (a * (1 + ξ)) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by positivity)
  have hcard := bnd_card_closure' (G := G) cl hZ
  refine (bnd_F_le hc hρ hρ1 ha hε hl Y Z).trans ?_
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hX]
  have ht := bnd_sqrt_l hρ hlρ
  have ht0 := Real.sqrt_nonneg l
  have ht1 : Real.sqrt l ≤ 1 := ht.trans (pow_le_one₀ hR hR1)
  have hs : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl
  generalize ρ ^ (a * (1 + ξ)) = r at *
  generalize Real.sqrt l = t at *
  obtain ⟨n, hn⟩ : ∃ n, (comps G (Y \ Z)).card = n + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  rw [hn] at hcard ⊢
  generalize ∑ S ∈ comps G (Y \ Z), ((S.image cl).card - 16) = T at *
  have hln : l ^ (n + 1) ≤ l * (r ^ 16) ^ n := by
    calc l ^ (n + 1) = l * (t ^ n * t ^ n) := by rw [← hs]; ring
      _ ≤ l * (1 * (r ^ 16) ^ n) := by
          gcongr
          exact pow_le_one₀ ht0 ht1
      _ = _ := by rw [one_mul]
  calc ε ^ Z.card * (l ^ (n + 1) * r ^ T) ≤ r ^ Z.card * ((l * (r ^ 16) ^ n) * r ^ T) := by gcongr
    _ = l * r ^ (Z.card + 16 * n + T) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR hR1 (by omega)) hl

/-- **Lemma 6, `c ≥ 1` and `|Z| ≥ 1`.** -/
theorem bnd_lemma6_one_Z (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (hξ : 0 ≤ ξ) (hερ : ε ≤ ρ ^ (a * (1 + ξ)))
    (hlρ : l ≤ ρ ^ (32 * (a * (1 + ξ)))) {Y Z : Finset α}
    (hZ : Z ⊆ Y) (hX : Conn H (Y.image cl)) (h1 : 1 ≤ (comps G (Y \ Z)).card)
    (hZ1 : 1 ≤ Z.card) :
    bnd_F G ρ a ε l Y Z ≤
      ρ ^ (-(a * (1 + ξ))) * ε * l * wt H ρ (Y.image cl) ^ (a * (1 + ξ)) := by
  have hR : 0 < ρ ^ (a * (1 + ξ)) := Real.rpow_pos_of_pos hρ _
  have hR1 : ρ ^ (a * (1 + ξ)) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by positivity)
  have hcard := bnd_card_closure' (G := G) cl hZ
  refine (bnd_F_le hc hρ hρ1 ha hε hl Y Z).trans ?_
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hX, Real.rpow_neg hρ.le]
  have ht := bnd_sqrt_l hρ hlρ
  have ht0 := Real.sqrt_nonneg l
  have ht1 : Real.sqrt l ≤ 1 := ht.trans (pow_le_one₀ hR.le hR1)
  have hs : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl
  generalize ρ ^ (a * (1 + ξ)) = r at *
  generalize Real.sqrt l = t at *
  obtain ⟨n, hn⟩ : ∃ n, (comps G (Y \ Z)).card = n + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  obtain ⟨m, hm⟩ : ∃ m, Z.card = m + 1 := ⟨_, (Nat.sub_add_cancel hZ1).symm⟩
  rw [hn, hm] at hcard
  rw [hn, hm]
  generalize ∑ S ∈ comps G (Y \ Z), ((S.image cl).card - 16) = T at *
  have hln : l ^ (n + 1) ≤ l * (r ^ 16) ^ n := by
    calc l ^ (n + 1) = l * (t ^ n * t ^ n) := by rw [← hs]; ring
      _ ≤ l * (1 * (r ^ 16) ^ n) := by
          gcongr
          exact pow_le_one₀ ht0 ht1
      _ = _ := by rw [one_mul]
  calc ε ^ (m + 1) * (l ^ (n + 1) * r ^ T) = ε * ε ^ m * (l ^ (n + 1) * r ^ T) := by ring
    _ ≤ ε * r ^ m * ((l * (r ^ 16) ^ n) * r ^ T) := by gcongr
    _ = r⁻¹ * ε * l * r ^ (m + 1 + 16 * n + T) := by
        rw [pow_add, pow_add, pow_mul]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.le hR1 (by omega))
        (by positivity)

/-- **Lemma 6, `c ≥ 2`.** -/
theorem bnd_lemma6_two (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (hξ : 0 ≤ ξ) (hερ : ε ≤ ρ ^ (a * (1 + ξ)))
    (hlρ : l ≤ ρ ^ (32 * (a * (1 + ξ)))) {Y Z : Finset α}
    (hZ : Z ⊆ Y) (hX : Conn H (Y.image cl)) (h2 : 2 ≤ (comps G (Y \ Z)).card) :
    bnd_F G ρ a ε l Y Z ≤ l ^ (3 / 2 : ℝ) * wt H ρ (Y.image cl) ^ (a * (1 + ξ)) := by
  have hR : 0 ≤ ρ ^ (a * (1 + ξ)) := Real.rpow_nonneg hρ.le _
  have hR1 : ρ ^ (a * (1 + ξ)) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by positivity)
  have hcard := bnd_card_closure' (G := G) cl hZ
  have h3 : l ^ (3 / 2 : ℝ) = Real.sqrt l ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl]; norm_num
  refine (bnd_F_le hc hρ hρ1 ha hε hl Y Z).trans ?_
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hX, h3]
  have ht := bnd_sqrt_l hρ hlρ
  have ht0 := Real.sqrt_nonneg l
  have ht1 : Real.sqrt l ≤ 1 := ht.trans (pow_le_one₀ hR hR1)
  have hs : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl
  generalize ρ ^ (a * (1 + ξ)) = r at *
  generalize Real.sqrt l = t at *
  obtain ⟨n, hn⟩ : ∃ n, (comps G (Y \ Z)).card = n + 2 := ⟨_, (Nat.sub_add_cancel h2).symm⟩
  rw [hn] at hcard ⊢
  generalize ∑ S ∈ comps G (Y \ Z), ((S.image cl).card - 16) = T at *
  have hln : l ^ (n + 2) ≤ t ^ 3 * (r ^ 16) ^ (n + 1) := by
    calc l ^ (n + 2) = t ^ 3 * (t ^ n * t ^ (n + 1)) := by rw [← hs]; ring
      _ ≤ t ^ 3 * (1 * (r ^ 16) ^ (n + 1)) := by
          gcongr
          exact pow_le_one₀ ht0 ht1
      _ = _ := by rw [one_mul]
  calc ε ^ Z.card * (l ^ (n + 2) * r ^ T)
      ≤ r ^ Z.card * ((t ^ 3 * (r ^ 16) ^ (n + 1)) * r ^ T) := by gcongr
    _ = t ^ 3 * r ^ (Z.card + 16 * (n + 1) + T) := by
        rw [pow_add r, pow_add r, pow_mul r]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR hR1 (by omega)) (by positivity)

end

/-- **Lemma 6, number of pairs.** `P` contains every block whose image lies in `X`. -/
theorem bnd_lemma6_count (cl : α → β') {X : Finset β'} {P : Finset α} {m : ℕ}
    (hP : ∀ x, cl x ∈ X → x ∈ P) (hm : P.card ≤ m) :
    {p : Finset α × Finset α | p.2 ⊆ p.1 ∧ p.1.image cl = X}.Finite ∧
    {p : Finset α × Finset α | p.2 ⊆ p.1 ∧ p.1.image cl = X}.ncard ≤ 3 ^ m := by
  set Q : Finset (Finset α × Finset α) :=
    (P.powerset.sigma fun Y => Y.powerset).image fun q => (q.1, q.2) with hQ
  have hsub : {p : Finset α × Finset α | p.2 ⊆ p.1 ∧ p.1.image cl = X} ⊆ (Q : Set _) := by
    rintro ⟨Y, Z⟩ ⟨h1, h2⟩
    rw [mem_coe, hQ, mem_image]
    refine ⟨⟨Y, Z⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_powerset]
    refine ⟨fun x hx => hP x ?_, h1⟩
    rw [← h2]
    exact mem_image_of_mem _ hx
  refine ⟨Q.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub Q.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc Q.card ≤ _ := card_image_le
    _ = ∑ Y ∈ P.powerset, 2 ^ Y.card := by simp [card_sigma]
    _ = 3 ^ P.card := by
        have := sum_pow_mul_eq_add_pow (2 : ℕ) 1 P
        simpa using this
    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- **Lemma 6, last claim.** -/
theorem bnd_lemma6_absorb {ρ b c E : ℝ} (hρ : 0 < ρ) (hE : 1 ≤ E) (hEρ : E ≤ ρ ^ (-c))
    {X : Finset β'} (hX : Conn H X) :
    E ^ X.card * wt H ρ X ^ b ≤ E ^ 16 * wt H ρ X ^ (b - c) := by
  rw [bnd_wt_rpow hρ, bnd_wt_rpow hρ, bnd_wt_conn _ hX, bnd_wt_conn _ hX]
  refine bnd_absorb (by positivity) hE ?_ _
  calc E * ρ ^ b ≤ ρ ^ (-c) * ρ ^ b := by gcongr
    _ = ρ ^ (b - c) := by rw [← Real.rpow_add hρ]; ring_nf

/-- The sum over a family of pairs, each term with a constant `C` per block of the next scale:
if every `F` of the family is at most `M A₊^β(X)`, the sum is at most `E^16 M A₊^(β - c)(X)`, as
soon as `3^n C ≤ E ≤ ρ^(-c)`, where `n` bounds the number of blocks in one block of the next
scale. (Used for Map 3 in the draft.) -/
theorem bnd_lemma6_sum {ρ a b c ε l C E M : ℝ} (cl : α → β') {X : Finset β'} {P : Finset α} {n : ℕ}
    (hP : ∀ x, cl x ∈ X → x ∈ P) (hn : P.card ≤ n * X.card) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hE : 1 ≤ E) (hCE : 3 ^ n * C ≤ E) (hEρ : E ≤ ρ ^ (-c)) (hM : 0 ≤ M)
    (hX : Conn H X) (T : Finset (Finset α × Finset α))
    (hT : ∀ p ∈ T, p.2 ⊆ p.1 ∧ p.1.image cl = X)
    (hF : ∀ p ∈ T, bnd_F G ρ a ε l p.1 p.2 ≤ M * wt H ρ X ^ b) :
    ∑ p ∈ T, C ^ X.card * bnd_F G ρ a ε l p.1 p.2 ≤ E ^ 16 * M * wt H ρ X ^ (b - c) := by
  have h1 : T.card ≤ 3 ^ (n * X.card) := by
    obtain ⟨hf, hc⟩ := bnd_lemma6_count cl hP hn
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun p hp => hT p hp) hf).trans hc
  have hw : 0 ≤ wt H ρ X ^ b := by rw [bnd_wt_eq]; positivity
  calc ∑ p ∈ T, C ^ X.card * bnd_F G ρ a ε l p.1 p.2
      ≤ ∑ p ∈ T, C ^ X.card * (M * wt H ρ X ^ b) :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hF p hp) (by positivity)
    _ = T.card * (C ^ X.card * (M * wt H ρ X ^ b)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 ^ (n * X.card) : ℕ) * (C ^ X.card * (M * wt H ρ X ^ b)) := by
        gcongr
    _ = (3 ^ n * C) ^ X.card * wt H ρ X ^ b * M := by push_cast; rw [mul_pow, pow_mul]; ring
    _ ≤ E ^ X.card * wt H ρ X ^ b * M := by gcongr
    _ ≤ E ^ 16 * wt H ρ X ^ (b - c) * M :=
        mul_le_mul_of_nonneg_right (bnd_lemma6_absorb hρ hE hEρ hX) hM
    _ = _ := by ring

end Rg
