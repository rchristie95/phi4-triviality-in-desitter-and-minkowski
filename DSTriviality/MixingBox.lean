import DSTriviality.CurrentMixing

/-!
# Boxes in `ℤ⁴`

The sites are embedded in `ℤ⁴` by `p`, and the origin of the boxes is `0`.  Counting of boundary edges, and the bounds of
`lem:back` and `lem:coarse` with (H1), (C1), (C2) inserted.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

abbrev Z4 := Fin 4 → ℤ

/-- The maximum norm. -/
def nrm (v : Z4) : ℕ := univ.sup fun i => (v i).natAbs

lemma nrm_le {v : Z4} {r : ℕ} : nrm v ≤ r ↔ ∀ i, (v i).natAbs ≤ r := by simp [nrm]

lemma le_nrm (v : Z4) (i : Fin 4) : (v i).natAbs ≤ nrm v := nrm_le.1 le_rfl i

lemma nrm_sub_le (v w : Z4) : nrm (v - w) ≤ nrm v + nrm w := nrm_le.2 fun i => by
  have a := le_nrm v i
  have b := le_nrm w i
  rw [Pi.sub_apply]; omega

lemma le_nrm_sub (v w : Z4) : nrm v ≤ nrm (v - w) + nrm w := nrm_le.2 fun i => by
  have a := le_nrm (v - w) i
  have b := le_nrm w i
  rw [Pi.sub_apply] at a; omega

lemma nrm_sub_comm (v w : Z4) : nrm (v - w) = nrm (w - v) := by
  unfold nrm
  congr 1; funext i
  rw [Pi.sub_apply, Pi.sub_apply]; omega

lemma nrm_pos {v : Z4} (h : v ≠ 0) : 0 < nrm v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have := le_nrm v i
  have : v i ≠ 0 := hi
  omega

/-- Nearest neighbours in `ℤ⁴`. -/
def nn (v w : Z4) : Prop := ∃ i, ∃ e : Bool, w = Function.update v i (v i + if e then 1 else -1)

lemma nn_nrm {v w : Z4} (h : nn v w) : nrm w ≤ nrm v + 1 ∧ nrm v ≤ nrm w + 1 := by
  obtain ⟨i, e, rfl⟩ := h
  constructor <;> refine nrm_le.2 fun j => ?_
  · have := le_nrm v j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; split_ifs <;> omega
    · rw [Function.update_of_ne hj]; omega
  · have := le_nrm (Function.update v i (v i + if e then 1 else -1)) j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self] at this; cases e <;> simp only [ite_true, Bool.false_eq_true, ite_false] at this ⊢ <;> omega
    · rw [Function.update_of_ne hj] at this; omega

/-- The edges that leave the box of radius `r`. -/
def edges (r : ℕ) : Finset (Z4 × Z4) :=
  univ.biUnion fun q : Fin 4 × Bool => (Fintype.piFinset fun j => if j = q.1 then ({if q.2 then (r : ℤ) else -r} : Finset ℤ)
    else Icc (-r : ℤ) r).image fun v => (v, Function.update v q.1 (v q.1 + if q.2 then 1 else -1))

lemma edges_card (r : ℕ) : (edges r).card ≤ 8 * (2 * r + 1) ^ 3 := by
  refine card_biUnion_le.trans ?_
  have : ∀ q ∈ (univ : Finset (Fin 4 × Bool)), ((Fintype.piFinset fun j => if j = q.1 then
      ({if q.2 then (r : ℤ) else -r} : Finset ℤ) else Icc (-r : ℤ) r).image
        fun v => (v, Function.update v q.1 (v q.1 + if q.2 then 1 else -1))).card ≤ (2 * r + 1) ^ 3 := fun q _ => by
    refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have h1 : ∀ j, (if j = q.1 then ({if q.2 then (r : ℤ) else -r} : Finset ℤ) else Icc (-r : ℤ) r).card
        = if j = q.1 then 1 else 2 * r + 1 := fun j => by
      split_ifs
      · simp
      · simp
      · rw [Int.card_Icc]; omega
    rw [prod_congr rfl fun j _ => h1 j, prod_ite, prod_const_one, one_mul, prod_const, filter_ne' univ q.1,
      card_erase_of_mem (mem_univ _)]
    simp
  refine (sum_le_sum this).trans ?_
  simp

lemma mem_edges {r : ℕ} {v w : Z4} (h : nn v w) (hv : nrm v ≤ r) (hw : r < nrm w) : (v, w) ∈ edges r := by
  obtain ⟨i, e, rfl⟩ := h
  refine mem_biUnion.2 ⟨(i, e), mem_univ _, mem_image.2 ⟨v, Fintype.mem_piFinset.2 fun j => ?_, rfl⟩⟩
  have hj := nrm_le.1 hv j
  by_cases hji : j = i
  · subst hji
    simp only [ite_true, mem_singleton]
    by_contra k
    refine absurd hw (not_lt.2 (nrm_le.2 fun l => ?_))
    by_cases hl : l = j
    · subst hl; rw [Function.update_self]
      cases e <;> simp only [ite_true, Bool.false_eq_true, ite_false] at k ⊢ <;> omega
    · rw [Function.update_of_ne hl]; exact nrm_le.1 hv l
  · simp only [hji, ite_false, mem_Icc]; omega

section
variable {V : Type*} [Fintype V] [DecidableEq V] (p : V → Z4)

/-- The box `Λ_r`. -/
def bx (r : ℕ) : Finset V := {v | nrm (p v) ≤ r}

variable {p}

lemma mem_bx {r : ℕ} {v : V} : v ∈ bx p r ↔ nrm (p v) ≤ r := by simp [bx]

lemma bx_mono {r s : ℕ} (h : r ≤ s) : bx p r ⊆ bx p s := fun _ k => mem_bx.2 ((mem_bx.1 k).trans h)

open Classical in
/-- **Boundary edges**: at most `216 r³` of them leave `Λ_r`. -/
lemma edge_sum (hp : Function.Injective p) {r : ℕ} (hr : 1 ≤ r) {f : V → V → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ v v', nrm (p v) ≤ r → r < nrm (p v') → nn (p v) (p v') → f v v' ≤ B) :
    ∑ v ∈ bx p r, ∑ v' ∈ (bx p r)ᶜ, (if nn (p v) (p v') then f v v' else 0) ≤ 216 * (r : ℝ≥0∞) ^ 3 * B := by
  rw [← sum_product', ← sum_filter]
  refine (sum_le_card_nsmul _ _ B fun q hq => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    exact h _ _ (mem_bx.1 h3) (not_le.1 fun k => mem_compl.1 h4 (mem_bx.2 k)) h2
  · rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have c1 : (((bx p r) ×ˢ (bx p r)ᶜ).filter fun q : V × V => nn (p q.1) (p q.2)).card ≤ (edges r).card :=
      card_le_card_of_injOn (fun q => (p q.1, p q.2)) (fun q hq => by
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hq)
        obtain ⟨h3, h4⟩ := mem_product.1 h1
        exact mem_coe.2 (mem_edges h2 (mem_bx.1 h3) (not_le.1 fun k => mem_compl.1 h4 (mem_bx.2 k))))
        fun q _ q' _ e => Prod.ext (hp (Prod.ext_iff.1 e).1) (hp (Prod.ext_iff.1 e).2)
    have c2 : 8 * (2 * r + 1) ^ 3 ≤ 216 * r ^ 3 := by
      calc 8 * (2 * r + 1) ^ 3 ≤ 8 * (3 * r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
        _ = _ := by ring
    exact_mod_cast c1.trans ((edges_card r).trans c2)

/-! ## The two-point function -/

variable {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q J : ℝ≥0) (p)

/-- What is used about the two-point function `G` of the system and that of the critical homogeneous model, `G₀`:
(H1), and the bounds (C1), (C2) for `v ≠ 0`. -/
structure Prop4 (G₀ : Z4 → ℝ) (L : ℕ) (η C₁ c₂ : ℝ) : Prop where
  J0 : 0 < J
  C0 : 0 ≤ C₁
  c0 : 0 < c₂
  η0 : 0 ≤ η
  η1 : η ≤ 1 / 2
  H1 : ∀ x y, 2 * nrm (p x) ≤ L → 2 * nrm (p y) ≤ L → |(GG K Q x y).toReal / G₀ (p x - p y) - 1| ≤ η
  C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2
  C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v

variable {p K Q J} {G₀ : Z4 → ℝ} {L : ℕ} {η C₁ c₂ : ℝ}

lemma Prop4.up (A : Prop4 p K Q J G₀ L η C₁ c₂) {x y : V} (hx : 2 * nrm (p x) ≤ L) (hy : 2 * nrm (p y) ≤ L) {d : ℕ}
    (hd : 0 < d) (h : d ≤ nrm (p x - p y)) : (J : ℝ≥0∞) * GG K Q x y ≤ ENNReal.ofReal (2 * C₁ / (d : ℝ) ^ 2) := by
  have h0 : p x - p y ≠ 0 := fun k => by
    have z : nrm 0 = 0 := by simp [nrm]
    rw [k, z] at h; omega
  have n0 : (0 : ℝ) < nrm (p x - p y) := by exact_mod_cast nrm_pos h0
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hJ : (0 : ℝ) < J := by exact_mod_cast A.J0
  have g0 : 0 < G₀ (p x - p y) := by
    have := (div_pos A.c0 (pow_pos n0 3)).trans_le (A.C2 _ h0)
    exact pos_of_mul_pos_right this hJ.le
  have h1 := (abs_le.1 (A.H1 x y hx hy)).2
  have h2 : (GG K Q x y).toReal ≤ 2 * G₀ (p x - p y) := by
    rw [← div_le_iff₀ g0]; linarith [A.η1]
  rw [← ENNReal.ofReal_toReal (GG_ne_top K Q x y), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hJ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (J : ℝ) * (GG K Q x y).toReal ≤ J * (2 * G₀ (p x - p y)) := mul_le_mul_of_nonneg_left h2 hJ.le
    _ = 2 * (J * G₀ (p x - p y)) := by ring
    _ ≤ 2 * (C₁ / (nrm (p x - p y) : ℝ) ^ 2) := by linarith [A.C1 _ h0]
    _ ≤ 2 * (C₁ / (d : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left A.C0 (by positivity) ?_) (by norm_num)
        exact pow_le_pow_left₀ d0.le (by exact_mod_cast h) 2
    _ = _ := by ring

lemma Prop4.lo (A : Prop4 p K Q J G₀ L η C₁ c₂) {x y : V} (hx : 2 * nrm (p x) ≤ L) (hy : 2 * nrm (p y) ≤ L)
    (h0 : p x - p y ≠ 0) {d : ℕ} (h : nrm (p x - p y) ≤ d) :
    ENNReal.ofReal (c₂ / (2 * (d : ℝ) ^ 3)) ≤ (J : ℝ≥0∞) * GG K Q x y := by
  have n0 : (0 : ℝ) < nrm (p x - p y) := by exact_mod_cast nrm_pos h0
  have hJ : (0 : ℝ) < J := by exact_mod_cast A.J0
  have g0 : 0 < G₀ (p x - p y) := by
    have := (div_pos A.c0 (pow_pos n0 3)).trans_le (A.C2 _ h0)
    exact pos_of_mul_pos_right this hJ.le
  have h1 := (abs_le.1 (A.H1 x y hx hy)).1
  have h2 : 1 / 2 * G₀ (p x - p y) ≤ (GG K Q x y).toReal := by
    rw [← le_div_iff₀ g0]; linarith [A.η1]
  rw [← ENNReal.ofReal_toReal (GG_ne_top K Q x y), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hJ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc c₂ / (2 * (d : ℝ) ^ 3) ≤ c₂ / (2 * (nrm (p x - p y) : ℝ) ^ 3) := by
        refine div_le_div_of_nonneg_left A.c0.le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n0.le (by exact_mod_cast h) 3) (by norm_num)
    _ = 1 / 2 * (c₂ / (nrm (p x - p y) : ℝ) ^ 3) := by field_simp
    _ ≤ 1 / 2 * (J * G₀ (p x - p y)) := by linarith [A.C2 _ h0]
    _ = J * (1 / 2 * G₀ (p x - p y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hJ.le

open Classical in
/-- **Coarse connections** between `Λ_{r₁}` and the outside of `Λ_{r₂}`: at most `C r₁³ / r₂`. -/
lemma coB_box (A : Prop4 p K Q J G₀ L η C₁ c₂) (hp : Function.Injective p) {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁)
    (h2 : 2 * r₁ + 2 ≤ r₂) (hL : 2 * r₂ + 2 ≤ L) :
    coB K Q (fun v w => nn (p v) (p w)) J (bx p r₁) (bx p r₂)ᶜ
      ≤ ENNReal.ofReal (47775744 * C₁ ^ 2 * ((r₁ : ℝ) ^ 3 / r₂)) := by
  have r20 : (0 : ℝ) < r₂ := by exact_mod_cast (by omega : 0 < r₂)
  set β : ℝ≥0∞ := ENNReal.ofReal (8 * C₁ / (r₂ : ℝ) ^ 2) with hβ
  -- both sites within the range of (H1), at distance at least `r₂ / 2`
  have far : ∀ a s : V, nrm (p a) ≤ r₁ + 1 → r₂ ≤ nrm (p s) → nrm (p s) ≤ r₂ + 1 → (J : ℝ≥0∞) * GG K Q a s ≤ β :=
    fun a s ha hs hs' => by
      have d1 : r₂ ≤ 2 * nrm (p a - p s) := by
        have := le_nrm_sub (p s) (p a)
        rw [nrm_sub_comm] at this; omega
      refine (A.up (d := nrm (p a - p s)) (by omega) (by omega) (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      have d2 : (r₂ : ℝ) ≤ 2 * nrm (p a - p s) := by exact_mod_cast d1
      have d3 : (0 : ℝ) < nrm (p a - p s) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := A.C0
      have d4 : (r₂ : ℝ) ^ 2 ≤ (2 * nrm (p a - p s)) ^ 2 := pow_le_pow_left₀ r20.le d2 2
      nlinarith [mul_le_mul_of_nonneg_left d4 this]
  -- the four sums
  have inner : ∀ a a' : V, nrm (p a) ≤ r₁ → r₁ < nrm (p a') → nn (p a) (p a') →
      ∑ s' ∈ bx p r₂, ∑ s ∈ (bx p r₂)ᶜ, (if nn (p s') (p s) then (J : ℝ≥0∞) ^ 2 * (GG K Q a s * GG K Q a' s'
        + GG K Q a s' * GG K Q a' s) else 0) ≤ 216 * (r₂ : ℝ≥0∞) ^ 3 * (2 * β ^ 2) := fun a a' ha ha' e => by
    have ha2 := (nn_nrm e).1
    refine edge_sum hp (by omega) (f := fun s' s => (J : ℝ≥0∞) ^ 2 * (GG K Q a s * GG K Q a' s'
        + GG K Q a s' * GG K Q a' s)) fun s' s hs' hs e' => ?_
    have hs2 := nn_nrm e'
    have f1 := far a s (by omega) (by omega) (by omega)
    have f2 := far a' s' (by omega) (by omega) (by omega)
    have f3 := far a s' (by omega) (by omega) (by omega)
    have f4 := far a' s (by omega) (by omega) (by omega)
    calc _ = (J * GG K Q a s) * (J * GG K Q a' s') + (J * GG K Q a s') * (J * GG K Q a' s) := by ring
      _ ≤ β * β + β * β := add_le_add (mul_le_mul' f1 f2) (mul_le_mul' f3 f4)
      _ = _ := by ring
  have sym : ∀ v w : V, nn (p v) (p w) → nn (p w) (p v) := fun v w ⟨i, e, h⟩ => ⟨i, !e, by
    rw [h]; cases e <;> simp⟩
  have e1 : coB K Q (fun v w => nn (p v) (p w)) J (bx p r₁) (bx p r₂)ᶜ
      = 8 * ∑ a ∈ bx p r₁, ∑ a' ∈ (bx p r₁)ᶜ, (if nn (p a) (p a') then
        ∑ s' ∈ bx p r₂, ∑ s ∈ (bx p r₂)ᶜ, (if nn (p s') (p s) then (J : ℝ≥0∞) ^ 2 * (GG K Q a s * GG K Q a' s'
        + GG K Q a s' * GG K Q a' s) else 0) else 0) := by
    unfold coB
    rw [mul_assoc, mul_sum, compl_compl]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    by_cases h : nn (p a) (p a')
    · simp only [h, true_and, ite_true]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      by_cases h' : nn (p s') (p s)
      · rw [ite_eq_left h', ite_eq_left (sym _ _ h')]
      · rw [ite_eq_right h', ite_eq_right fun k => h' (sym _ _ k), mul_zero]
    · simp [h]
  rw [e1]
  calc _ ≤ 8 * (216 * (r₁ : ℝ≥0∞) ^ 3 * (216 * (r₂ : ℝ≥0∞) ^ 3 * (2 * β ^ 2))) :=
        mul_le_mul_right (edge_sum hp h1 (f := fun a a' => ∑ s' ∈ bx p r₂, ∑ s ∈ (bx p r₂)ᶜ, (if nn (p s') (p s) then
          (J : ℝ≥0∞) ^ 2 * (GG K Q a s * GG K Q a' s' + GG K Q a s' * GG K Q a' s) else 0)) inner) _
    _ = ENNReal.ofReal (8 * (216 * (r₁ : ℝ) ^ 3 * (216 * (r₂ : ℝ) ^ 3 * (2 * (8 * C₁ / (r₂ : ℝ) ^ 2) ^ 2)))) := by
        have := A.C0
        rw [hβ, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
        simp
    _ = _ := by congr 1; field_simp; ring

open Classical in
/-- **(a)** The backbone from `x` to `u` leaves the box of radius `M₁`: at most `C M³ / M₁`. -/
lemma leB_out (A : Prop4 p K Q J G₀ L η C₁ c₂) (hp : Function.Injective p) {M M₁ : ℕ} (hM : 1 ≤ M)
    (h2 : 2 * M ≤ M₁) (hL : 2 * M₁ + 2 ≤ L) {x u : V} (hx : nrm (p x) ≤ M) (hu : nrm (p u) ≤ M) (hxu : x ≠ u) :
    leB K Q (fun v w => nn (p v) (p w)) J (bx p M₁) (fun v => GG K Q v u) x
      ≤ ENNReal.ofReal (442368 * C₁ ^ 2 / c₂ * ((M : ℝ) ^ 3 / M₁)) := by
  have m0 : (0 : ℝ) < M₁ := by exact_mod_cast (by omega : 0 < M₁)
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have c0 := A.c0
  have C0 := A.C0
  set β : ℝ := 8 * C₁ / (M₁ : ℝ) ^ 2 with hβ
  have β0 : 0 ≤ β := by positivity
  set γ : ℝ := c₂ / (2 * ((2 * M : ℕ) : ℝ) ^ 3) with hγ
  have γ0 : 0 < γ := by rw [hγ]; push_cast; positivity
  have low : ENNReal.ofReal γ ≤ (J : ℝ≥0∞) * GG K Q x u := A.lo (by omega) (by omega)
    (sub_ne_zero.2 fun k => hxu (hp k)) ((nrm_sub_le _ _).trans (by omega))
  have far : ∀ a s : V, nrm (p a) ≤ M → M₁ ≤ nrm (p s) → nrm (p s) ≤ M₁ + 1 → (J : ℝ≥0∞) * GG K Q a s ≤ ENNReal.ofReal β :=
    fun a s ha hs hs' => by
      have d1 : M₁ ≤ 2 * nrm (p a - p s) := by
        have := le_nrm_sub (p s) (p a)
        rw [nrm_sub_comm] at this; omega
      refine (A.up (d := nrm (p a - p s)) (by omega) (by omega) (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      have d2 : (M₁ : ℝ) ≤ 2 * nrm (p a - p s) := by exact_mod_cast d1
      have d3 : (0 : ℝ) < nrm (p a - p s) := by linarith
      rw [hβ, div_le_div_iff₀ (by positivity) (by positivity)]
      have d4 : (M₁ : ℝ) ^ 2 ≤ (2 * nrm (p a - p s)) ^ 2 := pow_le_pow_left₀ m0.le d2 2
      nlinarith [mul_le_mul_of_nonneg_left d4 C0]
  have J0 : (J : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 A.J0.ne'
  have g0 : GG K Q x u ≠ 0 := fun k => by
    rw [k, mul_zero] at low
    exact absurd (ENNReal.ofReal_pos.2 γ0) (not_lt.2 low)
  have e : leB K Q (fun v w => nn (p v) (p w)) J (bx p M₁) (fun v => GG K Q v u) x
      = ∑ v ∈ bx p M₁, ∑ v' ∈ (bx p M₁)ᶜ, (if nn (p v) (p v') then 2 * (J : ℝ≥0∞) * GG K Q x v * GG K Q v' u / GG K Q x u
        else 0) := by
    unfold leB
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    split_ifs
    · rfl
    · rw [ENNReal.zero_div]
  rw [e]
  refine (edge_sum hp (by omega) (B := ENNReal.ofReal (2 * β * β / γ)) fun v v' hv hv' e' => ?_).trans_eq ?_
  · have hn := nn_nrm e'
    have f1 := far x v hx (by omega) (by omega)
    have f2 := far u v' hu (by omega) (by omega)
    rw [GG_symm] at f2
    refine ENNReal.div_le_of_le_mul ?_
    refine (ENNReal.mul_le_mul_iff_right J0 ENNReal.coe_ne_top).1 ?_
    calc (J : ℝ≥0∞) * (2 * J * GG K Q x v * GG K Q v' u) = 2 * (J * GG K Q x v) * (J * GG K Q v' u) := by ring
      _ ≤ 2 * ENNReal.ofReal β * ENNReal.ofReal β := mul_le_mul' (mul_le_mul_right f1 _) f2
      _ = ENNReal.ofReal (2 * β * β / γ) * ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ γ0.ne', ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ ENNReal.ofReal (2 * β * β / γ) * (J * GG K Q x u) := mul_le_mul_right low _
      _ = _ := by ring
  · rw [show 216 * (M₁ : ℝ≥0∞) ^ 3 = ENNReal.ofReal (216 * (M₁ : ℝ) ^ 3) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hβ, hγ]; push_cast; field_simp; ring

open Classical in
/-- **(b)** The backbone from `u` to the far source enters the box of radius `q`, for `|u| ≥ m`: at most `C q³ / m²`. -/
lemma leB_in (A : Prop4 p K Q J G₀ L η C₁ c₂) (hp : Function.Injective p) {q m : ℕ} (hq : 1 ≤ q)
    (h2 : 2 * q + 2 ≤ m) {u : V} (hu : m ≤ nrm (p u)) (hu' : 2 * nrm (p u) ≤ L) {h : V → ℝ≥0∞} {C₃ : ℝ}
    (hh : ∀ v, nrm (p v) ≤ q → h v ≤ ENNReal.ofReal C₃ * h u) :
    leB K Q (fun v w => nn (p v) (p w)) J (bx p q)ᶜ h u ≤ ENNReal.ofReal (3456 * C₁ * C₃ * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2)) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have C0 := A.C0
  set β : ℝ := 8 * C₁ / (m : ℝ) ^ 2 with hβ
  have β0 : 0 ≤ β := by positivity
  have sym : ∀ v w : V, nn (p v) (p w) → nn (p w) (p v) := fun v w ⟨i, e, h⟩ => ⟨i, !e, by
    rw [h]; cases e <;> simp⟩
  have e : leB K Q (fun v w => nn (p v) (p w)) J (bx p q)ᶜ h u
      = ∑ v' ∈ bx p q, ∑ v ∈ (bx p q)ᶜ, (if nn (p v') (p v) then 2 * (J : ℝ≥0∞) * GG K Q u v * h v' / h u else 0) := by
    unfold leB
    rw [compl_compl, sum_comm]
    refine sum_congr rfl fun v' _ => sum_congr rfl fun v _ => ?_
    by_cases k : nn (p v') (p v)
    · rw [ite_eq_left k, ite_eq_left (sym _ _ k)]
    · rw [ite_eq_right k, ite_eq_right fun k' => k (sym _ _ k'), ENNReal.zero_div]
  rw [e]
  refine (edge_sum hp hq (B := ENNReal.ofReal (2 * β * C₃)) fun v' v hv' hv e' => ?_).trans_eq ?_
  · have hn := nn_nrm e'
    have f1 : (J : ℝ≥0∞) * GG K Q u v ≤ ENNReal.ofReal β := by
      have d1 : m ≤ 2 * nrm (p u - p v) := by
        have := le_nrm_sub (p u) (p v)
        omega
      refine (A.up (d := nrm (p u - p v)) (by omega) (by omega) (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      have d2 : (m : ℝ) ≤ 2 * nrm (p u - p v) := by exact_mod_cast d1
      have d3 : (0 : ℝ) < nrm (p u - p v) := by linarith
      rw [hβ, div_le_div_iff₀ (by positivity) (by positivity)]
      have d4 : (m : ℝ) ^ 2 ≤ (2 * nrm (p u - p v)) ^ 2 := pow_le_pow_left₀ m0.le d2 2
      nlinarith [mul_le_mul_of_nonneg_left d4 C0]
    refine ENNReal.div_le_of_le_mul ?_
    calc 2 * (J : ℝ≥0∞) * GG K Q u v * h v' = 2 * (J * GG K Q u v) * h v' := by ring
      _ ≤ 2 * ENNReal.ofReal β * (ENNReal.ofReal C₃ * h u) := mul_le_mul' (mul_le_mul_right f1 _) (hh v' hv')
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          simp only [ENNReal.ofReal_ofNat]; ring
  · rw [show 216 * (q : ℝ≥0∞) ^ 3 = ENNReal.ofReal (216 * (q : ℝ) ^ 3) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hβ]; field_simp; ring

/-- The boxes of Step 2. -/
lemma boxes_box {n q m M M₁ N : ℕ} (h1 : n + 2 ≤ q) (h2 : q < m) (h3 : m ≤ M) (h4 : M ≤ M₁) (h5 : M₁ + 2 ≤ N) :
    Boxes (fun v w => nn (p v) (p w)) (bx p n) (bx p (m - 1)) (bx p M) (bx p N) (bx p M₁) (bx p (M₁ + 1)) (bx p q)ᶜ
      (bx p (q - 1)) where
  h1 := bx_mono (by omega)
  h2 := bx_mono (by omega)
  h3 := bx_mono h4
  h4 := bx_mono (by omega)
  h5 := fun a ha a' _ e => mem_bx.2 ((nn_nrm e).1.trans (Nat.succ_le_succ (mem_bx.1 ha)))
  h6 := disjoint_compl_right.mono_left (bx_mono (by omega))
  h7 := fun x hx y hy e => mem_compl.1 hy (mem_bx.2 (by have := (nn_nrm e).1; have := mem_bx.1 hx; omega))
  k1 := bx_mono (by omega)
  k2 := bx_mono (by omega)
  k3 := fun v hv k => mem_compl.1 k (bx_mono (by omega) hv)
  k4 := fun a _ a' ha' e k => mem_compl.1 k (mem_bx.2 (by have := (nn_nrm e).2; have := mem_bx.1 ha'; omega))
  k5 := fun v hv => mem_compl.2 fun k => hv (mem_bx.2 (by have := mem_bx.1 k; omega))
  k6 := fun x hx y hy e => mem_compl.1 hy (mem_bx.2 (by have := (nn_nrm e).1; have := mem_bx.1 hx; omega))

end

end DSTriviality.Current
