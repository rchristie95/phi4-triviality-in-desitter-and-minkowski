module

public import DSTriviality.HalfStep

/-!
# Growth of free boxes from one scale to all larger ones

`Xc ρ J m = ⟨S_Λ²⟩_Λ/|Λ|` for the cube `Λ` of side `m` with free boundary.  If `Xc ρ J m ≥ 512 m/δ` for one `m`, then `Xc ρ (J + δ) (2^k m) ≥ 5^k Xc ρ J m` for all `k`.
In particular `Xc` then grows faster than the square of the side.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gV)
open GS (WickLaw)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- The box with the corner `a` and the sides `n`. -/
def Bx (a : Z4) (n : Fin 4 → ℕ) : Finset Z4 := Fintype.piFinset fun j => Ico (a j) (a j + n j)

lemma mem_Bx {a x : Z4} {n : Fin 4 → ℕ} : x ∈ Bx a n ↔ ∀ j, a j ≤ x j ∧ x j < a j + n j := by simp [Bx]

lemma Bx_card (a : Z4) (n : Fin 4 → ℕ) : #(Bx a n) = ∏ j, n j := by simp [Bx]

lemma SM_shift (hρ : Law ρ) (V : Finset Z4) (c : Z4) : SM ρ J (V.map (Equiv.addRight c).toEmbedding) = SM ρ J V := by
  unfold SM
  rw [sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_map]
  exact sum_congr rfl fun y _ => gV_equiv hρ (Equiv.addRight c) (fun a b => by
    change fl J (a + c) (b + c) = fl J a b
    unfold fl
    by_cases k : Spin.nn a b
    · rw [ite_eq_left k, ite_eq_left ((nn_add c a b).2 k)]
    · rw [ite_eq_right k, ite_eq_right (mt (nn_add c a b).1 k)]) V x y

lemma SM_Bx (hρ : Law ρ) (a b : Z4) (n : Fin 4 → ℕ) : SM ρ J (Bx a n) = SM ρ J (Bx b n) := by
  rw [← SM_shift hρ (Bx b n) (a - b)]
  congr 1
  ext x
  rw [Finset.mem_map_equiv, mem_Bx, mem_Bx]
  refine forall_congr' fun j => ?_
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  omega

/-- `⟨S²⟩/|Λ|` for the box with sides `n`. -/
noncomputable def dn (ρ : Measure ℝ) (J : ℝ≥0) (n : Fin 4 → ℕ) : ℝ := SM ρ J (Bx 0 n) / ∏ j, (n j : ℝ)

/-- Doubling one side. -/
theorem box_step (hρ : Law ρ) (hw : WickLaw ρ) {J₁ J₂ : ℝ≥0} (h : J₁ < J₂) {n : Fin 4 → ℕ} (hn : ∀ j, 1 ≤ n j) (i : Fin 4) {X : ℝ} (X0 : 0 < X) (hX : X ≤ dn ρ J₁ n)
    (big : 64 * n i ≤ X * (J₂ - J₁)) : 3 / 2 * X ≤ dn ρ J₂ (Function.update n i (2 * n i)) := by
  set l := n i with hl
  have l1 : 1 ≤ l := hn i
  set a : Z4 := Function.update 0 i (1 - (l : ℤ)) with ha
  set V := Bx a (Function.update n i (2 * l)) with hV
  have mV : ∀ x, x ∈ V ↔ (1 - (l : ℤ) ≤ x i ∧ x i ≤ l) ∧ ∀ j, j ≠ i → 0 ≤ x j ∧ x j < n j := fun x => by
    rw [hV, mem_Bx]
    constructor
    · intro q
      have := q i
      rw [ha, Function.update_self, Function.update_self] at this
      refine ⟨by push_cast at this; omega, fun j hj => ?_⟩
      have := q j
      rw [ha, Function.update_of_ne hj, Function.update_of_ne hj, Pi.zero_apply] at this
      omega
    · rintro ⟨p, q⟩ j
      by_cases hj : j = i
      · subst hj; rw [ha, Function.update_self, Function.update_self]; push_cast; omega
      · have := q j hj
        rw [ha, Function.update_of_ne hj, Function.update_of_ne hj, Pi.zero_apply]; omega
  have S : Slab i l V := ⟨fun x hx => ((mV x).1 hx).1, fun x hx t t1 t2 => (mV _).2 ⟨by rw [Function.update_self]; exact ⟨t1, t2⟩, fun j hj => by
    rw [Function.update_of_ne hj]; exact ((mV x).1 hx).2 j hj⟩⟩
  have eT : up i V = Bx (Function.update 0 i 1) n := by
    ext x
    rw [up, mem_filter, mV, mem_Bx]
    constructor
    · rintro ⟨⟨p, q⟩, r⟩ j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; omega
      · have := q j hj
        rw [Function.update_of_ne hj, Pi.zero_apply]; omega
    · intro q
      have p := q i
      rw [Function.update_self] at p
      refine ⟨⟨by omega, fun j hj => ?_⟩, p.1⟩
      have := q j
      rw [Function.update_of_ne hj, Pi.zero_apply] at this; omega
  have cT : (#(up i V) : ℝ) = ∏ j, (n j : ℝ) := by rw [eT, Bx_card]; push_cast; rfl
  have P0 : (0 : ℝ) < ∏ j, (n j : ℝ) := prod_pos fun j _ => by exact_mod_cast hn j
  have P2 : ∏ j, ((Function.update n i (2 * l) j : ℕ) : ℝ) = 2 * ∏ j, (n j : ℝ) := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => (n j : ℝ)) (mem_univ i), Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    push_cast; ring
  have k := half_step S l1 hρ hw h X0 (card_pos.1 (by exact_mod_cast (cT ▸ P0 : (0 : ℝ) < #(up i V)))) (by
    rw [cT, eT, SM_Bx hρ _ 0]
    rwa [dn, le_div_iff₀ P0] at hX) big
  rw [cT, hV, SM_Bx hρ _ 0] at k
  rw [dn, P2, le_div_iff₀ (by positivity)]
  linarith

/-- `⟨S²⟩/|Λ|` for the cube with side `m`. -/
noncomputable def Xc (ρ : Measure ℝ) (J : ℝ≥0) (m : ℕ) : ℝ := dn ρ J fun _ => m

/-- Doubling the four sides. -/
theorem cube_step (hρ : Law ρ) (hw : WickLaw ρ) {δ : ℝ≥0} (δ0 : 0 < δ) {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (X0 : 0 < X) (hX : X ≤ Xc ρ J m) (big : 64 * m ≤ X * δ) :
    5 * X ≤ Xc ρ (J + 4 * δ) (2 * m) := by
  have st : ∀ (J' : ℝ≥0) (n : Fin 4 → ℕ) (i : Fin 4) (Y : ℝ), (∀ j, 1 ≤ n j) → n i = m → X ≤ Y → Y ≤ dn ρ J' n → 3 / 2 * Y ≤ dn ρ (J' + δ) (Function.update n i (2 * n i)) := fun J' n i Y hn e a b =>
    box_step hρ hw (lt_add_of_pos_right _ δ0) hn i (X0.trans_le a) b (by
      rw [e]; push_cast
      have := mul_le_mul_of_nonneg_right a (NNReal.coe_nonneg δ)
      linarith)
  have h0 := st J (fun _ => m) 0 X (fun _ => hm) rfl le_rfl hX
  have h1 := st _ _ 1 _ (fun j => by fin_cases j <;> simp [Function.update] <;> omega) (by simp [Function.update]) (by linarith) h0
  have h2 := st _ _ 2 _ (fun j => by fin_cases j <;> simp [Function.update] <;> omega) (by simp [Function.update]) (by linarith) h1
  have h3 := st _ _ 3 _ (fun j => by fin_cases j <;> simp [Function.update] <;> omega) (by simp [Function.update]) (by linarith) h2
  have e : J + δ + δ + δ + δ = J + 4 * δ := by ring
  rw [e] at h3
  refine le_trans (by linarith) (h3.trans (le_of_eq ?_))
  unfold Xc
  congr 1
  ext j
  fin_cases j <;> simp [Function.update]

/-- **From one scale to all larger ones.** -/
theorem cube_grow (hρ : Law ρ) (hw : WickLaw ρ) {δ : ℝ≥0} (δ0 : 0 < δ) {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (X0 : 0 < X) (hX : X ≤ Xc ρ J m) (big : 512 * m ≤ X * δ) (k : ℕ) :
    ∃ J' : ℝ≥0, (J' : ℝ) = J + δ * (1 - (1 / 2) ^ k) ∧ 5 ^ k * X ≤ Xc ρ J' (2 ^ k * m) := by
  induction k with
  | zero => exact ⟨J, by simp, by simpa using hX⟩
  | succ k ih =>
    obtain ⟨J', e, h⟩ := ih
    have c := cube_step hρ hw (δ := δ * (1 / 2) ^ (k + 1) / 4) (by positivity) (m := 2 ^ k * m) (Nat.one_le_iff_ne_zero.2 (by positivity)) (X := 5 ^ k * X) (by positivity) h (by
      push_cast
      have p : (4 : ℝ) ^ k ≤ 5 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have q : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
      have r : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      have s := mul_le_mul p big (by positivity) (by positivity)
      have t : (64 : ℝ) * (2 ^ k * m) = 1 / 8 * (1 / 2) ^ k * (4 ^ k * (512 * m)) := by rw [r]; linear_combination (-(64 : ℝ) * 2 ^ k * m) * q
      rw [t]
      calc _ ≤ 1 / 8 * (1 / 2) ^ k * (5 ^ k * (X * δ)) := mul_le_mul_of_nonneg_left s (by positivity)
        _ = _ := by rw [pow_succ]; ring)
    refine ⟨J' + 4 * (δ * (1 / 2) ^ (k + 1) / 4), ?_, ?_⟩
    swap
    · rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring, show (5 : ℝ) ^ (k + 1) * X = 5 * (5 ^ k * X) by ring]
      exact c
    · push_cast; rw [e, pow_succ]; ring

lemma Xc_mono (hρ : Law ρ) {J J' : ℝ≥0} (h : J ≤ J') (m : ℕ) : Xc ρ J m ≤ Xc ρ J' m := by
  unfold Xc dn; exact div_le_div_of_nonneg_right (SM_mono hρ h (subset_refl _)) (by positivity)

/-- **Growth faster than the sixth power** for the box of radius `r`, with an explicit scale. -/
theorem box_super' (hρ : Law ρ) (hw : WickLaw ρ) {δ : ℝ≥0} (δ0 : 0 < δ) {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : X ≤ Xc ρ J m) (big : 512 * m ≤ X * δ) {K : ℝ} {k₀ : ℕ}
    (hk : 64 * |K| * m ^ 2 ≤ (5 / 4) ^ k₀ * X) {r : ℕ} (hr : 2 ^ k₀ * m ≤ r) : K * (r : ℝ) ^ 6 ≤ SM ρ (J + δ) (zb r) := by
  have δ0' : (0 : ℝ) < δ := by exact_mod_cast δ0
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have X0 : 0 < X := by
    by_contra q; push Not at q
    nlinarith [mul_nonneg_of_nonpos_of_nonpos q (neg_nonpos.2 δ0'.le)]
  have g : ∀ k, 5 ^ k * X ≤ Xc ρ (J + δ) (2 ^ k * m) := fun k => by
    obtain ⟨J', e, h⟩ := cube_grow hρ hw δ0 hm X0 hX big k
    refine h.trans (Xc_mono hρ (NNReal.coe_le_coe.1 ?_) _)
    rw [e]; push_cast
    have : 0 ≤ (δ : ℝ) * (1 / 2) ^ k := by positivity
    linarith
  -- the largest cube of the family inside the box
  have r1 : 1 ≤ r := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hr
  have rm : 1 ≤ r / m := (Nat.one_le_div_iff hm).2 (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hr)
  set k := Nat.log 2 (r / m) with hkd
  have k1 : 2 ^ k ≤ r / m := Nat.pow_log_le_self 2 (by omega)
  have k2 : r / m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have k3 : k₀ ≤ k := Nat.le_log_of_pow_le (by norm_num) ((Nat.le_div_iff_mul_le hm).2 hr)
  set N := 2 ^ k * m with hN
  have n1 : N ≤ r := (Nat.le_div_iff_mul_le hm).1 k1
  have n2 : r ≤ 2 * N := by
    have := (Nat.div_lt_iff_lt_mul hm).1 k2
    rw [hN]; rw [pow_succ] at this; nlinarith
  have N0 : (0 : ℝ) < N := by rw [hN]; push_cast; positivity
  have a : 5 ^ k * X * (N : ℝ) ^ 4 ≤ SM ρ (J + δ) (zb r) := by
    have := g k
    rw [← hN, Xc, dn, le_div_iff₀ (by simp only [prod_const]; positivity)] at this
    simp only [prod_const, card_univ, Fintype.card_fin] at this
    refine this.trans (SM_mono hρ le_rfl fun x hx => mem_zb.2 (nrm_le.2 fun j => ?_))
    have := mem_Bx.1 hx j
    rw [Pi.zero_apply] at this; omega
  refine le_trans ?_ a
  have b : (r : ℝ) ^ 6 ≤ 64 * (N : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast n2 : (r : ℝ) ≤ 2 * N) 6
    calc _ ≤ _ := this
      _ = _ := by ring
  have c : (64 * |K| * m ^ 2 : ℝ) ≤ (5 / 4) ^ k * X := by
    exact hk.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) k3) X0.le)
  have d : (4 : ℝ) ^ k * (5 / 4) ^ k = 5 ^ k := by rw [← mul_pow]; norm_num
  have e : (N : ℝ) ^ 2 = 4 ^ k * m ^ 2 := by
    rw [hN]; push_cast; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  calc K * (r : ℝ) ^ 6 ≤ |K| * (64 * (N : ℝ) ^ 6) := mul_le_mul (le_abs_self K) b (by positivity) (abs_nonneg K)
    _ = 4 ^ k * (64 * |K| * m ^ 2) * (N : ℝ) ^ 4 := by rw [show (N : ℝ) ^ 6 = N ^ 2 * N ^ 4 by ring, e]; ring
    _ ≤ 4 ^ k * ((5 / 4) ^ k * X) * (N : ℝ) ^ 4 := by gcongr
    _ = _ := by rw [← mul_assoc, d]

/-- **Growth faster than the sixth power** for the box of radius `r`. -/
theorem box_super (hρ : Law ρ) (hw : WickLaw ρ) {δ : ℝ≥0} (δ0 : 0 < δ) {m : ℕ} (hm : 1 ≤ m) (big : 512 * m ≤ Xc ρ J m * δ) (K : ℝ) :
    ∀ᶠ r : ℕ in atTop, K * (r : ℝ) ^ 6 ≤ SM ρ (J + δ) (zb r) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have X0 : 0 < Xc ρ J m := by
    by_contra q; push Not at q
    nlinarith [mul_nonneg_of_nonpos_of_nonpos q (neg_nonpos.2 (NNReal.coe_nonneg δ))]
  obtain ⟨k₀, hk⟩ := pow_unbounded_of_one_lt (64 * |K| * m ^ 2 / Xc ρ J m) (by norm_num : (1 : ℝ) < 5 / 4)
  rw [div_lt_iff₀ X0] at hk
  exact (eventually_ge_atTop (2 ^ k₀ * m)).mono fun r hr => box_super' hρ hw δ0 hm le_rfl big hk.le hr

end DSTriviality.Flat
