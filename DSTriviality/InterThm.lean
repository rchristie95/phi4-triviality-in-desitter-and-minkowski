import DSTriviality.InterBox

/-!
# `lem:inter`: the lower bound on the probability of the event `𝓘`

The scales are `n₀ = ℓ⁴`, `m₀ = ℓ¹⁶`, `M₀ = q`, `N₀ = q⁴` with `q = ⌊ℓ'^{1/16}⌋`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ}
  {L : ℕ} {η C₁ c₂ : ℝ}

/-- (C6): `B_{ℓ'} ≤ (1 + c₆ log(ℓ'/ℓ) / log ℓ) B_ℓ` for `2 ≤ ℓ ≤ ℓ'`. -/
def Grow (G₀ : Z4 → ℝ) (c₆ : ℝ) : Prop := ∀ ℓ ℓ' : ℕ, 2 ≤ ℓ → ℓ ≤ ℓ' →
  bub G₀ ℓ' ≤ (1 + c₆ * (Real.log ((ℓ' : ℝ) / ℓ) / Real.log ℓ)) * bub G₀ ℓ

/-- (C6) for `ℓ' ≤ ℓ^e`. -/
lemma Grow.pow {c₆ : ℝ} (C6 : Grow G₀ c₆) (h6 : 0 ≤ c₆) {ℓ ℓ' : ℕ} (e : ℕ) (h1 : 2 ≤ ℓ) (h2 : ℓ' ≤ ℓ ^ e) :
    bub G₀ ℓ' ≤ (1 + c₆ * e) * bub G₀ ℓ := by
  have B0 := bub_nonneg (G₀ := G₀) ℓ
  rcases le_total ℓ' ℓ with h | h
  · refine (bub_mono h).trans (le_mul_of_one_le_left B0 ?_)
    have : 0 ≤ c₆ * e := by positivity
    linarith
  refine (C6 ℓ ℓ' h1 h).trans (mul_le_mul_of_nonneg_right ?_ B0)
  have l1 : (1 : ℝ) < ℓ := by exact_mod_cast (by omega : 1 < ℓ)
  have l0 : 0 < Real.log ℓ := Real.log_pos l1
  have l2 : (0 : ℝ) < ℓ' := by exact_mod_cast (by omega : 0 < ℓ')
  have : Real.log ((ℓ' : ℝ) / ℓ) / Real.log ℓ ≤ e := by
    rw [div_le_iff₀ l0, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ((div_le_self l2.le l1.le).trans ?_)
    exact_mod_cast h2
  have := mul_le_mul_of_nonneg_left this h6
  linarith

/-- (H2) as an inequality without `η`. -/
lemma two_of_H2 {w : V → ℝ≥0} (hη : η ≤ 1 / 2)
    (H2 : ∀ u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → |(hh K Q univ w u).toReal / (hh K Q univ w v).toReal - 1| ≤ η)
    (u v : V) (hu : 2 * nrm (p u) ≤ L) (hv : 2 * nrm (p v) ≤ L) : hh K Q univ w u ≤ 2 * hh K Q univ w v := by
  have fu : hh K Q univ w u ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () u
  have fv : hh K Q univ w v ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () v
  have h := H2 u v hu hv
  have pos : 0 < (hh K Q univ w v).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun k => ?_
    rw [← k, div_zero, zero_sub, abs_neg, abs_one] at h
    linarith
  have h1 : (hh K Q univ w u).toReal ≤ 2 * (hh K Q univ w v).toReal := by
    rw [← div_le_iff₀ pos]; linarith [(abs_le.1 h).2]
  rw [← ENNReal.ofReal_toReal fu, ← ENNReal.ofReal_toReal fv]
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- The constant `c₀` of `lem:inter`. -/
noncomputable def cInt (c₆ : ℝ) : ℝ := 1 / (2 ^ 19 * (1 + 32 * c₆))

lemma cInt_pos {c₆ : ℝ} (h6 : 0 ≤ c₆) : 0 < cInt c₆ := by unfold cInt; positivity

lemma cInt_le {c₆ : ℝ} (h6 : 0 ≤ c₆) : cInt c₆ ≤ 1 / 4 := by
  unfold cInt
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- The four exceptional events have probability at most `C / ℓ`. -/
lemma exB_le (A : Prop4 p K Q J G₀ L η C₁ c₂) (hp : Function.Injective p) {ι : Type*} {wt : ι → V → ℝ≥0} {x : ι → V}
    {ℓ ℓ' q : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ q) (h3 : q ^ 16 ≤ ℓ') (hL : 8 * ℓ' ≤ L) (i : ι) (hx : nrm (p (x i)) ≤ ℓ)
    (far : ∀ u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → hh K Q univ (wt i) u ≤ 2 * hh K Q univ (wt i) v) :
    exB K Q wt p J ℓ ℓ' (ℓ ^ 4) (ℓ ^ 16) q (q ^ 4) x i ≤ ENNReal.ofReal (47775744 * 33 * C₁ ^ 2 / ℓ) := by
  have p4 : ∀ r : ℕ, 2 ≤ r → 8 * r ≤ r ^ 4 := fun r hr => by
    calc 8 * r = 2 ^ 3 * r := by norm_num
      _ ≤ r ^ 3 * r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 3)
      _ = r ^ 4 := by ring
  have hq : 2 ≤ q := h1.trans h2
  have a1 := p4 ℓ h1
  have a2 := p4 q hq
  have a3 := p4 (ℓ ^ 4) (by omega)
  have a4 := p4 (q ^ 4) (by omega)
  have e1 : (ℓ ^ 4) ^ 4 = ℓ ^ 16 := by ring
  have e2 : (q ^ 4) ^ 4 = q ^ 16 := by ring
  rw [e1] at a3; rw [e2] at a4
  have a5 : ℓ ^ 16 ≤ q ^ 16 := Nat.pow_le_pow_left h2 16
  have l0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have lq : (ℓ : ℝ) ≤ q := by exact_mod_cast h2
  have b1 := reB_box (h := hh K Q univ (wt i)) A hp (r₁ := ℓ) (r₂ := ℓ ^ 4) (by omega) (by omega) (by omega) hx
    fun v hv => far _ _ (by omega) (by omega)
  have b4 := reB_box (h := hh K Q univ (wt i)) A hp (r₁ := q ^ 4) (r₂ := ℓ') (by omega) (by omega) (by omega) (x := x i) (by omega)
    fun v hv => far _ _ (by omega) (by omega)
  have b2 := coB_box A hp (r₁ := ℓ ^ 4 + 1) (r₂ := ℓ ^ 16 - 1) (by omega) (by omega) (by omega)
  have b3 := coB_box A hp (r₁ := q + 1) (r₂ := q ^ 4 - 1) (by omega) (by omega) (by omega)
  have s : (0 : ℝ) < 1 / ℓ := by positivity
  have t1 : (ℓ : ℝ) ^ 3 / (ℓ ^ 4 : ℕ) ≤ 1 / ℓ := by
    rw [div_le_div_iff₀ (by positivity) l0]; push_cast; exact le_of_eq (by ring)
  have t4 : ((q ^ 4 : ℕ) : ℝ) ^ 3 / ℓ' ≤ 1 / ℓ := by
    have h : (q : ℝ) ^ 16 ≤ ℓ' := by exact_mod_cast h3
    have h0 : (0 : ℝ) < ℓ' := (by positivity : (0 : ℝ) < q ^ 16).trans_le h
    rw [div_le_div_iff₀ h0 l0]
    push_cast
    calc ((q : ℝ) ^ 4) ^ 3 * ℓ ≤ ((q : ℝ) ^ 4) ^ 3 * q ^ 4 :=
          mul_le_mul_of_nonneg_left (lq.trans (le_self_pow₀ q1 (by norm_num))) (by positivity)
      _ = (q : ℝ) ^ 16 := by ring
      _ ≤ 1 * ℓ' := by linarith
  have gen : ∀ r : ℝ, 2 ≤ r → (r + 1) ^ 3 / (r ^ 4 - 1) ≤ 16 / r := fun r hr => by
    have r4 : 2 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hr 4]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : (r + 1) ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  have t2 : ((ℓ ^ 4 + 1 : ℕ) : ℝ) ^ 3 / (ℓ ^ 16 - 1 : ℕ) ≤ 16 / ℓ := by
    have h := gen ((ℓ : ℝ) ^ 4) (by exact_mod_cast (by omega : 2 ≤ ℓ ^ 4))
    rw [Nat.cast_sub (by omega)]
    push_cast
    have e : ((ℓ : ℝ) ^ 4) ^ 4 = ℓ ^ 16 := by ring
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) l0 (le_self_pow₀ l1 (by norm_num)))
  have t3 : ((q + 1 : ℕ) : ℝ) ^ 3 / (q ^ 4 - 1 : ℕ) ≤ 16 / ℓ := by
    have h := gen (q : ℝ) (by exact_mod_cast hq)
    rw [Nat.cast_sub (by omega)]
    push_cast
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) l0 lq)
  unfold exB
  refine (add_le_add (add_le_add (add_le_add b1 b4) b2) b3).trans ?_
  have := A.C0
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have c : 0 ≤ C₁ ^ 2 := sq_nonneg _
  have u1 := mul_le_mul_of_nonneg_left t1 c
  have u2 := mul_le_mul_of_nonneg_left t2 c
  have u3 := mul_le_mul_of_nonneg_left t3 c
  have u4 := mul_le_mul_of_nonneg_left t4 c
  have e : 47775744 * 33 * C₁ ^ 2 / ℓ = 23887872 * (C₁ ^ 2 * (1 / ℓ)) + 23887872 * (C₁ ^ 2 * (1 / ℓ))
    + 47775744 * (C₁ ^ 2 * (16 / ℓ)) + 47775744 * (C₁ ^ 2 * (16 / ℓ)) := by ring
  rw [e]
  linarith

lemma root_le {q N : ℕ} (hq : 2 ≤ q) (h : N < (q + 1) ^ 16) : N ≤ q ^ 32 := by
  have h1 : q + 1 ≤ q ^ 2 := by nlinarith
  have h2 : (q + 1) ^ 16 ≤ (q ^ 2) ^ 16 := Nat.pow_le_pow_left h1 16
  rw [← pow_mul] at h2
  exact h.le.trans h2

lemma bub_arith {c₆ Δ x B u v : ℝ} (h6 : 0 ≤ c₆) (x0 : 0 ≤ x) (hΔ : 2 * (1 + 32 * c₆) * (1 + 16 * c₆) ≤ Δ) (hB : Δ * x ≤ B)
    (b1 : B ≤ (1 + 32 * c₆) * u) (b2 : v ≤ (1 + 16 * c₆) * x) (B0 : 0 < B) : B ≤ 2 * (1 + 32 * c₆) * (u - v) ∧ 0 < u - v := by
  have c1 : (0 : ℝ) < 1 + 32 * c₆ := by positivity
  have c2 : 2 * (1 + 32 * c₆) * ((1 + 16 * c₆) * x) ≤ B := by
    refine le_trans ?_ hB
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hΔ x0
  have c3 := mul_le_mul_of_nonneg_left b2 c1.le
  have h : B ≤ 2 * (1 + 32 * c₆) * (u - v) := by linarith
  exact ⟨h, (mul_pos_iff_of_pos_left (by positivity)).1 (B0.trans_le h)⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- **`lem:inter`.**  If `B_{ℓ'} ≥ Δ B_ℓ` with `Δ` and `ℓ` large, then `𝓘` has probability at least `2 c₀`. -/
theorem inter_lower (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J) (hp : Function.Injective p)
    (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z) (A : Prop4 p K Q J G₀ L η C₁ c₂) {c₆ : ℝ} (h6 : 0 ≤ c₆) (C6 : Grow G₀ c₆)
    {Δ : ℝ} (hΔ : 2 * (1 + 32 * c₆) * (1 + 16 * c₆) ≤ Δ) {ℓ ℓ' : ℕ} (h2 : 2 ≤ ℓ) (hℓ : 47775744 * 66 * C₁ ^ 2 ≤ cInt c₆ * 2 * ℓ)
    (h3 : (ℓ ^ 16) ^ 16 ≤ ℓ') (hB : Δ * bub G₀ ℓ ≤ bub G₀ ℓ') (hL : 8 * ℓ' ≤ L) {wt : Fin 2 → V → ℝ≥0}
    (hw : ∀ i y, wt i y ≠ 0 → L < nrm (p y))
    (H2 : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L →
      |(hh K Q univ (wt i) u).toReal / (hh K Q univ (wt i) v).toReal - 1| ≤ η) {x : Fin 2 → V} (hx : ∀ i, p (x i) = 0) :
    ENNReal.ofReal (2 * cInt c₆) ≤ Puh K Q wt (Fin 2) x (fun n => if IK p ℓ ℓ' n then 1 else 0) := by
  have η1 := A.η1
  have x0 : ∀ i, nrm (p (x i)) = 0 := fun i => by rw [hx i, nrm_zero]
  have far := fun i => two_of_H2 (K := K) (Q := Q) (p := p) (L := L) η1 (H2 i)
  have h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0 := fun i => pos_of_H2 η1 (by rw [x0]; omega) (H2 i)
  obtain ⟨q, q1, q2, q3⟩ := exists_root (e := 16) (N := ℓ') (by norm_num) h3
  have p4 : ∀ r : ℕ, 2 ≤ r → 8 * r ≤ r ^ 4 := fun r hr => by
    calc 8 * r = 2 ^ 3 * r := by norm_num
      _ ≤ r ^ 3 * r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 3)
      _ = r ^ 4 := by ring
  have a0 : ℓ ≤ ℓ ^ 16 := Nat.le_self_pow (by norm_num) _
  have a1 := p4 ℓ h2
  have a2 := p4 q (by omega)
  have a3 := p4 (ℓ ^ 4) (by omega)
  have a4 := p4 (q ^ 4) (by omega)
  have e1 : (ℓ ^ 4) ^ 4 = ℓ ^ 16 := by ring
  have e2 : (q ^ 4) ^ 4 = q ^ 16 := by ring
  rw [e1] at a3; rw [e2] at a4
  -- bubbles
  set B := bub G₀ ℓ' with hBd
  set D := bub G₀ q - bub G₀ (ℓ ^ 16 - 1) with hD
  have hq2 : ℓ' ≤ q ^ 32 := root_le (by omega) q3
  have b1 := C6.pow h6 32 (by omega : 2 ≤ q) hq2
  have b2 := C6.pow h6 16 h2 (Nat.sub_le (ℓ ^ 16) 1)
  have b3 : bub G₀ (2 * q) ≤ B := bub_mono (by omega)
  have g1 : 0 < bub G₀ ℓ := by
    have hv : (0 : Z4) ∈ zb ℓ := mem_zb.2 (by rw [nrm_zero]; omega)
    have g := (A.close.two (x := x 0) (y := x 0) (by rw [x0]; omega) (by rw [x0]; omega)).1
    rw [sub_self] at g
    exact (pow_pos g 2).trans_le (single_le_sum (f := fun v => G₀ v ^ 2) (fun _ _ => sq_nonneg _) hv)
  have B0 : 0 < B := g1.trans_le (bub_mono (by omega))
  have b2' : bub G₀ (ℓ ^ 16 - 1) ≤ (1 + 16 * c₆) * bub G₀ ℓ := by push_cast at b2; linarith
  have b1' : B ≤ (1 + 32 * c₆) * bub G₀ q := by push_cast at b1; linarith
  obtain ⟨D1, D0⟩ : B ≤ 2 * (1 + 32 * c₆) * D ∧ 0 < D := bub_arith h6 g1.le hΔ hB b1' b2' B0
  clear_value D B
  -- the lemma with these scales
  set t : ℝ≥0 := (1 / (4096 * B)).toNNReal with ht
  have tR : (t : ℝ≥0∞) = ENNReal.ofReal (1 / (4096 * B)) := rfl
  have main := inter_le (K := K) (Q := Q) (wt := wt) (p := p) hK hN (ℓ := ℓ) (ℓ' := ℓ') (n₀ := ℓ ^ 4) (m₀ := ℓ ^ 16) (M₀ := q)
    (N₀ := q ^ 4) (by omega) (by omega) q1 (by omega) (by omega) (x := x) (fun i => by rw [x0]; omega)
    (fun i y h => by have := hw i y h; omega) t
  have m1 := moment_one A.close hp hV hx h0 far (m := ℓ ^ 16) (M := q) (by omega) q1 (by omega)
  have m2 := moment_two A.close hp hV hx far (m := ℓ ^ 16) (M := q) (by omega) q1 (by omega)
  rw [← hD] at m1 m2
  have m3 := fun i => exB_le (wt := wt) (x := x) A hp (q := q) h2 (by omega) q2 hL i (by rw [x0]; omega) (far i)
  have l0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  set X := 47775744 * 33 * C₁ ^ 2 / ℓ with hX
  have X0 : 0 ≤ X := by positivity
  have X1 : 2 * X ≤ 2 * cInt c₆ := by
    rw [hX, mul_div_assoc', div_le_iff₀ l0]; linarith
  have final : ENNReal.ofReal (2 * (1 / (4096 * B)) * (D / 16)) ≤ Puh K Q wt (Fin 2) x (fun n => if IK p ℓ ℓ' n then 1 else 0)
      + ENNReal.ofReal (2 * X + (1 / (4096 * B)) ^ 2 * (256 * D * B)) := by
    calc _ = 2 * (t : ℝ≥0∞) * ENNReal.ofReal (D / 16) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), tR]; simp
      _ ≤ _ := mul_le_mul_right m1 _
      _ ≤ _ := main
      _ ≤ Puh K Q wt (Fin 2) x (fun n => if IK p ℓ ℓ' n then 1 else 0) + ∑ _i : Fin 2, ENNReal.ofReal X
          + (t : ℝ≥0∞) ^ 2 * ENNReal.ofReal (256 * D * bub G₀ (2 * q)) :=
          add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => m3 i)) (mul_le_mul_right m2 _)
      _ ≤ Puh K Q wt (Fin 2) x (fun n => if IK p ℓ ℓ' n then 1 else 0) + ENNReal.ofReal (2 * X)
          + ENNReal.ofReal ((1 / (4096 * B)) ^ 2 * (256 * D * B)) := by
          refine add_le_add (add_le_add le_rfl (le_of_eq ?_)) ?_
          · rw [ENNReal.ofReal_mul (by norm_num)]; simp
          · rw [tR, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b3 (by positivity)) (by positivity))
      _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have key : 2 * cInt c₆ + (2 * X + (1 / (4096 * B)) ^ 2 * (256 * D * B)) ≤ 2 * (1 / (4096 * B)) * (D / 16) := by
    have k1 : 2 * (1 / (4096 * B)) * (D / 16) - (1 / (4096 * B)) ^ 2 * (256 * D * B) = D / B / 65536 := by
      field_simp; ring
    have k2 : 1 / (2 * (1 + 32 * c₆)) ≤ D / B := by
      rw [div_le_div_iff₀ (by positivity) B0]; linarith
    have k3 : 4 * cInt c₆ = 1 / (2 * (1 + 32 * c₆)) / 65536 := by
      unfold cInt; field_simp; norm_num
    linarith
  have fin := (ENNReal.ofReal_le_ofReal key).trans final
  rw [ENNReal.ofReal_add (by have := cInt_pos h6; positivity) (by positivity)] at fin
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 fin

end DSTriviality.Current
