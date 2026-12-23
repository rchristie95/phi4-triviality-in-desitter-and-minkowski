import DSTriviality.MixingBox

/-!
# The mixing proposition, conditional on the four-dimensional estimates

`mixing_conditional` is `prop:one` of `sphere_paper.tex`.  Hypotheses:

* `Prop4`: (H1), and (C1), (C2) for `v ≠ 0`;
* `far`: `lem:far`, in the form `h_i(u) ≤ C₃ h_i(v)` on `Λ_{2M}`;
* `var`: the variance bound of `lem:N` for each factor `N_i` (proved from (P1) to (P4) in `MixingVar.lean`).

(C1), (C2) are theorems of the literature, and `far`, `var` are lemmas of the paper; none of these is proved in this file.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Numbers -/

lemma pow_lin {c t : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ t) (h3 : t ≤ 3) (k : ℕ) :
    (1 + c * t) ^ k ≤ 1 + k * c * (1 + 3 * c) ^ k * t := by
  have h1 : 1 + c * t ≤ 1 + 3 * c := by nlinarith
  have h2 : (1 : ℝ) ≤ 1 + 3 * c := by linarith
  have h4 : 0 ≤ c * t := mul_nonneg hc h0
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : (1 + c * t) ^ k ≤ (1 + 3 * c) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    have e2 : (1 + 3 * c) ^ k ≤ (1 + 3 * c) ^ (k + 1) := pow_le_pow_right₀ h2 (Nat.le_succ k)
    calc (1 + c * t) ^ (k + 1) = (1 + c * t) ^ k + c * t * (1 + c * t) ^ k := by ring
      _ ≤ (1 + k * c * (1 + 3 * c) ^ k * t) + c * t * (1 + 3 * c) ^ k := add_le_add ih (mul_le_mul_of_nonneg_left e1 h4)
      _ = 1 + (k + 1) * (c * t) * (1 + 3 * c) ^ k := by ring
      _ ≤ 1 + (k + 1) * (c * t) * (1 + 3 * c) ^ (k + 1) := by
          have := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by positivity : (0 : ℝ) ≤ k + 1) h4)
          linarith
      _ = _ := by push_cast; ring

lemma lin_aux {X t : ℝ} (h : 0 ≤ t) : 1 + X * t ≤ (X + 1) * t + 1 := by nlinarith

lemma sqrt_aux {a e : ℝ} (h : 0 < a) : √a / 2 + 1 / (2 * √a) * a + e = √a + e := by
  have h1 := Real.mul_self_sqrt h.le
  have h2 := Real.sqrt_pos.2 h
  congr 1
  field_simp
  nlinarith

lemma sqrt_add_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  nlinarith

lemma exists_root {e N k : ℕ} (he : e ≠ 0) (h : k ^ e ≤ N) : ∃ q : ℕ, k ≤ q ∧ q ^ e ≤ N ∧ N < (q + 1) ^ e := by
  have key : ∀ r : ℕ, ∀ k, k ^ e ≤ N → N < (k + r) ^ e → ∃ q, k ≤ q ∧ q ^ e ≤ N ∧ N < (q + 1) ^ e := by
    intro r
    induction r with
    | zero => intro k a b; exact absurd b (not_lt.2 a)
    | succ r ih =>
      intro k a b
      by_cases c : N < (k + 1) ^ e
      · exact ⟨k, le_rfl, a, c⟩
      · obtain ⟨q, hq, hq'⟩ := ih (k + 1) (not_lt.1 c) (by rwa [show k + 1 + r = k + (r + 1) by ring])
        exact ⟨q, by omega, hq'⟩
  refine key (N + 1) _ h ?_
  calc N < N + 1 := Nat.lt_succ_self N
    _ ≤ k + (N + 1) := Nat.le_add_left _ _
    _ ≤ _ := Nat.le_self_pow he _

/-- The scale `q = ⌊N^{1/128}⌋`. -/
lemma exists_scale {n N : ℕ} (h : n ^ 768 ≤ N) : ∃ q : ℕ, n ^ 6 ≤ q ∧ q ^ 128 ≤ N ∧ N < (q + 1) ^ 128 :=
  exists_root (by norm_num) (by rwa [← pow_mul])

lemma log_scale {q N : ℕ} (hN : 1 < N) (h : N < (q + 1) ^ 128) : Real.log N ≤ 128 * q := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (N : ℝ) ≤ ((q : ℝ) + 1) ^ 128 := by exact_mod_cast h.le
  calc Real.log N ≤ Real.log (((q : ℝ) + 1) ^ 128) := Real.log_le_log h0 h1
    _ = 128 * Real.log ((q : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    _ ≤ 128 * q := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by positivity)
        linarith

/-- The powers of Step 2. -/
lemma scales {n q N : ℕ} (hn : 2 ≤ n) (h1 : n ^ 6 ≤ q) (h2 : q ^ 128 ≤ N) :
    64 ≤ q ∧ n + 2 ≤ q ∧ 2 * n + 2 ≤ q - 1 ∧ 2 * q + 2 ≤ q ^ 2 ∧ q ^ 2 ≤ (2 * q) ^ 8 ∧ 2 * (2 * q) ^ 8 ≤ q ^ 32 ∧
      2 * (q ^ 32 + 1) + 2 ≤ N := by
  have a : 64 ≤ q := le_trans (by simpa using Nat.pow_le_pow_left hn 6) h1
  have b : 32 * n ≤ q := by
    calc 32 * n = 2 ^ 5 * n := by norm_num
      _ ≤ n ^ 5 * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 5)
      _ = n ^ 6 := by ring
      _ ≤ q := h1
  have q0 : 1 ≤ q := by omega
  have c : 64 ^ 2 ≤ q ^ 24 := (Nat.pow_le_pow_left a 2).trans (Nat.pow_le_pow_right q0 (by norm_num))
  have d : 1 ≤ q ^ 32 := Nat.one_le_pow _ _ q0
  have e : 64 * q ^ 32 ≤ q ^ 128 := by
    calc 64 * q ^ 32 ≤ q ^ 96 * q ^ 32 := Nat.mul_le_mul_right _ (a.trans (Nat.le_self_pow (by norm_num) q))
      _ = q ^ 128 := by rw [← pow_add]
  refine ⟨a, by omega, by omega, by nlinarith, ?_, ?_, by omega⟩
  · calc q ^ 2 ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  · calc 2 * (2 * q) ^ 8 = 512 * q ^ 8 := by ring
      _ ≤ q ^ 24 * q ^ 8 := Nat.mul_le_mul_right _ (le_trans (by norm_num) c)
      _ = q ^ 32 := by rw [← pow_add]

section
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ℕ}
  {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ} {η C₁ c₂ : ℝ}

/-- The constant of Step 2, for `k₁` currents with sources and `k₂` currents in all. -/
noncomputable def cstTwo (C₁ c₂ C₃ : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  k₁ * (442368 * C₁ ^ 2 / c₂ * 2 ^ 24 + 3456 * C₁ * C₃) + k₂ * (47775744 * C₁ ^ 2 * 8 + 47775744 * C₁ ^ 2 * 2)

lemma cstTwo_nonneg (h1 : 0 ≤ C₁) (h2 : 0 < c₂) {C₃ : ℝ} (h3 : 0 ≤ C₃) (k₁ k₂ : ℕ) : 0 ≤ cstTwo C₁ c₂ C₃ k₁ k₂ := by
  unfold cstTwo; positivity

open Classical in
/-- **Step 2 in four dimensions**: `P[𝒢ᶜ] ≤ C q^{-1/2}`, with `q = ⌊N^{1/128}⌋`. -/
theorem step_two (A : Prop4 p K Q J G₀ L η C₁ c₂) (hp : Function.Injective p) {n N q : ℕ} (hn : 2 ≤ n)
    (q1 : n ^ 6 ≤ q) (q2 : q ^ 128 ≤ N) (hL : 8 * N ≤ L) {C₃ : ℝ} (hC : 0 ≤ C₃) (h : ι → V → ℝ≥0∞) {x u : ι → V}
    (hx : ∀ i, nrm (p (x i)) ≤ n) (hu : ∀ i, q ^ 2 ≤ nrm (p (u i)) ∧ nrm (p (u i)) ≤ (2 * q) ^ 8)
    (far : ∀ i v, nrm (p v) ≤ q → h i v ≤ ENNReal.ofReal C₃ * h i (u i)) :
    ∑ i, (leB K Q (fun v w => nn (p v) (p w)) J (bx p (q ^ 32)) (fun v => GG K Q v (u i)) (x i)
        + leB K Q (fun v w => nn (p v) (p w)) J (bx p q)ᶜ (h i) (u i))
      + (Fintype.card (ι ⊕ κ)) * (coB K Q (fun v w => nn (p v) (p w)) J (bx p (q ^ 32 + 1)) (bx p N)ᶜ
        + coB K Q (fun v w => nn (p v) (p w)) J (bx p n) (bx p (q - 1))ᶜ)
      ≤ ENNReal.ofReal (cstTwo C₁ c₂ C₃ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) / √q) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := scales hn q1 q2
  have C0 := A.C0
  have c0 := A.c0
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have r0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 q0
  have rq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt q0.le
  have q1' : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have r1 : √(q : ℝ) ≤ q := by
    have : (1 : ℝ) ≤ √(q : ℝ) := Real.one_le_sqrt.2 q1'
    nlinarith
  have rk : ∀ k : ℕ, k ≠ 0 → √(q : ℝ) ≤ (q : ℝ) ^ k := fun k hk => r1.trans (le_self_pow₀ q1' hk)
  -- the four powers
  have t1 : ((((2 * q) ^ 8 : ℕ) : ℝ) ^ 3 / ((q ^ 32 : ℕ) : ℝ)) ≤ 2 ^ 24 / √q := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) r0]
    calc ((2 * (q : ℝ)) ^ 8) ^ 3 * √q ≤ ((2 * (q : ℝ)) ^ 8) ^ 3 * (q : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_left (rk 8 (by norm_num)) (by positivity)
      _ = 2 ^ 24 * (q : ℝ) ^ 32 := by ring
  have t2 : (q : ℝ) ^ 3 / ((q ^ 2 : ℕ) : ℝ) ^ 2 ≤ 1 / √q := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) r0]
    calc (q : ℝ) ^ 3 * √q ≤ (q : ℝ) ^ 3 * q := mul_le_mul_of_nonneg_left r1 (by positivity)
      _ = 1 * ((q : ℝ) ^ 2) ^ 2 := by ring
  have t3 : ((q ^ 32 + 1 : ℕ) : ℝ) ^ 3 / N ≤ 8 / √q := by
    have n0 : (q : ℝ) ^ 128 ≤ N := by exact_mod_cast q2
    have n1 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < (q : ℝ) ^ 128).trans_le n0
    have o : (1 : ℝ) ≤ (q : ℝ) ^ 32 := one_le_pow₀ q1'
    rw [div_le_div_iff₀ n1 r0]
    push_cast
    calc ((q : ℝ) ^ 32 + 1) ^ 3 * √q ≤ (2 * (q : ℝ) ^ 32) ^ 3 * (q : ℝ) ^ 32 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3) (rk 32 (by norm_num)) r0.le (by positivity)
      _ = 8 * (q : ℝ) ^ 128 := by ring
      _ ≤ 8 * N := by linarith
  have t4 : (n : ℝ) ^ 3 / ((q - 1 : ℕ) : ℝ) ≤ 2 / √q := by
    have e : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have q64 : (64 : ℝ) ≤ q := by exact_mod_cast s1
    have n3 : (n : ℝ) ^ 3 ≤ √q := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]; exact_mod_cast q1
    rw [e, div_le_div_iff₀ (by linarith) r0]
    calc (n : ℝ) ^ 3 * √q ≤ √q * √q := mul_le_mul_of_nonneg_right n3 r0.le
      _ = q := rq
      _ ≤ 2 * (q - 1) := by linarith
  -- the four estimates
  have b1 : ∀ i, leB K Q (fun v w => nn (p v) (p w)) J (bx p (q ^ 32)) (fun v => GG K Q v (u i)) (x i)
      ≤ ENNReal.ofReal (442368 * C₁ ^ 2 / c₂ * (2 ^ 24 / √q)) := fun i => by
    refine (leB_out A hp (M := (2 * q) ^ 8) (Nat.one_le_pow _ _ (by omega)) s6 (by omega)
      ((hx i).trans (by omega)) (hu i).2 fun k => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left t1 (by positivity)))
    have a1 := hx i
    have a2 := (hu i).1
    rw [← k] at a2; omega
  have b2 : ∀ i, leB K Q (fun v w => nn (p v) (p w)) J (bx p q)ᶜ (h i) (u i)
      ≤ ENNReal.ofReal (3456 * C₁ * C₃ * (1 / √q)) := fun i =>
    (leB_in A hp (by omega) s4 (hu i).1 (by have := (hu i).2; omega) (far i)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left t2 (by positivity)))
  have b3 := (coB_box A hp (r₁ := q ^ 32 + 1) (r₂ := N) (by omega) (by omega) (by omega)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left t3 (by positivity)))
  have b4 := (coB_box A hp (r₁ := n) (r₂ := q - 1) (by omega) (by omega) (by omega)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left t4 (by positivity)))
  refine (add_le_add (sum_le_sum fun i _ => add_le_add (b1 i) (b2 i)) (mul_le_mul_right (add_le_add b3 b4) _)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold cstTwo
  ring

/-! ## The weights of the paper -/

variable (p) in
/-- The annulus `{u : 2^k ≤ |u| < 2^{k+1}}`. -/
def Ann (k : ℕ) : Finset V := {u | 2 ^ k ≤ nrm (p u) ∧ nrm (p u) < 2 ^ (k + 1)}

variable (K Q) in
/-- `a(u) = G(x,u) h(u) / h(x)`, for the far source with weight `w`. -/
noncomputable def aw (w : V → ℝ≥0) (x u : V) : ℝ≥0∞ := GG K Q x u * hh K Q univ w u / hh K Q univ w x

open Classical in
variable (K Q p) in
/-- The coefficient of `I_u` in `N`: `1/(|𝒦| A_k)` for `u` in the annulus `k ∈ 𝒦`. -/
noncomputable def cw (𝒦 : Finset ℕ) (w : V → ℝ≥0) (x u : V) : ℝ≥0∞ :=
  ∑ k ∈ 𝒦, if u ∈ Ann p k then (𝒦.card : ℝ≥0∞)⁻¹ * (∑ v ∈ Ann p k, aw K Q w x v)⁻¹ else 0

lemma cw_sum {𝒦 : Finset ℕ} (hne : 𝒦.Nonempty) {w : V → ℝ≥0} {x : V} (h0 : ∀ k ∈ 𝒦, ∑ v ∈ Ann p k, aw K Q w x v ≠ 0)
    (h1 : ∀ k ∈ 𝒦, ∑ v ∈ Ann p k, aw K Q w x v ≠ ∞) : ∑ u, cw K Q p 𝒦 w x u * aw K Q w x u = 1 := by
  classical
  unfold cw
  simp only [sum_mul]
  rw [sum_comm]
  have : ∀ k ∈ 𝒦, ∑ u, (if u ∈ Ann p k then (𝒦.card : ℝ≥0∞)⁻¹ * (∑ v ∈ Ann p k, aw K Q w x v)⁻¹ else 0) * aw K Q w x u
      = (𝒦.card : ℝ≥0∞)⁻¹ := fun k hk => by
    simp only [ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, ← mul_sum, mul_assoc, ENNReal.inv_mul_cancel (h0 k hk) (h1 k hk), mul_one]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (card_pos.2 hne).ne') (ENNReal.natCast_ne_top _)

/-- For the source averaged over `D`, the hypothesis `far` of `mixing_conditional` follows from (H2), with `C₃ = 3/2`. -/
lemma far_of_H2 {w : V → ℝ≥0} {N : ℕ} (hL : 8 * N ≤ L) (hη : η ≤ 1 / 2)
    (H2 : ∀ u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → |(hh K Q univ w u).toReal / (hh K Q univ w v).toReal - 1| ≤ η)
    (u v : V) (hu : nrm (p u) ^ 16 ≤ 2 ^ 16 * N) (hv : nrm (p v) ^ 16 ≤ 2 ^ 16 * N) :
    hh K Q univ w u ≤ ENNReal.ofReal (3 / 2) * hh K Q univ w v := by
  have rad : ∀ r : ℕ, r ^ 16 ≤ 2 ^ 16 * N → 2 * r ≤ L := fun r h => by
    have h1 : r ^ 16 ≤ (2 * N) ^ 16 := by
      rw [mul_pow]; exact h.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N))
    have := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
    omega
  have fu : hh K Q univ w u ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () u
  have fv : hh K Q univ w v ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () v
  have h := H2 u v (rad _ hu) (rad _ hv)
  have pos : 0 < (hh K Q univ w v).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun k => ?_
    rw [← k, div_zero, zero_sub, abs_neg, abs_one] at h
    linarith
  have h1 : (hh K Q univ w u).toReal ≤ 3 / 2 * (hh K Q univ w v).toReal := by
    rw [← div_le_iff₀ pos]; linarith [(abs_le.1 h).2]
  rw [← ENNReal.ofReal_toReal fu, ← ENNReal.ofReal_toReal fv, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h1

/-- The constant of the mixing proposition. -/
noncomputable def cstMix (C₁ c₂ C₃ C₄ : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  √(k₁ * C₄ * (1 + 3 * C₄) ^ k₁ + 1) + cstTwo C₁ c₂ C₃ k₁ k₂ * √128

open Classical in
/-- **The mixing proposition (`prop:one`), conditionally.**  `n^768 ≤ N ≤ L/8`, `n ≥ 2`.  The currents `n_i`, `i ∈ ι`, have a source
in the block of `x_i ∈ Λ_n` and a far source averaged with the weight `wt i`, supported outside `Λ_N`; the currents of `κ` are
sourceless.  `E` depends on edges within `Λ_n`, `F` on edges with both ends outside `Λ_N`.  `𝒦` is a set of scales with
`N^{1/64} ≤ 2^k`, `2^{k+1} ≤ N^{1/16}`.  The weights are `δ(u) = ∏ a_i(u_i) / (|𝒦| A_k)`.

Hypotheses on the system: `A` is (H1), (C1), (C2); `far` is `lem:far` (see `far_of_H2`); `var` is the variance bound of `lem:N`.
The constant `cstMix` depends only on `C₁, c₂, C₃, C₄` and the numbers of currents. -/
theorem mixing_conditional (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J)
    (hp : Function.Injective p) (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z)
    (A : Prop4 p K Q J G₀ L η C₁ c₂)
    {n N : ℕ} (hn : 2 ≤ n) (hnN : n ^ 768 ≤ N) (hL : 8 * N ≤ L)
    {wt : ι → V → ℝ≥0} (hw : ∀ i y, wt i y ≠ 0 → N < nrm (p y))
    {x : ι → V} (hx : ∀ i, nrm (p (x i)) ≤ n) (h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0)
    {𝒦 : Finset ℕ} (hne : 𝒦.Nonempty) (h𝒦 : ∀ k ∈ 𝒦, N ≤ (2 ^ k) ^ 64 ∧ (2 ^ (k + 1)) ^ 16 ≤ N)
    {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (far : ∀ i u v, nrm (p u) ^ 16 ≤ 2 ^ 16 * N → nrm (p v) ^ 16 ≤ 2 ^ 16 * N →
      hh K Q univ (wt i) u ≤ ENNReal.ofReal C₃ * hh K Q univ (wt i) v)
    {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (var : ∀ i, Eav K Q univ (wt i) (x i) (fun a n n' => sqd (N1 K Q (cw K Q p 𝒦 (wt i) (x i)) (x i) a n n'))
      ≤ ENNReal.ofReal (C₄ * (1 / Real.log N + η)))
    {E F : Fam V ι κ b → ℝ≥0∞} (hE : JOn (within (bk b (bx p n))) E) (hF : JOn (within (bk b (bx p N)ᶜ)) F)
    (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1) :
    ∑ u : ι → V, del K Q wt (fun i => cw K Q p 𝒦 (wt i) (x i)) x u = 1 ∧
    |(EJ K Q wt x (fun _ n _ => E n * F n)).toReal
      - (∑ u : ι → V, del K Q wt (fun i => cw K Q p 𝒦 (wt i) (x i)) x u
          * (Pxu K Q κ x u E * Puh K Q wt κ u F)).toReal|
      ≤ cstMix C₁ c₂ C₃ C₄ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) * (1 / √(Real.log N) + √η) := by
  obtain ⟨q, q1, q2, q3⟩ := exists_scale hnN
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := scales hn q1 q2
  obtain ⟨M, m1, m2, m3⟩ := exists_root (e := 16) (N := N) (k := q ^ 2) (by norm_num) (by
    rw [← pow_mul]; exact (Nat.pow_le_pow_right (by omega) (by norm_num)).trans q2)
  have m4 : M ≤ (2 * q) ^ 8 := by
    have h3 : M ^ 16 < ((q + 1) ^ 8) ^ 16 := by rw [← pow_mul]; exact m2.trans_lt q3
    exact ((Nat.pow_lt_pow_iff_left (by norm_num)).1 h3).le.trans (Nat.pow_le_pow_left (by omega) 8)
  have C0 := A.C0
  have c0 := A.c0
  -- the range of the sites `u`
  have rng : ∀ k ∈ 𝒦, ∀ u ∈ Ann p k, N ≤ nrm (p u) ^ 64 ∧ nrm (p u) ^ 16 ≤ N := fun k hk u hu => by
    have hu := (mem_filter.1 hu).2
    exact ⟨(h𝒦 k hk).1.trans (Nat.pow_le_pow_left hu.1 64), (Nat.pow_le_pow_left hu.2.le 16).trans (h𝒦 k hk).2⟩
  have rng' : ∀ u : V, N ≤ nrm (p u) ^ 64 → nrm (p u) ^ 16 ≤ N → q ^ 2 ≤ nrm (p u) ∧ nrm (p u) ≤ M := fun u h1 h2 => by
    constructor
    · refine (Nat.pow_le_pow_iff_left (n := 64) (by norm_num)).1 ?_
      rw [← pow_mul]; exact q2.trans h1
    · exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_left (by norm_num)).1 (h2.trans_lt m3))
  have n16 : n ^ 16 ≤ N := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hnN
  have big : ∀ {t : ℕ}, t ≤ N → t ≤ 2 ^ 16 * N := fun h => h.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  -- the sums `A_k`
  have a0 : ∀ i, ∀ k ∈ 𝒦, ∑ v ∈ Ann p k, aw K Q (wt i) (x i) v ≠ 0 := fun i k hk => by
    have hz : nrm (fun _ => (2 ^ k : ℤ)) = 2 ^ k := by
      have : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by rw [Int.natAbs_pow]; rfl
      simp only [nrm, this]
      exact sup_const univ_nonempty _
    have hk1 : 2 ^ k ≤ N := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)).trans
      ((Nat.le_self_pow (by norm_num) _).trans (h𝒦 k hk).2)
    obtain ⟨v, hv⟩ := hV (fun _ => (2 ^ k : ℤ)) (by rw [hz]; omega)
    have hvn : nrm (p v) = 2 ^ k := by rw [hv, hz]
    have hvA : v ∈ Ann p k := mem_filter.2 ⟨mem_univ _, by rw [hvn], by
      rw [hvn]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)⟩
    have r := rng k hk v hvA
    have r' := rng' v r.1 r.2
    have xn := hx i
    refine fun h => absurd (sum_eq_zero_iff.1 h v hvA) ?_
    unfold aw
    refine ENNReal.div_ne_zero.2 ⟨mul_ne_zero (fun g => ?_) (fun g => ?_), hi_ne_top K Q wt i (x i)⟩
    · have hd : p (x i) - p v ≠ 0 := fun e => by rw [sub_eq_zero.1 e] at xn; omega
      have lo := A.lo (by omega) (by omega) hd le_rfl
      rw [g, mul_zero] at lo
      have np : (0 : ℝ) < nrm (p (x i) - p v) := by exact_mod_cast nrm_pos hd
      exact absurd (ENNReal.ofReal_pos.2 (by positivity)) (not_lt.2 lo)
    · have := far i (x i) v (big ((Nat.pow_le_pow_left xn 16).trans n16)) (big r.2)
      rw [g, mul_zero] at this
      exact h0 i (nonpos_iff_eq_zero.1 this)
  have a1 : ∀ i, ∀ k ∈ 𝒦, ∑ v ∈ Ann p k, aw K Q (wt i) (x i) v ≠ ∞ := fun i k _ => ENNReal.sum_ne_top.2 fun v _ =>
    ENNReal.div_ne_top (ENNReal.mul_ne_top (GG_ne_top K Q _ _) (hi_ne_top K Q wt i v)) (h0 i)
  set c : ι → V → ℝ≥0∞ := fun i => cw K Q p 𝒦 (wt i) (x i) with hc
  have hm : ∀ i, ∑ u, c i u * (GG K Q (x i) u * hi K Q wt i u / hi K Q wt i (x i)) = 1 := fun i => cw_sum hne (a0 i) (a1 i)
  have cfin : ∀ i u, c i u ≠ ∞ := fun i u => ENNReal.sum_ne_top.2 fun k hk => by
    split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (card_pos.2 hne).ne')) (ENNReal.inv_ne_top.2 (a0 i k hk))
    · exact ENNReal.zero_ne_top
  have csup : ∀ i u, c i u ≠ 0 → u ∈ bx p M ∧ u ∉ bx p (q ^ 2 - 1) := fun i u h => by
    obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero h
    have hu : u ∈ Ann p k := by
      by_contra g; exact hk' (ite_eq_right g)
    have r := rng k hk u hu
    have r' := rng' u r.1 r.2
    exact ⟨mem_bx.2 r'.2, fun g => by have := mem_bx.1 g; omega⟩
  refine ⟨del_sum hm, ?_⟩
  -- the variance
  have N1' : 1 < N := by omega
  have l0 : 0 < Real.log N := Real.log_pos (by exact_mod_cast N1')
  have l1 : 1 / Real.log N ≤ 2 := by
    rw [div_le_iff₀ l0]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast N1')
    have l2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at l2
    linarith
  set t : ℝ := 1 / Real.log N + η with ht
  have t0 : 0 < t := by have := A.η0; positivity
  have t3 : t ≤ 3 := by have := A.η1; linarith
  set D : ℝ := Fintype.card ι * C₄ * (1 + 3 * C₄) ^ Fintype.card ι + 1 with hD
  have D0 : 0 < D := by positivity
  have hv : EJ K Q wt (κ := κ) x (fun a n n' => sqd (NN Q c x a n n')) ≤ ENNReal.ofReal (D * t) := by
    have h1 := var_joint Q wt (κ := κ) hK cfin h0 hm var
    refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 (h1.trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ((pow_lin hC₄ t0.le t3 _).trans ?_)
    exact lin_aux t0.le
  -- Step 2
  have hε : ∀ u : ι → V, (∀ i, u i ∈ bx p M ∧ u i ∉ bx p (q ^ 2 - 1)) → _ :=
    fun u hu => step_two (κ := κ) A hp hn q1 q2 hL hC₃ (hi K Q wt) hx
      (fun i => ⟨by have := (hu i).2; rw [mem_bx] at this; omega, (mem_bx.1 (hu i).1).trans m4⟩) fun i v hv => far i v (u i)
        (big ((Nat.pow_le_pow_left hv 16).trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans q2))) (by
          exact big ((Nat.pow_le_pow_left (mem_bx.1 (hu i).1) 16).trans m2))
  have s0 : 0 < √(D * t) := Real.sqrt_pos.2 (by positivity)
  have main := mixing_finite Q wt (κ := κ) hK hN (boxes_box (p := p) s2 (by omega) m1 (by omega) (by omega)) hE hF E1 F1 cfin csup
    (fun i => mem_bx.2 (hx i)) h0 hm (fun i y h g => absurd (mem_bx.1 g) (not_le.2 (hw i y h))) hv hε s0
  -- the error in one number
  set S : ℝ := cstTwo C₁ c₂ C₃ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) with hS
  have S0 : 0 ≤ S := cstTwo_nonneg C0 c0 hC₃ _ _
  have e1 : ENNReal.ofReal (√(D * t) / 2) + ENNReal.ofReal (1 / (2 * √(D * t))) * ENNReal.ofReal (D * t)
      + ENNReal.ofReal (S / √q) = ENNReal.ofReal (√(D * t) + S / √q) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [sqrt_aux (by positivity)]
  rw [e1] at main
  obtain ⟨y1, y2⟩ := main
  have r0 : 0 ≤ √(D * t) + S / √q := by positivity
  have f1 : EJ K Q wt x (fun _ n (_ : Fam V ι κ b) => E n * F n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← EJ_one (κ := κ) (Q := Q) h0]
    exact EJ_mono K Q wt x fun _ n _ => mul_le_one (E1 n) (F1 n)
  have f2 := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨f1, ENNReal.ofReal_ne_top⟩) y2
  have z1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f2, ENNReal.ofReal_ne_top⟩) y1
  have z2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, ENNReal.ofReal_ne_top⟩) y2
  rw [ENNReal.toReal_add f2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal r0] at z1
  rw [ENNReal.toReal_add f1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal r0] at z2
  refine (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ √(D * t) + S / √q).trans ?_
  -- the bound of the statement
  have g1 : √(D * t) ≤ √D * (1 / √(Real.log N) + √η) := by
    rw [Real.sqrt_mul D0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have : √(1 / Real.log N) = 1 / √(Real.log N) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [← this, ht]
    exact sqrt_add_aux (by positivity) A.η0
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have g2 : 1 / √(q : ℝ) ≤ √128 * (1 / √(Real.log N)) := by
    have h1 : √(Real.log N) ≤ √128 * √(q : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (log_scale N1' q3)
    have h2 : 0 < √(Real.log N) := Real.sqrt_pos.2 l0
    have h3 : 0 < √(q : ℝ) := Real.sqrt_pos.2 q0
    rw [mul_one_div, div_le_div_iff₀ h3 h2, one_mul]
    exact h1
  have g3 : S / √q ≤ S * √128 * (1 / √(Real.log N) + √η) := by
    calc S / √q = S * (1 / √q) := by ring
      _ ≤ S * (√128 * (1 / √(Real.log N))) := mul_le_mul_of_nonneg_left g2 S0
      _ ≤ S * √128 * (1 / √(Real.log N) + √η) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)
  unfold cstMix
  rw [← hS, ← hD, add_mul (√D)]
  exact add_le_add g1 g3

end

end DSTriviality.Current
