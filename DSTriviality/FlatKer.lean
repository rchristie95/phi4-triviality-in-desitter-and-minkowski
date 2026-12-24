module

public import DSTriviality.MixingBox

/-!
# An explicit superharmonic function on `ℤ⁴`

`ps b v = 1/(|v|² + b)` and `Sb b v = 8 ps(v) - ∑ ps(v ± e_i)`.  For `b ≥ 64` the function `Sb b` is positive, of size `b/(|v|² + b)³`, equal to `8b/(|v|² + b)³` up to a relative error `28/b`,
and it decreases when the last coordinate grows in absolute value.
-/

@[expose] public section

open Filter Topology
open DSTriviality.Current (Z4)

namespace DSTriviality.Weak4

/-- `|v|²`. -/
noncomputable def sqv (v : Z4) : ℝ := ∑ i, (v i : ℝ) ^ 2

noncomputable def ps (b : ℝ) (v : Z4) : ℝ := (sqv v + b)⁻¹

/-- The neighbour of `x` in the direction `i`. -/
def up (x : Z4) (i : Fin 4) (e : ℤ) : Z4 := Function.update x i (x i + e)

/-- The sum over the eight neighbours. -/
def nbs (u : Z4 → ℝ) (x : Z4) : ℝ := ∑ i, (u (up x i 1) + u (up x i (-1)))

noncomputable def Sb (b : ℝ) (v : Z4) : ℝ := 8 * ps b v - nbs (ps b) v

/-- `Sb` in terms of the squares of the coordinates. -/
noncomputable def sS (b : ℝ) (t : Fin 4 → ℝ) : ℝ := 8 / (∑ i, t i + b) - ∑ i, 2 * (∑ i, t i + b + 1) / ((∑ i, t i + b + 1) ^ 2 - 4 * t i)

lemma sqv_nn (v : Z4) : 0 ≤ sqv v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqv_up (v : Z4) (i : Fin 4) (e : ℤ) : sqv (up v i e) = sqv v + 2 * e * v i + e ^ 2 := by
  unfold sqv up
  have h : ∀ j, ((Function.update v i (v i + e) j : ℤ) : ℝ) ^ 2 = (v j : ℝ) ^ 2 + if j = i then 2 * (e : ℝ) * v i + (e : ℝ) ^ 2 else 0 := fun j => by
    by_cases k : j = i
    · subst k; rw [Function.update_self, ite_eq_left rfl]; push_cast; ring
    · rw [Function.update_of_ne k, ite_eq_right k, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

variable {b : ℝ} (hb : 64 ≤ b) {t : Fin 4 → ℝ} (ht : ∀ i, 0 ≤ t i)
include hb ht

lemma den (i : Fin 4) : (∑ i, t i + b + 1) ^ 2 / 2 ≤ (∑ i, t i + b + 1) ^ 2 - 4 * t i := by
  have := Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i)
  have h0 := ht i
  nlinarith

omit hb ht in
lemma Sb_eq (hb : 64 ≤ b) (v : Z4) : Sb b v = sS b fun i => (v i : ℝ) ^ 2 := by
  have ht : ∀ i, 0 ≤ (v i : ℝ) ^ 2 := fun _ => sq_nonneg _
  unfold Sb sS nbs ps
  simp only [sqv_up]
  change 8 * (sqv v + b)⁻¹ - _ = 8 / (sqv v + b) - ∑ i, 2 * (sqv v + b + 1) / ((sqv v + b + 1) ^ 2 - 4 * (v i : ℝ) ^ 2)
  rw [← div_eq_mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have d := den hb ht i
  change (sqv v + b + 1) ^ 2 / 2 ≤ (sqv v + b + 1) ^ 2 - 4 * (v i : ℝ) ^ 2 at d
  have q0 := sqv_nn v
  set q := sqv v + b
  have Q0 : 0 < q + 1 := by linarith
  have e : (q + 1) ^ 2 - 4 * (v i : ℝ) ^ 2 = (q + 1 + 2 * v i) * (q + 1 - 2 * v i) := by ring
  have p : 0 < (q + 1 + 2 * v i) * (q + 1 - 2 * v i) := by rw [← e]; have := pow_pos Q0 2; linarith
  have n1 := left_ne_zero_of_mul p.ne'
  have n2 := right_ne_zero_of_mul p.ne'
  rw [e]
  push_cast
  rw [show sqv v + 2 * 1 * (v i : ℝ) + 1 ^ 2 + b = q + 1 + 2 * v i by ring, show sqv v + 2 * -1 * (v i : ℝ) + (-1) ^ 2 + b = q + 1 - 2 * v i by ring]
  field_simp; ring

/-- The expansion of `sS`. -/
lemma sS_exp : |sS b t - 8 * (b + 1) / ((∑ i, t i + b) * (∑ i, t i + b + 1) ^ 2)| ≤ 192 / ((∑ i, t i + b) * (∑ i, t i + b + 1) ^ 2) := by
  have s0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
  have D := den hb ht
  have T : ∀ i, t i ≤ ∑ i, t i := fun i => Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i)
  unfold sS
  set s := ∑ i, t i with hs
  set q := s + b with hq
  have q0 : 0 < q := by linarith
  have Q0 : 0 < q + 1 := by linarith
  have k : 8 / q - ∑ i, 2 * (q + 1) / ((q + 1) ^ 2 - 4 * t i) - 8 * (b + 1) / (q * (q + 1) ^ 2) = ∑ i, 2 / q * ((q + 1 - 4 * t i) * (4 * t i) / ((q + 1) ^ 2 * ((q + 1) ^ 2 - 4 * t i))) := by
    have e : ∀ i, 2 / q * ((q + 1 - 4 * t i) * (4 * t i) / ((q + 1) ^ 2 * ((q + 1) ^ 2 - 4 * t i))) = 2 / q - 2 * (q + 1) / ((q + 1) ^ 2 - 4 * t i) - 2 / q * ((q + 1 - 4 * t i) / (q + 1) ^ 2) := fun i => by
      have := D i
      have p : (q + 1) ^ 2 - 4 * t i ≠ 0 := by have := pow_pos Q0 2; linarith
      field_simp; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hs]; push_cast
    have : b = q - s := by rw [hq]; ring
    rw [this]; field_simp; ring
  rw [k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have m : ∀ i, |2 / q * ((q + 1 - 4 * t i) * (4 * t i) / ((q + 1) ^ 2 * ((q + 1) ^ 2 - 4 * t i)))| ≤ 48 / (q * (q + 1) ^ 2) := fun i => by
    have d := D i
    have h0 := ht i
    have h1 := T i
    have Q2 := pow_pos Q0 2
    have p : 0 < (q + 1) ^ 2 - 4 * t i := by linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / q), abs_div, abs_of_pos (by positivity : 0 < (q + 1) ^ 2 * ((q + 1) ^ 2 - 4 * t i)), abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * t i)]
    have a : |q + 1 - 4 * t i| ≤ 3 * (q + 1) := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ 2 / q * (3 * (q + 1) * (4 * (q + 1)) / ((q + 1) ^ 2 * ((q + 1) ^ 2 / 2))) := by gcongr; linarith
      _ = _ := by field_simp; ring
  refine (Finset.sum_le_sum fun i _ => m i).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

lemma sS_bd : 4 * b / (∑ i, t i + b) ^ 3 ≤ sS b t ∧ sS b t ≤ 12 * b / (∑ i, t i + b) ^ 3 ∧ |sS b t - 8 * b / (∑ i, t i + b) ^ 3| ≤ 224 / (∑ i, t i + b) ^ 3 := by
  have s0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
  have E := abs_le.1 (sS_exp hb ht)
  set q := ∑ i, t i + b with hq
  have qb : b ≤ q := by linarith
  have q0 : 0 < q := by linarith
  have Q0 : 0 < q + 1 := by linarith
  set P := q * (q + 1) ^ 2 with hP
  have P0 : 0 < P := by positivity
  have e1 : 1 / P ≤ 1 / q ^ 3 := one_div_le_one_div_of_le (by positivity) (by rw [hP]; nlinarith [sq_nonneg q])
  have e2 : 1 / q ^ 3 - 1 / P ≤ 3 / q ^ 4 := by
    have : 1 / q ^ 3 - 1 / P = (2 * q + 1) / (q ^ 3 * (q + 1) ^ 2) := by rw [hP]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * q + 1) * q ≤ 3 * (q + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q ^ 3)
    nlinarith
  have e3 : b * (3 / q ^ 4) ≤ 3 / q ^ 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right qb (by positivity : 0 ≤ 3 * q ^ 3)
    nlinarith
  have i0 : 0 < 1 / q ^ 3 := by positivity
  have f1 : 8 * (b + 1) / P = 8 * (b + 1) * (1 / P) := by ring
  have f2 : 192 / P = 192 * (1 / P) := by ring
  have g1 : ∀ c : ℝ, c / q ^ 3 = c * (1 / q ^ 3) := fun c => by ring
  rw [f1, f2] at E
  rw [g1 (4 * b), g1 (12 * b), g1 (8 * b), g1 224]
  rw [g1 3] at e3
  set A := 1 / q ^ 3
  set B := 1 / P
  have B0 : 0 < B := by positivity
  have h3 : b * (A - B) ≤ 3 * A := (mul_le_mul_of_nonneg_left e2 (by linarith)).trans e3
  have h4 : 64 * A ≤ b * A := mul_le_mul_of_nonneg_right hb i0.le
  refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ b)]

omit hb ht in
lemma Sb_bd (hb : 64 ≤ b) (v : Z4) : 4 * b * ps b v ^ 3 ≤ Sb b v ∧ Sb b v ≤ 12 * b * ps b v ^ 3 ∧ |Sb b v - 8 * b * ps b v ^ 3| ≤ 224 * ps b v ^ 3 := by
  have := sS_bd hb (t := fun i => (v i : ℝ) ^ 2) fun _ => sq_nonneg _
  rw [← Sb_eq hb] at this
  unfold ps
  simp only [inv_pow, ← div_eq_mul_inv]
  exact this

/-- `sS` decreases in the last variable. -/
lemma sS_anti {τ : ℝ} (hτ : 0 ≤ τ) : sS b (Function.update t 3 (t 3 + τ)) ≤ sS b t := by
  -- along `s ↦ t₃ + s`
  have r : ∀ s, 0 ≤ s → ∀ i, 0 ≤ Function.update t 3 (t 3 + s) i := fun s hs i => by
    by_cases k : i = 3
    · subst k; rw [Function.update_self]; exact add_nonneg (ht 3) hs
    · rw [Function.update_of_ne k]; exact ht i
  set q : ℝ → ℝ := fun s => ∑ i, t i + b + s with hq
  have su : ∀ s, ∑ i, Function.update t 3 (t 3 + s) i + b = q s := fun s => by simp [hq, Fin.sum_univ_four, Function.update_of_ne]; ring
  set δ : Fin 4 → ℝ := fun i => if i = 3 then 1 else 0 with hδ
  have ud : ∀ s i, Function.update t 3 (t 3 + s) i = t i + δ i * s := fun s i => by
    by_cases k : i = 3
    · subst k; rw [Function.update_self]; simp [hδ]
    · rw [Function.update_of_ne k]; simp [hδ, k]
  let F : ℝ → ℝ := fun s => 8 / q s - ∑ i, 2 * (q s + 1) / ((q s + 1) ^ 2 - 4 * (t i + δ i * s))
  have FF : ∀ s, sS b (Function.update t 3 (t 3 + s)) = F s := fun s => by
    unfold sS; rw [su]; simp only [ud, F]
  have q1 : ∀ s, 0 ≤ s → 64 ≤ q s := fun s hs => by
    have : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
    simp only [hq]; linarith
  have dd : ∀ s, 0 ≤ s → ∀ i, (q s + 1) ^ 2 / 2 ≤ (q s + 1) ^ 2 - 4 * (t i + δ i * s) := fun s hs i => by
    have := den hb (r s hs) i
    rwa [su, ud] at this
  have dq : ∀ s, HasDerivAt q 1 s := fun s => (hasDerivAt_id s).const_add _
  have dF : ∀ s, 0 ≤ s → HasDerivAt F (-8 / q s ^ 2 - ∑ i, (2 * ((q s + 1) ^ 2 - 4 * (t i + δ i * s)) - 2 * (q s + 1) * (2 * (q s + 1) - 4 * δ i)) / ((q s + 1) ^ 2 - 4 * (t i + δ i * s)) ^ 2) s := fun s hs => by
    have q0 : q s ≠ 0 := by have := q1 s hs; linarith
    have h1 : HasDerivAt (fun s => 8 / q s) (-8 / q s ^ 2) s := by
      refine ((hasDerivAt_const s (8:ℝ)).div (dq s) q0).congr_deriv ?_; ring
    refine h1.sub (HasDerivAt.fun_sum fun i _ => ?_)
    have h2 : HasDerivAt (fun s => 2 * (q s + 1)) 2 s := (((dq s).add_const 1).const_mul 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => (q s + 1) ^ 2 - 4 * (t i + δ i * s)) (2 * (q s + 1) - 4 * δ i) s := by
      refine ((((dq s).add_const 1).fun_pow 2).sub ((((hasDerivAt_id s).const_mul (δ i)).const_add (t i)).const_mul 4)).congr_deriv ?_
      push_cast; ring
    have n : (q s + 1) ^ 2 - 4 * (t i + δ i * s) ≠ 0 := by have := dd s hs i; have := q1 s hs; nlinarith
    exact (h2.div h3 n).congr_deriv (by ring)
  have neg : ∀ s, 0 ≤ s → -8 / q s ^ 2 - ∑ i, (2 * ((q s + 1) ^ 2 - 4 * (t i + δ i * s)) - 2 * (q s + 1) * (2 * (q s + 1) - 4 * δ i)) / ((q s + 1) ^ 2 - 4 * (t i + δ i * s)) ^ 2 ≤ 0 := fun s hs => by
    have Q1 := q1 s hs
    set T : Fin 4 → ℝ := fun i => t i + δ i * s with hT
    have T0 : ∀ i, 0 ≤ T i := fun i => by have := r s hs i; rwa [ud] at this
    have Ts : ∑ i, T i + b = q s := by rw [← su s]; simp only [ud, hT]
    have D := dd s hs
    set Q := q s + 1 with hQ
    have Q0 : 65 ≤ Q := by linarith
    have Tle : ∀ i, T i ≤ Q := fun i => by have := Finset.single_le_sum (fun i _ => T0 i) (Finset.mem_univ i); linarith
    -- each term
    have m : ∀ i, -(2 / Q ^ 2 + 24 * T i / Q ^ 4 + 192 * T i ^ 2 / Q ^ 6) + 8 * δ i / Q ^ 3 ≤ (2 * (Q ^ 2 - 4 * T i) - 2 * Q * (2 * Q - 4 * δ i)) / (Q ^ 2 - 4 * T i) ^ 2 := fun i => by
      have d := D i
      have t0 := T0 i
      have t1 := Tle i
      have δ0 : 0 ≤ δ i := by simp only [hδ]; split_ifs <;> norm_num
      have Qp : 0 < Q := by linarith
      have p : 0 < Q ^ 2 - 4 * T i := by have := pow_pos Qp 2; change Q ^ 2 / 2 ≤ Q ^ 2 - 4 * T i at d; linarith
      have e : (2 * (Q ^ 2 - 4 * T i) - 2 * Q * (2 * Q - 4 * δ i)) / (Q ^ 2 - 4 * T i) ^ 2 = -(2 * (Q ^ 2 + 4 * T i) / (Q ^ 2 - 4 * T i) ^ 2) + 8 * δ i * (Q / (Q ^ 2 - 4 * T i) ^ 2) := by field_simp; ring
      rw [e]
      have a1 : 2 * (Q ^ 2 + 4 * T i) / (Q ^ 2 - 4 * T i) ^ 2 ≤ 2 / Q ^ 2 + 24 * T i / Q ^ 4 + 192 * T i ^ 2 / Q ^ 6 := by
        set x := 4 * T i / Q ^ 2 with hx
        have x0 : 0 ≤ x := by positivity
        have x1 : x ≤ 1 / 16 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have e1 : 2 * (Q ^ 2 + 4 * T i) / (Q ^ 2 - 4 * T i) ^ 2 = 2 / Q ^ 2 * ((1 + x) / (1 - x) ^ 2) := by
          have : 1 - x ≠ 0 := by linarith
          have h : Q ^ 2 - 4 * T i = Q ^ 2 * (1 - x) := by rw [hx]; field_simp
          have h' : Q ^ 2 + 4 * T i = Q ^ 2 * (1 + x) := by rw [hx]; field_simp
          rw [h, h']; field_simp
        have e2 : 2 / Q ^ 2 + 24 * T i / Q ^ 4 + 192 * T i ^ 2 / Q ^ 6 = 2 / Q ^ 2 * (1 + 3 * x + 6 * x ^ 2) := by rw [hx]; field_simp; ring
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by have : 0 < 1 - x := by linarith
                            positivity)]
        nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 / 16 - x), pow_nonneg x0 3, pow_nonneg x0 4, sq_nonneg x]
      have a2 : 1 / Q ^ 3 ≤ Q / (Q ^ 2 - 4 * T i) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (Q ^ 2 - 4 * T i) ^ 2 ≤ (Q ^ 2) ^ 2 := pow_le_pow_left₀ p.le (by linarith) 2
        nlinarith
      have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 8 * δ i)
      have : 8 * δ i / Q ^ 3 = 8 * δ i * (1 / Q ^ 3) := by ring
      linarith
    have M := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => m i
    have L : ∑ i, (-(2 / Q ^ 2 + 24 * T i / Q ^ 4 + 192 * T i ^ 2 / Q ^ 6) + 8 * δ i / Q ^ 3) = -(8 / Q ^ 2 + 24 * (∑ i, T i) / Q ^ 4 + 192 * (∑ i, T i ^ 2) / Q ^ 6) + 8 / Q ^ 3 := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; simp only [hδ]; norm_num; ring
    rw [L] at M
    have s2 : ∑ i, T i ^ 2 ≤ Q ^ 2 := by
      have h : ∑ i, T i ^ 2 ≤ ∑ i, T i * Q := Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (Tle i) (T0 i)
      rw [← Finset.sum_mul] at h
      nlinarith
    have s1 : ∑ i, T i = Q - 1 - b := by linarith
    have qe : q s = Q - 1 := by rw [hQ]; ring
    have Qp : 0 < Q := by linarith
    have c1 : 192 * (∑ i, T i ^ 2) / Q ^ 6 ≤ 192 / Q ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ 192 * Q ^ 2 * Q ^ 4 := by gcongr
        _ = _ := by ring
    have c2 : 24 * (∑ i, T i) / Q ^ 4 ≤ 24 / Q ^ 3 - 192 / Q ^ 4 := by
      rw [s1]
      have : 24 / Q ^ 3 - 192 / Q ^ 4 = 24 * (Q - 8) / Q ^ 4 := by field_simp; ring
      rw [this]; gcongr <;> linarith
    have c3 : 8 / Q ^ 2 + 16 / Q ^ 3 ≤ 8 / (Q - 1) ^ 2 := by
      have : 0 < Q - 1 := by linarith
      have e : 8 / Q ^ 2 + 16 / Q ^ 3 = 8 * (Q + 2) / Q ^ 3 := by field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have c4 : 24 / Q ^ 3 = 16 / Q ^ 3 + 8 / Q ^ 3 := by ring
    have c5 : -8 / q s ^ 2 = -(8 / (Q - 1) ^ 2) := by rw [qe]; ring
    rw [c5]
    linarith
  have A : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (dF s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs; exact (dF s hs.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs; rw [(dF s hs.le).deriv]; exact neg s hs.le
  have := A (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hτ) hτ
  rw [← FF, ← FF, add_zero, Function.update_eq_self] at this
  exact this

omit hb ht in
/-- Two points that differ in the last coordinate only. -/
lemma Sb_anti (hb : 64 ≤ b) {v w : Z4} (h : ∀ i, i ≠ 3 → v i = w i) (h3 : (v 3 : ℝ) ^ 2 ≤ (w 3 : ℝ) ^ 2) : Sb b w ≤ Sb b v := by
  rw [Sb_eq hb, Sb_eq hb]
  have := sS_anti hb (t := fun i => (v i : ℝ) ^ 2) (fun _ => sq_nonneg _) (sub_nonneg.2 h3)
  convert this using 2
  ext i
  by_cases k : i = 3
  · subst k; rw [Function.update_self]; ring
  · rw [Function.update_of_ne k, h i k]

end DSTriviality.Weak4
