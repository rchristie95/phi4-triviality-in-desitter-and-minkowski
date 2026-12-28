import FixedCoupling.RgLsB1
/-!
Package S4b (second half), part 2: box averages `lsB_b l μ` over `[0,l)` in the direction `μ`, `lsB_A l p = ∏_μ b_μ^p`: they smooth (`lsB_A_Sm`)
and `1 - A = ∑_μ D_μ R_μ` with `‖R_μ‖ ≤ 4 p l` (`lsB_A_V`).
-/
open Finset
namespace Rg
variable {M : ℕ} [NeZero M]

/-- The box average in one direction. -/
noncomputable def lsB_b (l : ℕ) (μ : Fin 4) : cov_Alg (norm_Site 4 M) := (l : ℝ)⁻¹ • ∑ t ∈ range l, cov_s (Pi.single μ (t : ZMod M))

lemma lsB_len_single (μ : Fin 4) (t : ℕ) : cov_len (Pi.single μ (t : ZMod M) : norm_Site 4 M) ≤ t := by
  induction t with
  | zero => simp [cov_len]
  | succ t ih =>
    have : (Pi.single μ ((t + 1 : ℕ) : ZMod M) : norm_Site 4 M) = Pi.single μ (t : ZMod M) + cov_unit M μ := by
      rw [cov_unit, ← Pi.single_add]; push_cast; rfl
    rw [this]
    have := cov_len_ok.add (Pi.single μ (t : ZMod M) : norm_Site 4 M) (cov_unit M μ)
    have : cov_len (cov_unit M μ) ≤ 1 := cov_len_ok.step μ
    omega

lemma lsB_b_Bd {l : ℕ} (hl : 1 ≤ l) (μ : Fin 4) : lsB_Bd (lsB_b (M := M) l μ) 1 := by
  have h0 : (0:ℝ) < l := by exact_mod_cast hl
  refine ((lsB_Bd_sum (range l) (N := fun _ => 1) fun t _ => lsB_Bd_s _).smul _).mono (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, abs_of_pos (by positivity), inv_mul_cancel₀ h0.ne']
lemma lsB_b_Lo (l : ℕ) (μ : Fin 4) : lsB_Lo (lsB_b (M := M) l μ) l :=
  (lsB_Lo_sum (range l) (Nat.cast_nonneg l) fun t ht => lsB_Lo_s (by exact_mod_cast (lsB_len_single μ t).trans (mem_range.1 ht).le)).smul _

lemma lsB_tel (μ : Fin 4) (n : ℕ) : lsB_d (M := M) (μ, true) * ∑ t ∈ range n, cov_s (Pi.single μ (t : ZMod M)) = cov_s (Pi.single μ (n : ZMod M)) - 1 := by
  have h : ∀ t : ℕ, lsB_d (M := M) (μ, true) * cov_s (Pi.single μ (t : ZMod M)) = cov_s (Pi.single μ ((t + 1 : ℕ) : ZMod M)) - cov_s (Pi.single μ (t : ZMod M)) := fun t => by
    rw [lsB_d, sub_mul, one_mul, cov_s_mul, ← Pi.single_add]
    congr 3; simp only [ite_true]; push_cast; ring
  rw [mul_sum, sum_congr rfl fun t _ => h t, sum_range_sub fun t : ℕ => cov_s (Pi.single μ (t : ZMod M) : norm_Site 4 M)]
  simp [cov_s_zero]

/-- A difference of an average. -/
lemma lsB_db_Bd {l : ℕ} (hl : 1 ≤ l) (e : Fin 4 × Bool) : lsB_Bd (lsB_d (M := M) e * lsB_b l e.1) (2 / l) := by
  have h0 : (0:ℝ) < l := by exact_mod_cast hl
  have h1 : lsB_Bd (lsB_d (M := M) (e.1, true) * lsB_b l e.1) (2 / l) := by
    rw [lsB_b, mul_smul_comm, lsB_tel]
    refine (((lsB_Bd_s _).sub lsB_Bd_one).smul _).mono (le_of_eq ?_)
    rw [abs_of_pos (by positivity)]; ring
  obtain ⟨μ, b⟩ := e
  cases b with
  | true => exact h1
  | false =>
    have h2 : lsB_d (M := M) (μ, false) = -(cov_s (Pi.single μ (-1)) * lsB_d (μ, true)) := by
      simp only [lsB_d, mul_sub, cov_s_mul, ← Pi.single_add, ite_true]
      simp [cov_s_zero]
    rw [h2, neg_mul, mul_assoc]
    exact (((lsB_Bd_s _).mul h1).mono (by rw [one_mul])).neg

/-- `a = 1 - ∑ D_μ R_μ`, `‖R_μ‖ ≤ N l`, all of range `N l`. -/
def lsB_V (l : ℕ) (N : ℝ) (a : cov_Alg (norm_Site 4 M)) : Prop := lsB_Bd a 1 ∧ lsB_Lo a (N * l) ∧
  ∃ R : Fin 4 → cov_Alg (norm_Site 4 M), 1 - a = ∑ μ, lsB_d (μ, true) * R μ ∧ ∀ μ, lsB_Bd (R μ) (N * l) ∧ lsB_Lo (R μ) (N * l)

lemma lsB_V_one (l : ℕ) : lsB_V l 0 (1 : cov_Alg (norm_Site 4 M)) :=
  ⟨lsB_Bd_one, lsB_Lo_one.mono (by simp), 0, by simp, fun μ => ⟨lsB_Bd_zero.mono (by simp), lsB_Lo_zero (by simp)⟩⟩
lemma lsB_V.mul {l : ℕ} {N N' : ℝ} (hN : 0 ≤ N) (hN' : 0 ≤ N') {a b : cov_Alg (norm_Site 4 M)} (h : lsB_V l N a) (h' : lsB_V l N' b) : lsB_V l (N + N') (a * b) := by
  obtain ⟨h1, h2, R, h3, h4⟩ := h
  obtain ⟨h1', h2', R', h3', h4'⟩ := h'
  have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have x1 : N * l ≤ (N + N') * l := by nlinarith
  refine ⟨(h1.mul h1').mono (by norm_num), (h2.mul h2').mono (by rw [add_mul]), fun μ => R μ + a * R' μ, ?_, fun μ => ⟨?_, ?_⟩⟩
  · have : 1 - a * b = (1 - a) + a * (1 - b) := by ring
    rw [this, h3, h3', mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun μ _ => by ring
  · exact ((h4 μ).1.add (h1.mul (h4' μ).1)).mono (by rw [add_mul, one_mul])
  · exact ((h4 μ).2.mono x1).add ((h2.mul (h4' μ).2).mono (by rw [add_mul]))
lemma lsB_V.pow {l : ℕ} {N : ℝ} (hN : 0 ≤ N) {a : cov_Alg (norm_Site 4 M)} (h : lsB_V l N a) (n : ℕ) : lsB_V l (n * N) (a ^ n) := by
  induction n with
  | zero => simpa using lsB_V_one l
  | succ n ih => rw [pow_succ]; have := ih.mul (by positivity) hN h; convert this using 1; push_cast; ring
lemma lsB_V_prod {l : ℕ} {N : ℝ} (hN : 0 ≤ N) {ι : Type*} (s : Finset ι) {a : ι → cov_Alg (norm_Site 4 M)} (h : ∀ i, lsB_V l N (a i)) :
    lsB_V l (s.card * N) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsB_V_one l
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    have := (h i).mul hN (by positivity) ih; convert this using 1; push_cast; ring

lemma lsB_b_V {l : ℕ} (hl : 1 ≤ l) (μ : Fin 4) : lsB_V l 1 (lsB_b (M := M) l μ) := by
  have h0 : (0:ℝ) < l := by exact_mod_cast hl
  refine ⟨lsB_b_Bd hl μ, (lsB_b_Lo l μ).mono (by simp), fun ν => if ν = μ then -((l:ℝ)⁻¹ • ∑ n ∈ range l, ∑ t ∈ range n, cov_s (Pi.single μ (t : ZMod M))) else 0, ?_, fun ν => ?_⟩
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [mul_neg, mul_smul_comm, mul_sum, sum_congr rfl fun n _ => lsB_tel μ n, sum_sub_distrib, smul_sub, ← lsB_b, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ h0.ne', one_smul, neg_sub]
  · beta_reduce; split_ifs with h
    · refine ⟨(((lsB_Bd_sum (range l) (N := fun _ => (l:ℝ)) fun n hn => ((lsB_Bd_sum (range n) (N := fun _ => 1) fun t _ => lsB_Bd_s _).mono ?_)).smul _).neg).mono (le_of_eq ?_), ?_⟩
      · rw [sum_const, card_range, nsmul_eq_mul, mul_one]; exact_mod_cast (mem_range.1 hn).le
      · rw [sum_const, card_range, nsmul_eq_mul, abs_of_pos (by positivity)]; field_simp
      · refine ((lsB_Lo_sum _ (by positivity) fun n hn => lsB_Lo_sum _ (by positivity) fun t ht => lsB_Lo_s ?_).smul _).neg
        have h1 := lsB_len_single (M := M) μ t
        have h2 := mem_range.1 ht; have h3 := mem_range.1 hn
        rw [one_mul]; exact_mod_cast h1.trans (by omega)
    · exact ⟨lsB_Bd_zero.mono (by positivity), lsB_Lo_zero (by positivity)⟩

/-- `∏_μ b_μ^p`. -/
noncomputable def lsB_A (l p : ℕ) : cov_Alg (norm_Site 4 M) := ∏ μ, lsB_b l μ ^ p
theorem lsB_A_V {l : ℕ} (hl : 1 ≤ l) (p : ℕ) : lsB_V l (4 * p) (lsB_A (M := M) l p) := by
  have := lsB_V_prod (l := l) (N := p * 1) (by positivity) (univ : Finset (Fin 4)) fun μ => (lsB_b_V (M := M) hl μ).pow zero_le_one p
  rw [card_univ, Fintype.card_fin, mul_one] at this; exact_mod_cast this

lemma lsB_dA_Bd {l : ℕ} (hl : 1 ≤ l) : ∀ (w : List (Fin 4 × Bool)) (p : Fin 4 → ℕ), (∀ μ, w.length ≤ p μ) →
    lsB_Bd (lsB_dl (M := M) w * ∏ μ, lsB_b l μ ^ p μ) ((2 / l) ^ w.length)
  | [], p, _ => by
    have := lsB_Bd_prod (univ : Finset (Fin 4)) (N := fun μ => 1 ^ p μ) fun μ _ => (lsB_b_Bd (M := M) hl μ).pow (p μ)
    simpa [lsB_dl] using this
  | e :: w, p, h => by
    have e1 : lsB_dl (M := M) (e :: w) = lsB_d e * lsB_dl w := by simp [lsB_dl]
    have h1 : 1 ≤ p e.1 := by have := h e.1; simp only [List.length_cons] at this; omega
    have e2 : ∏ μ, lsB_b (M := M) l μ ^ p μ = lsB_b l e.1 * ∏ μ, lsB_b l μ ^ (Function.update p e.1 (p e.1 - 1)) μ := by
      rw [← mul_prod_erase _ _ (mem_univ e.1), ← mul_prod_erase univ (fun μ => lsB_b (M := M) l μ ^ (Function.update p e.1 (p e.1 - 1)) μ) (mem_univ e.1), ← mul_assoc]
      congr 1
      · simp only [Function.update_self]; rw [← pow_succ']; congr 1; omega
      · exact prod_congr rfl fun μ hμ => by rw [Function.update_of_ne (mem_erase.1 hμ).1]
    have ih := lsB_dA_Bd hl w (Function.update p e.1 (p e.1 - 1)) fun μ => by
      have := h μ; simp only [List.length_cons] at this
      by_cases hμ : μ = e.1
      · subst hμ; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hμ]; omega
    have := (lsB_db_Bd (M := M) hl e).mul ih
    rw [e1, e2, List.length_cons, pow_succ']
    convert this using 1; ring

lemma lsB_b_Sm {l : ℕ} (hl : 1 ≤ l) (hM : l ≤ M) : lsB_Sm (∏ μ, lsB_b (M := M) l μ) (((l:ℝ) ^ 4)⁻¹) := by
  classical
  have h0 : (0:ℝ) < l := by exact_mod_cast hl
  refine ⟨by positivity, fun f x => ?_⟩
  have e : ∏ μ, lsB_b (M := M) l μ = ((l:ℝ) ^ 4)⁻¹ • ∑ t ∈ Fintype.piFinset fun _ : Fin 4 => range l, cov_s (fun μ => ((t μ : ℕ) : ZMod M)) := by
    simp only [lsB_b]
    rw [prod_smul, prod_const, card_univ, Fintype.card_fin, inv_pow, prod_univ_sum]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    have h : ∀ s : Finset (Fin 4), ∏ μ ∈ s, cov_s (Pi.single μ ((t μ : ℕ) : ZMod M) : norm_Site 4 M) = cov_s (∑ μ ∈ s, Pi.single μ ((t μ : ℕ) : ZMod M)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [cov_s_zero]
      | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, cov_s_mul]
    rw [h, Finset.univ_sum_single]
  rw [e, map_smul, map_sum]
  have e2 : (((l:ℝ) ^ 4)⁻¹ • ∑ t ∈ Fintype.piFinset fun _ : Fin 4 => range l, lsB_Op (cov_s (fun μ => ((t μ : ℕ) : ZMod M)))) f x =
      ((l:ℝ) ^ 4)⁻¹ * ∑ t ∈ Fintype.piFinset fun _ : Fin 4 => range l, f (x + fun μ => ((t μ : ℕ) : ZMod M)) := by
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearMap.sum_apply, Finset.sum_apply]
    congr 1; exact sum_congr rfl fun t _ => lsB_Op_s _ _ _
  rw [e2, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_image (f := fun y => |f y|) (g := fun t : Fin 4 → ℕ => x + fun μ => ((t μ : ℕ) : ZMod M))]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  · intro t ht t' ht' h
    have ht := Fintype.mem_piFinset.1 ht; have ht' := Fintype.mem_piFinset.1 ht'
    funext μ
    have h1 : ((t μ : ℕ) : ZMod M) = ((t' μ : ℕ) : ZMod M) := congrFun (add_left_cancel h) μ
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rwa [Nat.mod_eq_of_lt ((mem_range.1 (ht μ)).trans_le hM), Nat.mod_eq_of_lt ((mem_range.1 (ht' μ)).trans_le hM)] at h1

/-- The average smooths: `P` differences of the kernel. -/
theorem lsB_A_Sm {l : ℕ} (hl : 1 ≤ l) (hM : l ≤ M) {P : ℕ} (w : List (Fin 4 × Bool)) (hw : w.length ≤ P) :
    lsB_Sm (lsB_dl (M := M) w * lsB_A l (P + 1)) ((2 / l) ^ w.length * ((l:ℝ) ^ 4)⁻¹) := by
  have := (lsB_dA_Bd (M := M) hl w (fun _ => P) fun _ => hw).mulSm (lsB_b_Sm hl hM)
  convert this using 1
  rw [lsB_A, mul_assoc, ← prod_mul_distrib]
  congr 1
theorem lsB_A_d {l : ℕ} (hl : 1 ≤ l) {P : ℕ} (w : List (Fin 4 × Bool)) (hw : w.length ≤ P) :
    lsB_Bd (lsB_dl (M := M) w * lsB_A l P) ((2 / l) ^ w.length) := lsB_dA_Bd hl w (fun _ => P) fun _ => hw
end Rg
