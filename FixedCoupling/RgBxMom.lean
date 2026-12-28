import DSTriviality.RegionStep
import DSTriviality.WeakGauss

/-!
# F5 of `final.md`: how all moments change when couplings are added

`bx_mom_even` : `⟨(H, φ)^(2k)⟩ ≤ 4 (2k)! S^k`.
`bx_mom_grow` : the change of a mixed moment of order `m` is at most `4 m! S^{m/2} δ`.
`bx_mom_far` : the far part of the weights.
-/

open MeasureTheory Filter Topology Real

namespace Rg

open DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- `(H, φ)^n ± ∏ (h_i, φ)` have non-negative coefficients if `|h_i| ≤ H`. -/
lemma bx_pos_prod {α : Type*} {H : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) (s : Finset α) (h : α → ι → ℝ) (hh : ∀ i ∈ s, ∀ x, |h i x| ≤ H x) :
    Pos (fun φ => lin H φ ^ s.card + ∏ i ∈ s, lin (h i) φ) ∧ Pos (fun φ => lin H φ ^ s.card - ∏ i ∈ s, lin (h i) φ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty]
    exact ⟨.const (by norm_num), .const (by norm_num)⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => hh i (Finset.mem_insert_of_mem hi)
    obtain ⟨p1, p2⟩ := pos_pm (hh a (Finset.mem_insert_self a s)) 1
    simp only [pow_one] at p1 p2
    simp only [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have c : (0 : ℝ) ≤ 1 / 2 := by norm_num
    constructor
    · convert (Pos.const c).mul ((i1.mul p1).add (i2.mul p2)) using 2; ring
    · convert (Pos.const c).mul ((i1.mul p2).add (i2.mul p1)) using 2; ring

lemma bx_tame_prod {α : Type*} (s : Finset α) (h : α → ι → ℝ) : Tame fun φ => ∏ i ∈ s, lin (h i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const (ι := ι) 1
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (tame_ln _).mul ih

section
variable (hl : ∀ i, 0 < lam i)
include hl

/-- The change of `(H, φ)^m / m!` is at most the change of `exp (H, φ)`. -/
lemma bx_term_mono {J J' : Matrix ι ι ℝ} (h0 : EntryNonneg J') (hJ : ∀ x y, J' x y ≤ J x y) {H : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) (m : ℕ) :
    (avg lam b J (fun φ => lin H φ ^ m) - avg lam b J' fun φ => lin H φ ^ m) / m.factorial ≤ avg lam b J (fun φ => exp (lin H φ)) - avg lam b J' fun φ => exp (lin H φ) := by
  have tm : Tame fun φ : ι → ℝ => lin H φ ^ m := tame_npow hl (tame_ln H) m
  have s := series_mono (b := b) hl h0 hJ (h := H) (k := H) (fun x => (abs_of_nonneg (H0 x)).le) (c := fun n => if n = m then -1 else 0)
    (fun n => by split_ifs <;> simp) (f := fun x => (-1 / (m.factorial : ℝ)) * x ^ m) (fun x => by
      have := hasSum_ite_eq m (-(x ^ m / (m.factorial : ℝ)))
      convert this using 1
      · ext n
        split_ifs with h
        · subst h; ring
        · ring
      · ring) ((Tame.const _).mul tm)
  rw [avg_smul', avg_smul'] at s
  have e : (avg lam b J (fun φ => lin H φ ^ m) - avg lam b J' fun φ => lin H φ ^ m) / m.factorial
      = -(-1 / (m.factorial : ℝ) * avg lam b J (fun φ => lin H φ ^ m)) + (-1 / (m.factorial : ℝ) * avg lam b J' fun φ => lin H φ ^ m) := by ring
  rw [e]; linarith

/-- Newman's bound. -/
lemma bx_newman {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) {H : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) :
    avg lam b K (fun φ => exp (lin H φ)) ≤ exp (avg lam b K (fun φ => lin H φ ^ 2) / 2) := by
  have h := (Weak4.newman0 (b := b) hl hK sK H0).2
  have p : 0 < avg lam b K (fun φ => exp (lin H φ)) := by
    have := Zs_pos (b := b) (K := K) (h := H) hl 1
    refine div_pos ?_ (part_pos hl K)
    exact ZH_pos (b := b) (K := K) hl H
  exact (Real.log_le_iff_le_exp p).1 h

lemma bx_avg_smul_sq (K : Matrix ι ι ℝ) (T : ℝ) (H : ι → ℝ) (n : ℕ) : avg lam b K (fun φ => lin (T • H) φ ^ n) = T ^ n * avg lam b K fun φ => lin H φ ^ n := by
  rw [← avg_smul']; congr 1; ext φ; rw [Src.lin_smul, mul_pow]

lemma bx_BB_smul (K B : Matrix ι ι ℝ) (T : ℝ) (H : ι → ℝ) : BB lam b K B (T • H) = T ^ 2 * BB lam b K B H := by
  have m : ∀ z, mf lam b K (T • H) z = T * mf lam b K H z := fun z => by
    unfold mf; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  unfold BB
  simp only [m, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `|⟨∏ (h_i, φ)⟩ - ⟨∏ (h_i, φ)⟩'|` is at most the change of `⟨(H, φ)^m⟩`. -/
lemma bx_prod_mono {J J' : Matrix ι ι ℝ} (h0 : EntryNonneg J') (hJ : ∀ x y, J' x y ≤ J x y) {H : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) {α : Type*} (s : Finset α) (h : α → ι → ℝ)
    (hh : ∀ i ∈ s, ∀ x, |h i x| ≤ H x) :
    |avg lam b J (fun φ => ∏ i ∈ s, lin (h i) φ) - avg lam b J' fun φ => ∏ i ∈ s, lin (h i) φ| ≤ avg lam b J (fun φ => lin H φ ^ s.card) - avg lam b J' fun φ => lin H φ ^ s.card := by
  obtain ⟨p1, p2⟩ := bx_pos_prod H0 s h hh
  have t1 := tame_npow hl (tame_ln H) s.card
  have t2 := bx_tame_prod s h
  have t2' : Tame fun φ => lin H φ ^ s.card - ∏ i ∈ s, lin (h i) φ := by simpa only [sub_eq_add_neg, neg_one_mul] using t1.add ((Tame.const (-1)).mul t2)
  have a := gks_mono (b := b) hl h0 hJ p1 (t1.add t2)
  have c := gks_mono (b := b) hl h0 hJ p2 t2'
  rw [avg_add' hl _ t1 t2, avg_add' hl _ t1 t2] at a
  rw [avg_sub' hl _ t1 t2, avg_sub' hl _ t1 t2] at c
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- From `exp_grow`, `gks_mono` (term by term) and Newman's bound.  `|h_i| ≤ H`, `S` bounds the second moment of `(H, φ)` in the larger system. -/
theorem bx_mom_grow {K B : Matrix ι ι ℝ} (hK : EntryNonneg K) (hB : EntryNonneg B) (sK : K.IsSymm) (sB : B.IsSymm) {H : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) {S δ : ℝ} (S1 : 0 < S)
    (hS : avg lam b (K + B) (fun φ => lin H φ ^ 2) ≤ S) (hδ : BB lam b (K + B) B H ≤ δ * S) (δ1 : δ ≤ 1) {m : ℕ} (h : Fin m → ι → ℝ) (hh : ∀ i x, |h i x| ≤ H x) :
    |avg lam b (K + B) (fun φ => ∏ i, lin (h i) φ) - avg lam b K fun φ => ∏ i, lin (h i) φ| ≤ 4 * m.factorial * √S ^ m * δ := by
  have hKB : EntryNonneg (K + B) := fun x y => add_nonneg (hK x y) (hB x y)
  have le : ∀ x y, K x y ≤ (K + B) x y := fun x y => le_add_of_nonneg_right (hB x y)
  have r0 : 0 < √S := sqrt_pos.2 S1
  have r2 : √S ^ 2 = S := sq_sqrt S1.le
  have δ0 : 0 ≤ δ := by
    have : 0 ≤ BB lam b (K + B) B H := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => mul_nonneg (hB z z') (mul_nonneg (mf_nn hl hKB H0 z) (mf_nn hl hKB H0 z'))
    exact nonneg_of_mul_nonneg_left (this.trans hδ) S1
  set T := (√S)⁻¹ with hT
  have T0 : 0 < T := inv_pos.2 r0
  have T2 : T ^ 2 * S = 1 := by rw [hT, inv_pow, r2, inv_mul_cancel₀ S1.ne']
  have TH : ∀ x, 0 ≤ (T • H) x := fun x => mul_nonneg T0.le (H0 x)
  -- the exponential moments
  have g := exp_grow (b := b) hl hK hB TH
  rw [bx_BB_smul hl] at g
  have bd : T ^ 2 * BB lam b (K + B) B H ≤ δ := by
    calc _ ≤ T ^ 2 * (δ * S) := mul_le_mul_of_nonneg_left hδ (sq_nonneg T)
      _ = δ * (T ^ 2 * S) := by ring
      _ = δ := by rw [T2, mul_one]
  have ts := tame_npow hl (tame_ln H) 2
  have n := bx_newman (b := b) hl hK sK TH
  rw [bx_avg_smul_sq hl] at n
  have n1 : T ^ 2 * avg lam b K (fun φ => lin H φ ^ 2) ≤ 1 := by
    have := (gks_mono (b := b) hl hK le ((pos_lin' H0).pow 2) ts).trans hS
    calc _ ≤ T ^ 2 * S := mul_le_mul_of_nonneg_left this (sq_nonneg T)
      _ = 1 := T2
  set E := avg lam b K (fun φ => exp (lin (T • H) φ)) with hE
  have E0 : 0 ≤ E := avg_nonneg' hl K fun φ => (exp_pos _).le
  have E1 : E ≤ exp (1 / 2) := n.trans (exp_le_exp.2 (by linarith))
  have e1 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have e2 : exp (1 / 2 * δ) - 1 ≤ δ := by
    have h1 := Real.add_one_le_exp (-(1 / 2 * δ))
    have h2 : exp (1 / 2 * δ) ≤ 2 := (exp_le_exp.2 (by linarith)).trans e1
    have h3 : exp (1 / 2 * δ) * exp (-(1 / 2 * δ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos (1 / 2 * δ)]
  have d : avg lam b (K + B) (fun φ => exp (lin (T • H) φ)) - E ≤ 2 * δ := by
    have : exp (1 / 2 * (T ^ 2 * BB lam b (K + B) B H)) ≤ exp (1 / 2 * δ) := exp_le_exp.2 (by linarith)
    have := g.trans (mul_le_mul_of_nonneg_right this E0)
    nlinarith [mul_le_mul_of_nonneg_right e2 E0]
  -- the power `m`
  have t := (bx_term_mono (b := b) hl hK le TH m).trans d
  rw [bx_avg_smul_sq hl, bx_avg_smul_sq hl, div_le_iff₀ (by positivity), ← mul_sub] at t
  have p := bx_prod_mono (b := b) hl hK le H0 Finset.univ h fun i _ => hh i
  rw [Finset.card_univ, Fintype.card_fin] at p
  refine p.trans ?_
  have e : √S ^ m * T ^ m = 1 := by rw [← mul_pow, hT, mul_inv_cancel₀ r0.ne', one_pow]
  have := mul_le_mul_of_nonneg_left t (pow_pos r0 m).le
  rw [← mul_assoc, e, one_mul] at this
  refine this.trans ?_
  have : 0 ≤ √S ^ m * δ * m.factorial := by positivity
  linarith

/-- All even moments, from Newman's bound. -/
theorem bx_mom_even {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) {H : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) {S : ℝ} (S1 : 0 < S)
    (hS : avg lam b K (fun φ => lin H φ ^ 2) ≤ S) (k : ℕ) : avg lam b K (fun φ => lin H φ ^ (2 * k)) ≤ 4 * (2 * k).factorial * S ^ k := by
  have r0 : 0 < √S := sqrt_pos.2 S1
  have r2 : √S ^ 2 = S := sq_sqrt S1.le
  set T := (√S)⁻¹ with hT
  have T0 : 0 < T := inv_pos.2 r0
  have T2 : T ^ 2 * S = 1 := by rw [hT, inv_pow, r2, inv_mul_cancel₀ S1.ne']
  have TH : ∀ x, 0 ≤ (T • H) x := fun x => mul_nonneg T0.le (H0 x)
  have n := bx_newman (b := b) hl hK sK TH
  rw [bx_avg_smul_sq hl] at n
  have n1 : T ^ 2 * avg lam b K (fun φ => lin H φ ^ 2) ≤ 1 := by
    calc _ ≤ T ^ 2 * S := mul_le_mul_of_nonneg_left hS (sq_nonneg T)
      _ = 1 := T2
  have e1 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have E1 : avg lam b K (fun φ => exp (lin (T • H) φ)) ≤ 2 := (n.trans (exp_le_exp.2 (by linarith))).trans e1
  have tp : Tame fun φ => exp (lin (T • H) φ) := by simpa using tame_exps (T • H) 1
  have tm : Tame fun φ => exp (-lin (T • H) φ) := by simpa using tame_exps (T • H) (-1)
  have o : avg lam b K (fun φ => exp (lin (T • H) φ) - exp (-lin (T • H) φ)) = 0 := avg_odd lam b K fun φ => by
    have : lin (T • H) (-φ) = -lin (T • H) φ := by simp [lin]
    rw [this, neg_neg]; ring
  rw [avg_sub' hl _ tp tm] at o
  have u : avg lam b K (fun φ => lin (T • H) φ ^ (2 * k)) ≤ avg lam b K fun φ => ((2 * k).factorial : ℝ) * (exp (lin (T • H) φ) + exp (-lin (T • H) φ)) := by
    refine avg_mono' hl K (tame_npow hl (tame_ln _) _) ((Tame.const _).mul (tp.add tm)) fun φ => ?_
    have := Real.pow_div_factorial_le_exp _ (abs_nonneg (lin (T • H) φ)) (2 * k)
    rw [div_le_iff₀ (by positivity), pow_mul, sq_abs, ← pow_mul] at this
    refine this.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases abs_cases (lin (T • H) φ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [exp_pos (-lin (T • H) φ)]
    · linarith [exp_pos (lin (T • H) φ)]
  rw [avg_smul', avg_add' hl _ tp tm, bx_avg_smul_sq hl] at u
  have e : S ^ k * T ^ (2 * k) = 1 := by rw [pow_mul, ← mul_pow, mul_comm, T2, one_pow]
  have := mul_le_mul_of_nonneg_left u (pow_pos S1 k).le
  rw [← mul_assoc, e, one_mul] at this
  refine this.trans ?_
  have f0 : (0 : ℝ) ≤ S ^ k * (2 * k).factorial := by positivity
  nlinarith

end
end Rg
