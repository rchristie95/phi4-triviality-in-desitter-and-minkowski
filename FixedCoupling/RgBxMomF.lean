import FixedCoupling.RgBxMom

/-!
# F5 of `final.md`: the far part of the weights

`bx_mom_far`: replacing all weights `h_i` by `h'_i`, `|h_i - h'_i| ≤ G`, changes a mixed moment by at most a constant times `S^{(m-1)/2} ε^{1/2}`, `ε = ⟨(G, φ)²⟩`.
-/

open MeasureTheory Filter Topology Real

namespace Rg

open DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}

section
variable (hl : ∀ i, 0 < lam i)
include hl

/-- One factor is small. -/
lemma bx_far_one {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) {H G : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) (G0 : ∀ x, 0 ≤ G x) {S ε : ℝ} (S1 : 0 < S)
    (hS : avg lam b K (fun φ => lin H φ ^ 2) ≤ S) (hε : avg lam b K (fun φ => lin G φ ^ 2) ≤ ε) {α : Type*} (s : Finset α) (g : ι → ℝ) (hg : ∀ x, |g x| ≤ G x) (k : α → ι → ℝ)
    (hk : ∀ i ∈ s, ∀ x, |k i x| ≤ H x) :
    |avg lam b K fun φ => lin g φ * ∏ i ∈ s, lin (k i) φ| ≤ 2 * (2 * s.card).factorial * √S ^ s.card * √ε := by
  set n := s.card with hn
  have tg := tame_ln (ι := ι) g
  have tQ := bx_tame_prod (ι := ι) s k
  have tQ2 : Tame fun φ : ι → ℝ => (∏ i ∈ s, lin (k i) φ) ^ 2 := tame_npow hl tQ 2
  have tH : Tame fun φ : ι → ℝ => lin H φ ^ (2 * n) := tame_npow hl (tame_ln H) _
  have cs := avg_cs (b := b) hl K tg tQ
  -- the small factor
  have a : avg lam b K (fun φ => lin g φ ^ 2) ≤ ε := by
    refine le_trans ?_ hε
    have P := (pos_pm hg 2).2
    have t1 : Tame fun φ : ι → ℝ => lin G φ ^ 2 := tame_npow hl (tame_ln G) 2
    have t2 : Tame fun φ : ι → ℝ => lin g φ ^ 2 := tame_npow hl tg 2
    have := griffiths (b := b) hl hK P (by simpa only [sub_eq_add_neg, neg_one_mul] using t1.add ((Tame.const (-1)).mul t2))
    rw [avg_sub' hl _ t1 t2] at this
    linarith
  -- the other factors
  have c : avg lam b K (fun φ => (∏ i ∈ s, lin (k i) φ) ^ 2) ≤ 4 * (2 * n).factorial * S ^ n := by
    refine le_trans ?_ (bx_mom_even (b := b) hl hK sK H0 S1 hS n)
    obtain ⟨p1, p2⟩ := bx_pos_prod H0 s k hk
    have P : Pos fun φ : ι → ℝ => lin H φ ^ (2 * n) - (∏ i ∈ s, lin (k i) φ) ^ 2 := by
      convert p1.mul p2 using 2; rw [← hn]; ring
    have := griffiths (b := b) hl hK P (by simpa only [sub_eq_add_neg, neg_one_mul] using tH.add ((Tame.const (-1)).mul tQ2))
    rw [avg_sub' hl _ tH tQ2] at this
    linarith
  have ε0 : 0 ≤ ε := (avg_nonneg' (b := b) hl K fun φ => sq_nonneg _).trans hε
  have f1 : (1 : ℝ) ≤ (2 * n).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine cs.trans ((mul_le_mul a c (avg_nonneg' hl K fun φ => sq_nonneg _) ε0).trans ?_)
  have e1 : √ε ^ 2 = ε := sq_sqrt ε0
  have e2 : (√S ^ n) ^ 2 = S ^ n := by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt S1.le]
  have e : (2 * ((2 * n).factorial : ℝ) * √S ^ n * √ε) ^ 2 = 4 * ((2 * n).factorial : ℝ) ^ 2 * S ^ n * ε := by
    rw [← e1, ← e2]; rw [e1]; ring_nf; rw [e1]
  rw [e]
  have p : 0 ≤ S ^ n * ε * (2 * n).factorial := by positivity
  nlinarith [mul_nonneg p (sub_nonneg.2 f1)]

/-- The far part of the weights, by Schwarz' inequality; no Gaussian inequality for `n`-point functions is needed. -/
theorem bx_mom_far {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) {H G : ι → ℝ} (H0 : ∀ x, 0 ≤ H x) (G0 : ∀ x, 0 ≤ G x) {S ε : ℝ} (S1 : 0 < S)
    (hS : avg lam b K (fun φ => lin H φ ^ 2) ≤ S) (hε : avg lam b K (fun φ => lin G φ ^ 2) ≤ ε) {m : ℕ} (h h' : Fin m → ι → ℝ) (hh : ∀ i x, |h i x| ≤ H x) (hh' : ∀ i x, |h' i x| ≤ H x)
    (hG : ∀ i x, |h i x - h' i x| ≤ G x) :
    |avg lam b K (fun φ => ∏ i, lin (h i) φ) - avg lam b K fun φ => ∏ i, lin (h' i) φ| ≤ (2 * m).factorial * 8 ^ m * √S ^ (m - 1) * √ε := by
  set k : Fin m → Fin m → ι → ℝ := fun i j => if j < i then h' j else h j with hk
  have tele : ∀ φ : ι → ℝ, (∏ i, lin (h i) φ) - ∏ i, lin (h' i) φ = ∑ i, lin (h i - h' i) φ * ∏ j ∈ Finset.univ.erase i, lin (k i j) φ := fun φ => by
    have t := Finset.prod_sub_ordered Finset.univ (fun i => lin (h i) φ) fun i => lin (h i) φ - lin (h' i) φ
    simp only [sub_sub_cancel] at t
    rw [t, sub_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : lin (h i - h' i) φ = lin (h i) φ - lin (h' i) φ := by
      unfold lin; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.sub_apply]; ring
    rw [e, mul_assoc]
    congr 1
    have u : Finset.univ.erase i = (Finset.univ.filter fun j => j < i) ∪ Finset.univ.filter fun j => i < j := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]; exact lt_or_lt_iff_ne.symm
    rw [u, Finset.prod_union (Finset.disjoint_filter.2 fun j _ a c => lt_asymm a c)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [hk]; simp only [(Finset.mem_filter.1 hj).2, if_true]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [hk]; simp only [not_lt.2 (Finset.mem_filter.1 hj).2.le, if_false]
  have tt : ∀ i, Tame fun φ : ι → ℝ => lin (h i - h' i) φ * ∏ j ∈ Finset.univ.erase i, lin (k i j) φ := fun i => (tame_ln _).mul (bx_tame_prod _ _)
  rw [← avg_sub' hl _ (bx_tame_prod _ _) (bx_tame_prod _ _)]
  simp only [tele]
  rw [avg_sum hl _ _ _ tt]
  have one : ∀ i : Fin m, |avg lam b K fun φ => lin (h i - h' i) φ * ∏ j ∈ Finset.univ.erase i, lin (k i j) φ| ≤ 2 * (2 * (m - 1)).factorial * √S ^ (m - 1) * √ε := fun i => by
    have := bx_far_one (b := b) hl hK sK H0 G0 S1 hS hε (Finset.univ.erase i) (h i - h' i) (fun x => hG i x) (k i) fun j _ x => by
      rw [hk]; dsimp only; split_ifs
      · exact hh' j x
      · exact hh j x
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => one i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  have f : ((m + 1 : ℕ) : ℝ) * (2 * (2 * (m + 1 - 1)).factorial) ≤ (2 * (m + 1)).factorial * 8 ^ (m + 1) := by
    have a : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have c : (m + 1) * (2 * (2 * m).factorial) ≤ (2 * (m + 1)).factorial * 1 := by
      rw [a]; nlinarith [Nat.zero_le (m * (m + 1) * (2 * m).factorial)]
    have c' : (m + 1) * (2 * (2 * (m + 1 - 1)).factorial) ≤ (2 * (m + 1)).factorial * 8 ^ (m + 1) := by
      rw [Nat.add_sub_cancel]
      exact c.trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num)))
    exact_mod_cast c'
  have p : 0 ≤ √S ^ (m + 1 - 1) * √ε := by positivity
  have := mul_le_mul_of_nonneg_right f p
  calc _ = ((m + 1 : ℕ) : ℝ) * (2 * (2 * (m + 1 - 1)).factorial) * (√S ^ (m + 1 - 1) * √ε) := by ring
    _ ≤ _ := this
    _ = _ := by ring

end
end Rg
