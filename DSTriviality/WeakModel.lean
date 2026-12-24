module

public import DSTriviality.StatementWeak
public import DSTriviality.WeakField
public import DSTriviality.WeakGauss
public import DSTriviality.Bridge
public import DSTriviality.BridgeAdS

/-!
# The model of `StatementWeak.lean` as a finite `φ⁴` model
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)

namespace FlatTriviality

open Classical in
/-- The couplings. -/
noncomputable def adj (N : ℕ) : Matrix (half N) (half N) ℝ := fun x y => if nbr x y then 1 else 0

lemma adj_ap {N : ℕ} (x y : half N) : adj N x y = open Classical in if nbr x y then 1 else 0 := rfl

lemma hgt_pos (α : ℝ) {z : ℤ} (hz : 1 ≤ z) : 0 < hgt α z := by
  unfold hgt; rw [ite_eq_left hz]; exact Real.rpow_pos_of_pos (by exact_mod_cast hz) _

lemma hgt_nn (α : ℝ) (z : ℤ) : 0 ≤ hgt α z := by
  by_cases h : 1 ≤ z
  · exact (hgt_pos α h).le
  · unfold hgt; rw [ite_eq_right h]

lemma mem_hf {N : ℕ} {x : Site} : x ∈ half N ↔ (∀ i, |x i| ≤ N) ∧ 1 ≤ x 3 := by
  unfold half cube
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr (forall_congr' fun i => by rw [Finset.mem_Icc, abs_le]) Iff.rfl

lemma nbr_irr (x : Site) : ¬ nbr x x := by simp [nbr]

lemma form_eq (α : ℝ) (N : ℕ) : formK α N = Matrix.diagonal (fun x : half N => siteW α x) - adj N := by
  classical
  ext x y
  rw [Matrix.sub_apply, Matrix.diagonal_apply, adj_ap]
  unfold formK
  by_cases h : x = y
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (nbr_irr _), sub_zero]
  · rw [ite_eq_right h, ite_eq_right h]; split_ifs <;> simp

/-- The sum over the neighbours. -/
lemma nb_sum {N : ℕ} (x : half N) {g : Site → ℝ} (g0 : ∀ i, ∀ e : ℤ, |e| = 1 → 0 ≤ g (Function.update x.1 i (x.1 i + e))) :
    ∑ y, adj N x y * g y ≤ ∑ i, (g (Function.update x.1 i (x.1 i + 1)) + g (Function.update x.1 i (x.1 i + -1))) := by
  classical
  have one : ∀ v : Site, 0 ≤ g v → ∑ y : half N, (if (y : Site) = v then g y else 0) ≤ g v := fun v hv => by
    rw [Finset.sum_coe_sort (half N) fun y => if y = v then g y else 0, Finset.sum_ite_eq' (half N) v g]
    split_ifs <;> [exact le_rfl; exact hv]
  have t : ∀ y : half N, adj N x y * g y ≤ ∑ i, ((if (y : Site) = Function.update x.1 i (x.1 i + 1) then g y else 0) + if (y : Site) = Function.update x.1 i (x.1 i + -1) then g y else 0) := fun y => by
    have nn : ∀ i, 0 ≤ (if (y : Site) = Function.update x.1 i (x.1 i + 1) then g y else 0) + if (y : Site) = Function.update x.1 i (x.1 i + -1) then g y else 0 := fun i => by
      refine add_nonneg ?_ ?_ <;> split_ifs with h
      · rw [h]; exact g0 i 1 (by simp)
      · exact le_rfl
      · rw [h]; exact g0 i (-1) (by simp)
      · exact le_rfl
    unfold adj
    split_ifs with h
    · obtain ⟨j, hj, hl⟩ := (nbr_iff _ _).1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (if (y : Site) = Function.update x.1 i (x.1 i + 1) then g y else 0) + if (y : Site) = Function.update x.1 i (x.1 i + -1) then g y else 0) (fun i _ => nn i) (Finset.mem_univ j))
      have eq : ∀ e : ℤ, y.1 j = x.1 j + e → (y : Site) = Function.update x.1 j (x.1 j + e) := fun e he => by
        funext l
        by_cases k : l = j
        · subst k; rw [Function.update_self, he]
        · rw [Function.update_of_ne k, hl l k]
      rw [one_mul]
      rcases hj with hj | hj
      · have e := eq (-1) (by omega)
        have p : 0 ≤ g y := by rw [e]; exact g0 j (-1) (by simp)
        rw [ite_eq_left e]
        exact le_add_of_nonneg_left (by split_ifs <;> [exact p; exact le_rfl])
      · have e := eq 1 (by omega)
        have p : 0 ≤ g y := by rw [e]; exact g0 j 1 (by simp)
        rw [ite_eq_left e]
        exact le_add_of_nonneg_right (by split_ifs <;> [exact p; exact le_rfl])
    · rw [zero_mul]; exact Finset.sum_nonneg fun i _ => nn i
  refine (Finset.sum_le_sum fun y _ => t y).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (one _ (g0 i 1 (by simp))) (one _ (g0 i (-1) (by simp)))

/-- A positive function that the form raises gives a gap. -/
lemma gap_of {ι : Type} [Fintype ι] {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hs : J.IsSymm) {d g : ι → ℝ} (g0 : ∀ x, 0 < g x) {κ : ℝ}
    (h : ∀ x, ∑ y, J x y * g y ≤ (d x - 2 * κ) * g x) (φ : ι → ℝ) : κ * nsq φ ≤ 1 / 2 * ∑ x, d x * φ x ^ 2 - pair J φ := by
  have a : ∀ x y, J x y * φ x * φ y ≤ 1 / 2 * (J x y * g y * (φ x ^ 2 / g x)) + 1 / 2 * (J y x * g x * (φ y ^ 2 / g y)) := fun x y => by
    have p := g0 x
    have q := g0 y
    rw [hs.apply x y]
    have e : 1 / 2 * (J x y * g y * (φ x ^ 2 / g x)) + 1 / 2 * (J x y * g x * (φ y ^ 2 / g y)) - J x y * φ x * φ y = J x y * ((g y * φ x - g x * φ y) ^ 2 / (2 * g x * g y)) := by field_simp; ring
    have := mul_nonneg (hJ x y) (by positivity : 0 ≤ (g y * φ x - g x * φ y) ^ 2 / (2 * g x * g y))
    linarith
  have b : ∑ x, ∑ y, J x y * φ x * φ y ≤ ∑ x, (d x - 2 * κ) * φ x ^ 2 := by
    calc _ ≤ ∑ x, ∑ y, (1 / 2 * (J x y * g y * (φ x ^ 2 / g x)) + 1 / 2 * (J y x * g x * (φ y ^ 2 / g y))) := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => a x y
      _ = ∑ x, ∑ y, J x y * g y * (φ x ^ 2 / g x) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun x y => J y x * g x * (φ y ^ 2 / g y))]; ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
          have p := g0 x
          rw [← Finset.sum_mul]
          refine (mul_le_mul_of_nonneg_right (h x) (by positivity)).trans (le_of_eq ?_)
          field_simp
  unfold pair nsq
  have e : ∑ x, (d x - 2 * κ) * φ x ^ 2 = ∑ x, d x * φ x ^ 2 - 2 * (κ * ∑ x, φ x ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at b
  linarith

lemma adj_nn (N : ℕ) : EntryNonneg (adj N) := fun x y => by unfold adj; split_ifs <;> norm_num

lemma adj_symm (N : ℕ) : (adj N).IsSymm := by
  classical
  ext x y; rw [Matrix.transpose_apply, adj_ap, adj_ap]; exact if_congr nbr_symm rfl rfl

/-- **The free model** satisfies the hypotheses of `WeakProp.lean`. -/
theorem free_box (α : ℝ) (N : ℕ) : Free (fun x : half N => siteW α x) (adj N) (greenC α N) := by
  classical
  set B : ℝ := ((N : ℝ) + 1) ^ 2 + 1 with hB
  have B0 : 0 < B := by positivity
  let g : Site → ℝ := fun x => hgt α (x 3) * (B - (x 0 : ℝ) ^ 2)
  have gap : ∀ φ : half N → ℝ, 1 / B * nsq φ ≤ 1 / 2 * ∑ x : half N, siteW α x * φ x ^ 2 - pair (adj N) φ := by
    have abs1 : ∀ (x : half N) (e : ℤ), |e| ≤ 1 → ((x.1 0 + e : ℤ) : ℝ) ^ 2 ≤ ((N:ℝ) + 1) ^ 2 := fun x e he => by
      have := (mem_hf.1 x.2).1 0
      have : |x.1 0 + e| ≤ N + 1 := (abs_add_le _ _).trans (by omega)
      have : |((x.1 0 + e : ℤ) : ℝ)| ≤ N + 1 := by exact_mod_cast this
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine gap_of (adj_nn N) (adj_symm N) (g := fun x => g x) (fun x => mul_pos (hgt_pos α (mem_hf.1 x.2).2) (by have := abs1 x 0 (by simp); rw [add_zero] at this; linarith)) fun x => ?_
    have h3 := hgt_pos α (mem_hf.1 x.2).2
    have t0 := abs1 x 0 (by simp)
    rw [add_zero] at t0
    refine (nb_sum x (g := g) fun i e he => mul_nonneg (hgt_nn _ _) ?_).trans ?_
    · by_cases i0 : i = 0
      · subst i0; rw [Function.update_self]; have := abs1 x e he.le; linarith
      · rw [Function.update_of_ne (Ne.symm i0)]; linarith
    · rw [Fin.sum_univ_four]
      simp only [g, Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide), Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide), Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide),
        Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide), Function.update_of_ne (show (0 : Fin 4) ≠ 2 by decide), Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide)]
      set H := hgt α (x.1 3)
      set t : ℝ := (x.1 0 : ℝ) with ht
      have e : siteW α x * H = 6 * H + (hgt α (x.1 3 + 1) + hgt α (x.1 3 - 1)) := by
        unfold siteW; rw [add_mul, div_mul_cancel₀ _ h3.ne']
      have k : 2 * (1 / B) * (H * (B - t ^ 2)) ≤ 2 * H := by
        have : H * (B - t ^ 2) ≤ H * B := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg t]) h3.le
        calc _ ≤ 2 * (1 / B) * (H * B) := by gcongr
          _ = _ := by field_simp
      have e' : (siteW α x - 2 * (1 / B)) * (H * (B - t ^ 2)) = (6 * H + (hgt α (x.1 3 + 1) + hgt α (x.1 3 - 1))) * (B - t ^ 2) - 2 * (1 / B) * (H * (B - t ^ 2)) := by rw [← e]; ring
      rw [e']
      push_cast
      simp only [← sub_eq_add_neg]
      rw [← ht]
      nlinarith
  refine ⟨adj_nn N, adj_symm N, ⟨1 / B, by positivity, gap⟩, ?_⟩
  -- the inverse
  rw [← form_eq]
  refine Matrix.nonsing_inv_mul _ ?_
  rw [isUnit_iff_ne_zero]
  intro hd
  obtain ⟨φ, φ0, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have q : ∑ x : half N, φ x * (formK α N).mulVec φ x = 0 := by rw [h]; simp
  have r : ∑ x : half N, φ x * (formK α N).mulVec φ x = ∑ x : half N, siteW α x * φ x ^ 2 - 2 * pair (adj N) φ := by
    rw [form_eq, Matrix.sub_mulVec]
    unfold pair
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun y _ => by ring
  have g1 := gap φ
  have z : nsq φ ≤ 0 := by
    have : 1 / B * nsq φ ≤ 0 := by linarith
    by_contra k
    have := mul_pos (by positivity : 0 < 1 / B) (not_le.1 k)
    linarith
  refine φ0 (funext fun x => ?_)
  have := (sq_le_nsq φ x).trans z
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

lemma weak_weight (α : ℝ) (N : ℕ) (l : ℝ) (φ : half N → ℝ) : weakW α N l φ = weight (fun _ => 4 * l) (fun x : half N => siteW α x - 12 * l * greenC α N x x) (adj N) φ := by
  unfold weakW weight
  congr 1
  have e : ∑ x : half N, ∑ y : half N, formK α N x y * φ x * φ y = ∑ x : half N, siteW α x * φ x ^ 2 - ∑ x, ∑ y, adj N x y * φ x * φ y := by
    rw [form_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  unfold site pair
  rw [e]
  have s : ∑ x : half N, (4 * l / 4 * φ x ^ 4 + (siteW α x - 12 * l * greenC α N x x) / 2 * φ x ^ 2) = ∑ x : half N, (l * φ x ^ 4 - 6 * l * greenC α N x x * φ x ^ 2) + 1 / 2 * ∑ x : half N, siteW α x * φ x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [s]; ring

end FlatTriviality
