import RealTime.GapCritB
import DSTriviality.Theta
import DSTriviality.SlideBound

/-!
# Two-sided bounds of the block variance by the transform

With `N = Ŝ(1/L, 0, 0, 0)`:
`sg_ge`: the variance of the sum over the box is at least `c L⁴ N`; `chi_ge`, `chi_up`, `chi_grow`: the sum of `S` over the box of size `r` is at least `c N` for `r = L`, and at most
`C (r/L)² N` for `r ≥ L`; `tail_bd`: `∑ S(x) (1 + |x|/L)⁻⁵ ≤ C N`.  All constants are universal.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality

variable {S : Z4 → ℝ} (h : Fld S)
include h

/-- The transform on the small cube is at least a constant times its value at `(1/M, 0, 0, 0)`. -/
lemma Fh_box {M : ℕ} (hM : 1 ≤ M) {p : Fin 4 → ℝ} (hp : p ∈ smb M) : Fh S (ax1 (M : ℝ)⁻¹) ≤ 128 * Fh S p := by
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by linarith
  set a := Real.pi / (4 * M) with ha
  have a0 : 0 < a := by positivity
  have a4 : a ≤ Real.pi / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have k1 := Fh_eight h a0.le a4
  have k2 : Fh S ![a, a, a, a] ≤ Fh S p := Fh_anti h _ _ fun j => by
    have e : (![a, a, a, a] : Fin 4 → ℝ) j = a := by fin_cases j <;> rfl
    have pj := mem_sm1.1 (mem_smb.1 hp j)
    rw [e, ← Real.cos_abs (p j)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) pj
  have e4 : 4 * a = Real.pi * (M : ℝ)⁻¹ := by rw [ha]; field_simp
  have i1 := inv_le_one_of_one_le₀ M1
  have i0 := inv_pos.2 M0
  have k3 := Fh_ratio h (p := ax1 (M : ℝ)⁻¹) (q := ax1 (4 * a)) 0 i0 (by change (M : ℝ)⁻¹ ≤ 4 * a; rw [e4]; nlinarith) (by change 4 * a ≤ _; linarith) fun l hl => by
    fin_cases l; exacts [absurd rfl hl, rfl, rfl, rfl]
  change _ ≤ (4 * a / (M : ℝ)⁻¹) ^ 2 * _ at k3
  rw [e4, mul_div_assoc, div_self i0.ne', mul_one, ← e4] at k3
  have F := Fh_nonneg h (ax1 (4 * a))
  change Fh S (ax1 (4 * a)) ≤ _ at k1
  calc _ ≤ Real.pi ^ 2 * Fh S (ax1 (4 * a)) := k3
    _ ≤ 4 ^ 2 * Fh S (ax1 (4 * a)) := by gcongr
    _ ≤ _ := by linarith

/-- The constant of the lower bounds. -/
noncomputable def cLo : ℝ := 1 / 524288

omit h in
lemma cLo_pos : 0 < cLo := by unfold cLo; norm_num

lemma X2_ge {M : ℕ} (hM : 1 ≤ M) : cLo * ((M : ℝ) ^ 4 * Fh S (ax1 (M : ℝ)⁻¹)) ≤ X2 S M := by
  have pi0 := Real.pi_pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have v : volume (smb M) = ENNReal.ofReal ((Real.pi / (2 * M)) ^ 4) := by
    unfold smb
    rw [Real.volume_Icc_pi, prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by rw [sub_neg_eq_add]; positivity)]
    congr 2; field_simp; norm_num
  have i : (Real.pi / (2 * M)) ^ 4 * (Fh S (ax1 (M : ℝ)⁻¹) / 128) ≤ sI S M := by
    have := setIntegral_mono_on (μ := volume) (s := smb M) (f := fun _ => Fh S (ax1 (M : ℝ)⁻¹) / 128) (g := Fh S) (integrableOn_const (by rw [v]; exact ENNReal.ofReal_ne_top)) (sI_int h M) measurableSet_Icc fun p hp => by
      have := Fh_box h hM hp; linarith
    rwa [setIntegral_const, smul_eq_mul, Measure.real, v, ENNReal.toReal_ofReal (by positivity)] at this
  have k := (mul_le_mul_of_nonneg_left i (show 0 ≤ ((M : ℝ) ^ 2 / 2) ^ 4 by positivity)).trans (sI_le h hM)
  refine le_of_mul_le_mul_left (a := (2 * Real.pi) ^ 4) (le_trans (le_of_eq ?_) k) (by positivity)
  unfold cLo; field_simp; ring

theorem sg_ge {L : ℕ} (hL : 1 ≤ L) : cLo * ((L : ℝ) ^ 4 * Fh S (ax1 (L : ℝ)⁻¹)) ≤ Flat.sg S L := by
  refine (X2_ge h hL).trans ?_
  unfold X2 Flat.sg
  have sub : Hankel.cube 4 L ⊆ zb L := fun y hy => mem_zb.2 (nrm_le.2 fun i => by have := mem_Ico.1 (Fintype.mem_piFinset.1 hy i); omega)
  exact (sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => h.nonneg _).trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ => h.nonneg _)

theorem chi_ge {L : ℕ} (hL : 1 ≤ L) : cLo * Fh S (ax1 (L : ℝ)⁻¹) ≤ chiB S L := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have := (X2_ge h hL).trans (X2_chi h L)
  refine le_of_mul_le_mul_left (a := (L : ℝ) ^ 4) ?_ (by positivity)
  linarith

/-- The constant in `chi_Th`. -/
noncomputable def cUp : ℝ := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4

omit h in
lemma cUp_nonneg : 0 ≤ cUp := by
  have := Real.pi_pos
  have := integral_nonneg (μ := volume) pb_nonneg
  unfold cUp; positivity

theorem chi_up (s0 : 0 < S 0) {r M : ℕ} (hM : 1 ≤ M) (hr : 2 * r ≤ M) : chiB S r ≤ cUp * Fh S (ax1 (M : ℝ)⁻¹) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine (chi_Th h s0 hM hr).trans (mul_le_mul_of_nonneg_left ?_ cUp_nonneg)
  have c := Real.one_sub_sq_div_two_le_cos (x := (M : ℝ)⁻¹)
  have F := Fh_nonneg h (ax1 (M : ℝ)⁻¹)
  unfold Th
  calc (M : ℝ) ^ 2 * (2 * (1 - Real.cos (M : ℝ)⁻¹) * Fh S (ax1 (M : ℝ)⁻¹)) ≤ (M : ℝ) ^ 2 * (((M : ℝ)⁻¹) ^ 2 * Fh S (ax1 (M : ℝ)⁻¹)) := by gcongr; linarith
    _ = _ := by field_simp

theorem chi_grow (s0 : 0 < S 0) {r L : ℕ} (hL : 1 ≤ L) (hr : L ≤ r) : chiB S r ≤ 4 * cUp * ((r : ℝ) / L) ^ 2 * Fh S (ax1 (L : ℝ)⁻¹) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have r0 : (L : ℝ) ≤ r := by exact_mod_cast hr
  have a := chi_up h s0 (r := r) (M := 2 * r) (by omega) le_rfl
  have b := Fh_ratio h (p := ax1 ((2 * r : ℕ) : ℝ)⁻¹) (q := ax1 (L : ℝ)⁻¹) 0 (by change 0 < ((2 * r : ℕ) : ℝ)⁻¹; push_cast; have := L0.trans_le r0; positivity)
    (by change ((2 * r : ℕ) : ℝ)⁻¹ ≤ (L : ℝ)⁻¹; push_cast; exact inv_anti₀ L0 (by linarith)) (by change (L : ℝ)⁻¹ ≤ _; linarith [inv_le_one_of_one_le₀ L1, Real.pi_gt_three]) (fun l hl => by
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hl
      fin_cases l <;> rfl)
  refine a.trans ((mul_le_mul_of_nonneg_left b cUp_nonneg).trans (le_of_eq ?_))
  change cUp * (((L : ℝ)⁻¹ / ((2 * r : ℕ) : ℝ)⁻¹) ^ 2 * _) = _
  push_cast
  have := (L0.trans_le r0).ne'
  field_simp; ring

omit h in
lemma ptr_norm {a : ℝ} (a0 : 0 ≤ a) (x : Z4) : ‖ptr a x‖ = a * nrm x := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [Real.norm_eq_abs, ptr, abs_mul, abs_of_nonneg a0]
    refine mul_le_mul_of_nonneg_left ?_ a0
    have := le_nrm x i
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
  · obtain ⟨i, hi⟩ : ∃ i, nrm x ≤ (x i).natAbs := by
      by_contra hn
      push Not at hn
      have pos := hn 0
      have := nrm_le (v := x) (r := nrm x - 1) |>.2 fun i => by have := hn i; omega
      omega
    have := norm_le_pi_norm (ptr a x) i
    rw [Real.norm_eq_abs, ptr, abs_mul, abs_of_nonneg a0] at this
    refine (mul_le_mul_of_nonneg_left ?_ a0).trans this
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hi

/-- The weight. -/
noncomputable def om (t : ℝ) : ℝ := ((1 + t) ^ 5)⁻¹

omit h in
lemma om_pos {t : ℝ} (t0 : 0 ≤ t) : 0 < om t := by unfold om; positivity
omit h in
lemma om_le {t : ℝ} (t0 : 0 ≤ t) : om t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
omit h in
lemma om_anti {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) : om t ≤ om s := by unfold om; gcongr

lemma tail_sum {a : ℝ} (_ : 0 ≤ a) : Summable fun x : Z4 => S x * om ‖ptr a x‖ :=
  h.sum.of_nonneg_of_le (fun x => mul_nonneg (h.nonneg x) (om_pos (norm_nonneg _)).le) fun x => mul_le_of_le_one_right (h.nonneg x) (om_le (norm_nonneg _))

/-- **Uniform decay.** -/
theorem tail_bd (s0 : 0 < S 0) {L : ℕ} (hL : 1 ≤ L) : ∑' x : Z4, S x * om ‖ptr (L : ℝ)⁻¹ x‖ ≤ 148 * cUp * Fh S (ax1 (L : ℝ)⁻¹) := by
  classical
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have F0 := Fh_nonneg h (ax1 (L : ℝ)⁻¹)
  have U0 := cUp_nonneg
  have nr : ∀ x : Z4, ‖ptr (L : ℝ)⁻¹ x‖ = (L : ℝ)⁻¹ * nrm x := fun x => ptr_norm (inv_pos.2 L0).le x
  refine Real.tsum_le_of_sum_le (fun x => mul_nonneg (h.nonneg x) (om_pos (norm_nonneg _)).le) fun V => ?_
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ x ∈ V, nrm x ≤ 2 ^ J * L := by
    refine ⟨∑ x ∈ V, nrm x, fun x hx => ?_⟩
    have a1 : nrm x ≤ ∑ x ∈ V, nrm x := single_le_sum (f := nrm) (fun _ _ => Nat.zero_le _) hx
    exact a1.trans ((Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have pt : ∀ x ∈ V, om ‖ptr (L : ℝ)⁻¹ x‖ ≤ ∑ j ∈ range (J + 1), if x ∈ zb (2 ^ j * L) then 32 * (1 / 32 : ℝ) ^ j else 0 := fun x hx => by
    have ex : ∃ j, nrm x ≤ 2 ^ j * L := ⟨J, hJ x hx⟩
    set j := Nat.find ex with hj
    have j1 : nrm x ≤ 2 ^ j * L := Nat.find_spec ex
    have j2 : j ≤ J := Nat.find_min' ex (hJ x hx)
    refine le_trans ?_ (single_le_sum (f := fun j => if x ∈ zb (2 ^ j * L) then 32 * (1 / 32 : ℝ) ^ j else 0) (fun i _ => by positivity) (mem_range.2 (by omega : j < J + 1)))
    simp only [mem_zb, j1, ite_true]
    rcases Nat.eq_zero_or_pos j with z | z
    · rw [z, pow_zero, mul_one]; exact (om_le (norm_nonneg _)).trans (by norm_num)
    · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have k : ¬ nrm x ≤ 2 ^ i * L := Nat.find_min ex (by omega)
      have k2 : (2 : ℝ) ^ i * L ≤ nrm x := by exact_mod_cast (not_le.1 k).le
      have k3 : (2 : ℝ) ^ i ≤ 1 + ‖ptr (L : ℝ)⁻¹ x‖ := by
        rw [nr, inv_mul_eq_div]
        have := (le_div_iff₀ L0).2 k2
        linarith
      unfold om
      calc ((1 + ‖ptr (L : ℝ)⁻¹ x‖) ^ 5)⁻¹ ≤ (((2 : ℝ) ^ i) ^ 5)⁻¹ := by gcongr
        _ = _ := by rw [hi, pow_succ (1 / 32 : ℝ), ← pow_mul, mul_comm i 5, pow_mul, one_div, inv_pow]; ring
  calc ∑ x ∈ V, S x * om ‖ptr (L : ℝ)⁻¹ x‖ ≤ ∑ x ∈ V, S x * ∑ j ∈ range (J + 1), (if x ∈ zb (2 ^ j * L) then 32 * (1 / 32 : ℝ) ^ j else 0) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (pt x hx) (h.nonneg x)
    _ = ∑ j ∈ range (J + 1), ∑ x ∈ V, S x * (if x ∈ zb (2 ^ j * L) then 32 * (1 / 32 : ℝ) ^ j else 0) := by simp_rw [mul_sum]; exact sum_comm
    _ ≤ ∑ j ∈ range (J + 1), 32 * (1 / 32 : ℝ) ^ j * chiB S (2 ^ j * L) := sum_le_sum fun j _ => by
        unfold chiB
        rw [mul_sum]
        calc _ = ∑ x ∈ V with x ∈ zb (2 ^ j * L), 32 * (1 / 32 : ℝ) ^ j * S x := by rw [sum_filter]; exact sum_congr rfl fun x _ => by split_ifs <;> ring
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2) fun x _ _ => mul_nonneg (by positivity) (h.nonneg x)
    _ ≤ ∑ j ∈ range (J + 1), 128 * cUp * Fh S (ax1 (L : ℝ)⁻¹) * (1 / 8 : ℝ) ^ j := sum_le_sum fun j _ => by
        have g := chi_grow h s0 (r := 2 ^ j * L) hL (Nat.le_mul_of_pos_left _ (by positivity))
        refine (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_of_eq ?_)
        push_cast
        rw [mul_div_assoc, div_self L0.ne', mul_one, show (1 / 8 : ℝ) = 1 / 32 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 j]; ring
    _ ≤ 128 * cUp * Fh S (ax1 (L : ℝ)⁻¹) * (8 / 7) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := geom_sum_eq (show (1 / 8 : ℝ) ≠ 1 by norm_num) (J + 1)
        rw [this]
        have : (0 : ℝ) < (1 / 8) ^ (J + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
    _ ≤ _ := by have := mul_nonneg U0 F0; linarith

end RealTime.Gap
