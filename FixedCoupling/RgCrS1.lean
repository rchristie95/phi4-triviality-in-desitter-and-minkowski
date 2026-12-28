import FixedCoupling.RgStFlow2
/-!
# Second-order map, part 1: the form `F_C` of products of linear forms

`crS_M l k i j = l^i k^j` for two complex linear forms `l, k` of the field, `crS_c C l k = ∑ C(a,b) l(e_a) k(e_b)`.
The heat operator on `l^i k^j` is computed by the recursion `crS_R`, a computation with numbers.
* `crS_F44`: `F_C[l⁴; k⁴] = 16 c l³k³ + 72 c² l²k² + 96 c³ l k + 24 c⁴`;
* `crS_F42`: `F_C[l⁴; k h]`; `crS_F22`: `F_C[l m; k h]`; `crS_F0`: `F_C[1; A] = 0`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
namespace Rg
open sY_Idx
section one
variable {L N : ℕ} [NeZero L]
abbrev crS_Lf (L N : ℕ) [NeZero L] := st_Fld L N →L[ℝ] ℂ
/-- `l^i k^j`. -/
noncomputable def crS_M (l k : crS_Lf L N) (i j : ℕ) : st_Fn L N := (fun φ => 1 * l φ ^ i) * (fun φ => 1 * k φ ^ j)
lemma crS_M_ap (l k : crS_Lf L N) (i j : ℕ) (φ) : crS_M l k i j φ = l φ ^ i * k φ ^ j := by simp [crS_M]
lemma crS_pw (l : crS_Lf L N) (i : ℕ) : ContDiff ℝ ∞ fun φ => 1 * l φ ^ i := contDiff_const.mul (l.contDiff.pow i)
lemma crS_M_sm (l k : crS_Lf L N) (i j : ℕ) : ContDiff ℝ ∞ (crS_M l k i j) := (crS_pw l i).mul (crS_pw k j)
/-- `C(l,k)`. -/
noncomputable def crS_c (C : st_Cov L N) (l k : crS_Lf L N) : ℂ := ∑ a, ∑ b, (C a b : ℂ) * (l (Pi.single a 1) * k (Pi.single b 1))
variable (C : st_Cov L N) (l l' m k h : crS_Lf L N)
lemma crS_c_add1 : crS_c C (l + l') k = crS_c C l k + crS_c C l' k := by
  simp only [crS_c, _root_.add_apply, add_mul, mul_add, sum_add_distrib]
lemma crS_c_add2 : crS_c C k (l + l') = crS_c C k l + crS_c C k l' := by
  simp only [crS_c, _root_.add_apply, mul_add, sum_add_distrib]
lemma crS_c_sub1 : crS_c C (l - l') k = crS_c C l k - crS_c C l' k := by
  simp only [crS_c, _root_.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
lemma crS_c_sub2 : crS_c C k (l - l') = crS_c C k l - crS_c C k l' := by
  simp only [crS_c, _root_.sub_apply, mul_sub, sum_sub_distrib]
lemma crS_c_symm (hC : ∀ x y, C y x = C x y) : crS_c C k l = crS_c C l k := by
  unfold crS_c; rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hC a b]; ring
lemma crS_pdd (i : ℕ) (v) : stA_dd v (fun φ => 1 * l φ ^ i) = fun φ => (i : ℂ) * l v * l φ ^ (i - 1) := by
  rcases i with _ | i
  · have := stA_dd_const (L := L) (N := N) 1 v
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul]; exact this
  · rw [stA_dd_pow]; funext φ; simp
lemma crS_Mdd (i j : ℕ) (v) : stA_dd v (crS_M l k i j) = ((i : ℂ) * l v) • crS_M l k (i - 1) j + ((j : ℂ) * k v) • crS_M l k i (j - 1) := by
  rw [crS_M, stA_dd_mul (crS_pw l i) (crS_pw k j), crS_pdd, crS_pdd]
  funext φ; simp [crS_M]; ring
lemma crS_Dl (i j : ℕ) : mom_Dl C (crS_M l k i j) =
    ((i : ℂ) * (i - 1 : ℕ) * crS_c C l l) • crS_M l k (i - 1 - 1) j + (((i : ℂ) * j * (crS_c C l k + crS_c C k l)) • crS_M l k (i - 1) (j - 1) +
      ((j : ℂ) * (j - 1 : ℕ) * crS_c C k k) • crS_M l k i (j - 1 - 1)) := by
  have s : ∀ (c : ℂ) p q, ContDiff ℝ ∞ (c • crS_M l k p q) := fun c p q => contDiff_const.mul (crS_M_sm l k p q)
  rw [st_flDl_eq C (crS_M_sm l k i j)]
  simp only [crS_Mdd, stA_dd_add (s _ _ _) (s _ _ _), stA_dd_csmul (crS_M_sm _ _ _ _)]
  funext φ
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_c, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
/-- `Δ^m` of `u^i v^j`. -/
noncomputable def crS_R (a b c u v : ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, i, j => u ^ i * v ^ j
  | m + 1, i, j => (i : ℂ) * (i - 1 : ℕ) * a * crS_R a b c u v m (i - 1 - 1) j + ((i : ℂ) * j * (2 * c) * crS_R a b c u v m (i - 1) (j - 1) +
      (j : ℂ) * (j - 1 : ℕ) * b * crS_R a b c u v m i (j - 1 - 1))
lemma crS_R_zero (a b c u v : ℂ) (m : ℕ) : ∀ i j, i + j < 2 * m → crS_R a b c u v m i j = 0 := by
  induction m with
  | zero => intro i j h; omega
  | succ m ih =>
    intro i j h
    simp only [crS_R]
    have a1 : (i : ℂ) * (i - 1 : ℕ) * a * crS_R a b c u v m (i - 1 - 1) j = 0 := by
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i <;> simp
      · rw [ih _ _ (by omega), mul_zero]
    have a2 : (i : ℂ) * j * (2 * c) * crS_R a b c u v m (i - 1) (j - 1) = 0 := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi; simp
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; simp
      · rw [ih _ _ (by omega), mul_zero]
    have a3 : (j : ℂ) * (j - 1 : ℕ) * b * crS_R a b c u v m i (j - 1 - 1) = 0 := by
      rcases Nat.lt_or_ge j 2 with hi | hi
      · interval_cases j <;> simp
      · rw [ih _ _ (by omega), mul_zero]
    rw [a1, a2, a3]; ring
lemma crS_it_lin (n : ℕ) : ∀ (a : ℂ) {F G : st_Fn L N}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
    (mom_Dl C)^[n] (a • F + G) = a • (mom_Dl C)^[n] F + (mom_Dl C)^[n] G := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a F G hF hG
    simp only [Function.iterate_succ_apply]
    rw [st_flDl_lin C a hF hG, ih a (st_flDl_sm C hF) (st_flDl_sm C hG)]
lemma crS_heat_lin (t : ℝ) (a : ℂ) {F G : st_Fn L N} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (φ) :
    st_heat t C (a • F + G) φ = a * st_heat t C F φ + st_heat t C G φ := by
  simp only [st_heat, mom_eDl, crS_it_lin C _ a hF hG, Pi.add_apply, Pi.smul_apply, smul_add, sum_add_distrib, mul_sum, Complex.real_smul, smul_eq_mul]
  congr 1; exact sum_congr rfl fun _ _ => by ring
variable {C} (hC : ∀ x y, C y x = C x y)
include hC
lemma crS_it (n : ℕ) (φ) : ∀ i j, (mom_Dl C)^[n] (crS_M l k i j) φ = crS_R (crS_c C l l) (crS_c C k k) (crS_c C l k) (l φ) (k φ) n i j := by
  induction n with
  | zero => intro i j; simp [crS_R, crS_M_ap]
  | succ n ih =>
    intro i j
    have s : ∀ (c : ℂ) p q, ContDiff ℝ ∞ (c • crS_M l k p q) := fun c p q => contDiff_const.mul (crS_M_sm l k p q)
    have z : ∀ (c : ℂ) p q, (mom_Dl C)^[n] (c • crS_M l k p q) = c • (mom_Dl C)^[n] (crS_M l k p q) := fun c p q => by
      have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
      have h2 := crS_it_lin C n c (crS_M_sm l k p q) h0
      rwa [add_zero, st_fl_it0, add_zero] at h2
    rw [Function.iterate_succ_apply, crS_Dl, crS_it_lin C n _ (crS_M_sm _ _ _ _) (stA_sma (s _ _ _) (s _ _ _)), crS_it_lin C n _ (crS_M_sm _ _ _ _) (s _ _ _), z]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, crS_c_symm C l k hC, crS_R]
    ring
lemma crS_heat (t : ℝ) (n : ℕ) (hn : n ≤ 10) (i j : ℕ) (hij : i + j < 2 * n) (φ) : st_heat t C (crS_M l k i j) φ =
    ∑ q ∈ range n, ((t ^ q / q.factorial : ℝ) : ℂ) * crS_R (crS_c C l l) (crS_c C k k) (crS_c C l k) (l φ) (k φ) q i j := by
  rw [st_heat, mom_eDl, ← sum_subset (range_mono hn)]
  · exact sum_congr rfl fun q _ => by rw [crS_it l k hC, Complex.real_smul]
  · intro q _ hq
    have : n ≤ q := by simpa using hq
    rw [crS_it l k hC, crS_R_zero _ _ _ _ _ q i j (by omega), smul_zero]
lemma crS_hx (t : ℝ) : st_heat t C (crS_M l k 4 0) = (12 * t * crS_c C l l : ℂ) • crS_M l k 2 0 + ((12 * t ^ 2 * crS_c C l l ^ 2 : ℂ) • crS_M l k 0 0 + crS_M l k 4 0) := by
  funext φ; rw [crS_heat l k hC t 3 (by norm_num) 4 0 (by norm_num)]
  simp [sum_range_succ, crS_R, crS_M_ap, Nat.factorial]; ring
lemma crS_hy (t : ℝ) : st_heat t C (crS_M l k 0 4) = (12 * t * crS_c C k k : ℂ) • crS_M l k 0 2 + ((12 * t ^ 2 * crS_c C k k ^ 2 : ℂ) • crS_M l k 0 0 + crS_M l k 0 4) := by
  funext φ; rw [crS_heat l k hC t 3 (by norm_num) 0 4 (by norm_num)]
  simp [sum_range_succ, crS_R, crS_M_ap, Nat.factorial]; ring
lemma crS_hx2 (t : ℝ) : st_heat t C (crS_M l k 2 0) = (2 * t * crS_c C l l : ℂ) • crS_M l k 0 0 + crS_M l k 2 0 := by
  funext φ; rw [crS_heat l k hC t 2 (by norm_num) 2 0 (by norm_num)]
  simp [sum_range_succ, crS_R, crS_M_ap]; ring
lemma crS_hy2 (t : ℝ) : st_heat t C (crS_M l k 0 2) = (2 * t * crS_c C k k : ℂ) • crS_M l k 0 0 + crS_M l k 0 2 := by
  funext φ; rw [crS_heat l k hC t 2 (by norm_num) 0 2 (by norm_num)]
  simp [sum_range_succ, crS_R, crS_M_ap]; ring
omit hC in
lemma crS_MM (i j p q : ℕ) : crS_M l k i j * crS_M l k p q = crS_M l k (i + p) (j + q) := by
  funext φ; simp only [Pi.mul_apply, crS_M_ap, pow_add]; ring
/-- The nine values of `e^{½Δ}` needed, at the field `φ`. -/
lemma crS_h9 (φ) : let a := crS_c C l l; let b := crS_c C k k; let c := crS_c C l k; let u := l φ; let v := k φ; let H := fun i j => st_heat (1 / 2) C (crS_M l k i j) φ
    H 0 0 = 1 ∧ H 2 0 = u ^ 2 + a ∧ H 0 2 = v ^ 2 + b ∧ H 4 0 = u ^ 4 + 6 * a * u ^ 2 + 3 * a ^ 2 ∧ H 0 4 = v ^ 4 + 6 * b * v ^ 2 + 3 * b ^ 2 ∧
    H 2 2 = (u ^ 2 + a) * (v ^ 2 + b) + 4 * c * u * v + 2 * c ^ 2 ∧
    H 4 2 = (u ^ 4 + 6 * a * u ^ 2 + 3 * a ^ 2) * (v ^ 2 + b) + 8 * c * (u ^ 3 + 3 * a * u) * v + 12 * c ^ 2 * (u ^ 2 + a) ∧
    H 2 4 = (v ^ 4 + 6 * b * v ^ 2 + 3 * b ^ 2) * (u ^ 2 + a) + 8 * c * (v ^ 3 + 3 * b * v) * u + 12 * c ^ 2 * (v ^ 2 + b) ∧
    H 4 4 = (u ^ 4 + 6 * a * u ^ 2 + 3 * a ^ 2) * (v ^ 4 + 6 * b * v ^ 2 + 3 * b ^ 2) + 16 * c * (u ^ 3 + 3 * a * u) * (v ^ 3 + 3 * b * v) +
      72 * c ^ 2 * (u ^ 2 + a) * (v ^ 2 + b) + 96 * c ^ 3 * u * v + 24 * c ^ 4 := by
  intro a b c u v H
  have h := fun n hn i j hij => crS_heat l k hC (1 / 2) n hn i j hij φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [H]
  · rw [h 1 (by norm_num) 0 0 (by norm_num)]; simp [crS_R]
  · rw [h 2 (by norm_num) 2 0 (by norm_num)]; simp [sum_range_succ, crS_R, a, u]
  · rw [h 2 (by norm_num) 0 2 (by norm_num)]; simp [sum_range_succ, crS_R, b, v]
  · rw [h 3 (by norm_num) 4 0 (by norm_num)]; simp [sum_range_succ, crS_R, Nat.factorial, a, u]; ring
  · rw [h 3 (by norm_num) 0 4 (by norm_num)]; simp [sum_range_succ, crS_R, Nat.factorial, b, v]; ring
  · rw [h 3 (by norm_num) 2 2 (by norm_num)]; simp [sum_range_succ, crS_R, Nat.factorial, a, b, c, u, v]; ring
  · rw [h 4 (by norm_num) 4 2 (by norm_num)]; simp [sum_range_succ, crS_R, Nat.factorial, a, b, c, u, v]; ring
  · rw [h 4 (by norm_num) 2 4 (by norm_num)]; simp [sum_range_succ, crS_R, Nat.factorial, a, b, c, u, v]; ring
  · rw [h 5 (by norm_num) 4 4 (by norm_num)]; simp [sum_range_succ, crS_R, Nat.factorial, a, b, c, u, v]; ring
omit hC in
/-- Products under the heat operator. -/
lemma crS_prod (φ) (a b a' b' : ℂ) (p q : ℕ) : let H := fun i j => st_heat (1 / 2) C (crS_M l k i j) φ
    st_heat (1 / 2) C ((a • crS_M l k 2 0 + (b • crS_M l k 0 0 + crS_M l k p 0)) * (a' • crS_M l k 0 2 + (b' • crS_M l k 0 0 + crS_M l k 0 q))) φ =
      a * a' * H 2 2 + a * b' * H 2 0 + a * H 2 q + b * a' * H 0 2 + b * b' * H 0 0 + b * H 0 q + a' * H p 2 + b' * H p 0 + H p q := by
  intro H
  have s := fun (c : ℂ) i j => st_fl_smul_sm c (crS_M_sm l k i j)
  have S : ∀ c d i j F, ContDiff ℝ ∞ F → ContDiff ℝ ∞ ((c * d : ℂ) • crS_M l k i j + F) := fun c d i j F hF => stA_sma (s _ _ _) hF
  have e : (a • crS_M l k 2 0 + (b • crS_M l k 0 0 + crS_M l k p 0)) * (a' • crS_M l k 0 2 + (b' • crS_M l k 0 0 + crS_M l k 0 q)) =
      (a * a') • crS_M l k 2 2 + ((a * b') • crS_M l k 2 0 + ((a * 1) • crS_M l k 2 q + ((b * a') • crS_M l k 0 2 + ((b * b') • crS_M l k 0 0 + ((b * 1) • crS_M l k 0 q +
        ((1 * a') • crS_M l k p 2 + ((1 * b') • crS_M l k p 0 + crS_M l k p q))))))) := by
    funext φ; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, crS_M_ap]; ring
  have r0 := crS_M_sm l k p q
  have r1 := S 1 b' p 0 _ r0
  have r2 := S 1 a' p 2 _ r1
  have r3 := S b 1 0 q _ r2
  have r4 := S b b' 0 0 _ r3
  have r5 := S b a' 0 2 _ r4
  have r6 := S a 1 2 q _ r5
  have r7 := S a b' 2 0 _ r6
  have m := crS_M_sm l k
  rw [e, crS_heat_lin C _ _ (m _ _) r7, crS_heat_lin C _ _ (m _ _) r6, crS_heat_lin C _ _ (m _ _) r5, crS_heat_lin C _ _ (m _ _) r4, crS_heat_lin C _ _ (m _ _) r3,
    crS_heat_lin C _ _ (m _ _) r2, crS_heat_lin C _ _ (m _ _) r1, crS_heat_lin C _ _ (m _ _) r0]
  ring
lemma crS_FM44 (φ) : st_FC C (crS_M l k 4 0) (crS_M l k 0 4) φ =
    16 * crS_c C l k * l φ ^ 3 * k φ ^ 3 + 72 * crS_c C l k ^ 2 * l φ ^ 2 * k φ ^ 2 + 96 * crS_c C l k ^ 3 * l φ * k φ + 24 * crS_c C l k ^ 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := crS_h9 l k hC φ
  rw [st_FC, crS_hx l k hC, crS_hy l k hC, Pi.sub_apply, crS_prod l k φ]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Pi.mul_apply, crS_M_ap]
  push_cast; ring
lemma crS_FM42 (φ) : st_FC C (crS_M l k 4 0) (crS_M l k 0 2) φ = 8 * crS_c C l k * l φ ^ 3 * k φ + 12 * crS_c C l k ^ 2 * l φ ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := crS_h9 l k hC φ
  rw [st_FC, crS_hx l k hC, crS_hy2 l k hC, Pi.sub_apply, ← zero_add (_ • crS_M l k 0 0 + crS_M l k 0 2), ← zero_smul ℂ (crS_M l k 0 2), crS_prod l k φ]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Pi.mul_apply, crS_M_ap]
  push_cast; ring
lemma crS_FM22 (φ) : st_FC C (crS_M l k 2 0) (crS_M l k 0 2) φ = 4 * crS_c C l k * l φ * k φ + 2 * crS_c C l k ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := crS_h9 l k hC φ
  rw [st_FC, crS_hx2 l k hC, crS_hy2 l k hC, Pi.sub_apply, ← zero_add (_ • crS_M l k 0 0 + crS_M l k 0 2), ← zero_smul ℂ (crS_M l k 0 2),
    ← zero_add (_ • crS_M l k 0 0 + crS_M l k 2 0), ← zero_smul ℂ (crS_M l k 2 0), crS_prod l k φ]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Pi.mul_apply, crS_M_ap]
  push_cast; ring
end one
end Rg
