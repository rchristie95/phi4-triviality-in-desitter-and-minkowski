import DSTriviality.DCPLow
/-!
# The lower bound of Duminil-Copin and Panis below the critical coupling

`crX_low_log_off`: as `low_log'`, at any coupling `J`, as long as every set in the box of radius `4 R` has flux at least `ε`.  Criticality is not used.
-/
open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)
variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- Every set that contains the origin and lies in the box of radius `r` has flux at least `ε`. -/
def crX_Flux (ρ : Measure ℝ) (J : ℝ≥0) (ε : ℝ) (r : ℕ) : Prop :=
  ∀ S W : Finset Z4, (0 : Z4) ∈ S → S ⊆ zb r → (∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) → ε ≤ Ys ρ J S W

/-- **The inequality of Duminil-Copin and Panis in infinite volume**, at any coupling. -/
theorem crX_dcp (hρ : Law ρ) (hD : DCPLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {C : ℝ} (C0 : 0 ≤ C)
    (C1 : ∀ v, v ≠ 0 → J * (SS ρ J v).toReal ≤ C / (nrm v : ℝ) ^ 2) {ε : ℝ} (ε0 : 0 < ε) {r : ℕ} (hF : crX_Flux ρ J ε r)
    {n : ℤ} (hn : 2 ≤ n) (hr : n ≤ r) (big : 32 * (4 + 64 * C) ≤ (n : ℝ) ^ 2) :
    ε / 4 ≤ 8 * (4 + 64 * C) * ∑ q, J * ∑ x ∈ zb n.toNat with 0 < ht n q x, ((SS ρ J x).toReal - (SS ρ J (rth n q x)).toReal) / (ht n q x : ℝ) ^ 2 := by
  classical
  set A := 4 + 64 * C with hA
  have A0 : 0 < A := by positivity
  set W := zb n.toNat with hW
  let V : ℕ → Fin 4 × Bool → Finset Z4 := fun m q => zb (m + n.toNat) ∪ (zb (m + n.toNat)).image (rth n q)
  have V1 : ∀ q m, zb m ⊆ V m q := fun q m => (zb_sub (Nat.le_add_right _ _)).trans subset_union_left
  have WV : ∀ m q, W ⊆ V m q := fun m q => (zb_sub (Nat.le_add_left _ _)).trans subset_union_left
  have Vs : ∀ m q, ∀ x ∈ V m q, rth n q x ∈ V m q := fun m q x hx => by
    rcases mem_union.1 hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rw [th_th]; exact mem_union_left _ hy
  have mW := mem_bx (n := n) (by omega)
  have fv : ∀ m, _ := fun m => hD n hn J W mW (V m) (Vs m) (WV m) (ε / 2) (by positivity) fun S h1 h2 h3 => by
    refine lt_of_lt_of_le (by linarith : ε / 2 < ε) (hF S W h1 (h2.trans (zb_sub (by omega))) fun x hx y hxy => (mW y).2 fun q => ?_)
    have := h3 x hx q
    have := ht_nn (n := n) (q := q) hxy
    omega
  have g0 := fun V a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  set G : Z4 → ℝ := fun x => (SS ρ J x).toReal with hG
  -- the left side
  have lo : ∀ m, (ε / 4 : ℝ) ≤ ε / 2 * (1 - ∑ q, Fq (gV ρ (fl J) (V m q)) J n q (V m q) 0) := fun m => by
    have : ∀ q ∈ (univ : Finset (Fin 4 × Bool)), Fq (gV ρ (fl J) (V m q)) J n q (V m q) 0 ≤ 1 / 16 := fun q _ => by
      have h0 : ht n q 0 = n := by simp [ht]
      have n2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have k := Fq_le (n := n) (q := q) hρ fin C0 C1 (V m q) 0 (h := n.toNat) (by omega) (by rw [h0]; omega) (by rw [h0]; omega)
      refine k.trans ?_
      have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have := sum_le_card_nsmul _ _ _ this
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at this
    norm_num at this
    nlinarith
  -- the limit of the right side
  have T : Tendsto (fun m => ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ nbs x, |gV ρ (fl J) (V m q) 0 x - gV ρ (fl J) (V m q) 0 (rth n q x)| * (A / (ht n q x : ℝ) ^ 2)) atTop
      (𝓝 (∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ nbs x, |G x - G (rth n q x)| * (A / (ht n q x : ℝ) ^ 2))) := by
    refine tendsto_finsetSum _ fun q _ => (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_).const_mul _
    have l : ∀ z, Tendsto (fun m => gV ρ (fl J) (V m q) 0 z) atTop (𝓝 (G z)) := fun z => by
      have := gV_lim hρ fin (V1 q) z 0
      rw [sub_zero] at this
      exact this.congr fun m => gV_symm _ _ _ _
    exact (((l _).sub (l _)).abs).mul_const _
  have up : (ε / 4 : ℝ) ≤ ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ nbs x, |G x - G (rth n q x)| * (A / (ht n q x : ℝ) ^ 2) := by
    refine ge_of_tendsto' T fun m => (lo m).trans ((fv m).trans ?_)
    refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) J.2
    have hx' := (mem_filter.1 hx).2
    rw [← sum_filter]
    have p : 0 ≤ |gV ρ (fl J) (V m q) 0 x - gV ρ (fl J) (V m q) 0 (rth n q x)| * (A / (ht n q x : ℝ) ^ 2) := mul_nonneg (abs_nonneg _) (by positivity)
    refine le_trans (b := ∑ y ∈ W with Spin.nn x y, |gV ρ (fl J) (V m q) 0 x - gV ρ (fl J) (V m q) 0 (rth n q x)| * (A / (ht n q x : ℝ) ^ 2)) (sum_le_sum fun y hy => ?_)
      (sum_le_sum_of_subset_of_nonneg (fun y hy => mem_nbs (mem_filter.1 hy).2) fun y _ _ => p)
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have k := Fq_le (n := n) (q := q) hρ fin C0 C1 (V m q) y (h := (ht n q x).toNat) (by omega) (by have := ht_nn (n := n) (q := q) y2; omega) ((mW y).1 y1 q)
    have e : (((ht n q x).toNat : ℕ) : ℝ) = ht n q x := by exact_mod_cast Int.toNat_of_nonneg hx'.le
    rw [e] at k
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Fq_nonneg (g0 _) _ _)).trans (mul_le_mul_of_nonneg_left k (abs_nonneg _))
  refine up.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ J.2
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨xW, x1⟩ := mem_filter.1 hx
  have d : 0 ≤ G x - G (rth n q x) := by
    refine sub_nonneg.2 (ENNReal.toReal_mono (fin _) (S_mono hρ _ _ fun i => ?_))
    by_cases h : i = q.1
    · subst h
      have x2 := (mW x).1 xW q
      have x3 := (mW x).1 xW (q.1, !q.2)
      unfold rth
      rw [Spin.refl_same]
      obtain ⟨i, b⟩ := q
      cases b <;> simp only [ht, sgq, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] at * <;> rw [← sq_le_sq] <;> nlinarith [mul_nonneg (by omega : 0 ≤ n) x2]
    · unfold rth; rw [Spin.refl_other h]
  rw [sum_const, nsmul_eq_mul, abs_of_nonneg d]
  have p : 0 ≤ (G x - G (rth n q x)) * (A / (ht n q x : ℝ) ^ 2) := mul_nonneg d (by positivity)
  have c8 : (#(nbs x) : ℝ) ≤ 8 := by exact_mod_cast nbs_card x
  calc _ ≤ 8 * ((G x - G (rth n q x)) * (A / (ht n q x : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right c8 p
    _ = _ := by ring

/-- **`low_log'` away from the critical coupling**, for all `J`; the constants depend on `C` and `ε` only. -/
theorem crX_low_log_off (hρ : Law ρ) (hD : DCPLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {C : ℝ} (C0 : 0 ≤ C)
    (C1 : ∀ v, v ≠ 0 → J * (SS ρ J v).toReal ≤ C / (nrm v : ℝ) ^ 2) {ε : ℝ} (ε0 : 0 < ε)
    {N : ℕ} (hN : 32 * (4 + 64 * C) < N) {R : ℕ} (hR : N + 1 ≤ R) (hF : crX_Flux ρ J ε (4 * R)) :
    ε / (768 * (4 + 64 * C)) * (R : ℝ) ^ 2 / (1 + Real.log R) ≤ J * chiB (fun x => (SS ρ J x).toReal) (4 * R) := by
  set A := 4 + 64 * C with hA
  have A0 : 0 < A := by positivity
  set G : Z4 → ℝ := fun x => (SS ρ J x).toReal with hG
  have nn : ∀ x, 0 ≤ G x := fun x => ENNReal.toReal_nonneg
  have mo : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → G y ≤ G x := fun x y h => ENNReal.toReal_mono (fin _) (S_mono hρ x y h)
  have R1 : 1 ≤ R := by omega
  have R0 : (0 : ℝ) < R := by exact_mod_cast R1
  have RN : 32 * A ≤ R := hN.le.trans (by exact_mod_cast (by omega : N ≤ R))
  have L0 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  set X := chiB G (4 * R) with hX
  have one : ∀ n ∈ Ico (2 * R) (4 * R), (ε / 4 : ℝ) ≤ 8 * A * ∑ q : Fin 4 × Bool, J * ∑ k ∈ Icc 1 (2 * n), (lay G (4 * R) q.1 (n - k) - lay G (4 * R) q.1 (n + k)) / (k : ℝ) ^ 2 := fun n hn => by
    obtain ⟨n1, n2⟩ := mem_Ico.1 hn
    have n3 : (R : ℝ) ≤ n := by exact_mod_cast (by omega : R ≤ n)
    have R1' : (1 : ℝ) ≤ R := by exact_mod_cast R1
    have h := crX_dcp hρ hD fin C0 C1 ε0 hF (n := n) (by omega) (by omega) (by rw [Int.cast_natCast]; nlinarith)
    refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)) (by positivity))
    rw [Int.toNat_natCast]
    exact plane_le nn mo n2.le q
  have s := sum_le_sum one
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum, sum_comm] at s
  simp only [← mul_sum] at s
  have b : ∑ q : Fin 4 × Bool, ∑ n ∈ Ico (2 * R) (4 * R), ∑ k ∈ Icc 1 (2 * n), (lay G (4 * R) q.1 (n - k) - lay G (4 * R) q.1 (n + k)) / (k : ℝ) ^ 2 ≤ 8 * (6 * (1 + Real.log R) / R * X) := by
    refine (sum_le_card_nsmul _ _ (6 * (1 + Real.log R) / R * X) fun q _ => ?_).trans_eq (by simp)
    refine (avg_le (lay_nn nn mo (4 * R) q.1) (lay_mo nn mo (4 * R) q.1) R1).trans ?_
    exact mul_le_mul_of_nonneg_left (lay_sum nn mo (4 * R) q.1) (by positivity)
  have b' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (NNReal.coe_nonneg J)) (by positivity : 0 ≤ 8 * A)
  have e : ((4 * R - 2 * R : ℕ) : ℝ) = 2 * R := by rw [show 4 * R - 2 * R = 2 * R by omega]; push_cast; ring
  rw [e] at s
  have f := s.trans b'
  have g : 8 * A * (J * (8 * (6 * (1 + Real.log R) / R * X))) = 384 * A * (1 + Real.log R) * (J * X) / R := by ring
  rw [g, le_div_iff₀ R0] at f
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Rg
