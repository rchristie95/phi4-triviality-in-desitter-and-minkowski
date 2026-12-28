import FixedCoupling.RgLsA11
/-!
Package S4b (first half), part 12: one big block. `x = e^A ∏(1+W_b) - 1`, `P = ∑_{1 ≤ i+j ≤ 11} A^i v^j/(i! j!)`, `v = ∑ W_b`:
`‖x - P‖ ≤ a¹²(15+S) + ŵ a¹¹(14+S) + ŵ² S + 144 ŵ² (1+a+ŵ)⁹`.
-/
open Finset MeasureTheory
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pairs `1 ≤ i+j ≤ 11`. -/
def lsA_J : Finset (ℕ × ℕ) := (range 12 ×ˢ range 12).filter fun κ => 1 ≤ κ.1 + κ.2 ∧ κ.1 + κ.2 ≤ 11
/-- One term. -/
noncomputable def lsA_mon (κ : ℕ × ℕ) (A v : ℂ) : ℂ := A ^ κ.1 * v ^ κ.2 / (κ.1 ! * κ.2 !)
/-- `P`. -/
noncomputable def lsA_P (A v : ℂ) : ℂ := ∑ κ ∈ lsA_J, lsA_mon κ A v

lemma lsA_mem_J {κ : ℕ × ℕ} : κ ∈ lsA_J ↔ 1 ≤ κ.1 + κ.2 ∧ κ.1 + κ.2 ≤ 11 := by
  simp only [lsA_J, mem_filter, mem_product, mem_range]; omega

lemma lsA_mon_smooth (κ : ℕ × ℕ) {A v : E → ℂ} (hA : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ fun y => lsA_mon κ (A y) (v y) :=
  ((hA.pow _).mul (hv.pow _)).div_const _

lemma lsA_T_pow (p : Seminorm ℝ E) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) (x : E) (k : ℕ) : norm_T p (fun y => G y ^ k) x ≤ norm_T p G x ^ k := by
  have := norm_T_prod_le p (range k) (F := fun _ => G) (fun _ _ => hG) x
  simpa using this

lemma lsA_mon_T (p : Seminorm ℝ E) (κ : ℕ × ℕ) {A v : E → ℂ} (hA : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v) (x : E) :
    norm_T p (fun y => lsA_mon κ (A y) (v y)) x ≤ norm_T p A x ^ κ.1 * norm_T p v x ^ κ.2 := by
  have e : (fun y => lsA_mon κ (A y) (v y)) = fun y => (1 / ((κ.1 ! : ℂ) * κ.2 !)) * (A y ^ κ.1 * v y ^ κ.2) := by funext y; rw [lsA_mon]; ring
  rw [e]
  refine (norm_T_mul_le p contDiff_const ((hA.pow _).mul (hv.pow _)) x).trans ?_
  rw [norm_T_const]
  have q1 : ‖1 / ((κ.1 ! : ℂ) * κ.2 !)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast κ.1.factorial_pos) (by exact_mod_cast κ.2.factorial_pos)) (by positivity))
  refine (mul_le_mul' q1 ((norm_T_mul_le p (hA.pow _) (hv.pow _) x).trans (mul_le_mul' (lsA_T_pow p hA x _) (lsA_T_pow p hv x _)))).trans (by rw [one_mul])

lemma lsA_P_smooth {A v : E → ℂ} (hA : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ fun y => lsA_P (A y) (v y) :=
  ContDiff.sum fun κ _ => lsA_mon_smooth κ hA hv

lemma lsA_P_T (p : Seminorm ℝ E) {A v : E → ℂ} (hA : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v) (x : E) :
    norm_T p (fun y => lsA_P (A y) (v y)) x ≤ ∑ κ ∈ lsA_J, norm_T p A x ^ κ.1 * norm_T p v x ^ κ.2 :=
  (lsA_T_sum p lsA_J (fun κ _ => lsA_mon_smooth κ hA hv) x).2.trans (sum_le_sum fun κ _ => lsA_mon_T p κ hA hv x)

attribute [irreducible] lsA_J

lemma lsA_split0 (n : ℕ) (A v : ℂ) : ∑ k ∈ (range (n + 1)).erase 0, lsA_mon (k, 0) A v = (∑ k ∈ range (n + 1), A ^ k / (k ! : ℂ)) - 1 := by
  rw [← add_sum_erase (range (n + 1)) (fun k => A ^ k / (k ! : ℂ)) (mem_range.2 (Nat.succ_pos n))]
  simp [lsA_mon]
lemma lsA_split1 (n : ℕ) (A v : ℂ) : ∑ k ∈ range n, lsA_mon (k, 1) A v = v * ∑ k ∈ range n, A ^ k / (k ! : ℂ) := by
  rw [mul_sum]; exact sum_congr rfl fun k _ => by simp [lsA_mon]; ring
lemma lsA_P_split (A v : ℂ) : lsA_P A v = ((∑ k ∈ range 12, A ^ k / (k ! : ℂ)) - 1) + v * (∑ k ∈ range 11, A ^ k / (k ! : ℂ)) + ∑ κ ∈ lsA_J.filter (2 ≤ ·.2), lsA_mon κ A v := by
  have e : lsA_P A v = ∑ κ ∈ lsA_J.filter (¬ 2 ≤ ·.2), lsA_mon κ A v + ∑ κ ∈ lsA_J.filter (2 ≤ ·.2), lsA_mon κ A v := by
    rw [lsA_P, add_comm, sum_filter_add_sum_filter_not]
  have h : lsA_J.filter (¬ 2 ≤ ·.2) = ((range (11 + 1)).erase 0).image (fun k => (k, 0)) ∪ (range 11).image fun k => (k, 1) := by
    ext ⟨i, j⟩
    simp only [mem_filter, lsA_mem_J, mem_union, mem_image, mem_erase, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge j 1 with h3 | h3
      · exact Or.inl ⟨i, by omega, rfl, by omega⟩
      · exact Or.inr ⟨i, by omega, rfl, by omega⟩
    · rintro (⟨k, h1, rfl, rfl⟩ | ⟨k, h1, rfl, rfl⟩) <;> omega
  have hd : Disjoint (((range (11 + 1)).erase 0).image (fun k => (k, 0))) ((range 11).image fun k => (k, 1)) := by
    rw [disjoint_left]; simp
  rw [e, h, sum_union hd, sum_image (by simp), sum_image (by simp)]
  rw [lsA_split0 11, lsA_split1]

/-- **One big block.** -/
theorem lsA_block {ι : Type*} (p : Seminorm ℝ E) (s : Finset ι) {A : E → ℂ} {W : ι → E → ℂ} (hA : ContDiff ℝ ∞ A) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    {B : E → ℝ} (hB : Continuous B) (B0 : ∀ x, 0 ≤ B x) (hAB : ∀ x, norm_T p A x ≤ ENNReal.ofReal (B x)) (x : E) {S w : ℝ≥0∞}
    (hw : ∑ i ∈ s, norm_T p (W i) x ≤ w)
    (hS : norm_T p (fun y => Complex.exp (A y)) x * ∏ i ∈ s, (1 + norm_T p (W i) x) ≤ S) :
    norm_T p (fun y => Complex.exp (A y) * ∏ i ∈ s, (1 + W i y) - 1 - lsA_P (A y) (∑ i ∈ s, W i y)) x ≤
      norm_T p A x ^ 12 * (15 + S) + w * (norm_T p A x ^ 11 * (14 + S)) + w ^ 2 * S + 144 * (w ^ 2 * (1 + norm_T p A x + w) ^ 9) := by
  set a := norm_T p A x with ha
  set v : E → ℂ := fun y => ∑ i ∈ s, W i y with hv
  have sv : ContDiff ℝ ∞ v := ContDiff.sum fun i _ => hW i
  have sE : ContDiff ℝ ∞ fun y => Complex.exp (A y) := Complex.contDiff_exp.comp hA
  have s3 : ContDiff ℝ ∞ fun y => ∏ i ∈ s, (1 + W i y) - 1 - v y := ((contDiff_prod fun i _ => contDiff_const.add (hW i)).sub contDiff_const).sub sv
  have Tv : norm_T p v x ≤ w := (lsA_T_sum p s (fun i _ => hW i) x).2.trans hw
  have π1 : (1 : ℝ≥0∞) ≤ ∏ i ∈ s, (1 + norm_T p (W i) x) := one_le_prod₀ fun i _ => le_self_add
  have hS' : norm_T p (fun y => Complex.exp (A y)) x ≤ S := (le_mul_of_one_le_right' π1).trans hS
  have e : (fun y => Complex.exp (A y) * ∏ i ∈ s, (1 + W i y) - 1 - lsA_P (A y) (∑ i ∈ s, W i y)) =
      fun y => ((lsA_Rn 12 (A y) + v y * lsA_Rn 11 (A y)) + Complex.exp (A y) * (∏ i ∈ s, (1 + W i y) - 1 - v y)) +
        ∑ κ ∈ lsA_J.filter (2 ≤ ·.2), (-1 : ℂ) * lsA_mon κ (A y) (v y) := by
    funext y; rw [lsA_P_split, ← mul_sum]; simp only [lsA_Rn, hv]; ring
  have s1 := lsA_Rn_smooth 12 hA
  have s2 := lsA_Rn_smooth 11 hA
  have s4 : ∀ κ ∈ lsA_J.filter (2 ≤ ·.2), ContDiff ℝ ∞ fun y => (-1 : ℂ) * lsA_mon κ (A y) (v y) := fun κ _ => contDiff_const.mul (lsA_mon_smooth κ hA sv)
  rw [e]
  refine (norm_T_add_le p ((s1.add (sv.mul s2)).add (sE.mul s3)) (ContDiff.sum s4) x).trans (add_le_add ?_ ?_)
  · refine (norm_T_add_le p (s1.add (sv.mul s2)) (sE.mul s3) x).trans (add_le_add ?_ ?_)
    · refine (norm_T_add_le p s1 (sv.mul s2) x).trans (add_le_add ?_ ?_)
      · refine (lsA_Rn_T' p 12 hA hB B0 hAB x hS').trans (le_of_eq ?_)
        rw [← ha]; norm_num
      · refine (norm_T_mul_le p sv s2 x).trans (mul_le_mul' Tv ((lsA_Rn_T' p 11 hA hB B0 hAB x hS').trans (le_of_eq ?_)))
        rw [← ha]; norm_num
    · refine (norm_T_mul_le p sE s3 x).trans ?_
      calc _ ≤ norm_T p (fun y => Complex.exp (A y)) x * (w ^ 2 * ∏ i ∈ s, (1 + norm_T p (W i) x)) := by
            refine mul_le_mul_right ((lsA_prod2 p s hW x).trans ?_) _; gcongr
        _ = w ^ 2 * (norm_T p (fun y => Complex.exp (A y)) x * ∏ i ∈ s, (1 + norm_T p (W i) x)) := by ring
        _ ≤ _ := by gcongr
  · refine (lsA_T_sum p _ s4 x).2.trans ?_
    have h1 : ∀ κ ∈ lsA_J.filter (2 ≤ ·.2), norm_T p (fun y => (-1 : ℂ) * lsA_mon κ (A y) (v y)) x ≤ w ^ 2 * (1 + a + w) ^ 9 := fun κ hκ => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hκ
      have h4 := lsA_mem_J.1 h2
      refine (norm_T_mul_le p contDiff_const (lsA_mon_smooth κ hA sv) x).trans ?_
      rw [norm_T_const, show ‖(-1 : ℂ)‖ₑ = 1 by simp, one_mul]
      refine (lsA_mon_T p κ hA sv x).trans ?_
      have b1 : (1 : ℝ≥0∞) ≤ 1 + a + w := by rw [add_assoc]; exact le_self_add
      have b2 : a ≤ 1 + a + w := le_add_right le_add_self
      have b3 : w ≤ 1 + a + w := le_add_self
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h3
      calc a ^ κ.1 * norm_T p v x ^ κ.2 ≤ (1 + a + w) ^ κ.1 * w ^ κ.2 := by gcongr
        _ = w ^ 2 * ((1 + a + w) ^ κ.1 * w ^ j) := by rw [hj, pow_add]; ring
        _ ≤ w ^ 2 * ((1 + a + w) ^ κ.1 * (1 + a + w) ^ j) := by gcongr
        _ ≤ _ := by rw [← pow_add]; exact mul_le_mul_right (pow_le_pow_right₀ b1 (by omega)) _
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have : (lsA_J.filter (2 ≤ ·.2)).card ≤ 144 := (card_filter_le _ _).trans (by unfold lsA_J; exact (card_filter_le _ _).trans (by simp))
    exact_mod_cast this
end Rg
