import FixedCoupling.RgSmaC3
/-!
# P3, part 4: sums over the torus with one logarithm, potentials of weights in a ball

`sma_cq a x z = 1/(1+|x-z|²)`, distance of the torus. `k` : the number of octaves between `1` and the side.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)

lemma sma_clog1 {a : ℝ} (a0 : 0 < a) {M : ℕ} (h1 : 1 ≤ a * M) (h2 : a * M ≤ 2) (k : ℕ) :
    a ^ 4 * ∑ v ∈ zb (2 ^ k * M), 1 / (1 + (a * nrm v) ^ 2) ^ 2 ≤ 1296 * (k + 1) := by
  have M0 : (0 : ℝ) < M := by
    by_contra h
    have : (M : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at h1; linarith
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_cast.1 (by exact_mod_cast Nat.pos_of_ne_zero fun h => by rw [h] at M0; simp at M0 : (1 : ℝ) ≤ M)
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    calc _ ≤ a ^ 4 * ∑ v ∈ zb M, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by positivity)
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by nlinarith [sq_nonneg (a * nrm v)])
      _ = (a * (2 * M + 1)) ^ 4 := by rw [sum_const, nsmul_eq_mul, zb_card]; push_cast; ring
      _ ≤ 6 ^ 4 := pow_le_pow_left₀ (by positivity) (by nlinarith) 4
      _ = _ := by norm_num
  | succ k ih =>
    set K := 2 ^ k * M with hK
    have K1 : (1 : ℝ) ≤ K := by rw [hK]; push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)]
    have e : 2 ^ (k + 1) * M = 2 * K := by rw [hK]; ring
    rw [e, ← sum_filter_add_sum_filter_not (zb (2 * K)) fun v => nrm v ≤ K, mul_add]
    have p1 : a ^ 4 * ∑ v ∈ zb (2 * K) with nrm v ≤ K, 1 / (1 + (a * nrm v) ^ 2) ^ 2 ≤ 1296 * (k + 1) := by
      refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => by positivity) (by positivity)).trans ih
      exact mem_zb.2 (mem_filter.1 hv).2
    have p2 : a ^ 4 * ∑ v ∈ zb (2 * K) with ¬ nrm v ≤ K, 1 / (1 + (a * nrm v) ^ 2) ^ 2 ≤ 625 := by
      calc _ ≤ a ^ 4 * ∑ v ∈ zb (2 * K) with ¬ nrm v ≤ K, 1 / (a * K) ^ 4 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun v hv => ?_) (by positivity)
            have hv := not_le.1 (mem_filter.1 hv).2
            have : (K : ℝ) ≤ nrm v := by exact_mod_cast hv.le
            refine one_div_le_one_div_of_le (by positivity) ?_
            calc (a * K) ^ 4 = ((a * K) ^ 2) ^ 2 := by ring
              _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
                have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left this a0.le) 2
                linarith) 2
        _ ≤ a ^ 4 * ∑ v ∈ zb (2 * K), 1 / (a * K) ^ 4 :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ = (2 * (2 * K) + 1) ^ 4 / (K : ℝ) ^ 4 := by rw [sum_const, nsmul_eq_mul, zb_card]; push_cast; field_simp
        _ ≤ (5 * K) ^ 4 / (K : ℝ) ^ 4 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity)
        _ = _ := by field_simp; norm_num
    push_cast
    linarith

section
variable {n : ℕ} [NeZero n] {a : ℝ}
/-- The distance of the torus in sites. -/
def sma_cd (x z : Tor n) : ℕ := nrm (bxS_c (x - z))
noncomputable def sma_cq (a : ℝ) (x z : Tor n) : ℝ := 1 / (1 + (a * sma_cd x z) ^ 2)

lemma sma_cq_pos (x z : Tor n) : 0 < sma_cq a x z := by unfold sma_cq; positivity
lemma sma_cq_one (x z : Tor n) : sma_cq a x z ≤ 1 := by unfold sma_cq; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (a * sma_cd x z)]
lemma sma_cd_symm (x z : Tor n) : sma_cd x z = sma_cd z x := by
  unfold sma_cd nrm bxS_c; congr 1; funext i
  rw [← ZMod.natAbs_valMinAbs_neg]; congr 2; simp
lemma sma_cd_tri (x y z : Tor n) : sma_cd x z ≤ sma_cd x y + sma_cd y z := by
  have := bxS_c_add (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this
lemma sma_cd_cu {x y : Tor n} {r : ℕ} : y ∈ smb_cu x r ↔ sma_cd x y ≤ r := by rw [smb_cu_mem]; exact nrm_le.symm
lemma sma_cd_zero (z : Tor n) : sma_cd 0 z = nrm (bxS_c z) := by rw [sma_cd_symm]; unfold sma_cd; rw [sub_zero]

/-- Sums over the torus of functions of the distance. -/
lemma sma_csum_d (x : Tor n) (f : ℕ → ℝ) (f0 : ∀ m, 0 ≤ f m) (s : Finset (Tor n)) {R : ℕ} (hs : ∀ y ∈ s, sma_cd x y ≤ R) : ∑ z ∈ s, f (sma_cd x z) ≤ ∑ v ∈ zb R, f (nrm v) := by
  classical
  have inj : ∀ y ∈ s, ∀ y' ∈ s, bxS_c (x - y) = bxS_c (x - y') → y = y' := fun y _ y' _ h => sub_right_injective (bxS_c_inj h)
  calc _ = ∑ v ∈ s.image fun y => bxS_c (x - y), f (nrm v) := (sum_image (f := fun v => f (nrm v)) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hv; exact mem_zb.2 (hs y hy)) fun v _ _ => f0 _

lemma sma_cq_sum (a0 : 0 < a) {M : ℕ} (h1 : 1 ≤ a * M) (h2 : a * M ≤ 2) {k : ℕ} (hk : n ≤ 2 ^ k * M) (x : Tor n) : a ^ 4 * ∑ z, sma_cq a x z ^ 2 ≤ 1296 * (k + 1) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sma_clog1 a0 h1 h2 k)
  have := sma_csum_d x (fun m => 1 / (1 + (a * m) ^ 2) ^ 2) (fun m => by positivity) univ (R := 2 ^ k * M) fun y _ => (bxS_c_le (x - y)).trans ((Nat.div_le_self _ _).trans hk)
  refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) this
  unfold sma_cq; rw [div_pow, one_pow]

/-- Slow variation of `q`. -/
lemma sma_cq_slow (a0 : 0 < a) (x : Tor n) {y z : Tor n} {r : ℕ} (hr : a * r ≤ 8) (h : sma_cd z y ≤ r) : sma_cq a x y ≤ 129 * sma_cq a x z := by
  have t : (sma_cd x z : ℝ) ≤ sma_cd x y + r := by
    have := sma_cd_tri x y z; rw [sma_cd_symm y z] at this
    exact_mod_cast this.trans (Nat.add_le_add_left h _)
  have t2 := mul_le_mul_of_nonneg_left t a0.le
  have p1 : 0 ≤ a * sma_cd x y := by positivity
  have p2 : 0 ≤ a * sma_cd x z := by positivity
  unfold sma_cq
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have : a * sma_cd x z ≤ a * sma_cd x y + 8 := by linarith
  nlinarith [pow_le_pow_left₀ p2 this 2, sq_nonneg (a * sma_cd x y - 8)]

/-- The potential of a weight in a ball. -/
lemma sma_cpot {f : Tor n → ℝ} {b : ℝ} (b0 : 0 ≤ b) {x : Tor n} {R : ℕ} (R1 : 1 ≤ R) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R) :
    (∑ y, |f y| ≤ b * (81 * R ^ 4)) ∧ (∀ z, ∑ y, |f y| * (1 / (mx (bxS_c (y - z)) : ℝ) ^ 2) ≤ b * (706 * (R : ℝ) ^ 2)) ∧
      ∀ z, 2 * R ≤ sma_cd x z → ∑ y, |f y| * (1 / (mx (bxS_c (y - z)) : ℝ) ^ 2) ≤ b * (324 * R ^ 4 / (sma_cd x z : ℝ) ^ 2) := by
  classical
  have R0 : (1 : ℝ) ≤ R := by exact_mod_cast R1
  set s : Finset (Tor n) := univ.filter fun y => sma_cd x y ≤ R with hS
  have ms : ∀ y ∈ s, sma_cd x y ≤ R := fun y hy => (mem_filter.1 hy).2
  have card : ((s.card : ℕ) : ℝ) ≤ 81 * R ^ 4 := by
    have := sma_csum_d x (fun _ => 1) (fun _ => zero_le_one) s ms
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, zb_card] at this
    push_cast at this
    refine this.trans ?_
    calc (2 * (R : ℝ) + 1) ^ 4 ≤ (3 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  have red : ∀ w : Tor n → ℝ, (∀ y, 0 ≤ w y) → ∑ y, |f y| * w y ≤ b * ∑ y ∈ s, w y := fun w w0 => by
    rw [mul_sum, ← sum_subset (subset_univ s) fun y _ hy => ?_]
    · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf y) (w0 y)
    · have : f y = 0 := by by_contra h; exact hy (mem_filter.2 ⟨mem_univ _, hs y h⟩)
      rw [this, abs_zero, zero_mul]
  have m0 : ∀ v, (1 : ℝ) ≤ mx v := fun v => mx1 v
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · have := red (fun _ => 1) fun _ => zero_le_one
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left card b0)
  · refine (red _ fun y => by have := m0 (bxS_c (y - z)); positivity).trans (mul_le_mul_of_nonneg_left ?_ b0)
    rw [← sum_filter_add_sum_filter_not s fun y => sma_cd z y ≤ R]
    have p1 : ∑ y ∈ s with sma_cd z y ≤ R, 1 / (mx (bxS_c (y - z)) : ℝ) ^ 2 ≤ 625 * (R : ℝ) ^ 2 := by
      refine le_trans ?_ (Current.sum_inv R R1)
      have := sma_csum_d z (fun m => 1 / ((max 1 m : ℕ) : ℝ) ^ 2) (fun m => by positivity) (s.filter fun y => sma_cd z y ≤ R) (R := R) fun y hy => (mem_filter.1 hy).2
      refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) this
      rw [sma_cd_symm]; rfl
    have p2 : ∑ y ∈ s with ¬ sma_cd z y ≤ R, 1 / (mx (bxS_c (y - z)) : ℝ) ^ 2 ≤ 81 * (R : ℝ) ^ 2 := by
      calc _ ≤ ∑ y ∈ s with ¬ sma_cd z y ≤ R, 1 / (R : ℝ) ^ 2 := sum_le_sum fun y hy => by
            have h := not_le.1 (mem_filter.1 hy).2
            rw [sma_cd_symm] at h
            have : (R : ℝ) ≤ mx (bxS_c (y - z)) := by exact_mod_cast h.le.trans (le_max_right _ _)
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) this 2)
        _ ≤ ∑ y ∈ s, 1 / (R : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = s.card * (1 / (R : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 81 * R ^ 4 * (1 / (R : ℝ) ^ 2) := mul_le_mul_of_nonneg_right card (by positivity)
        _ = _ := by field_simp
    linarith
  · refine (red _ fun y => by have := m0 (bxS_c (y - z)); positivity).trans (mul_le_mul_of_nonneg_left ?_ b0)
    have d0 : (0 : ℝ) < sma_cd x z := by exact_mod_cast (by omega : 0 < sma_cd x z)
    calc _ ≤ ∑ y ∈ s, 1 / ((sma_cd x z : ℝ) / 2) ^ 2 := sum_le_sum fun y hy => by
          have h1 := sma_cd_tri x y z
          have h2 := ms y hy
          have : sma_cd x z ≤ 2 * mx (bxS_c (y - z)) := by
            have : sma_cd y z ≤ mx (bxS_c (y - z)) := le_max_right _ _
            omega
          have : (sma_cd x z : ℝ) ≤ 2 * mx (bxS_c (y - z)) := by exact_mod_cast this
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = s.card * (1 / ((sma_cd x z : ℝ) / 2) ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 81 * R ^ 4 * (1 / ((sma_cd x z : ℝ) / 2) ^ 2) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by field_simp; ring
end
end Rg
