import FixedCoupling.RgSmaB3
import FixedCoupling.RgSmaA4

/-!
# Package P2, part 3: lower bound `G(z) ≥ c/|z|² - …` for the propagator of the torus

`G` on the torus is compared with the free propagator `h` of `ℤ⁴` in the cube of radius `n`: `h - G - m² ∑_{|y| ≤ n} h(·-y) G(y)` is harmonic there and `≤ K/n²` on the boundary.
-/
open Finset Filter Topology
open DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le)
open DSTriviality.Current (mx)
open FlatTriviality (sum4 mx1)
namespace Rg

section
variable {M : ℕ} [NeZero M]

lemma sma_pr_len {n : ℕ} (hM : 2 * n < M) {v : Z4} (hv : nrm v ≤ n) : nrm v ≤ cov_len (mom_pr M v) ∧ (mom_pr M v = 0 ↔ v = 0) := by
  have h : ∀ i, (mom_pr M v i).valMinAbs = v i := fun i => by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    have := (le_nrm v i).trans hv
    rw [Set.mem_Ioc]; omega
  refine ⟨nrm_le.2 fun i => ?_, fun e => funext fun i => ?_, fun e => by rw [e, map_zero]⟩
  · unfold cov_len
    have := single_le_sum (f := fun i => (mom_pr M v i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa only [h] using this
  · have := h i
    rw [e] at this
    simpa using this.symm

omit [NeZero M] in
lemma sma_lift (z : Fin 4 → ZMod M) : ∃ v : Z4, mom_pr M v = z ∧ nrm v ≤ cov_len z := by
  refine ⟨fun i => (z i).valMinAbs, funext fun i => ZMod.coe_valMinAbs (z i), nrm_le.2 fun i => ?_⟩
  exact single_le_sum (f := fun i => (z i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma sma_shift_sum {n : ℕ} (hn : 1 ≤ n) {v : Z4} (hv : nrm v ≤ n) : ∑ y ∈ zb n, (1:ℝ) / (mx (v - y) : ℝ) ^ 4 ≤ 20000 * (1 + Real.log n) := by
  have h1 : ∑ y ∈ zb n, (1:ℝ) / (mx (v - y) : ℝ) ^ 4 = ∑ w ∈ (zb n).image fun y => v - y, (1:ℝ) / (mx w : ℝ) ^ 4 := by
    rw [sum_image fun a _ b _ h => sub_right_injective h]
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg (t := zb (2 * n)) (fun w hw => ?_) fun _ _ _ => by positivity).trans ((sum4 (by omega)).trans ?_)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    rw [mem_zb] at hy ⊢
    have := nrm_sub_le v y; omega
  · have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonneg n1
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_two_lt_d9
    push_cast; linarith
end

lemma sma_sum_sub {n : ℕ} (hn : 1 ≤ n) {v : Z4} (hv : nrm v ≤ n) : ∑ y ∈ zb n, (1:ℝ) / (mx (v - y) : ℝ) ^ 2 * (1 / (mx y : ℝ) ^ 2) ≤ 20000 * (1 + Real.log n) := by
  have a := sma_shift_sum hn hv
  have b := sum4 hn
  have L : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have c : ∀ y ∈ zb n, (1:ℝ) / (mx (v - y) : ℝ) ^ 2 * (1 / (mx y : ℝ) ^ 2) ≤ 1 / 2 * (1 / (mx (v - y) : ℝ) ^ 4) + 1 / 2 * (1 / (mx y : ℝ) ^ 4) := fun y _ => by
    have e : ∀ x : ℝ, 1 / x ^ 4 = (1 / x ^ 2) ^ 2 := fun x => by rw [div_pow, ← pow_mul]; norm_num
    rw [e, e]; nlinarith [sq_nonneg ((1:ℝ) / (mx (v - y) : ℝ) ^ 2 - 1 / (mx y : ℝ) ^ 2)]
  refine (sum_le_sum c).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

theorem sma_low {K1 : ℝ} (hK1 : 0 ≤ K1) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ (M : ℕ) [NeZero M] (m2 : ℝ) (G : (Fin 4 → ZMod M) → ℝ), 0 ≤ m2 → (∀ z, sma_kg m2 G z = if z = 0 then 1 else 0) → (∀ z, 0 ≤ G z) →
    (∀ z, G z ≤ K1 / (1 + (cov_len z : ℝ)) ^ 2) → ∀ n : ℕ, 1 ≤ n → 2 * (n + 1) < M → ∀ z, cov_len z ≤ n → c / (1 + (cov_len z : ℝ)) ^ 2 ≤ G z + (A / (n:ℝ) ^ 2 + A * (m2 * (1 + Real.log n))) := by
  obtain ⟨h, c, K, c0, K0, hh, hb⟩ := sma_free
  refine ⟨c, K + K * K1 * 20000, c0, by positivity, fun M _ m2 G hm hE G0 GK n hn hM z hz => ?_⟩
  have m1 : ∀ v : Z4, (1:ℝ) ≤ mx v := fun v => mx1 v
  have h0 : ∀ v, 0 ≤ h v := fun v => le_trans (by positivity) (hb v).1
  have Gv : ∀ v : Z4, nrm v ≤ n + 1 → G (mom_pr M v) ≤ K1 / (mx v : ℝ) ^ 2 := fun v hv => by
    refine (GK _).trans ?_
    have e := (sma_pr_len hM hv).1
    have : (mx v : ℝ) ≤ 1 + cov_len (mom_pr M v) := by
      have : mx v ≤ 1 + cov_len (mom_pr M v) := by unfold mx; omega
      exact_mod_cast this
    have := m1 v
    gcongr
  set f : Z4 → ℝ := fun v => h v - G (mom_pr M v) - m2 * ∑ y ∈ zb n, h (v - y) * G (mom_pr M y) with hf
  have L : ∀ v, nrm v ≤ n → sma_lapZ f v = 0 := fun v hv => by
    have e1 : sma_lapZ f v = sma_lapZ h v - (∑ i : Fin 4, (2 * G (mom_pr M v) - G (mom_pr M v + cov_unit M i) - G (mom_pr M v - cov_unit M i))) - m2 * ∑ y ∈ zb n, sma_lapZ h (v - y) * G (mom_pr M y) := by
      unfold sma_lapZ
      simp only [sum_mul]
      rw [sum_comm, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have u : ∀ i, mom_pr M (Pi.single i 1 : Z4) = cov_unit M i := fun i => crB_pr_unit i
      have q1 : ∀ y : Z4, v + Pi.single i 1 - y = v - y + Pi.single i 1 := fun y => by abel
      have q2 : ∀ y : Z4, v - Pi.single i 1 - y = v - y - Pi.single i 1 := fun y => by abel
      have q3 : ∑ y ∈ zb n, (2 * h (v - y) - h (v - y + Pi.single i 1) - h (v - y - Pi.single i 1)) * G (mom_pr M y) = 2 * ∑ y ∈ zb n, h (v - y) * G (mom_pr M y) - ∑ y ∈ zb n, h (v - y + Pi.single i 1) * G (mom_pr M y) - ∑ y ∈ zb n, h (v - y - Pi.single i 1) * G (mom_pr M y) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
      rw [q3]
      simp only [hf, map_add, map_sub, u, q1, q2]
      ring
    have e2 := hE (mom_pr M v)
    unfold sma_kg at e2
    have e3 : ∑ y ∈ zb n, sma_lapZ h (v - y) * G (mom_pr M y) = G (mom_pr M v) := by
      rw [sum_eq_single_of_mem v (mem_zb.2 hv) fun y _ hy => by rw [hh, ite_eq_right (sub_ne_zero.2 hy.symm), zero_mul]]
      rw [hh, sub_self, ite_eq_left rfl, one_mul]
    rw [e1, e3, hh]
    have e4 := (sma_pr_len (M := M) (n := n) (by omega) hv).2
    by_cases v0 : v = 0
    · rw [ite_eq_left v0]; rw [ite_eq_left (e4.2 v0)] at e2; linarith
    · rw [ite_eq_right v0]; rw [ite_eq_right (fun q => v0 (e4.1 q))] at e2; linarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have S0 : ∀ v, 0 ≤ ∑ y ∈ zb n, h (v - y) * G (mom_pr M y) := fun v => sum_nonneg fun y _ => mul_nonneg (h0 _) (G0 _)
  have B : ∀ v, nrm v = n + 1 → f v ≤ K / (n:ℝ) ^ 2 := fun v hv => by
    have a := (hb v).2
    have b : K / (mx v : ℝ) ^ 2 ≤ K / (n:ℝ) ^ 2 := by
      have : (n:ℝ) ≤ mx v := by exact_mod_cast (by unfold mx; omega : n ≤ mx v)
      gcongr
    have := mul_nonneg hm (S0 v)
    have := G0 (mom_pr M v)
    simp only [hf]; linarith
  obtain ⟨v, rfl, hv⟩ := sma_lift z
  have hv' := hv.trans hz
  have F := sma_max (fun v hv => (L v hv).le) B v hv'
  have s : ∑ y ∈ zb n, h (v - y) * G (mom_pr M y) ≤ K * K1 * (20000 * (1 + Real.log n)) := by
    refine (sum_le_sum (g := fun y => K * K1 * ((1:ℝ) / (mx (v - y) : ℝ) ^ 2 * (1 / (mx y : ℝ) ^ 2))) fun y hy => ?_).trans ?_
    · refine (mul_le_mul (hb _).2 (Gv y ((mem_zb.1 hy).trans (Nat.le_succ n))) (G0 _) (by positivity)).trans (le_of_eq ?_)
      ring
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sma_sum_sub hn hv') (by positivity)
  have lo : c / (1 + (cov_len (mom_pr M v) : ℝ)) ^ 2 ≤ h v := by
    refine le_trans ?_ (hb v).1
    have : (mx v : ℝ) ≤ 1 + cov_len (mom_pr M v) := by
      have : mx v ≤ 1 + cov_len (mom_pr M v) := by unfold mx; omega
      exact_mod_cast this
    have := m1 v
    gcongr
  have s2 := mul_le_mul_of_nonneg_left s hm
  have L0 : 0 ≤ Real.log n := Real.log_nonneg n1
  have t1 : K / (n:ℝ) ^ 2 ≤ (K + K * K1 * 20000) / (n:ℝ) ^ 2 := by
    have : 0 ≤ K * K1 * 20000 := by positivity
    gcongr; linarith
  have t2 : 0 ≤ K * (m2 * (1 + Real.log n)) := by positivity
  simp only [hf] at F
  nlinarith
end Rg
