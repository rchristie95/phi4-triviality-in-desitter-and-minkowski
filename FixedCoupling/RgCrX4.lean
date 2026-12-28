import FixedCoupling.RgCrX2
import FixedCoupling.RgCrX3
/-!
# A set with small boundary flux above the critical mass

`crX_set`: at the mass `μ + s` there is a set `S` with flux `< 1/2` in a box of radius `n`, `n² ≤ C s⁻¹ (1 + |log s|)²`: otherwise `crX_low_log_off` contradicts `crX_Xi`.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.GS

/-- The numbers of `crX_set`. -/
lemma crX_num {c C N : ℝ} (c0 : 0 < c) (C0 : 0 < C) : ∃ k : ℝ, 1 ≤ k ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∃ R : ℕ, 1 ≤ R ∧ N ≤ R ∧ (R : ℝ) ^ 2 ≤ 4 * k ^ 2 / s * (1 + |Real.log s|) ^ 2 ∧
    C / s * (1 + |Real.log s|) < c * (R : ℝ) ^ 2 / (1 + Real.log R) := by
  set k := max 1 (max N (4 * C / c + 1)) with hk
  have k1 : 1 ≤ k := le_max_left _ _
  have kN : N ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have kC : 4 * C / c + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have kC' : 4 * C < c * k := by
    have : 4 * C / c < k := by linarith
    rw [div_lt_iff₀ c0] at this; linarith
  refine ⟨k, k1, fun s hs => ?_⟩
  have s0 := hs.1
  have ls : Real.log s ≤ 0 := Real.log_nonpos s0.le hs.2
  rw [abs_of_nonpos ls]
  set L := 1 + -Real.log s with hL
  have L1 : 1 ≤ L := by linarith
  have q0 : 0 < √s := Real.sqrt_pos.2 s0
  have q1 : √s ≤ 1 := Real.sqrt_le_one.2 hs.2
  have qq : √s ^ 2 = s := Real.sq_sqrt s0.le
  set t := k * L / √s with ht
  have t1 : 1 ≤ t := by rw [ht, le_div_iff₀ q0]; nlinarith
  have tk : k ≤ t := by rw [ht, le_div_iff₀ q0]; nlinarith
  have t2 : t ^ 2 = k ^ 2 * L ^ 2 / s := by rw [ht, div_pow, mul_pow, qq]
  have r1 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have r2 : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)]
  have rr : 1 ≤ ⌈t⌉₊ := by exact_mod_cast t1.trans r1
  refine ⟨⌈t⌉₊, rr, (kN.trans tk).trans r1, ?_, ?_⟩
  · calc _ ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) r2 2
      _ = 4 * t ^ 2 := by ring
      _ = _ := by rw [t2]; ring
  · have R0 : (0 : ℝ) < ⌈t⌉₊ := by linarith
    have l0 : 0 ≤ Real.log ⌈t⌉₊ := Real.log_nonneg (by linarith)
    have lg : 1 + Real.log ⌈t⌉₊ ≤ 4 * (k * L) := by
      have a := Real.log_le_log R0 r2
      rw [Real.log_mul (by norm_num) (by positivity), ht, Real.log_div (by positivity) q0.ne', Real.log_mul (by positivity) (by positivity), Real.log_sqrt s0.le] at a
      have b1 := Real.log_le_sub_one_of_pos (by linarith : 0 < k)
      have b2 := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
      have b3 := Real.log_two_lt_d9
      have b4 : -Real.log s = L - 1 := by rw [hL]; ring
      nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 L1)]
    rw [lt_div_iff₀ (by linarith)]
    calc C / s * L * (1 + Real.log ⌈t⌉₊) ≤ C / s * L * (4 * (k * L)) := mul_le_mul_of_nonneg_left lg (by positivity)
      _ = 4 * C * (k * L ^ 2 / s) := by ring
      _ < c * k * (k * L ^ 2 / s) := mul_lt_mul_of_pos_right kC' (by positivity)
      _ = c * t ^ 2 := by rw [t2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) r1 2) c0.le

/-- **A set with small flux above the critical mass.** -/
theorem crX_set : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ}, 0 < l → l ≤ 1 → ∀ mu : ℝ, Jc (nphi l mu) = 1 → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ^ 2 ≤ C / s * (1 + |Real.log s|) ^ 2 ∧ ∃ S W : Finset Z4, (0 : Z4) ∈ S ∧ S ⊆ zb n ∧ (∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) ∧
      Ys (nphi l (mu + s)) 1 S W < 1 / 2 := by
  obtain ⟨K, K0, hK⟩ := crX_ir1
  obtain ⟨C, C0, hC⟩ := crX_Xi
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * (4 + 64 * K))
  obtain ⟨k, k1, hk⟩ := crX_num (c := 1 / 2 / (768 * (4 + 64 * K))) (C := C) (N := ((N + 1 : ℕ) : ℝ)) (by positivity) C0
  refine ⟨64 * k ^ 2, by positivity, fun {l} hl l1 mu hJ s hs => ?_⟩
  obtain ⟨R, R1, RN, R2, R3⟩ := hk s hs
  obtain ⟨su, xi⟩ := hC hl l1 mu hJ s hs
  have fin := fin_phi hl (mu + s) 1
  refine ⟨4 * R, by omega, ?_, ?_⟩
  · push_cast
    have : 64 * k ^ 2 / s * (1 + |Real.log s|) ^ 2 = 16 * (4 * k ^ 2 / s * (1 + |Real.log s|) ^ 2) := by ring
    rw [this]; nlinarith
  · by_contra H
    have hF : crX_Flux (nphi l (mu + s)) 1 (1 / 2) (4 * R) := fun S W a b c => by
      by_contra h
      exact H ⟨S, W, a, b, c, not_le.1 h⟩
    have low := crX_low_log_off (nphi_law hl) (dcp_phi hl _) fin K0.le (fun v hv => by rw [NNReal.coe_one, one_mul]; exact (hK hl mu hJ s hs.1.le).2 v hv)
      (by norm_num : (0 : ℝ) < 1 / 2) hN (by exact_mod_cast RN) hF
    rw [NNReal.coe_one, one_mul] at low
    have up : chiB (fun x => (SS (nphi l (mu + s)) 1 x).toReal) (4 * R) ≤ Xi (nphi l (mu + s)) 1 := Xi_sum su _
    linarith

end Rg
