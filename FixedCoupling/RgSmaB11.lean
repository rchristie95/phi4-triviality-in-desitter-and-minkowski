import FixedCoupling.RgSmaB4
import FixedCoupling.RgSmaB8
import FixedCoupling.RgSmaB9

/-!
# Package P2, part 10: existence of `J`, `V` for the torus, and convolutions of `J` with kernels of size `max(S,|z|)⁻²`
-/
open Finset
namespace Rg

/-- `J`, `V` for the propagator of the torus: the conditions are written with real numbers. -/
theorem sma_exJV (Nd : ℕ) : ∃ (C c1 E : ℝ), 1 ≤ C ∧ 0 < c1 ∧ 1 ≤ E ∧ ∀ (M : ℕ) [NeZero M] (m2 ρ : ℝ), 2 ≤ M → 0 < m2 → m2 ≤ 1 → m2 * (M:ℝ) ^ 2 = 1 → 1 ≤ ρ → 4 ≤ c1 * ρ → 6 * E * ρ < M →
    E * (m2 * ρ ^ 2) * (1 + Real.log (2 * E * ρ)) ≤ 1 → ∃ J V, sma_JV m2 (sma_Gk M m2) ρ C Nd J V := by
  obtain ⟨K1, k1, hP⟩ := sma_Gk_ok
  obtain ⟨c, A, c0, A0, hL⟩ := sma_low (K1 := K1) (by linarith)
  set c1 := min 1 (c / 16) with hc1
  have c10 : 0 < c1 := lt_min one_pos (by positivity)
  have c11 : c1 ≤ 1 := min_le_left _ _
  have c12 : 16 * c1 ^ 2 ≤ c := by
    have : c1 ≤ c / 16 := min_le_right _ _
    nlinarith
  obtain ⟨C, C1, hC⟩ := sma_core Nd k1 c10 c11
  refine ⟨C, c1, A + 1, C1, c10, by linarith, fun M _ m2 ρ M2 hm hm1 hM hρ h4 h6 hl => ?_⟩
  have E1 : 1 ≤ A + 1 := by linarith
  have P := hP M m2 M2 hm hm1 hM
  have r0 : 0 < ρ := by linarith
  have Eρ : 1 ≤ (A + 1) * ρ := one_le_mul_of_one_le_of_one_le E1 hρ
  have L0 : 0 ≤ Real.log (2 * (A + 1) * ρ) := Real.log_nonneg (by linarith)
  refine hC M m2 _ ρ P hρ h4 ?_ fun z hz => ?_
  · have : m2 * ρ ^ 2 * 1 ≤ m2 * ρ ^ 2 * ((A + 1) * (1 + Real.log (2 * (A + 1) * ρ))) := by gcongr; nlinarith
    linarith
  · set n := ⌈(A + 1) * ρ⌉₊ with hn
    have n1 : (A + 1) * ρ ≤ n := Nat.le_ceil _
    have n2 : (n:ℝ) < (A + 1) * ρ + 1 := Nat.ceil_lt_add_one (by positivity)
    have n3 : 1 ≤ n := by
      have : (1:ℝ) ≤ n := Eρ.trans n1
      exact_mod_cast this
    have n4 : 2 * (n + 1) < M := by
      have : 2 * ((n:ℝ) + 1) < M := by linarith
      exact_mod_cast this
    have zr : (cov_len z : ℝ) ≤ ρ := hz.trans (by nlinarith)
    have n5 : cov_len z ≤ n := by
      have : (cov_len z : ℝ) ≤ n := zr.trans (le_trans (by nlinarith) n1)
      exact_mod_cast this
    have h := hL M m2 _ P.m P.eq P.G0 P.G1 n n3 n4 z n5
    have r2 : 0 < ρ ^ 2 := by positivity
    have a1 : 4 / ρ ^ 2 ≤ c / (1 + (cov_len z : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ r2 (by positivity)]
      have : (1 + (cov_len z : ℝ)) ^ 2 ≤ (2 * (c1 * ρ)) ^ 2 := by gcongr; linarith
      have := mul_le_mul_of_nonneg_right c12 r2.le
      nlinarith
    have a2 : A / (n:ℝ) ^ 2 ≤ 1 / ρ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) r2]
      have : ((A + 1) * ρ) ^ 2 ≤ (n:ℝ) ^ 2 := by gcongr
      nlinarith [mul_pos A0 r2, mul_pos (mul_pos A0 A0) r2]
    have a3 : A * (m2 * (1 + Real.log n)) ≤ 1 / ρ ^ 2 := by
      rw [le_div_iff₀ r2]
      have : Real.log n ≤ Real.log (2 * (A + 1) * ρ) := Real.log_le_log (by exact_mod_cast n3) (by linarith)
      have L1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast n3)
      calc _ = A * (m2 * ρ ^ 2) * (1 + Real.log n) := by ring
        _ ≤ (A + 1) * (m2 * ρ ^ 2) * (1 + Real.log (2 * (A + 1) * ρ)) := by gcongr; linarith
        _ ≤ 1 := hl
    have a4 : 2 / ρ ^ 2 ≤ sma_Gk M m2 z := by
      have : 4 / ρ ^ 2 = 2 / ρ ^ 2 + 1 / ρ ^ 2 + 1 / ρ ^ 2 := by ring
      linarith
    rw [div_le_iff₀ r2] at a4; linarith

section
variable {M : ℕ} [NeZero M] {m2 ρ C S A : ℝ} {G J V D : (Fin 4 → ZMod M) → ℝ} {Nd : ℕ} (P : sma_JV m2 G ρ C Nd J V) (C1 : 1 ≤ C) (S1 : 1 ≤ S) (hS : S ≤ ρ) (A0 : 0 ≤ A)
  (hD : ∀ z, |D z| ≤ A / max S (cov_len z : ℝ) ^ 2)
include P C1 S1 hS A0 hD

lemma sma_mx1 (z : Fin 4 → ZMod M) : |D z| ≤ 4 * A * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by
  refine (hD z).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 1 + (cov_len z : ℝ) ≤ 2 * max S (cov_len z : ℝ) := by linarith [le_max_left S (cov_len z : ℝ), le_max_right S (cov_len z : ℝ)]
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- Near the support of `J`. -/
lemma sma_cv_near {z : Fin 4 → ZMod M} (hz : (cov_len z : ℝ) ≤ 2 * C * ρ) : |sma_cv J D z| ≤ 90000 * C ^ 3 * A / ρ ^ 2 := by
  have r1 : 1 ≤ ρ := S1.trans hS
  have r0 : 0 < ρ := by linarith
  have Jb : ∀ w, J w ≤ C / ρ ^ 4 := fun w => by
    have := P.Jd [] (by simp) (Nat.zero_le _) w
    simpa [cov_diffs] using (le_abs_self _).trans this
  have t : ∀ w, |J w * D (z - w)| ≤ C / ρ ^ 4 * (4 * A * if (cov_len (z - w) : ℝ) ≤ 3 * C * ρ then ((1 + (cov_len (z - w) : ℝ)) ^ 2)⁻¹ else 0) := fun w => by
    rw [abs_mul, abs_of_nonneg (P.J0 w)]
    by_cases hw : J w = 0
    · rw [hw, zero_mul]; split_ifs <;> positivity
    have h1 := P.Jr w hw
    have h2 : (cov_len (z - w) : ℝ) ≤ cov_len z + cov_len w := by
      have := cov_len_ok.add z (-w)
      rw [cov_len_ok.neg, ← sub_eq_add_neg] at this; exact_mod_cast this
    rw [ite_eq_left (by linarith)]
    exact mul_le_mul (Jb w) (sma_mx1 P C1 S1 hS A0 hD _) (abs_nonneg _) (by positivity)
  unfold sma_cv
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => t w).trans ?_)
  have e := Equiv.sum_comp (Equiv.subLeft z) fun u => if (cov_len u : ℝ) ≤ 3 * C * ρ then ((1 + (cov_len u : ℝ)) ^ 2)⁻¹ else 0
  simp only [Equiv.subLeft_apply] at e
  rw [← mul_sum, ← mul_sum, e, ← sum_filter]
  have := sma_W2 (M := M) (r := 3 * C * ρ) (by nlinarith)
  calc _ ≤ C / ρ ^ 4 * (4 * A * (2500 * (3 * C * ρ) ^ 2)) := by gcongr
    _ = _ := by field_simp; ring

lemma sma_cv_all (z : Fin 4 → ZMod M) : |sma_cv J D z| ≤ 360000 * C ^ 5 * A / max S (cov_len z : ℝ) ^ 2 := by
  have r1 : 1 ≤ ρ := S1.trans hS
  have r0 : 0 < ρ := by linarith
  have m0 : 0 < max S (cov_len z : ℝ) := lt_max_of_lt_left (by linarith)
  by_cases hz : (cov_len z : ℝ) ≤ 2 * C * ρ
  · refine (sma_cv_near P C1 S1 hS A0 hD hz).trans ?_
    have h : max S (cov_len z : ℝ) ≤ 2 * C * ρ := max_le (hS.trans (by nlinarith)) hz
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 90000 * C ^ 3 * A * (2 * C * ρ) ^ 2 := by gcongr
      _ = _ := by ring
  · push Not at hz
    have t : ∀ w, |J w * D (z - w)| ≤ J w * (4 * A / max S (cov_len z : ℝ) ^ 2) := fun w => by
      rw [abs_mul, abs_of_nonneg (P.J0 w)]
      by_cases hw : J w = 0
      · rw [hw, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ((hD _).trans ?_) (P.J0 w)
      have h1 := P.Jr w hw
      have h2 : (cov_len z : ℝ) ≤ cov_len (z - w) + cov_len w := by
        have := cov_len_ok.add (z - w) w
        rw [sub_add_cancel] at this; exact_mod_cast this
      have h3 : max S (cov_len z : ℝ) ≤ 2 * max S (cov_len (z - w) : ℝ) := by
        refine max_le ?_ ?_
        · linarith [le_max_left S (cov_len (z - w) : ℝ)]
        · linarith [le_max_right S (cov_len (z - w) : ℝ)]
      have m1 : 0 < max S (cov_len (z - w) : ℝ) := lt_max_of_lt_left (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ A * (2 * max S (cov_len (z - w) : ℝ)) ^ 2 := by gcongr
        _ = _ := by ring
    unfold sma_cv
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => t w).trans ?_)
    rw [← sum_mul]
    refine (mul_le_of_le_one_left (by positivity) P.Js).trans ?_
    have : 4 ≤ 360000 * C ^ 5 := by nlinarith [one_le_pow₀ (n := 5) C1]
    gcongr
end
end Rg
