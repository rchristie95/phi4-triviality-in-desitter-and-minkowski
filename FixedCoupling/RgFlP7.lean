import FixedCoupling.RgFlP1
/-! # Package PROD, part 7: the recursion of the numbers, rough bounds and one step in changed variables

`d = v(φ²)`, `e = v(φ⁴)`, `R` the norm of all other components of `v`, `n` the norm of `k`; `a4`, `a2` the background. -/
open Finset
namespace Rg

structure flP_Seq (L C0 : ℝ) (n0 J : ℕ) (g a4 a2 S1 τ dS R n : ℕ → ℝ) (d e : ℕ → ℂ) : Prop where
  g0 : ∀ j ≤ J, 0 < g j
  gr : ∀ j < J, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j
  hG : ∀ j ≤ J, |4 * a4 j - g j| ≤ C0 * g j ^ 2 * (1 + |Real.log (g j)|)
  h2 : ∀ j ≤ J, |a2 j| * (L ^ 2) ^ j ≤ C0 * g j
  hS : ∀ j ≤ J, |S1 j| ≤ C0 * (L ^ 2) ^ j
  S0 : S1 0 = 0
  hτ : ∀ j < J, |τ j| * (L ^ 2) ^ j ≤ C0
  hd : ∀ j < J, |dS j| ≤ C0
  hb : ∀ j, j + n0 < J → C0⁻¹ ≤ dS j
  f4 : ∀ j < J, |a4 (j + 1) - (a4 j - 36 * a4 j ^ 2 * dS j - 8 * a4 j * (a2 j + 6 * τ j * a4 j) * S1 (j + 1) + 8 * a4 j * a2 j * S1 j)| ≤ C0 * g j ^ 3
  f2 : ∀ j < J, |a2 (j + 1) - (a2 j + 6 * τ j * a4 j)| * (L ^ 2) ^ j ≤ C0 * g j ^ 2
  d0 : d 0 = 1 / 2
  R0 : R 0 = 0
  n00 : n 0 = 0
  Rp : ∀ j ≤ J, 0 ≤ R j
  np : ∀ j ≤ J, 0 ≤ n j
  eR : ∀ j ≤ J, ‖e j‖ ≤ R j
  lR : ∀ j < J, R (j + 1) ≤ L * R j + C0 * (g j * ((L ^ 2) ^ j * ‖d j‖ + R j) + n j)
  ln : ∀ j < J, n (j + 1) ≤ 1 / 32 * n j + C0 * g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖ + R j)
  l2 : ∀ j < J, ‖d (j + 1) - d j‖ * (L ^ 2) ^ j ≤ C0 * (g j * ((L ^ 2) ^ j * ‖d j‖ + R j) + n j + R j)
  m4 : ∀ j < J, ‖e (j + 1) - (e j - 8 * a4 j * (S1 (j + 1) - S1 j) * d j)‖ ≤ C0 * (g j * R j + g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖ + R j) + n j)
  m2 : ∀ j < J, ‖d (j + 1) - (d j + 6 * τ j * e j + (-12 * a4 j * dS j - 4 * (a2 j + 6 * τ j * a4 j) * S1 (j + 1) + 4 * a2 j * S1 j +
      48 * τ j * a4 j * S1 j) * d j)‖ * (L ^ 2) ^ j ≤ C0 * (g j * R j + g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖ + R j) + n j)

variable {L C0 : ℝ} {n0 J : ℕ} {g a4 a2 S1 τ dS R n : ℕ → ℝ} {d e : ℕ → ℂ}
theorem flP_Seq.anti (H : flP_Seq L C0 n0 J g a4 a2 S1 τ dS R n d e) : ∀ j ≤ J, g j ≤ g 0 := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih => intro hj; exact (H.gr j (by omega)).2.trans (ih (by omega))

/-- The other components and the activities follow the mass. -/
theorem flP_rough (hL : 4 ≤ L) (hC : 1 ≤ C0) (H : flP_Seq L C0 n0 J g a4 a2 S1 τ dS R n d e) (hg : C0 * (3 + 2 * C0) * g 0 ≤ 1 / 4) :
    ∀ j ≤ J, (R j ≤ 2 * C0 * g j * ((L ^ 2) ^ j * ‖d j‖) ∧ n j ≤ 2 * C0 * g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖) ∧ 0 < (L ^ 2) ^ j * ‖d j‖) ∧
      (j < J → 12 * ((L ^ 2) ^ j * ‖d j‖) ≤ (L ^ 2) ^ (j + 1) * ‖d (j + 1)‖) := by
  have key : ∀ j < J, (R j ≤ 2 * C0 * g j * ((L ^ 2) ^ j * ‖d j‖) ∧ n j ≤ 2 * C0 * g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖) ∧ 0 < (L ^ 2) ^ j * ‖d j‖) →
      12 * ((L ^ 2) ^ j * ‖d j‖) ≤ (L ^ 2) ^ (j + 1) * ‖d (j + 1)‖ ∧ R (j + 1) ≤ 2 * C0 * g (j + 1) * ((L ^ 2) ^ (j + 1) * ‖d (j + 1)‖) ∧
      n (j + 1) ≤ 2 * C0 * g (j + 1) ^ 2 * ((L ^ 2) ^ (j + 1) * ‖d (j + 1)‖) := by
    rintro j hj ⟨h1, h2, h3⟩
    have g0 := H.g0 j hj.le
    have ga := H.anti j hj.le
    obtain ⟨g1, g2⟩ := H.gr j hj
    have e1 := H.lR j hj
    have e2 := H.ln j hj
    have e3 := H.l2 j hj
    have r0 := H.Rp j hj.le
    have m0 := H.np j hj.le
    set y := (L ^ 2) ^ j * ‖d j‖ with hy
    have hΛ : 0 < (L ^ 2) ^ j := by positivity
    have s1 : C0 * (3 + 2 * C0) * g j ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ga (by positivity)).trans hg
    have s2 : 2 * C0 * g j ≤ 1 := by nlinarith
    have a1 : R j ≤ y := h1.trans (mul_le_of_le_one_left h3.le s2)
    have a2 : n j ≤ g j * y := h2.trans (by
      have := mul_le_mul_of_nonneg_right s2 (mul_pos g0 h3).le
      calc _ = 2 * C0 * g j * (g j * y) := by ring
        _ ≤ _ := by linarith)
    have b1 : ‖d j‖ - ‖d (j + 1) - d j‖ ≤ ‖d (j + 1)‖ := by
      have := norm_sub_norm_le (d j) (d j - d (j + 1))
      rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    have b2 : y - ‖d (j + 1) - d j‖ * (L ^ 2) ^ j ≤ (L ^ 2) ^ j * ‖d (j + 1)‖ := by
      have := mul_le_mul_of_nonneg_left b1 hΛ.le
      rw [hy]; linarith
    have b3 : C0 * (g j * (y + R j) + n j + R j) ≤ 1 / 4 * y := by
      calc _ ≤ C0 * (g j * (y + y) + g j * y + 2 * C0 * g j * y) := by gcongr
        _ = C0 * (3 + 2 * C0) * g j * y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right s1 h3.le
    have b4 : 3 / 4 * y ≤ (L ^ 2) ^ j * ‖d (j + 1)‖ := by linarith
    set y' := (L ^ 2) ^ (j + 1) * ‖d (j + 1)‖ with hy'
    have b5 : L ^ 2 * (3 / 4 * y) ≤ y' := by
      rw [hy', pow_succ]
      calc _ ≤ L ^ 2 * ((L ^ 2) ^ j * ‖d (j + 1)‖) := mul_le_mul_of_nonneg_left b4 (by positivity)
        _ = _ := by ring
    have L2 : 16 ≤ L ^ 2 := by nlinarith
    have b6 : 12 * y ≤ y' := by nlinarith
    have c0 : 0 < C0 := by linarith
    refine ⟨b6, ?_, ?_⟩
    · have c1 : R (j + 1) ≤ (2 * L * C0 + 3 * C0) * (g j * y) := by
        calc _ ≤ L * (2 * C0 * g j * y) + C0 * (g j * (y + y) + g j * y) := e1.trans (by gcongr)
          _ = _ := by ring
      have gp : 0 < g (j + 1) := by linarith
      have c2 : 2 * C0 * (g j / 2) * (L ^ 2 * (3 / 4 * y)) ≤ 2 * C0 * g (j + 1) * y' := by gcongr
      have c3 : (2 * L * C0 + 3 * C0) * (g j * y) ≤ 2 * C0 * (g j / 2) * (L ^ 2 * (3 / 4 * y)) := by
        have h7 : 2 * L + 3 ≤ 3 / 4 * L ^ 2 := by nlinarith
        have : 2 * L * C0 + 3 * C0 ≤ C0 * (3 / 4 * L ^ 2) := by nlinarith
        calc _ ≤ C0 * (3 / 4 * L ^ 2) * (g j * y) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
      linarith
    · have c1 : n (j + 1) ≤ 3 * C0 * (g j ^ 2 * y) := by
        calc _ ≤ 1 / 32 * (2 * C0 * g j ^ 2 * y) + C0 * g j ^ 2 * (y + y) := e2.trans (by gcongr)
          _ ≤ _ := by have : 0 ≤ C0 * (g j ^ 2 * y) := by positivity
                      linarith
      have c2 : 2 * C0 * (g j / 2) ^ 2 * (12 * y) ≤ 2 * C0 * g (j + 1) ^ 2 * y' := by gcongr
      have : 0 ≤ C0 * (g j ^ 2 * y) := by positivity
      linarith
  have all : ∀ j ≤ J, (R j ≤ 2 * C0 * g j * ((L ^ 2) ^ j * ‖d j‖) ∧ n j ≤ 2 * C0 * g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖) ∧ 0 < (L ^ 2) ^ j * ‖d j‖) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := H.g0 0 (Nat.zero_le _)
      rw [H.R0, H.n00, H.d0]; refine ⟨by positivity, by positivity, by norm_num⟩
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      obtain ⟨k1, k2, k3⟩ := key j (by omega) i
      exact ⟨k2, k3, by linarith [i.2.2]⟩
  exact fun j hj => ⟨all j hj, fun h => (key j h (all j hj)).1⟩

end Rg
