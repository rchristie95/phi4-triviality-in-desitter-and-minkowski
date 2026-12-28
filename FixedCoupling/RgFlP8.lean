import FixedCoupling.RgFlP7
/-! # Package PROD, part 8: one step in the changed variables -/
open Finset
namespace Rg
theorem flP_ex {M : ℝ} {x w : ℂ} (hw : w ≠ 0) (h : ‖x‖ ≤ M * ‖w‖) : ∃ a : ℂ, x = w * a ∧ ‖a‖ ≤ M :=
  ⟨x / w, by field_simp, by rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hw)]; exact h⟩
theorem flP_nr (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]

theorem flP_step1 (M : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {g Λ Y a4 a2 S S' τ κ a4' a2' : ℝ} {d e d' e' : ℂ}, 0 < g → 0 < Λ → 0 < Y → 1 ≤ M → g ≤ 1 → |a4| ≤ M * g →
    |a2| * Λ ≤ M * g → |S| ≤ M * Λ → |S'| ≤ M * Λ → |τ| * Λ ≤ M → |κ| ≤ M → Y = Λ * ‖d‖ → ‖e‖ ≤ M * (g * Y) →
    |a4' - (a4 - 36 * a4 ^ 2 * κ - 8 * a4 * (a2 + 6 * τ * a4) * S' + 8 * a4 * a2 * S)| ≤ M * g ^ 3 →
    |a2' - (a2 + 6 * τ * a4)| * Λ ≤ M * g ^ 2 → ‖e' - (e - 8 * a4 * (S' - S) * d)‖ ≤ M * (g ^ 2 * Y) →
    ‖d' - (d + 6 * τ * e + (-12 * a4 * κ - 4 * (a2 + 6 * τ * a4) * S' + 4 * a2 * S + 48 * τ * a4 * S) * d)‖ * Λ ≤ M * (g ^ 2 * Y) →
    ‖(e' + 8 * a4' * S' * d') - (e + 8 * a4 * S * d)‖ ≤ K * (g ^ 2 * Y) ∧
    ‖d' * (1 + 4 * a2' * S') - d * (1 + 4 * a2 * S) * (1 - 12 * a4 * κ) - 6 * τ * (e + 8 * a4 * S * d)‖ ≤ K * (g ^ 2 * ‖d‖) ∧
    |a4' * (1 + 8 * a2' * S') - a4 * (1 + 8 * a2 * S) + 36 * a4 ^ 2 * κ| ≤ K * g ^ 3 := by
  obtain ⟨K, hK, hb⟩ := flP_bds M
  refine ⟨K, hK, fun {g Λ Y a4 a2 S S' τ κ a4' a2' d e d' e'} g0 hΛ hY hM g1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 => ?_⟩
  have gC : (g : ℂ) ≠ 0 := by exact_mod_cast g0.ne'
  have ΛC : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have YC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have ng : ‖(g : ℂ)‖ = g := by rw [flP_nr, abs_of_pos g0]
  have nΛ : ‖(Λ : ℂ)‖ = Λ := by rw [flP_nr, abs_of_pos hΛ]
  have nY : ‖(Y : ℂ)‖ = Y := by rw [flP_nr, abs_of_pos hY]
  obtain ⟨α, h1, c1⟩ := flP_ex (M := M) (x := a4) gC (by rw [ng, flP_nr]; exact b1)
  obtain ⟨μ, h2, c2⟩ := flP_ex (M := M) (x := a2 * Λ) gC (by rw [ng, norm_mul, nΛ, flP_nr]; exact b2)
  obtain ⟨s, h3, c3⟩ := flP_ex (M := M) (x := S) ΛC (by rw [nΛ, flP_nr]; exact b3)
  obtain ⟨s', h4, c4⟩ := flP_ex (M := M) (x := S') ΛC (by rw [nΛ, flP_nr]; exact b4)
  obtain ⟨θ, h6, c6⟩ := flP_ex (M := M) (x := d * Λ) YC (by rw [nY, norm_mul, nΛ]; nlinarith)
  obtain ⟨ρ, h7, c7⟩ := flP_ex (M := M) (x := e) (mul_ne_zero gC YC) (by rw [norm_mul, ng, nY]; exact b8)
  obtain ⟨η4, h8, c8⟩ := flP_ex (M := M) (x := ((a4' - (a4 - 36 * a4 ^ 2 * κ - 8 * a4 * (a2 + 6 * τ * a4) * S' + 8 * a4 * a2 * S) : ℝ) : ℂ)) (pow_ne_zero 3 gC)
    (by rw [norm_pow, ng, flP_nr]; exact b9)
  obtain ⟨η2, h9, c9⟩ := flP_ex (M := M) (x := ((a2' - (a2 + 6 * τ * a4) : ℝ) : ℂ) * Λ) (pow_ne_zero 2 gC) (by rw [norm_pow, ng, norm_mul, nΛ, flP_nr]; exact b10)
  obtain ⟨ε4, h11, c11⟩ := flP_ex (M := M) (x := e' - (e - 8 * a4 * (S' - S) * d)) (mul_ne_zero (pow_ne_zero 2 gC) YC) (by rw [norm_mul, norm_pow, ng, nY]; exact b11)
  obtain ⟨ε2, h10, c10⟩ := flP_ex (M := M) (x := (d' - (d + 6 * τ * e + (-12 * a4 * κ - 4 * (a2 + 6 * τ * a4) * S' + 4 * a2 * S + 48 * τ * a4 * S) * d)) * Λ)
    (mul_ne_zero (pow_ne_zero 2 gC) YC) (by rw [norm_mul, norm_mul, norm_pow, ng, nY, nΛ]; exact b12)
  obtain ⟨A1, A2, A3⟩ := hb g α μ s s' (τ * Λ) κ θ ρ ε2 ε4 η2 η4 (by rw [ng]; linarith) c1 c2 c3 c4 (by rw [norm_mul, nΛ, flP_nr]; exact b5)
    (by rw [flP_nr]; exact b6) c6 c7 c10 c11 c9 c8
  push_cast at h8 h9
  obtain ⟨B1, B2, B3⟩ := flP_alg g Y Λ α μ s s' (τ * Λ) κ θ ρ ε2 ε4 η2 η4 ΛC (a4 := a4) (a2 := a2) (S := S) (S' := S') (τ := τ) (d := d) (e := e)
    (a4' := a4') (a2' := a2') (d' := d') (e' := e') h1 (by rw [eq_div_iff ΛC]; exact h2) h3 h4 (by field_simp) (by rw [eq_div_iff ΛC]; exact h6) h7
    (by linear_combination h8) (by field_simp; linear_combination h9) (by field_simp; linear_combination h10) (by linear_combination h11)
  refine ⟨?_, ?_, ?_⟩
  · rw [B1, norm_mul, norm_mul, norm_pow, ng, nY, mul_comm]
    exact mul_le_mul_of_nonneg_right A1 (by positivity)
  · have e1 : Y / Λ = ‖d‖ := by rw [b7]; field_simp
    rw [B2, add_sub_cancel_left, norm_mul, norm_mul, norm_div, norm_pow, ng, nY, nΛ, mul_comm, e1]
    exact mul_le_mul_of_nonneg_right A2 (by positivity)
  · have : |a4' * (1 + 8 * a2' * S') - a4 * (1 + 8 * a2 * S) + 36 * a4 ^ 2 * κ| =
        ‖(a4' : ℂ) * (1 + 8 * a2' * S') - a4 * (1 + 8 * a2 * S) + 36 * a4 ^ 2 * κ‖ := by
      rw [← flP_nr]; push_cast; rfl
    rw [this, B3, norm_mul, norm_pow, ng, mul_comm]
    exact mul_le_mul_of_nonneg_right A3 (by positivity)

/-- One step in the changed variables. -/
theorem flP_step {L C0 : ℝ} (hL : 4 ≤ L) (hC : 1 ≤ C0) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {n0 J : ℕ} {g a4 a2 S1 τ dS R n : ℕ → ℝ} {d e : ℕ → ℂ},
    flP_Seq L C0 n0 J g a4 a2 S1 τ dS R n d e → C0 * (3 + 2 * C0) * g 0 ≤ 1 / 4 → (∀ j ≤ J, |4 * a4 j - g j| ≤ g j / 4) → ∀ j < J,
    ‖(e (j + 1) + 8 * a4 (j + 1) * S1 (j + 1) * d (j + 1)) - (e j + 8 * a4 j * S1 j * d j)‖ ≤ K * (g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖)) ∧
    ‖d (j + 1) * (1 + 4 * a2 (j + 1) * S1 (j + 1)) - d j * (1 + 4 * a2 j * S1 j) * (1 - 12 * a4 j * dS j) - 6 * τ j * (e j + 8 * a4 j * S1 j * d j)‖ ≤
      K * (g j ^ 2 * ‖d j‖) ∧
    |a4 (j + 1) * (1 + 8 * a2 (j + 1) * S1 (j + 1)) - a4 j * (1 + 8 * a2 j * S1 j) + 36 * a4 j ^ 2 * dS j| ≤ K * g j ^ 3 := by
  obtain ⟨K, hK, hb⟩ := flP_step1 (C0 * (4 * C0 + 2) + C0 * L ^ 2 + 2 * C0 + 1)
  have c0 : 0 < C0 := by linarith
  have p1 : 0 ≤ C0 * (4 * C0 + 2) := by positivity
  have p2 : 0 ≤ C0 * L ^ 2 := by positivity
  refine ⟨K, hK, fun {n0 J g a4 a2 S1 τ dS R n d e} H hg hG j hj => ?_⟩
  obtain ⟨⟨r1, r2, r3⟩, -⟩ := flP_rough hL hC H hg j hj.le
  have g0 := H.g0 j hj.le
  have ga := H.anti j hj.le
  have r0 := H.Rp j hj.le
  have hΛ : 0 < (L ^ 2) ^ j := by positivity
  have s1 : C0 * (3 + 2 * C0) * g j ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ga (by positivity)).trans hg
  have g1 : g j ≤ 1 := by nlinarith
  have s2 : 2 * C0 * g j ≤ 1 := by nlinarith
  have hS' := H.hS (j + 1) hj
  rw [pow_succ] at hS'
  have m4 := H.m4 j hj
  have m2 := H.m2 j hj
  have eR := H.eR j hj.le
  have hGj := abs_le.1 (hG j hj.le)
  set Λ := (L ^ 2) ^ j with hΛd
  have a1 : R j ≤ Λ * ‖d j‖ := r1.trans (mul_le_of_le_one_left r3.le s2)
  have m0 : C0 * (g j * R j + g j ^ 2 * (Λ * ‖d j‖ + R j) + n j) ≤ C0 * (4 * C0 + 2) * (g j ^ 2 * (Λ * ‖d j‖)) := by
    calc _ ≤ C0 * (g j * (2 * C0 * g j * (Λ * ‖d j‖)) + g j ^ 2 * (Λ * ‖d j‖ + Λ * ‖d j‖) + 2 * C0 * g j ^ 2 * (Λ * ‖d j‖)) := by gcongr
      _ = _ := by ring
  have q0 : 0 < g j ^ 2 * (Λ * ‖d j‖) := by positivity
  have q1 : 0 < g j * (Λ * ‖d j‖) := by positivity
  set M := C0 * (4 * C0 + 2) + C0 * L ^ 2 + 2 * C0 + 1 with hM
  have w1 : C0 ≤ M := by linarith
  have w2 : C0 * (4 * C0 + 2) ≤ M := by linarith
  have w3 : 2 * C0 ≤ M := by linarith
  have w4 : C0 * L ^ 2 ≤ M := by linarith
  have w5 : 1 ≤ M := by linarith
  have g2 : 0 < g j ^ 2 := by positivity
  have g3 : 0 < g j ^ 3 := by positivity
  clear_value M
  refine hb g0 hΛ r3 w5 g1 ?_ ((H.h2 j hj.le).trans (by gcongr)) ((H.hS j hj.le).trans (by gcongr))
    (hS'.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right w4 hΛ.le))) ((H.hτ j hj).trans w1) ((H.hd j hj).trans w1) rfl
    (eR.trans (r1.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right w3 q1.le)))) ((H.f4 j hj).trans (by gcongr)) ((H.f2 j hj).trans (by gcongr))
    (m4.trans (m0.trans (mul_le_mul_of_nonneg_right w2 q0.le))) (m2.trans (m0.trans (mul_le_mul_of_nonneg_right w2 q0.le)))
  have : |a4 j| ≤ 1 * g j := by rw [abs_le]; constructor <;> linarith
  exact this.trans (by gcongr)
end Rg
