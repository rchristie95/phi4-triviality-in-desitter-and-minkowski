import FixedCoupling.RgBbs9
/-!
# Package C14, part 3: rough bounds imply the bounds of the domain

`crL_apri`: a sequence with `|x_j - g_j| ≤ C w_j`, `|z_j|, |μ_j| ≤ C g_j` that satisfies the triangular recursion up to `O(g_j³)` lies in the domain
of the flow theorem.
-/
open Finset Filter Topology
set_option linter.unusedVariables false
namespace Rg
section
variable {c : bbs_Coef} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ}

theorem crL_apri (h : bbs_Hyp c ⊤ B cc N T g zb mb) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) {U : ℕ → ℝ × ℝ × ℝ}
    (a1 : ∀ j, |(U j).1 - g j| ≤ C * bbs_w g j) (a2 : ∀ j, |(U j).2.1| ≤ C * g j) (a3 : ∀ j, |(U j).2.2| ≤ C * g j)
    (r : ∀ j, ‖U (j + 1) - bbs_phi c j (U j)‖ ≤ M * bbs_u ⊤ g (j + 1)) :
    bbs_VDom ⊤ g zb mb (C + (2 / cc + N + 2) * (T * (C * (2 + C)) + M) + (c.Λ * c.γ * B * C ^ 2 + T * C + T * (C * (2 + C)) +
      T * (C ^ 2 + (2 / cc + N + 2) * (T * (C * (2 + C)) + M)) + M)) U := by
  have T0 := h.T0; have B0 := h.A1.B0; have c0 := h.A1.c0; have hγ := h.hγ
  have L0 : 0 ≤ c.Λ := by linarith [h.hΛ]
  have gp := bbs_gp h
  have wp := fun j => (bbs_w_pos h j).le
  have g1 : ∀ j, g j ≤ 1 := flow_g_le_one h.rc
  have wg : ∀ j, bbs_w g j ≤ g j := bbs_w_le h
  have gl : Tendsto g atTop (𝓝 0) := by simpa [flow_chi_top] using flow_chi_g_tendsto h.A1 h.rc
  have lg := bbs_lg h
  -- the rest
  have ru : ∀ j, M * bbs_u ⊤ g (j + 1) ≤ M * (g j * bbs_w g j) := fun j => by
    have := bbs_u_anti h j
    refine mul_le_mul_of_nonneg_left (this.trans ?_) hM
    have e : bbs_u ⊤ g j = g j * g j ^ 2 := by simp only [bbs_u, flow_chi_top]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (bbs_g2_le_w h j) (gp j).le
  have sq : ∀ j, |(U j).1 ^ 2 - g j ^ 2| ≤ C * (2 + C) * (g j * bbs_w g j) := fun j => by
    have e : (U j).1 ^ 2 - g j ^ 2 = ((U j).1 - g j) * (2 * g j + ((U j).1 - g j)) := by ring
    rw [e, abs_mul]
    have b : |2 * g j + ((U j).1 - g j)| ≤ (2 + C) * g j := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by linarith [gp j] : 0 < 2 * g j)]
      have := (a1 j).trans (mul_le_mul_of_nonneg_left (wg j) hC)
      linarith
    calc _ ≤ (C * bbs_w g j) * ((2 + C) * g j) := mul_le_mul (a1 j) b (abs_nonneg _) (mul_nonneg hC (wp j))
      _ = _ := by ring
  set S := T * (C * (2 + C)) + M with hS
  have S0 : 0 ≤ S := by positivity
  set A := (2 / cc + N + 2) * S with hA
  have A0 : 0 ≤ A := by positivity
  have θT : ∀ l, |c.θ l| ≤ T := fun l => by simpa [flow_chi_top] using h.hθ l
  have ηT : ∀ l, |c.η l| ≤ T := fun l => by simpa [flow_chi_top] using h.hη l
  have ξT : ∀ l, |c.ξ l| ≤ T := fun l => by simpa [flow_chi_top] using h.hξ l
  have πT : ∀ l, |c.π l| ≤ T := fun l => by simpa [flow_chi_top] using h.hπ l
  -- the coordinate `z`
  have zs : ∀ j, |((U (j + 1)).2.1 - zb (j + 1)) - ((U j).2.1 - zb j)| ≤ S * (g j * bbs_w g j) := fun j => by
    have e1 : |(U (j + 1)).2.1 - ((U j).2.1 - c.θ j * (U j).1 ^ 2)| ≤ M * bbs_u ⊤ g (j + 1) :=
      ((norm_fst_le (U (j + 1) - bbs_phi c j (U j)).2).trans (norm_snd_le _)).trans (r j)
    have e2 : |c.θ j * ((U j).1 ^ 2 - g j ^ 2)| ≤ T * (C * (2 + C) * (g j * bbs_w g j)) := by
      rw [abs_mul]; exact mul_le_mul (θT j) (sq j) (abs_nonneg _) T0
    rw [h.zr, show ((U (j + 1)).2.1 - (zb j - c.θ j * g j ^ 2)) - ((U j).2.1 - zb j) =
      ((U (j + 1)).2.1 - ((U j).2.1 - c.θ j * (U j).1 ^ 2)) - c.θ j * ((U j).1 ^ 2 - g j ^ 2) by ring]
    refine (abs_sub _ _).trans ?_
    have := ru j
    calc _ ≤ M * (g j * bbs_w g j) + T * (C * (2 + C) * (g j * bbs_w g j)) := by linarith
      _ = _ := by rw [hS]; ring
  have zt : Tendsto (fun j => (U j).2.1 - zb j) atTop (𝓝 0) := by
    have : Tendsto (fun j => (U j).2.1) atTop (𝓝 0) := squeeze_zero_norm a2 (by simpa using gl.const_mul C)
    simpa using this.sub h.zl
  have zb1 : ∀ j, |(U j).2.1 - zb j| ≤ A * bbs_w g j := fun j => by
    have key : ∀ n, |(U j).2.1 - zb j| ≤ |(U (j + n)).2.1 - zb (j + n)| + S * ∑ l ∈ Ico j (j + n), flow_chi ⊤ l * (g l ^ (1 + 2) * |Real.log (g l)| ^ 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have e := zs (j + n)
        rw [abs_sub_comm] at e
        have e3 := abs_sub_abs_le_abs_sub ((U (j + n)).2.1 - zb (j + n)) ((U (j + n + 1)).2.1 - zb (j + n + 1))
        rw [← add_assoc, sum_Ico_succ_top (by omega), mul_add]
        have e4 : flow_chi ⊤ (j + n) * (g (j + n) ^ (1 + 2) * |Real.log (g (j + n))| ^ 1) = g (j + n) * bbs_w g (j + n) := by
          simp only [flow_chi_top, bbs_w]; ring
        rw [e4]; linarith
    have key2 : ∀ n, |(U j).2.1 - zb j| ≤ |(U (j + n)).2.1 - zb (j + n)| + A * bbs_w g j := fun n => by
      refine (key n).trans (add_le_add_right ?_ _)
      have := flow_sum_ge2 h.A1 h.rc 1 1 (h.e4.trans (Real.exp_le_exp.2 (by norm_num))) (Nat.le_add_right j n)
      refine (mul_le_mul_of_nonneg_left this S0).trans (le_of_eq ?_)
      simp only [flow_chi_top, bbs_w, hA]; ring
    have l1 : Tendsto (fun n => |(U (j + n)).2.1 - zb (j + n)| + A * bbs_w g j) atTop (𝓝 (0 + A * bbs_w g j)) := by
      have := (zt.comp (tendsto_add_atTop_nat j)).abs
      rw [abs_zero] at this
      exact (this.congr fun n => by simp [add_comm]).add_const _
    simpa using ge_of_tendsto' l1 key2
  -- the coordinate `μ`
  set S2 := c.Λ * c.γ * B * C ^ 2 + T * C + T * (C * (2 + C)) + T * (C ^ 2 + A) + M with hS2
  have S20 : 0 ≤ S2 := by positivity
  have ms : ∀ j, 2 * |(U j).2.2 - mb j| ≤ |(U (j + 1)).2.2 - mb (j + 1)| + S2 * bbs_w g j := fun j => by
    have w0 := wp j
    have g0 := gp j
    have e1 : |(U (j + 1)).2.2 - (c.Λ * (U j).2.2 * (1 - c.γ * c.β j * (U j).1) + c.η j * (U j).1 - c.ξ j * (U j).1 ^ 2 - c.π j * (U j).1 * (U j).2.1)| ≤
        M * bbs_w g j := by
      refine (((norm_snd_le (U (j + 1) - bbs_phi c j (U j)).2).trans (norm_snd_le _)).trans (r j)).trans ((ru j).trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left w0 (g1 j)) hM
    have βB : |c.β j| ≤ B := by rw [abs_of_nonneg (h.A1.nonneg j)]; simpa [flow_chi_top] using h.A1.le j
    have b1 : |c.Λ * c.γ * c.β j * ((U j).1 - g j) * (U j).2.2| ≤ c.Λ * c.γ * B * C ^ 2 * bbs_w g j := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg L0 hγ)]
      have : |(U j).2.2| ≤ C := (a3 j).trans (mul_le_of_le_one_right hC (g1 j))
      calc _ ≤ c.Λ * c.γ * B * (C * bbs_w g j) * C := by gcongr; exact a1 j
        _ = _ := by ring
    have b2 : |c.η j * ((U j).1 - g j)| ≤ T * C * bbs_w g j := by
      rw [abs_mul]
      calc _ ≤ T * (C * bbs_w g j) := mul_le_mul (ηT j) (a1 j) (abs_nonneg _) T0
        _ = _ := by ring
    have b3 : |c.ξ j * ((U j).1 ^ 2 - g j ^ 2)| ≤ T * (C * (2 + C)) * bbs_w g j := by
      rw [abs_mul]
      calc _ ≤ T * (C * (2 + C) * (g j * bbs_w g j)) := mul_le_mul (ξT j) (sq j) (abs_nonneg _) T0
        _ ≤ T * (C * (2 + C) * (1 * bbs_w g j)) := by gcongr; exact g1 j
        _ = _ := by ring
    have b4 : |c.π j * (((U j).1 - g j) * (U j).2.1 + g j * ((U j).2.1 - zb j))| ≤ T * (C ^ 2 + A) * bbs_w g j := by
      rw [abs_mul]
      have : |((U j).1 - g j) * (U j).2.1 + g j * ((U j).2.1 - zb j)| ≤ (C ^ 2 + A) * bbs_w g j := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos g0]
        have q1 : |(U j).2.1| ≤ C := (a2 j).trans (mul_le_of_le_one_right hC (g1 j))
        calc _ ≤ (C * bbs_w g j) * C + 1 * (A * bbs_w g j) :=
              add_le_add (mul_le_mul (a1 j) q1 (abs_nonneg _) (by positivity)) (mul_le_mul (g1 j) (zb1 j) (abs_nonneg _) zero_le_one)
          _ = _ := by ring
      calc _ ≤ T * ((C ^ 2 + A) * bbs_w g j) := mul_le_mul (πT j) this (abs_nonneg _) T0
        _ = _ := by ring
    have la := bbs_lam h j
    set lm := c.Λ * (1 - c.γ * (c.β j * g j)) with hlm
    have id : lm * ((U j).2.2 - mb j) = ((U (j + 1)).2.2 - mb (j + 1)) -
        ((U (j + 1)).2.2 - (c.Λ * (U j).2.2 * (1 - c.γ * c.β j * (U j).1) + c.η j * (U j).1 - c.ξ j * (U j).1 ^ 2 - c.π j * (U j).1 * (U j).2.1)) +
        c.Λ * c.γ * c.β j * ((U j).1 - g j) * (U j).2.2 - c.η j * ((U j).1 - g j) + c.ξ j * ((U j).1 ^ 2 - g j ^ 2) +
        c.π j * (((U j).1 - g j) * (U j).2.1 + g j * ((U j).2.1 - zb j)) := by rw [h.mr, hlm]; ring
    have b5 : |lm * ((U j).2.2 - mb j)| ≤ |(U (j + 1)).2.2 - mb (j + 1)| + S2 * bbs_w g j := by
      rw [id]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add_right e1 _)) b1)) b2)) b3)) b4).trans (le_of_eq ?_))
      rw [hS2]; ring
    rw [abs_mul, abs_of_pos (by linarith)] at b5
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans b5
  have mt : Tendsto (fun j => (U j).2.2 - mb j) atTop (𝓝 0) := by
    have : Tendsto (fun j => (U j).2.2) atTop (𝓝 0) := squeeze_zero_norm a3 (by simpa using gl.const_mul C)
    simpa using this.sub h.ml
  have mb1 : ∀ j, |(U j).2.2 - mb j| ≤ S2 * bbs_w g j := fun j => by
    have key : ∀ n, |(U j).2.2 - mb j| ≤ |(U (j + n)).2.2 - mb (j + n)| + S2 * bbs_w g j := by
      have : ∀ n, 2 ^ n * |(U j).2.2 - mb j| ≤ |(U (j + n)).2.2 - mb (j + n)| + (2 ^ n - 1) * (S2 * bbs_w g j) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          have e := ms (j + n)
          have w' := mul_le_mul_of_nonneg_left (bbs_w_anti h (Nat.le_add_right j n)) S20
          rw [← add_assoc, pow_succ]
          linarith
      intro n
      have e := this n
      have p : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have q : 0 ≤ S2 * bbs_w g j := mul_nonneg S20 (wp j)
      by_contra hc; push Not at hc
      nlinarith [abs_nonneg ((U (j + n)).2.2 - mb (j + n))]
    have l1 : Tendsto (fun n => |(U (j + n)).2.2 - mb (j + n)| + S2 * bbs_w g j) atTop (𝓝 (0 + S2 * bbs_w g j)) := by
      have := (mt.comp (tendsto_add_atTop_nat j)).abs
      rw [abs_zero] at this
      exact (this.congr fun n => by simp [add_comm]).add_const _
    simpa using ge_of_tendsto' l1 key
  intro j
  have w0 := wp j
  simp only [flow_chi_top, one_mul]
  exact ⟨(a1 j).trans (mul_le_mul_of_nonneg_right (by linarith) w0), (zb1 j).trans (mul_le_mul_of_nonneg_right (by linarith) w0),
    (mb1 j).trans (mul_le_mul_of_nonneg_right (by linarith) w0)⟩
end
end Rg
