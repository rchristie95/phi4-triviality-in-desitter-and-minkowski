import FixedCoupling.RgStG3b
/-!
# Package 7: 7d, first part. Powers of `δV` against the interpolated exponential
`stG_d` is `δV(b) = V̂(b)(φ+ζ) - U(b)(φ)`, `stG_ex … t` is `e^{-V_t(b)}`, `V_t = (1-t)U + tθV̂`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

noncomputable def stG_d (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ ψ : E.Fld) : ℂ := st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ
noncomputable def stG_ex (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) (t : ℝ) (ψ : E.Fld) : ℂ :=
  Complex.exp (-((1 - t : ℝ) * st_Vb (E.fU A) b ψ + (t : ℂ) * st_Vb A b (ψ + ζ)))
/-- The regulator at `φ + tζ` at `𝔥`, `1` at `ℓ`. -/
noncomputable def stG_RR (E : st_Env) (s : Bool) (b : E.Bk) (φ ζ : E.Fld) (t : unitInterval) : ℝ := if s then E.R true 1 {b} (φ + (t : ℝ) • ζ) else 1

theorem stG_d_smooth (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) : ContDiff ℝ ∞ (stG_d E A b ζ) :=
  ((stG_Vb_smooth A b).comp (contDiff_id.add contDiff_const)).sub (stG_Vb_smooth _ b)
theorem stG_ex_smooth (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) (t : ℝ) : ContDiff ℝ ∞ (stG_ex E A b ζ t) :=
  Complex.contDiff_exp.comp ((contDiff_const.mul (stG_Vb_smooth _ b)).add (contDiff_const.mul ((stG_Vb_smooth A b).comp (contDiff_id.add contDiff_const)))).neg

theorem stG_RR0 (E : st_Env) (s : Bool) (b : E.Bk) (φ ζ : E.Fld) (t) : 0 ≤ stG_RR E s b φ ζ t := by
  unfold stG_RR; split_ifs
  · exact (stG_R_pos E true 1 {b} _).le
  · exact zero_le_one

/-- `(1+x)^k ≤ K_k e^{x²/2}`. -/
theorem stG_pow_half (k : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ k ≤ K * Real.exp (1 / 2 * x ^ 2) := by
  refine ⟨k.factorial * 4 ^ k * Real.exp (1 / 2), ?_, fun x hx => ?_⟩
  · have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) (Real.one_le_exp (by norm_num))
  · have h := stG_pow_exp (η := 1 / 4) (by norm_num) k (1 + x)
    rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num] at h
    refine (pow_le_pow_right₀ (by linarith) (by omega : k ≤ 2 * k)).trans (h.trans ?_)
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    have : 1 / 4 * (1 + x) ^ 2 ≤ 1 / 2 + 1 / 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    gcongr

/-- The factors of `E.Sup` absorb powers of the noise. -/
theorem stG_Sv_abs (k : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ E : st_Env, E.g ^ (1 / 4 : ℝ) ≤ 1 / 2 → ∀ (s : Bool) (b : E.Bk) (φ ζ : E.Fld) (t : unitInterval),
    stG_RR E s b φ ζ t * (Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ k) ≤ K * stG_Sv E s b φ ζ t := by
  obtain ⟨K, K1, h⟩ := stG_pow_half k
  refine ⟨K, K1, fun E hg s b φ ζ t => ?_⟩
  have n0 := stG_nz0 E E.j b ζ
  have n1 := stG_nz0 E (E.j + 1) b ζ
  have R0 := stG_RR0 E s b φ ζ t
  have h1 : (1 : ℝ) ≤ (1 + E.nz (E.j + 1) b ζ) ^ (6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : (1 : ℝ) ≤ (1 + E.nz E.j b ζ) ^ (6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h3 : Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ k ≤ K * Real.exp (1 * E.nz E.j b ζ ^ 2) := by
    calc _ ≤ Real.exp (1 / 2 * E.nz E.j b ζ ^ 2) * (K * Real.exp (1 / 2 * E.nz E.j b ζ ^ 2)) := by gcongr; exact h _ n0
      _ = K * (Real.exp (1 / 2 * E.nz E.j b ζ ^ 2) * Real.exp (1 / 2 * E.nz E.j b ζ ^ 2)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have e : stG_Sv E s b φ ζ t = stG_RR E s b φ ζ t * Real.exp (1 * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (6 : ℝ) * (1 + E.nz (E.j + 1) b ζ) ^ (6 : ℝ) := rfl
  rw [e]
  calc _ ≤ stG_RR E s b φ ζ t * (K * Real.exp (1 * E.nz E.j b ζ ^ 2)) := by gcongr
    _ = K * (stG_RR E s b φ ζ t * Real.exp (1 * E.nz E.j b ζ ^ 2) * 1 * 1) := by ring
    _ ≤ _ := by gcongr

theorem stG_T_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (φ : E) :
    norm_T p (fun ψ => F ψ ^ n) φ ≤ norm_T p F φ ^ n := by
  have := norm_T_prod_le p (range n) (F := fun _ => F) (fun _ _ => hF) φ
  simpa using this

/-- **`δV^n e^{-V_t}`**, `n ≤ 3`, in a norm `p` weaker than that of scale `j`. -/
theorem stG_core (h4c : Spec4c) (h4d : Spec4d) (h4g : Spec4g) :
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (b : E.Bk) (ζ : E.Fld) (p : Seminorm ℝ E.Fld) (s : Bool),
      (∀ (F : E.Fn) φ, norm_T p F φ ≤ E.T' s F φ) → ∀ φ : E.Fld, (s = false → φ = 0) → ∀ (t : unitInterval) (n : ℕ), n ≤ 3 →
      norm_T p (fun ψ => stG_d E A b ζ ψ ^ n * stG_ex E A b ζ t ψ) φ ≤ ENNReal.ofReal (C * E.ep s ^ n * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) *
        (stG_RR E s b φ ζ t * (Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (4 * n)))) := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => C ^ 4) (fun _ _ _ _ _ _ _ _ C h => one_le_pow₀ h) ?_
    (st_lvl1_and (st_lvl01 (st_lvl0_and h4d (st_lvl0_and (h4c 0) (st_lvl0_and (h4c 4) (st_lvl0_and (h4c 8) (h4c 12)))))) h4g)
  rintro E hE C hC ⟨⟨D, d, d', ⟨C₄, c4, c4', f4d⟩, D₁, d1, d1', ⟨B₀, b0, b0', g0'⟩, D₂, d2, d2', ⟨B₁, b1, b1', g1'⟩, D₃, d3, d3', ⟨B₂, b2, b2', g2'⟩, B₃, b3, b3', g3'⟩, C₈, c8, c8', f4g⟩
    γ A hA b ζ p s hp φ hφ t n hn
  have k4 : C₄ ≤ C := c4'.trans d'
  have m1 : D₁ ≤ C := d1'.trans d'
  have m2 : D₂ ≤ C := d2'.trans m1
  have m3 : D₃ ≤ C := d3'.trans m2
  have hC0 : 0 < C := by linarith
  have g0 := hE.g0; have g1 := hE.g1
  have g12 : E.g ^ (1 / 2 : ℝ) ≤ E.g ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge g0 g1 (by norm_num)
  have ep0 := (stG_ep_pos hE s).le
  have n0 := stG_nz0 E E.j b ζ
  have cc : C ^ n * C ≤ C ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hC (by omega)
  have sd := stG_d_smooth E A b ζ
  have se := stG_ex_smooth E A b ζ t
  refine (hp _ _).trans ((norm_T_mul_le _ (sd.pow n) se φ).trans ((mul_le_mul_left (stG_T_pow _ sd n φ) _).trans ?_))
  cases s
  · rw [hφ rfl]
    refine (mul_le_mul' (pow_le_pow_left₀ zero_le (f4g γ A hA b ζ).2 n) (f4d _ _ hA.u hA.a b ζ t)).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [stG_RR, Bool.false_eq_true, ite_false, one_mul]
    calc _ = (C₈ ^ n * C₄) * E.ep false ^ n * 1 * (Real.exp (E.g ^ (1 / 2 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (4 * n)) := by rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ C ^ 4 * E.ep false ^ n * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.pf b 0 ^ 2) * (Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (4 * n)) := by
        have h1 : C₈ ^ n * C₄ ≤ C ^ 4 := (by gcongr : C₈ ^ n * C₄ ≤ C ^ n * C).trans cc
        have h2 : (1 : ℝ) ≤ Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.pf b 0 ^ 2) := Real.one_le_exp (by positivity)
        gcongr
  · have k : ENNReal.ofReal (E.pb b (φ + (t : ℝ) • ζ) ^ (4 * n)) * E.T' true (stG_ex E A b ζ t) φ ≤
        ENNReal.ofReal (C * E.R true 1 {b} (φ + (t : ℝ) • ζ) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2)) := by
      have R0 := (stG_R_pos E true 1 {b} (φ + (t : ℝ) • ζ)).le
      have up : ∀ B : ℝ, B ≤ C → ENNReal.ofReal (B * E.R true 1 {b} (φ + (t : ℝ) • ζ) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2)) ≤
          ENNReal.ofReal (C * E.R true 1 {b} (φ + (t : ℝ) • ζ) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2)) := fun B h => by gcongr
      interval_cases n
      · exact (g0' _ _ hA.u hA.a b φ ζ t).trans (up _ (b0'.trans m1))
      · exact (g1' _ _ hA.u hA.a b φ ζ t).trans (up _ (b1'.trans m2))
      · exact (g2' _ _ hA.u hA.a b φ ζ t).trans (up _ (b2'.trans m3))
      · exact (g3' _ _ hA.u hA.a b φ ζ t).trans (up _ (b3'.trans m3))
    have pb0 : 0 ≤ E.pb b (φ + (t : ℝ) • ζ) := by
      unfold pb lat_p lat_avg4; positivity
    have pf0 := sq_nonneg (E.pf b φ)
    set M := C₈ * E.ep true * (1 + E.nz E.j b ζ) ^ 4 * Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2) with hM
    have M0 : 0 ≤ M := by positivity
    have k' : E.T' true (stG_d E A b ζ) φ ≤ ENNReal.ofReal (M * E.pb b (φ + (t : ℝ) • ζ) ^ 4) :=
      LE.le.trans ((f4g γ A hA b ζ).1 φ t) (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hM]; ring)))
    refine (mul_le_mul_left (pow_le_pow_left₀ zero_le k' n) _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← pow_mul, ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine (mul_le_mul_right k _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have R0 := (stG_R_pos E true 1 {b} (φ + (t : ℝ) • ζ)).le
    have hu : Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2) ^ n * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) ≤ Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
      have h1 : E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2 ≤ E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2 := mul_le_mul_of_nonneg_right g12 pf0
      have h2 : 0 ≤ E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2 := by positivity
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hn' h2]
    simp only [stG_RR, ite_true]
    calc _ = (C₈ ^ n * C) * E.ep true ^ n * (Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2) ^ n * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2)) *
          (E.R true 1 {b} (φ + (t : ℝ) • ζ) * (Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (4 * n))) := by
          rw [hM, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ _ := by
          have h1 : C₈ ^ n * C ≤ C ^ 4 := (by gcongr : C₈ ^ n * C ≤ C ^ n * C).trans cc
          gcongr
end Rg
