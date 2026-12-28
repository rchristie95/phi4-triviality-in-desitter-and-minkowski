import FixedCoupling.RgStH8k
/-!
# Package 8, file 8l: one small polymer in Map 3 (`stH_one`)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : st_Env}
/-- `x^50 ≤ K e^{x²/(2C)}`. -/
noncomputable def stH_k50 (C : ℝ) : ℝ := (Nat.factorial 25 : ℝ) * (2 * C) ^ 25
theorem stH_k50_le {C : ℝ} (hC : 1 ≤ C) (x : ℝ) : x ^ 50 ≤ stH_k50 C * Real.exp ((2 * C)⁻¹ * x ^ 2) := by
  have h := Real.pow_div_factorial_le_exp (x := (2 * C)⁻¹ * x ^ 2) (by positivity) 25
  rw [div_le_iff₀ (by positivity)] at h
  have e : x ^ 50 = (2 * C) ^ 25 * ((2 * C)⁻¹ * x ^ 2) ^ 25 := by
    rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← pow_mul]
  rw [e, stH_k50]
  calc _ ≤ (2 * C) ^ 25 * (Real.exp ((2 * C)⁻¹ * x ^ 2) * (Nat.factorial 25 : ℝ)) := by gcongr
    _ = _ := by ring
theorem stH_m3_self (V : E.Pot) (F : E.Act) (X : Finset E.Bp) {Y : Finset E.Bk} (hY : Conn E.G Y) :
    E.m3 V F X Y Y = fun φ => (∏ b ∈ st_pre X \ Y, E.fIt V b) φ * ∫ ζ, F Y (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) := by
  funext φ
  simp only [st_Env.m3, sdiff_self, bot_eq_empty, prod_empty, one_mul, ext, alg_comps_conn hY, prod_singleton, Finset.prod_apply]
theorem stH_one (hE : E.Ok) (h6f : Spec6f) {C : ℝ} (hC : 1 ≤ C) (hg : E.g ^ (1 / 50 : ℝ) ≤ (2 * C)⁻¹) {V : E.Pot} {X : Finset E.Bp} {Y : Finset E.Bk} (hY : Conn E.G Y)
    (hYc : Y.card ≤ 16) (hYX : Y.image st_up = X)
    (h4i : ∀ (B : E.Bp) (S : Finset E.Bk), S ⊆ st_pre {B} → (∀ φ, E.Tp true (∏ b ∈ S, E.fIt V b) φ ≤
      ENNReal.ofReal (C * Real.exp (-3 * E.q.κ * E.u2 S φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))) ∧ E.Tp false (∏ b ∈ S, E.fIt V b) 0 ≤ ENNReal.ofReal C)
    (h5f : ∀ φ : E.Fld, Real.exp (C⁻¹ * ∑ B ∈ X, E.PB B φ ^ 2) * Real.exp (-3 * E.q.κ * E.u2 (st_pre X \ Y) φ) * E.R true 4 Y φ ≤ C ^ X.card * E.Rp true (1 / 2) X φ)
    {M : Bool → ℝ} (M0 : ∀ s, 0 ≤ M s) {F : E.Act} (hS : ContDiff ℝ ∞ (fun φ => ∫ ζ, F Y (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)))
    (hF : ∀ s φ, (s = false → φ = 0) → E.Tp s (fun φ => ∫ ζ, F Y (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ ENNReal.ofReal (M s * stH_U E s Y φ) * ENNReal.ofReal C) (s : Bool) :
    ContDiff ℝ ∞ (E.m3 V F X Y Y) ∧ E.Bdp s (stH_k50 C * C ^ 33 * M s) (1 / 2) X (E.m3 V F X Y Y) := by
  have sP : ContDiff ℝ ∞ (∏ b ∈ st_pre X \ Y, E.fIt V b) := stG_prod_smooth _ fun b _ => stG_It_smooth h6f hE V b
  have hX16 : X.card ≤ 16 := hYX ▸ card_image_le.trans hYc
  have C0 : 0 < C := by linarith
  have m0 := M0 s
  have hp : ∀ n ≤ 16, C ^ n ≤ C ^ 16 := fun n hn => pow_le_pow_right₀ hC hn
  rw [stH_m3_self V F X hY]
  refine ⟨sP.mul hS, stG_Bdp.2 fun φ h0 => (norm_T_mul_le _ sP hS φ).trans ((mul_le_mul_right (hF s φ h0) _).trans ?_)⟩
  have U0 := stH_U_nn s Y φ
  rw [← ENNReal.ofReal_mul (by positivity)]
  have k1 : 1 ≤ stH_k50 C := by
    unfold stH_k50
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero 25)) (one_le_pow₀ (by linarith))
  cases s
  · obtain rfl := h0 rfl
    have p1 := stG_It_pre h6f hE V X Y false 0 (m := fun _ => C) (fun _ => by linarith) fun B => (h4i B _ sdiff_subset).2
    rw [prod_const] at p1
    refine (mul_le_mul_left p1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have eU : stH_U E false Y 0 = 1 := by unfold stH_U st_Env.php; simp
    rw [eU]; simp only [stG_wR, Bool.false_eq_true, ite_false, mul_one]
    calc C ^ X.card * (M false * C) ≤ C ^ 16 * (M false * C) := by gcongr
      _ = 1 * C ^ 17 * M false := by ring
      _ ≤ stH_k50 C * C ^ 33 * M false := by first | (gcongr; done) | (gcongr; norm_num)
  · set P := ∑ B ∈ X, E.PB B φ ^ 2 with hP
    have p1 := stG_It_pre h6f hE V X Y true φ (m := fun B => C * Real.exp (-3 * E.q.κ * E.u2 (st_pre {B} \ Y) φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))
      (fun _ => by positivity) fun B => (h4i B _ sdiff_subset).1 φ
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← Real.exp_sum, ← Real.exp_sum, ← mul_sum, ← mul_sum, stG_u2_sum hE] at p1
    refine (mul_le_mul_left p1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [stG_wR, ite_true]
    set D₁ := Real.exp (-3 * E.q.κ * E.u2 (st_pre X \ Y) φ)
    have R0 := (stG_R_pos E true 4 Y φ).le
    have Rp0 := (stG_Rp_pos E true (1 / 2) X φ).le
    obtain ⟨b, hb⟩ := alg_Conn.nonempty hY
    have hBX : st_up b ∈ X := hYX ▸ mem_image_of_mem _ hb
    have n0 : 0 ≤ E.php true (st_sq Y) φ := apply_nonneg _ _
    have a1 : (1 + E.php true (st_sq Y) φ) ^ 50 ≤ stH_k50 C * Real.exp ((2 * C)⁻¹ * P) := by
      have h1 : 1 + E.php true (st_sq Y) φ ≤ E.PB (st_up b) φ := by
        have := sob_PhiY_mono (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (stH_sq_nb hE hY hYc hb) φ
        unfold st_Env.PB st_Env.php; linarith
      refine (pow_le_pow_left₀ (by linarith) h1 50).trans ((stH_k50_le hC _).trans ?_)
      have h2 : E.PB (st_up b) φ ^ 2 ≤ P := single_le_sum (f := fun B => E.PB B φ ^ 2) (fun _ _ => sq_nonneg _) hBX
      have k0 : 0 ≤ stH_k50 C := by linarith
      gcongr
    have P0 : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
    have a2 : Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp ((2 * C)⁻¹ * P) ≤ Real.exp (C⁻¹ * P) := by
      rw [← Real.exp_add, ← add_mul]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ P0)
      calc _ ≤ (2 * C)⁻¹ + (2 * C)⁻¹ := by linarith
        _ = _ := by field_simp; norm_num
    have k0 : 0 ≤ stH_k50 C := by linarith
    unfold stH_U
    simp only [ite_true]
    calc _ = C ^ X.card * D₁ * Real.exp (E.g ^ (1 / 50 : ℝ) * P) * (M true * ((1 + E.php true (st_sq Y) φ) ^ 50 * E.R true 4 Y φ) * C) := by ring
      _ ≤ C ^ X.card * D₁ * Real.exp (E.g ^ (1 / 50 : ℝ) * P) * (M true * ((stH_k50 C * Real.exp ((2 * C)⁻¹ * P)) * E.R true 4 Y φ) * C) := by gcongr
      _ = C ^ X.card * C * stH_k50 C * M true * ((Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp ((2 * C)⁻¹ * P)) * D₁ * E.R true 4 Y φ) := by ring
      _ ≤ C ^ X.card * C * stH_k50 C * M true * (Real.exp (C⁻¹ * P) * D₁ * E.R true 4 Y φ) := by gcongr
      _ ≤ C ^ X.card * C * stH_k50 C * M true * (C ^ X.card * E.Rp true (1 / 2) X φ) := mul_le_mul_of_nonneg_left (h5f φ) (by positivity)
      _ ≤ C ^ 16 * C * stH_k50 C * M true * (C ^ 16 * E.Rp true (1 / 2) X φ) := by gcongr <;> exact hp _ hX16
      _ = _ := by ring
end Rg
