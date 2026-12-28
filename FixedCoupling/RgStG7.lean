import FixedCoupling.RgStG6b
/-!
# Package 7: 7d. From a pointwise bound in the noise to a bound of a term of Map 3 with at most two blocks
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_Z0 (E : st_Env) (b : E.Bk) (φ : E.Fld) : 0 ≤ stG_Z E b φ := by
  have : 0 ≤ norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 (st_up b)) φ := apply_nonneg _ _
  unfold stG_Z PB; positivity
theorem stG_Z_cont (E : st_Env) (b : E.Bk) : Continuous (stG_Z E b) := by
  have h : Continuous (E.PB (st_up b)) := by
    have : E.PB (st_up b) = fun φ => 1 + E.php true (st_nb 15 (st_up b)) φ := by funext φ; exact stG_PB_eq E _ φ
    rw [this]; have := stG_php_cont E true (st_nb 15 (st_up b)); fun_prop
  unfold stG_Z; fun_prop
theorem stG_Z_le {E : st_Env} {η : ℝ} (hη : 0 < η) (h : 4 * E.g ^ (1 / 4 : ℝ) ≤ η) (b : E.Bk) (φ : E.Fld) :
    stG_Z E b φ ≤ (Nat.factorial 9 : ℝ) * η⁻¹ ^ 9 * Real.exp (2 * η * E.PB (st_up b) φ ^ 2) := by
  have h1 := stG_pow_exp hη 9 (E.PB (st_up b) φ)
  unfold stG_Z
  calc _ ≤ (Nat.factorial 9 : ℝ) * η⁻¹ ^ 9 * Real.exp (η * E.PB (st_up b) φ ^ 2) * Real.exp (η * E.PB (st_up b) φ ^ 2) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem stG_sup_eq (E : st_Env) (Y : Finset E.Bk) (φ ζ : E.Fld) : ∏ b ∈ Y, ⨆ t, ENNReal.ofReal (stG_Sv E true b φ ζ t) ≤ E.Sup 1 6 Y φ ζ := by
  refine (stG_prod_iSup _ _).trans (iSup_mono fun t => ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun b _ => stG_Sv0 _ _ _ _ _ _]
  simp only [stG_Sv, ite_true]; exact le_rfl

set_option maxHeartbeats 800000 in
/-- **From the integrand to the term of Map 3**, `|Y| ≤ 2`. -/
theorem stG_int (h4i : Spec4i) (h5a : Spec5a) (h5b : Spec5b) (h5c : Spec5c) (h5f : Spec5f) (h6f : Spec6f) :
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (X : Finset E.Bp) (Y : Finset E.Bk), Y.image st_up = X → Y.card ≤ 2 →
      ∀ (H : E.Fld → E.Fld → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => H p.1 p.2) →
      (∀ φ ζ, E.T' true (fun ψ => H ψ ζ) φ ≤ ENNReal.ofReal (M * ∏ b ∈ Y, stG_Z E b φ) * ∏ b ∈ Y, ⨆ t, ENNReal.ofReal (stG_Sv E true b φ ζ t)) →
      (∀ φ, Integrable (fun ζ => H φ (WithLp.ofLp ζ)) (st_P E.Γ)) ∧ ContDiff ℝ ∞ (fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b φ) * ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) ∧
      ∀ (s : Bool) (D : ℝ), 0 ≤ D →
        (∀ φ ζ, (s = false → φ = 0) → E.Tp s (fun ψ => H ψ ζ) φ ≤ ENNReal.ofReal (D * ∏ b ∈ Y, stG_Z E b φ) * ∏ b ∈ Y, ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t)) →
        E.Bdp s (C * D) (1 / 2) X (fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b φ) * ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) := by
  have a0 := st_lvl01 (st_lvl0_and h4i (st_lvl0_and (h5a 1 6 le_rfl (by norm_num)) (st_lvl0_and (h5b 1 6 zero_le_one (by norm_num)) (st_lvl0_and (h5c 1 6 le_rfl (by norm_num)) (h5f (8 * 1) (by norm_num))))))
  have a1 := stG_gpow (fun C _ => 2 * C) (fun C _ h => by positivity) (x := 1 / 50) (by norm_num) (stG_gpow (fun C _ => 32 * C) (fun C _ h => by positivity) (x := 1 / 4) (by norm_num) (stG_gB a0))
  have one : ∀ C : ℝ, 1 ≤ C → 1 ≤ (Nat.factorial 9 : ℝ) * (8 * C) ^ 9 := fun C h => by
    have h1 : (1 : ℝ) ≤ Nat.factorial 9 := by exact_mod_cast Nat.factorial_pos 9
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by linarith))
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => Real.exp 4 * C ^ 6 * ((Nat.factorial 9 : ℝ) * (8 * C) ^ 9) ^ 2) (fun _ _ _ _ _ _ _ _ C h =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ h)) (one_le_pow₀ (one C h))) ?_ a1
  rintro E hE C hC ⟨⟨⟨⟨⟨C₁, c1, c1', f4i⟩, C₂, c2, c2', ⟨C₃, c3, c3', f5a⟩, C₄, c4, c4', ⟨C₅, c5, c5', f5b⟩, C₆, c6, c6', ⟨_, _, _, f5c⟩, C₇, c7, c7', f5f⟩,
    hB, hg⟩, hg1⟩, hg2⟩ γ A hA X Y hY hcY H M hM sH hT
  clear a0 a1
  have hC0 : 0 < C := by linarith
  have k3 : C₃ ≤ C := c3'.trans c2'
  have k5 : C₅ ≤ C := c5'.trans (c4'.trans c2')
  have k7 : C₇ ≤ C := c7'.trans (c6'.trans (c4'.trans c2'))
  have hcX : X.card ≤ 2 := by rw [← hY]; exact card_image_le.trans hcY
  have Z0 : ∀ φ, 0 ≤ ∏ b ∈ Y, stG_Z E b φ := fun φ => prod_nonneg fun b _ => stG_Z0 E b φ
  obtain ⟨i1, sI, bI⟩ := f5c Y (fun φ => M * ∏ b ∈ Y, stG_Z E b φ) H (continuous_const.mul (continuous_finsetProd _ fun b _ => stG_Z_cont E b)) (fun φ => mul_nonneg hM (Z0 φ)) sH
    fun φ ζ => (hT φ ζ).trans (mul_le_mul_right (stG_sup_eq E Y φ ζ) _)
  have sP : ContDiff ℝ ∞ (∏ b ∈ st_pre X \ Y, E.fIt A b) := stG_prod_smooth _ fun b _ => stG_It_smooth h6f hE A b
  have em : (fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b φ) * ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) = fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b) φ * ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ) := by
    funext φ; rw [Finset.prod_apply]
  rw [em]
  refine ⟨i1, sP.mul sI, fun s D hD hTp => ?_⟩
  have hmul : ∀ φ, E.Tp s (fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b) φ * ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ E.Tp s (∏ b ∈ st_pre X \ Y, E.fIt A b) φ *
      ∫⁻ ζ, E.Tp s (fun ψ => H ψ (WithLp.ofLp ζ)) φ ∂(st_P E.Γ) := fun φ =>
    (norm_T_mul_le _ sP sI φ).trans (mul_le_mul_right (bI s φ).2 _)
  have hcn : ∀ (c : ℝ) (n : ℕ), 1 ≤ c → c ≤ C → n ≤ 2 → c ^ n ≤ C ^ 2 := fun c n h h' hn => (pow_le_pow_right₀ h hn).trans (pow_le_pow_left₀ (by linarith) h' _)
  set K := (Nat.factorial 9 : ℝ) * (8 * C) ^ 9 with hK
  have K1 : 1 ≤ K := one C hC
  cases s
  · simp only [Bdp, Bool.false_eq_true, ite_false]
    refine (hmul 0).trans ?_
    have p1 := stG_It_pre h6f hE A X Y false 0 (m := fun _ => C₁) (fun _ => by linarith) fun B => (f4i γ A hA B _ sdiff_subset).2.1
    rw [prod_const] at p1
    have Ze : ∏ b ∈ Y, stG_Z E b 0 ≤ Real.exp 4 := by
      have : ∀ b ∈ Y, stG_Z E b 0 ≤ Real.exp 2 := fun b _ => by
        have : E.PB (st_up b) 0 = 1 := by rw [stG_PB_eq, stG_php_zero, add_zero]
        rw [stG_Z, this, one_pow, one_pow, one_mul, mul_one]; exact Real.exp_le_exp.2 (by linarith)
      refine (prod_le_prod₀ (fun b _ => stG_Z0 E b 0) this).trans ?_
      rw [prod_const, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have : (Y.card : ℝ) ≤ 2 := by exact_mod_cast hcY
      linarith
    have p2 : ∫⁻ ζ, E.Tp false (fun ψ => H ψ (WithLp.ofLp ζ)) 0 ∂(st_P E.Γ) ≤ ENNReal.ofReal (D * Real.exp 4) * ENNReal.ofReal (C₅ ^ Y.card) := by
      refine (lintegral_mono fun ζ => (?_ : _ ≤ ENNReal.ofReal (D * Real.exp 4) * ENNReal.ofReal (∏ b ∈ Y, (Real.exp (1 * E.nz E.j b (WithLp.ofLp ζ) ^ 2) * (1 + E.nz E.j b (WithLp.ofLp ζ)) ^ (6 : ℝ) *
        (1 + E.nz (E.j + 1) b (WithLp.ofLp ζ)) ^ (6 : ℝ))))).trans ?_
      · refine (hTp 0 (WithLp.ofLp ζ) fun _ => rfl).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) (le_of_eq ?_))
        rw [ENNReal.ofReal_prod_of_nonneg]
        · refine prod_congr rfl fun b _ => ?_
          simp only [stG_Sv, Bool.false_eq_true, ite_false, one_mul, ciSup_const]
        · intro b _; have := stG_nz0 E E.j b (WithLp.ofLp ζ); have := stG_nz0 E (E.j + 1) b (WithLp.ofLp ζ); positivity
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (f5b Y) _
    refine (mul_le_mul' p1 p2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₁ ^ X.card * (D * Real.exp 4 * C₅ ^ Y.card) = Real.exp 4 * (C₁ ^ X.card * C₅ ^ Y.card) * 1 * 1 * D := by ring
      _ ≤ Real.exp 4 * (C ^ 2 * C ^ 2) * C ^ 2 * K ^ 2 * D := by
          have := hcn C₁ _ c1 c1' hcX; have := hcn C₅ _ c5 k5 hcY; have := one_le_pow₀ (n := 2) hC; have := one_le_pow₀ (n := 2) K1
          gcongr
      _ = _ := by ring
  · simp only [Bdp, ite_true]
    intro φ
    refine (hmul φ).trans ?_
    set P := ∑ B ∈ X, E.PB B φ ^ 2 with hP
    have P0 : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
    have p1 := stG_It_pre h6f hE A X Y true φ (m := fun B => C₁ * Real.exp (-3 * E.q.κ * E.u2 (st_pre {B} \ Y) φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))
      (fun _ => by positivity) fun B => (f4i γ A hA B _ sdiff_subset).1 φ
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← Real.exp_sum, ← Real.exp_sum, ← mul_sum, ← mul_sum, stG_u2_sum hE] at p1
    set η := (8 * C)⁻¹ with hη
    have η0 : 0 < η := by positivity
    have Ze : ∏ b ∈ Y, stG_Z E b φ ≤ K ^ 2 * Real.exp (4 * η * P) := by
      have h4 : 4 * E.g ^ (1 / 4 : ℝ) ≤ η := by
        calc _ ≤ 4 * (32 * C)⁻¹ := by gcongr
          _ = η := by rw [hη]; field_simp; norm_num
      refine (prod_le_prod₀ (fun b _ => stG_Z0 E b φ) fun b _ => stG_Z_le η0 h4 b φ).trans ?_
      rw [prod_mul_distrib, prod_const, ← Real.exp_sum, hη, inv_inv, ← hη, ← hK]
      refine mul_le_mul (pow_le_pow_right₀ K1 hcY) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have : ∀ b ∈ Y, 2 * η * E.PB (st_up b) φ ^ 2 ≤ 2 * η * P := fun b hb => by
        have : E.PB (st_up b) φ ^ 2 ≤ P := single_le_sum (f := fun B => E.PB B φ ^ 2) (fun _ _ => sq_nonneg _) (hY ▸ mem_image_of_mem _ hb)
        gcongr
      refine (sum_le_sum this).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : (Y.card : ℝ) ≤ 2 := by exact_mod_cast hcY
      calc _ ≤ 2 * (2 * η * P) := by gcongr
        _ = _ := by ring
    have p2 : ∫⁻ ζ, E.Tp true (fun ψ => H ψ (WithLp.ofLp ζ)) φ ∂(st_P E.Γ) ≤
        ENNReal.ofReal (D * (K ^ 2 * Real.exp (4 * η * P))) * ENNReal.ofReal (C₃ ^ Y.card * E.R true (8 * 1) Y φ) := by
      refine (lintegral_mono fun ζ => (hTp φ (WithLp.ofLp ζ) (by simp)).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left Ze hD)) (stG_sup_eq E Y φ (WithLp.ofLp ζ)))).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (f5a Y φ) _
    have R0 := (stG_R_pos E true (8 * 1) Y φ).le
    have Rp0 := (stG_Rp_pos E true (1 / 2) X φ).le
    refine (mul_le_mul' p1 p2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := f5f X Y (fun b hb => stG_mem_pre.2 (hY ▸ mem_image_of_mem _ hb)) φ
    have g1 : E.g ^ (1 / 50 : ℝ) + 4 * η ≤ C₇⁻¹ := by
      calc _ ≤ (2 * C)⁻¹ + 4 * (8 * C)⁻¹ := by gcongr
        _ = C⁻¹ := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have e2 : Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp (4 * η * P) ≤ Real.exp (C₇⁻¹ * P) := by
      rw [← Real.exp_add, ← add_mul]; gcongr
    set D₁ := Real.exp (-3 * E.q.κ * E.u2 (st_pre X \ Y) φ)
    calc _ = C₁ ^ X.card * C₃ ^ Y.card * K ^ 2 * D * ((Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp (4 * η * P)) * D₁ * E.R true (8 * 1) Y φ) := by ring
      _ ≤ C ^ 2 * C ^ 2 * K ^ 2 * D * (Real.exp (C₇⁻¹ * P) * D₁ * E.R true (8 * 1) Y φ) := by
          have := hcn C₁ _ c1 c1' hcX; have := hcn C₃ _ c3 k3 hcY
          gcongr
      _ ≤ C ^ 2 * C ^ 2 * K ^ 2 * D * (C₇ ^ X.card * E.Rp true (1 / 2) X φ) := by gcongr
      _ ≤ C ^ 2 * C ^ 2 * K ^ 2 * D * (C ^ 2 * E.Rp true (1 / 2) X φ) := by have := hcn C₇ _ c7 k7 hcX; gcongr
      _ = 1 * (C ^ 6 * K ^ 2 * D * E.Rp true (1 / 2) X φ) := by ring
      _ ≤ Real.exp 4 * (C ^ 6 * K ^ 2 * D * E.Rp true (1 / 2) X φ) := mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) (by positivity)
      _ = _ := by ring
end Rg
