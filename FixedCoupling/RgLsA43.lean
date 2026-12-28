import Mathlib
/-!
Package S4b (first half), part 43: the numbers. `t = g X⁴`, `X = L^m`, `e = D g X³`, `e₁ = D g X² u`, `w = D g² X⁴`.
-/
open Filter Topology
namespace Rg
theorem lsA_num {x₀ D Dc A : ℝ} (x0 : 0 < x₀) (x1 : x₀ ≤ 1) (D1 : 1 ≤ D) (Dc0 : 0 ≤ Dc) (A0 : 0 ≤ A) : ∃ η₀ κc C' : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < κc ∧ 0 < C' ∧
    ∀ g X u : ℝ, 0 < g → g ≤ 1 → 1 ≤ X → 1 ≤ u → u ≤ X → g * X ^ 4 ≤ η₀ →
      let e := D * g * X ^ 3; let e₁ := D * g * (X ^ 2 * u); let w := D * g ^ 2 * X ^ 4; let κ := κc * g ^ 3 * X ^ 4
      e ≤ 1 ∧ w ≤ e ∧ 144 * e + (e ^ 12 + w * e ^ 11 + w ^ 2) * Dc ≤ x₀ / 2 ∧ (e ^ 12 + w * e ^ 11 + w ^ 2) * Dc ≤ κ * (x₀ / 2) ∧ g ^ 3 * A * X ^ 4 ≤ κ ∧ 2 * κ ≤ 1 / 2 ∧
      144 / x₀ * e₁ ≤ 1 ∧ 144 / x₀ * w ≤ 1 ∧ 144 / x₀ * e ≤ 1 / 2 ∧
      144 * ((144 / x₀ * e₁) ^ 3 + 144 / x₀ * e₁ * (144 / x₀ * w) + (144 / x₀ * w) ^ 2) ≤ C' * g ^ 3 * X ^ 6 * u ^ 6 ∧
      2 * (2 * κ) + 2 * (144 / x₀ * e) ^ 12 ≤ C' * g ^ 3 * X ^ 4 * u ^ 9 := by
  set κc := A + 1 + 2 / x₀ * (Dc * (3 * D ^ 12)) with hκ
  set y := 144 / x₀ with hy
  have y0 : 0 < y := by positivity
  have hq : 0 ≤ 2 / x₀ * (Dc * (3 * D ^ 12)) := by positivity
  have κ1 : 1 ≤ κc := by linarith
  have D0 : 0 < D := by linarith
  refine ⟨x₀ / (1000 * D * κc), κc, 144 * (y ^ 3 * D ^ 3 + 2 * (y ^ 2 * D ^ 2)) + (4 * κc + 2 * (y ^ 12 * D ^ 12)), by positivity, ?_, by linarith, by positivity, ?_⟩
  · rw [div_le_one (by positivity)]
    have : 1 ≤ D * κc := one_le_mul_of_one_le_of_one_le D1 κ1
    nlinarith
  intro g X u g0 g1 hX hu huX ht
  have X0 : 0 < X := by linarith
  have u0 : 0 < u := by linarith
  have t0 : 0 < g * X ^ 4 := by positivity
  rw [le_div_iff₀ (by positivity)] at ht
  -- `D t ≤ x₀/1000`, `κc t ≤ x₀/1000`, `t ≤ 1`
  have a1 : D * (g * X ^ 4) ≤ x₀ / 1000 := by nlinarith [mul_pos D0 t0]
  have a2 : κc * (g * X ^ 4) ≤ x₀ / 1000 := by nlinarith [mul_pos (by linarith : 0 < κc) t0]
  have a3 : g * X ^ 4 ≤ 1 := by nlinarith
  have X34 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have X24 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have X2u : X ^ 2 * u ≤ X ^ 3 := by have := mul_le_mul_of_nonneg_left huX (by positivity : 0 ≤ X ^ 2); nlinarith
  have gg : g ^ 2 ≤ g := by nlinarith
  intro e e₁ w κ
  have e0 : 0 < e := by positivity
  have w0 : 0 < w := by positivity
  have e10 : 0 < e₁ := by positivity
  have et : e ≤ D * (g * X ^ 4) := by simp only [e]; rw [mul_assoc]; gcongr
  have wt : w ≤ D * (g * X ^ 4) := by simp only [w]; rw [mul_assoc]; gcongr
  have ee : e₁ ≤ e := by simp only [e, e₁]; gcongr
  have we : w ≤ e := by
    simp only [w, e]
    have h1 : g * X ≤ 1 := le_trans (by gcongr; exact le_self_pow₀ hX (by norm_num)) a3
    calc D * g ^ 2 * X ^ 4 = D * g * X ^ 3 * (g * X) := by ring
      _ ≤ D * g * X ^ 3 * 1 := by gcongr
      _ = _ := mul_one _
  have e1 : e ≤ 1 := by linarith
  -- powers
  have p1 : e ^ 12 ≤ D ^ 12 * (g ^ 3 * X ^ 4) := by
    calc e ^ 12 = D ^ 12 * (g ^ 3 * X ^ 4) * (g * (g * X ^ 4) ^ 8) := by simp only [e]; ring
      _ ≤ D ^ 12 * (g ^ 3 * X ^ 4) * (1 * 1 ^ 8) := by gcongr
      _ = _ := by ring
  have D2 : D ^ 2 ≤ D ^ 12 := pow_le_pow_right₀ D1 (by norm_num)
  have p2 : w * e ^ 11 ≤ D ^ 12 * (g ^ 3 * X ^ 4) := by
    have h33 : X ^ 33 ≤ X ^ 36 := pow_le_pow_right₀ hX (by norm_num)
    calc w * e ^ 11 = D ^ 12 * (g ^ 3 * X ^ 4) * (g ^ 10 * X ^ 33) := by simp only [e, w]; ring
      _ ≤ D ^ 12 * (g ^ 3 * X ^ 4) * (g ^ 10 * X ^ 36) := by gcongr
      _ = D ^ 12 * (g ^ 3 * X ^ 4) * (g * (g * X ^ 4) ^ 9) := by ring
      _ ≤ D ^ 12 * (g ^ 3 * X ^ 4) * (1 * 1 ^ 9) := by gcongr
      _ = _ := by ring
  have p3 : w ^ 2 ≤ D ^ 12 * (g ^ 3 * X ^ 4) := by
    calc w ^ 2 = D ^ 2 * (g ^ 3 * X ^ 4) * (g * X ^ 4) := by simp only [w]; ring
      _ ≤ D ^ 12 * (g ^ 3 * X ^ 4) * 1 := by gcongr
      _ = _ := by ring
  have hR : (e ^ 12 + w * e ^ 11 + w ^ 2) * Dc ≤ κ * (x₀ / 2) := by
    calc _ ≤ (D ^ 12 * (g ^ 3 * X ^ 4) + D ^ 12 * (g ^ 3 * X ^ 4) + D ^ 12 * (g ^ 3 * X ^ 4)) * Dc := by gcongr
      _ = 2 / x₀ * (Dc * (3 * D ^ 12)) * g ^ 3 * X ^ 4 * (x₀ / 2) := by field_simp; ring
      _ ≤ _ := by simp only [κ]; gcongr; linarith
  have κt : κ ≤ x₀ / 1000 := by
    refine le_trans ?_ a2
    simp only [κ]; rw [mul_assoc]
    have : g ^ 3 ≤ g := by nlinarith [mul_nonneg g0.le g0.le]
    gcongr
  have κ0 : 0 < κ := by positivity
  have y1 : ∀ z, z ≤ D * (g * X ^ 4) → y * z ≤ 144 / 1000 := fun z hz => by
    calc y * z ≤ y * (x₀ / 1000) := by gcongr; linarith
      _ = _ := by rw [hy]; field_simp
  have u6 : (1:ℝ) ≤ u ^ 6 := one_le_pow₀ hu
  have u9 : (1:ℝ) ≤ u ^ 9 := one_le_pow₀ hu
  refine ⟨e1, we, ?_, hR, ?_, by linarith, (y1 _ (ee.trans et)).trans (by norm_num), (y1 _ wt).trans (by norm_num), (y1 _ et).trans (by norm_num), ?_, ?_⟩
  · have : κ * (x₀ / 2) ≤ x₀ / 1000 * (1 / 2) := by gcongr
    linarith
  · calc g ^ 3 * A * X ^ 4 = A * g ^ 3 * X ^ 4 := by ring
      _ ≤ _ := by simp only [κ]; gcongr; linarith
  · have q1 : (y * e₁) ^ 3 ≤ y ^ 3 * D ^ 3 * (g ^ 3 * X ^ 6 * u ^ 6) := by
      calc (y * e₁) ^ 3 = y ^ 3 * D ^ 3 * (g ^ 3 * X ^ 6 * u ^ 3) := by simp only [e₁]; ring
        _ ≤ _ := by gcongr; norm_num
    have q2 : y * e₁ * (y * w) ≤ y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * u ^ 6) := by
      calc y * e₁ * (y * w) = y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * u ^ 1) := by simp only [e₁, w]; ring
        _ ≤ _ := by gcongr; norm_num
    have q3 : (y * w) ^ 2 ≤ y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * u ^ 6) := by
      have : g * X ^ 2 ≤ 1 := le_trans (by gcongr) a3
      calc (y * w) ^ 2 = y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * (g * X ^ 2)) := by simp only [w]; ring
        _ ≤ y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * u ^ 6) := by gcongr; linarith
    calc _ ≤ 144 * (y ^ 3 * D ^ 3 * (g ^ 3 * X ^ 6 * u ^ 6) + y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * u ^ 6) + y ^ 2 * D ^ 2 * (g ^ 3 * X ^ 6 * u ^ 6)) := by gcongr
      _ = (144 * (y ^ 3 * D ^ 3 + 2 * (y ^ 2 * D ^ 2))) * g ^ 3 * X ^ 6 * u ^ 6 := by ring
      _ ≤ _ := by gcongr; have : 0 ≤ 4 * κc + 2 * (y ^ 12 * D ^ 12) := by positivity
                  linarith
  · have q1 : (y * e) ^ 12 ≤ y ^ 12 * D ^ 12 * (g ^ 3 * X ^ 4) := by
      rw [mul_pow, mul_assoc]; gcongr
    calc _ ≤ 2 * (2 * (κc * g ^ 3 * X ^ 4)) + 2 * (y ^ 12 * D ^ 12 * (g ^ 3 * X ^ 4)) := by gcongr
      _ = (4 * κc + 2 * (y ^ 12 * D ^ 12)) * g ^ 3 * X ^ 4 * 1 := by ring
      _ ≤ _ := by
        have : 0 ≤ 144 * (y ^ 3 * D ^ 3 + 2 * (y ^ 2 * D ^ 2)) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)) u9 zero_le_one (by positivity)

/-- The size of `X = L^m` and of `u`. -/
theorem lsA_small {L k M η C : ℝ} (hL : 1 ≤ L) (hk : 0 < k) (hk2 : k < 1 / 2) (hM : 1 ≤ M) (hη : 0 < η) (hC : 0 ≤ C) : ∃ gs : ℝ, 0 < gs ∧ gs ≤ 1 ∧ ∀ g : ℝ, 0 < g → g ≤ gs →
    √g ≤ η ∧ C * g * (1 + |Real.log g|) ≤ 1 / 2 ∧ ∀ X : ℝ, 1 ≤ X → g ^ (-k) ≤ X ^ 2 → X ^ 2 ≤ L ^ 2 * g ^ (-k) →
      72 ≤ X ∧ g * X ^ 4 ≤ η ∧ 1 ≤ √(M * Real.log g⁻¹) ∧ √(M * Real.log g⁻¹) ≤ X ∧ √(1 + Real.log (4 * X)) ≤ (2 + Real.log (4 * L)) * √(M * Real.log g⁻¹) := by
  have z : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have inv : Tendsto (fun g : ℝ => g⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have t1 : Tendsto (fun g : ℝ => √g) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp z
    rw [Real.sqrt_zero] at this; exact this
  have t2 : Tendsto (fun g : ℝ => C * g * (1 + |Real.log g|)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun g : ℝ => |Real.log g * g|) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_log_mul_rpow_nhdsGT_zero (one_pos : (0:ℝ) < 1)).abs; simpa using this
    have h2 : Tendsto (fun g : ℝ => C * (g + |Real.log g * g|)) (𝓝[>] 0) (𝓝 0) := by simpa using (z.add h1).const_mul C
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    rw [abs_mul, abs_of_pos (show (0:ℝ) < g from hg)]; ring
  have t3 : Tendsto (fun g : ℝ => g ^ (-k)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop hk).comp inv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    rw [Function.comp_apply, Real.inv_rpow (le_of_lt hg), Real.rpow_neg (le_of_lt hg)]
  have t4 : Tendsto (fun g : ℝ => L ^ 4 * g ^ (1 - 2 * k)) (𝓝[>] 0) (𝓝 0) := by
    have := (z.rpow_const (p := 1 - 2 * k) (Or.inr (by linarith))).const_mul (L ^ 4)
    simpa [Real.zero_rpow (by linarith : 1 - 2 * k ≠ 0)] using this
  have t5 : Tendsto (fun g : ℝ => Real.log g⁻¹) (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp inv
  have t6 : Tendsto (fun g : ℝ => (g⁻¹) ^ (k / 2)) (𝓝[>] 0) atTop := (tendsto_rpow_atTop (by positivity)).comp inv
  have ev := (t1.eventually (gt_mem_nhds hη)).and ((t2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).and ((t3.eventually (eventually_ge_atTop (72 ^ 2))).and
    ((t4.eventually (gt_mem_nhds hη)).and ((t5.eventually (eventually_ge_atTop 1)).and (t6.eventually (eventually_ge_atTop (2 * M / k)))))))
  obtain ⟨gs, g0, hgs⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 ev
  refine ⟨min gs 1, lt_min g0 one_pos, min_le_right _ _, fun g hg hgl => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgs ⟨hg, hgl.trans (min_le_left _ _)⟩
  refine ⟨h1.le, h2.le, fun X hX a b => ?_⟩
  have X0 : 0 < X := by linarith
  have l0 : 0 < Real.log g⁻¹ := by linarith
  have hu2 : 1 ≤ M * Real.log g⁻¹ := one_le_mul_of_one_le_of_one_le hM h5
  have hu : 1 ≤ √(M * Real.log g⁻¹) := Real.one_le_sqrt.2 hu2
  have L4 : 0 ≤ Real.log (4 * L) := Real.log_nonneg (by linarith)
  have gi : g ^ (-k) = (g⁻¹) ^ k := by rw [Real.inv_rpow hg.le, Real.rpow_neg hg.le]
  have g1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 (hgl.trans (min_le_right _ _))
  refine ⟨?_, ?_, hu, ?_, ?_⟩
  · have : (72:ℝ) ^ 2 ≤ X ^ 2 := h3.trans a
    exact (pow_le_pow_iff_left₀ (by norm_num) X0.le two_ne_zero).1 this
  · have e : g * (L ^ 2 * g ^ (-k)) ^ 2 = L ^ 4 * g ^ (1 - 2 * k) := by
      rw [show 1 - 2 * k = 1 + (-k) + (-k) by ring, Real.rpow_add hg, Real.rpow_add hg, Real.rpow_one]; ring
    calc g * X ^ 4 = g * (X ^ 2) ^ 2 := by ring
      _ ≤ g * (L ^ 2 * g ^ (-k)) ^ 2 := by gcongr
      _ = _ := e
      _ ≤ η := h4.le
  · refine Real.sqrt_le_iff.2 ⟨X0.le, le_trans ?_ a⟩
    have h7 : Real.log g⁻¹ ≤ (g⁻¹) ^ (k / 2) / (k / 2) := Real.log_le_rpow_div (by positivity) (by positivity)
    have h8 : 0 ≤ (g⁻¹) ^ (k / 2) := by positivity
    calc M * Real.log g⁻¹ ≤ M * ((g⁻¹) ^ (k / 2) / (k / 2)) := by gcongr
      _ = 2 * M / k * (g⁻¹) ^ (k / 2) := by field_simp
      _ ≤ (g⁻¹) ^ (k / 2) * (g⁻¹) ^ (k / 2) := by gcongr
      _ = g ^ (-k) := by rw [gi, ← Real.rpow_add (by positivity)]; congr 1; ring
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h7 : Real.log (4 * X) ≤ Real.log (4 * L) + Real.log g⁻¹ := by
      have h8 : X ^ 2 ≤ (L * g⁻¹) ^ 2 := by
        rw [mul_pow]; refine b.trans ?_
        gcongr
        rw [gi, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le g1 (by push_cast; linarith)
      have h9 : X ≤ L * g⁻¹ := (pow_le_pow_iff_left₀ X0.le (by positivity) two_ne_zero).1 h8
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have h8 : Real.log g⁻¹ ≤ M * Real.log g⁻¹ := le_mul_of_one_le_left l0.le hM
    nlinarith [mul_nonneg L4 (by linarith : 0 ≤ M * Real.log g⁻¹ - 1), mul_nonneg (mul_nonneg L4 L4) (by linarith : 0 ≤ M * Real.log g⁻¹)]
end Rg
