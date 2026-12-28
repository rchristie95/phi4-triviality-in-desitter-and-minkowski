import FixedCoupling.RgSmaC8
/-!
# P3: `sma_P3 : sm_P3`, the inequalities (5.2), (5.3), (decay1) from (5.1)
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

/-- `|x|² ≤ z_*` : the minimum is `≥ 1/16`. -/
lemma sma_cn1 {z X : ℝ} (z1 : 1 ≤ z) (X0 : 0 ≤ X) (h : X ^ 2 ≤ z) : 1 / 16 ≤ min 1 (z ^ 2 / (1 + X) ^ 4) := by
  refine le_min (by norm_num) ?_
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h1 : (1 + X) ^ 2 ≤ 4 * z := by nlinarith [sq_nonneg (1 - X)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc 1 * (1 + X) ^ 4 = ((1 + X) ^ 2) ^ 2 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- `|x|² ≥ z_* ≥ r = R_b⁻²`. -/
lemma sma_cn2 {z X r q C ℓ S : ℝ} (z1 : 1 ≤ z) (X0 : 0 ≤ X) (h : z ≤ X ^ 2) (rz : r ≤ z) (q0 : 0 ≤ q) (qr : q ≤ r) (C0 : 0 ≤ C) (ℓ1 : 1 ≤ ℓ) (S0 : 0 ≤ S) :
    457488 * C * 16 ^ 2 * q + 10 ^ 60 * S * (C * 16 * z * (ℓ / (1 + X ^ 2) + q / (1 + X ^ 2) ^ 2)) ^ 2
      ≤ 10 ^ 9 * C * r + 10 ^ 65 * C ^ 2 * ℓ ^ 2 * (S * min 1 (z ^ 2 / (1 + X) ^ 4)) := by
  have m : min 1 (z ^ 2 / (1 + X) ^ 4) = z ^ 2 / (1 + X) ^ 4 := by
    refine min_eq_right ?_
    rw [div_le_one (by positivity)]
    calc z ^ 2 ≤ (X ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
      _ = X ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ X0 (by linarith) 4
  rw [m]
  set Y := 1 + X ^ 2 with hY
  have Y0 : 0 < Y := by positivity
  have qY : q / Y ^ 2 ≤ ℓ / Y := by
    rw [div_le_div_iff₀ (by positivity) Y0]
    have : q ≤ ℓ * Y := by nlinarith
    calc q * Y ≤ ℓ * Y * Y := mul_le_mul_of_nonneg_right this Y0.le
      _ = _ := by ring
  have i1 : C * 16 * z * (ℓ / Y + q / Y ^ 2) ≤ 32 * C * z * ℓ * (1 / Y) := by
    calc _ ≤ C * 16 * z * (ℓ / Y + ℓ / Y) := by gcongr
      _ = _ := by ring
  have i2 : (1 / Y) ^ 2 ≤ 4 / (1 + X) ^ 4 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 + X) ^ 2 ≤ 2 * Y := by nlinarith [sq_nonneg (1 - X)]
    calc 1 * (1 + X) ^ 4 = ((1 + X) ^ 2) ^ 2 := by ring
      _ ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = _ := by ring
  refine add_le_add ?_ ?_
  · calc _ = 117116928 * (C * q) := by ring
      _ ≤ 10 ^ 9 * (C * r) := by gcongr; norm_num
      _ = _ := by ring
  · calc _ ≤ 10 ^ 60 * S * (32 * C * z * ℓ * (1 / Y)) ^ 2 := by gcongr
      _ = 10 ^ 60 * 1024 * (C ^ 2 * ℓ ^ 2 * S * z ^ 2) * (1 / Y) ^ 2 := by ring
      _ ≤ 10 ^ 60 * 1024 * (C ^ 2 * ℓ ^ 2 * S * z ^ 2) * (4 / (1 + X) ^ 4) := by gcongr
      _ = 10 ^ 60 * 1024 * 4 * (C ^ 2 * ℓ ^ 2 * (S * (z ^ 2 / (1 + X) ^ 4))) := by ring
      _ ≤ 10 ^ 65 * (C ^ 2 * ℓ ^ 2 * (S * (z ^ 2 / (1 + X) ^ 4))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

theorem sma_c52 (B : sm_Base F) (K : ℝ) (h51 : sm_51 F K) : sm_52 F K := by
  obtain ⟨C, c₀, C0, c00, ev⟩ := sma_cev B
  obtain ⟨C₁, k₁, h51⟩ := h51
  refine ⟨16 * |C₁| + 10 ^ 9 * C + 10 ^ 65 * C ^ 2 * c₀ ^ 2, k₁ + 2, ?_⟩
  filter_upwards [ev, h51, sma_cRb B, sma_cA B, smb_ok B] with a hev h51 hR hA ok t path x f hx hf
  obtain ⟨P1, M, k, hk, H⟩ := hev
  have H := H t path.1
  have a0 := H.O.a0
  obtain ⟨aR, R0, R1, Rz⟩ := hR
  have S0 := H.S_nn B
  have X0 := sma_cnr_nn x
  set P := Real.log (bx_LL a) with hP
  have ep : ∀ n, sm_pl a n = P ^ n := fun n => rfl
  have r1 : 1 ≤ (sm_Rb a)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1)
  have z1 : 1 ≤ F.zs a := r1.trans Rz
  have m0 : 0 ≤ min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) := le_min zero_le_one (by positivity)
  have G0 : 0 ≤ (sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) := by positivity
  rw [ep]
  by_cases h : F.nr a x ^ 2 ≤ F.zs a
  · have m := sma_cn1 z1 X0 h
    refine (h51 t path x f hf).trans ?_
    rw [ep]
    calc _ ≤ |C₁| * P ^ (k₁ + 2) * (16 * ((sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4))) := by
          refine mul_le_mul (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ P1 (by omega)) (by positivity) (abs_nonneg _)) ?_ (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ 1 + F.S a t)
          linarith
      _ = 16 * |C₁| * (P ^ (k₁ + 2) * ((sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4))) := by ring
      _ ≤ (16 * |C₁| + 10 ^ 9 * C + 10 ^ 65 * C ^ 2 * c₀ ^ 2) * (P ^ (k₁ + 2) * ((sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ 10 ^ 9 * C := by positivity
          have : 0 ≤ 10 ^ 65 * C ^ 2 * c₀ ^ 2 := by positivity
          linarith
      _ = _ := by ring
  · have h := (not_le.1 h).le
    set R := ⌈sm_Rb a / a⌉₊ with hRd
    have ra0 : 0 < sm_Rb a / a := by positivity
    have q1 : sm_Rb a ≤ a * R := by
      have := Nat.le_ceil (sm_Rb a / a)
      rw [div_le_iff₀ a0] at this; linarith
    have q2 : a * R ≤ 2 * sm_Rb a := by
      have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ra0.le).le a0.le
      rw [mul_add, mul_div_cancel₀ _ a0.ne'] at h; linarith
    have hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R := fun y hy => by
      have := ((sma_cdst a0 x y).trans ((hf y).2 hy)).trans q1
      exact_mod_cast le_of_mul_le_mul_left this a0
    have hn : ∀ y, f y ≠ 0 → 3 * nrm (bxS_c y) ≤ F.L ^ F.N a := fun y hy =>
      sma_cwrap a0 hA.2.2 hx (((sma_cdst a0 x y).trans ((hf y).2 hy)).trans R1)
    have key := H.near B (b := (sm_Rb a)⁻¹ ^ 4) (β := 16) (by positivity) (Nat.one_le_ceil_iff.2 ra0) (by linarith) (by
      calc _ ≤ (sm_Rb a)⁻¹ ^ 4 * (2 * sm_Rb a) ^ 4 := by gcongr
        _ = 16 := by field_simp; norm_num) (fun y => (hf y).1) hs hn
    have qr : 1 / (a * R) ^ 2 ≤ (sm_Rb a)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ R0.le q1 2)
    have n2 := sma_cn2 z1 X0 h Rz (by positivity) qr C0.le (ℓ := k + 1) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) S0
    rw [div_eq_mul_one_div (457488 * C * 16 ^ 2)] at key
    refine (key.trans n2).trans ?_
    set m := min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) with hm
    have pp : 1 ≤ P ^ (k₁ + 2) := one_le_pow₀ P1
    have l2 : ((k : ℝ) + 1) ^ 2 ≤ c₀ ^ 2 * P ^ (k₁ + 2) := by
      calc _ ≤ (c₀ * P) ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
        _ = c₀ ^ 2 * P ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P1 (by omega)) (by positivity)
    set E := (sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * m with hE
    have e1 : (sm_Rb a)⁻¹ ^ 2 ≤ E := by rw [hE]; have : 0 ≤ (1 + F.S a t) * m := by positivity
                                        linarith
    have e2 : F.S a t * m ≤ E := by rw [hE]; nlinarith
    calc _ ≤ 10 ^ 9 * C * (P ^ (k₁ + 2) * E) + 10 ^ 65 * C ^ 2 * (c₀ ^ 2 * P ^ (k₁ + 2)) * E := by
          refine add_le_add (mul_le_mul_of_nonneg_left (e1.trans (le_mul_of_one_le_left G0 pp)) (by positivity)) ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left l2 (by positivity)) e2 (by positivity) (by positivity)
      _ = (10 ^ 9 * C + 10 ^ 65 * C ^ 2 * c₀ ^ 2) * (P ^ (k₁ + 2) * E) := by ring
      _ ≤ (16 * |C₁| + 10 ^ 9 * C + 10 ^ 65 * C ^ 2 * c₀ ^ 2) * (P ^ (k₁ + 2) * E) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [abs_nonneg C₁]
      _ = _ := by ring

theorem sma_c53 (B : sm_Base F) (K : ℝ) : sm_53 F K := by
  obtain ⟨C, c₀, C0, c00, ev⟩ := sma_cev B
  refine ⟨10 ^ 11 * C + 10 ^ 65 * C ^ 2 * c₀ ^ 2, 2, ?_⟩
  filter_upwards [ev, sma_cA B] with a hev hA t path R₀ f hR1 hR2 hf
  obtain ⟨P1, M, k, hk, H⟩ := hev
  have H := H t path.1
  have a0 := H.O.a0
  have S0 := H.S_nn B
  have z0 := H.O.z0
  have R1 : 1 ≤ R₀ := hA.1.trans hR1
  have R0 : 0 < R₀ := by linarith
  set P := Real.log (bx_LL a) with hP
  show _ ≤ (10 ^ 11 * C + 10 ^ 65 * C ^ 2 * c₀ ^ 2) * P ^ 2 * _
  obtain ⟨R, R1', q1, q2⟩ := smb_unit a0 H.a1 (c := 2 * R₀) (by linarith)
  have nr2 : ∀ y, f y ≠ 0 → a * nrm (bxS_c y) ≤ 2 * R₀ := fun y hy => (sma_cnr_ge a0 y).trans ((hf y).2 hy).2
  have key := H.shell B (x := 0) (b := R₀⁻¹ ^ 4) (β := 256) (by positivity) R1' (by
      calc _ ≤ R₀⁻¹ ^ 4 * (2 * (2 * R₀)) ^ 4 := by gcongr
        _ = 256 := by field_simp; norm_num) (fun y => (hf y).1) (fun y hy => by
      rw [sma_cd_zero]
      exact_mod_cast le_of_mul_le_mul_left ((nr2 y hy).trans q1) a0) (fun y hy => by
      have h := nr2 y hy
      have : a * (3 * nrm (bxS_c y) : ℝ) ≤ a * (F.L : ℝ) ^ F.N a := by
        show _ ≤ F.side a
        linarith [hA.2.1]
      exact_mod_cast le_of_mul_le_mul_left this a0)
  refine key.trans ?_
  have qr : 1 / (a * R) ^ 2 ≤ R₀⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ R0.le (by linarith) 2)
  have pp : 1 ≤ P ^ 2 := one_le_pow₀ P1
  have j1 : 457488 * C * 256 ^ 2 / (a * R) ^ 2 ≤ 10 ^ 11 * C * (P ^ 2 * R₀⁻¹ ^ 2) := by
    calc _ = 457488 * 256 ^ 2 * (C * (1 / (a * R) ^ 2)) := by ring
      _ ≤ 10 ^ 11 * (C * R₀⁻¹ ^ 2) := by gcongr; norm_num
      _ ≤ 10 ^ 11 * (C * (P ^ 2 * R₀⁻¹ ^ 2)) := by gcongr; exact le_mul_of_one_le_left (by positivity) pp
      _ = _ := by ring
  have j2 : 10 ^ 60 * F.S a t * (C * 256 * F.zs a * ((k + 1) / (a * R) ^ 2)) ^ 2 ≤ 10 ^ 65 * C ^ 2 * c₀ ^ 2 * (P ^ 2 * (F.zs a ^ 2 * F.S a t * R₀⁻¹ ^ 4)) := by
    calc _ = 10 ^ 60 * F.S a t * (C * 256 * F.zs a * ((k + 1) * (1 / (a * R) ^ 2))) ^ 2 := by ring
      _ ≤ 10 ^ 60 * F.S a t * (C * 256 * F.zs a * (c₀ * P * R₀⁻¹ ^ 2)) ^ 2 := by gcongr
      _ = 10 ^ 60 * 65536 * (C ^ 2 * c₀ ^ 2 * (P ^ 2 * (F.zs a ^ 2 * F.S a t * R₀⁻¹ ^ 4))) := by ring
      _ ≤ 10 ^ 65 * (C ^ 2 * c₀ ^ 2 * (P ^ 2 * (F.zs a ^ 2 * F.S a t * R₀⁻¹ ^ 4))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  refine (add_le_add j1 j2).trans ?_
  have v1 : 0 ≤ 10 ^ 11 * C * (P ^ 2 * (F.zs a ^ 2 * (1 + F.S a t) * R₀⁻¹ ^ 4)) := by positivity
  have v2 : 0 ≤ 10 ^ 65 * C ^ 2 * c₀ ^ 2 * (P ^ 2 * R₀⁻¹ ^ 2) := by positivity
  have v3 : 0 ≤ 10 ^ 65 * C ^ 2 * c₀ ^ 2 * (P ^ 2 * (F.zs a ^ 2 * R₀⁻¹ ^ 4)) := by positivity
  linarith

theorem sma_cdec (B : sm_Base F) (K : ℝ) : sm_dec F K := by
  obtain ⟨C, c₀, C0, c00, ev⟩ := sma_cev B
  refine ⟨10 ^ 11 + 10 ^ 34 * C * c₀, 1, ?_⟩
  filter_upwards [ev, sma_cA B] with a hev hA t path x f hx hf
  obtain ⟨P1, M, k, hk, H⟩ := hev
  have H := H t path.1
  have a0 := H.O.a0
  have S0 := H.S_nn B
  have z0 := H.O.z0
  set P := Real.log (bx_LL a) with hP
  have ep : sm_pl a 1 = P := pow_one _
  rw [ep]
  obtain ⟨R, R1, q1, q2⟩ := smb_unit a0 H.a1 (c := 1) le_rfl
  have q2 : a * R ≤ 2 := by linarith
  have hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R := fun y hy => by
    exact_mod_cast le_of_mul_le_mul_left (((sma_cdst a0 x y).trans ((hf y).2 hy)).trans q1) a0
  have hn : ∀ y, f y ≠ 0 → 3 * nrm (bxS_c y) ≤ F.L ^ F.N a := fun y hy => sma_cwrap a0 hA.2.2 hx ((sma_cdst a0 x y).trans ((hf y).2 hy))
  have d1 := H.dec1 B q2 (fun y => (hf y).1) hs
  have d2 := H.dec2 B (b := 1) (β := 16) zero_le_one R1 q1 q2 (by
    rw [one_mul]
    calc _ ≤ (2 : ℝ) ^ 4 := by gcongr
      _ = 16 := by norm_num) (fun y => (hf y).1) hs hn
  have c1 : 0 ≤ 10 ^ 34 * C * c₀ := by positivity
  have cP : 10 ^ 11 ≤ (10 ^ 11 + 10 ^ 34 * C * c₀) * P := by nlinarith
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (d1.trans ?_) (d2.trans ?_)
  · exact mul_le_mul cP (by linarith) S0 (by positivity)
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ = 10 ^ 32 * 16 * (C * (k + 1)) := by ring
      _ ≤ 10 ^ 34 * (C * (c₀ * P)) := by gcongr; norm_num
      _ ≤ _ := by nlinarith

/-- **P3.** `ls = 1`: no smallness beyond `sm_Base` is used. (5.3) and (decay1) do not use (5.1). -/
theorem sma_P3 : sm_P3 := by
  intro Nc L q Cp CR Cg Ct
  exact ⟨1, one_pos, fun F _ _ _ _ _ _ _ _ B K _ h => ⟨sma_c52 B K h, sma_c53 B K, sma_cdec B K⟩⟩
end Rg
