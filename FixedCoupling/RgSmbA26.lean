import FixedCoupling.RgSmbA25
/-!
# P4, part 26: `sm_S0`, Prop. D, the typical fields and (5.1): `smb_P4 : sm_P4`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

theorem smb_propD (B : sm_Base F) (D : sm_Dict F) (Lx : sm_LPex F) {K : ℝ} (K0 : 0 < K) : sm_D F K := by
  obtain ⟨k, C₂, C₁, C₃, c2, c1, c3, hA, h⟩ := smb_boot B D Lx K0
  refine ⟨2 ^ 24 * C₃, ?_⟩
  filter_upwards [hA, h, smb_sz B] with a A h Z t ht x f hf
  have a0 := Z.a0
  have A := A t ht.1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have Le : F.Li a = a * smb_s F a := by unfold sm_Fam.Li smb_s; push_cast; rfl
  have La : F.Lam a = (a * smb_s F a)⁻¹ := by unfold sm_Fam.Lam; rw [Le]
  have q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) (smb_s F a)
  have h1 := smb_ball B A.O (f := f) (c := F.Lam a ^ 4) (by rw [La]; positivity) (x := x) (R := smb_s F a) (r := smb_s F a) (A.sd _ (by linarith [Z.hs])) (fun y => (hf y).1) fun y hy => by
    have := (hf y).2 hy
    rw [Le] at this; unfold sm_Fam.dst at this
    exact smb_cu_len (by exact_mod_cast le_of_mul_le_mul_left this a0)
  have h4 : (2 * ((smb_s F a : ℝ) + smb_s F a) + 1) / (smb_s F a + 1) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine h1.trans ?_
  calc _ ≤ 256 * a ^ 8 * (F.Lam a ^ 4 * 4 ^ 4) ^ 2 * smb_Q F a t (smb_s F a) := by rw [La]; gcongr
    _ = 2 ^ 24 * (a ^ 2 * smb_Q F a t (smb_s F a)) * (a ^ 6 * F.Lam a ^ 8) := by ring
    _ ≤ 2 ^ 24 * (C₃ * (smb_s F a : ℝ) ^ 6) * (a ^ 6 * F.Lam a ^ 8) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h t ht).1 (by positivity)) (by rw [La]; positivity)
    _ = _ := by rw [La]; field_simp

theorem smb_propTy (B : sm_Base F) (D : sm_Dict F) (Lx : sm_LPex F) {K : ℝ} (K0 : 0 < K) : sm_Ty F K := fun n => by
  obtain ⟨k, C₂, C₁, C₃, c2, c1, c3, hA, h⟩ := smb_boot B D Lx K0
  obtain ⟨M, M1, hty⟩ := smb_typ B D hA c3.le n
  refine ⟨M, M1, ?_⟩
  filter_upwards [h, hty] with a h ty t ht
  exact ty t ht.1 (h t ht).1

theorem smb_prop51 (B : sm_Base F) (D : sm_Dict F) (Lx : sm_LPex F) {K : ℝ} (K0 : 0 < K) : sm_51 F K := by
  obtain ⟨k, C₂, C₁, C₃, c2, c1, c3, hA, h⟩ := smb_boot B D Lx K0
  refine ⟨2 ^ 32 * C₁, 0, ?_⟩
  filter_upwards [hA, h, smb_sz B, smb_Rb_big B (show (0 : ℝ) ≤ C₂ by positivity), smb_Rb_ev one_pos] with a A h Z big R1 t ht x f hf
  have a0 := Z.a0
  have A := A t ht.1
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have c21 : (1 : ℝ) ≤ C₂ := by exact_mod_cast c2
  set ρ := sm_Rb a with hρ
  have aρ : a ≤ ρ := by
    refine le_trans ?_ big
    calc a = 1 * (a * 1) := by ring
      _ ≤ _ := by gcongr
  have ρ0 : 0 < ρ := by linarith
  set r : ℕ := ⌈ρ / a⌉₊ with hr
  have r1 : ρ / a ≤ r := Nat.le_ceil _
  have r2 : ρ ≤ a * r := by rw [div_le_iff₀ a0] at r1; linarith
  have r3 : a * r ≤ 2 * ρ := by
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ / a)).le a0.le
    have e : a * (ρ / a + 1) = ρ + a := by field_simp
    rw [e] at this; linarith
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) r1
  have r4 : C₂ * smb_s F a ≤ r := by
    have : (C₂ : ℝ) * smb_s F a ≤ ρ / a := by rw [le_div_iff₀ a0]; linarith
    exact_mod_cast this.trans r1
  have q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) r
  have S0 := smb_S_nn B A
  have key := (h t ht).2 r r4 (by linarith)
  have h1 := smb_ball B A.O (f := f) (c := ρ⁻¹ ^ 4) (by positivity) (x := x) (R := r) (r := r) (A.sd _ (by linarith)) (fun y => (hf y).1) fun y hy => by
    have := (hf y).2 hy
    unfold sm_Fam.dst at this
    have : (cov_len (y - x) : ℝ) ≤ ρ / a := by rw [le_div_iff₀ a0]; linarith
    exact smb_cu_len (by exact_mod_cast this.trans r1)
  have h4 : (2 * ((r : ℝ) + r) + 1) / (r + 1) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have p8 : a ^ 8 * ρ⁻¹ ^ 8 ≤ 2 ^ 8 / (r : ℝ) ^ 8 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = (a * r) ^ 8 * ρ⁻¹ ^ 8 := by ring
      _ ≤ (2 * ρ) ^ 8 * ρ⁻¹ ^ 8 := by gcongr
      _ = _ := by field_simp
  have p2 : 1 / (a * r) ^ 2 ≤ ρ⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ρ0.le r2 2)
  have a2 : 0 < a ^ 2 := by positivity
  have k2 : smb_Q F a t r / (r : ℝ) ^ 8 ≤ C₁ * (1 + F.S a t + ρ⁻¹ ^ 2) := by
    refine le_of_mul_le_mul_left ?_ a2
    calc _ = a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 := by ring
      _ ≤ _ := key
      _ = a ^ 2 * (C₁ * (1 + F.S a t + 1 / (a * r) ^ 2)) := by field_simp
      _ ≤ _ := by gcongr
  refine h1.trans ?_
  calc _ ≤ 256 * a ^ 8 * (ρ⁻¹ ^ 4 * 4 ^ 4) ^ 2 * smb_Q F a t r := by gcongr
    _ = 2 ^ 24 * (a ^ 8 * ρ⁻¹ ^ 8) * smb_Q F a t r := by ring
    _ ≤ 2 ^ 24 * (2 ^ 8 / (r : ℝ) ^ 8) * smb_Q F a t r := by gcongr
    _ = 2 ^ 32 * (smb_Q F a t r / (r : ℝ) ^ 8) := by ring
    _ ≤ 2 ^ 32 * (C₁ * (1 + F.S a t + ρ⁻¹ ^ 2)) := mul_le_mul_of_nonneg_left k2 (by norm_num)
    _ = _ := by unfold sm_pl; rw [pow_zero]; ring

/-- **Package P4**: `S(0) ≤ C`, Prop. D at every place of the torus, the typical fields, (5.1). -/
theorem smb_P4 : sm_P4 := fun Nc L q Cp CR Cg Ct => ⟨1, one_pos, fun F _ _ _ _ _ _ _ _ B D Lx =>
  ⟨smb_S0 B, fun K K0 => ⟨smb_propD B D Lx K0, smb_propTy B D Lx K0, smb_prop51 B D Lx K0⟩⟩⟩
end Rg
