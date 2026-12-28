import FixedCoupling.RgSmbB22
import FixedCoupling.RgSmbB12
/-!
# P5, part 23: Prop. L in the summed form, `smb_Lx : sm_Lx F K`, and the package `smb_P5`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k N : ℕ}

/-- The summed reduction, all powers of `a` cancelled. -/
theorem smb_Lx1 {c C M ρ zb β R K' q : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ} (S : smb_St F a t k N C M ρ J u Θ ℓ zb) (W : smb_Cx F a t k c C β J u (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ Θ) (m : ℕ)
    (hρ : ρ = R / a) (R0 : 0 < R) (K1 : 1 ≤ K') (q0 : 0 ≤ q) {v : F.Site a → ℝ} {Rr : ℝ} (hv : ∀ x, |v x| ≤ F.Om a x) (sv : ∀ x, v x ≠ 0 → F.nr a x ≤ Rr)
    (sR : R * (4 * (C + 3)) ≤ 1) (hat : ∀ (x : F.Site a) (Φ : F.Fld a → ℝ), smb_pg Φ →
      let I := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ)
      Integrable (fun χ => |Φ χ| * (|smb_gg F a J x χ| * I χ)) (F.law a t) ∧ ∫ χ, |Φ χ| * (|smb_gg F a J x χ| * I χ) ∂F.law a t ≤ F.nrm a t 2 Φ * (K' * q)) :
    (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ K' * q ∧
    |F.I a fun x => v x * (F.G a * ∫ χ, sm_q3 J x χ * F.lin a (F.O3 a) χ ^ (2 * m + 1) ∂F.law a t)| ≤
      β ^ (2 * m) * (F.G a * smb_c9 (2 * m + 1) * (50000 * C ^ 4 * R⁻¹ ^ 2 + 256000 * C ^ 5 * (2 * √c) ^ 4 * F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 4 * R ^ 2 + 4 * C ^ 3 * (2 * √c) ^ 2 * F.g a * (a * smb_s F a : ℝ)⁻¹ ^ 2) * (8196 * smb_T F a t Rr + (2 * √c) * β * (a * smb_s F a : ℝ)⁻¹ * smb_V F a v * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ))
      + F.G a * (8 * C * sh_u (4 * M) (F.g a) ^ 2 * (a * smb_s F a : ℝ)⁻¹ ^ 2 * R ^ 2 * (2 * m + 1) * smb_c9 (2 * m) * 80000 * 16000 * C ^ 3)
      + F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 3 * β * (8 * C ^ 2 * sh_u (4 * M) (F.g a) ^ 2 * smb_c9 (2 * m + 1) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) * smb_V F a v
        + 8 * C ^ 2 * sh_u (4 * M) (F.g a) ^ (N + 3) * R ^ 2 * smb_c9 (2 * m + 1) * (F.g a * smb_V F a v + smb_Vθ F a v) + smb_c9 (2 * (2 * m + 1)) * (K' * q) * smb_V F a v)) := by
  have pr := S.A.pr
  have a0 := S.Z.a0; have C1 := S.C1; have G0 := S.G0; have ρ1 := S.ρ1
  have s0 : (0 : ℝ) < smb_s F a := W.s0
  have β0 : 0 < β := by linarith [W.β1]
  have c1 := W.c1
  have mT : MeasurableSet (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ := W.hT
  constructor
  · obtain ⟨h1, h2⟩ := hat 0 (fun _ => 1) (smb_pg.const 1)
    rw [smb_nrm_one S.A, one_mul] at h2
    refine le_trans ?_ h2
    rw [← integral_indicator_one mT]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator mT) h1 fun χ => ?_
    have I0 : 0 ≤ (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ) χ := Set.indicator_nonneg (fun _ _ => zero_le_one) χ
    have : 1 ≤ |smb_gg F a J 0 χ| := le_trans (by unfold smb_gg; linarith [abs_nonneg ((smb_s F a : ℝ) ^ 3 * smb_cb F a J 0 χ)]) (le_abs_self _)
    dsimp only
    rw [abs_one, one_mul]
    exact le_mul_of_one_le_left I0 this
  have aR : a ≤ R := by rw [hρ, one_le_div₀ a0] at ρ1; exact ρ1
  set r := ⌈C * ρ⌉₊ with hr
  have r1 : C * ρ ≤ r := Nat.le_ceil _
  have r2 : (r : ℝ) ≤ C * ρ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have r3 : 4 * (a * (r + 2 : ℕ)) ≤ 1 := by
    push_cast
    have e : a * (C * ρ) = C * R := by rw [hρ]; field_simp
    have := mul_le_mul_of_nonneg_left r2 a0.le
    nlinarith
  have xs := smb_xs S W m hv sv r3 r1
  set X : F.Fld a → ℝ := F.lin a (F.O3 a) with hX
  have pX : smb_pg fun χ => X χ ^ (2 * m + 1) := (smb_flin_pg _).pow _
  have nX := smb_nrmX W (2 * m + 1)
  have px : ∀ x, |∫ χ, smb_cb F a J x χ * X χ ^ (2 * m + 1) ∂F.law a t| ≤ |∫ χ, smb_cb F a J x χ * (X χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| + 1 / (smb_s F a : ℝ) ^ 3 * (β ^ (2 * m + 1) * (smb_c9 (2 * (2 * m + 1)) * (K' * q))) := fun x => by
    obtain ⟨h1, h2⟩ := hat x _ pX
    have u := smb_uncut S x pX h1
    have h3 := h2.trans (mul_le_mul_of_nonneg_right nX (by positivity))
    have := (abs_sub_abs_le_abs_sub _ _).trans (u.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have e : β ^ (2 * m + 1) * smb_c9 (2 * (2 * m + 1)) * (K' * q) = β ^ (2 * m + 1) * (smb_c9 (2 * (2 * m + 1)) * (K' * q)) := by ring
    rw [e] at this
    linarith
  have e1 : (F.I a fun x => v x * (F.G a * ∫ χ, sm_q3 J x χ * X χ ^ (2 * m + 1) ∂F.law a t)) = a * F.G a * ∑ x, v x * ∫ χ, smb_cb F a J x χ * X χ ^ (2 * m + 1) ∂F.law a t := by
    unfold sm_Fam.I; rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have : ∀ χ, sm_q3 J x χ * X χ ^ (2 * m + 1) = (a ^ 3)⁻¹ * (smb_cb F a J x χ * X χ ^ (2 * m + 1)) := fun χ => by rw [smb_q3_cb a0]; ring
    simp only [this]; rw [integral_const_mul]; field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity : 0 < a * F.G a)]
  have eV : ∑ x, |v x| = smb_V F a v / a ^ 4 := by unfold smb_V; field_simp
  have h4 : a * F.G a * |∑ x, v x * ∫ χ, smb_cb F a J x χ * X χ ^ (2 * m + 1) ∂F.law a t| ≤ a * F.G a * ∑ x, |v x| * |∫ χ, smb_cb F a J x χ * (X χ ^ (2 * m + 1) * Θ χ) ∂F.law a t|
      + a * F.G a * (1 / (smb_s F a : ℝ) ^ 3 * (β ^ (2 * m + 1) * (smb_c9 (2 * (2 * m + 1)) * (K' * q)))) * (smb_V F a v / a ^ 4) := by
    rw [← eV, mul_assoc (a * F.G a) (1 / _ * _), ← mul_add, mul_sum, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (by positivity)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (px x) (abs_nonneg _)).trans (le_of_eq (by ring))
  refine h4.trans ((add_le_add_left xs _).trans (le_of_eq ?_))
  exact smb_alg1 (T := smb_T F a t Rr) (P := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ)) a0 s0 β0 (by positivity : 0 < 2 * √c) R0 rfl rfl hρ

set_option maxHeartbeats 1600000 in
/-- **Prop. L in the summed form.** -/
theorem smb_Lx (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (HT : sm_Ty F K) (Hd : sm_dec F K) : sm_Lx F K := fun C₀ m C₀0 => by
  obtain ⟨M, K', M1, K1, hat⟩ := smb_aty B D HD HT (p := 2) (by norm_num) 4
  obtain ⟨k, hst⟩ := smb_st_ev B D
  obtain ⟨C, N, hst⟩ := hst C₀ M C₀0 M1
  obtain ⟨c, c1, hal⟩ := smb_al B D HD
  obtain ⟨Cd, n, hd⟩ := Hd
  obtain ⟨cz, Cz, cz0, hz⟩ := B.zs
  set Cβ : ℝ := 4 * smb_c10 k ^ 2 + 8 * (40000 * (81 * k ^ 5)) with hCβ
  have Cβ0 : 0 ≤ Cβ := by positivity
  set CT : ℝ := 2049 * smb_c10 k ^ 2 * (2 ^ 31 * |Cd| * 3) + 2 * (40000 * (81 * k ^ 5)) with hCT
  have CT0 : 0 ≤ CT := by positivity
  have c9a := smb_c9_1 (2 * m); have c9b := smb_c9_1 (2 * m + 1); have c9c := smb_c9_1 (2 * (2 * m + 1))
  set K0 : ℝ := 1 + 2 * F.L ^ 2 + 2 * √c + √((Cβ + 1) * (1 + |K|)) + |C| + 9 + (4 * M) ^ 2 + 10 ^ 6 + (4 * M) ^ (N + 3) * 10 ^ 8 + CT * (1 + |Cz| * |K|) + K' + smb_c9 (2 * m) + smb_c9 (2 * m + 1) + smb_c9 (2 * (2 * m + 1)) * K' + (2 * m + 1) with hK0
  have M0 : 0 ≤ 4 * M := by linarith
  have q1 : 0 ≤ √((Cβ + 1) * (1 + |K|)) := Real.sqrt_nonneg _
  have q2 : 0 ≤ (4 * M) ^ (N + 3) * 10 ^ 8 := by positivity
  have q3 : 0 ≤ CT * (1 + |Cz| * |K|) := by positivity
  have q4 : 0 ≤ smb_c9 (2 * (2 * m + 1)) * K' := by positivity
  have q5 : (0 : ℝ) ≤ 2 * m + 1 := by positivity
  have q6 : 0 ≤ (4 * M) ^ 2 := by positivity
  have q7 : (0 : ℝ) ≤ 2 * F.L ^ 2 := by positivity
  have q8 : 0 ≤ 2 * √c := by positivity
  have q9 := abs_nonneg C
  have K01 : 1 ≤ K0 := by linarith
  have kk : (2 * (F.L : ℝ) ^ 2 ≤ K0 ∧ 2 * √c ≤ K0 ∧ √((Cβ + 1) * (1 + |K|)) ≤ K0 ∧ |C| ≤ K0 ∧ 9 ≤ K0 ∧ (4 * M) ^ 2 ≤ K0 ∧ 10 ^ 6 ≤ K0) := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have kl : ((4 * M) ^ (N + 3) * 10 ^ 8 ≤ K0 ∧ CT * (1 + |Cz| * |K|) ≤ K0 ∧ K' ≤ K0 ∧ smb_c9 (2 * m) ≤ K0 ∧ smb_c9 (2 * m + 1) ≤ K0 ∧ smb_c9 (2 * (2 * m + 1)) * K' ≤ K0 ∧ (2 * m + 1 : ℝ) ≤ K0) := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  clear_value K0
  obtain ⟨kk1, kk2, kk3, kk4, kk5, kk6, kk7⟩ := kk
  obtain ⟨kl1, kl2, kl3, kl4, kl5, kl6, kl7⟩ := kl
  refine ⟨10 ^ 11 * K0 ^ 30 * (Cβ + 1) ^ m, ?_⟩
  filter_upwards [hat, hst, hal, hd, hz, D.pd, sm_newk B D, smb_sz B, B.side, smb_Rb_ev (show 0 < (4 * (|C| + 3))⁻¹ by positivity), smb_Rb_ev one_pos, smb_Rb_big B (show (0 : ℝ) ≤ 4 * k by positivity), smb_pl_ev 1, smb_pl_ev 2, smb_pl_ev (N + 4), smb_pl_ev (n + 1)]
    with a hat hst hal hd hz hD New Z sd R1 R2 R3 P1 P2 P3 P4 t ht J u HL v hv
  obtain ⟨Θ, ℓ, zb, S⟩ := hst t ht.1 J u HL
  have a0 := Z.a0; have g0 := Z.g0; have l1 := Z.l1
  have G0 := S.G0
  have C1 := S.C1
  have eC : |C| = C := abs_of_pos (by linarith)
  have l0 : 0 < bx_LL a := by linarith
  have A := S.A
  have S0 := smb_S_nn B A
  have y1 := smb_y1 l1
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast S.s1
  have R0 : 0 < sm_Rb a := by have := S.ρ1; by_contra h; have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) a0.le; linarith
  have kr : 4 * (a * (k * smb_s F a)) ≤ 1 := by refine le_trans (le_of_eq (by ring)) (R3.trans R2)
  have z0 : 0 ≤ F.zs a := le_trans (by positivity) hz.1
  set β := √((Cβ + 1) * (1 + F.S a t)) with hβ
  have β2 : β ^ 2 = (Cβ + 1) * (1 + F.S a t) := Real.sq_sqrt (by positivity)
  have β1 : 1 ≤ β := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ β ^ 2 := by
    rw [β2]; exact (smb_hX_GG B A (by linarith) Z.hs).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have W := smb_mkCx B hD.2 (New t ht.1) S c1 β1 (hal t ht) hX
  have q0 : 0 < (bx_LL a ^ 4)⁻¹ := by positivity
  have sR : sm_Rb a * (4 * (C + 3)) ≤ 1 := by
    rw [eC] at R1
    calc _ ≤ (4 * (C + 3))⁻¹ * (4 * (C + 3)) := by gcongr
      _ = 1 := by field_simp
  obtain ⟨hP, main⟩ := smb_Lx1 S W m rfl R0 K1 q0.le (fun x => (hv x).1) (fun x => (hv x).2) sR (hat t ht J W.J0 W.J1)
  obtain ⟨V0, V1, T0, V2⟩ := smb_VV Z B.pw sd.1 hv
  obtain ⟨Tt0, Tt1⟩ := smb_TT B A Z kr sd.1 (abs_nonneg Cd) z0 fun x f h h' => (hd t ht x f h h').trans (by
    have : 0 ≤ sm_pl a n := pow_nonneg (Real.log_nonneg (by linarith)) _
    have h2 : 0 ≤ min (1 + F.S a t) ((1 + F.zs a * F.S a t) / (1 + F.nr a x ^ 2)) := le_min (by linarith) (by positivity)
    gcongr; exact le_abs_self Cd)
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs B Z
  have Sy : F.S a t ≤ |K| * smb_y a ^ 100 := by rw [smb_y100 l1]; exact ht.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have y100 : 1 ≤ smb_y a ^ 100 := one_le_pow₀ y1
  have hβ' : β ≤ √((Cβ + 1) * (1 + |K|)) * smb_y a ^ 50 := by
    have e : smb_y a ^ 50 = √(smb_y a ^ 100) := by rw [show smb_y a ^ 100 = (smb_y a ^ 50) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  have hU : ∀ i, 0 ≤ sh_u (4 * M) (F.g a) ^ i := fun i => pow_nonneg (Real.sqrt_nonneg _) i
  have U2 : sh_u (4 * M) (F.g a) ^ 2 ≤ (4 * M) ^ 2 * smb_y a := (smb_upl Z (show 1 ≤ 4 * M by linarith) 2).trans (by gcongr)
  have UW : sh_u (4 * M) (F.g a) ^ (N + 3) * (F.g a * smb_V F a v + smb_Vθ F a v) ≤ (4 * M) ^ (N + 3) * 10 ^ 8 * smb_y a := by
    have p0 : 0 ≤ sm_pl a (N + 3) := pow_nonneg (Real.log_nonneg (by linarith)) _
    calc _ ≤ ((4 * M) ^ (N + 3) * sm_pl a (N + 3)) * (10 ^ 8 * sm_pl a 1) := mul_le_mul (smb_upl Z (show 1 ≤ 4 * M by linarith) (N + 3)) V2 (by positivity) (by positivity)
      _ = (4 * M) ^ (N + 3) * 10 ^ 8 * sm_pl a (N + 4) := by unfold sm_pl; ring
      _ ≤ _ := by gcongr
  have Vy : smb_V F a v ≤ 10 ^ 6 * smb_y a ^ 201 := by
    calc _ ≤ 10 ^ 6 * bx_LL a * sm_pl a 1 := V1
      _ ≤ 10 ^ 6 * bx_LL a * smb_y a := by gcongr
      _ = _ := by rw [← smb_y200 l1]; ring
  have Ty : smb_T F a t (4 * √(bx_LL a)) ≤ CT * (1 + |Cz| * |K|) * smb_y a ^ 168 := by
    have z1 : F.zs a ≤ |Cz| * smb_y a ^ 67 := by
      refine hz.2.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
      rw [smb_y_pow l1]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have y167 : 1 ≤ smb_y a ^ 167 := one_le_pow₀ y1
    have h1 : 1 + F.zs a * F.S a t ≤ (1 + |Cz| * |K|) * smb_y a ^ 167 := by
      calc _ ≤ 1 + (|Cz| * smb_y a ^ 67) * (|K| * smb_y a ^ 100) := by gcongr
        _ = 1 + |Cz| * |K| * smb_y a ^ 167 := by ring
        _ ≤ _ := by linarith
    calc _ ≤ CT * (sm_pl a (n + 1) * (1 + F.zs a * F.S a t)) := Tt1
      _ ≤ CT * (smb_y a * ((1 + |Cz| * |K|) * smb_y a ^ 167)) := by gcongr
      _ = _ := by ring
  have e4 : (bx_LL a ^ 4)⁻¹ = 1 / smb_y a ^ 800 := by rw [← smb_y200 l1, one_div]; ring
  have Py : √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) ≤ K' / smb_y a ^ 400 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hP.trans ?_⟩
    rw [e4]
    calc _ = K' ^ 1 * (1 / smb_y a ^ 800) := by ring
      _ ≤ K' ^ 2 * (1 / smb_y a ^ 800) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K1 (by norm_num)) (by positivity)
      _ = _ := by field_simp
  have Qy : smb_c9 (2 * (2 * m + 1)) * (K' * (bx_LL a ^ 4)⁻¹) ≤ smb_c9 (2 * (2 * m + 1)) * K' / smb_y a ^ 400 := by
    rw [e4]
    calc _ = smb_c9 (2 * (2 * m + 1)) * K' * (1 / smb_y a ^ 800) := by ring
      _ ≤ smb_c9 (2 * (2 * m + 1)) * K' * (1 / smb_y a ^ 400) := by
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ y1 (by norm_num))) q4
      _ = _ := by ring
  have fin := smb_alg2 (K := K0) (y := smb_y a) (l := (a * smb_s F a : ℝ)⁻¹) (A := 2 * √c) (β := β) (R := sm_Rb a) (C := C) (G := F.G a) (g := F.g a) (U := sh_u (4 * M) (F.g a)) (V := smb_V F a v) (W := F.g a * smb_V F a v + smb_Vθ F a v)
    (T := smb_T F a t (4 * √(bx_LL a))) (P := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ)) (c8 := smb_c9 (2 * m)) (c9 := smb_c9 (2 * m + 1)) (q := smb_c9 (2 * (2 * m + 1)) * (K' * (bx_LL a ^ 4)⁻¹)) (μ := 2 * m + 1) (N := N)
    K01 y1 (by positivity) q8 (by linarith) (by linarith) G0.le g0.le (Real.sqrt_nonneg _) V0 (by positivity) Tt0 (Real.sqrt_nonneg _) (by linarith) (by linarith) (by positivity) q5
    (i1.trans (by gcongr)) kk2 (hβ'.trans (by gcongr)) i2 (eC ▸ kk4) (i3.trans (by gcongr)) (i4.trans (by gcongr)) (U2.trans (by gcongr)) (Vy.trans (by gcongr))
    (UW.trans (by gcongr)) (Ty.trans (by gcongr)) (Py.trans (by gcongr)) kl4 kl5 (Qy.trans (by gcongr)) kl7
  refine main.trans ((mul_le_mul_of_nonneg_left fin (by positivity)).trans (le_of_eq ?_))
  rw [i5, pow_mul, β2, mul_pow]; ring

/-- **Package P5**: Prop. L, in `L^p` and summed. -/
theorem smb_P5 : sm_P5 := fun Nc L q Cp CR Cg Ct => ⟨1, one_pos, fun F _ _ _ _ _ _ _ _ B D K K0 HD HT H51 Hd => ⟨smb_L B D HD HT, smb_Lx B D HD HT Hd⟩⟩
end Rg
