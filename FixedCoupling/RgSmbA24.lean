import FixedCoupling.RgSmbA23
/-!
# P4, part 24: the bound of the average at all scales `r ≥ C₂ s`, for `a → 0`: `smb_scale`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

noncomputable def smb_K1 (k : ℕ) (C R : ℝ) : ℝ := 32 * (smb_c1 k * (625 * C) ^ 2 / R ^ 8 * 10 ^ 19) + 32
noncomputable def smb_K2 (C₀ C : ℝ) : ℝ := 32 * (625 * C₀ * C) ^ 2 + 16 * (10 ^ 9 * C) + 3072
def smb_C2 (k : ℕ) : ℕ := 81 * k ^ 6 * 2 ^ 18
lemma smb_C2_pos {k : ℕ} (k1 : 1 ≤ k) : 1 ≤ smb_C2 k := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos k1 6)) (by norm_num)
lemma smb_C2_k {k : ℕ} (k1 : 1 ≤ k) : k ≤ smb_C2 k := by
  unfold smb_C2
  calc k = 1 * k ^ 1 := by ring
    _ ≤ (81 * 2 ^ 18) * k ^ 6 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right k1 (by norm_num))
    _ = _ := by ring

/-- The choice of the radius `R` of the local propagator. -/
lemma smb_R (k : ℕ) {C Cw : ℝ} (C1 : 1 ≤ C) (Cw0 : 0 ≤ Cw) (c10 : 0 < smb_c1 k) : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ C * R ≤ 1 ∧ 16 * (smb_c1 k * (16000 * Cw * C ^ 3 * R ^ 2) ^ 2) * 429981696 ≤ 1 / 4 := by
  set X := smb_c1 k * (16000 * Cw * C ^ 3) ^ 2 * 429981696 with hX
  have X0 : 0 ≤ X := by positivity
  set Y := 1 + 64 * X with hY
  have Y1 : 1 ≤ Y := by linarith
  set R := 1 / (C * Y) with hR
  have CY : 1 ≤ C * Y := one_le_mul_of_one_le_of_one_le C1 Y1
  have R0 : 0 < R := by positivity
  have R1 : R ≤ 1 := by rw [hR, div_le_one (by positivity)]; exact CY
  have CR : C * R ≤ 1 := by
    have : C * R = 1 / Y := by rw [hR]; field_simp
    rw [this, div_le_one (by positivity)]; exact Y1
  have RY : R * Y ≤ 1 := by
    have : R * Y = 1 / C := by rw [hR]; field_simp
    rw [this, div_le_one (by positivity)]; exact C1
  refine ⟨R, R0, R1, CR, ?_⟩
  have e : 16 * (smb_c1 k * (16000 * Cw * C ^ 3 * R ^ 2) ^ 2) * 429981696 = 16 * X * R ^ 4 := by rw [hX]; ring
  have h4 : R ^ 4 ≤ R := by simpa using pow_le_pow_of_le_one R0.le R1 (show 1 ≤ 4 by norm_num)
  have h5 : 16 * X * R ^ 4 ≤ 16 * X * R := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [e]; nlinarith

/-- One spacing, the smallness of the exceptional set used. -/
theorem smb_scale2 {a t : ℝ} {k : ℕ} {C : ℝ} {J u : F.Site a → F.Site a → ℝ} {r : ℕ} (B : sm_Base F) (A : smb_At F a t k) (Lw : smb_Law F a t) (sC : (F.C1 a).IsSymm) (Z : smb_Sz F a) (col : ∀ u : F.Site a, |∑ x, F.kk a x u - 1| ≤ 1 / 2 ^ 18)
    {R Cw C' M C₀ : ℝ} {c' : ℕ} (H : smb_LPl F a C (R / a) J u) (R0 : 0 < R) (hC : C * R ≤ 1) (hs : a * smb_s F a ≤ R) (as : a * smb_s F a ≤ 1 / 200) (Cw0 : 0 ≤ Cw) (M1 : 1 ≤ M) (C'0 : 0 < C') (C₀0 : 0 < C₀)
    (lu : 0 < F.p a ∧ ∀ x, (0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ Cw * a ^ 2) ∧ |F.p a * F.tl a t x| ≤ Cw * a ^ 2)
    {V₀ : (F.par a).Pot} (LO : sh_LastOut (F.par a) (F.m a) a C' c' (4 * M) (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) V₀ (F.fl a t).1 (F.fl a t).2)
    (er : smb_err ((F.L : ℝ) ^ F.J a) (smb_s F a) C' c' (sh_u (4 * M) (F.g a)) (F.G a) (F.g a) a (Cw * a ^ 2) ≤ (smb_c4 C F.q.P 1 * (1.25 * 10 ^ 10))⁻¹ * a ^ 3)
    (cΘ : ∃ Θ : (F.par a).Fld → ℝ, sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ ∧ (∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) ∧ tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    (l1 : 32 * (F.L : ℝ) ^ 2 ≤ bx_LL a) (l2 : 64 * smb_c1 k * 429981696 ≤ bx_LL a)
    (hr1 : smb_C2 k * smb_s F a ≤ r) (hr2 : a * r ≤ 4) (hP : (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ 3)⁻¹)
    (hκ : 16 * (smb_c1 k * (16000 * Cw * C ^ 3 * R ^ 2) ^ 2) * 429981696 ≤ 1 / 4) :
    a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 ≤ smb_K1 k C R * (a ^ 2 * (1 + F.S a t)) + smb_K2 C₀ C / (r : ℝ) ^ 2 := by
  have a0 := Z.a0
  have ll := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have k1 := A.K.k1
  have s1 := A.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have c10 := smb_c1_pos k1
  have r1 : 1 ≤ r := (Nat.succ_le_of_lt (Nat.mul_pos (smb_C2_pos k1) s1)).trans hr1
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have kr : k * smb_s F a ≤ r := le_trans (Nat.mul_le_mul_right _ (smb_C2_k k1)) hr1
  have hθ : 81 * (k : ℝ) ^ 6 * smb_s F a / r + 1 / 2 ^ 18 ≤ 1 / 2 ^ 17 := by
    have h : (81 * (k : ℝ) ^ 6 * 2 ^ 18) * smb_s F a ≤ r := by unfold smb_C2 at hr1; exact_mod_cast hr1
    have : 81 * (k : ℝ) ^ 6 * smb_s F a / r ≤ 1 / 2 ^ 18 := by rw [div_le_div_iff₀ r0 (by positivity)]; linarith
    linarith [show (1 : ℝ) / 2 ^ 18 + 1 / 2 ^ 18 = 1 / 2 ^ 17 by norm_num]
  have hK : (F.C1 a)⁻¹.IsSymm := by
    unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  have P0 : 0 ≤ (bx_LL a ^ 3)⁻¹ := by positivity
  have pl : √(bx_LL a ^ 3)⁻¹ ≤ (bx_LL a)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity), inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have P1 : √(bx_LL a ^ 3)⁻¹ * r ≤ smb_s F a := by
    refine (sq_le_sq₀ (by positivity) s0.le).1 ?_
    rw [mul_pow, Real.sq_sqrt P0]
    have lam := Z.lam B
    have h1 : (a * r) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) hr2 2
    have h2 : 32 * (F.L : ℝ) ^ 2 * bx_LL a ≤ bx_LL a ^ 3 := by
      calc _ ≤ bx_LL a * bx_LL a := mul_le_mul_of_nonneg_right l1 l0.le
        _ ≤ _ := by nlinarith
    rw [inv_mul_le_iff₀ (by positivity)]
    have a2 : 0 < a ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ a2
    calc a ^ 2 * (r : ℝ) ^ 2 ≤ 16 * 1 := by nlinarith
      _ ≤ 16 * (2 * F.L ^ 2 * (a * smb_s F a) ^ 2 * bx_LL a) := by linarith
      _ = a ^ 2 * (smb_s F a : ℝ) ^ 2 * (32 * (F.L : ℝ) ^ 2 * bx_LL a) := by ring
      _ ≤ a ^ 2 * (smb_s F a : ℝ) ^ 2 * bx_LL a ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hc : 8 * (2 * smb_c1 k * √(bx_LL a ^ 3)⁻¹) * 429981696 ≤ 1 / 4 := by
    calc _ ≤ 8 * (2 * smb_c1 k * (bx_LL a)⁻¹) * 429981696 := by gcongr
      _ = 1 / 4 * ((64 * smb_c1 k * 429981696) / bx_LL a) := by ring
      _ ≤ 1 / 4 * 1 := mul_le_mul_of_nonneg_left ((div_le_one l0).2 l2) (by norm_num)
      _ = _ := by norm_num
  exact smb_scale1 B A Lw hK Z col H R0 rfl hC hs as Cw0 M1 C'0 C₀0 lu LO er cΘ r1 kr hr2 hθ
    (P := √(bx_LL a ^ 3)⁻¹) (by rw [Real.sq_sqrt P0]; exact hP) (Real.sqrt_nonneg _) P1 hκ hc

theorem smb_scale (B : sm_Base F) (D : sm_Dict F) (Lx : sm_LPex F) : ∃ (k C₂ : ℕ) (K : ℝ), 1 ≤ C₂ ∧ 0 < K ∧ (∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smb_At F a t k) ∧ ∀ M : ℝ, 1 ≤ M → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t →
    (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ 3)⁻¹ → ∀ r : ℕ, C₂ * smb_s F a ≤ r → a * r ≤ 4 →
      a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 ≤ K * (a ^ 2 * (1 + F.S a t) + 1 / (r : ℝ) ^ 2) := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨C0, C00, hL⟩ := Lx
  obtain ⟨C₀, C₀0, hΘ⟩ := sh1_Typ_cut
  set C := max C0 1 with hC
  have C1 : 1 ≤ C := le_max_right _ _
  by_cases k1 : 1 ≤ k
  swap
  · refine ⟨k, 1, 1, le_rfl, one_pos, hA, fun M M1 => ?_⟩
    filter_upwards [hA] with a A t ht
    exact absurd (A t ht).K.k1 k1
  have c10 := smb_c1_pos k1
  have Ct := B.Ct
  have Cw0 : 0 ≤ 6 * F.Ct := by positivity
  obtain ⟨R, R0, R1, CR, hκ⟩ := smb_R k C1 Cw0 c10
  have k10 : 0 < smb_K1 k C R := by unfold smb_K1; positivity
  have k20 : 0 < smb_K2 C₀ C := by unfold smb_K2; positivity
  refine ⟨k, smb_C2 k, smb_K1 k C R + smb_K2 C₀ C, smb_C2_pos k1, by positivity, hA, fun M M1 => ?_⟩
  obtain ⟨C', c', C'0, hlast⟩ := B.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨Cc, hc1⟩ := D.c1
  have cc : 0 < (smb_c4 C F.q.P 1 * (1.25 * 10 ^ 10))⁻¹ := by unfold smb_c4; positivity
  have er := smb_err_ev B C'0.le Cw0 (show 1 ≤ 4 * M by linarith) c' cc
  filter_upwards [hA, hL, hlast, hc1, D.law, smb_sz B, smb_col B D (show (0 : ℝ) < 1 / 2 ^ 18 by norm_num), smb_Rb_ev R0, smb_as_ev B R0, smb_as_ev B (show (0 : ℝ) < 1 / 200 by norm_num), smb_lump B, er,
    sm_LL.eventually_ge_atTop (32 * (F.L : ℝ) ^ 2), sm_LL.eventually_ge_atTop (64 * smb_c1 k * 429981696)] with a A L last c1 law Z col Rb as1 as2 lu er l1 l2 t ht hP r hr1 hr2
  have A := A t ht
  have a0 := Z.a0
  obtain ⟨J, u, H⟩ := L R Rb R1
  have s1 := A.K.s1
  have aR : a ≤ R := le_trans (le_mul_of_one_le_right a0.le (by exact_mod_cast s1)) as1
  have Hl := smb_lp (smb_LP_mono H (le_max_left C0 1) a0 R0) (by have := B.P8; omega) a0 s1 aR C1
  have fin := smb_scale2 B A (law t ht).2 c1.2.1 Z col Hl R0 CR as1 as2 Cw0 M1 C'0 C₀0 (lu t ht) (last t ht) er (hΘ (F.par a) (F.m a) M (F.g a) (by linarith) Z.g0 (by linarith [Z.g3])) l1 l2 hr1 hr2 hP hκ
  have S0 := smb_S_nn B A
  refine fin.trans ?_
  have x0 : 0 ≤ a ^ 2 * (1 + F.S a t) := by positivity
  have y0 : 0 ≤ 1 / (r : ℝ) ^ 2 := by positivity
  have e : smb_K2 C₀ C / (r : ℝ) ^ 2 = smb_K2 C₀ C * (1 / (r : ℝ) ^ 2) := by ring
  rw [e]
  nlinarith [mul_nonneg k10.le y0, mul_nonneg k20.le x0]
end Rg
