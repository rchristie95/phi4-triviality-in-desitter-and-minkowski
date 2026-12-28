import FixedCoupling.RgSmcB14
/-!
# Prop. S, part B15: `smc_key` : the second moment `T` of `β` against `T^{1/2}`, the shell and the cubic term
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The cubic term. -/
noncomputable def smc_Pq (F : sm_Fam) (a : ℝ) (g : F.Site a → ℝ) (χ : F.Fld a) : ℝ := F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y

theorem smc_key (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (HT : sm_Ty F K) (C₀ : ℝ) (C1 : 1 ≤ C₀) : ∃ Cκ : ℝ, 1 ≤ Cκ ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (b : F.Site a → ℝ),
    F.nr a x ≤ sm_A a → smc_Bump C₀ (sm_Rb a) a x b → ∃ g e : F.Site a → ℝ, smc_Dr F a (Cκ * sm_pl a 4) (2 * F.tau a t) x b g e ∧
      smb_N F a t (smc_w F a b) ^ 2 ≤ smb_N F a t (smc_w F a b) * (smb_N F a t (fun y => a ^ 3 * e y) + 2) + |∑ y, smc_w F a b y * smc_U F a g y| + 1
        + |∫ χ, (∑ y, smc_w F a b y * χ y) * smc_Pq F a g χ ∂F.law a t| := by
  obtain ⟨Cκ, Cκ1, hdir⟩ := smc_dirB B C₀ C1
  obtain ⟨k, hA⟩ := smc_At_ev B D
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD C₀ C1
  obtain ⟨M, M1, hTy⟩ := HT 8
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨C', c', C'0, hlast⟩ := B.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  refine ⟨Cκ, Cκ1, ?_⟩
  set W1 := CΘ * (k * Cκ * cQ ^ 3) + 2 * Cc + 25 * (81 * k ^ 5 * Cκ) * Cc ^ 2 with hW1
  filter_upwards [hdir, hA, hcr, hTy, hlast, hQ, smc_tl B |>.choose_spec.2, sma_ok B, smc_pl1, smc_rem B D hA (M := 4 * M) C'0.le (by linarith) (by linarith : 0 ≤ Cκ) c' 4, smc_small W1 4 (show (0 : ℝ) < 1 by norm_num) one_pos, D.c1.choose_spec]
    with a hdir hA hcr hTy last Q htl ok pl hrem sml hc1 t ht x b hx hb
  have A := hA.1 t ht.1
  obtain ⟨v1, c1b, hcr⟩ := hcr t ht
  obtain ⟨Gb, -⟩ := hcr x b hb
  have a0 := A.O.a0
  have hτ := (htl t ht.1).1
  obtain ⟨g, e, R⟩ := hdir _ hτ.1 hτ.2 x b hx hb
  refine ⟨g, e, R, ?_⟩
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have g0 := Q.Z.g0
  have g1 : F.g a < 1 := by linarith [Q.Z.g3]
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Q.Z.G1]
  have G1 : F.G a ≤ 1 := by by_contra h; nlinarith [Q.Z.G2, Q.Z.l1]
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast Q.s1
  have p4 : 1 ≤ sm_pl a 4 := smc_pl_one pl 4
  have κ0 : 0 ≤ Cκ * sm_pl a 4 := by positivity
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht.1
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 g1
  have sC := hc1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  have pP : smc_Po (smc_Pq F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  have sc := smc_score B A hK (β := smc_w F a b) (h := fun y => a * smc_H g y) (e := fun y => a ^ 3 * e y) (U := smc_U F a g) L CΘ0.le cΘ oΘ sΘ (smc_Uinv B ok g) zero_le_one pP
    (fun χ hχ => hrem t ht.1 κ0 le_rfl R L T Co χ hχ)
  refine sc.trans ?_
  -- the atypical part
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q1 : q ≤ (bx_LL a ^ 4)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hTy t ht).trans (le_of_eq ?_)⟩
    rw [← inv_pow, ← inv_pow]; ring
  have A2 : sm_A a ^ 2 ≤ bx_LL a := by
    have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have gs : ∑ y, |g y| ≤ Cκ * sm_pl a 4 * bx_LL a / a ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have := R.g1.trans (mul_le_mul_of_nonneg_left A2 κ0)
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have u1 : 1 ≤ sh_u M (F.g a) := smb_u1 Q.Z M1
  have t1 : CΘ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) * q ≤ CΘ * (k * Cκ * cQ ^ 3) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) := by
    have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
    have h1 := smc_U_ph A.K hA.2 a0 g (v := sh_u M (F.g a)) (by linarith)
    rw [es]
    have h2 : k * a / (sh_u M (F.g a) * (smb_s F a : ℝ) ^ 3) * ∑ z, |g z| ≤ k * (Cκ * sm_pl a 4) * bx_LL a * (cQ ^ 3 * bx_LL a) := by
      have y3 : (a * smb_s F a : ℝ)⁻¹ ^ 3 ≤ cQ ^ 3 * bx_LL a := by
        calc _ ≤ (cQ * bx_LL a ^ (51 / 200 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) Q.as2 3
          _ = cQ ^ 3 * bx_LL a ^ (153 / 200 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
          _ ≤ cQ ^ 3 * bx_LL a ^ (1 : ℝ) := by gcongr; norm_num
          _ = _ := by rw [Real.rpow_one]
      calc _ ≤ k * a / (1 * (smb_s F a : ℝ) ^ 3) * (Cκ * sm_pl a 4 * bx_LL a / a ^ 4) := by gcongr
        _ = k * (Cκ * sm_pl a 4) * bx_LL a * (a * smb_s F a : ℝ)⁻¹ ^ 3 := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ CΘ * (k * (Cκ * sm_pl a 4) * bx_LL a * (cQ ^ 3 * bx_LL a)) * (bx_LL a ^ 4)⁻¹ := by gcongr; exact h1.trans h2
      _ = CΘ * (k * Cκ * cQ ^ 3) * sm_pl a 4 * (bx_LL a ^ 2)⁻¹ := by field_simp
      _ ≤ CΘ * (k * Cκ * cQ ^ 3) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; gcongr; exact le_self_pow₀ L1 (by norm_num)
  have t2 : (√3 * F.GGk a t (smc_w F a b) (smc_w F a b) + √(∫ χ, ((∑ x, smc_w F a b x * χ x) * smc_Pq F a g χ) ^ 2 ∂F.law a t)) * q ≤ (2 * Cc + 25 * (81 * k ^ 5 * Cκ) * Cc ^ 2) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) := by
    have h1 := smc_mq B A v1 c1b Gb (G := F.G a) (smc_U F a g)
    have h2 : √(∫ χ, ((∑ x, smc_w F a b x * χ x) * smc_Pq F a g χ) ^ 2 ∂F.law a t) ≤ 25 * (81 * k ^ 5 * Cκ * sm_pl a 4) * Cc ^ 2 * bx_LL a ^ 3 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
      have h3 : ∑ y, |smc_U F a g y| ≤ a * (81 * k ^ 5 * (Cκ * sm_pl a 4 * bx_LL a / a ^ 4)) := (smc_U_l1 A.K a0 g).trans (by gcongr)
      have h4 := sum_nonneg fun y (_ : y ∈ (univ : Finset (F.Site a))) => abs_nonneg (smc_U F a g y)
      calc _ ≤ 600 * 1 ^ 2 * (a * (81 * k ^ 5 * (Cκ * sm_pl a 4 * bx_LL a / a ^ 4))) ^ 2 * (Cc * bx_LL a * (Cc * a ^ 2 * bx_LL a) ^ 3) := by gcongr
        _ = 600 * (81 * k ^ 5 * Cκ * sm_pl a 4) ^ 2 * Cc ^ 4 * bx_LL a ^ 6 := by field_simp
        _ ≤ 625 * (81 * k ^ 5 * Cκ * sm_pl a 4) ^ 2 * Cc ^ 4 * bx_LL a ^ 6 := by gcongr; norm_num
        _ = _ := by ring
    have s3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have gn := smb_GGk_nn (t := t) B r0 (smc_w F a b) (smc_w F a b)
    calc _ ≤ (2 * (Cc * bx_LL a) + 25 * (81 * k ^ 5 * Cκ * sm_pl a 4) * Cc ^ 2 * bx_LL a ^ 3) * (bx_LL a ^ 4)⁻¹ := by gcongr
      _ ≤ (2 * (Cc * bx_LL a ^ 3 * sm_pl a 4) + 25 * (81 * k ^ 5 * Cκ * sm_pl a 4) * Cc ^ 2 * bx_LL a ^ 3) * (bx_LL a ^ 4)⁻¹ := by
          have e1 : Cc * bx_LL a ≤ Cc * bx_LL a ^ 3 * sm_pl a 4 := by
            have e2 : Cc * bx_LL a ≤ Cc * bx_LL a ^ 3 := mul_le_mul_of_nonneg_left (le_self_pow₀ L1 (by norm_num)) (by linarith)
            exact e2.trans (le_mul_of_one_le_right (by positivity) p4)
          exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left e1 zero_le_two) le_rfl) (by positivity)
      _ = _ := by rw [Real.rpow_neg_one]; field_simp
  have W : CΘ * (k * Cκ * cQ ^ 3) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) + (2 * Cc + 25 * (81 * k ^ 5 * Cκ) * Cc ^ 2) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) ≤ 1 := by
    refine le_trans (le_of_eq ?_) sml; rw [hW1]; ring
  have n1 : 0 ≤ CΘ * (k * Cκ * cQ ^ 3) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) := by positivity
  have n2 : 0 ≤ (2 * Cc + 25 * (81 * k ^ 5 * Cκ) * Cc ^ 2) * sm_pl a 4 * bx_LL a ^ (-1 : ℝ) := by positivity
  have t1' := t1.trans (show _ ≤ (1 : ℝ) by linarith)
  have t2' := t2.trans (show _ ≤ (1 : ℝ) by linarith)
  have N0 := smb_N_nn (F := F) (t := t) (smc_w F a b)
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ N0) le_rfl) t2') le_rfl
  linarith
end Rg
