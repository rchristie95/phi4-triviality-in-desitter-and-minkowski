import FixedCoupling.RgSmcB17
import FixedCoupling.RgSmChk
/-!
# Prop. S, part B18: the cube of the local average: `smc_Crow`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_GGk_sq (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (c : ℝ) (h : F.Site a → ℝ) : F.GGk a t (fun z => c * h z) (fun z => c * h z) = c ^ 2 * F.GGk a t h h := by
  rw [smb_GGk_smul, smb_GGk_symm hD, smb_GGk_smul, ← mul_assoc, ← pow_two, sq_abs]

lemma smc_J_Bump (B : sm_Base F) {C₀ CL : ℝ} {J u : F.Site a → F.Site a → ℝ} (a0 : 0 < a) (hR : 0 < sm_Rb a) (h : sm_LP F a (sm_Rb a) CL J u) (hC : CL ≤ C₀) (y : F.Site a) : smc_Bump C₀ (sm_Rb a) a y fun z => J y z / a ^ 4 := fun z => by
  obtain ⟨h1, h2⟩ := sm_J_bump a0 hR h y
  have h3 := h2 0 (by have := B.P8; omega) Fin.elim0 z
  simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, pow_zero, mul_one] at h3
  refine ⟨(h1 z).1, (le_abs_self _).trans (h3.trans ?_), fun e => ((h1 z).2 e).trans (by gcongr)⟩
  rw [inv_pow]; gcongr

/-- `Ω² ≤ 16 min(1, z²/(1+r)⁴)` and `min(1, z²/(1+r)⁴) ≤ z Ω`. -/
lemma smc_O_min {z : ℝ} (z1 : 1 ≤ z) (y : F.Site a) : F.Om a y ^ 2 ≤ 16 * min 1 (z ^ 2 / (1 + F.nr a y) ^ 4) ∧ min 1 (z ^ 2 / (1 + F.nr a y) ^ 4) ≤ z * F.Om a y := by
  have r0 := smc_nr_nn y
  set r := F.nr a y with hr
  have e : F.Om a y = 2 / (1 + r ^ 2) := smc_O_eq y
  have h1 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (1 - r)]
  have h2 : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  have p : 0 < 1 + r ^ 2 := by positivity
  have p1 : 0 < (1 + r) ^ 2 := by positivity
  constructor
  · rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · have := smc_O_le (a := a) y; have := smc_O_pos (a := a) y
      change smc_O a y ^ 2 ≤ _; nlinarith
    · rw [e, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((1 + r) ^ 2) ^ 2 ≤ (2 * (1 + r ^ 2)) ^ 2 := pow_le_pow_left₀ p1.le h1 2
      have z2 : 1 ≤ z ^ 2 := one_le_pow₀ z1
      calc 2 ^ 2 * (1 + r) ^ 4 = 4 * ((1 + r) ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 * (1 + r ^ 2)) ^ 2 := by gcongr
        _ = 16 * 1 * (1 + r ^ 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
  · set q := z / (1 + r) ^ 2 with hq
    have q0 : 0 ≤ q := by positivity
    have : z ^ 2 / (1 + r) ^ 4 = q ^ 2 := by rw [hq, div_pow]; congr 1; ring
    rw [this]
    have h3 : min 1 (q ^ 2) ≤ q := by
      rcases le_total q 1 with h | h
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact (min_le_left _ _).trans h
    refine h3.trans ?_
    rw [hq, e, div_eq_mul_inv, div_eq_mul_inv]
    have : ((1 + r) ^ 2)⁻¹ ≤ (1 + r ^ 2)⁻¹ := inv_anti₀ p h2
    have : 0 < (1 + r ^ 2)⁻¹ := by positivity
    gcongr; linarith

set_option maxHeartbeats 2000000 in
theorem smc_Crow (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (HD : sm_D F K) (h52 : sm_52 F K) {CL : ℝ} (C₀ : ℝ) (C1 : 1 ≤ C₀) (hCL : CL ≤ C₀) {C2 : ℝ} (C20 : 0 ≤ C2) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ J u, sm_LP F a (sm_Rb a) CL J u → ∀ (x : F.Site a) (b g : F.Site a → ℝ), smc_Bump C₀ (sm_Rb a) a x b → smc_Us F a (C2 * sm_pl a 5) x b g →
      ∀ Sg : ℝ, 1 ≤ Sg → smb_N F a t (smc_w F a b) ^ 2 ≤ Sg → (∀ (y : F.Site a) (b' : F.Site a → ℝ), F.nr a y ≤ 16 * sm_A a → smc_Bump C₀ (sm_Rb a) a y b' → smb_N F a t (smc_w F a b') ^ 2 ≤ Sg) →
      F.G a * (a ^ 3 * ∑ y, |smc_U F a g y| * |∫ χ, sm_Mx J y χ ^ 3 * ∑ z, smc_w F a b z * χ z ∂F.law a t|) ≤ smb_N F a t (smc_w F a b) + Sg / 100 + 1 := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨CV, n, CV0, hV⟩ := smc_V B h52 hA C₀ C1
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD C₀ C1
  obtain ⟨c, c1, hQ⟩ := smc_Q_ev B
  obtain ⟨X1, hX1⟩ : ∃ z : ℝ, z = 4 * (81 * (k : ℝ) ^ 5 * 2049 ^ 3) ^ 2 + 81 * k ^ 5 * 8 * 40000 := ⟨_, rfl⟩
  have X10 : 0 ≤ X1 := by rw [hX1]; positivity
  obtain ⟨d, hd⟩ : ∃ z : ℝ, z = 162 * C₀ ^ 5 * (1 + C₀) ^ 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  obtain ⟨Cd, hCd⟩ : ∃ z : ℝ, z = d ^ 2 * X1 := ⟨_, rfl⟩
  have Cd0 : 0 ≤ Cd := by rw [hCd]; positivity
  obtain ⟨Vc, hVc⟩ : ∃ z : ℝ, z = CV + 16 * Cd + 1 := ⟨_, rfl⟩
  have Vc0 : 0 < Vc := by rw [hVc]; positivity
  obtain ⟨c4, hc4⟩ : ∃ z : ℝ, z = 4 * ((Cd + 1) ^ 2 * (1 + K) ^ 2 * 4) := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ z : ℝ, z = 3 * Vc * (1 + (1 + K) * c) := ⟨_, rfl⟩
  have c50 : 0 ≤ c5 := by rw [hc5]; positivity
  filter_upwards [hA, hV, hcr, hQ, sma_ok B, smc_len_ev B (4 * k + 128 + C₀), smc_pl1, smc_small (9 * c4 * C2) 5 (show (0 : ℝ) < 1 / 4 by norm_num) one_pos,
    smc_small (9 * c5 * C2) (n + 5) (show (0 : ℝ) < 3 / 20 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), smc_small (9 * c5 * C2 * (smc_Dn 200 * Cc)) (n + 5) (show (0 : ℝ) < 1 by norm_num) one_pos]
    with a hA hV hcr Q ok l1 pl sm1 sm2 sm3 t ht J u HJ x b g hb Us Sg S1 hN hS
  have A := hA t ht.1
  have a0 := A.O.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Q.Z.G1]
  have G1 : F.G a ≤ 9 * bx_LL a ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ L0]; exact Q.Z.G2
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast Q.s1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨R0, l2, l3, l4, A1, _⟩ := l1
  have aS : 0 ≤ a * smb_s F a := by positivity
  have aR : a ≤ sm_Rb a := by nlinarith
  have R1 : C₀ * sm_Rb a ≤ 1 := by nlinarith
  have R1' : sm_Rb a ≤ 1 := by nlinarith
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := by nlinarith
  have side8 : 16 * sm_A a ≤ F.side a / 8 := by nlinarith
  set s := 1 + F.S a t with hs
  have sq1 : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 L1
  have s2 : s ≤ (1 + K) * √(bx_LL a) := by have := ht.2; rw [hs]; nlinarith
  have S0' : 1 ≤ s := by
    have : 0 ≤ F.S a t := by exact sm_S_nn (F := F) a t
    linarith
  have s0 : 0 < s := by linarith
  have p5 : 0 ≤ sm_pl a 5 := by have := smc_pl_one pl 5; linarith
  have pn : 1 ≤ sm_pl a n := smc_pl_one pl n
  have pn0 : 0 ≤ sm_pl a n := by linarith
  set κ := C2 * sm_pl a 5 with hκ
  have κ0 : 0 ≤ κ := by positivity
  set N := smb_N F a t (smc_w F a b) with hNN
  have N0 : 0 ≤ N := smb_N_nn _
  obtain ⟨Gb, -⟩ := (hcr t ht).2.2 x b hb
  set l := bx_LL a ^ (1 / 100 : ℝ) with hl
  have l0 : 0 < l := by positivity
  have ln : (l ^ 200)⁻¹ = bx_LL a ^ (-2 : ℝ) := by rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_neg L0.le]; norm_num
  have Dn0 : 0 ≤ smc_Dn 200 := by unfold smc_Dn; positivity
  -- one row
  have row : ∀ y, |smc_U F a g y| * |∫ χ, sm_Mx J y χ ^ 3 * ∑ z, smc_w F a b z * χ z ∂F.law a t| ≤
      |smc_U F a g y| * (4 * ((Cd + 1) ^ 2 * √(s ^ 3) * 4 * F.Om a y) * N + 3 * (l * (Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y)) * Sg + bx_LL a ^ (-2 : ℝ) * (Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y)) * smc_Dn 200 * (Cc * bx_LL a))) := fun y => by
    by_cases h0 : smc_U F a g y = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hy := Us.sp y h0
    set b' : F.Site a → ℝ := fun z => J y z / a ^ 4 with hb'
    have Hb : smc_Bump C₀ (sm_Rb a) a y b' := smc_J_Bump B a0 R0 HJ hCL y
    set δ : F.Site a → ℝ := fun z => a ^ 3 * (smc_D a b' * F.O3 a z) with hδ
    have eM : ∀ χ : F.Fld a, sm_Mx J y χ = ∑ z, (smc_w F a b' z + δ z) * χ z := fun χ => by
      rw [sm_M_lin a0]; unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun z _ => by simp only [hδ, smc_w, hb']; ring
    have ew : (fun z => smc_w F a b' z + δ z) = fun z => a ^ 3 * b' z := by funext z; simp only [hδ, smc_w]; ring
    obtain ⟨m1, m2⟩ := smc_O_min Q.z1 y
    have O0 : 0 < F.Om a y := smc_O_pos (a := a) y
    have O2 : F.Om a y ≤ 2 := smc_O_le (a := a) y
    have mn0 : 0 ≤ min 1 (F.zs a ^ 2 / (1 + F.nr a y) ^ 4) := le_min zero_le_one (by have := smc_nr_nn y; positivity)
    have Vx1 : smc_Vx F a t y ≤ (sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y := by
      unfold smc_Vx; rw [mul_assoc]; gcongr
    have Vx0 : 0 < smc_Vx F a t y := by unfold smc_Vx; have := mul_nonneg s0.le mn0; positivity
    set V := Vc * sm_pl a n * smc_Vx F a t y with hVV
    have V0 : 0 < V := by positivity
    have hm : F.GGk a t (fun z => smc_w F a b' z + δ z) (fun z => smc_w F a b' z + δ z) ≤ V := by
      rw [ew]
      refine (hV t ht y b' (hy.trans side8) fun z => ⟨?_, (Hb z).2.2⟩).trans ?_
      · rw [abs_of_nonneg (Hb z).1]; exact (Hb z).2.1
      · rw [hVV]; gcongr; rw [hVc]; linarith
    have bn := fun z => (Hb z).1
    have D0 : 0 ≤ smc_D a b' := by
      unfold smc_D; have := smc_vv24; have : 0 ≤ ∑ z, b' z * smc_O a z := sum_nonneg fun z _ => mul_nonneg (bn z) (smc_O_pos z).le
      positivity
    have D1 : smc_D a b' ≤ d * F.Om a y := by
      unfold smc_D
      rw [div_le_iff₀ (by linarith [smc_vv24])]
      refine (smc_bO Hb a0 C1 R0 aR R1').trans ?_
      have : 0 ≤ d * F.Om a y := by positivity
      rw [← hd]; change d * F.Om a y ≤ _
      nlinarith [smc_vv24]
    have hd' : F.GGk a t δ δ ≤ Cd * s * F.Om a y ^ 2 := by
      have e1 : δ = fun z => smc_D a b' * (a ^ 3 * F.O3 a z) := by funext z; simp only [hδ]; ring
      rw [e1, smc_GGk_sq B (by linarith [A.O.r1]) (sma_pd B ok).2]
      calc _ ≤ (d * F.Om a y) ^ 2 * (X1 * s) := by rw [hX1]; exact mul_le_mul (pow_le_pow_left₀ D0 D1 2) (smc_X1 B A h8) (smb_GGk_nn B (by linarith [A.O.r1]) _ _) (sq_nonneg _)
        _ = _ := by rw [hCd]; ring
    have hdV : F.GGk a t δ δ ≤ V := by
      refine hd'.trans ?_
      have e2 : s * min 1 (F.zs a ^ 2 / (1 + F.nr a y) ^ 4) ≤ smc_Vx F a t y := by unfold smc_Vx; have := sq_nonneg (sm_Rb a)⁻¹; linarith
      calc Cd * s * F.Om a y ^ 2 ≤ Cd * s * (16 * min 1 (F.zs a ^ 2 / (1 + F.nr a y) ^ 4)) := by gcongr
        _ = 16 * Cd * 1 * (s * min 1 (F.zs a ^ 2 / (1 + F.nr a y) ^ 4)) := by ring
        _ ≤ Vc * sm_pl a n * smc_Vx F a t y := by gcongr; rw [hVc]; linarith
    have h := smc_cub B A V0 l0 hm hdV hd' Gb ((hcr t ht).2.2 y b' Hb).1 200
    simp only [eM]
    refine h.trans ?_
    have NN : smb_N F a t (smc_w F a b') * N ≤ Sg := by
      have h3 := hS y b' hy Hb
      nlinarith [sq_nonneg (smb_N F a t (smc_w F a b') - N)]
    have NN0 : 0 ≤ smb_N F a t (smc_w F a b') * N := mul_nonneg (smb_N_nn _) N0
    have r3 : √((Cd * s * F.Om a y ^ 2) ^ 3) ≤ (Cd + 1) ^ 2 * √(s ^ 3) * 4 * F.Om a y := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e3 : ((Cd + 1) ^ 2 * √(s ^ 3) * 4 * F.Om a y) ^ 2 = (Cd + 1) ^ 4 * s ^ 3 * (16 * F.Om a y ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [e3]
      have c3 : Cd ^ 3 ≤ (Cd + 1) ^ 4 := (pow_le_pow_left₀ Cd0 (by linarith) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      have o4 : F.Om a y ^ 4 ≤ 16 := by have := pow_le_pow_left₀ O0.le O2 4; norm_num at this; exact this
      calc _ = Cd ^ 3 * s ^ 3 * (F.Om a y ^ 4 * F.Om a y ^ 2) := by ring
        _ ≤ _ := by gcongr
    have VV : V ≤ Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y) := by rw [hVV]; gcongr
    have W0 : 0 ≤ Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y) := V0.le.trans VV
    rw [ln]
    have m2' : 0 ≤ bx_LL a ^ (-2 : ℝ) := by positivity
    have q1 : l * V * (smb_N F a t (smc_w F a b') * N) ≤ l * (Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y)) * Sg :=
      mul_le_mul (mul_le_mul_of_nonneg_left VV l0.le) NN NN0 (by positivity)
    have q2 : bx_LL a ^ (-2 : ℝ) * V * smc_Dn 200 * (Cc * bx_LL a) ≤ bx_LL a ^ (-2 : ℝ) * (Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y)) * smc_Dn 200 * (Cc * bx_LL a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left VV m2') Dn0) (by positivity)
    have q3 : 4 * √((Cd * s * F.Om a y ^ 2) ^ 3) * N ≤ 4 * ((Cd + 1) ^ 2 * √(s ^ 3) * 4 * F.Om a y) * N := by gcongr
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => row y) (by positivity)) G0).trans ?_
  have L56 : (sm_Rb a)⁻¹ ^ 2 * sm_A a ^ 2 + s * F.zs a ≤ (1 + (1 + K) * c) * bx_LL a ^ (5 / 6 : ℝ) := by
    have A2 : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    have R2 : (sm_Rb a)⁻¹ ^ 2 = bx_LL a ^ (1 / 25 : ℝ) := by rw [smc_Rb_eq L1, ← Real.rpow_neg L0.le, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    have u1 : (sm_Rb a)⁻¹ ^ 2 * sm_A a ^ 2 ≤ bx_LL a ^ (5 / 6 : ℝ) := by
      rw [R2, A2, ← Real.rpow_add L0]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
    have z0 : 0 ≤ F.zs a := by linarith [Q.z1]
    have u2 : s * F.zs a ≤ (1 + K) * c * bx_LL a ^ (5 / 6 : ℝ) := by
      calc _ ≤ ((1 + K) * √(bx_LL a)) * (c * bx_LL a ^ (1 / 3 : ℝ)) := by gcongr; exact Q.z2
        _ = (1 + K) * c * (bx_LL a ^ (1 / 2 : ℝ) * bx_LL a ^ (1 / 3 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
        _ = _ := by rw [← Real.rpow_add L0]; norm_num
    linarith
  have s32 : √(s ^ 3) ≤ (1 + K) ^ 2 * bx_LL a ^ (3 / 4 : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e4 : ((1 + K) ^ 2 * bx_LL a ^ (3 / 4 : ℝ)) ^ 2 = (1 + K) ^ 4 * √(bx_LL a) ^ 3 := by
      rw [mul_pow, ← pow_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
    rw [e4]
    calc _ ≤ ((1 + K) * √(bx_LL a)) ^ 3 := pow_le_pow_left₀ s0.le s2 3
      _ = (1 + K) ^ 3 * √(bx_LL a) ^ 3 := by ring
      _ ≤ _ := by gcongr <;> [linarith; norm_num]
  have T1 := Us.s1
  have T0 := Us.s0
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = 4 * ((Cd + 1) ^ 2 * √(s ^ 3) * 4) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = 3 * (Vc * sm_pl a n) * (l * Sg + bx_LL a ^ (-2 : ℝ) * smc_Dn 200 * (Cc * bx_LL a)) := ⟨_, rfl⟩
  have p10 : 0 ≤ p1 := by rw [hp1]; positivity
  have p20 : 0 ≤ p2 := by rw [hp2]; positivity
  have e5 : a ^ 3 * ∑ y, |smc_U F a g y| * (4 * ((Cd + 1) ^ 2 * √(s ^ 3) * 4 * F.Om a y) * N + 3 * (l * (Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y)) * Sg + bx_LL a ^ (-2 : ℝ) * (Vc * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + s * F.zs a * F.Om a y)) * smc_Dn 200 * (Cc * bx_LL a)))
      = p1 * N * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y) + p2 * ((sm_Rb a)⁻¹ ^ 2 * (a ^ 3 * ∑ y, |smc_U F a g y|) + s * F.zs a * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y)) := by
    rw [hp1, hp2]
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [e5]
  have z0 : 0 ≤ F.zs a := by linarith [Q.z1]
  have sz : 0 ≤ s * F.zs a := by positivity
  have Ri : 0 ≤ (sm_Rb a)⁻¹ ^ 2 := sq_nonneg _
  have f1 : p1 * N * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y) + p2 * ((sm_Rb a)⁻¹ ^ 2 * (a ^ 3 * ∑ y, |smc_U F a g y|) + s * F.zs a * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y)) ≤ p1 * N * κ + p2 * (κ * ((1 + (1 + K) * c) * bx_LL a ^ (5 / 6 : ℝ))) := by
    refine add_le_add (mul_le_mul_of_nonneg_left T1 (by positivity)) (mul_le_mul_of_nonneg_left ?_ p20)
    calc _ ≤ (sm_Rb a)⁻¹ ^ 2 * (κ * sm_A a ^ 2) + s * F.zs a * κ := add_le_add (mul_le_mul_of_nonneg_left T0 Ri) (mul_le_mul_of_nonneg_left T1 sz)
      _ = κ * ((sm_Rb a)⁻¹ ^ 2 * sm_A a ^ 2 + s * F.zs a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left L56 κ0
  have f2 : p1 ≤ c4 * bx_LL a ^ (3 / 4 : ℝ) := by
    rw [hp1, hc4]
    calc _ ≤ 4 * ((Cd + 1) ^ 2 * ((1 + K) ^ 2 * bx_LL a ^ (3 / 4 : ℝ)) * 4) := by gcongr
      _ = _ := by ring
  have c40 : 0 ≤ c4 := by rw [hc4]; positivity
  have pp : sm_pl a (n + 5) = sm_pl a n * sm_pl a 5 := by unfold sm_pl; ring
  have g1 : F.G a * (p1 * N * κ) ≤ N := by
    calc _ ≤ 9 * bx_LL a ^ (-1 : ℝ) * (c4 * bx_LL a ^ (3 / 4 : ℝ) * N * κ) := by gcongr
      _ = N * (9 * c4 * C2 * sm_pl a 5 * (bx_LL a ^ (-1 : ℝ) * bx_LL a ^ (3 / 4 : ℝ))) := by rw [hκ]; ring
      _ = N * (9 * c4 * C2 * sm_pl a 5 * bx_LL a ^ (-(1 / 4) : ℝ)) := by rw [← Real.rpow_add L0]; norm_num
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left sm1 N0
      _ = N := mul_one N
  have g2 : F.G a * (p2 * (κ * ((1 + (1 + K) * c) * bx_LL a ^ (5 / 6 : ℝ)))) ≤ Sg / 100 + 1 := by
    have x1 : bx_LL a ^ (-1 : ℝ) * l * bx_LL a ^ (5 / 6 : ℝ) ≤ bx_LL a ^ (-(3 / 20) : ℝ) := by
      rw [hl, ← Real.rpow_add L0, ← Real.rpow_add L0]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
    have x2 : bx_LL a ^ (-1 : ℝ) * (bx_LL a ^ (-2 : ℝ) * bx_LL a) * bx_LL a ^ (5 / 6 : ℝ) ≤ bx_LL a ^ (-1 : ℝ) := by
      nth_rw 3 [← Real.rpow_one (bx_LL a)]
      rw [← Real.rpow_add L0, ← Real.rpow_add L0, ← Real.rpow_add L0]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
    have S0 : 0 ≤ Sg := by linarith
    calc _ ≤ 9 * bx_LL a ^ (-1 : ℝ) * (p2 * (κ * ((1 + (1 + K) * c) * bx_LL a ^ (5 / 6 : ℝ)))) := by gcongr
      _ = Sg * (9 * c5 * C2 * sm_pl a (n + 5) * (bx_LL a ^ (-1 : ℝ) * l * bx_LL a ^ (5 / 6 : ℝ))) + 9 * c5 * C2 * (smc_Dn 200 * Cc) * sm_pl a (n + 5) * (bx_LL a ^ (-1 : ℝ) * (bx_LL a ^ (-2 : ℝ) * bx_LL a) * bx_LL a ^ (5 / 6 : ℝ)) := by rw [hp2, hc5, pp, hκ]; ring
      _ ≤ Sg * (9 * c5 * C2 * sm_pl a (n + 5) * bx_LL a ^ (-(3 / 20) : ℝ)) + 9 * c5 * C2 * (smc_Dn 200 * Cc) * sm_pl a (n + 5) * bx_LL a ^ (-1 : ℝ) := by
          have : 0 ≤ sm_pl a (n + 5) := by rw [pp]; positivity
          have c0 : 0 ≤ Cc := by linarith
          exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x1 (by positivity)) S0) (mul_le_mul_of_nonneg_left x2 (by positivity))
      _ ≤ Sg * (1 / 100) + 1 := add_le_add (mul_le_mul_of_nonneg_left sm2 S0) sm3
      _ = _ := by ring
  calc _ ≤ F.G a * (p1 * N * κ + p2 * (κ * ((1 + (1 + K) * c) * bx_LL a ^ (5 / 6 : ℝ)))) := mul_le_mul_of_nonneg_left f1 G0
    _ = F.G a * (p1 * N * κ) + F.G a * (p2 * (κ * ((1 + (1 + K) * c) * bx_LL a ^ (5 / 6 : ℝ)))) := mul_add _ _ _
    _ ≤ _ := by linarith
end Rg
