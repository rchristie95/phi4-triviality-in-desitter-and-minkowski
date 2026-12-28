import FixedCoupling.RgSmcB18
/-!
# Prop. S, part B19: end of the proof, `smc_P6`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_N_GGk (A : smb_At F a t k) (h : F.Site a → ℝ) : smb_N F a t h ^ 2 ≤ F.GGk a t h h := by
  have := A.nm h 1
  rw [smb_N_sq]; simpa using this

/-- The cubic term in its two parts. -/
lemma smc_split (A : smb_At F a t k) (a0 : 0 < a) (G0 : 0 ≤ F.G a) (J : F.Site a → F.Site a → ℝ) (β g : F.Site a → ℝ) :
    |∫ χ, (∑ z, β z * χ z) * smc_Pq F a g χ ∂F.law a t| ≤ a ^ 3 * ∑ y, |smc_U F a g y| * |F.G a * ∫ χ, sm_q3 J y χ * ∑ z, β z * χ z ∂F.law a t|
      + F.G a * (a ^ 3 * ∑ y, |smc_U F a g y| * |∫ χ, sm_Mx J y χ ^ 3 * ∑ z, β z * χ z ∂F.law a t|) := by
  have pX : smc_Po fun χ : F.Fld a => ∑ z, β z * χ z := smc_Po.lin β
  have pM : ∀ y, smc_Po fun χ : F.Fld a => sm_Mx J y χ := fun y => by
    have e : (fun χ : F.Fld a => sm_Mx J y χ) = fun χ => ∑ z, (J y z / a) * χ z := by funext χ; unfold sm_Mx; rw [sum_div]; exact sum_congr rfl fun z _ => by ring
    rw [e]; exact smc_Po.lin _
  have pM3 := fun y => (((pM y).pow 3).mul pX).int A
  have pq : ∀ y, Integrable (fun χ => sm_q3 J y χ * ∑ z, β z * χ z) (F.law a t) := fun y => by
    have e : (fun χ : F.Fld a => sm_q3 J y χ * ∑ z, β z * χ z) = fun χ => ((a⁻¹ * χ y) ^ 3 - (3 * F.cc a * a⁻¹) * χ y - sm_Mx J y χ ^ 3) * ∑ z, β z * χ z := by
      funext χ; unfold sm_q3; ring
    rw [e]
    exact ((((((smc_Po.coord y).cmul a⁻¹).pow 3).sub ((smc_Po.coord y).cmul (3 * F.cc a * a⁻¹))).sub ((pM y).pow 3)).mul pX).int A
  have e : ∀ χ : F.Fld a, (∑ z, β z * χ z) * smc_Pq F a g χ = ∑ y, F.G a * a ^ 3 * smc_U F a g y * (sm_q3 J y χ * ∑ z, β z * χ z + sm_Mx J y χ ^ 3 * ∑ z, β z * χ z) := fun χ => by
    unfold smc_Pq
    generalize (∑ z, β z * χ z) = X
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold sm_q3 sm_Fam.cc; field_simp; ring
  have e2 : ∫ χ, (∑ z, β z * χ z) * smc_Pq F a g χ ∂F.law a t = ∑ y, F.G a * a ^ 3 * smc_U F a g y * (∫ χ, sm_q3 J y χ * ∑ z, β z * χ z ∂F.law a t + ∫ χ, sm_Mx J y χ ^ 3 * ∑ z, β z * χ z ∂F.law a t) := by
    simp only [e]
    rw [integral_finsetSum _ fun y _ => show Integrable (fun χ => F.G a * a ^ 3 * smc_U F a g y * (sm_q3 J y χ * ∑ z, β z * χ z + sm_Mx J y χ ^ 3 * ∑ z, β z * χ z)) (F.law a t) from ((pq y).add (pM3 y)).const_mul _]
    exact sum_congr rfl fun y _ => by rw [integral_const_mul, ← integral_add (pq y) (pM3 y)]
  rw [e2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have a3 : |a ^ 3| = a ^ 3 := abs_of_pos (by positivity)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg G0, a3]
  have := abs_add_le (∫ χ, sm_q3 J y χ * ∑ z, β z * χ z ∂F.law a t) (∫ χ, sm_Mx J y χ ^ 3 * ∑ z, β z * χ z ∂F.law a t)
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))

/-- Near the centre. -/
theorem smc_in (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (HD : sm_D F K) (HT : sm_Ty F K) (h52 : sm_52 F K) (h53 : sm_53 F K) (HL : sm_L F K) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C₀, C₁ ≤ C₀ → ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ Sg : ℝ, 1 ≤ Sg →
      (∀ (y : F.Site a) (b' : F.Site a → ℝ), F.nr a y ≤ 16 * sm_A a → smc_Bump C₀ (sm_Rb a) a y b' → smb_N F a t (smc_w F a b') ^ 2 ≤ Sg) →
      ∀ (x : F.Site a) (b : F.Site a → ℝ), F.nr a x ≤ sm_A a → smc_Bump C₀ (sm_Rb a) a x b → smb_N F a t (smc_w F a b) ^ 2 ≤ C * sm_pl a n * (sm_Rb a)⁻¹ ^ 2 + Sg / 50 := by
  obtain ⟨CL, CL0, hLP⟩ := HLP
  refine ⟨max 1 CL, le_max_left _ _, fun C₀ hC => ?_⟩
  have C1 : 1 ≤ C₀ := (le_max_left _ _).trans hC
  have hCL : CL ≤ C₀ := (le_max_right _ _).trans hC
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨Cκ, Cκ1, hkey⟩ := smc_key B D HD HT C₀ C1
  obtain ⟨C2, C21, hUs⟩ := smc_Us_ev B D HD C₀ C1 Cκ1
  obtain ⟨CS, m, CS0, hsh⟩ := smc_shell B K0 h53 hA
  have C20 : 0 ≤ C2 := by linarith
  refine ⟨2 * CS * Cκ ^ 2 + 2 * C2 + 38, m + 13, by positivity, ?_⟩
  filter_upwards [hLP, hA, hkey, hUs, hsh, smc_Lrow B D HD HL CL0 C₀ C1 C20, smc_Crow B D K0 HD h52 C₀ C1 hCL C20, smc_len_ev B 1, smc_pl1, smb_sz B]
    with a hLP hA hkey hUs hsh hL hC l1 pl Z t ht Sg S1 hS x b hx hb
  have A := hA t ht.1
  have a0 := A.O.a0
  have G0 : 0 ≤ F.G a := by have := Z.l1; by_contra h; nlinarith [Z.G1]
  obtain ⟨R0, _, R1, _, A1, _⟩ := l1
  rw [one_mul] at R1
  obtain ⟨J, u, HJ⟩ := hLP _ le_rfl R1
  obtain ⟨g, e, Dr, key⟩ := hkey t ht x b hx hb
  have Us := hUs t ht x b g e _ hb Dr
  have q1 := hL t ht J u HJ x b g hb Us
  have hN := hS x b (by linarith) hb
  have q2 := hC t ht J u HJ x b g hb Us Sg S1 hN hS
  have q3 := smc_split A a0 G0 J (smc_w F a b) g
  have p4 : 1 ≤ sm_pl a 4 := smc_pl_one pl 4
  set κ := Cκ * sm_pl a 4 with hκ
  have κ0 : 0 ≤ κ := by positivity
  have q4 := (smc_N_GGk A (fun y => a ^ 3 * e y)).trans (hsh t ht κ κ0 e Dr.be)
  have bU := Us.bU
  set N := smb_N F a t (smc_w F a b)
  set Ne := smb_N F a t fun y => a ^ 3 * e y
  have N0 : 0 ≤ N := smb_N_nn _
  have Ri : 1 ≤ (sm_Rb a)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1)
  have pM : 1 ≤ sm_pl a (m + 13) := smc_pl_one pl _
  have p5 : sm_pl a 5 ≤ sm_pl a (m + 13) := smc_pl_mono pl (by omega)
  have pm : sm_pl a m * sm_pl a 4 ^ 2 ≤ sm_pl a (m + 13) := by
    have : sm_pl a m * sm_pl a 4 ^ 2 = sm_pl a (m + 8) := by unfold sm_pl; ring
    rw [this]; exact smc_pl_mono pl (by omega)
  have PR : 1 ≤ sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2 := one_le_mul_of_one_le_of_one_le pM Ri
  have w1 : Ne ^ 2 ≤ CS * Cκ ^ 2 * (sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2) := by
    calc _ ≤ CS * sm_pl a m * κ ^ 2 := q4
      _ = CS * Cκ ^ 2 * (sm_pl a m * sm_pl a 4 ^ 2) := by rw [hκ]; ring
      _ ≤ CS * Cκ ^ 2 * (sm_pl a (m + 13) * 1) := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  have w2 : C2 * sm_pl a 5 * (sm_Rb a)⁻¹ ^ 2 ≤ C2 * (sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2) := by rw [mul_assoc]; gcongr
  have w3 : N ^ 2 ≤ N * (Ne + 4) + C2 * (sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2) + 3 + Sg / 100 := by linarith
  have w4 : N * (Ne + 4) ≤ N ^ 2 / 2 + (Ne ^ 2 + 16) := by nlinarith [sq_nonneg (N - (Ne + 4)), sq_nonneg (Ne - 4)]
  have w5 : N ^ 2 ≤ 2 * (CS * Cκ ^ 2 * (sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2)) + 2 * (C2 * (sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2)) + 38 * (sm_pl a (m + 13) * (sm_Rb a)⁻¹ ^ 2) + Sg / 50 := by linarith
  exact w5.trans (le_of_eq (by ring))

/-- Away from the centre. -/
theorem smc_out (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (h52 : sm_52 F K) (C₀ : ℝ) (C1 : 1 ≤ C₀) : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
      ∀ (x : F.Site a) (b : F.Site a → ℝ), sm_A a ≤ F.nr a x → F.nr a x ≤ 16 * sm_A a → smc_Bump C₀ (sm_Rb a) a x b → smb_N F a t (smc_w F a b) ^ 2 ≤ C * sm_pl a n * (sm_Rb a)⁻¹ ^ 2 := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨CV, n, CV0, hV⟩ := smc_V B h52 hA C₀ C1
  obtain ⟨c, c1, hQ⟩ := smc_Q_ev B
  obtain ⟨X1, hX1⟩ : ∃ z : ℝ, z = 4 * (81 * (k : ℝ) ^ 5 * 2049 ^ 3) ^ 2 + 81 * k ^ 5 * 8 * 40000 := ⟨_, rfl⟩
  have X10 : 0 ≤ X1 := by rw [hX1]; positivity
  obtain ⟨d, hd⟩ : ∃ z : ℝ, z = 162 * C₀ ^ 5 * (1 + C₀) ^ 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  refine ⟨2 * CV * (1 + (1 + K) * c ^ 2) + 8 * d ^ 2 * X1 * (1 + K), n, by positivity, ?_⟩
  filter_upwards [hA, hV, hQ, sma_ok B, smc_len_ev B (4 * k + 128 + C₀), smc_pl1] with a hA hV Q ok l1 pl t ht x b hx hx' hb
  have A := hA t ht.1
  have a0 := A.O.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast Q.s1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨R0, l2, l3, l4, A1, _⟩ := l1
  have aS : 0 ≤ a * smb_s F a := by positivity
  have aR : a ≤ sm_Rb a := by nlinarith
  have R1' : sm_Rb a ≤ 1 := by nlinarith
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := by nlinarith
  have side8 : 16 * sm_A a ≤ F.side a / 8 := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + F.S a t := ⟨_, rfl⟩
  have sq1 : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 L1
  have S0' : 0 ≤ F.S a t := sm_S_nn (F := F) a t
  have s0 : 0 ≤ s := by linarith
  have s2 : s ≤ (1 + K) * √(bx_LL a) := by have := ht.2; rw [hs]; nlinarith
  have pn : 1 ≤ sm_pl a n := smc_pl_one pl n
  have A4 : sm_A a ^ 4 = bx_LL a ^ (5 / 4 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have A40 : 0 < sm_A a ^ 4 := by positivity
  have Ri : 1 ≤ (sm_Rb a)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1')
  have z0 : 0 ≤ F.zs a := by linarith [Q.z1]
  have r4 : sm_A a ^ 4 ≤ (1 + F.nr a x) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have y1 : s * (F.zs a ^ 2 / sm_A a ^ 4) ≤ (1 + K) * c ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ A40, A4]
    calc _ ≤ ((1 + K) * √(bx_LL a)) * (c * bx_LL a ^ (1 / 3 : ℝ)) ^ 2 := by gcongr; exact Q.z2
      _ = (1 + K) * c ^ 2 * (bx_LL a ^ (1 / 2 : ℝ) * bx_LL a ^ (1 / 3 : ℝ) * bx_LL a ^ (1 / 3 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ = (1 + K) * c ^ 2 * bx_LL a ^ (7 / 6 : ℝ) := by rw [← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (by positivity)
  have y2 : s ≤ (1 + K) * sm_A a ^ 4 := by
    rw [A4]; refine s2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have Vx : smc_Vx F a t x ≤ (1 + (1 + K) * c ^ 2) * (sm_Rb a)⁻¹ ^ 2 := by
    unfold smc_Vx; rw [← hs]
    have h1 : s * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) ≤ (1 + K) * c ^ 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by gcongr)) s0).trans y1
    have : (1 + K) * c ^ 2 ≤ (1 + K) * c ^ 2 * (sm_Rb a)⁻¹ ^ 2 := le_mul_of_one_le_right (by positivity) Ri
    linarith
  have bn := fun z => (hb z).1
  have O0 : 0 < smc_O a x := smc_O_pos x
  have D0 : 0 ≤ smc_D a b := by
    unfold smc_D; have := smc_vv24; have : 0 ≤ ∑ z, b z * smc_O a z := sum_nonneg fun z _ => mul_nonneg (bn z) (smc_O_pos z).le
    positivity
  have D1 : smc_D a b ≤ d * (2 / sm_A a ^ 2) := by
    have o : smc_O a x ≤ 2 / sm_A a ^ 2 := by
      rw [smc_O_eq]; have h := pow_le_pow_left₀ (by linarith : 0 ≤ sm_A a) hx 2
      change sm_A a ^ 2 ≤ smc_r a x ^ 2 at h
      gcongr; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left o d0)
    unfold smc_D
    rw [div_le_iff₀ (by linarith [smc_vv24])]
    refine (smc_bO hb a0 C1 R0 aR R1').trans ?_
    have : 0 ≤ d * smc_O a x := by positivity
    rw [← hd]; nlinarith [smc_vv24]
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have hD := (sma_pd B ok).2
  have e1 : smc_w F a b = fun z => a ^ 3 * b z + (-smc_D a b) * (a ^ 3 * F.O3 a z) := by funext z; unfold smc_w; ring
  have g1 := hV t ht x b (hx'.trans side8) fun z => ⟨by rw [abs_of_nonneg (bn z)]; exact (hb z).2.1, (hb z).2.2⟩
  have g2 := smc_X1 B A h8
  rw [← hX1, ← hs] at g2
  have g3 : (-smc_D a b) ^ 2 * F.GGk a t (fun x => a ^ 3 * F.O3 a x) (fun x => a ^ 3 * F.O3 a x) ≤ 4 * d ^ 2 * X1 * (1 + K) := by
    rw [neg_sq]
    calc _ ≤ (d * (2 / sm_A a ^ 2)) ^ 2 * (X1 * ((1 + K) * sm_A a ^ 4)) := mul_le_mul (pow_le_pow_left₀ D0 D1 2) (g2.trans (mul_le_mul_of_nonneg_left y2 X10)) (smb_GGk_nn B r0 _ _) (sq_nonneg _)
      _ = _ := by have : sm_A a ≠ 0 := (by linarith : (0 : ℝ) < sm_A a).ne'
                  field_simp; ring
  refine (smc_N_GGk A _).trans ?_
  rw [e1]
  refine (smc_GGk_add B r0 hD _ _).trans ?_
  rw [smc_GGk_sq B r0 hD (-smc_D a b)]
  have PR : 1 ≤ sm_pl a n * (sm_Rb a)⁻¹ ^ 2 := one_le_mul_of_one_le_of_one_le pn Ri
  have g4 : CV * sm_pl a n * smc_Vx F a t x ≤ CV * sm_pl a n * ((1 + (1 + K) * c ^ 2) * (sm_Rb a)⁻¹ ^ 2) := by gcongr
  have g5 : 4 * d ^ 2 * X1 * (1 + K) ≤ 4 * d ^ 2 * X1 * (1 + K) * (sm_pl a n * (sm_Rb a)⁻¹ ^ 2) := le_mul_of_one_le_right (by positivity) PR
  calc _ ≤ 2 * (CV * sm_pl a n * ((1 + (1 + K) * c ^ 2) * (sm_Rb a)⁻¹ ^ 2)) + 2 * (4 * d ^ 2 * X1 * (1 + K) * (sm_pl a n * (sm_Rb a)⁻¹ ^ 2)) := add_le_add (mul_le_mul_of_nonneg_left (g1.trans g4) zero_le_two) (mul_le_mul_of_nonneg_left (g3.trans g5) zero_le_two)
    _ = _ := by ring

theorem smc_S (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (HD : sm_D F K) (HT : sm_Ty F K) (h52 : sm_52 F K) (h53 : sm_53 F K) (HL : sm_L F K) : sm_Sψ F K := by
  intro c₀ c₀0
  obtain ⟨C₁, C₁1, hin⟩ := smc_in B D HLP K0 HD HT h52 h53 HL
  obtain ⟨C₀, h1, h2⟩ : ∃ C₀, C₁ ≤ C₀ ∧ c₀ ≤ C₀ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have C1 : 1 ≤ C₀ := C₁1.trans h1
  obtain ⟨Ci, n, Ci0, hin⟩ := hin C₀ h1
  obtain ⟨Co, m, Co0, hout⟩ := smc_out B D K0 h52 C₀ C1
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD C₀ C1
  obtain ⟨k, hA⟩ := smb_at_ev B D
  refine ⟨2 * (Ci + Co) + 1, n + m, ?_⟩
  filter_upwards [hin, hout, hcr, hA, smc_len_ev B 1, smc_pl1] with a hin hout hcr hA l1 pl t ht x b hx h3 h4
  obtain ⟨R0, _, R1, _, A1, _⟩ := l1
  rw [one_mul] at R1
  have A := hA t ht.1
  let T : Set ℝ := {r | ∃ (y : F.Site a) (b' : F.Site a → ℝ), F.nr a y ≤ 16 * sm_A a ∧ smc_Bump C₀ (sm_Rb a) a y b' ∧ r = smb_N F a t (smc_w F a b') ^ 2}
  have bd : BddAbove T := ⟨Cc * bx_LL a, by
    rintro _ ⟨y, b', _, hb, rfl⟩
    exact (smc_N_GGk A _).trans ((hcr t ht).2.2 y b' hb).1⟩
  have Hb : smc_Bump C₀ (sm_Rb a) a x b := fun y => by
    have h5 := h4 0 (by have := B.P8; omega) Fin.elim0 y
    simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, pow_zero, mul_one] at h5
    refine ⟨(h3 y).1, (le_abs_self _).trans (h5.trans ?_), fun e => ((h3 y).2 e).trans (by gcongr)⟩
    rw [inv_pow]; gcongr
  have mem : smb_N F a t (smc_w F a b) ^ 2 ∈ T := ⟨x, b, hx, Hb, rfl⟩
  set Q := (Ci + Co) * (sm_pl a (n + m) * (sm_Rb a)⁻¹ ^ 2) with hQ
  have Ri : 1 ≤ (sm_Rb a)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1)
  have PR : 1 ≤ sm_pl a (n + m) * (sm_Rb a)⁻¹ ^ 2 := one_le_mul_of_one_le_of_one_le (smc_pl_one pl _) Ri
  have Q0 : 0 ≤ Q := by positivity
  have p1 : sm_pl a n ≤ sm_pl a (n + m) := smc_pl_mono pl (by omega)
  have p2 : sm_pl a m ≤ sm_pl a (n + m) := smc_pl_mono pl (by omega)
  have p3 := smc_pl_one pl (a := a) n
  have p4 := smc_pl_one pl (a := a) m
  have T1 : sSup T ≤ Q + max 1 (sSup T) / 50 := by
    refine csSup_le ⟨_, mem⟩ ?_
    rintro _ ⟨y, b', hy, hb, rfl⟩
    rcases le_total (F.nr a y) (sm_A a) with h | h
    · refine (hin t ht _ (le_max_left _ _) (fun z b'' hz hb'' => (le_csSup bd ⟨z, b'', hz, hb'', rfl⟩).trans (le_max_right _ _)) y b' h hb).trans ?_
      gcongr
      rw [hQ, ← mul_assoc]; gcongr; linarith
    · have := hout t ht y b' h hy hb
      have h7 : Co * sm_pl a m * (sm_Rb a)⁻¹ ^ 2 ≤ Q := by rw [hQ, ← mul_assoc]; gcongr; linarith
      have : 0 ≤ max 1 (sSup T) / 50 := by positivity
      linarith
  have T2 : max 1 (sSup T) ≤ 1 + sSup T := max_le (by linarith [(sq_nonneg _).trans (le_csSup bd mem)]) (by linarith)
  have T3 : sSup T ≤ 2 * Q + 1 := by linarith [(sq_nonneg _).trans (le_csSup bd mem)]
  have fin := (le_csSup bd mem).trans T3
  rw [smb_N_sq] at fin
  have e : ∀ χ : F.Fld a, F.lin a b χ - F.lin a (F.O3 a) χ / bx_vv * F.I a (fun y => b y * F.Om a y) = ∑ y, smc_w F a b y * χ y := fun χ => by
    rw [← smc_lin_w]; unfold sm_Fam.lin
    simp only [sub_mul, sum_sub_distrib, mul_sub]
    congr 1
    have : F.I a (fun y => b y * F.Om a y) = bx_vv * smc_D a b := by
      have h0 : (bx_vv : ℝ) ≠ 0 := by have := smc_vv24; linarith
      unfold smc_D sm_Fam.I; rw [mul_div_cancel₀ _ h0]; rfl
    have h0 : (bx_vv : ℝ) ≠ 0 := by have := smc_vv24; linarith
    rw [this]; simp only [mul_assoc]; rw [← mul_sum]; field_simp
  simp only [e]
  refine fin.trans ?_
  calc _ ≤ 2 * Q + 1 * (sm_pl a (n + m) * (sm_Rb a)⁻¹ ^ 2) := by linarith
    _ = _ := by rw [hQ]; ring

/-- **Prop. S.** -/
theorem smc_P6 : sm_P6 := fun Nc L q Cp CR Cg Ct => ⟨1, one_pos, fun F _ _ _ _ _ _ _ _ B D HLP K K0 HD HT _ h52 h53 _ HL => smc_S B D HLP K0 HD HT h52 h53 HL⟩
end Rg
