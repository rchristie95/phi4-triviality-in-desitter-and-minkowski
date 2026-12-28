import FixedCoupling.RgSmcB16
/-!
# Prop. S, part B17: the cubic polynomial minus the cube of the local average, by Prop. L: `smc_Lrow`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_nrm2 (f : F.Fld a → ℝ) : F.nrm a t 2 f = √(∫ χ, f χ ^ 2 ∂F.law a t) := by
  unfold sm_Fam.nrm
  rw [Real.sqrt_eq_rpow]
  congr 2; funext χ
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
lemma smc_lin_w (b : F.Site a → ℝ) (χ : F.Fld a) : F.lin a (fun y => b y - smc_D a b * F.O3 a y) χ = ∑ y, smc_w F a b y * χ y := by
  unfold sm_Fam.lin smc_w; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- `ϑ ≤ 2Ω + q`. -/
lemma smc_th_le (L0 : 0 < bx_LL a) (y : F.Site a) : F.th a y ≤ 2 * F.Om a y + 2 * ((bx_LL a ^ (2 * F.pw))⁻¹ + bx_LL a ^ 3 / F.side a ^ 2) := by
  have r0 := smc_nr_nn y
  unfold sm_Fam.th
  have m0 : 0 ≤ min 1 (F.nr a y / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
  have m1 : min 1 (F.nr a y / bx_LL a ^ F.pw) ^ 4 ≤ 1 := pow_le_one₀ m0 (min_le_left _ _)
  have m2 : (bx_LL a ^ (2 * F.pw))⁻¹ * min 1 (F.nr a y / bx_LL a ^ F.pw) ^ 4 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ := mul_le_of_le_one_right (by positivity) m1
  have m3 : 0 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ := by positivity
  have m4 : 0 ≤ bx_LL a ^ 3 / F.side a ^ 2 := by positivity
  have o := smc_O_pos (a := a) y
  have o2 := smc_O_le (a := a) y
  have : F.Om a y ^ 2 ≤ 2 * F.Om a y := by
    change smc_O a y ^ 2 ≤ 2 * smc_O a y; nlinarith
  linarith

/-- More products of sizes. -/
lemma smc_sizes2 (B : sm_Base F) : ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, let l := bx_LL a ^ (-(2 / 25) : ℝ);
    F.G a * (sm_Rb a)⁻¹ ^ 2 * F.Lam a * sm_A a ^ 2 ≤ c * l ∧ F.eta a ^ 2 * sm_Rb a ^ 2 * F.Lam a * sm_A a ^ 2 ≤ c * l ∧ F.eta a * sm_Rb a ^ 2 * F.Lam a ≤ c * l ∧ F.G a * F.Lam a ^ 2 ≤ c * l ∧
    0 ≤ F.G a ∧ 0 < F.Lam a ∧ (bx_LL a)⁻¹ ≤ F.Li a ∧ 16 * sm_A a ≤ 4 * √(bx_LL a) := by
  obtain ⟨c, c1, hQ⟩ := smc_Q_ev B
  have c0 : 0 ≤ c := by linarith
  refine ⟨81 * c ^ 5, by nlinarith [one_le_pow₀ c1 (n := 5)], ?_⟩
  filter_upwards [hQ, smc_len_ev B 1, smc_small c 0 (show (0 : ℝ) < 149 / 200 by norm_num) one_pos, smc_small 4 0 (show (0 : ℝ) < 3 / 16 by norm_num) one_pos] with a Q l1 sm sm2
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have a0 := Q.Z.a0
  have eL : F.Li a = a * smb_s F a := by unfold sm_Fam.Li smb_s; push_cast; rfl
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast Q.s1
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Q.Z.G1]
  have G1 : F.G a ≤ 9 * bx_LL a ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ L0]; exact Q.Z.G2
  have Λ0 : 0 < F.Lam a := by unfold sm_Fam.Lam; rw [eL]; positivity
  have Λ1 : F.Lam a ≤ c * bx_LL a ^ (51 / 200 : ℝ) := by unfold sm_Fam.Lam; rw [eL]; exact Q.as2
  have A2 : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have R2 : (sm_Rb a)⁻¹ ^ 2 = bx_LL a ^ (1 / 25 : ℝ) := by rw [smc_Rb_eq L1, ← Real.rpow_neg L0.le, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have R1 : sm_Rb a ^ 2 ≤ 1 := pow_le_one₀ l1.1.le (by linarith [l1.2.2.1])
  have R0 := l1.1
  have ex : ∀ {p r : ℝ}, p ≤ r → bx_LL a ^ p ≤ bx_LL a ^ r := fun h => Real.rpow_le_rpow_of_exponent_le L1 h
  have c5 : ∀ j ≤ 5, c ^ j ≤ c ^ 5 := fun j hj => pow_le_pow_right₀ c1 hj
  have fin : ∀ (m : ℝ) (j : ℕ) (p : ℝ), 0 ≤ m → m ≤ 81 → j ≤ 5 → p ≤ -(2 / 25) → m * c ^ j * bx_LL a ^ p ≤ 81 * c ^ 5 * bx_LL a ^ (-(2 / 25) : ℝ) := fun m j p m0 m1 hj hp =>
    mul_le_mul (mul_le_mul m1 (c5 j hj) (by positivity) (by norm_num)) (ex hp) (by positivity) (by positivity)
  have e0 : 0 ≤ F.eta a := by unfold sm_Fam.eta; positivity
  have e1 : F.eta a ≤ 9 * c ^ 2 * bx_LL a ^ (-(49 / 100) : ℝ) := by
    unfold sm_Fam.eta
    calc _ ≤ 9 * bx_LL a ^ (-1 : ℝ) * (c * bx_LL a ^ (51 / 200 : ℝ)) ^ 2 := by gcongr
      _ = 9 * c ^ 2 * (bx_LL a ^ (-1 : ℝ) * bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (51 / 200 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
  refine ⟨?_, ?_, ?_, ?_, G0, Λ0, ?_, ?_⟩
  · rw [R2, A2]
    calc _ ≤ 9 * bx_LL a ^ (-1 : ℝ) * bx_LL a ^ (1 / 25 : ℝ) * (c * bx_LL a ^ (51 / 200 : ℝ)) * bx_LL a ^ (5 / 8 : ℝ) := by gcongr
      _ = 9 * c ^ 1 * (bx_LL a ^ (-1 : ℝ) * bx_LL a ^ (1 / 25 : ℝ) * bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (5 / 8 : ℝ)) := by ring
      _ = 9 * c ^ 1 * bx_LL a ^ (-(2 / 25) : ℝ) := by rw [← Real.rpow_add L0, ← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
      _ ≤ _ := fin 9 1 _ (by norm_num) (by norm_num) (by norm_num) le_rfl
  · rw [A2]
    calc _ ≤ (9 * c ^ 2 * bx_LL a ^ (-(49 / 100) : ℝ)) ^ 2 * 1 * (c * bx_LL a ^ (51 / 200 : ℝ)) * bx_LL a ^ (5 / 8 : ℝ) := by gcongr
      _ = 81 * c ^ 5 * (bx_LL a ^ (-(49 / 100) : ℝ) * bx_LL a ^ (-(49 / 100) : ℝ) * bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (5 / 8 : ℝ)) := by ring
      _ = 81 * c ^ 5 * bx_LL a ^ (-(1 / 10) : ℝ) := by rw [← Real.rpow_add L0, ← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
      _ ≤ _ := fin 81 5 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · calc _ ≤ (9 * c ^ 2 * bx_LL a ^ (-(49 / 100) : ℝ)) * 1 * (c * bx_LL a ^ (51 / 200 : ℝ)) := by gcongr
      _ = 9 * c ^ 3 * (bx_LL a ^ (-(49 / 100) : ℝ) * bx_LL a ^ (51 / 200 : ℝ)) := by ring
      _ = 9 * c ^ 3 * bx_LL a ^ (-(47 / 200) : ℝ) := by rw [← Real.rpow_add L0]; norm_num
      _ ≤ _ := fin 9 3 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact e1.trans (fin 9 2 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · unfold sm_pl at sm; rw [pow_zero, mul_one] at sm
    rw [inv_le_comm₀ L0 (by rw [eL]; positivity), eL]
    refine Q.as2.trans ?_
    calc _ = (c * bx_LL a ^ (-(149 / 200) : ℝ)) * bx_LL a ^ (1 : ℝ) := by rw [mul_assoc, ← Real.rpow_add L0]; norm_num
      _ ≤ 1 * bx_LL a ^ (1 : ℝ) := by gcongr
      _ = _ := by rw [one_mul, Real.rpow_one]
  · unfold sm_pl at sm2; rw [pow_zero, mul_one] at sm2
    rw [smc_A_eq L1, Real.sqrt_eq_rpow]
    calc _ = 4 * (4 * bx_LL a ^ (-(3 / 16) : ℝ)) * bx_LL a ^ (1 / 2 : ℝ) := by rw [mul_assoc 4 (4 * _), mul_assoc 4 (_ ^ _), ← Real.rpow_add L0]; norm_num; ring
      _ ≤ 4 * 1 * bx_LL a ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by ring

lemma smc_lin3 {ι : Type*} (s : Finset ι) (u g h : ι → ℝ) (c α β p q r v : ℝ) : c * ∑ y ∈ s, u y * (α * (β * (p + q * g y) * r + v * h y)) = α * (β * r * (p * (c * ∑ y ∈ s, u y) + q * (c * ∑ y ∈ s, u y * g y)) + v * (c * ∑ y ∈ s, u y * h y)) := by
  simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring

theorem smc_Lrow (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (HL : sm_L F K) {CL : ℝ} (CL0 : 0 < CL) (C₀ : ℝ) (C1 : 1 ≤ C₀) {C2 : ℝ} (C20 : 0 ≤ C2) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ J u, sm_LP F a (sm_Rb a) CL J u → ∀ (x : F.Site a) (b g : F.Site a → ℝ), smc_Bump C₀ (sm_Rb a) a x b → smc_Us F a (C2 * sm_pl a 5) x b g →
      a ^ 3 * ∑ y, |smc_U F a g y| * |F.G a * ∫ χ, sm_q3 J y χ * ∑ z, smc_w F a b z * χ z ∂F.law a t| ≤ smb_N F a t (smc_w F a b) + 1 := by
  obtain ⟨C, n, hL⟩ := HL CL 2 1 CL0 (by norm_num)
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD C₀ C1
  obtain ⟨c, c1, hs⟩ := smc_sizes2 B
  obtain ⟨c', c1', hs'⟩ := smc_sizes B
  obtain ⟨k, hA⟩ := smb_at_ev B D
  filter_upwards [hL, hcr, hs, hs', hA, smb_sz B, smc_pl1, smc_small (|C| * C2 * (5 * c)) (n + 5) (show (0 : ℝ) < 2 / 25 by norm_num) one_pos, smc_small (|C| * C2 * (2 * CL * Cc) * c) (n + 5) (show (0 : ℝ) < 2 / 25 by norm_num) one_pos]
    with a hL hcr ⟨z1, z2, z3, z4, G0, Λ0, Li0, A16⟩ hs' hA Z pl sm1 sm2 t ht J u HJ x b g hb Us
  have A := hA t ht.1
  have a0 := Z.a0
  have pr := A.pr
  have L0 : 0 < bx_LL a := by linarith [Z.l1]
  have hq := hs'.2.2.2.2.2.2.2
  set q := 2 * ((bx_LL a ^ (2 * F.pw))⁻¹ + bx_LL a ^ 3 / F.side a ^ 2) with hqd
  have hi := ((hcr t ht).2.2 x b hb).2
  set v : F.Site a → ℝ := fun y => b y - smc_D a b * F.O3 a y with hv
  set N := smb_N F a t (smc_w F a b) with hN
  have N0 : 0 ≤ N := smb_N_nn _
  have p5 : 0 ≤ sm_pl a 5 := by have := smc_pl_one pl 5; linarith
  have pn : 0 ≤ sm_pl a n := by have := smc_pl_one pl n; linarith
  set κ := C2 * sm_pl a 5 with hκ
  have κ0 : 0 ≤ κ := by positivity
  have s0 : 0 < (bx_LL a)⁻¹ := by positivity
  have e0 : 0 ≤ F.eta a := by unfold sm_Fam.eta; positivity
  have uu : ∀ y z, |u y z| / a ^ 2 ≤ 2 * CL * smc_e (bx_LL a)⁻¹ a y z := fun y z => by
    have h := HJ.ud 0 (Nat.zero_le _) Fin.elim0 y z
    simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, pow_zero, mul_one] at h
    rw [div_le_iff₀ (by positivity)]
    refine h.trans ?_
    have d0 : 0 ≤ F.dst a y z := smc_d_nn a0.le y z
    have m1 := le_max_left (F.Li a) (F.dst a y z)
    have m2 := le_max_right (F.Li a) (F.dst a y z)
    have m0 : 0 < max (F.Li a) (F.dst a y z) := lt_of_lt_of_le (s0.trans_le Li0) m1
    change _ ≤ 2 * CL * ((bx_LL a)⁻¹ ^ 2 + F.dst a y z ^ 2)⁻¹ * a ^ 2
    have h1 : (bx_LL a)⁻¹ ^ 2 + F.dst a y z ^ 2 ≤ 2 * max (F.Li a) (F.dst a y z) ^ 2 := by
      have := pow_le_pow_left₀ s0.le (Li0.trans m1) 2; have := pow_le_pow_left₀ d0 m2 2; linarith
    calc _ = 2 * CL * (2 * max (F.Li a) (F.dst a y z) ^ 2)⁻¹ * a ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨W, hW⟩ : ∃ W : F.Site a → ℝ, ∀ y, W y = a ^ 4 * ∑ z, 2 * CL * smc_e (bx_LL a)⁻¹ a z y * |v z| := ⟨_, fun _ => rfl⟩
  have row : ∀ y, |smc_U F a g y| * |F.G a * ∫ χ, sm_q3 J y χ * ∑ z, smc_w F a b z * χ z ∂F.law a t| ≤
      |smc_U F a g y| * (|C| * sm_pl a n * (N * (F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 + F.eta a * sm_Rb a ^ 2 * (2 * F.Om a y + q)) * F.Lam a + F.G a * F.Lam a ^ 2 * W y)) := fun y => by
    by_cases h0 : smc_U F a g y = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := hL t ht J u HJ y (fun _ => v) ((Us.sp y h0).trans A16)
    simp only [Fin.prod_univ_one, Fin.sum_univ_one] at h
    have e1 : ∀ χ : F.Fld a, F.lin a v χ = ∑ z, smc_w F a b z * χ z := smc_lin_w b
    simp only [e1] at h
    have e2 : ∀ z : F.Site a, F.nrm a t 2 (fun χ => v z * ∏ j ∈ univ.erase (0 : Fin 1), ∑ z, smc_w F a b z * χ z) = |v z| := fun z => by
      rw [smc_nrm2]
      simp only [show (univ.erase (0 : Fin 1)) = ∅ by decide, prod_empty, mul_one, integral_const, probReal_univ, one_smul, Real.sqrt_sq_eq_abs]
    simp only [e2] at h
    rw [smc_nrm2] at h
    refine h.trans ?_
    have I0 : 0 ≤ F.I a fun z => |u y z| / a ^ 2 * |v z| := by unfold sm_Fam.I; positivity
    rw [hW]
    have I1 : (F.I a fun z => |u y z| / a ^ 2 * |v z|) ≤ a ^ 4 * ∑ z, 2 * CL * smc_e (bx_LL a)⁻¹ a z y * |v z| := by
      unfold sm_Fam.I; refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity); rw [smc_e_symm]; exact mul_le_mul_of_nonneg_right (uu y z) (abs_nonneg _)
    have T0 : F.th a y ≤ 2 * F.Om a y + q := smc_th_le L0 y
    have T1 : 0 ≤ F.th a y := by
      unfold sm_Fam.th; have r0 := smc_nr_nn y
      have : 0 ≤ min 1 (F.nr a y / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
      positivity
    have N0' : 0 ≤ √(∫ χ, (∑ z, smc_w F a b z * χ z) ^ 2 ∂F.law a t) := Real.sqrt_nonneg _
    change _ ≤ |C| * sm_pl a n * (√(∫ χ, (∑ z, smc_w F a b z * χ z) ^ 2 ∂F.law a t) * _ * _ + _)
    gcongr
    exact le_abs_self C
  have S1 : a ^ 3 * ∑ y, |smc_U F a g y| * (2 * F.Om a y + q) ≤ 3 * κ := by
    have : a ^ 3 * ∑ y, |smc_U F a g y| * (2 * F.Om a y + q) = 2 * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y) + q * (a ^ 3 * ∑ y, |smc_U F a g y|) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    rw [this]
    have q0 : 0 ≤ q := by rw [hqd]; positivity
    calc _ ≤ 2 * κ + q * (κ * sm_A a ^ 2) := by exact add_le_add (mul_le_mul_of_nonneg_left Us.s1 zero_le_two) (mul_le_mul_of_nonneg_left Us.s0 q0)
      _ = 2 * κ + (q * sm_A a ^ 2) * κ := by ring
      _ ≤ 2 * κ + 1 * κ := by gcongr
      _ = _ := by ring
  have S2 : a ^ 3 * ∑ y, |smc_U F a g y| * W y ≤ 2 * CL * Cc * κ := by
    simp only [hW]
    calc _ = 2 * CL * (a ^ 4 * ∑ z, |v z| * (a ^ 3 * ∑ y, |smc_U F a g y| * smc_e (bx_LL a)⁻¹ a z y)) := by
          simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
      _ ≤ 2 * CL * (a ^ 4 * ∑ z, |v z| * κ) := by gcongr with z _; exact Us.s2 z
      _ = 2 * CL * ((a ^ 4 * ∑ z, |v z|) * κ) := by rw [← sum_mul]; ring
      _ ≤ 2 * CL * (Cc * κ) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => row y) (by positivity)).trans ?_
  rw [smc_lin3 univ (fun y => |smc_U F a g y|) (fun y => 2 * F.Om a y + q) W]
  have l0 : 0 ≤ bx_LL a ^ (-(2 / 25) : ℝ) := by positivity
  have R0 : 0 ≤ sm_Rb a ^ 2 := sq_nonneg _
  have Ri : 0 ≤ (sm_Rb a)⁻¹ ^ 2 := sq_nonneg _
  have P0 : 0 ≤ F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 := by positivity
  have pp : sm_pl a (n + 5) = sm_pl a n * sm_pl a 5 := by unfold sm_pl; ring
  calc _ ≤ |C| * sm_pl a n * (N * F.Lam a * ((F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2) * (κ * sm_A a ^ 2) + F.eta a * sm_Rb a ^ 2 * (3 * κ)) + F.G a * F.Lam a ^ 2 * (2 * CL * Cc * κ)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left Us.s0 P0) (mul_le_mul_of_nonneg_left S1 (by positivity))) (by positivity)) (mul_le_mul_of_nonneg_left S2 (by positivity))) (by positivity)
    _ = |C| * sm_pl a n * (N * κ * (F.G a * (sm_Rb a)⁻¹ ^ 2 * F.Lam a * sm_A a ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 * F.Lam a * sm_A a ^ 2 + 3 * (F.eta a * sm_Rb a ^ 2 * F.Lam a)) + F.G a * F.Lam a ^ 2 * (2 * CL * Cc * κ)) := by ring
    _ ≤ |C| * sm_pl a n * (N * κ * (c * bx_LL a ^ (-(2 / 25) : ℝ) + c * bx_LL a ^ (-(2 / 25) : ℝ) + 3 * (c * bx_LL a ^ (-(2 / 25) : ℝ))) + c * bx_LL a ^ (-(2 / 25) : ℝ) * (2 * CL * Cc * κ)) := by gcongr
    _ = N * (|C| * C2 * (5 * c) * sm_pl a (n + 5) * bx_LL a ^ (-(2 / 25) : ℝ)) + |C| * C2 * (2 * CL * Cc) * c * sm_pl a (n + 5) * bx_LL a ^ (-(2 / 25) : ℝ) := by rw [pp, hκ]; ring
    _ ≤ N * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left sm1 N0) sm2
    _ = _ := by ring
end Rg
