import FixedCoupling.RgSmcC46
import FixedCoupling.RgSmcC47
/-!
# The other modes, part C48: the row of Prop. L for `Xⁿ`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

theorem smc_Lrown (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HL : sm_L F K) {CL : ℝ} (CL0 : 0 < CL) {C2 Cf : ℝ} (C20 : 0 ≤ C2) (Cf0 : 0 ≤ Cf) (i n : ℕ) (hn : n ≤ 2 * i + 1) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ J u, sm_LP F a (sm_Rb a) CL J u → ∀ (f g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → smc_Uq F a (C2 * sm_pl a 1) g →
      a ^ 3 * ∑ y, |smc_U F a g y| * |F.G a * ∫ χ, sm_q3 J y χ * (∑ z, a ^ 3 * f z * χ z) ^ n ∂F.law a t| ≤ ε * smc_E F a t i (fun z => a ^ 3 * f z) := by
  have i0 : (0 : ℝ) < 2 * i + 1 := by positivity
  obtain ⟨C, m, hL⟩ := HL CL ((2 * i + 2 : ℝ) / (2 * i + 1)) n CL0 (by rw [lt_div_iff₀ i0]; linarith)
  obtain ⟨c, c1, hs⟩ := smc_sizes2 B
  obtain ⟨c', c1', hs'⟩ := smc_sizes B
  obtain ⟨k, hA⟩ := smb_at_ev B D
  filter_upwards [hL, hs, hs', hA, smb_sz B, smc_pl1, smc_small (|C| * C2 * (5 * c + 2 * CL * (n * Cf * 40000) * c)) (m + 1) (show (0 : ℝ) < 2 / 25 by norm_num) ε0]
    with a hL ⟨z1, z2, z3, z4, G0, Λ0, Li0, A16⟩ hs' hA Z pl sm1 t ht J u HJ f g hf Us
  have A := hA t ht.1
  have a0 := Z.a0
  have pr := A.pr
  have L0 : 0 < bx_LL a := by linarith [Z.l1]
  have hq := hs'.2.2.2.2.2.2.2
  set q := 2 * ((bx_LL a ^ (2 * F.pw))⁻¹ + bx_LL a ^ 3 / F.side a ^ 2) with hqd
  set N := smc_E F a t i (fun z => a ^ 3 * f z) with hN
  have N1 : 1 ≤ N := smc_E1 _ _
  have p1 : 1 ≤ sm_pl a 1 := smc_pl_one pl 1
  have pn : 0 ≤ sm_pl a m := by have := smc_pl_one pl m; linarith
  set κ := C2 * sm_pl a 1 with hκ
  have κ0 : 0 ≤ κ := by positivity
  have s0 : 0 < (bx_LL a)⁻¹ := by positivity
  have e0 : 0 ≤ F.eta a := by unfold sm_Fam.eta; positivity
  have O3p : ∀ x : F.Site a, 0 < F.O3 a x := fun x => pow_pos (smb_Om_pos x) 3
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
  obtain ⟨W, hW⟩ : ∃ W : F.Site a → ℝ, ∀ y, W y = a ^ 4 * ∑ z, 2 * CL * smc_e (bx_LL a)⁻¹ a z y * (n * (Cf * F.O3 a z)) := ⟨_, fun _ => rfl⟩
  have lf : ∀ χ : F.Fld a, F.lin a f χ = ∑ z, a ^ 3 * f z * χ z := fun χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have row : ∀ y, |smc_U F a g y| * |F.G a * ∫ χ, sm_q3 J y χ * (∑ z, a ^ 3 * f z * χ z) ^ n ∂F.law a t| ≤
      |smc_U F a g y| * (|C| * sm_pl a m * (N * (F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 + F.eta a * sm_Rb a ^ 2 * (2 * F.Om a y + q)) * F.Lam a + F.G a * F.Lam a ^ 2 * (N * W y))) := fun y => by
    by_cases h0 : smc_U F a g y = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := hL t ht J u HJ y (fun _ => f) ((Us.sp y h0).trans A16)
    simp only [prod_const, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ _), sum_const, nsmul_eq_mul, lf, ← mul_assoc] at h
    refine h.trans ?_
    have n1 := smc_nrmn A (fun z => a ^ 3 * f z) 1 hn
    simp only [one_mul, abs_one] at n1
    have n2 : ∀ z, F.nrm a t ((2 * i + 2 : ℝ) / (2 * i + 1)) (fun χ => (n : ℝ) * f z * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1)) ≤ n * (Cf * F.O3 a z) * N := fun z => by
      refine (smc_nrmn A (fun z => a ^ 3 * f z) (n * f z) (i := i) (n := n - 1) (by omega)).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf z) (Nat.cast_nonneg n)) (by linarith)
    have nn : ∀ (p : ℝ) (h : F.Fld a → ℝ), 0 ≤ F.nrm a t p h := fun p h => Real.rpow_nonneg (integral_nonneg fun χ => by positivity) _
    have I0 : 0 ≤ F.I a fun z => |u y z| / a ^ 2 * F.nrm a t ((2 * i + 2 : ℝ) / (2 * i + 1)) (fun χ => (n : ℝ) * f z * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1)) :=
      mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg (by positivity) (nn _ _))
    have I1 : (F.I a fun z => |u y z| / a ^ 2 * F.nrm a t ((2 * i + 2 : ℝ) / (2 * i + 1)) (fun χ => (n : ℝ) * f z * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1))) ≤ N * W y := by
      rw [hW]
      calc _ ≤ a ^ 4 * ∑ z, (2 * CL * smc_e (bx_LL a)⁻¹ a z y) * (n * (Cf * F.O3 a z) * N) := by
            unfold sm_Fam.I; refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
            rw [smc_e_symm]
            exact mul_le_mul (uu y z) (n2 z) (nn _ _) (by have := smc_e_pos (a := a) s0 y z; positivity)
        _ = _ := by simp only [mul_sum]; exact sum_congr rfl fun z _ => by ring
    have T0 : F.th a y ≤ 2 * F.Om a y + q := smc_th_le L0 y
    have T1 : 0 ≤ F.th a y := by
      unfold sm_Fam.th; have r0 := smc_nr_nn y
      have : 0 ≤ min 1 (F.nr a y / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
      positivity
    have nX := nn ((2 * i + 2 : ℝ) / (2 * i + 1)) (fun χ => (∑ z, a ^ 3 * f z * χ z) ^ n)
    have Q0 : 0 ≤ F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 + F.eta a * sm_Rb a ^ 2 * F.th a y := by positivity
    have Q1 : F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 + F.eta a * sm_Rb a ^ 2 * F.th a y ≤ F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 + F.eta a * sm_Rb a ^ 2 * (2 * F.Om a y + q) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left T0 (by positivity))
    have gΛ : 0 ≤ F.G a * F.Lam a ^ 2 := by positivity
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) pn) (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul n1 Q1 Q0 (by linarith)) Λ0.le) (mul_le_mul_of_nonneg_left I1 gΛ)) ?_ (by positivity)
    exact add_nonneg (mul_nonneg (mul_nonneg nX Q0) Λ0.le) (mul_nonneg gΛ I0)
  have S1 : a ^ 3 * ∑ y, |smc_U F a g y| * (2 * F.Om a y + q) ≤ 3 * κ := by
    have : a ^ 3 * ∑ y, |smc_U F a g y| * (2 * F.Om a y + q) = 2 * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y) + q * (a ^ 3 * ∑ y, |smc_U F a g y|) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    rw [this]
    have q0 : 0 ≤ q := by rw [hqd]; positivity
    calc _ ≤ 2 * κ + q * (κ * sm_A a ^ 2) := by exact add_le_add (mul_le_mul_of_nonneg_left Us.s1 zero_le_two) (mul_le_mul_of_nonneg_left Us.s0 q0)
      _ = 2 * κ + (q * sm_A a ^ 2) * κ := by ring
      _ ≤ 2 * κ + 1 * κ := by gcongr
      _ = _ := by ring
  have O3s : a ^ 4 * ∑ x : F.Site a, F.O3 a x ≤ 40000 := by
    have h := smb_O3_sum (F := F) a0 A.a1
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have S2 : a ^ 3 * ∑ y, |smc_U F a g y| * W y ≤ 2 * CL * (n * Cf * 40000) * κ := by
    simp only [hW]
    calc _ = 2 * CL * (n * Cf) * (a ^ 4 * ∑ z, F.O3 a z * (a ^ 3 * ∑ y, |smc_U F a g y| * smc_e (bx_LL a)⁻¹ a z y)) := by
          simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
      _ ≤ 2 * CL * (n * Cf) * (a ^ 4 * ∑ z, F.O3 a z * κ) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Us.s2 z) (O3p z).le) (by positivity)) (by positivity)
      _ = 2 * CL * (n * Cf) * ((a ^ 4 * ∑ z, F.O3 a z) * κ) := by rw [← sum_mul]; ring
      _ ≤ 2 * CL * (n * Cf) * (40000 * κ) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => row y) (by positivity)).trans ?_
  have e2 := smc_lin3 univ (fun y => |smc_U F a g y|) (fun y => 2 * F.Om a y + q) (fun y => N * W y) (a ^ 3) (|C| * sm_pl a m) N (F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2) (F.eta a * sm_Rb a ^ 2) (F.Lam a) (F.G a * F.Lam a ^ 2)
  rw [e2]
  have e3 : a ^ 3 * ∑ y, |smc_U F a g y| * (N * W y) = N * (a ^ 3 * ∑ y, |smc_U F a g y| * W y) := by simp only [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e3]
  set l := bx_LL a ^ (-(2 / 25) : ℝ) with hl
  have l0 : 0 ≤ l := by positivity
  have R0 : 0 ≤ sm_Rb a ^ 2 := sq_nonneg _
  have Ri : 0 ≤ (sm_Rb a)⁻¹ ^ 2 := sq_nonneg _
  have P0 : 0 ≤ F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 := by positivity
  have pp : sm_pl a (m + 1) = sm_pl a m * sm_pl a 1 := by unfold sm_pl; ring
  have N0 : 0 ≤ N := by linarith
  have gΛ : 0 ≤ F.G a * F.Lam a ^ 2 := by positivity
  have W3 : 0 ≤ 2 * CL * (n * Cf * 40000) * κ := by positivity
  calc _ ≤ |C| * sm_pl a m * (N * F.Lam a * ((F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2) * (κ * sm_A a ^ 2) + F.eta a * sm_Rb a ^ 2 * (3 * κ)) + F.G a * F.Lam a ^ 2 * (N * (2 * CL * (n * Cf * 40000) * κ))) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left Us.s0 P0) (mul_le_mul_of_nonneg_left S1 (by positivity))) (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left S2 N0) gΛ)) (by positivity)
    _ = |C| * sm_pl a m * (N * κ * (F.G a * (sm_Rb a)⁻¹ ^ 2 * F.Lam a * sm_A a ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 * F.Lam a * sm_A a ^ 2 + 3 * (F.eta a * sm_Rb a ^ 2 * F.Lam a)) + F.G a * F.Lam a ^ 2 * (N * (2 * CL * (n * Cf * 40000) * κ))) := by ring
    _ ≤ |C| * sm_pl a m * (N * κ * (c * l + c * l + 3 * (c * l)) + c * l * (N * (2 * CL * (n * Cf * 40000) * κ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add z1 z2) (mul_le_mul_of_nonneg_left z3 (by norm_num))) (by positivity)) (mul_le_mul_of_nonneg_right z4 (by positivity))) (by positivity)
    _ = N * (|C| * C2 * (5 * c + 2 * CL * (n * Cf * 40000) * c) * sm_pl a (m + 1) * l) := by rw [pp, hκ]; ring
    _ ≤ N * ε := mul_le_mul_of_nonneg_left sm1 N0
    _ = _ := mul_comm _ _
end Rg
