import FixedCoupling.RgSmcB15
/-!
# Prop. S, part B16: size and sums of the direction `U`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

structure smc_Us (F : sm_Fam) (a κ : ℝ) (x : F.Site a) (b g : F.Site a → ℝ) : Prop where
  sp : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 16 * sm_A a
  bd : ∀ y, |smc_U F a g y| ≤ a * (κ * (smc_e (sm_Rb a) a x y + F.Om a y))
  s0 : a ^ 3 * ∑ y, |smc_U F a g y| ≤ κ * sm_A a ^ 2
  s1 : a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y ≤ κ
  s2 : ∀ z, a ^ 3 * ∑ y, |smc_U F a g y| * smc_e (bx_LL a)⁻¹ a z y ≤ κ
  bU : |∑ y, smc_w F a b y * smc_U F a g y| ≤ κ * (sm_Rb a)⁻¹ ^ 2

theorem smc_Us_ev (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (C₀ : ℝ) (C1 : 1 ≤ C₀) {Cκ : ℝ} (Cκ1 : 1 ≤ Cκ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (b g e : F.Site a → ℝ) (τ : ℝ),
    smc_Bump C₀ (sm_Rb a) a x b → smc_Dr F a (Cκ * sm_pl a 4) τ x b g e → smc_Us F a (C * sm_pl a 5) x b g := by
  obtain ⟨k, hA⟩ := smc_At_ev B D
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD C₀ C1
  obtain ⟨cp, cp1, hp⟩ := smc_par B
  set E := 648 * (k : ℝ) ^ 5 * Cκ with hE
  have E0 : 0 ≤ E := by positivity
  refine ⟨1 + E * (1100 * cp + 3 * Cc + 1), le_add_of_nonneg_right (by positivity), ?_⟩
  filter_upwards [hA, hcr, hp 1 le_rfl, smc_len_ev B (4 * k + 1), smc_pl1, sm_LL.eventually_ge_atTop 1] with a hA hcr ⟨Sz, _, hℓ, _⟩ l1 pl L1 t ht x b g e τ hb R
  have A := hA.1 t ht.1
  have a0 := A.O.a0
  obtain ⟨R0, lk, lR, _, A1, _⟩ := l1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have p0 : 0 ≤ a * smb_s F a := by positivity
  have ks : 4 * k * (a * smb_s F a) ≤ sm_Rb a := by nlinarith
  have R1 : sm_Rb a ≤ 1 := by nlinarith
  have L0 : 0 < bx_LL a := by linarith
  have s0 : 0 < (bx_LL a)⁻¹ := by positivity
  have s1' : (bx_LL a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have pl5 : sm_pl a 5 = sm_pl a 4 * sm_pl a 1 := by unfold sm_pl; ring
  have p1 : 1 ≤ sm_pl a 1 := smc_pl_one pl 1
  have p4 : 1 ≤ sm_pl a 4 := smc_pl_one pl 4
  have p5 : 1 ≤ sm_pl a 5 := smc_pl_one pl 5
  have p45 : sm_pl a 4 ≤ sm_pl a 5 := smc_pl_mono pl (by norm_num)
  have pw := fun y => smc_e_pos (a := a) R0 x y
  have op := fun y : F.Site a => (smc_O_pos (a := a) y)
  have bd : ∀ y, |smc_U F a g y| ≤ a * (E * sm_pl a 4 * (smc_e (sm_Rb a) a x y + smc_O a y)) := fun y => by
    refine (smc_U_val A.K a0 g y (c := Cκ * sm_pl a 4 * (8 * (smc_e (sm_Rb a) a x y + smc_O a y))) (by have := pw y; have := op y; positivity) fun z hz => ?_).trans (le_of_eq (by rw [hE]; ring))
    refine (R.bg z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have d : smc_d a z y ≤ sm_Rb a := by
      have h3 := smb_len_cu (smb_cu_symm.1 hz)
      refine le_trans ?_ ks
      have : (cov_len (y - z) : ℝ) ≤ 4 * (k * smb_s F a) := by exact_mod_cast h3
      unfold smc_d; calc _ ≤ a * (4 * (k * smb_s F a)) := by gcongr
        _ = _ := by ring
    have h1 := smc_e_harn a0 R0 (x := x) d
    have h2 : smc_O a z ≤ 8 * smc_O a y := (smc_O_harn a0 z y).trans (by
      have d0 := smc_d_nn a0.le z y; have := op y
      refine mul_le_mul_of_nonneg_right ?_ (op y).le; nlinarith)
    change smc_e (sm_Rb a) a x z + smc_O a z ≤ _
    linarith [pw y]
  have hP : 1 ≤ a * ((F.L ^ F.N a : ℕ) : ℝ) := by linarith [Sz.P, Sz.ρ1]
  have hS := smc_hℓ (n := F.L ^ F.N a) a0 Sz.as s1' hP
  have h1ℓ := smc_ℓ1 (n := F.L ^ F.N a) s0 s1' hP
  set ℓ := smc_ℓ (F.L ^ F.N a) a (bx_LL a)⁻¹ with hℓe
  have eO := fun z : F.Site a => smc_EO a0 s0 s1' (mem_univ (0 : F.Site a)) (fun x _ => hS x) (mem_univ z)
  have oO := smc_O2 a0 s0 s1' (mem_univ (0 : F.Site a)) (fun x _ => hS x)
  have eE := fun z : F.Site a => smc_E2 a0 s0 s1' (mem_univ (0 : F.Site a)) (fun x _ => hS x) (mem_univ z) (mem_univ x)
  have ea := fun y => smc_e_anti (a := a) s0 Sz.sR x y
  -- sums against a weight
  have sw : ∀ (v : F.Site a → ℝ) (c : ℝ), (∀ y, 0 ≤ v y) → a ^ 4 * ∑ y, v y * smc_e (bx_LL a)⁻¹ a x y + a ^ 4 * ∑ y, v y * smc_O a y ≤ c * ℓ → 0 ≤ c → c ≤ 1100 →
      a ^ 3 * ∑ y, |smc_U F a g y| * v y ≤ (1 + E * (1100 * cp + 3 * Cc + 1)) * sm_pl a 5 := fun v c v0 h c0 c1 => by
    calc _ ≤ a ^ 3 * ∑ y, a * (E * sm_pl a 4 * (smc_e (bx_LL a)⁻¹ a x y + smc_O a y)) * v y := by
          gcongr with y _
          · exact v0 y
          · exact (bd y).trans (by gcongr; exact ea y)
      _ = E * sm_pl a 4 * (a ^ 4 * ∑ y, v y * smc_e (bx_LL a)⁻¹ a x y + a ^ 4 * ∑ y, v y * smc_O a y) := by
          rw [← mul_add, ← sum_add_distrib, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ ≤ E * sm_pl a 4 * (1100 * (cp * sm_pl a 1)) := by gcongr; exact h.trans (by gcongr)
      _ = E * (1100 * cp) * sm_pl a 5 := by rw [pl5]; ring
      _ ≤ _ := by gcongr; nlinarith
  have k5 : 81 * (k : ℝ) ^ 5 * Cκ ≤ E := by rw [hE]; gcongr; norm_num
  refine ⟨fun y hy => ?_, fun y => (bd y).trans ?_, ?_, ?_, fun z => ?_, ?_⟩
  · obtain ⟨z, hz, gz⟩ := smc_U_supp A.K g y hy
    have h1 := smb_nr_cu a0 (smb_cu_symm.1 hz)
    have h2 : F.nr a z < 12 * sm_A a := by by_contra h; exact gz (R.sg z (not_lt.1 h))
    push_cast at h1
    nlinarith
  · have : E ≤ 1 + E * (1100 * cp + 3 * Cc + 1) := by nlinarith
    have := pw y; have := op y
    change _ ≤ a * (_ * (_ + smc_O a y)); gcongr
  · have h1 := smc_U_l1 A.K a0 g
    have h2 := R.g1
    have A0 : 0 ≤ sm_A a ^ 2 := sq_nonneg _
    calc _ ≤ a ^ 3 * (a * (81 * k ^ 5 * ∑ z, |g z|)) := by gcongr
      _ = 81 * k ^ 5 * (a ^ 4 * ∑ z, |g z|) := by ring
      _ ≤ 81 * k ^ 5 * (Cκ * sm_pl a 4 * sm_A a ^ 2) := by gcongr
      _ = 81 * k ^ 5 * Cκ * sm_pl a 4 * sm_A a ^ 2 := by ring
      _ ≤ (1 + E * (1100 * cp + 3 * Cc + 1)) * sm_pl a 5 * sm_A a ^ 2 := by gcongr; nlinarith
  · refine sw (smc_O a) 1056 (fun y => (op y).le) ?_ (by norm_num) (by norm_num)
    have h1 : a ^ 4 * ∑ y, smc_O a y * smc_e (bx_LL a)⁻¹ a x y = a ^ 4 * ∑ y, smc_e (bx_LL a)⁻¹ a x y * smc_O a y := by congr 1; exact sum_congr rfl fun y _ => mul_comm _ _
    have h2 : a ^ 4 * ∑ y : F.Site a, smc_O a y * smc_O a y = a ^ 4 * ∑ y : F.Site a, smc_O a y ^ 2 := by congr 1; exact sum_congr rfl fun y _ => (pow_two _).symm
    rw [h1, h2]; linarith [eO x]
  · refine sw (smc_e (bx_LL a)⁻¹ a z) 33 (fun y => (smc_e_pos s0 z y).le) ?_ (by norm_num) (by norm_num)
    linarith [eO z, eE z]
  · have hi := ((hcr t ht).2.2 x b hb).2
    have Ri : 1 ≤ (sm_Rb a)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1)
    calc _ ≤ ∑ y, a ^ 4 * (|b y - smc_D a b * F.O3 a y| * (E * sm_pl a 4 * (3 * (sm_Rb a)⁻¹ ^ 2))) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          unfold smc_w
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
          have h1 : smc_e (sm_Rb a) a x y + smc_O a y ≤ 3 * (sm_Rb a)⁻¹ ^ 2 := by
            have := smc_e_le (a := a) R0 x y; have := smc_O_le (a := a) y; rw [← inv_pow] at *; linarith
          calc _ ≤ a ^ 3 * |b y - smc_D a b * F.O3 a y| * (a * (E * sm_pl a 4 * (3 * (sm_Rb a)⁻¹ ^ 2))) := by gcongr; exact (bd y).trans (by gcongr)
            _ = _ := by ring)
      _ = (a ^ 4 * ∑ y, |b y - smc_D a b * F.O3 a y|) * (E * sm_pl a 4 * (3 * (sm_Rb a)⁻¹ ^ 2)) := by rw [← mul_sum, ← sum_mul]; ring
      _ ≤ Cc * (E * sm_pl a 4 * (3 * (sm_Rb a)⁻¹ ^ 2)) := by gcongr
      _ = E * (3 * Cc) * sm_pl a 4 * (sm_Rb a)⁻¹ ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith
end Rg
