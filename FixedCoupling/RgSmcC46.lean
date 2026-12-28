import FixedCoupling.RgSmcC40
import FixedCoupling.RgSmcC42
import FixedCoupling.RgSmcB16
/-!
# The other modes, part C46: sums of the direction `g = cut · W G∘st` and of `U = a 𝔨 g`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- `∑ Ω` over a ball. -/
lemma smc_O_ball {n : ℕ} [NeZero n] (a0 : 0 < a) (a1 : a ≤ 1) {ρ : ℝ} (h : a ≤ 2 * ρ) {f : norm_Site 4 n → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * smc_O a y) (hs : ∀ y, ρ < smc_r a y → f y = 0) : a ^ 4 * ∑ y, |f y| ≤ 1024000 * c * ρ ^ 2 := by
  classical
  have d : ∀ y ∈ smc_B n a ρ, smc_d a (0 : norm_Site 4 n) y ≤ 2 * ρ := fun y hy => by
    have := smc_d_le a0 0 y; rw [smc_r_zero, zero_add] at this
    have := smc_memB.1 hy; linarith
  have S := smc_S0 a0 h (0 : norm_Site 4 n) (smc_B n a ρ) d
  have e : ∑ y, |f y| ≤ ∑ y ∈ smc_B n a ρ, c * (32 * smc_e a a 0 y) := by
    rw [← sum_subset (subset_univ (smc_B n a ρ)) fun y _ hy => by rw [hs y (not_le.1 fun h => hy (smc_memB.2 h)), abs_zero]]
    exact sum_le_sum fun y _ => (hf y).trans (mul_le_mul_of_nonneg_left (smc_O_e0 a0 a0 a1 y) c0)
  calc _ ≤ a ^ 4 * ∑ y ∈ smc_B n a ρ, c * (32 * smc_e a a 0 y) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = c * 32 * (a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_e a a 0 y) := by simp only [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ c * 32 * (8000 * (2 * ρ) ^ 2) := by gcongr
    _ = _ := by ring

/-- The direction. -/
noncomputable def smc_gG (F : sm_Fam) (G : R5 → ℝ) (a : ℝ) (y : F.Site a) : ℝ := smc_cut a (4 * sm_A a) y * smc_ut 1 G a y
/-- The weight `Hg/a² - 2τ Ω² g`. -/
noncomputable def smc_vG (F : sm_Fam) (G : R5 → ℝ) (a t : ℝ) (y : F.Site a) : ℝ := smc_H (smc_gG F G a) y / a ^ 2 - 2 * F.tau a t * F.Om a y ^ 2 * smc_gG F G a y

/-- What is used of the direction `U`. -/
structure smc_Uq (F : sm_Fam) (a κ : ℝ) (g : F.Site a → ℝ) : Prop where
  sp : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 16 * sm_A a
  bd : ∀ y, |smc_U F a g y| ≤ a * (κ * F.Om a y)
  s0 : a ^ 3 * ∑ y, |smc_U F a g y| ≤ κ * sm_A a ^ 2
  s1 : a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y ≤ κ
  s2 : ∀ z, a ^ 3 * ∑ y, |smc_U F a g y| * smc_e (bx_LL a)⁻¹ a z y ≤ κ

lemma smc_aL {a : ℝ} (a0 : 0 < a) : a * bx_LL a ≤ 1 := by
  have h : bx_LL a ≤ 1 / a := by
    unfold bx_LL
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / a by positivity)
    linarith
  calc _ ≤ a * (1 / a) := mul_le_mul_of_nonneg_left h a0.le
    _ = 1 := by field_simp

theorem smc_dq (B : sm_Base F) (D : sm_Dict F) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smc_Dq F a C (2 * F.tau a t) (smc_vG F G a t) (smc_gG F G a) := by
  obtain ⟨C, C1, hC⟩ := smc_dg hG e hh
  obtain ⟨Ch, h00, hh0⟩ := smc_Hb hh
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨E, hE⟩ : ∃ z : ℝ, z = 1024000 * C * 256 + (40000 * (Ch + |κ| * C + C) + C * (1296 * 256) + C * (2 * (1024000 * 256))) + C + 40000 * C := ⟨_, rfl⟩
  have Q1 : 0 ≤ 1024000 * C * 256 := by positivity
  have Q2 : 0 ≤ 40000 * (Ch + |κ| * C + C) + C * (1296 * 256) + C * (2 * (1024000 * 256)) := by positivity
  have Q3 : 0 ≤ 40000 * C := by positivity
  refine ⟨E, by rw [hE]; linarith, ?_⟩
  filter_upwards [hA, smc_len_ev B 1, smc_len_ev B 128, smc_Q_ev B |>.choose_spec.2, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with a hA l1 l2 Q a4 t ht
  have A := hA t ht
  have a0 := A.O.a0
  have a1 : a ≤ 1 / 4 := a4.2.le
  obtain ⟨R0, _, _, _, A1, _⟩ := l1
  have A0 : 0 < sm_A a := by linarith
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have A2 : sm_A a ^ 2 ≤ bx_LL a := by
    have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have es : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := smc_side_eq
  have sd : 32 * (4 * sm_A a) ≤ a * ((F.L ^ F.N a : ℕ) : ℝ) := by rw [← es]; linarith [l2.2.2.2.1]
  have H := hC (F.L ^ F.N a) a (4 * sm_A a) a0 a1 (by linarith) sd
  have g0 : ∀ y, |smc_gG F G a y| ≤ C * smc_O a y := fun y => (H y).1
  have gs : ∀ y, 12 * sm_A a ≤ F.nr a y → smc_gG F G a y = 0 := fun y hy => (H y).2.1 (by change 12 * sm_A a ≤ smc_r a y at hy; linarith)
  have O3s : a ^ 4 * ∑ x : F.Site a, smc_O a x ^ 3 ≤ 40000 := by
    have h := smb_O3_sum (F := F) a0 A.a1
    rw [le_div_iff₀ (by positivity)] at h
    change (∑ x : F.Site a, smc_O a x ^ 3) * a ^ 4 ≤ 40000 at h; linarith
  have op := fun y : F.Site a => (smc_O_pos (a := a) y)
  have E1 : C ≤ E := by rw [hE]; linarith
  have τ0 : 0 ≤ F.tau a t := by unfold sm_Fam.tau; have := A.O.t0; have := A.O.z0; have := A.O.r1; positivity
  refine ⟨gs, fun y => (g0 y).trans (mul_le_mul_of_nonneg_right E1 (op y).le), ?_, ?_, ?_, ?_⟩
  · have h := smc_O_ball (n := F.L ^ F.N a) a0 (by linarith) (ρ := 12 * sm_A a) (by linarith) (by linarith : 0 ≤ C) g0 fun y hy => gs y hy.le
    calc _ ≤ _ := h
      _ = 1024000 * C * 144 * sm_A a ^ 2 := by ring
      _ ≤ E * sm_A a ^ 2 := by gcongr; rw [hE]; linarith
  · have pt : ∀ y : F.Site a, F.Om a y ^ 2 * |smc_gG F G a y| ≤ C * smc_O a y ^ 3 := fun y => by
      calc _ ≤ smc_O a y ^ 2 * (C * smc_O a y) := mul_le_mul_of_nonneg_left (g0 y) (sq_nonneg _)
        _ = _ := by ring
    calc _ ≤ a ^ 4 * ∑ y : F.Site a, C * smc_O a y ^ 3 := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => pt y) (by positivity)
      _ = C * (a ^ 4 * ∑ x : F.Site a, smc_O a x ^ 3) := by rw [← mul_sum]; ring
      _ ≤ C * 40000 := by gcongr
      _ ≤ E := by rw [hE]; linarith
  · set ρ := 4 * sm_A a with hρ
    have ρ0 : 0 < ρ := by positivity
    set ι := a + ((a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 2)⁻¹ with hι
    have P0 : 0 < a * ((F.L ^ F.N a : ℕ) : ℝ) := by linarith
    have ι0 : 0 ≤ ι := by positivity
    have ιA : ι * sm_A a ^ 2 ≤ 2 := by
      rw [hι, add_mul]
      have h1 : a * sm_A a ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left A2 a0.le).trans (smc_aL a0)
      have h2 : ((a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 2)⁻¹ * sm_A a ^ 2 ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact pow_le_pow_left₀ A0.le (by linarith) 2
      linarith
    set o := fun y : F.Site a => if smc_r a y ≤ 4 * ρ then smc_O a y else 0 with ho
    have so : a ^ 4 * ∑ y, |o y| ≤ 1024000 * 1 * (4 * ρ) ^ 2 := smc_O_ball a0 (by linarith) (by linarith) zero_le_one (fun y => by
      simp only [ho]; split_ifs
      · rw [abs_of_pos (op y), one_mul]
      · rw [abs_zero, one_mul]; exact (op y).le) fun y hy => by simp only [ho]; rw [ite_eq_right (not_le.2 hy)]
    have sb : a ^ 4 * ∑ y : F.Site a, (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) ≤ 1296 * (4 * ρ) ^ 4 * (ρ ^ 4)⁻¹ := smc_ball a0 (by linarith) (by positivity) fun y => by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · positivity
      · exact le_rfl
    have pt : ∀ y : F.Site a, a ^ 2 * |smc_H (smc_gG F G a) y| ≤ a ^ 4 * ((Ch + |κ| * C + C) * smc_O a y ^ 3 + C * (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) + C * ι * |o y|) := fun y => by
      have O3 : 0 < smc_O a y ^ 3 := pow_pos (op y) 3
      have sh0 : (0 : ℝ) ≤ if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0 := by split_ifs <;> positivity
      by_cases h4 : 4 * ρ < smc_r a y
      · have : smc_H (smc_gG F G a) y = 0 := (H y).2.2.2.1 h4
        rw [this, abs_zero, mul_zero]; positivity
      push Not at h4
      have h5 := (H y).2.2.2.2
      change |smc_O a y ^ 3 * h0 (stereo (bx_torY a y)) - (smc_H (smc_gG F G a) y / a ^ 2 - κ * smc_O a y ^ 2 * smc_gG F G a y)| ≤ _ at h5
      have ob : |o y| = smc_O a y := by simp only [ho]; rw [ite_eq_left h4, abs_of_pos (op y)]
      try rw [← hι] at h5
      have h6 : (if ρ ≤ smc_r a y then smc_O a y ^ 3 else 0) ≤ smc_O a y ^ 3 := by split_ifs <;> linarith
      have h7 : |smc_O a y ^ 3 * h0 (stereo (bx_torY a y))| ≤ Ch * smc_O a y ^ 3 := by
        rw [abs_mul, abs_of_pos O3, mul_comm]; exact mul_le_mul_of_nonneg_right (hh0 (bx_torY a y)) O3.le
      have h8 : |κ * smc_O a y ^ 2 * smc_gG F G a y| ≤ |κ| * C * smc_O a y ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos (op y) 2)]
        calc _ ≤ |κ| * smc_O a y ^ 2 * (C * smc_O a y) := mul_le_mul_of_nonneg_left (g0 y) (by have := op y; positivity)
          _ = _ := by ring
      have h9 : |smc_H (smc_gG F G a) y / a ^ 2| ≤ (Ch + |κ| * C + C) * smc_O a y ^ 3 + C * (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) + C * ι * |o y| := by
        rw [ob]
        have := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ C)
        rw [abs_le] at h5 h7 h8 ⊢
        constructor <;> nlinarith [h5.1, h5.2, h7.1, h7.2, h8.1, h8.2]
      rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 2), div_le_iff₀ (by positivity)] at h9
      calc _ ≤ a ^ 2 * (((Ch + |κ| * C + C) * smc_O a y ^ 3 + C * (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) + C * ι * |o y|) * a ^ 2) := mul_le_mul_of_nonneg_left h9 (sq_nonneg _)
        _ = _ := by ring
    rw [mul_sum]
    refine (sum_le_sum fun y _ => pt y).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have k1 : 1296 * (4 * ρ) ^ 4 * (ρ ^ 4)⁻¹ = 1296 * 256 := by field_simp; norm_num
    calc _ = (Ch + |κ| * C + C) * (a ^ 4 * ∑ y : F.Site a, smc_O a y ^ 3) + C * (a ^ 4 * ∑ y : F.Site a, if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) + C * ι * (a ^ 4 * ∑ y, |o y|) := by ring
      _ ≤ (Ch + |κ| * C + C) * 40000 + C * (1296 * 256) + C * ι * (1024000 * 1 * (4 * ρ) ^ 2) := by
          rw [k1] at sb
          have : 0 ≤ Ch + |κ| * C + C := by positivity
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left O3s this) (mul_le_mul_of_nonneg_left sb (by linarith))) (mul_le_mul_of_nonneg_left so (by positivity))
      _ = (Ch + |κ| * C + C) * 40000 + C * (1296 * 256) + C * (ι * sm_A a ^ 2 * (1024000 * 256)) := by rw [hρ]; ring
      _ ≤ (Ch + |κ| * C + C) * 40000 + C * (1296 * 256) + C * (2 * (1024000 * 256)) := by gcongr
      _ ≤ E := by rw [hE]; linarith
  · have : ∀ y : F.Site a, smc_H (smc_gG F G a) y / a ^ 2 - 2 * F.tau a t * F.Om a y ^ 2 * smc_gG F G a y - smc_vG F G a t y - 0 = 0 := fun y => by unfold smc_vG; ring
    simp only [this, abs_zero, sum_const_zero, mul_zero]
    have : 0 ≤ E := by linarith
    positivity

theorem smc_uq (B : sm_Base F) (D : sm_Dict F) {Cκ : ℝ} (Cκ1 : 1 ≤ Cκ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ (v g : F.Site a → ℝ) (τ : ℝ),
    smc_Dq F a Cκ τ v g → smc_Uq F a (C * sm_pl a 1) g := by
  obtain ⟨k, hA⟩ := smc_At_ev B D
  obtain ⟨cp, cp1, hp⟩ := smc_par B
  obtain ⟨E, hE⟩ : ∃ z : ℝ, z = 648 * (k : ℝ) ^ 5 * Cκ := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨1 + E * (1100 * cp), le_add_of_nonneg_right (by positivity), ?_⟩
  filter_upwards [hA, hp 1 le_rfl, smc_len_ev B (4 * k + 1), smc_pl1, sm_LL.eventually_ge_atTop 1] with a hA ⟨Sz, _, hℓ, _⟩ l1 pl L1 t ht v g τ R
  have A := hA.1 t ht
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
  have p1 : 1 ≤ sm_pl a 1 := smc_pl_one pl 1
  have op := fun y : F.Site a => (smc_O_pos (a := a) y)
  have bd : ∀ y, |smc_U F a g y| ≤ a * (E * smc_O a y) := fun y => by
    refine (smc_U_val A.K a0 g y (c := Cκ * (8 * smc_O a y)) (by have := op y; positivity) fun z hz => ?_).trans (le_of_eq (by rw [hE]; ring))
    refine (R.bg z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have d : smc_d a z y ≤ sm_Rb a := by
      have h3 := smb_len_cu (smb_cu_symm.1 hz)
      refine le_trans ?_ ks
      have : (cov_len (y - z) : ℝ) ≤ 4 * (k * smb_s F a) := by exact_mod_cast h3
      unfold smc_d; calc _ ≤ a * (4 * (k * smb_s F a)) := by gcongr
        _ = _ := by ring
    exact (smc_O_harn a0 z y).trans (by
      have d0 := smc_d_nn a0.le z y
      refine mul_le_mul_of_nonneg_right ?_ (op y).le; nlinarith)
  have hP : 1 ≤ a * ((F.L ^ F.N a : ℕ) : ℝ) := by linarith [Sz.P, Sz.ρ1]
  have hS := smc_hℓ (n := F.L ^ F.N a) a0 Sz.as s1' hP
  have h1ℓ := smc_ℓ1 (n := F.L ^ F.N a) s0 s1' hP
  set ℓ := smc_ℓ (F.L ^ F.N a) a (bx_LL a)⁻¹ with hℓe
  have eO := fun z : F.Site a => smc_EO a0 s0 s1' (mem_univ (0 : F.Site a)) (fun x _ => hS x) (mem_univ z)
  have oO := smc_O2 a0 s0 s1' (mem_univ (0 : F.Site a)) (fun x _ => hS x)
  have sw : ∀ (v : F.Site a → ℝ) (c : ℝ), (∀ y, 0 ≤ v y) → a ^ 4 * ∑ y, v y * smc_O a y ≤ c * ℓ → 0 ≤ c → c ≤ 1100 →
      a ^ 3 * ∑ y, |smc_U F a g y| * v y ≤ (1 + E * (1100 * cp)) * sm_pl a 1 := fun v c v0 h c0 c1 => by
    calc _ ≤ a ^ 3 * ∑ y, a * (E * smc_O a y) * v y := by
          gcongr with y _
          · exact v0 y
          · exact bd y
      _ = E * (a ^ 4 * ∑ y, v y * smc_O a y) := by
          rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ ≤ E * (1100 * (cp * sm_pl a 1)) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) E0
          exact mul_le_mul c1 hℓ (by linarith) (by norm_num)
      _ = E * (1100 * cp) * sm_pl a 1 := by ring
      _ ≤ _ := by gcongr; linarith
  have EC : E ≤ (1 + E * (1100 * cp)) * sm_pl a 1 := by
    have : E ≤ 1 + E * (1100 * cp) := by nlinarith
    exact this.trans (le_mul_of_one_le_right (by positivity) p1)
  refine ⟨fun y hy => ?_, fun y => (bd y).trans ?_, ?_, ?_, fun z => ?_⟩
  · obtain ⟨z, hz, gz⟩ := smc_U_supp A.K g y hy
    have h1 := smb_nr_cu a0 (smb_cu_symm.1 hz)
    have h2 : F.nr a z < 12 * sm_A a := by by_contra h; exact gz (R.sg z (not_lt.1 h))
    push_cast at h1
    nlinarith
  · have := op y
    change _ ≤ a * (_ * smc_O a y); gcongr
  · have h1 := smc_U_l1 A.K a0 g
    have h2 := R.g1
    have A0 : 0 ≤ sm_A a ^ 2 := sq_nonneg _
    have k5 : 81 * (k : ℝ) ^ 5 * Cκ ≤ E := by rw [hE]; gcongr; norm_num
    calc _ ≤ a ^ 3 * (a * (81 * k ^ 5 * ∑ z, |g z|)) := by gcongr
      _ = 81 * k ^ 5 * (a ^ 4 * ∑ z, |g z|) := by ring
      _ ≤ 81 * k ^ 5 * (Cκ * sm_A a ^ 2) := by gcongr
      _ = 81 * k ^ 5 * Cκ * sm_A a ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k5.trans EC) A0
  · refine sw (smc_O a) 1024 (fun y => (op y).le) ?_ (by norm_num) (by norm_num)
    have h2 : a ^ 4 * ∑ y : F.Site a, smc_O a y * smc_O a y = a ^ 4 * ∑ y : F.Site a, smc_O a y ^ 2 := by congr 1; exact sum_congr rfl fun y _ => (pow_two _).symm
    rw [h2]; exact oO
  · exact sw (smc_e (bx_LL a)⁻¹ a z) 32 (fun y => (smc_e_pos s0 z y).le) (eO z) (by norm_num) (by norm_num)
end Rg
