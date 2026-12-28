import FixedCoupling.RgSmcC53
import FixedCoupling.RgSmcB15
import FixedCoupling.RgSmcC1
/-!
# The other modes, part C54: the remainder `Ω³h₀ - v - (2τ-κ) Ω³G`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The weight `Ω³ H∘st`. -/
noncomputable def smc_w3 (F : sm_Fam) (H : R5 → ℝ) (a : ℝ) (y : F.Site a) : ℝ := F.O3 a y * H (stereo (bx_torY a y))
/-- The remainder. -/
noncomputable def smc_RR (F : sm_Fam) (G h0 : R5 → ℝ) (κ a t : ℝ) (y : F.Site a) : ℝ := smc_w3 F h0 a y - smc_vG F G a t y - (2 * F.tau a t - κ) * smc_w3 F G a y

lemma smc_w3b {H : R5 → ℝ} (h : Continuous H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (y : F.Site a), |smc_w3 F H a y| ≤ C * F.O3 a y ∧ |H (stereo (bx_torY a y))| ≤ C := by
  obtain ⟨C, C0, hC⟩ := smc_Hb h
  refine ⟨C, C0, fun a y => ⟨?_, hC (bx_torY a y)⟩⟩
  unfold smc_w3
  rw [abs_mul, abs_of_pos (smb_O3_pos y), mul_comm]; exact mul_le_mul_of_nonneg_right (hC (bx_torY a y)) (smb_O3_pos y).le

/-- `g = Ω G∘st` for `|y| ≤ 8A`. -/
lemma smc_gd {G : R5 → ℝ} {C : ℝ} (hC : ∀ (a : ℝ) (y : F.Site a), |G (stereo (bx_torY a y))| ≤ C) (A0 : 0 < sm_A a) (y : F.Site a) :
    |smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y))| ≤ C * if 4 * sm_A a ≤ F.nr a y then F.Om a y else 0 := by
  have e : smc_gG F G a y = smc_cut a (4 * sm_A a) y * (F.Om a y * G (stereo (bx_torY a y))) := by
    unfold smc_gG smc_ut smc_u; rw [pow_one]; rfl
  have c01 := smc_cut01 (a := a) (4 * sm_A a) y
  have o : 0 < F.Om a y := smb_Om_pos y
  rw [e, show smc_cut a (4 * sm_A a) y * (F.Om a y * G (stereo (bx_torY a y))) - F.Om a y * G (stereo (bx_torY a y)) = -((1 - smc_cut a (4 * sm_A a) y) * (F.Om a y * G (stereo (bx_torY a y)))) by ring, abs_neg]
  split_ifs with h
  · rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 c01.2), abs_of_pos o]
    calc _ ≤ 1 * (F.Om a y * C) := mul_le_mul (by linarith [c01.1]) (mul_le_mul_of_nonneg_left (hC a y) o.le) (by positivity) zero_le_one
      _ = _ := by ring
  · rw [smc_cut_1 (by positivity) (by change F.nr a y ≤ _; push Not at h; linarith)]; simp

set_option maxHeartbeats 1000000 in
theorem smc_Rem (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (h53 : sm_53 F K) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0) :
    (∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ y : F.Site a, |smc_vG F G a t y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → F.GGk a t (fun y => a ^ 3 * smc_RR F G h0 κ a t y) (fun y => a ^ 3 * smc_RR F G h0 κ a t y) ≤ ε := by
  obtain ⟨C, C1, hC⟩ := smc_dg hG e hh
  obtain ⟨Ch, Ch0, hh0⟩ := smc_w3b (F := F) hh
  obtain ⟨Cg, Cg0, hg0⟩ := smc_w3b (F := F) hG.continuous
  obtain ⟨k, hA⟩ := smb_at_ev B D
  have C0 : 0 ≤ C := by linarith
  -- the setting
  have set1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1 / 4 ∧ 1 ≤ sm_A a ∧ 1 ≤ bx_LL a ∧ sm_A a ^ 2 ≤ bx_LL a ∧ 32 * (4 * sm_A a) ≤ a * ((F.L ^ F.N a : ℕ) : ℝ) ∧
      ∀ t, F.Rng a t → 0 ≤ 2 * F.tau a t ∧ 2 * F.tau a t ≤ 3 := by
    filter_upwards [smc_len_ev B 128, smb_sz B, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num), smc_tl B |>.choose_spec.2] with a l2 Z a4 htl
    have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
    have L0 : 0 < bx_LL a := by linarith
    refine ⟨Z.a0, a4.2.le, l2.2.2.2.2.1, L1, ?_, ?_, fun t ht => (htl t ht).1⟩
    · have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
      rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
    · rw [← smc_side_eq]; linarith [l2.2.2.2.1]
  constructor
  · refine ⟨16513 * C + 3 * C, by positivity, ?_⟩
    filter_upwards [set1] with a ⟨a0, a4, A1, L1, A2, sd, hτ⟩ t ht y
    obtain ⟨q1, q2, q3, q4, _⟩ := hC (F.L ^ F.N a) a (4 * sm_A a) a0 a4 (by linarith) sd y
    change |smc_gG F G a y| ≤ C * F.Om a y at q1
    change 3 * (4 * sm_A a) ≤ F.nr a y → smc_gG F G a y = 0 at q2
    change |smc_H (smc_gG F G a) y| ≤ C * a ^ 2 * F.Om a y at q3
    change 4 * (4 * sm_A a) < F.nr a y → smc_H (smc_gG F G a) y = 0 at q4
    have o : 0 < F.Om a y := smb_Om_pos y
    have o3 := smb_O3_pos y
    unfold smc_vG
    by_cases h : 4 * (4 * sm_A a) < F.nr a y
    · rw [q4 h, q2 (by linarith)]; simp; positivity
    push Not at h
    have h1 : |smc_H (smc_gG F G a) y / a ^ 2| ≤ C * F.Om a y := by
      rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 2), div_le_iff₀ (by positivity)]; linarith
    have h2 : |2 * F.tau a t * F.Om a y ^ 2 * smc_gG F G a y| ≤ 3 * C * F.O3 a y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hτ t ht).1, abs_of_pos (pow_pos o 2)]
      calc _ ≤ 3 * F.Om a y ^ 2 * (C * F.Om a y) := by have := (hτ t ht).2; gcongr
        _ = _ := by unfold sm_Fam.O3; ring
    have h3 : 1 ≤ 257 / 2 * sm_A a ^ 2 * F.Om a y := by
      have : F.Om a y = 2 / (1 + F.nr a y ^ 2) := smb_Om_eq y
      rw [this, mul_div_assoc', le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (smc_nr_nn y) h 2
      nlinarith
    have h4 : F.Om a y ≤ 16513 * bx_LL a ^ 2 * F.O3 a y := by
      calc F.Om a y = 1 ^ 2 * F.Om a y := by ring
        _ ≤ (257 / 2 * sm_A a ^ 2 * F.Om a y) ^ 2 * F.Om a y := by gcongr
        _ = 66049 / 4 * (sm_A a ^ 2) ^ 2 * F.O3 a y := by unfold sm_Fam.O3; ring
        _ ≤ 16513 * bx_LL a ^ 2 * F.O3 a y := by gcongr; norm_num
    have L2 : 1 ≤ bx_LL a ^ 2 := one_le_pow₀ L1
    calc _ ≤ C * F.Om a y + 3 * C * F.O3 a y := (abs_sub _ _).trans (add_le_add h1 h2)
      _ ≤ C * (16513 * bx_LL a ^ 2 * F.O3 a y) + 3 * C * F.O3 a y * bx_LL a ^ 2 := add_le_add (mul_le_mul_of_nonneg_left h4 C0) (le_mul_of_one_le_right (by positivity) L2)
      _ = _ := by ring
  · intro ε ε0
    obtain ⟨c1, hc1⟩ : ∃ z : ℝ, z = (3 + |κ|) * (4 * Cg) + Ch + 1 := ⟨_, rfl⟩
    have c10 : 0 < c1 := by rw [hc1]; positivity
    obtain ⟨Cs, n, Cs0, hsh⟩ := smc_shell2 B K0 h53 hA
    have hta := smc_tailG B D K0 (show 0 < ε / (8 * c1 ^ 2) by positivity)
    obtain ⟨c3, hc3⟩ : ∃ z : ℝ, z = C * (73 * (8 ^ 8 + 1)) := ⟨_, rfl⟩
    have c30 : 0 ≤ c3 := by rw [hc3]; positivity
    filter_upwards [set1, hsh, hta, hA, smc_Q_ev B |>.choose_spec.2, sma_ok B, smc_len_ev B (4 * k), smc_small ((8 ^ 8 + 1) * 256) 0 (show (0 : ℝ) < 6 by norm_num) one_pos, smc_small (Cs * (11 * C) ^ 2) n (show (0 : ℝ) < 1 / 12 by norm_num) (show 0 < ε / 16 by positivity),
      smc_small (c3 ^ 2 * smc_Xc k * (1 + K)) 0 (show (0 : ℝ) < 11 by norm_num) (show 0 < ε / 16 by positivity)] with a ⟨a0, a4, A1, L1, A2, sd, hτ⟩ hsh hta hA Q ok l1 sm1 sm2 sm3 t ht
    have A := hA t ht.1
    have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
    have L0 : 0 < bx_LL a := by linarith
    have hτ := hτ t ht.1
    have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1.2.1.trans (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
      have := l1.1; have := l1.2.2.1; nlinarith)
    obtain ⟨r1, hr1⟩ : ∃ r1 : F.Site a → ℝ, ∀ y, r1 y = smc_w3 F h0 a y - (smc_H (smc_gG F G a) y / a ^ 2 - κ * F.Om a y ^ 2 * smc_gG F G a y) := ⟨_, fun _ => rfl⟩
    set ρ := 4 * sm_A a with hρ
    have ρ0 : 1 ≤ ρ := by linarith
    set ι := a + ((a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 2)⁻¹ with hι
    have ι0 : 0 ≤ ι := by positivity
    have ι1 : ι * bx_LL a ^ 8 ≤ 8 ^ 8 + 1 := by
      have h1 := smc_aL8 a0 (by linarith)
      have h2 : ((a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 2)⁻¹ * bx_LL a ^ 8 ≤ 1 := by
        have h3 := Q.P1; rw [smc_side_eq] at h3
        have h4 : bx_LL a ^ 8 ≤ (a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 2 := by
          calc _ ≤ bx_LL a ^ 26 := pow_le_pow_right₀ L1 (by norm_num)
            _ = (bx_LL a ^ 13) ^ 2 := by ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2
        have : 0 < a * ((F.L ^ F.N a : ℕ) : ℝ) := by linarith
        rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact h4
      rw [hι, add_mul]; linarith
    have e6 : bx_LL a ^ (-6 : ℝ) * bx_LL a ^ 6 = 1 := by rw [← Real.rpow_natCast, ← Real.rpow_add L0]; norm_num
    have ι2 : ι * bx_LL a ^ 2 ≤ (8 ^ 8 + 1) * bx_LL a ^ (-6 : ℝ) := by
      calc _ = ι * bx_LL a ^ 2 * (bx_LL a ^ (-6 : ℝ) * bx_LL a ^ 6) := by rw [e6, mul_one]
        _ = ι * bx_LL a ^ 8 * bx_LL a ^ (-6 : ℝ) := by ring
        _ ≤ _ := by gcongr
    have b0 : ∀ y : F.Site a, |r1 y| ≤ C * ((if ρ ≤ F.nr a y then F.O3 a y else 0) + (if ρ ≤ F.nr a y ∧ F.nr a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) + ι * F.Om a y) := fun y => by
      rw [hr1]; exact (hC (F.L ^ F.N a) a ρ a0 a4 ρ0 sd y).2.2.2.2
    have O2 := fun y : F.Site a => smb_Om2 y
    have o := fun y : F.Site a => smb_Om_pos y
    have o3 := fun y : F.Site a => smb_O3_pos y
    have rA : ∀ y : F.Site a, F.Om a y = 2 / (1 + F.nr a y ^ 2) := fun y => smb_Om_eq y
    -- the three parts
    obtain ⟨f1, hf1⟩ : ∃ f : F.Site a → ℝ, ∀ y, f y = (2 * F.tau a t - κ) * (F.Om a y ^ 2 * (smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y)))) + if 4 * ρ < F.nr a y then r1 y else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨f2, hf2⟩ : ∃ f : F.Site a → ℝ, ∀ y, f y = if ρ ≤ F.nr a y ∧ F.nr a y ≤ 4 * ρ then r1 y else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨f3, hf3⟩ : ∃ f : F.Site a → ℝ, ∀ y, f y = if F.nr a y < ρ then r1 y else 0 := ⟨_, fun _ => rfl⟩
    have eR : ∀ y, smc_RR F G h0 κ a t y = f1 y + (f2 y + f3 y) := fun y => by
      have e0 : (if 4 * ρ < F.nr a y then r1 y else 0) + ((if ρ ≤ F.nr a y ∧ F.nr a y ≤ 4 * ρ then r1 y else 0) + if F.nr a y < ρ then r1 y else 0) = r1 y := by
        rcases lt_or_ge (F.nr a y) ρ with h | h
        · rw [ite_eq_right (by linarith), ite_eq_right (fun h' => absurd h'.1 (not_le.2 h)), ite_eq_left h]; ring
        · rcases lt_or_ge (4 * ρ) (F.nr a y) with h' | h'
          · rw [ite_eq_left h', ite_eq_right (fun h'' => absurd h''.2 (not_le.2 h')), ite_eq_right (not_lt.2 h)]; ring
          · rw [ite_eq_right (not_lt.2 h'), ite_eq_left ⟨h, h'⟩, ite_eq_right (not_lt.2 h)]; ring
      rw [hf1, hf2, hf3, add_assoc, e0, hr1]
      unfold smc_RR smc_vG smc_w3 sm_Fam.O3; ring
    have t1 : ∀ y, |f1 y| ≤ c1 * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0 := fun y => by
      rw [hf1]
      have h1 := smc_gd (F := F) (G := G) (fun a y => (hg0 a y).2) (by linarith : 0 < sm_A a) y
      have h2 : |2 * F.tau a t - κ| ≤ 3 + |κ| := (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hτ.1]; exact hτ.2) le_rfl)
      have h3 : |if 4 * ρ < F.nr a y then r1 y else 0| ≤ Ch * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0 := by
        by_cases h : 4 * ρ < F.nr a y
        · obtain ⟨_, q2, _, q4, _⟩ := hC (F.L ^ F.N a) a ρ a0 a4 ρ0 sd y
          change 3 * ρ ≤ F.nr a y → smc_gG F G a y = 0 at q2
          change 4 * ρ < F.nr a y → smc_H (smc_gG F G a) y = 0 at q4
          rw [ite_eq_left h, ite_eq_left (by rw [← hρ]; linarith), hr1, q4 h, q2 (by linarith)]
          simp only [zero_div, mul_zero, sub_zero]; exact (hh0 a y).1
        · rw [ite_eq_right h, abs_zero]; have := o3 y; split_ifs <;> positivity
      have h4 : |(2 * F.tau a t - κ) * (F.Om a y ^ 2 * (smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y))))| ≤ (3 + |κ|) * (4 * Cg) * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0 := by
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos (o y) 2)]
        calc _ ≤ (3 + |κ|) * (F.Om a y ^ 2 * (Cg * if 4 * sm_A a ≤ F.nr a y then F.Om a y else 0)) := by have := o y; gcongr
          _ = (3 + |κ|) * Cg * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0 := by unfold sm_Fam.O3; split_ifs <;> ring
          _ ≤ _ := by
              have := o3 y
              refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity)
              have : 0 ≤ (3 + |κ|) * Cg := by positivity
              linarith
      refine (abs_add_le _ _).trans ((add_le_add h4 h3).trans ?_)
      have := o3 y
      rw [← add_mul]; refine mul_le_mul_of_nonneg_right (by rw [hc1]; linarith) (by split_ifs <;> positivity)
    have t2 : ∀ y, |f2 y| ≤ 11 * C * ((4 * sm_A a) ^ 4)⁻¹ ∧ (f2 y ≠ 0 → 4 * sm_A a ≤ F.nr a y ∧ F.nr a y ≤ 4 * (4 * sm_A a)) := fun y => by
      rw [hf2]
      constructor
      · by_cases h : ρ ≤ F.nr a y ∧ F.nr a y ≤ 4 * ρ
        · rw [ite_eq_left h]
          have h1 := b0 y
          rw [ite_eq_left h.1, ite_eq_left h] at h1
          refine h1.trans ?_
          have h2 : F.Om a y ≤ 2 * (ρ ^ 2)⁻¹ := by
            rw [rA, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
            have := pow_le_pow_left₀ (by linarith) h.1 2; linarith
          have h3 : F.O3 a y ≤ 8 * (ρ ^ 4)⁻¹ := by
            calc _ = F.Om a y ^ 2 * F.Om a y := by unfold sm_Fam.O3; ring
              _ ≤ (2 * (ρ ^ 2)⁻¹) ^ 2 * 2 := mul_le_mul (pow_le_pow_left₀ (o y).le h2 2) (O2 y) (o y).le (by positivity)
              _ = _ := by rw [mul_pow, inv_pow, ← pow_mul]; ring
          have h4 : ι ≤ (ρ ^ 4)⁻¹ := by
            unfold sm_pl at sm1; rw [pow_zero, mul_one] at sm1
            rw [← one_div, le_div_iff₀ (by positivity)]
            calc _ = ι * (sm_A a ^ 2) ^ 2 * 256 := by rw [hρ]; ring
              _ ≤ ι * bx_LL a ^ 2 * 256 := by gcongr
              _ ≤ (8 ^ 8 + 1) * bx_LL a ^ (-6 : ℝ) * 256 := by gcongr
              _ = (8 ^ 8 + 1) * 256 * bx_LL a ^ (-6 : ℝ) := by ring
              _ ≤ 1 := sm1
          have h5 : ι * F.Om a y ≤ (ρ ^ 4)⁻¹ * 2 := mul_le_mul h4 (O2 y) (o y).le (by positivity)
          calc _ ≤ C * (8 * (ρ ^ 4)⁻¹ + (ρ ^ 4)⁻¹ + (ρ ^ 4)⁻¹ * 2) := by gcongr
            _ = _ := by ring
        · rw [ite_eq_right h, abs_zero]; positivity
      · intro h; by_contra h'; exact h (ite_eq_right h')
    have t3 : ∀ y, |f3 y| ≤ c3 * bx_LL a ^ (-6 : ℝ) * F.O3 a y := fun y => by
      rw [hf3]
      by_cases h : F.nr a y < ρ
      · rw [ite_eq_left h]
        have h1 := b0 y
        rw [ite_eq_right (not_le.2 h), ite_eq_right (fun h' => absurd h'.1 (not_le.2 h)), zero_add, zero_add] at h1
        have h3 : 1 ≤ 17 / 2 * sm_A a ^ 2 * F.Om a y := by
          rw [rA, mul_div_assoc', le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ (smc_nr_nn y) h.le 2
          nlinarith
        have h4 : F.Om a y ≤ 73 * bx_LL a ^ 2 * F.O3 a y := by
          have oy := o y; have oy3 := o3 y
          calc F.Om a y = 1 ^ 2 * F.Om a y := by ring
            _ ≤ (17 / 2 * sm_A a ^ 2 * F.Om a y) ^ 2 * F.Om a y := by gcongr
            _ = 289 / 4 * (sm_A a ^ 2) ^ 2 * F.O3 a y := by unfold sm_Fam.O3; ring
            _ ≤ 73 * bx_LL a ^ 2 * F.O3 a y := by gcongr; norm_num
        have oy3 := o3 y
        calc _ ≤ C * (ι * (73 * bx_LL a ^ 2 * F.O3 a y)) := h1.trans (by gcongr)
          _ = C * 73 * (ι * bx_LL a ^ 2) * F.O3 a y := by ring
          _ ≤ C * 73 * ((8 ^ 8 + 1) * bx_LL a ^ (-6 : ℝ)) * F.O3 a y := by gcongr
          _ = _ := by rw [hc3]; ring
      · rw [ite_eq_right h, abs_zero]; have := o3 y; positivity
    have g1 := hta t ht c1 c10.le f1 t1
    have g2 := hsh t ht (11 * C) (by positivity) f2 t2
    have g3 := smc_GG3 B A h8 (by positivity) t3
    have G1 : ε / (8 * c1 ^ 2) * c1 ^ 2 = ε / 8 := by field_simp
    have G2 : Cs * sm_pl a n * bx_LL a ^ (-(1 / 12) : ℝ) * (11 * C) ^ 2 ≤ ε / 16 := le_trans (le_of_eq (by ring)) sm2
    have G3 : (c3 * bx_LL a ^ (-6 : ℝ)) ^ 2 * smc_Xc k * (1 + F.S a t) ≤ ε / 16 := by
      have X0 := smc_Xc0 k
      unfold sm_pl at sm3; rw [pow_zero, mul_one] at sm3
      calc _ ≤ (c3 * bx_LL a ^ (-6 : ℝ)) ^ 2 * smc_Xc k * ((1 + K) * bx_LL a ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 := ht.2
            have h2 : √(bx_LL a) ≤ bx_LL a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
            nlinarith
        _ = c3 ^ 2 * smc_Xc k * (1 + K) * (bx_LL a ^ (-6 : ℝ) * bx_LL a ^ (-6 : ℝ) * bx_LL a ^ (1 : ℝ)) := by ring
        _ = c3 ^ 2 * smc_Xc k * (1 + K) * bx_LL a ^ (-11 : ℝ) := by rw [← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
        _ ≤ _ := sm3
    have hD := (sma_pd B ok).2
    have a1 := smc_GGk_add (t := t) B r0 hD (fun y => a ^ 3 * f1 y) (fun y => a ^ 3 * f2 y + a ^ 3 * f3 y)
    have a2 := smc_GGk_add (t := t) B r0 hD (fun y => a ^ 3 * f2 y) (fun y => a ^ 3 * f3 y)
    have e1 : (fun y => a ^ 3 * smc_RR F G h0 κ a t y) = fun y => a ^ 3 * f1 y + (a ^ 3 * f2 y + a ^ 3 * f3 y) := by funext y; rw [eR]; ring
    rw [e1]
    linarith

/-- `∫ f g ≈ ∫ f Ω G∘st`. -/
theorem smc_Ig (B : sm_Base F) {G : R5 → ℝ} (hG : Continuous G) {Cf : ℝ} (Cf0 : 0 ≤ Cf) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ f : F.Site a → ℝ, (∀ y, |f y| ≤ Cf * F.O3 a y) →
    |(F.I a fun y => f y * smc_gG F G a y) - F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y)))| ≤ ε := by
  obtain ⟨Cg, Cg0, hg0⟩ := smc_w3b (F := F) hG
  obtain ⟨cm, cm0, hm⟩ := smc_tailm B
  filter_upwards [hm, smc_len_ev B 1, smb_sz B, smc_small (Cf * (Cg * 2) * cm) 1 (show (0 : ℝ) < 5 / 8 by norm_num) ε0] with a hm l1 Z sm f hf
  have a0 := Z.a0
  have A1 := l1.2.2.2.2.1
  have e : (F.I a fun y => f y * smc_gG F G a y) - (F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y)))) = a ^ 4 * ∑ y, f y * (smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y))) := by
    unfold sm_Fam.I; rw [← mul_sub, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun y _ => by ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ a ^ 4 * ∑ y : F.Site a, Cf * (Cg * 2) * (if sm_A a ≤ F.nr a y then F.O3 a y else 0) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)) (by positivity)
        have o3 := smb_O3_pos y; have o := smb_Om_pos y; have o2 := smb_Om2 y
        rw [abs_mul]
        refine (mul_le_mul (hf y) (smc_gd (F := F) (G := G) (fun a y => (hg0 a y).2) (by linarith : 0 < sm_A a) y) (abs_nonneg _) (by positivity)).trans ?_
        split_ifs with h1 h2
        · calc _ ≤ Cf * F.O3 a y * (Cg * 2) := by gcongr
            _ = _ := by ring
        · exfalso; linarith
        · rw [mul_zero, mul_zero]; positivity
        · simp
    _ = Cf * (Cg * 2) * (a ^ 4 * ∑ y : F.Site a, (if sm_A a ≤ F.nr a y then F.O3 a y else 0)) := by rw [← mul_sum]; ring
    _ ≤ Cf * (Cg * 2) * (cm * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ)) := by gcongr
    _ = Cf * (Cg * 2) * cm * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ) := by ring
    _ ≤ ε := sm
end Rg
