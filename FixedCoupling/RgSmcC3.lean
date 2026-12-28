import FixedCoupling.RgSmcC2
/-!
# Prop. A, part C3: the direction `U = a 𝔨 g`, `g = Ω·cut`: all pointwise bounds; the lump for `|y| ≤ 𝖫`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The facts on the direction. -/
structure smc_Dir (F : sm_Fam) (a ρ C : ℝ) (g : F.Site a → ℝ) : Prop where
  C1 : 1 ≤ C
  g0 : ∀ y, 0 ≤ g y ∧ g y ≤ F.Om a y
  g1 : ∀ y, F.nr a y ≤ 2 * ρ → g y = F.Om a y
  Hm : ∀ y, F.nr a y ≤ 4 * ρ → |smc_H g y - 2 * a ^ 2 * (g y * F.Om a y ^ 2)| ≤ C * (a ^ 2 * (a ^ 2 + (ρ ^ 2)⁻¹)) * F.Om a y
  Hb : ∀ y, |smc_H g y| ≤ C * a ^ 2 * F.Om a y
  Hs : ∀ y, 4 * ρ < F.nr a y → smc_H g y = 0
  Ug : ∀ y, |smc_U F a g y - a * g y| ≤ a * (C * (a * smb_s F a) ^ 2 * F.Om a y)
  Ub : ∀ y, |smc_U F a g y| ≤ a * (C * F.Om a y)
  Us : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 4 * ρ
  Lb : ∀ y, |∑ μ, st_L μ (smc_U F a g) y| ≤ a ^ 3 * (C * F.Om a y)
  Ls : ∀ y, ∑ μ, st_L μ (smc_U F a g) y ≠ 0 → F.nr a y ≤ 4 * ρ + 1

set_option maxHeartbeats 1000000 in
theorem smc_dir0' (B : sm_Base F) {K C : ℝ} (K0 : 0 ≤ K) (C0 : 0 ≤ C) (k : ℕ) : ∃ C', ∀ a ρ : ℝ, sma_Ok F a → smb_Kn F a k → 0 < a → a ≤ 1 / 4 → 1 ≤ ρ → 32 * ρ ≤ F.side a → a * smb_s F a ≤ 1 → 4 * (a * (k * smb_s F a)) ≤ 1 → (∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) →
    (∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0) → ∀ g : F.Site a → ℝ, (∀ y, 0 ≤ g y ∧ g y ≤ F.Om a y) → (∀ y, F.nr a y ≤ 2 * ρ → g y = F.Om a y) →
    (∀ y, 3 * ρ ≤ F.nr a y → g y = 0) → (∀ y, 4 * ρ < F.nr a y → smc_H g y = 0) → (∀ y, F.nr a y ≤ 4 * ρ → |smc_H g y - 2 * a ^ 2 * (g y * F.Om a y ^ 2)| ≤ C * (a ^ 2 * (a ^ 2 + (ρ ^ 2)⁻¹)) * F.Om a y) → smc_Dir F a ρ C' g := by
  obtain ⟨CH, hCH⟩ : ∃ z, z = 2 * C + 8 := ⟨_, rfl⟩
  have CH0 : 0 ≤ CH := by rw [hCH]; positivity
  have w1 : 0 ≤ 8000 * K * CH := by positivity
  have w2 : 0 ≤ 81 * (k : ℝ) ^ 5 * (8 * CH) := by positivity
  refine ⟨C + CH + 8000 * K * CH + 81 * k ^ 5 * (8 * CH) + 3, fun a ρ ok Kn a0 a1 ρ1 hP as kr tr hW g gA0 gA1 gA3 Hs hm => ?_⟩
  set C' := C + CH + 8000 * K * CH + 81 * k ^ 5 * (8 * CH) + 3 with hC'
  have es : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have ρ0 : 0 < ρ := by linarith
  have o := fun y : F.Site a => smc_O_pos (a := a) y
  have o2 := fun y : F.Site a => smc_O_le (a := a) y
  have ρi : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ρ1)
  have a2 : a ^ 2 ≤ 1 := by nlinarith
  have Hb : ∀ y : F.Site a, |smc_H g y| ≤ CH * a ^ 2 * F.Om a y := fun y => by
    have oy : 0 < F.Om a y := o y
    have oy2 : F.Om a y ≤ 2 := o2 y
    rcases le_or_gt (F.nr a y) (4 * ρ) with hy | hy
    · have h1 := (abs_sub_abs_le_abs_sub _ _).trans (hm y hy)
      obtain ⟨g0, g1⟩ := gA0 y
      have g1 : g y ≤ F.Om a y := g1
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * a ^ 2 * (g y * F.Om a y ^ 2))] at h1
      have h2 : 2 * a ^ 2 * (g y * F.Om a y ^ 2) ≤ 8 * a ^ 2 * F.Om a y := by
        calc _ ≤ 2 * a ^ 2 * (F.Om a y * 2 ^ 2) := by gcongr
          _ = _ := by ring
      have h3 : C * (a ^ 2 * (a ^ 2 + (ρ ^ 2)⁻¹)) * F.Om a y ≤ C * (a ^ 2 * 2) * F.Om a y := by gcongr; linarith
      calc _ ≤ C * (a ^ 2 * 2) * F.Om a y + 8 * a ^ 2 * F.Om a y := by linarith
        _ = _ := by rw [hCH]; ring
    · rw [Hs y hy, abs_zero]; positivity
  have cu : ∀ {y z : F.Site a}, z ∈ smb_cu y (k * smb_s F a) → F.nr a y ≤ F.nr a z + 1 ∧ F.Om a z ≤ 8 * F.Om a y := fun {y z} hz => by
    have h1 := smb_len_cu hz
    have h2 : F.dst a y z ≤ 1 := by
      unfold sm_Fam.dst
      calc a * (cov_len (z - y) : ℝ) ≤ a * ((4 * (k * smb_s F a) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) a0.le
        _ ≤ 1 := by push_cast; linarith
    exact ⟨(smc_r_tri' a0 y z).trans (add_le_add_right h2 _), smc_O_near a0 h2⟩
  have Ug : ∀ y, |smc_U F a g y - a * g y| ≤ a * (8000 * K * CH * (a * smb_s F a) ^ 2 * F.Om a y) := fun y => by
    have oy : 0 < F.Om a y := o y
    have h1 := smc_W_slow (F := F) a0 Kn.s1 K0 hW (f := smc_H g) (y := y) (c := CH * a ^ 2 * (8 * F.Om a y)) (by positivity) fun z hz => (Hb z).trans (by gcongr; exact smc_O_near a0 (hz.trans as))
    rw [smc_Ug, show ∀ x w : ℝ, a * (x - w) - a * x = -(a * w) by intros; ring, abs_neg, abs_mul, abs_of_pos a0]
    refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq (by ring))) a0.le
  have Us3 : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 4 * ρ := fun y hy => by
    obtain ⟨z, hz, h1⟩ := smc_U_supp Kn _ y hy
    have h2 : F.nr a z < 3 * ρ := by by_contra h3; exact h1 (gA3 z (not_lt.1 h3))
    linarith [(cu hz).1]
  have Ub : ∀ y, |smc_U F a g y| ≤ a * ((8000 * K * CH + 1) * F.Om a y) := fun y => by
    have oy : 0 < F.Om a y := o y
    have h1 := (abs_sub_abs_le_abs_sub _ _).trans (Ug y)
    obtain ⟨g0, g1⟩ := gA0 y
    have g1 : g y ≤ F.Om a y := g1
    rw [abs_of_nonneg (mul_nonneg a0.le g0)] at h1
    have h2 : a * (8000 * K * CH * (a * smb_s F a) ^ 2 * F.Om a y) ≤ a * (8000 * K * CH * 1 * F.Om a y) := by gcongr; exact pow_le_one₀ (by positivity) as
    have h3 := mul_le_mul_of_nonneg_left g1 a0.le
    linarith
  have eL : ∀ y, ∑ μ, st_L μ (smc_U F a g) y = (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ * smc_U F a g y - smc_U F a (smc_H g) y := fun y => by
    have e1 : ∑ μ, st_L μ (smc_U F a g) y = (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ * smc_U F a g y - smc_H (smc_U F a g) y := by
      unfold smc_H st_L; rw [sub_add_cancel_left, ← sum_neg_distrib]; exact sum_congr rfl fun μ _ => by ring
    rw [e1]; congr 1
    have s0 : (F.C0 a)ᵀ = F.C0 a := by ext x y; rw [transpose_apply, smc_C0eq]; exact smc_C_symm _ _
    have s1 : (F.C1 a)ᵀ = F.C1 a := by
      have := (sma_pd B ok).1.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have : smc_H (smc_U F a g) = a • ((F.kk a)ᵀ *ᵥ smc_H g) := by
      rw [← smc_C0inv, ← smc_C0inv, smc_Umat, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
      unfold sm_Fam.kk
      rw [transpose_mul, transpose_nonsing_inv, s0, s1, mul_assoc]
    rw [this, smc_kt B ok tr, smc_Umat]
  have mm : (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ ≤ a ^ 2 := by
    have n0 : (0 : ℝ) < ((F.L ^ F.N a : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (F.L ^ F.N a)
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow, ← es]; exact one_le_pow₀ (by linarith)
  have m0 : 0 ≤ (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  have hc : 1 ≤ C' ∧ C ≤ C' ∧ CH ≤ C' ∧ 8000 * K * CH ≤ C' ∧ 8000 * K * CH + 1 ≤ C' ∧ (8000 * K * CH + 1) + 81 * k ^ 5 * (8 * CH) ≤ C' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hc
  clear_value C'
  refine ⟨hc1, gA0, gA1, fun y hy => (hm y hy).trans ?_, fun y => (Hb y).trans ?_, Hs, fun y => (Ug y).trans ?_, fun y => (Ub y).trans ?_, Us3, fun y => ?_, fun y hy => ?_⟩
  · have oy : 0 < F.Om a y := o y
    gcongr
  · have oy : 0 < F.Om a y := o y
    gcongr
  · have oy : 0 < F.Om a y := o y
    gcongr
  · have oy : 0 < F.Om a y := o y
    gcongr
  · have oy : 0 < F.Om a y := o y
    rw [eL]
    have h2 := smc_U_val Kn a0 (smc_H g) y (c := CH * a ^ 2 * (8 * F.Om a y)) (by positivity) fun z hz => (Hb z).trans (by gcongr; exact (cu hz).2)
    refine (abs_sub _ _).trans ((add_le_add ?_ h2).trans (?_ : a ^ 2 * (a * ((8000 * K * CH + 1) * F.Om a y)) + _ ≤ _))
    · rw [abs_mul, abs_of_nonneg m0]; exact mul_le_mul mm (Ub y) (abs_nonneg _) (by positivity)
    · calc _ = a ^ 3 * (((8000 * K * CH + 1) + 81 * k ^ 5 * (8 * CH)) * F.Om a y) := by ring
        _ ≤ _ := by gcongr
  · by_contra h3
    refine hy ?_
    rw [eL]
    have q1 : smc_U F a g y = 0 := by by_contra h4; exact h3 ((Us3 y h4).trans (by linarith))
    have q2 : smc_U F a (smc_H g) y = 0 := by
      by_contra h4
      obtain ⟨z, hz, h5⟩ := smc_U_supp Kn _ y h4
      have : F.nr a z ≤ 4 * ρ := by by_contra h6; exact h5 (Hs z (not_le.1 h6))
      exact h3 (by linarith [(cu hz).1])
    rw [q1, q2]; ring

theorem smc_dir (B : sm_Base F) {K : ℝ} (K0 : 0 ≤ K) (k : ℕ) : ∃ C, ∀ a ρ : ℝ, sma_Ok F a → smb_Kn F a k → 0 < a → a ≤ 1 / 4 → 1 ≤ ρ → 32 * ρ ≤ F.side a → a * smb_s F a ≤ 1 → 4 * (a * (k * smb_s F a)) ≤ 1 → (∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) →
    (∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0) → smc_Dir F a ρ C (smc_gA a ρ) := by
  obtain ⟨C, C0, h⟩ := smc_H_gA
  obtain ⟨C', H⟩ := smc_dir0' B K0 C0 k
  refine ⟨C', fun a ρ ok Kn a0 a1 ρ1 hP as kr tr hW => ?_⟩
  have es : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have h := h (F.L ^ F.N a) a ρ a0 a1 ρ1 (by rw [← es]; exact hP)
  have ρ0 : 0 < ρ := by linarith
  refine H a ρ ok Kn a0 a1 ρ1 hP as kr tr hW _ (fun y => smc_gA0 ρ y) (fun y hy => ?_) (fun y hy => ?_) (fun y => (h y).1) fun y hy => ?_
  · unfold smc_gA; rw [smc_cut_1 ρ0 hy, one_mul]; rfl
  · unfold smc_gA; rw [smc_cut_0 ρ0 hy, zero_mul]
  · have h1 := (h y).2 hy
    have e : 2 * a ^ 2 * (smc_gA a ρ y * F.Om a y ^ 2) = 2 * a ^ 2 * (smc_cut a ρ y * smc_O a y ^ 3) := by
      unfold smc_gA; change 2 * a ^ 2 * (smc_cut a ρ y * smc_O a y * smc_O a y ^ 2) = _; ring
    rw [e]; exact h1

/-- The lump is `-2τΩ²` up to `𝖫³/side²`, for `|y| ≤ 𝖫`. -/
theorem smc_tl2 (B : sm_Base F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → (0 ≤ 2 * F.tau a t ∧ 2 * F.tau a t ≤ 3) ∧ ∀ y : F.Site a, F.nr a y ≤ bx_LL a →
    |F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2)| ≤ a ^ 2 * (C * (bx_LL a ^ 3 / F.side a ^ 2)) := by
  obtain ⟨C, C0, h⟩ := smc_tl B
  refine ⟨C, C0, ?_⟩
  filter_upwards [h, smb_ok B, smc_len_ev B 1] with a h O l1 t ht
  have O := O t ht.1
  have a0 := O.a0; have z0 := O.z0
  have L0 : 0 < bx_LL a := by linarith [O.l0]
  obtain ⟨h1, h2⟩ := h t ht
  refine ⟨h1, fun y hy => ?_⟩
  have w0 : ∀ y : F.Site a, F.nr a y ≤ bx_LL a → F.w a y = 0 := fun y hy => by
    have q : F.nr a y / bx_LL a ^ F.pw ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hy.trans (le_self_pow₀ O.l0 (by have := B.pw; omega))
    unfold sm_Fam.w
    rw [max_eq_left (by rw [mul_div_assoc]; linarith), min_eq_right zero_le_one, mul_zero]
  have z : F.nr a (0 : F.Site a) = 0 := smc_r_zero
  have e : ∀ y : F.Site a, F.nr a y ≤ bx_LL a → F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2) = a ^ 2 * (F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) / (a ^ 2 * F.zs a)) := fun y hy => by
    have h := sm_lump_form (F := F) (t := t) a0.ne' z0.ne' y
    have pz : F.p a = (F.zs a)⁻¹ := (inv_inv _).symm
    rw [w0 y hy, zero_div, mul_zero, add_zero] at h
    have : F.p a * F.tl a t y = a ^ 2 * (F.tl a t y / (a ^ 2 * F.zs a)) := by rw [pz]; field_simp
    rw [this, h]; ring
  have h3 := h2 0 (by rw [z]; linarith [l1.2.2.2.2.1])
  rwa [e y hy, ← e 0 (by rw [z]; exact L0.le)]
end Rg
