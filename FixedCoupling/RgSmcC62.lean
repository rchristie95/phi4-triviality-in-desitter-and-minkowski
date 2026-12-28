import FixedCoupling.RgSmcC61
/-!
# The other modes, part C62: `(1-τ)² (1+S)` is bounded; bounds of moments
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_Mo01 (B : sm_Base F) (r0 : 0 < F.ra a) (hD : (F.DD a).PosSemidef) (a0 : 0 < a) (O : smb_Ok F a t) : F.Mo a t 0 = 1 ∧ F.ra a * F.Mo a t 1 = F.S a t ∧ 0 ≤ F.Mo a t 2 ∧ F.Mo a t 2 ≤ 3 * F.Mo a t 1 ^ 2 := by
  have := smc_jP_prob (F := F) (a := a) (t := t) B
  have e1 : F.ra a * F.Mo a t 1 = F.S a t := by
    unfold sm_Fam.Mo sm_Fam.S bx_Sys.S; rw [pow_one, mul_one]; field_simp
  refine ⟨by rw [smc_Mo_j B r0]; simp, e1, ?_, ?_⟩
  · rw [smc_Mo_j B r0]; exact integral_nonneg fun o => Even.pow_nonneg ⟨2, rfl⟩ _
  · rw [smc_Mo_j B r0]
    refine (smc_jm B r0 a0 hD _ _ 2).trans ?_
    have e : smc_JV F a t (smb_hX F a) (fun _ => 0) = F.GG a t (F.O3 a) (F.O3 a) := by
      have := smc_GG_JV (F := F) (t := t) a0 (F.O3 a) fun _ => 0
      simp only [zero_mul, mul_zero, sum_const_zero, abs_zero, add_zero] at this
      exact this
    have h := smb_S_GG (t := t) B O
    have : F.GG a t (F.O3 a) (F.O3 a) = F.Mo a t 1 := mul_left_cancel₀ r0.ne' (h.symm.trans e1.symm)
    rw [e, this]
    have : ((2 * 2 - 1)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    rw [this]

/-- The mass. -/
theorem smc_mss (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (HA : sm_Av F K) : (∃ C : ℝ, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → 1 ≤ F.S a t → (1 - F.tau a t) ^ 2 * (1 + F.S a t) ≤ C) ∧
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → d ≤ 1 - F.tau a t → F.S a t ≤ C := by
  obtain ⟨c, ⟨C1, h1⟩, h2⟩ := HA
  obtain ⟨C2, h2⟩ := h2 0
  obtain ⟨V, hV⟩ : ∃ V, V = bx_vv + |C2| := ⟨_, rfl⟩
  have vv0 : 0 < bx_vv := by unfold bx_vv; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have base : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → 1 ≤ bx_LL a ∧ |c a t - 2 * (1 - F.tau a t)| ≤ |C1| * bx_LL a ^ (-(1 / 4) : ℝ) ∧ 1 / 4 ≤ F.ra a ∧ F.ra a ≤ 4 ∧ F.S a t = F.ra a * F.Mo a t 1 ∧
      c a t * F.Mo a t 1 ≤ V ∧ |c a t| * F.Mo a t 1 ≤ V + 9 / bx_vv ^ 2 * (3 * (16 * K ^ 2)) := by
    filter_upwards [h1, h2, sma_ok B, smb_ok B, smb_sz B] with a h1 h2 ok O Z t ht
    have O := O t ht.1.1
    have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
    have L0 : 0 < bx_LL a := by linarith
    have r0 : 0 < F.ra a := by linarith [O.r1]
    obtain ⟨m0, m1, m2, m3⟩ := smc_Mo01 B r0 (sma_pd B ok).2 Z.a0 O
    have S0 := sm_S_nn (F := F) a t
    have M0 : 0 ≤ F.Mo a t 1 := by by_contra h; push Not at h; nlinarith
    have M4 : F.Mo a t 1 ≤ 4 * F.S a t := by nlinarith [O.r1]
    have G0 : 0 ≤ F.G a := by have := Z.G1; by_contra h; push Not at h; nlinarith
    have e := h2 t ht
    rw [show 0 + 1 = 1 from rfl, show 0 + 2 = 2 from rfl, m0, pow_zero] at e; simp only [mul_one] at e
    have l1 : bx_LL a ^ (-(1 / 200) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos L1 (by norm_num)
    have l0 : 0 ≤ bx_LL a ^ (-(1 / 200) : ℝ) := by positivity
    have e2 : C2 * bx_LL a ^ (-(1 / 200) : ℝ) ≤ |C2| := by
      calc _ ≤ |C2| * bx_LL a ^ (-(1 / 200) : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) l0
        _ ≤ |C2| * 1 := by gcongr
        _ = _ := mul_one _
    have e3 := abs_le.1 (e.trans e2)
    push_cast at e3
    have q0 : 0 ≤ F.G a / bx_vv ^ 2 * F.Mo a t 2 := by positivity
    have q1 : F.G a / bx_vv ^ 2 * F.Mo a t 2 ≤ 9 / bx_vv ^ 2 * (3 * (16 * K ^ 2)) := by
      have s2 : F.S a t ^ 2 ≤ K ^ 2 * bx_LL a := by
        have := pow_le_pow_left₀ S0 ht.2 2; rwa [mul_pow, Real.sq_sqrt L0.le] at this
      have m4 : F.Mo a t 2 ≤ 3 * (16 * (K ^ 2 * bx_LL a)) := by
        have := pow_le_pow_left₀ M0 M4 2; nlinarith
      calc _ ≤ F.G a / bx_vv ^ 2 * (3 * (16 * (K ^ 2 * bx_LL a))) := by gcongr
        _ = F.G a * bx_LL a / bx_vv ^ 2 * (3 * (16 * K ^ 2)) := by ring
        _ ≤ _ := by have := Z.G2; gcongr
    refine ⟨L1, (h1 t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)), O.r1, O.r2, m1.symm, by linarith [e3.1, e3.2], ?_⟩
    have eab : |c a t| * F.Mo a t 1 = |c a t * F.Mo a t 1| := by rw [abs_mul, abs_of_nonneg M0]
    rw [eab, abs_le]
    have : 0 ≤ 9 / bx_vv ^ 2 * (3 * (16 * K ^ 2)) := by positivity
    constructor <;> linarith [e3.1, e3.2]
  obtain ⟨W, hW⟩ : ∃ W, W = V + 9 / bx_vv ^ 2 * (3 * (16 * K ^ 2)) := ⟨_, rfl⟩
  constructor
  · refine ⟨(4 * W) ^ 2 + C1 ^ 2 * K, ?_⟩
    filter_upwards [base] with a h t ht S1
    obtain ⟨L1, d1, r1, r2, eS, _, b2⟩ := h t ht
    rw [← hW] at b2
    have L0 : 0 < bx_LL a := by linarith
    set l := bx_LL a ^ (-(1 / 4) : ℝ) with hl
    have ll : l ^ 2 * √(bx_LL a) = 1 := by
      rw [Real.sqrt_eq_rpow, hl, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_add L0]; norm_num
    have hS : l ^ 2 * F.S a t ≤ K := by
      calc _ ≤ l ^ 2 * (K * √(bx_LL a)) := by gcongr; exact ht.2
        _ = K * (l ^ 2 * √(bx_LL a)) := by ring
        _ = K := by rw [ll, mul_one]
    set u := 1 - F.tau a t
    have M0 : 0 ≤ F.Mo a t 1 := by by_contra h; push Not at h; nlinarith
    have cS : |c a t| * F.S a t ≤ 4 * W := by
      rw [eS]; have := mul_nonneg (abs_nonneg (c a t)) M0
      nlinarith
    have cS2 : c a t ^ 2 * F.S a t ≤ (4 * W) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) cS 2
      rw [mul_pow, sq_abs] at h1
      have : c a t ^ 2 * F.S a t ≤ c a t ^ 2 * F.S a t ^ 2 := by gcongr; nlinarith
      linarith
    have u1 : (2 * u) ^ 2 ≤ 2 * c a t ^ 2 + 2 * (C1 ^ 2 * l ^ 2) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) d1 2
      rw [sq_abs, mul_pow, sq_abs] at h1
      nlinarith [sq_nonneg (c a t + (c a t - 2 * u))]
    have S0 : 0 ≤ F.S a t := by linarith
    calc _ ≤ (2 * u) ^ 2 / 2 * F.S a t := by nlinarith [sq_nonneg u]
      _ ≤ (2 * c a t ^ 2 + 2 * (C1 ^ 2 * l ^ 2)) / 2 * F.S a t := by gcongr
      _ = c a t ^ 2 * F.S a t + C1 ^ 2 * (l ^ 2 * F.S a t) := by ring
      _ ≤ _ := by gcongr
  · intro d d0
    refine ⟨4 * (V / d), ?_⟩
    have sm := smc_small |C1| 0 (show (0 : ℝ) < 1 / 4 by norm_num) d0
    filter_upwards [base, sm] with a h sm t ht hd
    obtain ⟨L1, d1, r1, r2, eS, b1, _⟩ := h t ht
    unfold sm_pl at sm; rw [pow_zero, mul_one] at sm
    have S0 := sm_S_nn (F := F) a t
    have M0 : 0 ≤ F.Mo a t 1 := by by_contra h; push Not at h; nlinarith
    have cd : d ≤ c a t := by have := (abs_le.1 (d1.trans sm)).1; linarith
    have : F.Mo a t 1 ≤ V / d := by rw [le_div_iff₀ d0]; nlinarith
    rw [eS]; nlinarith

/-- Moments of a form of bounded variance. -/
lemma smc_EV (B : sm_Base F) (A : smb_At F a t k) {β : F.Site a → ℝ} {V : ℝ} (h : F.GGk a t β β ≤ V) (i : ℕ) : smc_E F a t i β ≤ 1 + ((2 * (i + 1) - 1)‼ : ℝ) * V ^ (i + 1) := by
  unfold smc_E; linarith [smc_momV B A h (i + 1)]
/-- `f = O(s Ω³)`. -/
lemma smc_ES (B : sm_Base F) (D : sm_Dict F) (i : ℕ) (c V : ℝ) : ∃ M : ℝ, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ (s : ℝ) (f : F.Site a → ℝ), 0 ≤ s → (∀ y, |f y| ≤ s * c * F.O3 a y) → s ^ 2 * (1 + F.S a t) ≤ V → smc_E F a t i (fun z => a ^ 3 * f z) ≤ M := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  refine ⟨1 + ((2 * (i + 1) - 1)‼ : ℝ) * (|c| ^ 2 * smc_Xc k * V) ^ (i + 1), ?_⟩
  filter_upwards [hA, smc_len_ev B (4 * k)] with a hA l1 t ht s f s0 hf hs
  have A := hA t ht
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1.2.1.trans (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
      have := l1.1; have := l1.2.2.1; nlinarith)
  have X0 := smc_Xc0 k
  have o := fun y : F.Site a => (smb_O3_pos y).le
  have h := smc_GG3 B A h8 (c := s * |c|) (by positivity) fun y => (hf y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self c) s0) (o y))
  refine smc_EV B A (h.trans ?_) i
  calc _ = |c| ^ 2 * smc_Xc k * (s ^ 2 * (1 + F.S a t)) := by ring
    _ ≤ _ := by gcongr
end Rg
