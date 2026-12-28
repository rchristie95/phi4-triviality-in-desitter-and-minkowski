import FixedCoupling.RgCrX7
import FixedCoupling.RgCrX6
/-!
# A cube with small flux, and tori above the critical mass

`crX_len_cube`: the statement `crit_len` with `(1 + |log δ|)⁴` in place of `(1 + |log δ|)²`.
`crX_torus_sus`: tori of side at least `C δ^(-1/2) (1 + |log δ|)` have susceptibility at most `C δ⁻¹ (1 + |log δ|)`.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.GS
open DSTriviality.Spin (Law gV)
variable {ρ : Measure ℝ} {J : ℝ≥0}

lemma crX_num2 {C : ℝ} (C0 : 0 < C) : ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∃ m : ℕ, (m : ℝ) ≤ a * (1 + |Real.log s|) ∧ 8 * ((1 / 2) ^ m * (C / s * (1 + |Real.log s|))) ≤ 1 / 2 := by
  set b := |Real.log (16 * C)| with hb
  have b0 : 0 ≤ b := abs_nonneg _
  refine ⟨2 * (b + 2) + 1, by positivity, fun s hs => ?_⟩
  have s0 := hs.1
  have ls : Real.log s ≤ 0 := Real.log_nonpos s0.le hs.2
  rw [abs_of_nonpos ls]
  set L := 1 + -Real.log s with hL
  have L1 : 1 ≤ L := by linarith
  set t := 2 * (b + 2) * L with ht
  have t0 : 0 ≤ t := by positivity
  refine ⟨⌈t⌉₊, by nlinarith [Nat.ceil_lt_add_one t0], ?_⟩
  have key : 16 * C * L / s ≤ 2 ^ ⌈t⌉₊ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_div (by positivity) s0.ne', Real.log_mul (by positivity) (by positivity)]
    have a1 := le_abs_self (Real.log (16 * C))
    have a2 := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
    have a3 := Real.log_two_gt_d9
    have a4 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
    have a5 : (b + 2) * L ≤ ⌈t⌉₊ * Real.log 2 := by nlinarith
    nlinarith [mul_nonneg b0 (sub_nonneg.2 L1)]
  have p : (0 : ℝ) < 2 ^ ⌈t⌉₊ := by positivity
  rw [one_div, inv_pow, inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ p]
  calc 8 * (C / s * L) = 1 / 2 * (16 * C * L / s) := by ring
    _ ≤ _ := by linarith

/-- The flux of a cube is at most eight times the sum over its outer layer. -/
lemma crX_flux_cube (hρ : Law ρ) (N : ℕ) : Ys ρ 1 (zb N) (zb (N + 1)) ≤ 8 * ∑ y ∈ zb N with N ≤ nrm y, gV ρ (fl 1) (zb N) 0 y := by
  classical
  unfold Ys
  rw [NNReal.coe_one, one_mul, mul_sum, sum_filter]
  refine sum_le_sum fun x hx => ?_
  have g0 := Spin.gV_nonneg hρ (K := fl 1) fl_nonneg (zb N) 0 x
  split_ifs with h
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ g0
    exact_mod_cast (card_le_card fun y hy => mem_nbs (mem_filter.1 hy).2).trans (nbs_card x)
  · refine (sum_eq_zero fun y hy => ite_eq_right fun k => ?_).le
    have := (nn_step k)
    exact (Finset.mem_sdiff.1 hy).2 (mem_zb.2 (by omega))

/-- **A cube with small flux above the critical point**: `crit_len` with the fourth power of the logarithm. -/
theorem crX_len_cube : open Classical in ∃ C ls : ℝ, 0 < C ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ n : ℕ, (n : ℝ) ^ 2 ≤ C / δ * (1 + |Real.log δ|) ^ 4 ∧
      ∑ x ∈ FlatTriviality.cube n, ∑ y ∈ FlatTriviality.cube (n + 1) \ FlatTriviality.cube n,
        (if FlatTriviality.nbr x y then FlatTriviality.gibbs (crit_rho lam (nc + δ)) 1 (FlatTriviality.cube n) (fun φ => φ 0 * φ x) else 0) ≤ 1 / 2 := by
  obtain ⟨C, C0, hC⟩ := crX_set
  obtain ⟨D, D0, hD⟩ := crX_Xi
  obtain ⟨a, a0, ha⟩ := crX_num2 D0
  refine ⟨a ^ 2 * (4 * C), 1, by positivity, one_pos, fun lam h0 h1 nc hc δ d0 d1 => ?_⟩
  have hl : 0 < lam / 4 := by positivity
  have hJ := crX_Jc h0 hc
  obtain ⟨r, r1, r2, S, W, S0, Sr, SW, Y⟩ := hC hl (by linarith) (8 + nc) hJ δ ⟨d0, d1⟩
  obtain ⟨su, xi⟩ := hD hl (by linarith) (8 + nc) hJ δ ⟨d0, d1⟩
  obtain ⟨m, m1, m2⟩ := ha δ ⟨d0, d1⟩
  have I : Law (nphi (lam / 4) (8 + nc + δ)) := nphi_law hl
  have Y0 : 0 ≤ Ys (nphi (lam / 4) (8 + nc + δ)) 1 S W := mul_nonneg NNReal.zero_le_coe (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs; exacts [Spin.gV_nonneg I fl_nonneg _ _ _, le_rfl])
  refine ⟨m * (r + 1), ?_, ?_⟩
  · push_cast
    have r3 : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have q : ((r : ℝ) + 1) ^ 2 ≤ 4 * (C / δ * (1 + |Real.log δ|) ^ 2) := by nlinarith
    calc ((m : ℝ) * (r + 1)) ^ 2 = (m : ℝ) ^ 2 * ((r : ℝ) + 1) ^ 2 := by ring
      _ ≤ (a * (1 + |Real.log δ|)) ^ 2 * (4 * (C / δ * (1 + |Real.log δ|) ^ 2)) := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) m1 2) q (by positivity) (by positivity)
      _ = _ := by ring
  · rw [crX_flux_eq h0, show 8 + (nc + δ) = 8 + nc + δ by ring]
    refine (crX_flux_cube I _).trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) m2)
    refine (crX_decay I (lieb_phi hl _) su S0 SW Sr (zb (m * (r + 1))) (m * (r + 1)) m 0 (mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)) (by rw [nrm_zero, zero_add])).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ Y0 Y.le m) xi ENNReal.toReal_nonneg (by positivity)

/-- **Large tori above the critical mass.** The side may be as small as the length of `crX_len`. -/
theorem crX_torus_sus : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ}, 0 < l → l ≤ 1 → ∀ mu : ℝ, Jc (nphi l mu) = 1 → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (n : ℕ) [NeZero n], C / s * (1 + |Real.log s|) ^ 2 ≤ (n : ℝ) ^ 2 → ∑ y, gT (nphi l (mu + s)) 1 n 0 y ≤ C / s * (1 + |Real.log s|) := by
  obtain ⟨C, C0, hC⟩ := crX_set
  obtain ⟨D, D0, hD⟩ := crX_Xi
  refine ⟨16 * C + 2 * D, by positivity, fun {l} hl l1 mu hJ s hs n _ hn => ?_⟩
  have s0 := hs.1
  obtain ⟨r, r1, r2, S, W, S0, Sr, SW, Y⟩ := hC hl l1 mu hJ s hs
  obtain ⟨su, xi⟩ := hD hl l1 mu hJ s hs
  have I : Law (nphi l (mu + s)) := nphi_law hl
  have p : 0 ≤ (1 + |Real.log s|) ^ 2 / s := by positivity
  have r4 : (4 * r : ℝ) ≤ n := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ hn
    calc (4 * r : ℝ) ^ 2 = 16 * (r : ℝ) ^ 2 := by ring
      _ ≤ 16 * (C / s * (1 + |Real.log s|) ^ 2) := by linarith
      _ = 16 * C * ((1 + |Real.log s|) ^ 2 / s) := by ring
      _ ≤ (16 * C + 2 * D) * ((1 + |Real.log s|) ^ 2 / s) := mul_le_mul_of_nonneg_right (by linarith) p
      _ = _ := by ring
  have r5 : 4 * r ≤ n := by exact_mod_cast r4
  have t := crX_torus I (add_law_phi hl _) (lieb_phi hl _) 1 (n := n) (by omega) Sr S0 SW
  have g0 : 0 ≤ ∑ y, gT (nphi l (mu + s)) 1 n 0 y := sum_nonneg fun y _ => gT_nonneg I _ _ _
  have u := (sum_le_sum fun x _ => gV_SS (fun x => ne_top_of_le_ne_top su (_root_.le_tsum _ x)) S x).trans (Xi_sum su S)
  have q : 0 ≤ (1 + |Real.log s|) / s := by positivity
  calc _ ≤ 2 * (D / s * (1 + |Real.log s|)) := by nlinarith
    _ = 2 * D * ((1 + |Real.log s|) / s) := by ring
    _ ≤ (16 * C + 2 * D) * ((1 + |Real.log s|) / s) := mul_le_mul_of_nonneg_right (by linarith) q
    _ = _ := by ring

end Rg
