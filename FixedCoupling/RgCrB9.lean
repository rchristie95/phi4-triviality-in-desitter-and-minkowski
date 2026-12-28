import FixedCoupling.RgCrB7
/-!
# Package C8, part 9: `crB_point`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
set_option maxHeartbeats 1000000 in
theorem crB_point (P : ℕ) : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (L : ℕ) [NeZero L], 36 + 2 * P ≤ L → ∀ (q : st_Prm), q.P = P → 1 ≤ q.l₀ → 0 < q.k₀ → ∀ B : ℝ, 1 ≤ B →
    ∃ A : ℝ, 0 < A ∧ ∀ (j : ℕ) (g : ℝ), 0 < g → ((q.l₀ : ℝ) / q.k₀) ^ 4 * g ≤ 1 → ∀ Z : st_Fn L (j + 2), ContDiff ℝ ∞ Z →
    (∀ φ, norm_T (st_Ph q (j + 2) (j + 1) (st_h q.k₀ L (j + 1) g)) Z φ ≤
        ENNReal.ofReal (B * Real.exp (1 / 2 * ∑ b : st_Blk L (j + 2) (j + 1), crB_D q b φ ^ 2))) →
    norm_T (st_Ph q (j + 2) (j + 1) (mom_l q.l₀ L (j + 1))) (fun φ => Z φ - 1) 0 ≤ ENNReal.ofReal (B * g) → ∀ ζ : st_Fld L (j + 2),
      ‖Z ζ - 1‖ ≤ g * A * Real.exp (τ * ∑ b ∈ crB_X L (j + 2) (j + 1), mom_K P (L ^ (j + 1)) (mom_l q.l₀ L (j + 1)) ζ b) ∧
      ∀ w : st_Fld L (j + 2), st_Ph q (j + 2) (j + 1) (mom_l q.l₀ L (j + 1)) w ≤ 1 → ∀ s : ℝ, |s| ≤ 1 → ‖Z (ζ + s • w) + Z (ζ + (-s) • w) - 2 * Z ζ‖ ≤
        g * A * Real.exp (τ * ∑ b ∈ crB_X L (j + 2) (j + 1), mom_K P (L ^ (j + 1)) (mom_l q.l₀ L (j + 1)) ζ b) * s ^ 2 := by
  obtain ⟨C₂, hC₂, hb⟩ := mom_block_le P
  refine ⟨C₂ + 1, by positivity, fun L _ hL q hqP hl hk B hB => ?_⟩
  subst hqP
  obtain ⟨CL, hCL, hc⟩ := mom_lemma2 q.P (L ^ 4)
  set n : ℝ := ((L ^ 4 : ℕ) : ℝ) with hn
  set δ : ℝ := 1 / (2 * (CL + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  set A₀ : ℝ := B + 2 * B * ((q.l₀ : ℝ) / q.k₀) ^ 4 with hA₀
  have A₀0 : 0 < A₀ := by positivity
  set A₁ : ℝ := A₀ * (Real.exp n * (8 + 2 / δ) ^ 2) with hA₁
  have A₁0 : 0 < A₁ := by positivity
  refine ⟨4 * A₁, by positivity, fun j g hg hsm Z sZ hZ h0 ζ => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have L0' : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have ll : (0 : ℝ) < q.l₀ := lt_of_lt_of_le one_pos (by exact_mod_cast hl)
  set l : ℝ≥0 := mom_l q.l₀ L (j + 1) with hldef
  set h : ℝ≥0 := st_h q.k₀ L (j + 1) g with hhdef
  set R : ℕ := L ^ (j + 1) with hR
  have R0 : 0 < R := by positivity
  have lne : l ≠ 0 := mom_l_ne (by positivity) (by omega) _
  have hh : (h : ℝ) = q.k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ (j + 1))⁻¹ := flB_h_eq (q := q) hk hg
  have hle : (l : ℝ) = q.l₀ * ((L : ℝ) ^ (j + 1))⁻¹ := flB_l_eq (q := q)
  have hne : h ≠ 0 := by rw [← NNReal.coe_ne_zero, hh]; positivity
  have rat : ((l : ℝ) / h) ^ 4 = ((q.l₀ : ℝ) / q.k₀) ^ 4 * g := by
    have := flB_g4 hg
    rw [hh, hle, div_pow, mul_pow, mul_pow, mul_pow, this]; field_simp
  have lh : l ≤ h := by
    rw [← NNReal.coe_le_coe]
    have a : (l : ℝ) / h ≤ 1 := by
      by_contra hcon; push Not at hcon
      have := one_lt_pow₀ hcon (n := 4) (by norm_num)
      linarith
    have h0 : (0:ℝ) < h := by positivity
    rwa [div_le_one h0] at a
  have big : 36 * R + 2 * q.P ≤ L ^ (j + 2) := by
    calc _ ≤ (36 + 2 * q.P) * R := by nlinarith
      _ ≤ L * R := Nat.mul_le_mul_right _ hL
      _ = _ := by rw [hR]; ring
  set S : st_Fld L (j + 2) → ℝ := fun φ => ∑ b : st_Blk L (j + 2) (j + 1), crB_D q b φ ^ 2 with hS
  set p : Seminorm ℝ (st_Fld L (j + 2)) := norm_PhiY l (R : ℝ≥0) q.P Set.univ with hp
  have cardB : (Fintype.card (st_Blk L (j + 2) (j + 1)) : ℝ) = n := by
    have : j + 2 - (j + 1) = 1 := by omega
    simp [st_Blk, ZMod.card, this, n]
  have pD : ∀ b : st_Blk L (j + 2) (j + 1), ∀ φ, crB_D q b φ ≤ norm_Phi l (R : ℝ≥0) q.P φ := fun b φ => norm_inf_le _ _ φ
  -- the bound at every field
  have U : ∀ φ, norm_T (norm_Phi l (R : ℝ≥0) q.P) (fun φ => Z φ - 1) φ ≤ ENNReal.ofReal (g * A₀ * (1 + p φ) ^ 4 * Real.exp (1 / 2 * S φ)) := fun φ => by
    have S0 : ∀ φ, 0 ≤ S φ := fun φ => sum_nonneg fun b _ => sq_nonneg _
    have I := norm_interp_Y (R := (R : ℝ≥0)) hne lne lh le_rfl q.P 4 (sZ.sub (contDiff_const (c := (1:ℂ)))) (Y := Set.univ)
      (fun φ ψ hφ => by rw [show φ = ψ from funext fun x => hφ x (Set.mem_univ x)]) φ
    refine I.trans ?_
    have sup : (⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h (R : ℝ≥0) q.P) (fun φ => Z φ - 1) (t • φ)) ≤ ENNReal.ofReal (2 * B * Real.exp (1 / 2 * S φ)) := by
      refine iSup₂_le fun t ht => ?_
      have a := norm_sub_T_le (norm_Phi h (R : ℝ≥0) q.P) sZ (contDiff_const (c := (1:ℂ))) (t • φ)
      rw [norm_T_const] at a
      refine a.trans ((add_le_add (hZ (t • φ)) (le_of_eq (by simp : ‖(1:ℂ)‖ₑ = ENNReal.ofReal 1))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have b : S (t • φ) ≤ S φ := sum_le_sum fun b _ => by
        have : crB_D q b (t • φ) ≤ crB_D q b φ := by
          unfold crB_D
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (apply_nonneg _ _) ht.2
        exact pow_le_pow_left₀ (apply_nonneg _ _) this 2
      have c : Real.exp (1 / 2 * S (t • φ)) ≤ Real.exp (1 / 2 * S φ) := Real.exp_le_exp.2 (by linarith)
      have d : 1 ≤ Real.exp (1 / 2 * S φ) := Real.one_le_exp (by linarith [S0 φ])
      have e : 1 ≤ B * Real.exp (1 / 2 * S φ) := one_le_mul_of_one_le_of_one_le hB d
      calc _ ≤ B * Real.exp (1 / 2 * S φ) + B * Real.exp (1 / 2 * S φ) := by gcongr
        _ = _ := by ring
    have rr : ((l / h : ℝ≥0) : ℝ≥0∞) ^ 4 = ENNReal.ofReal (((q.l₀ : ℝ) / q.k₀) ^ 4 * g) := by
      rw [← rat, ENNReal.ofReal_pow (by positivity), ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]
    have p0 : 0 ≤ p φ := apply_nonneg _ _
    calc _ ≤ (1 + ENNReal.ofReal (p φ)) ^ 4 * (ENNReal.ofReal (B * g) + ENNReal.ofReal (((q.l₀ : ℝ) / q.k₀) ^ 4 * g) * ENNReal.ofReal (2 * B * Real.exp (1 / 2 * S φ))) := by
          rw [rr]; gcongr
      _ = ENNReal.ofReal ((1 + p φ) ^ 4 * (B * g + ((q.l₀ : ℝ) / q.k₀) ^ 4 * g * (2 * B * Real.exp (1 / 2 * S φ)))) := by
          rw [ENNReal.ofReal_mul (p := (1 + p φ) ^ 4) (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one p0, ENNReal.ofReal_one,
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := ((q.l₀ : ℝ) / q.k₀) ^ 4 * g) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have d : 1 ≤ Real.exp (1 / 2 * S φ) := Real.one_le_exp (by linarith [S0 φ])
          have : B * g ≤ B * g * Real.exp (1 / 2 * S φ) := le_mul_of_one_le_right (by positivity) d
          calc _ ≤ (1 + p φ) ^ 4 * (B * g * Real.exp (1 / 2 * S φ) + ((q.l₀ : ℝ) / q.k₀) ^ 4 * g * (2 * B * Real.exp (1 / 2 * S φ))) := by gcongr
            _ = _ := by rw [hA₀]; ring
  -- the majorant
  set KK : ℝ := ∑ b ∈ crB_X L (j + 2) (j + 1), mom_K q.P R l ζ b with hKK
  have KK0 : 0 ≤ KK := sum_nonneg fun b _ => mom_K_nonneg _ _ _ _ _
  have SK : S ζ ≤ C₂ * KK := by
    rw [hKK, crB_X, sum_image fun a _ b _ e => crB_cor_inj (by omega) e, mul_sum]
    exact sum_le_sum fun b _ => hb (L ^ (j + 2)) R l R0 lne big (st_cor b) (st_nb 16 b) (fun y hy => by
      have := (st_mom_box 16 b y).2 hy; push_cast at this ⊢; exact this) ζ
  have pK : p ζ ^ 2 ≤ CL * KK := by
    have := hc (L ^ (j + 2)) R l R0 lne big (crB_X L (j + 2) (j + 1)) crB_X_card Set.univ (fun x _ =>
      ⟨st_cor (st_bk (j + 1) x), mem_image_of_mem _ (mem_univ _), by
        have := (st_mom_box 16 (st_bk (j + 1) x) x).2 (stF_self_nb (by omega) 16 x); push_cast at this ⊢; exact this⟩) ζ
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hCL)
    simp only [hKK, mom_K, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold mom_S
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mom_biUnion _ _ _ fun x => sq_nonneg _) (by positivity)
  have p0 : 0 ≤ p ζ := apply_nonneg _ _
  have V : A₀ * (2 + p ζ) ^ 4 * Real.exp (S ζ + n) ≤ A₁ * Real.exp ((C₂ + 1) * KK) := by
    have a := crB_four δ0 p0
    have b : 2 * δ * p ζ ^ 2 ≤ KK := by
      calc _ ≤ 2 * δ * (CL * KK) := by gcongr
        _ = CL / (CL + 1) * KK := by rw [hδ]; field_simp
        _ ≤ 1 * KK := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = KK := one_mul _
    calc _ ≤ A₀ * ((8 + 2 / δ) ^ 2 * Real.exp KK) * (Real.exp (C₂ * KK) * Real.exp n) := by
          rw [Real.exp_add]; gcongr; exact a.trans (by gcongr)
      _ = _ := by rw [hA₁, show Real.exp ((C₂ + 1) * KK) = Real.exp (C₂ * KK) * Real.exp KK by rw [← Real.exp_add]; congr 1; ring]; ring
  have W : ∀ w, norm_Phi l (R : ℝ≥0) q.P w ≤ 1 → ∀ r : ℝ, |r| ≤ 1 → norm_T (norm_Phi l (R : ℝ≥0) q.P) (fun φ => Z φ - 1) (ζ + r • w) ≤
      ENNReal.ofReal (g * A₁ * Real.exp ((C₂ + 1) * KK)) := fun w hw r hr => by
    refine (U _).trans (ENNReal.ofReal_le_ofReal ?_)
    have rw1 : norm_Phi l (R : ℝ≥0) q.P (r • w) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]; exact mul_le_one₀ hr (apply_nonneg _ _) hw
    have p1 : p (ζ + r • w) ≤ p ζ + 1 := (map_add_le_add p _ _).trans (by gcongr; exact (norm_inf_le _ _ _).trans rw1)
    have s1 : S (ζ + r • w) ≤ 2 * S ζ + 2 * n := by
      have : ∀ b : st_Blk L (j + 2) (j + 1), crB_D q b (ζ + r • w) ^ 2 ≤ 2 * crB_D q b ζ ^ 2 + 2 := fun b => by
        have a : crB_D q b (ζ + r • w) ≤ crB_D q b ζ + 1 := (map_add_le_add (norm_PhiY _ _ _ _) _ _).trans (by unfold crB_D; gcongr; exact (pD b _).trans rw1)
        have a0 : 0 ≤ crB_D q b (ζ + r • w) := apply_nonneg _ _
        have a1 : 0 ≤ crB_D q b ζ := apply_nonneg _ _
        nlinarith [sq_nonneg (crB_D q b ζ - 1)]
      refine (sum_le_sum fun b _ => this b).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, cardB]; ring
    have p2 : 0 ≤ p (ζ + r • w) := apply_nonneg _ _
    calc _ ≤ g * A₀ * (2 + p ζ) ^ 4 * Real.exp (S ζ + n) := by
          have q1 : (1 + p (ζ + r • w)) ^ 4 ≤ (2 + p ζ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          have q2 : Real.exp (1 / 2 * S (ζ + r • w)) ≤ Real.exp (S ζ + n) := Real.exp_le_exp.2 (by linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_left q1 (by positivity)) q2 (Real.exp_pos _).le (by positivity)
      _ = g * (A₀ * (2 + p ζ) ^ 4 * Real.exp (S ζ + n)) := by ring
      _ ≤ g * (A₁ * Real.exp ((C₂ + 1) * KK)) := by gcongr
      _ = _ := by ring
  constructor
  · have a := W 0 (by simp) 0 (by simp)
    rw [zero_smul, add_zero] at a
    have b := (norm_enorm_le_T _ _ ζ).trans a
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
    refine b.trans ?_
    gcongr; linarith
  · intro w hw s hs
    have := crB_dd (norm_Phi l (R : ℝ≥0) q.P) (G := fun φ => Z φ - 1) (sZ.sub contDiff_const) hw ζ (M := g * A₁ * Real.exp ((C₂ + 1) * KK)) (mul_pos (mul_pos hg A₁0) (Real.exp_pos _)).le (W w hw) hs
    have e : Z (ζ + s • w) + Z (ζ + (-s) • w) - 2 * Z ζ = (Z (ζ + s • w) - 1) + (Z (ζ + (-s) • w) - 1) - 2 * (Z ζ - 1) := by ring
    rw [e]
    exact this.trans (le_of_eq (by ring))
end Rg
