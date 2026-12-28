import FixedCoupling.RgLnC1
import FixedCoupling.RgFlDef
import FixedCoupling.RgMom14
/-!
Package S4b (first half), part 5: the wide noise `Γ` between the cuts `σL^J/2` and `σL^{J+m}/2`.
* `lsA_cov`: `sh_Γ`-type sums of pieces are ONE piece `ln_cov`; `lsA_psd`;
* `lsA_Dmom`: `E exp(τ ∑_{b ∈ X} D_b²) ≤ e^{|X|}` for the blocks of scale `J`, for `L ≥ Ls(τ₀)`. The proof of `mom_lemma7a` with the entries of `ln_cov_dec`,
  which need the lower cut `≥ 1/2` only (`mom_lemma7a` itself needs `≥ 1`, which fails for `J = 1`). The loss `(2L)^{2P+10}` is paid by `ℓ₀² ≥ L^{4P+18}`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg

/-- The covariance between two cuts. -/
noncomputable def lsA_Gam (Nc L N J m : ℕ) (σ aD a : ℝ) : st_Cov L N :=
  ln_cov (st_cuth Nc) (cov_f0 Nc) (L ^ N) aD a (cov_Tj L σ J) (cov_Tj L σ (J + m))

section
variable {L N J m : ℕ} [NeZero L]
lemma lsA_Tj_le {σ : ℝ} (hσ : 0 ≤ σ) (J m : ℕ) : cov_Tj L σ J ≤ cov_Tj L σ (J + m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (st_Tj_mono hσ _).2

theorem lsA_cov {Nc : ℕ} (hN : 2 ≤ Nc) {σ : ℝ} (hσ : 0 ≤ σ) (aD a : ℝ) :
    ∑ i ∈ Ico J (J + m), st_Gam Nc L N i σ aD a (cov_Tj L σ (i + 1)) = lsA_Gam Nc L N J m σ aD a := by
  have h1 : st_wj Nc L N (J + m) σ aD a = st_wj Nc L N J σ aD a + ∑ i ∈ Ico J (J + m), st_Gam Nc L N i σ aD a (cov_Tj L σ (i + 1)) := by
    unfold st_wj; rw [sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]
  rw [st_wj_eq hN L N _ hσ, st_wj_eq hN L N _ hσ] at h1
  funext x y
  have h2 := congrFun (congrFun h1 x) y
  have h3 := st_Gam_add (cov_cut_f0 hN) (cov_unit (L ^ N)) aD a le_rfl (st_Tj_mono (L := L) hσ J).1 (lsA_Tj_le hσ J m) (y - x)
  have h4 := h3.symm.trans h2
  exact (add_left_cancel h4).symm

theorem lsA_psd {Nc : ℕ} (hN : 2 ≤ Nc) {P : ℕ} {σ aD a : ℝ} (hsc : ∀ j < J + m, mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1) :
    (∑ i ∈ Ico J (J + m), st_Gam Nc L N i σ aD a (cov_Tj L σ (i + 1))).PosSemidef :=
  Matrix.posSemidef_sum _ fun i hi => (hsc i (mem_Ico.1 hi).2).psd (cov_cut_f0 hN) hN (cov_f0_zero Nc)
end

section chart
variable {L N J : ℕ} [NeZero L]
/-- The two charts on `b^{□,1}` differ by a constant. -/
lemma lsA_chart (hL : 34 ≤ L) (hJ : J + 1 ≤ N) (b : st_Blk L N J) (l R : ℝ≥0) (P : ℕ) (φ : st_Fld L N) :
    norm_PhiA l R P (st_nb 16 b) (st_cht b) φ ≤ norm_PhiA l R P (st_nb 16 b) (mom_ch (st_cor b)) φ := by
  refine norm_inf_anti _ ?_ φ
  rintro f ⟨α, β, H⟩
  refine ⟨α - ∑ i, β i * (st_co b i : ℝ), β, fun x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 ((st_mom_box 16 b x).2 hx)
  have hR : 1 ≤ L ^ J := Nat.one_le_pow _ _ (NeZero.pos L)
  have hM : 34 * L ^ J ≤ L ^ N := by
    calc 34 * L ^ J ≤ L * L ^ J := by gcongr
      _ = L ^ (J + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (NeZero.pos L) hJ
  have : NeZero (L ^ N) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have e1 : ∀ i, mom_ch (st_cor b) (st_cor b + mom_pr (L ^ N) k) i = k i := mom_ch_eq _ _ fun i => by
    have h1 := hk i
    have h2 : |k i| < 17 * (L ^ J : ℕ) := abs_lt.2 ⟨by push_cast at *; have : (0:ℤ) < (L:ℤ) ^ J := by exact_mod_cast hR
                                                       linarith, by push_cast at *; linarith⟩
    have h3 : ((34 * L ^ J : ℕ) : ℤ) ≤ (L ^ N : ℕ) := by exact_mod_cast hM
    push_cast at *; linarith
  have e2 : ∀ i, st_cht b (st_cor b + mom_pr (L ^ N) k) i = st_co b i + k i := fun i => by
    have e : st_cor b + mom_pr (L ^ N) k = sob_pi (L ^ N) (st_co b + k) := by rw [st_cor, ← map_add]; rfl
    rw [e, st_cht, sob_ch_pi]
    · push_cast [Pi.add_apply]; rfl
    · have h1 := hk i; simp only [sob_sh, Pi.add_apply]; push_cast at *; linarith
    · have h1 := hk i; simp only [sob_sh, Pi.add_apply]
      have h3 : ((34 * L ^ J : ℕ) : ℤ) ≤ (L ^ N : ℕ) := by exact_mod_cast hM
      push_cast at *; linarith
  rw [H _ hx]; simp only [e1, e2]
  simp only [mul_add, sum_add_distrib]; ring
end chart

theorem lsA_Dmom {P Nc : ℕ} (hP : 2 ≤ P) (hNc : 2 * P + 15 ≤ 2 * Nc) (τ₀ : ℝ) : ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ →
    ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N → (∀ j < N - 1, mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1) →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ X : Finset (st_Blk L N J),
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (τ * ∑ b ∈ X, norm_PhiA (mom_l l₀ L J) ((L ^ J : ℕ) : ℝ≥0) P (st_nb 16 b) (st_cht b) (WithLp.ofLp ζ) ^ 2))
        ∂(st_P (lsA_Gam Nc L N J m σ aD a)) ≤ ENNReal.ofReal (Real.exp X.card) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := mom_affine hP
  obtain ⟨C₂, hC₂, h2⟩ := mom_noise_form P
  obtain ⟨CE, hCE, h3⟩ := ln_cov_dec (cov_cut_f0 (N := Nc) (by omega)) (cov_f0_zero Nc) (K := 2 * P + 8) (by omega)
  set A : ℝ := |τ₀| * C₁ * (C₂ * (CE * 2 ^ (2 * P + 10))) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max (4 * P + 50) ⌈4 * A⌉₊, fun L _ hL l₀ hl₀ N J m σ aD a hJ hN hsc τ hτ hτ' X => ?_⟩
  have hLP : 4 * P + 50 ≤ L := (le_max_left _ _).trans hL
  have hLA : 4 * A ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have K := hsc J (by omega)
  have hl : (0 : ℝ) < l₀ := lt_of_lt_of_le (by positivity) hl₀
  have hl' : l₀ ≠ 0 := by rintro rfl; simp at hl
  have hσ : 0 ≤ σ := K.σ0.le
  set R := L ^ J with hR
  have hR0 : 0 < R := pow_pos (NeZero.pos L) _
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hRr : (R : ℝ) = (L : ℝ) ^ J := by rw [hR]; push_cast; rfl
  have hRn : (40 + 4 * P) * R ≤ L ^ N := by
    calc _ ≤ L * L ^ J := by gcongr; omega
      _ = L ^ (J + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  set T1 := cov_Tj L σ J with hT1
  have hT1e : T1 = σ * R / 2 := by rw [hT1, cov_Tj, ite_eq_right (by omega), hRr]
  have hT1R : (R : ℝ) / (2 * L) ≤ T1 := by
    rw [hT1e, div_le_iff₀ (by positivity)]
    have := K.hσ
    rw [inv_lt_iff_one_lt_mul₀ hL0] at this
    nlinarith
  have hLR : (L : ℝ) ≤ R := by rw [hRr]; exact le_self_pow₀ hL1 (by omega)
  have hT1h : 1/2 ≤ T1 := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hT1R
  have hT2 : cov_Tj L σ (J + m) ≤ (L : ℝ) ^ (J + m) / 2 := by
    rw [cov_Tj, ite_eq_right (by omega)]
    have := K.hσ1; have : (0:ℝ) < (L:ℝ) ^ (J + m) := by positivity
    nlinarith
  have hn2 : 2 * (((2 * P + 8 : ℕ) : ℝ) + cov_Tj L σ (J + m)) < (L ^ N : ℕ) := by
    have h4 : (L : ℝ) ^ (J + m + 2) ≤ (L : ℝ) ^ N := pow_le_pow_right₀ hL1 hN
    have h5 : (1 : ℝ) ≤ (L : ℝ) ^ (J + m) := one_le_pow₀ hL1
    have h6 : (L : ℝ) ≤ (L : ℝ) ^ (J + m) := le_self_pow₀ hL1 (by omega)
    have h7 : (4 * P + 50 : ℝ) ≤ L := by exact_mod_cast hLP
    have h8 : (L : ℝ) ^ (J + m + 2) = (L : ℝ) ^ (J + m) * (L * L) := by ring
    push_cast
    have h9 : 2 < (L : ℝ) * L := by nlinarith
    have h10 := mul_lt_mul_of_pos_left h9 (by linarith : (0:ℝ) < (L : ℝ) ^ (J + m))
    linarith
  set Z := lsA_Gam Nc L N J m σ aD a with hZ
  have hpsd : Z.PosSemidef := by
    rw [hZ, ← lsA_cov (by omega) hσ]; exact lsA_psd (by omega) fun j hj => hsc j (by omega)
  -- the entries
  have hent : ∀ l l' : List (Fin 4 × Bool), 2 ≤ l.length → l.length ≤ P + 4 → 2 ≤ l'.length → l'.length ≤ P + 4 → ∀ x x',
      |mom_DD Z l l' x x'| ≤ (CE * (2 * L) ^ (2 * P + 10)) * ((max (max (R : ℝ) R) (cov_len (x - x'))) ^ (l.length + l'.length + 2))⁻¹ := by
    intro l l' a1 a2 a3 a4 x x'
    refine (h3 (L ^ N) aD a T1 _ K.hD K.ha K.ha1 hT1h l l' (by omega) hn2 x x').trans ?_
    have e : cov_len (x' - x) = cov_len (x - x') := by rw [← neg_sub, cov_len_ok.neg]
    rw [e, max_self, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCE
    set d : ℝ := ((cov_len (x - x') : ℕ) : ℝ) with hd
    have hd0 : 0 ≤ d := by positivity
    set k := l.length + l'.length + 2 with hk
    have h4 : max (R : ℝ) d / (2 * L) ≤ T1 + d := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hT1R
      refine max_le ?_ ?_ <;> nlinarith
    have hM : 0 < max (R : ℝ) d := lt_max_of_lt_left (by linarith)
    calc ((T1 + d) ^ k)⁻¹ ≤ ((max (R : ℝ) d / (2 * L)) ^ k)⁻¹ := by gcongr
      _ = (2 * (L : ℝ)) ^ k * (max (R : ℝ) d ^ k)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
      _ ≤ _ := by gcongr <;> first | linarith | omega
  set c : ℝ := τ * (C₁ * ((l₀ : ℝ) ^ 2)⁻¹) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsm : c * (C₂ * (CE * (2 * L) ^ (2 * P + 10)) * (1 ^ (2 * P + 10) * (1 * 1) ^ 4)) ≤ 1/4 := by
    have h4 : ((l₀ : ℝ) ^ 2)⁻¹ ≤ ((L : ℝ) ^ (2 * P + 10) * L)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      calc (L : ℝ) ^ (2 * P + 10) * L = (L : ℝ) ^ (2 * P + 11) := by ring
        _ ≤ (L : ℝ) ^ ((2 * P + 9) * 2) := pow_le_pow_right₀ hL1 (by omega)
        _ = ((L : ℝ) ^ (2 * P + 9)) ^ 2 := by rw [pow_mul]
        _ ≤ _ := by gcongr
    have h5 : τ ≤ |τ₀| := hτ'.trans (le_abs_self _)
    calc _ = τ * C₁ * (C₂ * (CE * 2 ^ (2 * P + 10))) * (((l₀ : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ (2 * P + 10)) := by rw [hc, mul_pow]; ring
      _ ≤ A * (((L : ℝ) ^ (2 * P + 10) * L)⁻¹ * (L : ℝ) ^ (2 * P + 10)) := by rw [hA]; gcongr
      _ = A / L := by field_simp
      _ ≤ 1/4 := by rw [div_le_iff₀ hL0]; linarith
  have hdj : ∀ i j : X, i ≠ j → Disjoint (mom_box (st_cor i.1) 0 (R : ℕ)) (mom_box (st_cor j.1) 0 (R : ℕ)) := fun i j hij => by
    have hdv : R ∣ L ^ N := pow_dvd_pow _ (by omega)
    refine mom_grid_disj hdv (st_cor_grid i.1) (st_cor_grid j.1) fun e => hij (Subtype.ext ?_)
    funext t; apply ZMod.val_injective
    have := congrArg ZMod.val (congrFun e t)
    have hv : ∀ b : st_Blk L N J, (st_cor b t).val = L ^ J * (b t).val := fun b => by
      have h : L ^ J * (b t).val < L ^ N := by
        calc L ^ J * (b t).val < L ^ J * L ^ (N - J) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos (NeZero.pos L) _)
          _ = _ := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have : st_cor b t = ((L ^ J * (b t).val : ℕ) : ZMod (L ^ N)) := by simp [st_cor, mom_pr, st_co]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt h]
    rw [hv, hv] at this; exact Nat.eq_of_mul_eq_mul_left hR0 this
  obtain ⟨i1, i2⟩ := h2 (L ^ N) X (fun b => st_cor b.1) (fun _ => R) (fun _ => hR0) (fun _ => le_trans (Nat.le_mul_of_pos_left _ (by omega)) hRn)
    hdj (fun _ => R) 1 1 le_rfl le_rfl (fun _ => hR1) (fun _ _ _ => by simp) Z hpsd _ (by positivity) hent c hc0 hsm
  have hpt : ∀ ζ : st_Fld L N, τ * ∑ b ∈ X, norm_PhiA (mom_l l₀ L J) ((L ^ J : ℕ) : ℝ≥0) P (st_nb 16 b) (st_cht b) ζ ^ 2 ≤
      c * ∑ b : X, ((R : ℝ) ^ 2)⁻¹ * mom_S2 R (P + 4) (mom_star P R (st_cor b.1)) ζ := by
    intro ζ
    rw [hc, mul_assoc, ← sum_coe_sort X]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    have b1 := pow_le_pow_left₀ (apply_nonneg _ _) (lsA_chart (by omega) (by omega) b.1 (mom_l l₀ L J) ((L ^ J : ℕ) : ℝ≥0) P ζ) 2
    refine b1.trans ((h1 (L ^ N) R (mom_l l₀ L J) hR0 (mom_l_ne hl' (NeZero.ne L) J) hRn (st_cor b.1) (st_nb 16 b.1)
      (fun x hx => by have := (st_mom_box 16 b.1 x).2 hx; push_cast at this ⊢; norm_num at this ⊢; exact this) ζ).trans (le_of_eq ?_))
    rw [mom_l]; push_cast; rw [← hRr]; field_simp
  have i2' := i2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hsm.trans (by norm_num : (1/4 : ℝ) ≤ 1)) (Nat.cast_nonneg _)))
  rw [one_mul, Fintype.card_coe] at i2'
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (Real.exp (c * ∑ b : X, ((R : ℝ) ^ 2)⁻¹ * mom_S2 R (P + 4) (mom_star P R (st_cor b.1)) (WithLp.ofLp ζ))) ∂(st_P Z) :=
        lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hpt _))
    _ = _ := (ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ => (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal i2'
end Rg
