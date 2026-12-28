import FixedCoupling.RgSmcC10
import FixedCoupling.RgSmcC8
/-!
# Prop. A, part C12: Theorem (J1) paired with `X^{2m+1}`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

noncomputable def smc_c3 (r : ℕ) (K0 : ℝ) : ℝ := 256 * (K0 * (2 * ((r : ℝ) + 1) + 1) ^ 4) ^ 2 * K0 + K0
noncomputable def smc_cJ (k P : ℕ) (K0 : ℝ) (m : ℕ) : ℝ := (∑ i : Fin 33, (Fintype.card (Fin (2 * i + 1) → sh_Di P) : ℝ)) * (smc_c3 (k + (P + 6)) K0 ^ 33 * smc_c9 (2 * m + 1))
/-- The letter `S^n ∇^w χ(z)`. -/
noncomputable def smc_eL (F : sm_Fam) (a : ℝ) (b : sh_Di F.q.P) (z x : F.Site a) : ℝ := (smb_s F a : ℝ) ^ (b.1 : ℕ) * smb_dw b.2 z x

lemma smc_eL_Le (Y : smc_Yy F K0 k Pl a t) (b : sh_Di F.q.P) : smc_Le F a K0 (k + (F.q.P + 6)) (smc_eL F a b) :=
  smc_Le_dw (by linarith [Y.K1]) Y.A.K Y.hD (P := F.q.P + 6) (fun n hn n' hn' w w' x y => Y.kd n hn n' hn' w w' x y) (by have := b.1.2; omega) b.2

theorem smc_J1a (Y : smc_Yy F K0 k Pl a t) {C M g' p : ℝ} {c' : ℕ} {ω : F.Site a → ℝ} {Q R : (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ} {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ}
    (T : sh_J (F.par a) (F.m a) C c' M g' p ω Q R ωQ Ker) {U H W : F.Site a → ℝ} (hU : sh_SmDir (F.par a) (F.m a) U H) (H0 : ∀ x, 0 ≤ H x)
    (hW : ∀ x z, ωQ x * H x ≤ W z * Real.exp (cov_len (z - x) / (100 * smb_s F a))) (W0 : ∀ z, 0 ≤ W z) {A1 B1 : ℝ} (hA : ∑ x, ωQ x * H x ≤ A1) (hB : ∀ b : sh_Di F.q.P, ∑ z, W z * F.GGk a t (smc_eL F a b z) (smb_hX F a) ≤ B1)
    {T' : Set (F.Fld a)} (hT : MeasurableSet T') {Θ : F.Fld a → ℝ} (cΘ : Continuous Θ) (sΘ : HasCompactSupport Θ) (Θ0 : ∀ χ, 0 ≤ Θ χ) (Θ1 : ∀ χ, Θ χ ≤ 1) (ΘT : ∀ χ ∉ T', Θ χ = 1) (m : ℕ) :
    |∫ χ, fderiv ℝ Q χ U * (smc_X F a χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| ≤
      smc_cJ k F.q.P K0 m * (smc_β F K0 a t ^ (2 * m) * (65 * (C * B1)) + √(smc_c3 (k + (F.q.P + 6)) K0) / smb_s F a * smc_β F K0 a t ^ (2 * m + 1) * √((F.law a t).real T') * A1) := by
  have Wm := Y.mm
  have pr := Y.A.pr
  have s1 := Y.s1; have K1 := Y.K1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  set β := smc_β F K0 a t with hβ
  have b1 : 1 ≤ β := Y.β1
  set r := k + (F.q.P + 6) with hr
  set c3 := smc_c3 r K0 with hc3
  have c31 : 1 ≤ c3 := by rw [hc3]; unfold smc_c3; have : 0 ≤ 256 * (K0 * (2 * ((r : ℝ) + 1) + 1) ^ 4) ^ 2 * K0 := by positivity
                          linarith
  set α := √c3 / smb_s F a with hα
  have q3 : 0 < √c3 := Real.sqrt_pos.2 (by linarith)
  have α0 : 0 < α := by positivity
  set cD := smc_c9 (2 * m + 1) with hcD
  have cD1 : 1 ≤ cD := smc_c9_1 _
  set q := √((F.law a t).real T') with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have r0 := Wm.r0
  set κ : sh_Di F.q.P → F.Site a → ℝ := fun b z => F.GGk a t (smc_eL F a b z) (smb_hX F a) with hκ
  have κ0 : ∀ b z, 0 ≤ κ b z := fun b z => smb_GGk_nn Y.B r0 _ _
  have ω0 := T.ω0
  have wx0 : ∀ x, 0 ≤ ωQ x * H x := fun x => mul_nonneg (ω0 x) (H0 x)
  have A10 : 0 ≤ A1 := (sum_nonneg fun x _ => wx0 x).trans hA
  set f : F.Fld a → ℝ := fun χ => smc_X F a χ ^ (2 * m + 1) * Θ χ with hf
  have cf : Continuous f := (smc_X_Po.pow _).1.mul cΘ
  have h := T.J1 U H hU (F.Fld a) (F.law a t) id f measurable_id cf.measurable fun n => by
    refine ((smb_pg.pow (smb_pg.lin (F := F) (a := a) (smb_hX F a)) (2 * m + 1)).int Y.A |>.norm |>.const_mul 1 |> fun _ => ?_)
    have e1 : Integrable (fun χ : F.Fld a => |(1 + ‖χ‖) ^ n * smc_X F a χ ^ (2 * m + 1)|) (F.law a t) := by
      have : smc_Po (V := F.Site a) fun χ => (1 + ‖χ‖) ^ n := ⟨by fun_prop, 1, n, zero_le_one, fun χ => by rw [abs_of_nonneg (by positivity), one_mul]⟩
      exact ((this.mul (smc_X_Po.pow (2 * m + 1))).abs).int Y.A
    refine e1.mono' ((by fun_prop : Continuous fun χ : F.Fld a => ‖χ‖ ^ n).mul cf.abs).aestronglyMeasurable (ae_of_all _ fun χ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul ((1 + ‖χ‖) ^ n)]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _)
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (by simp) n
    · rw [hf, abs_mul, abs_of_nonneg (Θ0 χ)]; exact mul_le_of_le_one_right (abs_nonneg _) (Θ1 χ)
  simp only [es, id] at h
  refine h.trans ?_
  -- one kernel
  have one : ∀ (i : Fin 33) (b : Fin (2 * i + 1) → sh_Di F.q.P) (y : Fin (2 * i + 1) → F.Site a), (smb_s F a : ℝ) ^ (2 * (i : ℕ)) * |∫ χ, (∏ j, (smb_s F a : ℝ) ^ ((b j).1 : ℕ) * norm_diffs (b j).2 χ (y j)) * f χ ∂F.law a t| ≤
      c3 ^ 33 * cD * (β ^ (2 * m) * ∑ j, κ (b j) (y j) + α * β ^ (2 * m + 1) * q) := fun i b y => by
    have e : ∀ χ : F.Fld a, ∏ j, (smb_s F a : ℝ) ^ ((b j).1 : ℕ) * norm_diffs (b j).2 χ (y j) = ∏ j, ∑ x, smc_eL F a (b j) (y j) x * χ x := fun χ => prod_congr rfl fun j _ => by
      rw [smb_dw_eq, mul_sum]; exact sum_congr rfl fun x _ => by unfold smc_eL; ring
    simp only [e]
    have h1 := smc_letters Wm (n := 2 * i + 1) (D := 2 * m + 1) (by have := i.2; omega) (odd_two_mul_add_one _) (odd_two_mul_add_one _) (e := fun j => smc_eL F a (b j) (y j)) (κ := ∑ j, κ (b j) (y j)) α0
      (fun j => by rw [hα, div_pow, Real.sq_sqrt (by linarith)]; exact Y.le_sz (by linarith) (smc_eL_Le Y (b j)) (y j)) (sum_nonneg fun j _ => κ0 _ _) (fun j => single_le_sum (f := fun j => κ (b j) (y j)) (fun j _ => κ0 _ _) (mem_univ j))
      hT cΘ Θ0 Θ1 ΘT
    set K := ∑ j, κ (b j) (y j)
    have K0' : 0 ≤ K := sum_nonneg fun j _ => κ0 _ _
    calc _ ≤ (smb_s F a : ℝ) ^ (2 * (i : ℕ)) * (α ^ (2 * (i : ℕ) + 1) * β ^ (2 * m + 1) * (cD * ((α * β)⁻¹ * K + q))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c3 ^ (i : ℕ) * (cD * (β ^ (2 * m) * K + α * β ^ (2 * m + 1) * q)) := by
          have e2 : c3 ^ (i : ℕ) = (smb_s F a : ℝ) ^ (2 * (i : ℕ)) * α ^ (2 * (i : ℕ)) := by rw [← mul_pow, hα, mul_div_cancel₀ _ s0.ne', pow_mul, Real.sq_sqrt (by linarith)]
          rw [e2, pow_succ α, pow_succ β]; field_simp
      _ ≤ c3 ^ 33 * (cD * (β ^ (2 * m) * K + α * β ^ (2 * m + 1) * q)) := by gcongr; exact i.2.le
      _ = _ := by ring
  have C0 : 0 ≤ C := by
    have h2 := T.k2 0 0 (0 : F.Site a)
    exact (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs; exacts [T.k0 _ _ _, le_rfl]).trans h2
  have per : ∀ (i : Fin 33) (b : Fin (2 * i + 1) → sh_Di F.q.P), (smb_s F a : ℝ) ^ (2 * (i : ℕ)) * ∑ x, ωQ x * H x * ∑ y, Ker i x y * |∫ χ, (∏ j, (smb_s F a : ℝ) ^ ((b j).1 : ℕ) * norm_diffs (b j).2 χ (y j)) * f χ ∂F.law a t| ≤
      c3 ^ 33 * cD * (β ^ (2 * m) * (65 * (C * B1)) + α * β ^ (2 * m + 1) * q * A1) := fun i b => by
    have B10 : 0 ≤ C * B1 := mul_nonneg C0 ((sum_nonneg fun z _ => mul_nonneg (W0 z) (κ0 (b 0) z)).trans (hB (b 0)))
    have s2 : ∀ j, ∑ x, ωQ x * H x * ∑ y, Ker i x y * κ (b j) (y j) ≤ C * B1 := fun j => by
      have e1 : ∀ x, ∑ y, Ker i x y * κ (b j) (y j) = ∑ z, κ (b j) z * ∑ y, (if y j = z then Ker i x y else 0) := fun x => by
        simp only [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]; ring
      calc _ = ∑ z, κ (b j) z * ∑ x, ∑ y, ωQ x * H x * (if y j = z then Ker i x y else 0) := by
            simp only [e1, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        _ ≤ ∑ z, κ (b j) z * (W z * C) := by
            refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (κ0 _ _)
            refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => (?_ : _ ≤ W z * (if y j = z then Ker i x y * Real.exp (cov_len (z - x) / (100 * sh_S (F.par a) (F.m a))) else 0))) ?_
            · split_ifs with hy
              · rw [es]
                calc _ ≤ W z * Real.exp (cov_len (z - x) / (100 * smb_s F a)) * Ker i x y := mul_le_mul_of_nonneg_right (hW x z) (T.k0 _ _ _)
                  _ = _ := by ring
              · simp
            · simp only [← mul_sum]; exact mul_le_mul_of_nonneg_left (T.k4 i j z) (W0 z)
        _ = C * ∑ z, W z * κ (b j) z := by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hB (b j)) C0
    calc _ = ∑ x, ωQ x * H x * ∑ y, Ker i x y * ((smb_s F a : ℝ) ^ (2 * (i : ℕ)) * |∫ χ, (∏ j, (smb_s F a : ℝ) ^ ((b j).1 : ℕ) * norm_diffs (b j).2 χ (y j)) * f χ ∂F.law a t|) := by
          simp only [mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x, ωQ x * H x * ∑ y, Ker i x y * (c3 ^ 33 * cD * (β ^ (2 * m) * ∑ j, κ (b j) (y j) + α * β ^ (2 * m + 1) * q)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (one i b y) (T.k0 _ _ _)) (wx0 x)
      _ = c3 ^ 33 * cD * (β ^ (2 * m) * ∑ j, ∑ x, ωQ x * H x * ∑ y, Ker i x y * κ (b j) (y j) + α * β ^ (2 * m + 1) * q * ∑ x, ωQ x * H x * ∑ y, Ker i x y) := by
          have e1 : ∑ j, ∑ x, ωQ x * H x * ∑ y, Ker i x y * κ (b j) (y j) = ∑ x, ωQ x * H x * ∑ y, Ker i x y * ∑ j, κ (b j) (y j) := by
            rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
            rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun y _ => by rw [mul_sum]
          rw [e1]; simp only [mul_sum _ _ (β ^ (2 * m)), mul_sum _ _ (α * β ^ (2 * m + 1) * q), ← sum_add_distrib, mul_sum _ _ (c3 ^ 33 * cD)]
          refine sum_congr rfl fun x _ => ?_
          simp only [mul_add, sum_add_distrib, mul_sum]
          congr 1
          · exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring
          · exact sum_congr rfl fun y _ => by ring
      _ ≤ _ := by
          have h1 : ∑ j : Fin (2 * i + 1), ∑ x, ωQ x * H x * ∑ y, Ker i x y * κ (b j) (y j) ≤ 65 * (C * B1) := by
            refine (sum_le_card_nsmul _ _ _ fun j _ => s2 j).trans ?_
            rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ B10
            have : 2 * (i : ℕ) + 1 ≤ 65 := by have := i.2; omega
            exact_mod_cast this
          have h2 : ∑ x, ωQ x * H x * ∑ y, Ker i x y ≤ A1 := (sum_le_sum fun x _ => mul_le_of_le_one_right (wx0 x) (T.k1 i x)).trans hA
          gcongr
  refine (sum_le_sum fun i _ => sum_le_sum fun b _ => per i b).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  unfold smc_cJ
  rw [← sum_mul]; ring
end Rg
