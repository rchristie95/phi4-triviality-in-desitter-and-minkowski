import FixedCoupling.RgLsA39
import FixedCoupling.RgLsA7
/-!
Package S4b (first half), part 40: moments of `A_□` (M1), `∑ W_b` (M2), and the bound of `d_□` (M3), from Lemma 4 and the moments of `ξ_b`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
/-- The block as a box. -/
lemma lsA_bl_box {L N j : ℕ} [NeZero L] (b : st_Blk L N j) : st_bl b = ln_box (st_cor b) (L ^ j) := by
  ext x
  rw [st_bl, sob_mem_bl, ln_box, mem_image, sob_cube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨fun i => (n i - st_co b i).toNat, ln_mem_cube.2 fun i => ?_, ?_⟩
    · have := hn i; omega
    · funext i
      have := hn i
      have e : ((((n i - st_co b i).toNat : ℕ) : ℤ)) = n i - st_co b i := Int.toNat_of_nonneg (by omega)
      have e2 : (((n i - st_co b i).toNat : ℕ) : ZMod (L ^ N)) = ((n i - st_co b i : ℤ) : ZMod (L ^ N)) := by rw [← e]; push_cast; rfl
      simp only [ln_pt, st_cor, mom_pr_apply, sob_pi, Pi.add_apply]
      rw [e2]; push_cast; ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => st_co b i + y i, fun i => ?_, ?_⟩
    · have h : ((y i : ℕ) : ℤ) < ((L ^ j : ℕ) : ℤ) := by exact_mod_cast ln_mem_cube.1 hy i
      constructor <;> dsimp only <;> omega
    · funext i; simp [ln_pt, st_cor, mom_pr_apply, sob_pi]

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J}
lemma lsA_mon_int (s : sY_Idx 4) (x : E.Site) (χ : E.Fld) (Γ : st_Cov E.L E.N) : Integrable (fun w => st_mon s (χ + w) x) (mom_ga Γ) := by
  classical
  have h := (mom_pol_int (S := Γ) (stA_Vx_pol (fun _ S => if S = s then (1:ℂ) else 0 : E.Pot) x) χ 1).re
  refine h.congr (ae_of_all _ fun w => ?_)
  simp [st_Vx]

/-- `A_□` is minus the function of Lemma 4. -/
lemma lsA_Af_AV (hR : ∀ x S, (V x S).im = 0) (a : E.Blk (E.J + m)) (χ ζ : E.Fld) :
    lsA_Af E m V a χ ζ = ((-ln_AV (sh_Γ E m) (st_cor a) (E.L ^ (E.J + m)) (fun x S => (V x S).re) ζ χ : ℝ) : ℂ) := by
  have e0 : ∀ x S, V x S = ((V x S).re : ℂ) := fun x S => Complex.ext rfl (by simp [hR x S])
  have e1 : ∀ φ, st_VX V (st_bl a) φ = ((∑ x ∈ st_bl a, ∑ S, (V x S).re * st_mon S φ x : ℝ) : ℂ) := fun φ => by
    simp only [st_VX, Finset.sum_apply, st_Vx]; push_cast
    exact sum_congr rfl fun x _ => sum_congr rfl fun S _ => by rw [← e0]
  have i1 := fun x S => (lsA_mon_int S x χ (sh_Γ E m)).const_mul (V x S).re
  rw [lsA_Af, lsA_ga_E _ _ (stA_VX_pol V (st_bl a)).1.continuous]
  simp only [e1]
  rw [integral_complex_ofReal, ← Complex.ofReal_sub, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun S _ => i1 x S, ln_AV, ← lsA_bl_box, ← sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun S _ => i1 x S, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_const_mul]; ring

/-- (M1) from a bound of the form of Lemma 4. -/
theorem lsA_TA_N (hR : ∀ x S, (V x S).im = 0) (a : E.Blk (E.J + m)) {p : Seminorm ℝ E.Fld} {q ε : ℝ} (hq : 1 ≤ q)
    (H : ln_OK (sh_Γ E m) p q (ln_AV (sh_Γ E m) (st_cor a) (E.L ^ (E.J + m)) fun x S => (V x S).re) ε) {χ : E.Fld} (hχ : p χ ≤ 1) :
    lsA_N (mom_ga (sh_Γ E m)) q (lsA_TA E m V p χ a) ≤ ENNReal.ofReal (16 * ε) := by
  obtain ⟨ε0, sm, X, hX, X0, hb, hN⟩ := H
  have h1 : ∀ ζ, lsA_TA E m V p χ a ζ ≤ ENNReal.ofReal 16 * ENNReal.ofReal (X ζ) := fun ζ => by
    have e : (fun χ => lsA_Af E m V a χ ζ) = fun χ => (-Complex.ofRealCLM) (ln_AV (sh_Γ E m) (st_cor a) (E.L ^ (E.J + m)) (fun x S => (V x S).re) ζ χ) := by
      funext χ; rw [lsA_Af_AV hR]; simp
    rw [lsA_TA, e]
    refine (con_T_clm p (-Complex.ofRealCLM) (fun a => by simp) (sm ζ) χ).trans ((hb ζ χ).trans ?_)
    rw [mul_comm]
    refine mul_le_mul_left ?_ _
    have h2 : (1 + ENNReal.ofReal (p χ)) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (apply_nonneg _ _)]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (pow_le_pow_left' h2 4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
  refine (lsA_N_mono (by linarith) h1).trans ?_
  rw [lsA_N_const_mul (by linarith) ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) hN) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using by linarith) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
  unfold lsA_N
  congr 2; funext ζ; rw [Real.enorm_eq_ofReal (X0 ζ)]
  exact hX.aestronglyMeasurable

/-- The coefficients. -/
lemma lsA_Cof {B Cp g : ℝ} (hg : 0 < g) (hV : st_DB E.J g B Cp V) (hCp : 0 ≤ Cp) (hB : 0 ≤ B) : ln_Cof (fun x S => (V x S).re) ((1 + B * Cp + Cp) * g) ((E.L : ℝ) ^ E.J) := by
  have L0 : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have e2 : (E.L : ℝ) ^ (2 * E.J) = ((E.L : ℝ) ^ E.J) ^ 2 := by rw [← pow_mul]; ring_nf
  have c1 : 0 ≤ B * Cp * g := by positivity
  have c2 : 0 ≤ Cp * g := by positivity
  constructor
  · intro x
    have h1 := hV.g_lo x; have h2 := hV.g_hi x
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h1 h2
    rw [abs_of_nonneg (by linarith)]; nlinarith
  · intro x S h1 h4
    refine (Complex.abs_re_le_norm _).trans ?_
    by_cases h : S = two
    · subst h
      have := hV.ν x
      rw [norm_mul, e2] at this
      have h3 : ‖(2:ℂ)‖ = 2 := by simp
      rw [h3] at this
      have h5 := norm_nonneg (V x two)
      simp only [sY_dif, pow_zero, one_mul]
      calc ‖V x two‖ ≤ B * Cp * g / ((E.L : ℝ) ^ E.J) ^ 2 := by linarith
        _ = (B * Cp * g) * (((E.L : ℝ) ^ E.J) ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ _ := by gcongr; nlinarith
    · refine (hV.grad x S h1 h h4).trans ?_
      rw [zpow_natCast, e2, div_eq_mul_inv, mul_assoc]
      gcongr; nlinarith

/-- `‖V‖_ℓ`. -/
lemma lsA_nV {B Cp g : ℝ} (hg : 0 < g) (hl : 1 ≤ E.q.l₀) (hV : st_DB E.J g B Cp V) (hCp : 0 ≤ Cp) (hB : 0 ≤ B) :
    st_nV E.J (E.ℓ E.J) V ≤ 4 * (E.q.l₀ : ℝ) ^ 4 * (1 + B * Cp + Cp) * g := by
  have L0 : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have hl' : (1:ℝ) ≤ E.q.l₀ := by exact_mod_cast hl
  have hC := lsA_Cof hg hV hCp hB
  have R0 : 0 < (E.L:ℝ) ^ E.J := by positivity
  have el : (E.ℓ E.J : ℝ) = E.q.l₀ / (E.L:ℝ) ^ E.J := by unfold fl_Par.ℓ mom_l; push_cast; rfl
  have e4 : (E.L:ℝ) ^ (4 * E.J) = ((E.L:ℝ) ^ E.J) ^ 4 := by rw [← pow_mul]; ring_nf
  have a1 : 0 ≤ (1 + B * Cp + Cp) * g := by positivity
  have nr : ∀ x S, ‖V x S‖ = |(V x S).re| := fun x S => by
    rw [show V x S = ((V x S).re : ℂ) from Complex.ext rfl (by simp [hV.real x S]), Complex.norm_real]; rfl
  have l24 : (E.q.l₀ : ℝ) ^ 2 ≤ E.q.l₀ ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  refine stD_nV_le (NNReal.coe_nonneg (E.ℓ E.J)) (by positivity) fun x S => ?_
  rw [nr]
  set R := (E.L:ℝ) ^ E.J with hR
  by_cases h1 : S = one
  · subst h1; rw [hV.u x]; simp; positivity
  by_cases h4 : S = four
  · subst h4
    refine (mul_le_mul_of_nonneg_left (hC.c4 x) (by have f4 : st_fac four = 4 := rfl
                                                    unfold st_w; rw [f4]; positivity)).trans (le_of_eq ?_)
    unfold st_w; rw [e4, el]; simp only [st_fac, sY_deg, sY_dif]; field_simp
  · have e : st_w E.L E.J (E.ℓ E.J) S = R ^ 2 * (st_fac S * E.q.l₀ ^ 2) / R ^ sY_dif S := by
      unfold st_w; rw [e4, el, ← hR]
      cases S <;> first | exact absurd rfl h1 | exact absurd rfl h4 | (simp only [sY_deg]; field_simp)
    have f0 : 0 ≤ st_fac S := by cases S <;> simp [st_fac]
    have f2 : st_fac S ≤ 4 := by cases S <;> norm_num [st_fac]
    refine (mul_le_mul_of_nonneg_left (hC.c2 x S h1 h4) (by rw [e]; positivity)).trans ?_
    rw [e]
    calc _ = st_fac S * E.q.l₀ ^ 2 * ((1 + B * Cp + Cp) * g) := by field_simp
      _ ≤ 4 * E.q.l₀ ^ 4 * ((1 + B * Cp + Cp) * g) := by gcongr
      _ = _ := by ring
end Rg
