import FixedCoupling.RgFlP4
import FixedCoupling.RgFlP5
/-! # Package PROD, part 12: the weights of the norm; the background in the symmetric class -/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L] {l₀ : ℝ≥0}

theorem flP_ml (l₀ : ℝ≥0) (L j : ℕ) : ((mom_l l₀ L j : ℝ≥0) : ℝ) = l₀ / (L : ℝ) ^ j := by simp [mom_l]
theorem flP_w4 : st_w L j (mom_l l₀ L j) four = 4 * (l₀ : ℝ) ^ 4 := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [st_w, st_fac, sY_deg, sY_dif, flP_ml, pow_zero, div_one, pow_mul']; field_simp
theorem flP_w2 : st_w L j (mom_l l₀ L j) two = 2 * (l₀ : ℝ) ^ 2 * ((L : ℝ) ^ 2) ^ j := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [st_w, st_fac, sY_deg, sY_dif, flP_ml, pow_zero, div_one]
  rw [show ((L:ℝ) ^ 2) ^ j = ((L:ℝ) ^ j) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm], show (L:ℝ) ^ (4 * j) = ((L:ℝ) ^ j) ^ 4 by rw [← pow_mul, mul_comm]]
  field_simp
theorem flP_w_up {S : sY_Idx 4} (h1 : S ≠ one) (h2 : S ≠ two) :
    st_w L (j + 1) (mom_l l₀ L (j + 1)) S ≤ L * st_w L j (mom_l l₀ L j) S := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have w0 := stD_w_nonneg L j (NNReal.coe_nonneg (mom_l l₀ L j)) S
  have key : ∀ m : ℕ, st_w L (j + 1) (mom_l l₀ L (j + 1)) S = (L:ℝ) ^ 4 / ((L:ℝ) ^ sY_deg S * (L:ℝ) ^ sY_dif S) * st_w L j (mom_l l₀ L j) S := fun _ => by
    simp only [st_w, flP_ml, div_pow, pow_succ (L:ℝ) j, mul_pow, show 4 * (j + 1) = 4 * j + 4 by ring, pow_add]
    field_simp
  rw [key 0]
  refine mul_le_mul_of_nonneg_right ?_ w0
  rw [← pow_add, div_le_iff₀ (by positivity), ← pow_succ']
  refine pow_le_pow_right₀ hL ?_
  cases S <;> simp_all [sY_deg, sY_dif]

/-- `v` without the coefficient of `φ²`. -/
def flP_rest (v : st_Pot L N) : st_Pot L N := fun x S => if S = two then 0 else v x S
theorem flP_split {v : st_Pot L N} (hv : ∀ x, v x = v 0) : v = v 0 two • (crS_V 0 1 0 0 : st_Pot L N) + flP_rest v := by
  funext x S
  rw [hv x]
  simp only [Pi.add_apply, Pi.smul_apply, flP_rest, hv x, smul_eq_mul]
  cases S <;> simp [crS_V]
theorem flP_nT : st_nV j (mom_l l₀ L j) (crS_V 0 1 0 0 : st_Pot L N) ≤ 2 * (l₀ : ℝ) ^ 2 * ((L : ℝ) ^ 2) ^ j := by
  refine stD_nV_le (NNReal.coe_nonneg _) (by positivity) fun x S => ?_
  by_cases h : S = two
  · subst h; rw [flP_w2]; simp [crS_V]
  · have : (crS_V 0 1 0 0 : st_Pot L N) x S = 0 := by cases S <;> simp_all [crS_V]
    rw [this, norm_zero, mul_zero]; positivity
theorem flP_nv {v : st_Pot L N} (hv : ∀ x, v x = v 0) (hl : 1 ≤ (l₀ : ℝ)) :
    st_nV j (mom_l l₀ L j) v ≤ 2 * (l₀ : ℝ) ^ 2 * (((L : ℝ) ^ 2) ^ j * ‖v 0 two‖ + st_nV j (mom_l l₀ L j) (flP_rest v)) := by
  have h := congrArg (st_nV j (mom_l l₀ L j)) (flP_split hv)
  have n0 := stD_nV_nonneg j (mom_l l₀ L j) (flP_rest v)
  have l2 : 1 ≤ (l₀ : ℝ) ^ 2 := one_le_pow₀ hl
  rw [h]
  refine (stD_nV_add _ _ _ _).trans ?_
  rw [stD_nV_smul]
  have := mul_le_mul_of_nonneg_left (flP_nT (L := L) (N := N) (j := j) (l₀ := l₀)) (norm_nonneg (v 0 two))
  nlinarith

/-- A background of the step lies in the symmetric class. -/
theorem flP_bgV {q : st_Prm} {g Cp r : ℝ} {w Γ : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j} {γ : ℂ} (hj : j ≤ N)
    (hb : st_Bg q g Cp r w Γ V K γ) : ∃ b : ℝ, V = crS_V (V 0 four).re (V 0 two).re b 0 := by
  have re : ∀ S, V 0 S = ((V 0 S).re : ℂ) := fun S => Complex.ext (by simp) (by simpa using hb.dom.real 0 S)
  have gU : ∀ T, st_pres L N j T → ∀ S, V 0 (T.lab S) = T.sg S * V 0 S := fun T hT S => by
    have := hb.symV T hT 0 S; rwa [hb.const _ 0] at this
  have hrf : ∀ μ, st_pres L N j (stF_rf ((L : ℤ) ^ j) μ) := fun μ => stF_good hj fun i => by
    by_cases h : i = μ
    · exact Or.inr ⟨by simp [stF_rf, h], 1, by simp [stF_rf, h]⟩
    · exact Or.inl ⟨by simp [stF_rf, h], 0, by simp [stF_rf, h]⟩
  have hsw : ∀ μ, st_pres L N j (stF_sw μ) := fun μ => stF_good hj fun i => Or.inl ⟨rfl, 0, by simp [stF_sw]⟩
  have neg : ∀ {z : ℂ}, z = ((-1 : ℝ) : ℂ) * z → z = 0 := fun {z} h => by
    push_cast at h; linear_combination (1 / 2 : ℂ) * h
  refine ⟨(V 0 (dd ⟨(0, 0), le_rfl⟩)).re, ?_⟩
  funext x S
  rw [hb.const x 0]
  cases S with
  | one => simp only [crS_V]; exact hb.dom.u 0
  | two => exact re _
  | four => exact re _
  | gg p => simp only [crS_V]; exact hb.no_gv 0 p
  | d1 μ =>
    simp only [crS_V]
    refine neg ?_
    have := gU _ (hrf μ) (d1 μ)
    rw [stF_lab_id rfl] at this
    rwa [show (stF_rf ((L : ℤ) ^ j) μ).sg (d1 μ) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf]] at this
  | dd p =>
    simp only [crS_V]
    split_ifs with hp
    · have hl : sY_sP ((stF_sw p.1.1).σ 0) ((stF_sw p.1.1).σ 0) = p := by
        simp only [stF_sw, Equiv.swap_apply_left]
        conv_lhs => rw [show sY_sP p.1.1 p.1.1 = sY_sP p.1.1 p.1.2 by rw [← hp]]
        exact sY_sP_self p
      have := gU _ (hsw p.1.1) (dd ⟨(0, 0), le_rfl⟩)
      simp only [sY_Sym.lab, hl] at this
      rw [this, ← re]; simp [sY_Sym.sg, sY_Sym.s, stF_sw]
    · refine neg ?_
      have := gU _ (hrf p.1.1) (dd p)
      rw [stF_lab_id rfl] at this
      rwa [show (stF_rf ((L : ℤ) ^ j) p.1.1).sg (dd p) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf, Ne.symm hp]] at this
end Rg
