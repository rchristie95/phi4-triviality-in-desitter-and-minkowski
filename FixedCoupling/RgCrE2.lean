import FixedCoupling.RgCrDef2
import FixedCoupling.RgStF6c
import FixedCoupling.RgStC3
/-!
# Package C6, part 2: potentials of the symmetric class in scaled coordinates
`crE_sc L j (g, z, ν) = (g, z, L^(2j) ν)`; comparison of `st_nV j` with the maximum norm of the scaled coordinates; `st_DB` and `crit_Ad` from bounds.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- Scaled coordinates. -/
noncomputable def crE_sc (L j : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, v.2.1, (L : ℝ) ^ (2 * j) * v.2.2)
/-- Back to the unscaled mass. -/
noncomputable def crE_us (L j : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, v.2.1, v.2.2 / (L : ℝ) ^ (2 * j))

section
variable {L N : ℕ} [NeZero L]
theorem crE_Lp (j : ℕ) : (0 : ℝ) < (L : ℝ) ^ j := 
  pow_pos (by exact_mod_cast NeZero.pos L) j
theorem crE_sc_us (j : ℕ) (v) : crE_sc L j (crE_us L j v) = v := by
  have := (crE_Lp (L := L) (2 * j)).ne'
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [crE_sc, crE_us]; field_simp
theorem crE_us_sc (j : ℕ) (v) : crE_us L j (crE_sc L j v) = v := by
  have := (crE_Lp (L := L) (2 * j)).ne'
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [crE_sc, crE_us]; field_simp

theorem crE_symV (T : sY_Sym 4) (v : ℝ × ℝ × ℝ) : st_SymV T (crit_V v : st_Pot L N) (crit_V v) := fun x S => by
  have hs := fun μ => T.s_sq μ
  cases S with
  | one => simp [crit_V, sY_Sym.lab, sY_Sym.sg]
  | two => simp [crit_V, sY_Sym.lab, sY_Sym.sg]
  | four => simp [crit_V, sY_Sym.lab, sY_Sym.sg]
  | d1 μ => simp [crit_V, sY_Sym.lab, sY_Sym.sg]
  | gg p => simp [crit_V, sY_Sym.lab, sY_Sym.sg]
  | dd p =>
    have e : (sY_sP (T.σ p.1.1) (T.σ p.1.2)).1.1 = (sY_sP (T.σ p.1.1) (T.σ p.1.2)).1.2 ↔ p.1.1 = p.1.2 := by
      unfold sY_sP; split_ifs <;> simp [eq_comm]
    simp only [crit_V, sY_Sym.lab, sY_Sym.sg, e]
    split_ifs with h
    · rw [h, hs]; simp
    · simp

theorem crE_dom {j : ℕ} {g Cp : ℝ} (hg : 0 ≤ g) (hC : 0 ≤ Cp) {v : ℝ × ℝ × ℝ} (h1 : g / 4 ≤ v.1) (h2 : v.1 ≤ 4 * g) (h3 : |v.2.1| ≤ Cp * g)
    (h4 : |v.2.2| ≤ Cp * g / (L : ℝ) ^ (2 * j)) : st_DB j g 1 Cp (crit_V v : st_Pot L N) where
  real x S := by
    cases S <;> simp only [crit_V, Complex.ofReal_im, Complex.zero_im]
    split_ifs <;> simp only [Complex.ofReal_im, Complex.zero_im]
  u _ := rfl
  g_lo x := by
    have : (4 * (crit_V v : st_Pot L N) x four).re = v.1 := by simp [crit_V]; ring
    rwa [this]
  g_hi x := by
    have : (4 * (crit_V v : st_Pot L N) x four).re = v.1 := by simp [crit_V]; ring
    rwa [this]
  ν x := by
    have e : 2 * (crit_V v : st_Pot L N) x two = ((v.2.2 : ℝ) : ℂ) := by simp only [crit_V]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, one_mul]; exact h4
  grad x S i1 i2 i3 := by
    have L0 := crE_Lp (L := L) j
    have p : 0 ≤ Cp * g * ((L : ℝ) ^ j) ^ (sY_dif S : ℤ) / (L : ℝ) ^ (2 * j) := by positivity
    cases S with
    | one => exact absurd rfl i1
    | two => exact absurd rfl i2
    | four => exact absurd rfl i3
    | d1 μ => simpa [crit_V] using p
    | gg q => simpa [crit_V] using p
    | dd q =>
      simp only [crit_V]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
        have : Cp * g * ((L : ℝ) ^ j) ^ (sY_dif (dd q) : ℤ) / (L : ℝ) ^ (2 * j) = Cp * g := by
          simp only [sY_dif]; rw [zpow_natCast, ← pow_mul, mul_comm j 2, mul_div_cancel_right₀ _ (crE_Lp _).ne']
        rw [this]; linarith [abs_nonneg v.2.1]
      · simpa using p

/-- Admissible backgrounds. -/
theorem crE_Ad {j : ℕ} {q : st_Prm} {g Cp r : ℝ} (hg : 0 ≤ g) (hC : 0 ≤ Cp) {v : ℝ × ℝ × ℝ} (h1 : g / 4 ≤ v.1) (h2 : v.1 ≤ 4 * g) (h3 : |v.2.1| ≤ Cp * g)
    (h4 : |v.2.2| ≤ Cp * g / (L : ℝ) ^ (2 * j)) {K : st_Act L N j} (a : st_Adm K) (s : ∀ T, st_pres L N j T → st_SymK T K K)
    (n : st_nK q 1 g K ≤ ENNReal.ofReal (r * g ^ 3)) (i : ∀ X φ, (K X φ).im = 0) (w Γ : st_Cov L N) : crit_Ad q g Cp r w Γ v K where
  left := {
    dom := crE_dom hg hC h1 h2 h3 h4
    const := fun _ _ => rfl
    no_gv := fun _ _ => rfl
    symV := fun T _ => crE_symV T v
    adm := a
    symK := s
    small := n
    gam := rfl }
  right := i

section norms
variable {l₀ : ℝ≥0} (hl : 1 ≤ l₀)
include hl
omit [NeZero L] in
theorem crE_l1 : (1 : ℝ) ≤ l₀ := by exact_mod_cast hl

theorem crE_w (j : ℕ) : st_w L j (mom_l l₀ L j) four = 4 * (l₀ : ℝ) ^ 4 ∧ st_w L j (mom_l l₀ L j) two = 2 * (l₀ : ℝ) ^ 2 * (L : ℝ) ^ (2 * j) ∧
    ∀ p, st_w L j (mom_l l₀ L j) (dd p) = (l₀ : ℝ) ^ 2 := by
  have L0 := (crE_Lp (L := L) j).ne'
  have e : ((mom_l l₀ L j : ℝ≥0) : ℝ) = l₀ / (L : ℝ) ^ j := by unfold mom_l; push_cast; rfl
  have e4 : (L : ℝ) ^ (4 * j) = ((L : ℝ) ^ j) ^ 4 := by rw [← pow_mul, mul_comm]
  have e2 : (L : ℝ) ^ (2 * j) = ((L : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  refine ⟨?_, ?_, fun p => ?_⟩ <;> simp only [st_w, st_fac, sY_deg, sY_dif, e, e4, e2] <;> field_simp

/-- The norm of a potential of the class. -/
theorem crE_nV_le (j : ℕ) (v v' : ℝ × ℝ × ℝ) :
    st_nV j (mom_l l₀ L j) (crit_V v - crit_V v' : st_Pot L N) ≤ (l₀ : ℝ) ^ 4 * ‖crE_sc L j v - crE_sc L j v'‖ := by
  have l1 := crE_l1 hl
  obtain ⟨w4, w2, wd⟩ := crE_w (L := L) hl j
  have L0 := crE_Lp (L := L) (2 * j)
  set D := crE_sc L j v - crE_sc L j v' with hD
  have n1 : |v.1 - v'.1| ≤ ‖D‖ := norm_fst_le D
  have n2 : |v.2.1 - v'.2.1| ≤ ‖D‖ := (norm_fst_le D.2).trans (norm_snd_le D)
  have n3 : (L : ℝ) ^ (2 * j) * |v.2.2 - v'.2.2| ≤ ‖D‖ := by
    have : |(L : ℝ) ^ (2 * j) * v.2.2 - (L : ℝ) ^ (2 * j) * v'.2.2| ≤ ‖D‖ := (norm_snd_le D.2).trans (norm_snd_le D)
    rwa [← mul_sub, abs_mul, abs_of_pos L0] at this
  have D0 := norm_nonneg D
  have l24 : (l₀ : ℝ) ^ 2 ≤ (l₀ : ℝ) ^ 4 := pow_le_pow_right₀ l1 (by norm_num)
  have p2 : (0 : ℝ) ≤ (l₀ : ℝ) ^ 2 := by positivity
  refine stC_nv_le (by positivity) (NNReal.coe_nonneg _) fun x S => ?_
  have z0 : ∀ S : sY_Idx 4, (crit_V v - crit_V v' : st_Pot L N) x S = 0 → st_w L j (mom_l l₀ L j) S * ‖(crit_V v - crit_V v' : st_Pot L N) x S‖ ≤ (l₀ : ℝ) ^ 4 * ‖D‖ :=
    fun S h => by rw [h, norm_zero, mul_zero]; positivity
  cases S with
  | one => exact z0 _ (by simp [crit_V])
  | d1 μ => exact z0 _ (by simp [crit_V])
  | gg p => exact z0 _ (by simp [crit_V])
  | four =>
    have e : (crit_V v - crit_V v' : st_Pot L N) x four = (((v.1 - v'.1) / 4 : ℝ) : ℂ) := by simp only [Pi.sub_apply, crit_V]; push_cast; ring
    rw [e, w4, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc _ = (l₀ : ℝ) ^ 4 * |v.1 - v'.1| := by ring
      _ ≤ _ := by gcongr
  | two =>
    have e : (crit_V v - crit_V v' : st_Pot L N) x two = (((v.2.2 - v'.2.2) / 2 : ℝ) : ℂ) := by simp only [Pi.sub_apply, crit_V]; push_cast; ring
    rw [e, w2, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    calc _ = (l₀ : ℝ) ^ 2 * ((L : ℝ) ^ (2 * j) * |v.2.2 - v'.2.2|) := by ring
      _ ≤ _ := by gcongr
  | dd p =>
    by_cases hp : p.1.1 = p.1.2
    · have e : (crit_V v - crit_V v' : st_Pot L N) x (dd p) = ((-(v.2.1 - v'.2.1) / 2 : ℝ) : ℂ) := by
        simp only [Pi.sub_apply, crit_V, hp, ite_true]; push_cast; ring
      rw [e, wd, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
      calc _ ≤ (l₀ : ℝ) ^ 2 * |v.2.1 - v'.2.1| := by gcongr; linarith [abs_nonneg (v.2.1 - v'.2.1)]
        _ ≤ _ := by gcongr
    · exact z0 _ (by simp [crit_V, hp])

/-- The coordinates at the next scale are bounded by the norm. -/
theorem crE_crd_le (j : ℕ) (W : st_Pot L N) : ‖crE_sc L (j + 1) (ct_crd W)‖ ≤ 2 * (L : ℝ) ^ 2 * st_nV j (mom_l l₀ L j) W := by
  have l1 := crE_l1 hl
  obtain ⟨w4, w2, wd⟩ := crE_w (L := L) hl j
  have L0 := crE_Lp (L := L) (2 * j)
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have L2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ L1
  have ge := stC_nv_ge (L := L) (j := j) (NNReal.coe_nonneg (mom_l l₀ L j)) W 0
  have n0 : 0 ≤ st_nV j (mom_l l₀ L j) W := stC_nv_nonneg _ _
  set n := st_nV j (mom_l l₀ L j) W
  have g4 := ge four
  have g2 := ge two
  have gd := ge (dd ⟨(0, 0), le_rfl⟩)
  rw [w4] at g4; rw [w2] at g2; rw [wd] at gd
  have l2 : (1 : ℝ) ≤ (l₀ : ℝ) ^ 2 := one_le_pow₀ l1
  have l4 : (1 : ℝ) ≤ (l₀ : ℝ) ^ 4 := one_le_pow₀ l1
  have c1 : n ≤ 2 * (L : ℝ) ^ 2 * n := by nlinarith
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · refine le_trans ?_ c1
    refine (Complex.abs_re_le_norm (4 * W 0 four)).trans ?_
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by simp]
    nlinarith [norm_nonneg (W 0 four)]
  · refine (Complex.abs_re_le_norm (-2 * W 0 (dd ⟨(0, 0), le_rfl⟩))).trans ?_
    rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by simp]
    have : ‖W 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ n := by nlinarith [norm_nonneg (W 0 (dd ⟨(0, 0), le_rfl⟩))]
    nlinarith
  · show |(L : ℝ) ^ (2 * (j + 1)) * (2 * W 0 two).re| ≤ _
    rw [abs_mul, abs_of_pos (crE_Lp _)]
    have h1 := Complex.abs_re_le_norm (2 * W 0 two)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at h1
    have h2 : (L : ℝ) ^ (2 * j) * (2 * ‖W 0 two‖) ≤ n := by
      refine le_trans ?_ g2
      have : 0 ≤ (L : ℝ) ^ (2 * j) * (2 * ‖W 0 two‖) := by positivity
      nlinarith
    calc _ ≤ (L : ℝ) ^ (2 * (j + 1)) * (2 * ‖W 0 two‖) := by gcongr
      _ = (L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * j) * (2 * ‖W 0 two‖)) := by rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add]; ring
      _ ≤ (L : ℝ) ^ 2 * n := by gcongr
      _ ≤ _ := by nlinarith
end norms

theorem crE_crd_sub (j : ℕ) (W W' : st_Pot L N) : crE_sc L j (ct_crd (W - W')) = crE_sc L j (ct_crd W) - crE_sc L j (ct_crd W') := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [crE_sc, ct_crd, Pi.sub_apply, mul_sub, Complex.sub_re, Prod.fst_sub, Prod.snd_sub]
end
end Rg
