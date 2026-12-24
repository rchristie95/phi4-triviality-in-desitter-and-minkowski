module

public import DSTriviality.PlusLaw
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Theorem B of `notes/broken_phase_notes.md`

The lattice with `(δ/2) X²` added is the original lattice in a random uniform source `s`.  `plus ρ M w δ` is the law of the field given `s > 0`.  `theorem_b`: if the variance of `X` in the source one is bounded, `δ_n → 0` and
`δ_n m_n(1) → ∞`, all limits of the smeared fields given `s > 0`, suitably centred, are Gaussian; the lattice is the average of `plus` and its mirror image; and given `s > 0`, `X > 0` with probability tending to one.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour
open LeeYang (one one_nonneg)

universe u

section one
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The law of the field given that the random source is positive.** -/
noncomputable def plus (ρ : Measure ℝ) (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ : ℝ) : Measure (ι → ℝ) := (cond (mixL ρ M w δ) (Ioi 0)).bind fun s => st ρ M (s • w)

variable {ρ : Measure ℝ} (hρ : Law ρ) (M : Matrix ι ι ℝ) (w : ι → ℝ)
include hρ

lemma st_measurable : Measurable fun s : ℝ => st ρ M (s • w) := by
  have := hρ.fin
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have m : Measurable fun p : ℝ × (ι → ℝ) => PhiFour.pair M p.2 + lin (p.1 • w) p.2 := by
    have a1 : Measurable fun p : ℝ × (ι → ℝ) => PhiFour.pair M p.2 := (measurable_pair M).comp measurable_snd
    have a2 : Measurable fun p : ℝ × (ι → ℝ) => lin w p.2 := (lin_meas w).comp measurable_snd
    simp only [lin_smul]; exact a1.add (measurable_fst.mul a2)
  have e : (fun s : ℝ => st ρ M (s • w) A) = fun s => ∫⁻ φ in A, ENNReal.ofReal (exp (PhiFour.pair M φ + lin (s • w) φ) / zs ρ M w s) ∂free ι ρ := by
    ext s; unfold st; rw [tilted_apply' _ _ hA]; rfl
  rw [e]
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × (ι → ℝ) => ENNReal.ofReal (exp (PhiFour.pair M p.2 + lin (p.1 • w) p.2) / zs ρ M w p.1)) ?_
  exact (m.exp.div ((zs_cont hρ M w).measurable.comp measurable_fst)).ennreal_ofReal

/-- The kernel of the states in uniform sources. -/
noncomputable def stK : Kernel ℝ (ι → ℝ) := ⟨fun s => st ρ M (s • w), st_measurable hρ M w⟩

variable {δ : ℝ} (d0 : 0 < δ)
include d0

lemma bind_mix : (mixL ρ M w δ).bind (fun s => st ρ M (s • w)) = st ρ (M + δ • Matrix.of fun x y => w x * w y) 0 := by
  have := mixL_prob hρ M w d0
  have pr := fun s : ℝ => st_prob hρ M (s • w)
  have := st_prob hρ (M + δ • Matrix.of fun x y => w x * w y) 0
  ext A hA
  have m := st_measurable hρ M w
  rw [Measure.bind_apply hA m.aemeasurable]
  have t : Tm nsq (A.indicator fun _ => (1:ℝ)) := ⟨measurable_const.indicator hA, 1, 0, zero_le_one, le_rfl, fun φ => by
    rw [zero_mul, exp_zero, mul_one]; by_cases h : φ ∈ A <;> simp [h]⟩
  have h := mix hρ M w d0 t
  simp only [integral_indicator_const _ hA, smul_eq_mul, mul_one] at h
  have mr : Measurable fun s : ℝ => (st ρ M (s • w)).real A := ((Measure.measurable_coe hA).comp m).ennreal_toReal
  have b : ∀ s : ℝ, st ρ M (s • w) A = ENNReal.ofReal ((st ρ M (s • w)).real A) := fun s => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp only [b]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound mr.aestronglyMeasurable 1 (ae_of_all _ fun s => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)) (ae_of_all _ fun s => measureReal_nonneg), ← h]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma half : ∫ s in Ioi 0, dn ρ M w δ s = (∫ s, dn ρ M w δ s) / 2 := by
  have i := dn_int hρ M w d0
  have a := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) i
  have b : ∫ s in (Ioi (0:ℝ))ᶜ, dn ρ M w δ s = ∫ s in Ioi 0, dn ρ M w δ s := by
    rw [compl_Ioi]
    have := integral_comp_neg_Iic (0:ℝ) (dn ρ M w δ)
    rw [neg_zero] at this
    rw [← this]; simp only [dn_neg hρ]
  linarith

lemma plus_mass : (mixL ρ M w δ).real (Ioi 0) = 1 / 2 := by
  have := mixL_prob hρ M w d0
  have h := mixL_int hρ M w d0 ((Ioi (0:ℝ)).indicator fun _ => 1)
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one] at h
  have e : (fun s => (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) s * dn ρ M w δ s) = (Ioi (0:ℝ)).indicator (dn ρ M w δ) := by
    ext s; by_cases hs : s ∈ Ioi (0:ℝ) <;> simp [hs]
  rw [h, e, integral_indicator measurableSet_Ioi, half hρ M w d0]
  have := dn_tot hρ M w d0; field_simp

lemma cond_int (g : ℝ → ℝ) : ∫ s, g s ∂cond (mixL ρ M w δ) (Ioi 0) = (∫ s in Ioi 0, g s * dn ρ M w δ s) / ∫ s in Ioi 0, dn ρ M w δ s := by
  have := mixL_prob hρ M w d0
  have h := mixL_int hρ M w d0 ((Ioi (0:ℝ)).indicator g)
  have e : (fun s => (Ioi (0:ℝ)).indicator g s * dn ρ M w δ s) = (Ioi (0:ℝ)).indicator fun s => g s * dn ρ M w δ s := by
    ext s; by_cases hs : s ∈ Ioi (0:ℝ) <;> simp [hs]
  rw [e, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at h
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, h, half hρ M w d0, ENNReal.toReal_inv]
  have m := plus_mass hρ M w d0
  rw [measureReal_def] at m
  rw [m, smul_eq_mul]
  have := dn_tot hρ M w d0; field_simp

lemma cond_prob : IsProbabilityMeasure (cond (mixL ρ M w δ) (Ioi 0)) := by
  have := mixL_prob hρ M w d0
  refine cond_isProbabilityMeasure fun h => ?_
  have m := plus_mass hρ M w d0
  rw [measureReal_def, h] at m; norm_num at m

lemma plus_prob : IsProbabilityMeasure (plus ρ M w δ) := by
  have := cond_prob hρ M w d0
  have pr := fun s : ℝ => st_prob hρ M (s • w)
  refine ⟨?_⟩
  unfold plus
  rw [Measure.bind_apply MeasurableSet.univ (st_measurable hρ M w).aemeasurable]; simp

lemma plus_le : plus ρ M w δ ≤ (mixL ρ M w δ (Ioi 0))⁻¹ • st ρ (M + δ • Matrix.of fun x y => w x * w y) 0 := by
  rw [← bind_mix hρ M w d0]
  refine Measure.le_iff.2 fun A hA => ?_
  have m := (st_measurable hρ M w)
  unfold plus
  rw [Measure.bind_apply hA m.aemeasurable, smul_apply, Measure.bind_apply hA m.aemeasurable]
  unfold ProbabilityTheory.cond
  rw [lintegral_smul_measure]
  exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

lemma plus_integrable {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : Integrable f (plus ρ M w δ) := by
  have := mixL_prob hρ M w d0
  refine Integrable.mono_measure (Integrable.smul_measure (st_int hρ _ _ hf) (ENNReal.inv_ne_top.2 fun h => ?_)) (plus_le hρ M w d0)
  have m := plus_mass hρ M w d0
  rw [measureReal_def, h] at m; norm_num at m

/-- Expectations given `s > 0`. -/
lemma plus_val {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : ∫ φ, f φ ∂plus ρ M w δ = (∫ s in Ioi 0, (∫ φ, f φ ∂st ρ M (s • w)) * dn ρ M w δ s) / ∫ s in Ioi 0, dn ρ M w δ s := by
  rw [← cond_int hρ M w d0]
  have i := plus_integrable hρ M w d0 hf
  have e : plus ρ M w δ = (stK hρ M w ∘ₖ Kernel.const Unit (cond (mixL ρ M w δ) (Ioi 0))) () := by rw [Kernel.comp_apply, Kernel.const_apply]; rfl
  rw [e] at i ⊢
  have := cond_prob hρ M w d0
  rw [Kernel.integral_comp i, Kernel.const_apply]; rfl

omit d0 in
lemma st_mirror (h : ι → ℝ) (f : (ι → ℝ) → ℝ) : ∫ φ, f φ ∂st ρ M (-h) = ∫ φ, f (-φ) ∂st ρ M h := by
  have r : ∀ g : (ι → ℝ) → ℝ, ∫ φ, g (-φ) ∂free ι ρ = ∫ φ, g φ ∂free ι ρ := fun g => by
    have := free_neg hρ (ι := ι) fun φ => ((g φ : ℝ) : ℂ)
    rw [integral_complex_ofReal, integral_complex_ofReal] at this
    exact Complex.ofReal_injective this
  have p : ∀ φ : ι → ℝ, PhiFour.pair M (-φ) = PhiFour.pair M φ := fun φ => by unfold PhiFour.pair; simp
  have l : ∀ φ : ι → ℝ, lin (-h) (-φ) = lin h φ := fun φ => by unfold lin; simp
  rw [st_val, st_val, ← r fun φ => f φ * exp (PhiFour.pair M φ + lin (-h) φ), ← r fun φ => exp (PhiFour.pair M φ + lin (-h) φ)]
  simp only [p, l]

/-- **The lattice with `(δ/2) X²` added is the average of the two signs.** -/
theorem two_signs {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) (hf' : Tm nsq fun φ => f (-φ)) :
    ∫ φ, f φ ∂st ρ (M + δ • Matrix.of fun x y => w x * w y) 0 = 1 / 2 * ∫ φ, f φ ∂plus ρ M w δ + 1 / 2 * ∫ φ, f (-φ) ∂plus ρ M w δ := by
  have T := dn_tot hρ M w d0
  have ii : ∀ {g : (ι → ℝ) → ℝ}, Tm nsq g → Integrable fun s => (∫ φ, g φ ∂st ρ M (s • w)) * dn ρ M w δ s := fun {g} hg => by
    refine (mix_raw hρ M w d0 hg).1.congr (ae_of_all _ fun s => ?_)
    dsimp only
    rw [st_val]; unfold dn
    have := (zs_pos hρ M w s).ne'
    change _ = _ / zs ρ M w s * _
    field_simp
  rw [mix hρ M w d0 hf, mixL_int hρ M w d0, plus_val hρ M w d0 hf, plus_val hρ M w d0 hf', half hρ M w d0]
  have a := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (ii hf)
  have b : ∫ s in (Ioi (0:ℝ))ᶜ, (∫ φ, f φ ∂st ρ M (s • w)) * dn ρ M w δ s = ∫ s in Ioi 0, (∫ φ, f (-φ) ∂st ρ M (s • w)) * dn ρ M w δ s := by
    rw [compl_Ioi]
    have := integral_comp_neg_Iic (0:ℝ) fun s => (∫ φ, f (-φ) ∂st ρ M (s • w)) * dn ρ M w δ s
    rw [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
    rw [dn_neg hρ, neg_smul, ← st_mirror hρ M (-(s • w)) f, neg_neg]
  rw [← a, b]; field_simp

end one

section field
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : Law ρ) (h4 : Four ρ) {M : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x)
include hρ

lemma lg_src_deriv (k : ι → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => lg (st ρ M (s • w)) k) (lin w (mn (st ρ M (s • w + k))) - lin w (mn (st ρ M (s • w)))) s := by
  have b := num_deriv hρ M k w (Tm.const 1) s
  simp only [one_mul] at b
  have c := (b.log (zz_pos hρ M (k + s • w)).ne').sub (zs_deriv hρ M w s)
  have e : (fun s : ℝ => lg (st ρ M (s • w)) k) = fun s : ℝ => log (∫ φ, exp (PhiFour.pair M φ + lin (k + s • w) φ) ∂free ι ρ) - log (zs ρ M w s) := by
    ext s; rw [lg_eq hρ, add_comm (s • w) k]; rfl
  rw [e]
  refine c.congr_deriv ?_
  rw [← st_val, add_comm k, ev_lin hρ]
  unfold mX; rw [ev_lin hρ]; rfl

include h4 h0 w0

lemma lg_src_bd {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) {R : ℝ} (fR : ∀ x, f x ≤ R) (_ : 0 ≤ R) {s : ℝ} (s0 : 0 ≤ s) :
    0 ≤ lin w (mn (st ρ M (s • w + fun x => w x * f x))) - lin w (mn (st ρ M (s • w))) ∧ lin w (mn (st ρ M (s • w + fun x => w x * f x))) - lin w (mn (st ρ M (s • w))) ≤ R * vX ρ M w s := by
  have k0 : ∀ x, 0 ≤ w x * f x := fun x => mul_nonneg (w0 x) (f0 x)
  have H0 : ∀ x, 0 ≤ (s • w) x := fun x => mul_nonneg s0 (w0 x)
  unfold lin vX vr; rw [← Finset.sum_sub_distrib]; simp only [← mul_sub]
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (w0 x) (resp hρ h4 h0 H0 k0 x).1, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (resp hρ h4 h0 H0 k0 x).2 (w0 x)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have c := cv_nonneg hρ h0 H0 x y
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fR y) (w0 y)) (w0 x)) c
  linarith

/-- The logarithm of the generating function moves little with the source. -/
lemma lg_src_lip {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) {R V : ℝ} (fR : ∀ x, f x ≤ R) (R0 : 0 ≤ R) (hV : vX ρ M w 1 ≤ V) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → lg (st ρ M (a • w)) (fun x => w x * f x) ≤ lg (st ρ M (b • w)) fun x => w x * f x) ∧
    ∀ a b : ℝ, 1 ≤ a → a ≤ b → lg (st ρ M (b • w)) (fun x => w x * f x) - lg (st ρ M (a • w)) (fun x => w x * f x) ≤ R * V * (b - a) := by
  set k : ι → ℝ := fun x => w x * f x with hk
  have d := lg_src_deriv hρ (M := M) (w := w) k
  constructor
  · intro a b a0 ab
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).hasDerivWithinAt) (fun s hs => ?_) (mem_Ici.2 a0) (mem_Ici.2 (a0.trans ab)) ab
    rw [interior_Ici] at hs
    exact (lg_src_bd hρ h4 h0 w0 f0 fR R0 (le_of_lt hs)).1
  · intro a b a1 ab
    have an : AntitoneOn (fun s : ℝ => lg (st ρ M (s • w)) k - R * V * s) (Ici 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => lin w (mn (st ρ M (s • w + k))) - lin w (mn (st ρ M (s • w))) - R * V) (convex_Ici 1)
        (fun s _ => ((d s).sub ((hasDerivAt_id s).const_mul (R * V))).continuousAt.continuousWithinAt) (fun s _ => (((d s).sub ((hasDerivAt_id s).const_mul (R * V))).congr_deriv (by ring)).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have s1 : 1 ≤ s := le_of_lt hs
      have := (lg_src_bd hρ h4 h0 w0 f0 fR R0 (zero_le_one.trans s1)).2
      have := mul_le_mul_of_nonneg_left ((vX_anti hρ h4 h0 w0 zero_le_one s1).trans hV) R0
      linarith
    have := an (mem_Ici.2 a1) (mem_Ici.2 (a1.trans ab)) ab
    dsimp only at this; linarith

variable {δ V t : ℝ} (d0 : 0 < δ) (hV : vX ρ M w 1 ≤ V) (dV : δ * V ≤ 1 / 2) (t2 : 2 ≤ t) (ht : mX ρ M w t = t / δ) (d1 : δ ≤ 1)
include d0 hV dV t2 ht d1

/-- **The generating function given `s > 0`** is that of the state in the uniform source `t`, up to a small error. -/
theorem plus_lg {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) {R : ℝ} (fR : ∀ x, f x ≤ R) (R0 : 0 ≤ R)
    (small : (8 * (R * V + 1) * exp (2 * (R * V + 1) ^ 2) + 8 * exp (8 * (R * V + 1) ^ 2)) * √δ ≤ 1 / 2) :
    |lg (plus ρ M w δ) (fun x => w x * f x) - lg (st ρ M (t • w)) fun x => w x * f x| ≤ 2 * ((8 * (R * V + 1) * exp (2 * (R * V + 1) ^ 2) + 8 * exp (8 * (R * V + 1) ^ 2)) * √δ) := by
  set k : ι → ℝ := fun x => w x * f x with hk
  have V0 : 0 ≤ V := (vX_nonneg hρ h0 w0 zero_le_one).trans hV
  set C := R * V + 1 with hC
  have C1 : 1 ≤ C := by have := mul_nonneg R0 V0; linarith
  obtain ⟨Li, E⟩ := plus_exp hρ h4 h0 w0 d0 hV dV t2 ht d1 (zero_le_one.trans C1)
  set e := (8 * C * exp (2 * C ^ 2) + 8 * exp (8 * C ^ 2)) * √δ with he
  have di := (dn_int hρ M w d0).integrableOn (s := Ioi (0:ℝ))
  set D := ∫ s in Ioi 0, dn ρ M w δ s with hD
  have D0 : 0 < D := by rw [hD, half hρ M w d0]; exact half_pos (dn_tot hρ M w d0)
  have dp := fun s => dn_pos hρ M w δ s
  set l : ℝ → ℝ := fun s => lg (st ρ M (s • w)) k with hl
  have lc : Continuous l := continuous_iff_continuousAt.2 fun s => (lg_src_deriv hρ k s).continuousAt
  obtain ⟨L1, L2⟩ := lg_src_lip hρ h4 h0 w0 f0 fR R0 hV
  have up : ∀ s ∈ Ioi (0:ℝ), l s - l t ≤ C * |s - t| := fun s hs => by
    have a0 := abs_nonneg (s - t)
    have cR : R * V * |s - t| ≤ C * |s - t| := mul_le_mul_of_nonneg_right (by linarith) a0
    rcases le_total s t with st | st
    · have := L1 s t (le_of_lt hs) st
      have := mul_nonneg (zero_le_one.trans C1) a0; simp only [hl]; linarith
    · have := L2 t s (by linarith) st
      rw [abs_of_nonneg (sub_nonneg.2 st)] at cR ⊢; simp only [hl]; linarith
  have lo : ∀ s ∈ Ioi (0:ℝ), 2 - exp (C * |s - t|) ≤ exp (l s - l t) := fun s hs => by
    have a0 := abs_nonneg (s - t)
    rcases le_total 1 s with s1 | s1
    · have b : -(C * |s - t|) ≤ l s - l t := by
        have cR : R * V * |s - t| ≤ C * |s - t| := mul_le_mul_of_nonneg_right (by linarith) a0
        rcases le_total s t with st | st
        · have := L2 s t s1 st
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 st)] at cR ⊢; simp only [hl]; linarith
        · have := L1 t s (by linarith) st
          have := mul_nonneg (zero_le_one.trans C1) a0; simp only [hl]; linarith
      refine le_trans ?_ (exp_le_exp.2 b)
      have p := exp_pos (C * |s - t|)
      have q : exp (-(C * |s - t|)) * exp (C * |s - t|) = 1 := by rw [← exp_add]; simp
      have : 0 ≤ (exp (C * |s - t|) - 1) ^ 2 * exp (-(C * |s - t|)) := by positivity
      nlinarith
    · have : 1 ≤ C * |s - t| := by
        have : 1 ≤ |s - t| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        nlinarith
      have := (add_one_le_exp (C * |s - t|))
      have := exp_pos (l s - l t); linarith
  have ei : IntegrableOn (fun s => exp (C * |s - t|) * dn ρ M w δ s) (Ioi 0) := by
    have := Li.add di
    refine this.congr (ae_of_all _ fun s => ?_)
    simp only [Pi.add_apply]; ring
  have dc := dn_cont hρ M w δ
  have ri : IntegrableOn (fun s => exp (l s - l t) * dn ρ M w δ s) (Ioi 0) := by
    refine Integrable.mono' ei (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (dp s))]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (up s hs)) (dp s).le
  have ev : ∫ s in Ioi 0, exp (C * |s - t|) * dn ρ M w δ s ≤ (1 + e) * D := by
    have a := integral_add Li di
    have : ∫ s in Ioi 0, ((exp (C * |s - t|) - 1) * dn ρ M w δ s + dn ρ M w δ s) = ∫ s in Ioi 0, exp (C * |s - t|) * dn ρ M w δ s := integral_congr_ae (ae_of_all _ fun s => by ring)
    rw [this] at a; rw [a]; linarith
  have u1 : ∫ s in Ioi 0, exp (l s - l t) * dn ρ M w δ s ≤ (1 + e) * D :=
    (setIntegral_mono_on ri ei measurableSet_Ioi fun s hs => mul_le_mul_of_nonneg_right (exp_le_exp.2 (up s hs)) (dp s).le).trans ev
  have u2 : (1 - e) * D ≤ ∫ s in Ioi 0, exp (l s - l t) * dn ρ M w δ s := by
    have a : ∫ s in Ioi 0, (2 * dn ρ M w δ s - exp (C * |s - t|) * dn ρ M w δ s) ≤ ∫ s in Ioi 0, exp (l s - l t) * dn ρ M w δ s :=
      setIntegral_mono_on ((di.const_mul 2).sub ei) ri measurableSet_Ioi fun s hs => by
        have := mul_le_mul_of_nonneg_right (lo s hs) (dp s).le; linarith
    rw [integral_sub (di.const_mul 2) ei, integral_const_mul] at a
    linarith
  -- assemble
  have T : Tm nsq fun φ : ι → ℝ => exp (lin k φ) := by
    have := tm_exp_lin (0 : Matrix ι ι ℝ) k
    have p : ∀ φ : ι → ℝ, PhiFour.pair 0 φ = 0 := fun φ => by unfold PhiFour.pair; simp
    simpa only [p, zero_add] using this
  have val : ∀ s : ℝ, ∫ φ, exp (lin k φ) ∂st ρ M (s • w) = exp (l s) := fun s => by
    have := st_prob hρ M (s • w)
    simp only [hl]; unfold lg; rw [exp_log (integral_exp_pos (st_int hρ _ _ T))]
  have G : ∫ φ, exp (lin k φ) ∂plus ρ M w δ = exp (l t) * ((∫ s in Ioi 0, exp (l s - l t) * dn ρ M w δ s) / D) := by
    rw [plus_val hρ M w d0 T, ← mul_div_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [val, ← mul_assoc, ← exp_add]; congr 2; ring
  set r := (∫ s in Ioi 0, exp (l s - l t) * dn ρ M w δ s) / D with hr
  have r1 : r ≤ 1 + e := by rw [hr, div_le_iff₀ D0]; exact u1
  have r2 : 1 - e ≤ r := by rw [hr, le_div_iff₀ D0]; exact u2
  have e0 : 0 ≤ e := by have := zero_le_one.trans C1; positivity
  have r0 : 0 < r := by linarith
  have fin : lg (plus ρ M w δ) k - l t = log r := by
    unfold lg; rw [G, log_mul (exp_pos _).ne' r0.ne', log_exp]; ring
  change |lg (plus ρ M w δ) k - l t| ≤ _
  rw [fin, abs_le]
  constructor
  · have a1 := one_sub_inv_le_log_of_pos r0
    have a2 : r⁻¹ ≤ 1 + 2 * e := by
      rw [inv_le_iff_one_le_mul₀ r0]; nlinarith
    linarith
  · have := log_le_sub_one_of_pos r0; linarith

/-- **Given `s > 0`, `X > 0` with large probability.** -/
theorem plus_sign (m0 : 0 < mX ρ M w 1) : (plus ρ M w δ).real {φ | lin w φ ≤ 0} ≤ V / mX ρ M w 1 ^ 2 + (8 * 1 * exp (2 * 1 ^ 2) + 8 * exp (8 * 1 ^ 2)) * √δ := by
  have := plus_prob hρ M w d0
  have pr := fun s : ℝ => st_prob hρ M (s • w)
  obtain ⟨Li, E⟩ := plus_exp hρ h4 h0 w0 d0 hV dV t2 ht d1 zero_le_one
  have di := (dn_int hρ M w d0).integrableOn (s := Ioi (0:ℝ))
  set D := ∫ s in Ioi 0, dn ρ M w δ s with hD
  have D0 : 0 < D := by rw [hD, half hρ M w d0]; exact half_pos (dn_tot hρ M w d0)
  have dp := fun s => dn_pos hρ M w δ s
  have hA : MeasurableSet {φ : ι → ℝ | lin w φ ≤ 0} := measurableSet_le (lin_meas w) measurable_const
  set A := {φ : ι → ℝ | lin w φ ≤ 0}
  have T : Tm nsq (A.indicator fun _ => (1:ℝ)) := ⟨measurable_const.indicator hA, 1, 0, zero_le_one, le_rfl, fun φ => by
    rw [zero_mul, exp_zero, mul_one]; by_cases h : φ ∈ A <;> simp [h]⟩
  have h := plus_val hρ M w d0 T
  simp only [integral_indicator_const _ hA, smul_eq_mul, mul_one] at h
  have V0 : 0 ≤ V := (vX_nonneg hρ h0 w0 zero_le_one).trans hV
  rw [h, div_le_iff₀ D0]
  have bd : ∀ s ∈ Ioi (0:ℝ), (st ρ M (s • w)).real A * dn ρ M w δ s ≤ V / mX ρ M w 1 ^ 2 * dn ρ M w δ s + (exp (1 * |s - t|) - 1) * dn ρ M w δ s := fun s hs => by
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (dp s).le
    rcases le_total 1 s with s1 | s1
    · refine le_trans ?_ (le_add_of_nonneg_right (sub_nonneg.2 (one_le_exp (by positivity))))
      -- Chebyshev
      set ν := st ρ M (s • w)
      set m := mX ρ M w s with hm
      have mm : mX ρ M w 1 ≤ m := mX_mono hρ h0 w0 zero_le_one s1
      have M2 : MemLp (lin w) 2 ν := st_memLp hρ _ _ (tm_lin w)
      have i1 : Integrable (lin w) ν := M2.integrable one_le_two
      have i2 : Integrable (fun φ => lin w φ * lin w φ) ν := by simpa only [sq] using M2.integrable_sq
      have v := vr_eq hρ M (s • w) w
      have ee : (fun φ => (lin w φ - m) ^ 2) = fun φ => lin w φ * lin w φ - (2 * m * lin w φ - m ^ 2) := by ext φ; ring
      have i3 : Integrable (fun φ => 2 * m * lin w φ - m ^ 2) ν := (i1.const_mul _).sub (integrable_const _)
      have i4 : Integrable (fun φ => (lin w φ - m) ^ 2) ν := by rw [ee]; exact i2.sub i3
      have var : ∫ φ, (lin w φ - m) ^ 2 ∂ν = vX ρ M w s := by
        rw [ee, integral_sub i2 i3, integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul]
        change _ - (2 * m * m - _) = vr _ _
        rw [← v]; simp only [integral_const, probReal_univ, one_smul]
        change _ - (2 * m * m - m ^ 2) = _ - m * m
        ring
      have c := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun φ => sq_nonneg (lin w φ - m)) i4 (m ^ 2)
      rw [var] at c
      have sub : ν.real A ≤ ν.real {φ | m ^ 2 ≤ (lin w φ - m) ^ 2} := measureReal_mono fun φ hφ => by
        have : lin w φ ≤ 0 := hφ
        rw [mem_ofPred_eq]; nlinarith
      rw [le_div_iff₀ (by positivity)]
      have c2 : mX ρ M w 1 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ m0.le mm 2
      have c3 := (vX_anti hρ h4 h0 w0 zero_le_one s1).trans hV
      calc ν.real A * mX ρ M w 1 ^ 2 ≤ ν.real {φ | m ^ 2 ≤ (lin w φ - m) ^ 2} * m ^ 2 := mul_le_mul sub c2 (by positivity) measureReal_nonneg
        _ ≤ V := by rw [mul_comm]; exact c.trans c3
    · refine measureReal_le_one.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      have : 1 ≤ |s - t| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      have := add_one_le_exp (1 * |s - t|); linarith
  have li : IntegrableOn (fun s => (st ρ M (s • w)).real A * dn ρ M w δ s) (Ioi 0) := by
    have mr : Measurable fun s : ℝ => (st ρ M (s • w)).real A := ((Measure.measurable_coe hA).comp (st_measurable hρ M w)).ennreal_toReal
    refine Integrable.mono' di (mr.mul (dn_cont hρ M w δ).measurable).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (dp s).le)]
    exact mul_le_of_le_one_left (dp s).le measureReal_le_one
  refine (setIntegral_mono_on li ((di.const_mul _).add Li) measurableSet_Ioi bd).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (di.const_mul _) Li, integral_const_mul, add_mul]
  exact add_le_add le_rfl E

end field

/-! ### The theorem -/

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (ly : ∀ n, LY.{u} (ρ n)) (h4 : ∀ n, Four (ρ n))
  {M : ∀ n, Matrix (ι n) (ι n) ℝ} (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) {w : ∀ n, ι n → ℝ} (w0 : ∀ n x, 0 < w n x)
include hρ ly h4 h0 w0

/-- **Theorem B.**  Let the variance of `X = ∑ w_x φ_x` in the uniform source one be bounded, `δ_n → 0` and `δ_n m_n(1) → ∞`.  Then there are sources `t_n → ∞` such that, in the lattice with `(δ_n/2) X²` added and given that the random
source `s` is positive: the generating functions of the smeared fields are, uniformly in `0 ≤ f ≤ R`, those of a Gaussian field with the mean and covariance of the original lattice in the uniform source `t_n`, up to `o(1)`; all weak
limits, centred with that mean, are Gaussian; and `X > 0` with probability tending to one. -/
theorem theorem_b {δ : ℕ → ℝ} {V : ℝ} (d0 : ∀ n, 0 < δ n) (dz : Tendsto δ atTop (𝓝 0)) (hV : ∀ n, vX (ρ n) (M n) (w n) 1 ≤ V) (hm : Tendsto (fun n => δ n * mX (ρ n) (M n) (w n) 1) atTop atTop) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
        |lg (plus (ρ n) (M n) (w n) (δ n)) (fun x => w n x * f x)
          - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) (t n • w n))) + 1 / 2 * vr (st (ρ n) (M n) (t n • w n)) fun x => w n x * f x)| ≤ ε) ∧
      GaussLim (fun n => plus (ρ n) (M n) (w n) (δ n)) w (fun n => mn (st (ρ n) (M n) (t n • w n))) ∧
      Tendsto (fun n => (plus (ρ n) (M n) (w n) (δ n)).real {φ | lin (w n) φ ≤ 0}) atTop (𝓝 0) := by
  have w0' := fun n x => (w0 n x).le
  have V0 : 0 ≤ V := (vX_nonneg (hρ 0) (h0 0) (w0' 0) zero_le_one).trans (hV 0)
  have key : ∀ n, ∃ t : ℝ, 1 ≤ t ∧ (δ n * V ≤ 1 / 2 → 2 ≤ δ n * mX (ρ n) (M n) (w n) 1 / 2 → δ n * mX (ρ n) (M n) (w n) 1 / 2 ≤ t ∧ mX (ρ n) (M n) (w n) t = t / δ n) := fun n => by
    by_cases a : δ n * V ≤ 1 / 2 ∧ 2 ≤ δ n * mX (ρ n) (M n) (w n) 1 / 2
    · obtain ⟨t, t1, t2⟩ := star (hρ n) (h4 n) (h0 n) (w0' n) (d0 n) (hV n) a.1 a.2
      exact ⟨t, by linarith [a.2], fun _ _ => ⟨t1, t2⟩⟩
    · exact ⟨1, le_rfl, fun b c => absurd ⟨b, c⟩ a⟩
  choose t t1 ht using key
  have ev1 : ∀ᶠ n in atTop, δ n * V ≤ 1 / 2 := by
    have := dz.mul_const V; rw [zero_mul] at this
    exact this.eventually_le_const (by norm_num)
  have hm2 : Tendsto (fun n => δ n * mX (ρ n) (M n) (w n) 1 / 2) atTop atTop := hm.atTop_div_const (by norm_num)
  have ev2 := hm2.eventually_ge_atTop 2
  have ev3 := dz.eventually_le_const (show (0:ℝ) < 1 by norm_num)
  have tt : Tendsto t atTop atTop := tendsto_atTop_mono' _ ((ev1.and ev2).mono fun n h => (ht n h.1 h.2).1) hm2
  have sq : ∀ K : ℝ, Tendsto (fun n => K * √(δ n)) atTop (𝓝 0) := fun K => by
    have := ((Real.continuous_sqrt.tendsto 0).comp dz).const_mul K
    simpa using this
  have main : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
        |lg (plus (ρ n) (M n) (w n) (δ n)) (fun x => w n x * f x)
          - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) (t n • w n))) + 1 / 2 * vr (st (ρ n) (M n) (t n • w n)) fun x => w n x * f x)| ≤ ε := fun R ε R0 e0 => by
    set K := 8 * (R * V + 1) * exp (2 * (R * V + 1) ^ 2) + 8 * exp (8 * (R * V + 1) ^ 2)
    have T1 : Tendsto (fun n => t n - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tt
    have s1 := T1.const_div_atTop (6 * R ^ 3 * V)
    filter_upwards [ev1, ev2, ev3, (sq K).eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num), (sq K).eventually_le_const (show 0 < ε / 4 by positivity), s1.eventually_le_const (show 0 < ε / 2 by positivity)]
      with n a1 a2 a3 a4 a5 a6 f f0 fR
    obtain ⟨b1, b2⟩ := ht n a1 a2
    have c1 := plus_lg (hρ n) (h4 n) (h0 n) (w0' n) (d0 n) (hV n) a1 (a2.trans b1) b2 a3 f0 fR R0.le a4
    have c2 := start_bound (hρ n) (ly n) (h4 n) (h0 n) (w0 n) (h := 1) (L := t n - 1) (J := fun _ => t n) zero_le_one (by linarith [a2.trans b1]) R0 (fun x => by linarith) (hV n) f0 fR
    have e : (fun x => w n x * t n) = t n • w n := by ext x; rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e] at c2
    have c3 := abs_add_le (lg (plus (ρ n) (M n) (w n) (δ n)) (fun x => w n x * f x) - lg (st (ρ n) (M n) (t n • w n)) fun x => w n x * f x) (lg (st (ρ n) (M n) (t n • w n)) (fun x => w n x * f x) - (∑ x, w n x * f x * mn (st (ρ n) (M n) (t n • w n)) x + 1 / 2 * vr (st (ρ n) (M n) (t n • w n)) fun x => w n x * f x))
    rw [sub_add_sub_cancel] at c3
    refine c3.trans ?_
    linarith
  have pp := fun n => plus_prob (hρ n) (M n) (w n) (d0 n)
  refine ⟨t, tt, main, ?_, ?_⟩
  · refine gaussLim_meas hρ h4 h0 w0 (fun n c => ?_) h0 (fun n x => mul_nonneg (zero_le_one.trans (t1 n)) (w0' n x)) (V := V) (fun n => (vX_anti (hρ n) (h4 n) (h0 n) (w0' n) zero_le_one (t1 n)).trans (hV n)) main
    refine plus_integrable (hρ n) (M n) (w n) (d0 n) ⟨by unfold LeeYang.one; fun_prop, exp (|c| * Fintype.card (ι n)), |c|, (exp_pos _).le, abs_nonneg _, fun φ => ?_⟩
    rw [abs_exp, ← exp_add]
    refine exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (one_nonneg φ)
    have h2 := mul_le_mul_of_nonneg_left (one_le φ) (abs_nonneg c)
    linarith
  · have mt : Tendsto (fun n => mX (ρ n) (M n) (w n) 1) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ hm
      filter_upwards [ev2, ev3] with n a2 a3
      have : 0 < mX (ρ n) (M n) (w n) 1 := by
        by_contra c; have := mul_nonpos_of_nonneg_of_nonpos (d0 n).le (not_lt.1 c); linarith
      exact mul_le_of_le_one_left this.le a3
    have z1 := ((tendsto_pow_atTop (two_ne_zero)).comp mt).const_div_atTop V
    have z := z1.add (sq (8 * 1 * exp (2 * 1 ^ 2) + 8 * exp (8 * 1 ^ 2)))
    rw [add_zero] at z
    refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ z
    filter_upwards [ev1, ev2, ev3, mt.eventually_gt_atTop 0] with n a1 a2 a3 a4
    obtain ⟨b1, b2⟩ := ht n a1 a2
    exact plus_sign (hρ n) (h4 n) (h0 n) (w0' n) (d0 n) (hV n) a1 (a2.trans b1) b2 a3 a4

end DSTriviality.Src
