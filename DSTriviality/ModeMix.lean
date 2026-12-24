module

public import DSTriviality.ModeCond

/-!
# The mixture over the field of the lowest mode

The coupling `β/V` of the lowest mode to itself is a Gaussian average over sources `h(η) = (β η/z) m u`, `z = λ^{1/4}`, and `η` is the normalised average `Y` up to a small Gaussian error of variance `v = z²/(βV)`.
`mix`: if in all sources with `ε ≤ |η| ≤ 1/ε` the other modes have nearly the same characteristic function, they are nearly independent of `Y`.
-/

@[expose] public section

open MeasureTheory Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Light1

open PhiFour
open Weak4 (ls ls_tame npow_tame newman0)

/-! ### Gaussian integrals -/

lemma g_int {v : ℝ} (v0 : 0 < v) : Integrable fun x : ℝ => exp (-(x ^ 2 / (2 * v))) := by
  have := integrable_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)
  refine this.congr (ae_of_all _ fun x => ?_)
  dsimp only; congr 1; ring

lemma g_tot {v : ℝ} (v0 : 0 < v) : ∫ x : ℝ, exp (-(x ^ 2 / (2 * v))) = √(2 * π * v) := by
  have := integral_gaussian (1 / (2 * v))
  rw [show π / (1 / (2 * v)) = 2 * π * v by field_simp] at this
  rw [← this]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; congr 1; ring

lemma g_cos {v : ℝ} (v0 : 0 < v) (s r : ℝ) : ∫ x : ℝ, cos (s * x + r) * exp (-(x ^ 2 / (2 * v))) = √(2 * π * v) * exp (-(s ^ 2 * v / 2)) * cos r := by
  have k := congrArg Complex.re (fourierIntegral_gaussian (b := ((1 / (2 * v) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (s : ℂ))
  have e : ∀ x : ℝ, Complex.exp (Complex.I * s * x) * Complex.exp (-((1 / (2 * v) : ℝ) : ℂ) * x ^ 2) = ((exp (-(x ^ 2 / (2 * v))) : ℝ) : ℂ) * Complex.exp ((s * x : ℝ) * Complex.I) := fun x => by
    rw [Complex.ofReal_exp, mul_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have ic : Integrable fun x : ℝ => ((exp (-(x ^ 2 / (2 * v))) : ℝ) : ℂ) * Complex.exp ((s * x : ℝ) * Complex.I) := by
    refine ((g_int v0).ofReal (𝕜 := ℂ)).mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have c : ∫ x : ℝ, cos (s * x) * exp (-(x ^ 2 / (2 * v))) = √(2 * π * v) * exp (-(s ^ 2 * v / 2)) := by
    simp only [e] at k
    rw [show (∫ x : ℝ, ((exp (-(x ^ 2 / (2 * v))) : ℝ) : ℂ) * Complex.exp ((s * x : ℝ) * Complex.I)).re = ∫ x : ℝ, (((exp (-(x ^ 2 / (2 * v))) : ℝ) : ℂ) * Complex.exp ((s * x : ℝ) * Complex.I)).re from (integral_re ic).symm] at k
    have e1 : ∀ x : ℝ, (((exp (-(x ^ 2 / (2 * v))) : ℝ) : ℂ) * Complex.exp ((s * x : ℝ) * Complex.I)).re = cos (s * x) * exp (-(x ^ 2 / (2 * v))) := fun x => by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
    simp only [e1] at k
    rw [k]
    have e2 : ((π : ℂ) / ((1 / (2 * v) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * π * v) : ℝ) : ℂ) := by
      rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      congr 1
      · push_cast; field_simp
      · push_cast; rfl
    have e3 : Complex.exp (-(s : ℂ) ^ 2 / (4 * ((1 / (2 * v) : ℝ) : ℂ))) = ((exp (-(s ^ 2 * v / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      have : (v : ℂ) ≠ 0 := by exact_mod_cast v0.ne'
      push_cast; field_simp; ring
    rw [e2, e3, ← Complex.ofReal_mul, Complex.ofReal_re]
  have sn : ∫ x : ℝ, sin (s * x) * exp (-(x ^ 2 / (2 * v))) = 0 := by
    have h := integral_neg_eq_self (fun x : ℝ => sin (s * x) * exp (-(x ^ 2 / (2 * v)))) volume
    have : ∀ x : ℝ, sin (s * -x) * exp (-((-x) ^ 2 / (2 * v))) = -(sin (s * x) * exp (-(x ^ 2 / (2 * v)))) := fun x => by rw [mul_neg, sin_neg, neg_sq]; ring
    simp only [this, integral_neg] at h
    linarith
  have i1 : Integrable fun x : ℝ => cos (s * x) * exp (-(x ^ 2 / (2 * v))) := (g_int v0).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => abs_cos_le_one _)
  have i2 : Integrable fun x : ℝ => sin (s * x) * exp (-(x ^ 2 / (2 * v))) := (g_int v0).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => abs_sin_le_one _)
  have : ∀ x : ℝ, cos (s * x + r) * exp (-(x ^ 2 / (2 * v))) = cos r * (cos (s * x) * exp (-(x ^ 2 / (2 * v)))) - sin r * (sin (s * x) * exp (-(x ^ 2 / (2 * v)))) := fun x => by rw [cos_add]; ring
  simp only [this]
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, c, sn]; ring

lemma g_sq {v : ℝ} (v0 : 0 < v) : Integrable (fun x : ℝ => x ^ 2 * exp (-(x ^ 2 / (2 * v)))) ∧ ∫ x : ℝ, x ^ 2 * exp (-(x ^ 2 / (2 * v))) = √(2 * π * v) * v := by
  have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
  have vv : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ v0.le
  have vn : v.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact v0
  have i := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 2).integrable_sq
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop), ProbabilityTheory.integral_id_gaussianReal] at h
  have p : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x = (√(2 * π * v))⁻¹ * exp (-(x ^ 2 / (2 * v))) := fun x => by
    unfold ProbabilityTheory.gaussianPDFReal; rw [vv, sub_zero, neg_div]
  have r0 : 0 < √(2 * π * v) := sqrt_pos.2 (by positivity)
  constructor
  · rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ vn, integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF _ _) (ae_of_all _ fun x => ProbabilityTheory.gaussianPDF_lt_top)] at i
    refine (i.const_mul √(2 * π * v)).congr (ae_of_all _ fun x => ?_)
    dsimp only
    unfold ProbabilityTheory.gaussianPDF
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _), p]; simp only [id]; field_simp
  · rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul vn, vv] at h
    simp only [p, sub_zero, smul_eq_mul] at h
    have e : ∀ x : ℝ, (√(2 * π * v))⁻¹ * exp (-(x ^ 2 / (2 * v))) * x ^ 2 = (√(2 * π * v))⁻¹ * (x ^ 2 * exp (-(x ^ 2 / (2 * v)))) := fun x => by ring
    simp only [e, integral_const_mul] at h
    rw [inv_mul_eq_iff_eq_mul₀ r0.ne'] at h
    exact h

lemma int3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (p q r : ℝ) :
    Integrable (fun x => p * f x + q * g x + r * h x) μ ∧ ∫ x, (p * f x + q * g x + r * h x) ∂μ = p * ∫ x, f x ∂μ + q * ∫ x, g x ∂μ + r * ∫ x, h x ∂μ := by
  refine ⟨((hf.const_mul p).add (hg.const_mul q)).add (hh.const_mul r), ?_⟩
  have h1 := integral_add ((hf.const_mul p).add (hg.const_mul q)) (hh.const_mul r)
  have h2 := integral_add (hf.const_mul p) (hg.const_mul q)
  rw [integral_const_mul, integral_const_mul] at h2
  rw [integral_const_mul] at h1
  exact h1.trans (congrArg (· + _) h2)

/-! ### The mixture -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : ℝ} {m b : ι → ℝ} {J : Matrix ι ι ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} {u : ι → ℝ} {θ X : ℝ}

/-- `λ^{1/4}`. -/
noncomputable def zz (lam : ℝ) : ℝ := √√lam

/-- `Y`, formed with the lowest mode. -/
noncomputable def Yu (lam : ℝ) (m u φ : ι → ℝ) : ℝ := zz lam * (ls (mu m u) φ / ∑ x, m x)

/-- The variance of the error. -/
noncomputable def vv (lam β : ℝ) (m : ι → ℝ) : ℝ := zz lam ^ 2 / (β * ∑ x, m x)

/-- A continuous function that is one on `|y| ≤ 2ε` and zero for `|y| ≥ 3ε`. -/
noncomputable def tent (ε y : ℝ) : ℝ := max 0 (min 1 (3 - |y| / ε))

lemma tent_nn (ε y : ℝ) : 0 ≤ tent ε y ∧ tent ε y ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[fun_prop] lemma tent_cont (ε : ℝ) : Continuous (tent ε) := by unfold tent; fun_prop

namespace Bs
variable (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X)
include H

lemma zp : 0 < zz lam := sqrt_pos.2 (sqrt_pos.2 H.l0)
lemma z2 : zz lam ^ 2 = √lam := sq_sqrt (sqrt_nonneg _)

/-- The source. -/
noncomputable def _root_.DSTriviality.Light1.hs (lam β : ℝ) (m u : ι → ℝ) (η : ℝ) (x : ι) : ℝ := m x * (β * η / zz lam * u x)

lemma shift {a β : ℝ} (β0 : 0 < β) (φ : ι → ℝ) (η : ℝ) : weight (fun x => lam * m x) b (J + vb m u a β) φ * exp (-((η - Yu lam m u φ) ^ 2 / (2 * vv lam β m)))
    = exp (-(η ^ 2 / (2 * vv lam β m))) * (exp (Src.lin (hs lam β m u η) φ) * weight (fun x => lam * m x) b (J + vb m u a 0) φ) := by
  have V0 := H.L.V0
  have zp := H.zp
  set V := ∑ x, m x with hV
  have e1 : pair (J + vb m u a β) φ = pair (J + vb m u a 0) φ + β / (2 * V) * ls (mu m u) φ ^ 2 := by
    have : J + vb m u a β = (J + vb m u a 0) + (β / V) • Matrix.of fun x y => mu m u x * mu m u y := by
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      unfold vb mu; rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]; rw [← hV]; ring
    rw [this, pair_add_smul]
    have : pair (Matrix.of fun x y => mu m u x * mu m u y) φ = 1 / 2 * ls (mu m u) φ ^ 2 := by
      unfold pair ls; rw [sq, sum_mul_sum]; congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Matrix.of_apply]; ring
    rw [this]; ring
  have e2 : Src.lin (hs lam β m u η) φ = β * η / zz lam * ls (mu m u) φ := by
    unfold Src.lin ls hs mu; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  unfold weight
  rw [← exp_add, ← exp_add, ← exp_add, e1, e2]
  congr 1
  unfold Yu vv; rw [← hV]; field_simp; ring

set_option maxHeartbeats 1000000 in
/-- **The mixture.** -/
theorem mix {a β ε δ C0 s : ℝ} (β0 : 0 < β) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) (δ0 : 0 ≤ δ) (C00 : 0 ≤ C0) (C01 : C0 ≤ 1) (r : ι → ℝ)
    (hc : ∀ η, ε ≤ |η| → |η| ≤ 1 / ε → |avH (fun x => lam * m x) b (J + vb m u a 0) (hs lam β m u η) (fun φ => cos (ls r φ)) - C0| ≤ δ ∧ |avH (fun x => lam * m x) b (J + vb m u a 0) (hs lam β m u η) fun φ => sin (ls r φ)| ≤ δ) :
    exp (-(s ^ 2 * vv lam β m / 2)) * |avg (fun x => lam * m x) b (J + vb m u a β) (fun φ => cos (s * Yu lam m u φ + ls r φ)) - C0 * avg (fun x => lam * m x) b (J + vb m u a β) fun φ => cos (s * Yu lam m u φ)|
      ≤ 2 * δ + 2 * (avg (fun x => lam * m x) b (J + vb m u a β) (fun φ => tent ε (Yu lam m u φ)) + 4 * ε ^ 2 * avg (fun x => lam * m x) b (J + vb m u a β) (fun φ => Yu lam m u φ ^ 2) + vv lam β m / ε ^ 2) := by
  have V0 := H.L.V0
  have zp := H.zp
  set l : ι → ℝ := fun x => lam * m x with hl
  set Kb' := J + vb m u a β with hKb
  set Ka := J + vb m u a 0 with hKa
  set v := vv lam β m with hv
  have v0 : 0 < v := by rw [hv]; unfold vv; positivity
  set Y := Yu lam m u with hY
  set R := ls r with hR
  set P := √(2 * π * v) with hP
  have P0 : 0 < P := sqrt_pos.2 (by positivity)
  set n : ℝ → ℝ := fun x => exp (-(x ^ 2 / (2 * v))) with hn
  have n0 : ∀ x, 0 < n x := fun x => exp_pos _
  have mY : Continuous Y := by rw [hY]; unfold Yu ls; fun_prop
  have mR : Continuous R := by rw [hR]; unfold ls; fun_prop
  have w0 : ∀ φ, 0 < weight l b Kb' φ := fun _ => exp_pos _
  have cw : Continuous (weight l b Kb') := by unfold weight site pair; fun_prop
  set k : (ι → ℝ) × ℝ → ℝ := fun p => weight l b Kb' p.1 * n (p.2 - Y p.1) with hk
  have k0 : ∀ p, 0 ≤ k p := fun p => (mul_pos (w0 _) (n0 _)).le
  have ck : Continuous k := by simp only [hk, hn]; fun_prop
  have sh : ∀ φ, ∫ η, n (η - Y φ) = P := fun φ => (integral_sub_right_eq_self n (Y φ)).trans (g_tot v0)
  have inn : ∀ φ, Integrable fun η => n (η - Y φ) := fun φ => (g_int v0).comp_sub_right (Y φ)
  have ik : Integrable k (volume.prod volume) := by
    rw [integrable_prod_iff ck.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun φ => (inn φ).const_mul (weight l b Kb' φ), ?_⟩
    refine ((weight_int (b := b) H.hl Kb').mul_const P).congr (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [← sh φ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun η => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (k0 _)])
  have ks : ∀ φ η, k (φ, η) = n η * (exp (Src.lin (hs lam β m u η) φ) * weight l b Ka φ) := fun φ η => H.shift β0 φ η
  -- the bad set
  set bad : Set ℝ := {η | |η| < ε ∨ 1 / ε < |η|} with hbad
  have mbad : MeasurableSet bad := (measurableSet_lt (f := fun η : ℝ => |η|) (g := fun _ => ε) (by fun_prop) measurable_const).union (measurableSet_lt (f := fun _ => 1 / ε) (g := fun η : ℝ => |η|) measurable_const (by fun_prop))
  set I : ℝ → ℝ := bad.indicator fun _ => 1 with hI
  have I0 : ∀ η, 0 ≤ I η ∧ I η ≤ 1 := fun η => by
    simp only [hI, Set.indicator_apply]; split_ifs <;> constructor <;> norm_num
  have mI : Measurable I := measurable_const.indicator mbad
  set D : (ι → ℝ) × ℝ → ℝ := fun p => cos (s * p.2 + R p.1) - C0 * cos (s * p.2) with hD
  have D2 : ∀ p, |D p| ≤ 2 := fun p => by
    have h1 := abs_cos_le_one (s * p.2 + R p.1)
    have h2 := abs_cos_le_one (s * p.2)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg C00]
    nlinarith [abs_nonneg (cos (s * p.2))]
  have cD : Continuous D := by simp only [hD]; fun_prop
  have iD : Integrable (fun p => D p * k p) (volume.prod volume) := ik.bdd_mul (c := 2) cD.aestronglyMeasurable (ae_of_all _ D2)
  have iB : Integrable (fun p : (ι → ℝ) × ℝ => (2 * δ + 2 * I p.2) * k p) (volume.prod volume) := by
    refine ik.bdd_mul (c := 2 * δ + 2) (((mI.comp measurable_snd).const_mul 2).const_add (2 * δ)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have := I0 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  -- the left side
  have left : ∫ p, D p * k p ∂(volume.prod volume) = P * exp (-(s ^ 2 * v / 2)) * ((∫ φ, cos (s * Y φ + R φ) * weight l b Kb' φ) - C0 * ∫ φ, cos (s * Y φ) * weight l b Kb' φ) := by
    rw [integral_prod _ iD, ← integral_const_mul, ← integral_sub, ← integral_const_mul]
    · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      have h1 := integral_sub_right_eq_self (fun x => D (φ, x + Y φ) * k (φ, x + Y φ)) (Y φ) (μ := volume)
      simp only [sub_add_cancel] at h1
      rw [h1]
      have e : ∀ x : ℝ, D (φ, x + Y φ) * k (φ, x + Y φ) = weight l b Kb' φ * (cos (s * x + (s * Y φ + R φ)) * n x) - C0 * weight l b Kb' φ * (cos (s * x + s * Y φ) * n x) := fun x => by
        simp only [hD, hk, add_sub_cancel_right]
        rw [show s * (x + Y φ) + R φ = s * x + (s * Y φ + R φ) by ring, show s * (x + Y φ) = s * x + s * Y φ by ring]; ring
      have ii : ∀ r : ℝ, Integrable fun x : ℝ => cos (s * x + r) * n x := fun r => (g_int v0).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => abs_cos_le_one _)
      simp only [e]
      rw [integral_sub ((ii _).const_mul _) ((ii _).const_mul _), integral_const_mul, integral_const_mul, g_cos v0, g_cos v0]; ring
    · exact (weight_int (b := b) H.hl Kb').bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => abs_cos_le_one _)
    · exact ((weight_int (b := b) H.hl Kb').bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => abs_cos_le_one _)).const_mul _
  -- the bound, source by source
  have mid : |∫ p, D p * k p ∂(volume.prod volume)| ≤ ∫ p, (2 * δ + 2 * I p.2) * k p ∂(volume.prod volume) := by
    rw [integral_prod_symm _ iD, integral_prod_symm _ iB, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le iB.integral_prod_right (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs]
    set h := hs lam β m u η with hh
    have j : ∀ {p : (ι → ℝ) → ℝ}, Tame p → Integrable fun φ => p φ * (exp (Src.lin h φ) * weight l b Ka φ) := fun hp => by
      have := Zs_int (b := b) (K := Ka) (h := h) H.hl hp 1
      simpa only [one_mul, mul_assoc] using this
    have Z : 0 < ZH l b Ka h := ZH_pos H.hl h
    have av : ∀ p, ∫ φ, p φ * (exp (Src.lin h φ) * weight l b Ka φ) = ZH l b Ka h * avH l b Ka h p := fun p => by
      have e1 : Zs l b Ka h p 1 = ∫ φ, p φ * (exp (Src.lin h φ) * weight l b Ka φ) := by unfold Zs; simp only [one_mul, mul_assoc]
      have e2 : Zs l b Ka h (fun _ => 1) 1 = ZH l b Ka h := by unfold Zs ZH; simp only [one_mul]
      unfold avH; rw [e1, e2, mul_div_cancel₀ _ Z.ne']
    have Tc : Tame fun φ => cos (R φ) := ⟨by fun_prop, 1, 0, zero_le_one, fun φ => by simpa using abs_cos_le_one _⟩
    have Ts : Tame fun φ => sin (R φ) := ⟨by fun_prop, 1, 0, zero_le_one, fun φ => by simpa using abs_sin_le_one _⟩
    have t1 := Tame.const (ι := ι) 1
    have av1 : ∫ φ, 1 * (exp (Src.lin h φ) * weight l b Ka φ) = ZH l b Ka h := by unfold ZH; simp only [one_mul]
    by_cases hb : η ∈ bad
    · have I1 : I η = 1 := by simp only [hI, Set.indicator_of_mem hb]
      rw [← Real.norm_eq_abs]
      have jk : Integrable fun φ => k (φ, η) := by
        simp only [ks]; have := (j t1).const_mul (n η); simpa only [one_mul] using this
      refine norm_integral_le_of_norm_le (jk.const_mul (2 * δ + 2 * I η)) (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (k0 _), I1]
      exact mul_le_mul_of_nonneg_right ((D2 _).trans (by linarith)) (k0 _)
    · have I1 : I η = 0 := by simp only [hI, Set.indicator_of_notMem hb]
      have hb' : ε ≤ |η| ∧ |η| ≤ 1 / ε := by simpa [hbad, not_or, not_lt] using hb
      obtain ⟨c1, c2⟩ := hc η hb'.1 hb'.2
      have e1 : ∀ φ, D (φ, η) * k (φ, η) = n η * cos (s * η) * (cos (R φ) * (exp (Src.lin h φ) * weight l b Ka φ)) + -(n η * sin (s * η)) * (sin (R φ) * (exp (Src.lin h φ) * weight l b Ka φ)) + -(n η * C0 * cos (s * η)) * (1 * (exp (Src.lin h φ) * weight l b Ka φ)) := fun φ => by
        rw [ks]; simp only [hD, cos_add]; ring
      have e2 : ∀ φ, (2 * δ + 2 * I η) * k (φ, η) = 2 * δ * n η * (1 * (exp (Src.lin h φ) * weight l b Ka φ)) := fun φ => by rw [ks, I1]; ring
      have I3 := (int3 (j Tc) (j Ts) (j t1) (n η * cos (s * η)) (-(n η * sin (s * η))) (-(n η * C0 * cos (s * η)))).2
      have I5 : ∫ φ, (2 * δ + 2 * I η) * k (φ, η) = 2 * δ * n η * ZH l b Ka h := by
        rw [integral_congr_ae (ae_of_all _ e2), integral_const_mul, av1]
      have I4 : ∫ φ, D (φ, η) * k (φ, η) = _ := (integral_congr_ae (ae_of_all _ e1)).trans I3
      rw [I4, I5, av, av, av1]
      have q : n η * cos (s * η) * (ZH l b Ka h * avH l b Ka h fun φ => cos (R φ)) + -(n η * sin (s * η)) * (ZH l b Ka h * avH l b Ka h fun φ => sin (R φ)) + -(n η * C0 * cos (s * η)) * ZH l b Ka h
          = n η * ZH l b Ka h * (cos (s * η) * (avH l b Ka h (fun φ => cos (R φ)) - C0) - sin (s * η) * avH l b Ka h fun φ => sin (R φ)) := by ring
      rw [q, abs_mul, abs_of_pos (mul_pos (n0 η) Z)]
      have h1 : |cos (s * η) * (avH l b Ka h (fun φ => cos (R φ)) - C0) - sin (s * η) * avH l b Ka h fun φ => sin (R φ)| ≤ 2 * δ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul (abs_cos_le_one (s * η)) c1 (abs_nonneg _) zero_le_one
        have := mul_le_mul (abs_sin_le_one (s * η)) c2 (abs_nonneg _) zero_le_one
        linarith
      calc _ ≤ n η * ZH l b Ka h * (2 * δ) := mul_le_mul_of_nonneg_left h1 (mul_pos (n0 η) Z).le
        _ = _ := by ring
  -- the bad set has a small weight
  have T1 : Tame fun φ => tent ε (Y φ) := ⟨by fun_prop, 1, 0, zero_le_one, fun φ => by simpa [abs_of_nonneg (tent_nn ε (Y φ)).1] using (tent_nn ε (Y φ)).2⟩
  have TY : Tame Y := by
    have := ((Tame.const (zz lam / ∑ x, m x)).mul (ls_tame (mu m u)))
    have e : Y = fun φ => zz lam / (∑ x, m x) * ls (mu m u) φ := by ext φ; rw [hY]; unfold Yu; ring
    rw [e]; exact this
  have T2 := npow_tame TY 2
  have right : ∫ p, (2 * δ + 2 * I p.2) * k p ∂(volume.prod volume) ≤ ∫ φ, (P * (2 * δ + 2 * (v / ε ^ 2)) * (1 * weight l b Kb' φ) + 2 * P * (tent ε (Y φ) * weight l b Kb' φ) + 8 * ε ^ 2 * P * (Y φ ^ 2 * weight l b Kb' φ)) := by
    rw [integral_prod _ iB]
    refine integral_mono iB.integral_prod_left (int3 (tame_int (b := b) H.hl Kb' (Tame.const 1)) (tame_int (b := b) H.hl Kb' T1) (tame_int (b := b) H.hl Kb' T2) _ _ _).1 fun φ => ?_
    have pt : ∀ x : ℝ, I (x + Y φ) ≤ tent ε (Y φ) + 4 * ε ^ 2 * Y φ ^ 2 + x ^ 2 / ε ^ 2 := fun x => by
      have t0 := tent_nn ε (Y φ)
      have y0 : 0 ≤ 4 * ε ^ 2 * Y φ ^ 2 := by positivity
      have x0 : 0 ≤ x ^ 2 / ε ^ 2 := by positivity
      by_cases hb : x + Y φ ∈ bad
      · refine (I0 _).2.trans ?_
        by_cases hx : ε ≤ |x|
        · have : 1 ≤ x ^ 2 / ε ^ 2 := by rw [one_le_div (by positivity), ← sq_abs x]; exact pow_le_pow_left₀ ε0.le hx 2
          linarith [t0.1]
        · rw [not_le] at hx
          rcases hb with hb | hb
          · have h1 : |Y φ| ≤ 2 * ε := by
              have := abs_sub (x + Y φ) x
              rw [add_sub_cancel_left] at this; linarith
            have h2 : tent ε (Y φ) = 1 := by
              have : |Y φ| / ε ≤ 2 := by rw [div_le_iff₀ ε0]; exact h1
              unfold tent; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            linarith
          · have h1 : 1 / (2 * ε) ≤ |Y φ| := by
              have := abs_add_le x (Y φ)
              have h3 : 1 / ε = 2 * (1 / (2 * ε)) := by field_simp
              have h4 : 1 ≤ 1 / (2 * ε) := by rw [one_le_div (by positivity)]; linarith
              linarith
            have h2 : 1 ≤ 4 * ε ^ 2 * Y φ ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) h1 2
              rw [sq_abs] at this
              calc (1 : ℝ) = 4 * ε ^ 2 * (1 / (2 * ε)) ^ 2 := by field_simp; norm_num
                _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
            linarith [t0.1]
      · have : I (x + Y φ) = 0 := by simp only [hI, Set.indicator_of_notMem hb]
        rw [this]; linarith [t0.1]
    have h1 := integral_sub_right_eq_self (fun x => (2 * δ + 2 * I (x + Y φ)) * k (φ, x + Y φ)) (Y φ) (μ := volume)
    simp only [sub_add_cancel] at h1
    dsimp only
    rw [h1]
    simp only [hk, add_sub_cancel_right]
    set T := tent ε (Y φ) + 4 * ε ^ 2 * Y φ ^ 2 with hT
    have i3 : Integrable fun x : ℝ => weight l b Kb' φ * ((2 * δ + 2 * T) * n x + 2 / ε ^ 2 * (x ^ 2 * n x)) := (((g_int v0).const_mul _).add ((g_sq v0).1.const_mul _)).const_mul _
    have i4 : Integrable fun x : ℝ => (2 * δ + 2 * I (x + Y φ)) * (weight l b Kb' φ * n x) := by
      refine ((g_int v0).const_mul (weight l b Kb' φ)).bdd_mul (c := 2 * δ + 2) (((mI.comp (measurable_id.add_const (Y φ))).const_mul 2).const_add (2 * δ)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      have := I0 (p + Y φ)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    refine (integral_mono i4 i3 fun x => ?_).trans (le_of_eq ?_)
    · have h2 := mul_le_mul_of_nonneg_left (pt x) (mul_pos (w0 φ) (n0 x)).le
      dsimp only
      have : weight l b Kb' φ * ((2 * δ + 2 * T) * n x + 2 / ε ^ 2 * (x ^ 2 * n x)) = 2 * δ * (weight l b Kb' φ * n x) + 2 * (weight l b Kb' φ * n x * (T + x ^ 2 / ε ^ 2)) := by ring
      rw [this]; linarith
    · have h3 := integral_add ((g_int v0).const_mul (2 * δ + 2 * T)) ((g_sq v0).1.const_mul (2 / ε ^ 2))
      rw [integral_const_mul]
      refine (congrArg _ (h3.trans (congrArg₂ _ (integral_const_mul _ _) (integral_const_mul _ _)))).trans ?_
      rw [g_tot v0, (g_sq v0).2]; simp only [hT, one_mul]; ring
  -- normalisation
  set Z := ∫ φ, weight l b Kb' φ with hZ
  have Zp : 0 < Z := part_pos H.hl _
  have tot := mid.trans right
  have sp := (int3 (tame_int (b := b) H.hl Kb' (Tame.const 1)) (tame_int (b := b) H.hl Kb' T1) (tame_int (b := b) H.hl Kb' T2) (P * (2 * δ + 2 * (v / ε ^ 2))) (2 * P) (8 * ε ^ 2 * P)).2
  have o1 : ∫ φ, 1 * weight l b Kb' φ = Z := by simp only [one_mul]; rfl
  rw [o1] at sp
  rw [left, sp, abs_mul, abs_of_pos (mul_pos P0 (exp_pos _))] at tot
  have na : ∀ p, avg l b Kb' p = (∫ φ, p φ * weight l b Kb' φ) / Z := fun p => rfl
  rw [na, na, na, na, ← mul_div_assoc C0, ← sub_div, abs_div, abs_of_pos Zp]
  set a1 := |(∫ φ, cos (s * Y φ + R φ) * weight l b Kb' φ) - C0 * ∫ φ, cos (s * Y φ) * weight l b Kb' φ|
  set a2 := ∫ φ, tent ε (Y φ) * weight l b Kb' φ
  set a3 := ∫ φ, Y φ ^ 2 * weight l b Kb' φ
  have h : P * (exp (-(s ^ 2 * v / 2)) * a1) ≤ P * ((2 * δ + 2 * (v / ε ^ 2)) * Z + 2 * a2 + 8 * ε ^ 2 * a3) := by linarith
  have h := le_of_mul_le_mul_left h P0
  rw [← mul_div_assoc, div_le_iff₀ Zp]
  refine h.trans (le_of_eq ?_)
  field_simp; ring

end Bs
end DSTriviality.Light1
