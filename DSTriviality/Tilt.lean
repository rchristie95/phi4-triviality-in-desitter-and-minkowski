import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp

/-!
# Tilted probability measures

`tm W t f` is the mean of `f` in the measure proportional to `exp(-t W) P`.  The main result bounds a tilted mean by
variances along the tilt, including the self-consistent step (iv) in the proof of Theorem 4.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Mean of `f` in the measure proportional to `exp(-t W) P`. -/
noncomputable def tm (P : Measure Ω) (W : Ω → ℝ) (t : ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ ω, f ω * exp (-(t * W ω)) ∂P) / ∫ ω, exp (-(t * W ω)) ∂P

/-- Covariance in the tilted measure. -/
noncomputable def tcov (P : Measure Ω) (W : Ω → ℝ) (t : ℝ) (f g : Ω → ℝ) : ℝ :=
  tm P W t (fun ω => f ω * g ω) - tm P W t f * tm P W t g

section tilt
variable {W : Ω → ℝ} {C : ℝ} (mW : Measurable W) (low : ∀ ω, -C ≤ W ω) (hC : 0 ≤ C)
include mW low hC

lemma tilt_le {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ω : Ω) : exp (-(t * W ω)) ≤ exp C := by
  refine exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_left (low ω) ht.1, mul_le_mul_of_nonneg_right ht.2 hC]

lemma tilted_int {f : Ω → ℝ} (hf : Integrable f P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun ω => f ω * exp (-(t * W ω))) P := by
  refine (hf.norm.mul_const (exp C)).mono' (hf.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (tilt_le mW low hC ht ω) (norm_nonneg _)

lemma tilt_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < ∫ ω, exp (-(t * W ω)) ∂P :=
  integral_exp_pos (by simpa using tilted_int (P := P) mW low hC (integrable_const (1:ℝ)) ht)

lemma tm_add {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tm P W t (fun ω => f ω + g ω) = tm P W t f + tm P W t g := by
  simp only [tm, add_mul]
  rw [integral_add (tilted_int mW low hC hf ht) (tilted_int mW low hC hg ht), add_div]

omit mW low hC [IsProbabilityMeasure P] in
lemma tm_const_mul (a : ℝ) (f : Ω → ℝ) (t : ℝ) : tm P W t (fun ω => a * f ω) = a * tm P W t f := by
  simp only [tm, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

lemma tm_one {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : tm P W t (fun _ => 1) = 1 := by
  simp only [tm, one_mul]
  exact div_self (tilt_pos mW low hC ht).ne'

lemma tm_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ tm P W t f :=
  div_nonneg (integral_nonneg fun ω => mul_nonneg (hf ω) (exp_pos _).le) (tilt_pos mW low hC ht).le

/-- Cauchy--Schwarz in the tilted measure. -/
lemma tcov_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tcov P W t f g ^ 2 ≤ tcov P W t f f * tcov P W t g g := by
  have f1 : Integrable f P := hf.integrable (by norm_num)
  have g1 : Integrable g P := hg.integrable (by norm_num)
  have ff : Integrable (fun ω => f ω * f ω) P := hf.integrable_mul hf
  have gg : Integrable (fun ω => g ω * g ω) P := hg.integrable_mul hg
  have fg : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  set a := tm P W t f with ha
  set b := tm P W t g with hb
  have q : ∀ x : ℝ, 0 ≤ tcov P W t g g * (x * x) + 2 * tcov P W t f g * x + tcov P W t f f := fun x => by
    have nn := tm_nonneg (P := P) mW low hC (f := fun ω => (f ω - a + x * (g ω - b)) ^ 2) (fun ω => sq_nonneg _) ht
    have e : (fun ω => (f ω - a + x * (g ω - b)) ^ 2) = fun ω => (f ω * f ω + (x * x * (g ω * g ω) + 2 * x * (f ω * g ω)))
        + (-(2 * (a + x * b)) * f ω + (-(2 * x * (a + x * b)) * g ω + (a + x * b) ^ 2 * 1)) := by
      ext ω; ring
    have i1 : Integrable (fun ω => x * x * (g ω * g ω) + 2 * x * (f ω * g ω)) P :=
      (gg.const_mul (x * x)).add (fg.const_mul (2 * x))
    have i2 : Integrable (fun ω => -(2 * x * (a + x * b)) * g ω + (a + x * b) ^ 2 * 1) P :=
      (g1.const_mul (-(2 * x * (a + x * b)))).add ((integrable_const (1:ℝ) (μ := P)).const_mul ((a + x * b) ^ 2))
    rw [e, tm_add mW low hC (f := fun ω => f ω * f ω + (x * x * (g ω * g ω) + 2 * x * (f ω * g ω)))
        (g := fun ω => -(2 * (a + x * b)) * f ω + (-(2 * x * (a + x * b)) * g ω + (a + x * b) ^ 2 * 1))
        (ff.add i1) ((f1.const_mul _).add i2) ht, tm_add mW low hC ff i1 ht,
      tm_add mW low hC (gg.const_mul _) (fg.const_mul _) ht, tm_add mW low hC (f1.const_mul _) i2 ht,
      tm_add mW low hC (g1.const_mul _) ((integrable_const (1:ℝ)).const_mul _) ht,
      tm_const_mul, tm_const_mul, tm_const_mul, tm_const_mul, tm_const_mul, tm_one mW low hC ht, ← ha, ← hb] at nn
    unfold tcov
    rw [← ha, ← hb]
    linarith
  have := discrim_le_zero q
  unfold discrim at this
  linarith

/-- Variances are nonnegative. -/
lemma tcov_self_nonneg {f : Ω → ℝ} (hf : MemLp f 2 P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ tcov P W t f f := by
  have : tcov P W t f f = tm P W t (fun ω => (f ω - tm P W t f) ^ 2) := by
    have i1 := hf.integrable (one_le_two)
    have i2 : Integrable (fun ω => f ω * f ω) P := hf.integrable_mul hf
    have e2 : (fun ω => (f ω - tm P W t f) ^ 2)
        = fun ω => f ω * f ω + (-(2 * tm P W t f) * f ω + tm P W t f ^ 2 * 1) := by ext ω; ring
    rw [e2, tm_add mW low hC (g := fun ω => -(2 * tm P W t f) * f ω + tm P W t f ^ 2 * 1) i2
        ((i1.const_mul _).add ((integrable_const (1:ℝ)).const_mul _)) ht,
      tm_add mW low hC (i1.const_mul _) ((integrable_const (1:ℝ)).const_mul _) ht, tm_const_mul, tm_const_mul,
      tm_one mW low hC ht]
    unfold tcov; ring
  rw [this]; exact tm_nonneg mW low hC (fun ω => sq_nonneg _) ht

lemma tcov_lin {u v k : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (hk : MemLp k 2 P) (x y : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tcov P W t (fun ω => x * u ω + y * v ω) k = x * tcov P W t u k + y * tcov P W t v k := by
  have uk : Integrable (fun ω => u ω * k ω) P := hu.integrable_mul hk
  have vk : Integrable (fun ω => v ω * k ω) P := hv.integrable_mul hk
  have e : (fun ω => (x * u ω + y * v ω) * k ω) = fun ω => x * (u ω * k ω) + y * (v ω * k ω) := by ext ω; ring
  have A := tm_add (P := P) (f := fun ω => x * (u ω * k ω)) (g := fun ω => y * (v ω * k ω)) mW low hC
    (uk.const_mul x) (vk.const_mul y) ht
  have B := tm_add (P := P) (f := fun ω => x * u ω) (g := fun ω => y * v ω) mW low hC
    ((hu.integrable one_le_two).const_mul x) ((hv.integrable one_le_two).const_mul y) ht
  unfold tcov
  rw [e, A, B]
  simp only [tm_const_mul]
  ring

omit mW low hC [IsProbabilityMeasure P] in
lemma tcov_comm (u v : Ω → ℝ) (t : ℝ) : tcov P W t u v = tcov P W t v u := by
  unfold tcov; simp only [mul_comm]

lemma tcov_mix {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tcov P W t (fun ω => x * u ω + y * v ω) (fun ω => x * u ω + y * v ω)
      = x ^ 2 * tcov P W t u u + 2 * x * y * tcov P W t u v + y ^ 2 * tcov P W t v v := by
  have huv : MemLp (fun ω => x * u ω + y * v ω) 2 P := (hu.const_mul x).add (hv.const_mul y)
  rw [tcov_lin mW low hC hu hv huv x y ht, tcov_comm u, tcov_comm v, tcov_lin mW low hC hu hv hu x y ht,
    tcov_lin mW low hC hu hv hv x y ht, tcov_comm v u]
  ring

/-- `Var(a f + b g + c h) ≤ 3 (a² Var f + b² Var g + c² Var h)`. -/
lemma tcov_sum3 {f g h : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) (a b c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tcov P W t (fun ω => a * f ω + b * g ω + c * h ω) (fun ω => a * f ω + b * g ω + c * h ω)
      ≤ 3 * (a ^ 2 * tcov P W t f f + b ^ 2 * tcov P W t g g + c ^ 2 * tcov P W t h h) := by
  have nn := fun {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (x y : ℝ) =>
    (tcov_mix mW low hC hu hv x y ht) ▸
      tcov_self_nonneg mW low hC (f := fun ω => x * u ω + y * v ω) ((hu.const_mul x).add (hv.const_mul y)) ht
  have d1 := nn hf hg a (-b)
  have d2 := nn hf hh a (-c)
  have d3 := nn hg hh b (-c)
  have hfg : MemLp (fun ω => a * f ω + b * g ω) 2 P := (hf.const_mul a).add (hg.const_mul b)
  have full := tcov_mix mW low hC hfg hh 1 c ht
  simp only [one_mul] at full
  rw [full, tcov_mix mW low hC hf hg a b ht, tcov_lin mW low hC hf hg hh a b ht]
  linarith

lemma num_continuousOn {f : Ω → ℝ} (hf : Integrable f P) :
    ContinuousOn (fun t => ∫ ω, f ω * exp (-(t * W ω)) ∂P) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun ω => ‖f ω‖ * exp C) (fun t ht => (tilted_int mW low hC hf ht).aestronglyMeasurable)
    (fun t ht => ae_of_all _ fun ω => ?_) (hf.norm.mul_const _) (ae_of_all _ fun ω => by fun_prop)
  rw [norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (tilt_le mW low hC ht ω) (norm_nonneg _)

lemma num_deriv {f : Ω → ℝ} (hf : Integrable f P) (hfW : Integrable (fun ω => f ω * W ω) P) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ ω, f ω * exp (-(t * W ω)) ∂P) (-∫ ω, f ω * W ω * exp (-(t * W ω)) ∂P) t := by
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t ω => f ω * exp (-(t * W ω)))
    (F' := fun t ω => -(f ω * W ω * exp (-(t * W ω)))) (bound := fun ω => ‖f ω * W ω‖ * exp C)
    (Ioo_mem_nhds ht.1 ht.2) (Eventually.of_forall fun s => hf.aestronglyMeasurable.mul (by fun_prop))
    (tilted_int mW low hC hf ⟨ht.1.le, ht.2.le⟩) (hfW.aestronglyMeasurable.mul (by fun_prop)).neg
    (ae_of_all _ fun ω s hs => ?_) (hfW.norm.mul_const _) (ae_of_all _ fun ω s _ => ?_)).2
  · rw [norm_neg, norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (tilt_le mW low hC ⟨hs.1.le, hs.2.le⟩ ω) (norm_nonneg _)
  · have h : HasDerivAt (fun s => -(s * W ω)) (-W ω) s := by
      exact ((hasDerivAt_id s).mul_const (W ω)).neg.congr_deriv (by simp)
    exact (h.exp.const_mul (f ω)).congr_deriv (by ring)

/-- `∂_t ⟨f⟩_t = -Cov_t(f, W)`. -/
lemma tm_deriv {f : Ω → ℝ} (hf : MemLp f 2 P) (hW : MemLp W 2 P) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => tm P W t f) (-tcov P W t f W) t := by
  have h1 := num_deriv (P := P) mW low hC (hf.integrable (by norm_num)) (hf.integrable_mul hW) ht
  have h2 := num_deriv (P := P) mW low hC (integrable_const (1:ℝ))
    (by simpa using hW.integrable (by norm_num)) ht
  simp only [one_mul] at h2
  have Z := (tilt_pos (P := P) mW low hC ⟨ht.1.le, ht.2.le⟩).ne'
  refine (h1.div h2 Z).congr_deriv ?_
  unfold tcov tm
  generalize (∫ ω, exp (-(t * W ω)) ∂P) = z at Z ⊢
  generalize (∫ ω, f ω * W ω * exp (-(t * W ω)) ∂P) = a
  generalize (∫ ω, f ω * exp (-(t * W ω)) ∂P) = c
  generalize (∫ ω, W ω * exp (-(t * W ω)) ∂P) = d
  field_simp
  ring

/-- A mean that vanishes without the tilt is controlled by variances along the tilt. -/
lemma tm_sq_le {f : Ω → ℝ} (hf : MemLp f 2 P) (hW : MemLp W 2 P) (f0 : ∫ ω, f ω ∂P = 0) {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (vf : ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P W t f f ≤ A) (vW : ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P W t W W ≤ v) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, tm P W t f ^ 2 ≤ A * v := by
  intro t ht
  have z : tm P W 0 f = 0 := by simp [tm, f0]
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, z]; simpa using mul_nonneg hA hv
  have c : ContinuousOn (fun t => tm P W t f) (Set.Icc 0 1) := by
    have c2 := num_continuousOn (P := P) mW low hC (integrable_const (1:ℝ))
    simp only [one_mul] at c2
    exact (num_continuousOn mW low hC (hf.integrable (by norm_num))).div c2 fun s hs => (tilt_pos mW low hC hs).ne'
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope (fun t => tm P W t f) (fun t => -tcov P W t f W) h0
    (c.mono (Set.Icc_subset_Icc_right ht.2)) fun s hs => tm_deriv mW low hC hf hW ⟨hs.1, hs.2.trans_le ht.2⟩
  have hsI : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩
  have e' : tm P W t f = -tcov P W s f W * t := by
    rw [e, z]; field_simp; ring
  have cs := tcov_sq_le (P := P) mW low hC hf hW hsI
  have vWs : 0 ≤ tcov P W s W W := tcov_self_nonneg mW low hC hW hsI
  have b : tcov P W s f W ^ 2 ≤ A * v := cs.trans (mul_le_mul (vf s hsI) (vW s hsI) vWs hA)
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  rw [e', mul_pow, neg_sq]
  exact (mul_le_of_le_one_right (sq_nonneg _) t2).trans b

/-- **Step (iv) of Theorem 4.**  The variance of `W` refers to the squared mean of `f`, which is in turn controlled by the
variance of `W`.  If the feedback is at most one half, the variance is at most twice the rest. -/
theorem self_consistent {f : Ω → ℝ} (hf : MemLp f 2 P) (hW : MemLp W 2 P) (f0 : ∫ ω, f ω ∂P = 0) {A D E : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E) (small : E * A ≤ 1 / 2)
    (vf : ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P W t f f ≤ A)
    (vW : ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P W t W W ≤ D + E * tm P W t f ^ 2) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P W t W W ≤ 2 * D := by
  have c : ContinuousOn (fun t => tm P W t f ^ 2) (Set.Icc 0 1) := by
    have c2 := num_continuousOn (P := P) mW low hC (integrable_const (1:ℝ))
    simp only [one_mul] at c2
    exact ((num_continuousOn mW low hC (hf.integrable (by norm_num))).div c2 fun s hs => (tilt_pos mW low hC hs).ne').pow 2
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (zero_le_one (α := ℝ))) c
  set m := tm P W s f ^ 2 with hm
  have m0 : 0 ≤ m := sq_nonneg _
  have hmax' : ∀ t ∈ Set.Icc (0:ℝ) 1, tm P W t f ^ 2 ≤ m := fun t ht => hmax ht
  have vW' : ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P W t W W ≤ D + E * m := fun t ht =>
    (vW t ht).trans (by have := mul_le_mul_of_nonneg_left (hmax' t ht) hE; linarith)
  have b := tm_sq_le (P := P) mW low hC hf hW f0 hA (by positivity : 0 ≤ D + E * m) vf vW' s hs
  rw [← hm] at b
  -- `m ≤ A D + (E A) m ≤ A D + m / 2`
  have b2 : m ≤ 2 * (A * D) := by nlinarith [mul_le_mul_of_nonneg_right small m0]
  intro t ht
  refine (vW' t ht).trans ?_
  have : E * m ≤ D := by
    calc E * m ≤ E * (2 * (A * D)) := mul_le_mul_of_nonneg_left b2 hE
      _ = (E * A) * (2 * D) := by ring
      _ ≤ 1 / 2 * (2 * D) := by gcongr
      _ = D := by ring
  linarith

end tilt

end DSTriviality
