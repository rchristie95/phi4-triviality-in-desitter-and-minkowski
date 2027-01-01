import RealTime.AdsTDefs
import DSTriviality.OSGauss

/-!
# Test functions on the half-space, and the algebra of covariances

Auxiliary lemmas for `AdsTOS.lean`.
-/

open Filter Topology Complex
open scoped ComplexOrder Matrix
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-! ### Values -/

@[simp] lemma add_val (f g : HTest) (y) : (f + g).1 y = f.1 y + g.1 y := rfl
@[simp] lemma sub_val (f g : HTest) (y) : (f - g).1 y = f.1 y - g.1 y := rfl
@[simp] lemma smul_val (c : ℝ) (f : HTest) (y) : (c • f).1 y = c * f.1 y := rfl
@[simp] lemma zero_val (y) : (0 : HTest).1 y = 0 := rfl
@[simp] lemma move_val (f : HTest) (e) (h) (y) : (move f e h).1 y = f.1 (e y) := rfl
@[simp] lemma slide_val (b) (f : HTest) (y) : (slide b f).1 y = f.1 (y - hvec b) := rfl

lemma ext_val {f g : HTest} (h : ∀ y, f.1 y = g.1 y) : f = g := Subtype.ext (CompactlySupportedContinuousMap.ext h)

lemma trefl_val (f : HTest) (y : Fin 4 → ℝ) : (trefl f).1 y = f.1 (Function.update y 0 (-y 0)) := refl_apply f.1 y

lemma dil_val (p : ℕ) (t : ℝ) (f : HTest) (y : Fin 4 → ℝ) : (dil p t f).1 y = Real.exp (-(p * t)) * f.1 (Real.exp (-t) • y) := rfl

lemma hvec_add (a b : Fin 3 → ℝ) : hvec (a + b) = hvec a + hvec b := by
  ext i; fin_cases i <;> simp [hvec]

lemma hvec_smul (c : ℝ) (a : Fin 3 → ℝ) : hvec (c • a) = c • hvec a := by
  ext i; fin_cases i <;> simp [hvec]

@[simp] lemma hvec_zero : hvec 0 = 0 := by ext i; fin_cases i <;> simp [hvec]

@[simp] lemma hvec_time (a : Fin 3 → ℝ) : hvec a 0 = a 0 := rfl
@[simp] lemma hvec_three (a : Fin 3 → ℝ) : hvec a 3 = 0 := rfl

lemma hvec_cont : Continuous hvec := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [hvec] <;> simp <;> fun_prop

lemma hvec_norm (a : Fin 3 → ℝ) : ‖hvec a‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i
  · exact norm_le_pi_norm a 0
  · exact norm_le_pi_norm a 1
  · exact norm_le_pi_norm a 2
  · change ‖(0 : ℝ)‖ ≤ _; simp

lemma slide_slide (a b : Fin 3 → ℝ) (f : HTest) : slide a (slide b f) = slide (a + b) f := ext_val fun y => by
  simp only [slide_val, hvec_add]; congr 1; abel

@[simp] lemma slide_zero (f : HTest) : slide 0 f = f := ext_val fun y => by simp

lemma trefl_trefl (f : HTest) : trefl (trefl f) = f := Subtype.ext (refl_refl f.1)
lemma trefl_add (f g : HTest) : trefl (f + g) = trefl f + trefl g := rfl
lemma trefl_smul (c : ℝ) (f : HTest) : trefl (c • f) = c • trefl f := rfl

lemma tvec_add (s t : ℝ) : tvec (s + t) = tvec s + tvec t := Pi.single_add (f := fun _ : Fin 3 => ℝ) 0 s t
@[simp] lemma tvec_zero : tvec 0 = 0 := Pi.single_zero 0
@[simp] lemma tvec_self (t : ℝ) : tvec t 0 = t := Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) 0 t
lemma tvec_neg (t : ℝ) : tvec t + tvec (-t) = 0 := by rw [← tvec_add, add_neg_cancel, tvec_zero]
lemma tvec_smul (c t : ℝ) : c • tvec t = tvec (c * t) := by
  ext i; by_cases h : i = 0
  · subst h; simp
  · simp [tvec, Pi.single_eq_of_ne h]
lemma tvec_cont : Continuous tvec := continuous_single (A := fun _ : Fin 3 => ℝ) 0

lemma trefl_slide_time (t : ℝ) (f : HTest) : trefl (slide (tvec t) f) = slide (tvec (-t)) (trefl f) := ext_val fun y => by
  simp only [trefl_val, slide_val]
  congr 1; ext i
  fin_cases i <;> simp [hvec, tvec, Matrix.vecHead, Matrix.vecTail]; ring

lemma trefl_slide_space {a : Fin 3 → ℝ} (ha : a 0 = 0) (f : HTest) : trefl (slide a f) = slide a (trefl f) := ext_val fun y => by
  simp only [trefl_val, slide_val]
  congr 1; ext i
  fin_cases i <;> simp [hvec, ha, Matrix.vecHead, Matrix.vecTail]

lemma pos_slide {a : Fin 3 → ℝ} (ha : 0 ≤ a 0) {f : HTest} (h : PosT f) : PosT (slide a f) := fun y hy => by
  have : 0 < y 0 - a 0 := h _ hy
  linarith

lemma posT_zero : PosT 0 := fun _ h => absurd rfl h
lemma posT_add {f g : HTest} (hf : PosT f) (hg : PosT g) : PosT (f + g) := pos_add hf hg
lemma posT_smul (c : ℝ) {f : HTest} (hf : PosT f) : PosT (c • f) := pos_smul c hf

/-! ### Dilatations of test functions -/

lemma dil_dil (p : ℕ) (s t : ℝ) (f : HTest) : dil p s (dil p t f) = dil p (s + t) f := ext_val fun y => by
  simp only [dil_val, smul_smul, ← mul_assoc, ← Real.exp_add]
  congr 2
  · ring_nf
  · congr 2; ring

@[simp] lemma dil_zero (p : ℕ) (f : HTest) : dil p 0 f = f := ext_val fun y => by simp [dil_val]

lemma dil_add (p : ℕ) (t : ℝ) (f g : HTest) : dil p t (f + g) = dil p t f + dil p t g := ext_val fun y => by
  simp only [dil_val, add_val, mul_add]

lemma trefl_dil (p : ℕ) (t : ℝ) (f : HTest) : trefl (dil p t f) = dil p t (trefl f) := ext_val fun y => by
  simp only [trefl_val, dil_val]
  congr 2; ext i
  by_cases h : i = 0
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma dil_slide (p : ℕ) (t : ℝ) (a : Fin 3 → ℝ) (f : HTest) : dil p t (slide a f) = slide (Real.exp t • a) (dil p t f) := ext_val fun y => by
  simp only [dil_val, slide_val, hvec_smul, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

lemma pos_dil (p : ℕ) (t : ℝ) {f : HTest} (h : PosT f) : PosT (dil p t f) := fun y hy => by
  have : 0 < Real.exp (-t) * y 0 := h _ (right_ne_zero_of_mul hy)
  exact pos_of_mul_pos_right this (Real.exp_pos _).le

/-! ### Supports -/

/-- `f` is supported in the compact set `‖y‖ ≤ r`, `y₃ ≥ 1/r`. -/
def Sup (r : ℝ) (f : HTest) : Prop := ∀ y, f.1 y ≠ 0 → ‖y‖ ≤ r ∧ 1 / r ≤ y 3

lemma Sup.mono {r s : ℝ} (r0 : 0 < r) (h : r ≤ s) {f : HTest} (hf : Sup r f) : Sup s f := fun y hy =>
  ⟨(hf y hy).1.trans h, (one_div_le_one_div_of_le r0 h).trans (hf y hy).2⟩

lemma exists_sup (f : HTest) : ∃ r : ℝ, 0 < r ∧ Sup r f := by
  obtain ⟨r, r0, h⟩ := supp_ball f.1
  have K := f.1.hasCompactSupport
  obtain ⟨δ, d0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ tsupport f.1, δ ≤ y 3 := by
    rcases (tsupport f.1).eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, by simp [e]⟩
    · obtain ⟨y, hy, m⟩ := K.isCompact.exists_isMinOn ne (continuous_apply (3 : Fin 4)).continuousOn
      exact ⟨y 3, f.2 hy, fun z hz => m hz⟩
  refine ⟨max (r + 1) (1 / δ), lt_max_of_lt_left (by linarith), fun y hy => ⟨(h y hy).trans ((by linarith : r ≤ r + 1).trans (le_max_left _ _)), ?_⟩⟩
  refine (one_div_le_of_neg_or_pos ?_).trans (hδ y (subset_tsupport _ hy))
  exact ⟨d0, le_max_right _ _⟩
where
  one_div_le_of_neg_or_pos {δ r : ℝ} (h : 0 < δ ∧ 1 / δ ≤ r) : 1 / r ≤ δ := by
    have : 0 < 1 / δ := one_div_pos.2 h.1
    rw [div_le_iff₀ (this.trans_le h.2)]
    have := mul_le_mul_of_nonneg_left h.2 h.1.le
    rwa [mul_one_div_cancel h.1.ne'] at this

lemma sup_sub {r : ℝ} {f g : HTest} (hf : Sup r f) (hg : Sup r g) : Sup r (f - g) := fun y h => by
  by_cases k : f.1 y = 0
  · exact hg y fun e => h (by rw [sub_val, k, e, sub_zero])
  · exact hf y k

/-- Small translates of a test function are close to it. -/
lemma slide_near (g : HTest) : ∃ r : ℝ, 0 < r ∧ (∀ᶠ a in 𝓝 (0 : Fin 3 → ℝ), Sup r (slide a g)) ∧ ∀ δ > 0, ∀ᶠ a in 𝓝 (0 : Fin 3 → ℝ), ∀ y, |(slide a g).1 y - g.1 y| ≤ δ := by
  obtain ⟨r, r0, h1⟩ := exists_sup g
  have uc := g.1.hasCompactSupport.uniformContinuous_of_continuous g.1.continuous
  refine ⟨r + 1, by linarith, ?_, fun δ d0 => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) one_pos] with a ha y hy
    have ha : ‖a‖ < 1 := by simpa using ha
    obtain ⟨k1, k2⟩ := h1 _ hy
    have k1 : ‖y - hvec a‖ ≤ r := k1
    have k2 : 1 / r ≤ y 3 - 0 := k2
    have t := norm_add_le (y - hvec a) (hvec a)
    rw [sub_add_cancel] at t
    refine ⟨by linarith [hvec_norm a], (one_div_le_one_div_of_le r0 (by linarith)).trans ?_⟩
    linarith
  · obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 uc δ d0
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) η0] with a ha y
    have ha : ‖a‖ < η := by simpa using ha
    rw [slide_val, ← Real.dist_eq]
    exact (hη (by rw [dist_eq_norm]; simpa using (hvec_norm a).trans_lt ha)).le

/-! ### The covariance -/

section cov
variable {C : HTest → HTest → ℝ} (h : HalfCov C)
include h

lemma add_r (f g k : HTest) : C k (f + g) = C k f + C k g := by rw [h.symm, h.add, h.symm f, h.symm g]
lemma smul_r (c : ℝ) (f g : HTest) : C f (c • g) = c * C f g := by rw [h.symm, h.smul, h.symm]
lemma zero_l (f : HTest) : C 0 f = 0 := by simpa using h.smul 0 0 f
lemma zero_r (f : HTest) : C f 0 = 0 := by rw [h.symm, zero_l h]
lemma sub_l (f g k : HTest) : C (f - g) k = C f k - C g k := by
  have := h.add (f - g) g k
  rw [show f - g + g = f from ext_val fun y => by simp] at this; linarith
lemma sub_r (f g k : HTest) : C k (f - g) = C k f - C k g := by rw [h.symm, sub_l h, h.symm f, h.symm g]

lemma refl_inv (f g : HTest) : C (trefl f) (trefl g) = C f g := h.cube _ _ _ _ f g

lemma refl_symm (f g : HTest) : C (trefl f) g = C (trefl g) f := by
  conv_lhs => rw [← trefl_trefl g, refl_inv h, h.symm]

lemma cov_le (f g : HTest) : C f g ≤ (C f f + C g g) / 2 := by
  have := h.nonneg (f - g)
  rw [sub_l h, sub_r h, sub_r h, h.symm g f] at this; linarith

lemma sum_l {ι : Type*} (s : Finset ι) (F : ι → HTest) (k : HTest) : C (∑ f ∈ s, F f) k = ∑ f ∈ s, C (F f) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_l h]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, h.add, ih]

lemma sum_r {ι : Type*} (s : Finset ι) (F : ι → HTest) (k : HTest) : C k (∑ f ∈ s, F f) = ∑ f ∈ s, C k (F f) := by
  rw [h.symm, sum_l h]; exact Finset.sum_congr rfl fun _ _ => h.symm _ _

/-- Continuity of `C` along a family of test functions that converges uniformly with supports in a fixed compact set. -/
lemma cov_tendsto {ι : Type*} {l : Filter ι} {G : ι → HTest} (f g : HTest) {r : ℝ} (r0 : 0 < r) (hs : ∀ᶠ i in l, Sup r (G i))
    (hu : ∀ δ > 0, ∀ᶠ i in l, ∀ y, |(G i).1 y - g.1 y| ≤ δ) : Tendsto (fun i => C f (G i)) l (𝓝 (C f g)) := by
  obtain ⟨r1, r10, h1⟩ := exists_sup f
  obtain ⟨r2, r20, h2⟩ := exists_sup g
  obtain ⟨M, M0, hM⟩ := bdd_abs f.1
  set R := max r (max r1 r2)
  obtain ⟨B, hB⟩ := h.bound R
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (|B| * M + 1) with hδ
  have d0 : 0 < δ := by positivity
  filter_upwards [hs, hu δ d0] with i hi hu
  have := hB f (G i - g) (h1.mono r10 ((le_max_left _ _).trans (le_max_right _ _))) (sup_sub (hi.mono r0 (le_max_left _ _)) (h2.mono r20 ((le_max_right _ _).trans (le_max_right _ _)))) M δ hM hu
  rw [Real.dist_eq, ← sub_r h]
  refine this.trans_lt ?_
  have b : B * M * δ ≤ |B| * M * δ := by gcongr; exact le_abs_self B
  refine b.trans_lt ?_
  rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg B) M0]

/-- `C` is continuous under translations. -/
lemma cov_cont (f g : HTest) : Tendsto (fun a => C f (slide a g)) (𝓝 0) (𝓝 (C f g)) := by
  obtain ⟨r, r0, h1, h2⟩ := slide_near g
  exact cov_tendsto h f g r0 h1 h2

/-- `C` is continuous under dilatations. -/
lemma cov_dil (p : ℕ) (f g : HTest) : Tendsto (fun t => C f (dil p t g)) (𝓝 0) (𝓝 (C f g)) := by
  obtain ⟨r, r0, h1⟩ := exists_sup g
  have c1 : Continuous fun t : ℝ => Real.exp t := Real.continuous_exp
  have e2 : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t < 2 := (c1.tendsto 0).eventually_lt_const (by simp)
  have e3 : ∀ᶠ t : ℝ in 𝓝 0, 1 / 2 < Real.exp t := (c1.tendsto 0).eventually_const_lt (by norm_num)
  have sp : ∀ {t : ℝ}, Real.exp t < 2 → 1 / 2 < Real.exp t → Sup (2 * r) (dil p t g) := fun {t} a b y hy => by
    obtain ⟨k1, k2⟩ := h1 _ (right_ne_zero_of_mul hy)
    have ee : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have k1 : ‖Real.exp (-t) • y‖ ≤ r := k1
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at k1
    have k2 : 1 / r ≤ Real.exp (-t) * y 3 := k2
    have ep := Real.exp_pos t
    constructor
    · have : ‖y‖ = Real.exp t * (Real.exp (-t) * ‖y‖) := by rw [← mul_assoc, ee, one_mul]
      rw [this]
      exact mul_le_mul a.le k1 (by positivity) (by norm_num)
    · have : y 3 = Real.exp t * (Real.exp (-t) * y 3) := by rw [← mul_assoc, ee, one_mul]
      rw [this, show 1 / (2 * r) = 1 / 2 * (1 / r) by field_simp]
      exact mul_le_mul b.le k2 (by positivity) ep.le
  refine cov_tendsto h f g (r := 2 * r) (by linarith) ?_ fun δ d0 => ?_
  · filter_upwards [e2, e3] with t a b using sp a b
  · -- uniform convergence on a compact set
    have jc : Continuous fun z : ℝ × (Fin 4 → ℝ) => Real.exp (-(p * z.1)) * g.1 (Real.exp (-z.1) • z.2) - g.1 z.2 := by
      have := g.1.continuous
      fun_prop
    have K : IsCompact (Metric.closedBall (0 : Fin 4 → ℝ) (2 * r)) := isCompact_closedBall _ _
    have o : IsOpen {z : ℝ × (Fin 4 → ℝ) | |Real.exp (-(p * z.1)) * g.1 (Real.exp (-z.1) • z.2) - g.1 z.2| < δ} := isOpen_lt jc.abs continuous_const
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (s := {(0 : ℝ)}) isCompact_singleton K o (fun z hz => by
      obtain ⟨z1, -⟩ := hz
      have z1 : z.1 = 0 := z1
      have : Real.exp (-(p * z.1)) * g.1 (Real.exp (-z.1) • z.2) - g.1 z.2 = 0 := by rw [z1, mul_zero, neg_zero, Real.exp_zero, one_mul, one_smul, sub_self]
      rw [Set.mem_ofPred_eq, this, abs_zero]; exact d0)
    filter_upwards [e2, e3, hu.mem_nhds (hu0 rfl)] with t a b ht y
    by_cases hy : ‖y‖ ≤ 2 * r
    · exact (huv (Set.mk_mem_prod ht (hv (by simpa using hy)))).le
    · have g0 : g.1 y = 0 := by_contra fun k => hy ((h1 y k).1.trans (by linarith))
      have g1 : (dil p t g).1 y = 0 := by_contra fun k => hy (sp a b y k).1
      rw [g0, g1, sub_zero, abs_zero]; exact d0.le

end cov

end RealTime.AdsT
