import DSTriviality.Cascade
import DSTriviality.Window
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Deriv

/-!
# Theorem 4 from the Brascamp--Lieb inequality

The variance bounds are derived from (a) the Brascamp--Lieb inequality for uniformly convex potentials on `ℝⁿ`, stated as the
proposition `BrascampLieb`, and (b) the standard facts about the harmonics on the sphere, collected in `Harmonics`.
-/

open MeasureTheory Filter Topology Real ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality

/-- **The Brascamp--Lieb inequality** for a potential `V = |ω|²/2 + U` on `ℝⁿ` that is `η`-strongly convex: the variance of `F`
in the measure proportional to `exp(-V)` is at most `η⁻¹` times the mean of `|∇F|²`.  The measure is written as the tilt of the
standard Gaussian by `U`.  This is a published theorem and is used here as a hypothesis. -/
def BrascampLieb (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (η : ℝ) (U : Coef J → ℝ), 0 < η → StrongConvexOn Set.univ η (fun ω => ‖ω‖ ^ 2 / 2 + U ω) →
    ∀ (F : Coef J → ℝ) (F' : J → Coef J → ℝ), (∀ i, Continuous (F' i)) →
      (∀ i ω, HasDerivAt (fun τ : ℝ => F (ω + τ • EuclideanSpace.single i 1)) (F' i ω) 0) →
      Integrable (fun ω => F ω ^ 2 * exp (-U ω)) (stdGaussian (Coef J)) →
      (∀ i, Integrable (fun ω => F' i ω ^ 2 * exp (-U ω)) (stdGaussian (Coef J))) →
      tcov (stdGaussian (Coef J)) U 1 F F ≤ η⁻¹ * ∑ i, tm (stdGaussian (Coef J)) U 1 (fun ω => F' i ω ^ 2)

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- Every point can be moved to every other by a measure-preserving map that acts on the coefficients as an orthogonal
transformation.  On the sphere these are the rotations. -/
def Homog (μ : Measure X) (g : J → X → ℝ) : Prop :=
  ∀ x y, ∃ (T : X → X) (O : Coef J ≃ₗᵢ[ℝ] Coef J), MeasurePreserving T μ μ ∧ T x = y ∧
    ∀ ω z, field g (O ω) z = field g ω (T z)

namespace Modes

open WickField

variable {μ : Measure X} [IsFiniteMeasure μ] {g : J → X → ℝ} {G : ℝ}

lemma sm_one (h : ℝ → ℝ) : sm μ g (fun _ => 1) h = sp μ (field g) h := by
  ext ω; simp [sm, sp]

/-- One-point functions of a rotation-invariant tilt do not depend on the point. -/
lemma tm_const_point (m : Modes μ g G) (hom : Homog μ g) (ℓ κ s t : ℝ) {h : ℝ → ℝ} (mh : Measurable h) (x y : X) :
    tm (stdGaussian (Coef J)) (wickW μ (field g) G ℓ κ s) t (fun ω => h (field g ω y))
      = tm (stdGaussian (Coef J)) (wickW μ (field g) G ℓ κ s) t (fun ω => h (field g ω x)) := by
  obtain ⟨T, O, hT, rfl, hO⟩ := hom x y
  have inv : ∀ k : ℝ → ℝ, Measurable k → ∀ ω, sp μ (field g) k (O ω) = sp μ (field g) k ω := fun k mk ω => by
    unfold sp
    simp only [hO]
    conv_rhs => rw [← hT.map_eq]
    exact (integral_map (f := fun z => k (field g ω z)) hT.measurable.aemeasurable
      (mk.comp (m.measx ω)).aestronglyMeasurable).symm
  have W : ∀ ω, wickW μ (field g) G ℓ κ s (O ω) = wickW μ (field g) G ℓ κ s ω := fun ω => by
    unfold wickW
    rw [inv _ (quartic_w2 G).1, inv _ (quartic_w3 G).1, inv _ (quartic_w4 G).1]
  have mW : Measurable (wickW μ (field g) G ℓ κ s) := by
    have a := fun k (hk : Quartic k) => sm_one (μ := μ) (g := g) k ▸ m.sm_meas bdd_one hk
    exact (((a _ (quartic_w2 G)).const_mul _).add ((a _ (quartic_w3 G)).const_mul _)).add ((a _ (quartic_w4 G)).const_mul _)
  have mx := (cont_field g x).measurable
  unfold tm
  congr 1
  conv_rhs => rw [← stdGaussian_map O]
  refine Eq.trans ?_ (integral_map (f := fun ω => h (field g ω x) * exp (-(t * wickW μ (field g) G ℓ κ s ω)))
    O.continuous.measurable.aemeasurable ((mh.comp mx).mul ((mW.const_mul t).neg.exp)).aestronglyMeasurable).symm
  simp only [hO, W]

/-- The gap of `-∇²` on fields without constant mode: `∫ ψ² ≤ ¼ |ω|²`. -/
def Gap (μ : Measure X) (g : J → X → ℝ) : Prop := ∀ ω : Coef J, ∫ x, field g ω x ^ 2 ∂μ ≤ ‖ω‖ ^ 2 / 4

lemma field_comb (g : J → X → ℝ) (a b : ℝ) (u v : Coef J) (x : X) :
    field g (a • u + b • v) x = a * field g u x + b * field g v x := by
  simp only [field, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The density of `W_s`, with the mass term `M/2 p²` added, is convex. -/
lemma dens_convex {ℓ κ s M G : ℝ} (w : 3 * ℓ ^ 4 * G + max (-κ) 0 * ℓ ^ 2 ≤ M) :
    ConvexOn ℝ Set.univ (fun p => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G p + ℓ ^ 3 * s * w3 G p + ℓ ^ 4 / 4 * w4 G p
      + M / 2 * p ^ 2) := by
  have d1 : ∀ p, HasDerivAt (fun p => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G p + ℓ ^ 3 * s * w3 G p + ℓ ^ 4 / 4 * w4 G p
      + M / 2 * p ^ 2) ((3 * s ^ 2 + κ) * ℓ ^ 2 * p + ℓ ^ 3 * s * (3 * p ^ 2 - 3 * G) + ℓ ^ 4 * (p ^ 3 - 3 * G * p) + M * p) p := by
    intro p
    unfold w2 w3 w4
    have a2 := (hasDerivAt_pow 2 p).sub_const G
    have a3 := (hasDerivAt_pow 3 p).sub ((hasDerivAt_id p).const_mul (3 * G))
    have a4 := ((hasDerivAt_pow 4 p).sub ((hasDerivAt_pow 2 p).const_mul (6 * G))).add_const (3 * G ^ 2)
    exact ((((a2.const_mul ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2)).add (a3.const_mul (ℓ ^ 3 * s))).add
      (a4.const_mul (ℓ ^ 4 / 4))).add ((hasDerivAt_pow 2 p).const_mul (M / 2))).congr_deriv (by push_cast; ring)
  have d2 : ∀ p, HasDerivAt (fun p => (3 * s ^ 2 + κ) * ℓ ^ 2 * p + ℓ ^ 3 * s * (3 * p ^ 2 - 3 * G)
      + ℓ ^ 4 * (p ^ 3 - 3 * G * p) + M * p) (3 * (ℓ * s + ℓ ^ 2 * p) ^ 2 + κ * ℓ ^ 2 - 3 * ℓ ^ 4 * G + M) p := by
    intro p
    have a1 := hasDerivAt_id p
    have a2 := ((hasDerivAt_pow 2 p).const_mul 3).sub_const (3 * G)
    have a3 := (hasDerivAt_pow 3 p).sub ((hasDerivAt_id p).const_mul (3 * G))
    exact ((((a1.const_mul ((3 * s ^ 2 + κ) * ℓ ^ 2)).add (a2.const_mul (ℓ ^ 3 * s))).add (a3.const_mul (ℓ ^ 4))).add
      (a1.const_mul M)).congr_deriv (by push_cast; ring)
  have e1 := funext fun p => (d1 p).deriv
  refine convexOn_univ_of_deriv2_nonneg (fun p => (d1 p).differentiableAt) ?_ fun p => ?_
  · rw [e1]; exact fun p => (d2 p).differentiableAt
  · rw [Function.iterate_succ, Function.iterate_one, Function.comp, e1, (d2 p).deriv]
    have : -κ * ℓ ^ 2 ≤ max (-κ) 0 * ℓ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    nlinarith [sq_nonneg (ℓ * s + ℓ ^ 2 * p)]

/-- **Step (ii).**  In the window the potential of the tilted measure is `η`-strongly convex, uniformly in `s` and `t`. -/
theorem strong_convex (m : Modes μ g G) (gap : Gap μ g) {ℓ κ η : ℝ} (hη : η ≤ 1)
    (w : 3 * ℓ ^ 4 * G + max (-κ) 0 * ℓ ^ 2 ≤ 4 * (1 - η)) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    StrongConvexOn Set.univ η (fun ω : Coef J => ‖ω‖ ^ 2 / 2 + t * wickW μ (field g) G ℓ κ s ω) := by
  rw [strongConvexOn_iff_convex]
  set M := 4 * (1 - η) with hM
  have M0 : 0 ≤ M := by linarith
  have cx := dens_convex (s := s) w
  set q : ℝ → ℝ := fun p => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G p + ℓ ^ 3 * s * w3 G p + ℓ ^ 4 / 4 * w4 G p
      + M / 2 * p ^ 2 with hq
  have I := fun (k : ℝ → ℝ) (hk : Quartic k) ω => by simpa using m.sm_int bdd_one hk ω
  have qsq : Quartic (fun p => p ^ 2) := ⟨by fun_prop, 1, one_pos.le, fun p => by
    rw [abs_of_nonneg (sq_nonneg p), one_mul]; exact sq_le_quartic p⟩
  have i2 := I _ (quartic_w2 G)
  have i3 := I _ (quartic_w3 G)
  have i4 := I _ (quartic_w4 G)
  have is := I _ qsq
  have iq : ∀ ω, Integrable (fun x => q (field g ω x)) μ := fun ω =>
    ((((i2 ω).const_mul _).add ((i3 ω).const_mul _)).add ((i4 ω).const_mul _)).add ((is ω).const_mul _)
  have split : ∀ ω, wickW μ (field g) G ℓ κ s ω = ∫ x, q (field g ω x) ∂μ - M / 2 * ∫ x, field g ω x ^ 2 ∂μ := by
    intro ω
    have a2 := (i2 ω).const_mul ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2)
    have a3 := (i3 ω).const_mul (ℓ ^ 3 * s)
    have a4 := (i4 ω).const_mul (ℓ ^ 4 / 4)
    have a5 := (is ω).const_mul (M / 2)
    have a23 : Integrable (fun x => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (field g ω x)
        + ℓ ^ 3 * s * w3 G (field g ω x)) μ := a2.add a3
    have a234 : Integrable (fun x => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (field g ω x)
        + ℓ ^ 3 * s * w3 G (field g ω x) + ℓ ^ 4 / 4 * w4 G (field g ω x)) μ := a23.add a4
    simp only [hq]
    rw [integral_add a234 a5, integral_add a23 a4, integral_add a2 a3, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    unfold wickW sp; ring
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  -- the convex part
  have c1 : ∫ x, q (field g (a • u + (1 - a) • v) x) ∂μ
      ≤ a * ∫ x, q (field g u x) ∂μ + (1 - a) * ∫ x, q (field g v x) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((iq u).const_mul _) ((iq v).const_mul _)]
    refine integral_mono (iq _) (((iq u).const_mul _).add ((iq v).const_mul _)) fun x => ?_
    have := cx.2 (Set.mem_univ (field g u x)) (Set.mem_univ (field g v x)) ha hb hab
    simp only [smul_eq_mul] at this
    simp only [field_comb]
    exact this
  -- the two quadratic forms
  have n1 : ‖a • u + (1 - a) • v‖ ^ 2 = a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - a * (1 - a) * ‖u - v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have dif : ∀ x, field g (u - v) x = field g u x - field g v x := fun x => by
    have := field_comb g 1 (-1) u v x
    simpa [sub_eq_add_neg] using this
  have n2 : ∫ x, field g (a • u + (1 - a) • v) x ^ 2 ∂μ = a * ∫ x, field g u x ^ 2 ∂μ
      + (1 - a) * ∫ x, field g v x ^ 2 ∂μ - a * (1 - a) * ∫ x, field g (u - v) x ^ 2 ∂μ := by
    have b1 := (is u).const_mul a
    have b2 := (is v).const_mul (1 - a)
    have b12 : Integrable (fun x => a * field g u x ^ 2 + (1 - a) * field g v x ^ 2) μ := b1.add b2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add b1 b2,
      ← integral_sub b12 ((is (u - v)).const_mul (a * (1 - a)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [field_comb, dif]; ring
  have gp := gap (u - v)
  have nn : 0 ≤ ∫ x, field g (u - v) x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have ab : 0 ≤ a * (1 - a) := mul_nonneg ha hb
  have key : t * (M / 2) * ∫ x, field g (u - v) x ^ 2 ∂μ ≤ M / 2 * (‖u - v‖ ^ 2 / 4) := by
    calc _ ≤ 1 * (M / 2) * ∫ x, field g (u - v) x ^ 2 ∂μ := by gcongr; exact ht.2
      _ ≤ _ := by rw [one_mul]; gcongr
  have key2 := mul_le_mul_of_nonneg_left key ab
  have c2 := mul_le_mul_of_nonneg_left c1 ht.1
  simp only [split, smul_eq_mul]
  rw [n1, n2]
  have hη' : η = 1 - M / 4 := by rw [hM]; ring
  rw [hη']
  nlinarith

/-- **Steps (ii)--(iv).**  The three variance bounds, from the Brascamp--Lieb inequality, homogeneity, the gap and the window. -/
theorem variance_bounds [Nonempty X] (hV : 0 < vol μ) (m : Modes μ g G) (hom : Homog μ g) (gap : Gap μ g)
    (BL : BrascampLieb J) {ℓ κ η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1)
    (w : 3 * ℓ ^ 4 * G + max (-κ) 0 * ℓ ^ 2 ≤ 4 * (1 - η)) :
    VarianceBounds μ (stdGaussian (Coef J)) (field g) G ℓ κ η⁻¹ (Q2 μ g / vol μ) := by
  set γ := η⁻¹ with hγ
  have γ0 : 0 ≤ γ := (inv_pos.2 hη0).le
  have wf := m.wickField
  have G0 := m.G_nonneg
  have Q0 : 0 ≤ Q2 μ g := by unfold Q2; positivity
  have vQ : vol μ * (Q2 μ g / vol μ) = Q2 μ g := mul_div_cancel₀ _ hV.ne'
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- everything at fixed `s`, `t`
  have main : ∀ s, ∀ t ∈ Set.Icc (0:ℝ) 1,
      tcov (stdGaussian (Coef J)) (wickW μ (field g) G ℓ κ s) t (sp μ (field g) (w2 G)) (sp μ (field g) (w2 G))
          ≤ 4 * γ ^ 2 * Q2 μ g ∧
      tcov (stdGaussian (Coef J)) (wickW μ (field g) G ℓ κ s) t (sp μ (field g) (w3 G)) (sp μ (field g) (w3 G))
          ≤ 36 * γ ^ 3 * (G * Q2 μ g) ∧
      tcov (stdGaussian (Coef J)) (wickW μ (field g) G ℓ κ s) t (sp μ (field g) (w4 G)) (sp μ (field g) (w4 G))
          ≤ 576 * γ ^ 4 * (G ^ 2 * Q2 μ g) + 144 * γ ^ 2 * (Q2 μ g / vol μ ^ 2)
            * tm (stdGaussian (Coef J)) (wickW μ (field g) G ℓ κ s) t (sp μ (field g) (w2 G)) ^ 2 := by
    intro s t ht
    obtain ⟨C, hC, low'⟩ := wf.W_lower ℓ κ |s|
    have low := low' s le_rfl
    have mW := wf.meas_W ℓ κ s
    set W := wickW μ (field g) G ℓ κ s with hW
    have P : Poin W t γ := by
      intro F F' cF dF iF iF'
      have e : ∀ f : Coef J → ℝ, tm (stdGaussian (Coef J)) (fun ω => t * W ω) 1 f = tm (stdGaussian (Coef J)) W t f :=
        fun f => by simp only [tm, one_mul]
      have := BL η (fun ω => t * W ω) hη0 (m.strong_convex gap hη w s ht) F F' cF dF
        (tilted_int mW low hC iF.integrable_sq ht)
        (fun i => tilted_int mW low hC (iF' i).integrable_sq ht)
      simpa only [tcov, e] using this
    have cst := fun (h : ℝ → ℝ) (mh : Measurable h) x => m.tm_const_point hom ℓ κ s t mh x₀ x
    rw [← hW] at cst
    have c2 := cst _ (quartic_w2 G).1
    have c3 := cst _ (quartic_w3 G).1
    have c1 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => field g ω x) = 0 := by
      have c := cst _ quartic_id.1
      have h := m.tm_sm mW low hC ht bdd_one quartic_id c
      have z : sm μ g (fun _ => 1) (fun p => p) = fun _ => 0 := by
        ext ω; simpa [sm] using wf.mean ω
      rw [z, m.tm_cst mW low hC ht, integral_const, smul_eq_mul, mul_one] at h
      intro x
      rw [c x]
      exact (mul_eq_zero.1 h.symm).resolve_right hV.ne'
    have z : ∀ i, ∫ x, g i x ∂μ = 0 := m.mean
    have v2 := m.lev2 mW low hC ht γ0 P c1 bdd_one
    have v3 := m.lev3 mW low hC ht γ0 P c1 c2 bdd_one
    have v4 := m.lev4 mW low hC ht γ0 P c1 c2 c3
    have m2 := m.tm_sm mW low hC ht bdd_one (quartic_w2 G) c2
    simp only [one_mul, z, sm_one] at v2 v3 v4 m2
    refine ⟨v2, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left m.sum3_le (by positivity : 0 ≤ 36 * γ ^ 3)
      simp at v3
      linarith
    · have s4 := mul_le_mul_of_nonneg_left m.sum4_le (by positivity : 0 ≤ 576 * γ ^ 4)
      refine v4.trans (add_le_add s4 (le_of_eq ?_))
      rw [m2, integral_const, smul_eq_mul, mul_one]
      change 144 * γ ^ 2 * _ ^ 2 * Q2 μ g = 144 * γ ^ 2 * (Q2 μ g / vol μ ^ 2) * (_ * vol μ) ^ 2
      field_simp
  refine ⟨fun s t ht => ?_, fun s t ht => ?_, fun s t ht => ?_⟩
  · rw [vQ]; exact (main s t ht).1
  · rw [mul_left_comm (vol μ), vQ]; exact (main s t ht).2.1
  · obtain ⟨v2, v3, v4⟩ := main s t ht
    obtain ⟨C, hC, low'⟩ := wf.W_lower ℓ κ |s|
    have low := low' s le_rfl
    have mW := wf.meas_W ℓ κ s
    have s3 := tcov_sum3 (P := stdGaussian (Coef J)) mW low hC (wf.memLp_sp (quartic_w2 G)) (wf.memLp_sp (quartic_w3 G))
      (wf.memLp_sp (quartic_w4 G)) ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2) (ℓ ^ 3 * s) (ℓ ^ 4 / 4) ht
    have r2 := mul_le_mul_of_nonneg_left v2 (sq_nonneg ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2))
    have r3 := mul_le_mul_of_nonneg_left v3 (sq_nonneg (ℓ ^ 3 * s))
    have r4 := mul_le_mul_of_nonneg_left v4 (sq_nonneg (ℓ ^ 4 / 4))
    refine s3.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add r2 r3) r4) (by norm_num : (0:ℝ) ≤ 3)).trans
      (le_of_eq ?_))
    rw [vQ, mul_left_comm (vol μ) G, mul_left_comm (vol μ) (G ^ 2), vQ]
    have : Q2 μ g / vol μ / vol μ = Q2 μ g / vol μ ^ 2 := by rw [div_div, sq]
    rw [this]; ring

end Modes

end DSTriviality
