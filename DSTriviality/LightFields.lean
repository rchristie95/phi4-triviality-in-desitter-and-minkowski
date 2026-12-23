import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Light fields on a compact space: the non-Gaussian limit

`X` is the (compact) Euclidean space-time with finite volume measure `μ`, `Ω` the sample space of the
free field without its constant mode, `ψ ω x` that field, `ℓ = λ^(1/4)`, and `y / ℓ` the constant mode.
The interaction is `(λ/4) ∫ (y/ℓ + ψ)^4 dμ = (1/4) ∫ (y + ℓ ψ)^4 dμ`.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality

/-! ## Pointwise inequalities -/

/-- `(λ/4) φ⁴` in the rescaled variables. -/
lemma quartic_rescale (ℓ y p : ℝ) (h : ℓ ≠ 0) :
    ℓ ^ 4 / 4 * (y / ℓ + p) ^ 4 = (y + ℓ * p) ^ 4 / 4 := by
  field_simp

/-- Convexity: the quartic lies above its tangent. -/
lemma quartic_lower (y q : ℝ) : y ^ 4 / 4 + y ^ 3 * q ≤ (y + q) ^ 4 / 4 := by
  nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg (2 * y + q)), mul_nonneg (sq_nonneg q) (sq_nonneg y),
    sq_nonneg (q * (2 * y + q)), sq_nonneg (q * y)]

lemma quartic_upper (y q : ℝ) :
    (y + q) ^ 4 / 4 ≤ y ^ 4 / 4 + y ^ 3 * q + (2 * y ^ 2 * q ^ 2 + 3 / 4 * q ^ 4) := by
  nlinarith [sq_nonneg (q * (y - q))]

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The volume of space-time. -/
noncomputable def vol : ℝ := μ.real Set.univ

/-- The action of the constant mode alone: `V (y⁴/4 + κ y²/2)`. -/
noncomputable def zeroAction (κ y : ℝ) : ℝ := vol μ * (y ^ 4 / 4 + κ * y ^ 2 / 2)

/-- Quartic interaction plus the mass term of the constant mode.  (The kinetic and mass terms of `ψ`
are in the Gaussian measure `P`.) -/
noncomputable def action (ℓ κ y : ℝ) (p : X → ℝ) : ℝ :=
  (∫ x, (y + ℓ * p x) ^ 4 / 4 ∂μ) + vol μ * (κ * y ^ 2 / 2)

/-- What is assumed of the regularised free field without constant mode. -/
structure FreeField (ψ : Ω → X → ℝ) (G : ℝ) : Prop where
  meas : Measurable (Function.uncurry ψ)
  /-- each regularised configuration is quartically integrable -/
  int4 : ∀ ω, Integrable (fun x => ψ ω x ^ 4) μ
  /-- no constant mode -/
  mean : ∀ ω, ∫ x, ψ ω x ∂μ = 0
  mom2_int : ∀ x, Integrable (fun ω => ψ ω x ^ 2) P
  mom4_int : ∀ x, Integrable (fun ω => ψ ω x ^ 4) P
  /-- variance at a point -/
  mom2 : ∀ x, ∫ ω, ψ ω x ^ 2 ∂P ≤ G
  /-- Gaussian fourth moment -/
  mom4 : ∀ x, ∫ ω, ψ ω x ^ 4 ∂P ≤ 3 * G ^ 2

variable {μ P} {ψ : Ω → X → ℝ} {G : ℝ}

lemma vol_nonneg : 0 ≤ vol μ := measureReal_nonneg

namespace FreeField

lemma measx (h : FreeField μ P ψ G) (ω : Ω) : Measurable (ψ ω) :=
  h.meas.comp measurable_prodMk_left

lemma int2 (h : FreeField μ P ψ G) (ω : Ω) : Integrable (fun x => ψ ω x ^ 2) μ := by
  refine ((integrable_const (1:ℝ)).add (h.int4 ω)).mono' ((h.measx ω).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ψ ω x))]
  nlinarith [sq_nonneg (ψ ω x ^ 2 - 1), sq_nonneg (ψ ω x ^ 2)]

lemma int1 (h : FreeField μ P ψ G) (ω : Ω) : Integrable (ψ ω) μ := by
  refine ((integrable_const (1:ℝ)).add (h.int2 ω)).mono' (h.measx ω).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|ψ ω x| - 1), sq_abs (ψ ω x), abs_nonneg (ψ ω x)]

lemma intq (h : FreeField μ P ψ G) (ℓ y : ℝ) (ω : Ω) :
    Integrable (fun x => (y + ℓ * ψ ω x) ^ 4 / 4) μ := by
  have hb : Integrable (fun x => y ^ 4 / 4 + y ^ 3 * (ℓ * ψ ω x)
      + (2 * y ^ 2 * (ℓ ^ 2 * ψ ω x ^ 2) + 3 / 4 * (ℓ ^ 4 * ψ ω x ^ 4))) μ :=
    ((integrable_const _).add (((h.int1 ω).const_mul ℓ).const_mul _)).add
      ((((h.int2 ω).const_mul _).const_mul _).add (((h.int4 ω).const_mul _).const_mul _))
  refine hb.mono' ((((h.measx ω).const_mul ℓ).const_add y).pow_const 4 |>.div_const 4).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have := quartic_upper y (ℓ * ψ ω x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The interaction only raises the action of the constant mode. -/
lemma action_lower (h : FreeField μ P ψ G) (ℓ κ y : ℝ) (ω : Ω) :
    zeroAction μ κ y ≤ action μ ℓ κ y (ψ ω) := by
  have h1 : ∫ x, (y ^ 4 / 4 + y ^ 3 * ℓ * ψ ω x) ∂μ ≤ ∫ x, (y + ℓ * ψ ω x) ^ 4 / 4 ∂μ := by
    refine integral_mono ((integrable_const _).add ((h.int1 ω).const_mul _)) (h.intq ℓ y ω) fun x => ?_
    have := quartic_lower y (ℓ * ψ ω x)
    simp only; linarith
  rw [integral_add (integrable_const _) ((h.int1 ω).const_mul _), integral_const_mul, h.mean ω,
    integral_const] at h1
  simp only [smul_eq_mul, mul_zero, add_zero] at h1
  unfold zeroAction action vol
  linarith

/-- ... and by a controlled amount. -/
lemma action_upper (h : FreeField μ P ψ G) (ℓ κ y : ℝ) (ω : Ω) :
    action μ ℓ κ y (ψ ω) - zeroAction μ κ y
      ≤ 2 * y ^ 2 * ℓ ^ 2 * (∫ x, ψ ω x ^ 2 ∂μ) + 3 / 4 * ℓ ^ 4 * ∫ x, ψ ω x ^ 4 ∂μ := by
  have i1 : Integrable (fun x => y ^ 4 / 4 + y ^ 3 * ℓ * ψ ω x) μ :=
    (integrable_const (y ^ 4 / 4)).add ((h.int1 ω).const_mul (y ^ 3 * ℓ))
  have i2 : Integrable (fun x => 2 * y ^ 2 * ℓ ^ 2 * ψ ω x ^ 2 + 3 / 4 * ℓ ^ 4 * ψ ω x ^ 4) μ :=
    ((h.int2 ω).const_mul (2 * y ^ 2 * ℓ ^ 2)).add ((h.int4 ω).const_mul (3 / 4 * ℓ ^ 4))
  have h1 : ∫ x, (y + ℓ * ψ ω x) ^ 4 / 4 ∂μ ≤ ∫ x, ((y ^ 4 / 4 + y ^ 3 * ℓ * ψ ω x)
      + (2 * y ^ 2 * ℓ ^ 2 * ψ ω x ^ 2 + 3 / 4 * ℓ ^ 4 * ψ ω x ^ 4)) ∂μ := by
    refine integral_mono (h.intq ℓ y ω) (i1.add i2) fun x => ?_
    have := quartic_upper y (ℓ * ψ ω x)
    simp only; nlinarith [this]
  have e : ∫ x, ((y ^ 4 / 4 + y ^ 3 * ℓ * ψ ω x)
      + (2 * y ^ 2 * ℓ ^ 2 * ψ ω x ^ 2 + 3 / 4 * ℓ ^ 4 * ψ ω x ^ 4)) ∂μ
      = vol μ * (y ^ 4 / 4) + (2 * y ^ 2 * ℓ ^ 2 * (∫ x, ψ ω x ^ 2 ∂μ)
        + 3 / 4 * ℓ ^ 4 * ∫ x, ψ ω x ^ 4 ∂μ) := by
    rw [integral_add i1 i2, integral_add (integrable_const _) ((h.int1 ω).const_mul _),
      integral_add ((h.int2 ω).const_mul _) ((h.int4 ω).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, h.mean ω, integral_const]
    simp [vol]
  rw [e] at h1
  unfold zeroAction action
  linarith

lemma prod_int (hm : Measurable (Function.uncurry ψ)) (k : ℕ) (hk : Even k) (C : ℝ)
    (hi : ∀ x, Integrable (fun ω => ψ ω x ^ k) P) (hC : ∀ x, ∫ ω, ψ ω x ^ k ∂P ≤ C) :
    Integrable (fun z : Ω × X => ψ z.1 z.2 ^ k) (P.prod μ) := by
  have m : Measurable (fun z : Ω × X => ψ z.1 z.2 ^ k) := hm.pow_const k
  rw [integrable_prod_iff' m.aestronglyMeasurable]
  refine ⟨ae_of_all _ hi, ?_⟩
  have m2 : AEStronglyMeasurable (fun x => ∫ ω, ‖ψ ω x ^ k‖ ∂P) μ :=
    (m.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
  refine (integrable_const C).mono' m2 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have e : ∀ ω, ‖ψ ω x ^ k‖ = ψ ω x ^ k := fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk.pow_nonneg _)]
  simp only [e]
  exact hC x

lemma prod_bound (hm : Measurable (Function.uncurry ψ)) (k : ℕ) (hk : Even k) (C : ℝ)
    (hi : ∀ x, Integrable (fun ω => ψ ω x ^ k) P) (hC : ∀ x, ∫ ω, ψ ω x ^ k ∂P ≤ C) :
    Integrable (fun ω => ∫ x, ψ ω x ^ k ∂μ) P ∧ ∫ ω, ∫ x, ψ ω x ^ k ∂μ ∂P ≤ vol μ * C := by
  have hp := prod_int (μ := μ) hm k hk C hi hC
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap hp]
  calc _ ≤ ∫ _x, C ∂μ := integral_mono hp.integral_prod_right (integrable_const C) hC
    _ = _ := by simp [vol]

/-- Averaged over the free field, the interaction changes the action of the constant mode by at most
`V (2 y² ε + (9/4) ε²)` with `ε = √λ G`. -/
lemma excess_mean (h : FreeField μ P ψ G) (ℓ y : ℝ) :
    Integrable (fun ω => 2 * y ^ 2 * ℓ ^ 2 * (∫ x, ψ ω x ^ 2 ∂μ) + 3 / 4 * ℓ ^ 4 * ∫ x, ψ ω x ^ 4 ∂μ) P
    ∧ ∫ ω, (2 * y ^ 2 * ℓ ^ 2 * (∫ x, ψ ω x ^ 2 ∂μ) + 3 / 4 * ℓ ^ 4 * ∫ x, ψ ω x ^ 4 ∂μ) ∂P
      ≤ vol μ * (2 * y ^ 2 * (ℓ ^ 2 * G) + 9 / 4 * (ℓ ^ 2 * G) ^ 2) := by
  obtain ⟨a2, b2⟩ := prod_bound (μ := μ) h.meas 2 (by decide) G h.mom2_int h.mom2
  obtain ⟨a4, b4⟩ := prod_bound (μ := μ) h.meas 4 (by decide) (3 * G ^ 2) h.mom4_int h.mom4
  refine ⟨(a2.const_mul _).add (a4.const_mul _), ?_⟩
  rw [integral_add (a2.const_mul _) (a4.const_mul _), integral_const_mul, integral_const_mul]
  have c2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * y ^ 2 * ℓ ^ 2 by positivity)
  have c4 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ 3 / 4 * ℓ ^ 4 by positivity)
  calc _ ≤ _ := add_le_add c2 c4
    _ = _ := by ring

end FreeField

/-! ## Integrability of the limiting weight -/

lemma zeroAction_lower (hV : 0 < vol μ) (κ : ℝ) :
    ∃ C, ∀ y, y ^ 2 - C ≤ zeroAction μ κ y := by
  refine ⟨(1 + vol μ * |κ| / 2) ^ 2 / vol μ, fun y => ?_⟩
  set V := vol μ
  have h1 : -|κ| * y ^ 2 ≤ κ * y ^ 2 := mul_le_mul_of_nonneg_right (neg_abs_le κ) (sq_nonneg y)
  have h2 : 0 ≤ (V * y ^ 2 / 2 - (1 + V * |κ| / 2)) ^ 2 / V := by positivity
  have h3 : (V * y ^ 2 / 2 - (1 + V * |κ| / 2)) ^ 2 / V
      = V * y ^ 4 / 4 - y ^ 2 * (1 + V * |κ| / 2) + (1 + V * |κ| / 2) ^ 2 / V := by
    field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left h1 hV.le
  unfold zeroAction
  change _ ≤ V * _
  nlinarith

lemma weight_int (hV : 0 < vol μ) (κ : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => y ^ (2 * k) * exp (-zeroAction μ κ y)) := by
  obtain ⟨C, hC⟩ := zeroAction_lower hV κ
  have g : Integrable (fun y : ℝ => exp C * (y ^ (2 * k) * exp (-1 * y ^ 2))) := by
    have := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (2 * k : ℕ))
      (by have : (0:ℝ) ≤ (2 * k : ℕ) := Nat.cast_nonneg _
          linarith)).const_mul (exp C)
    simpa only [Real.rpow_natCast] using this
  have m : Measurable (fun y : ℝ => y ^ (2 * k) * exp (-zeroAction μ κ y)) := by
    unfold zeroAction; fun_prop
  refine g.mono' m.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hk : 0 ≤ y ^ (2 * k) := (even_two_mul k).pow_nonneg y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc y ^ (2 * k) * exp (-zeroAction μ κ y) ≤ y ^ (2 * k) * exp (C + -1 * y ^ 2) := by
        gcongr; linarith [hC y]
    _ = _ := by rw [exp_add]; ring

/-! ## Main estimate -/

/-- The explicit error, which vanishes linearly in `ε = √λ G`. -/
noncomputable def err (μ : Measure X) (κ ε : ℝ) : ℝ :=
  ∫ y : ℝ, exp (-zeroAction μ κ y) * (vol μ * (2 * y ^ 2 * ε + 9 / 4 * ε ^ 2))

lemma err_int (hV : 0 < vol μ) (κ ε : ℝ) : Integrable
    (fun y : ℝ => exp (-zeroAction μ κ y) * (vol μ * (2 * y ^ 2 * ε + 9 / 4 * ε ^ 2))) := by
  have := ((weight_int hV κ 1).const_mul (vol μ * 2 * ε)).add
    ((weight_int hV κ 0).const_mul (vol μ * (9 / 4 * ε ^ 2)))
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply]; ring

lemma err_eq (hV : 0 < vol μ) (κ ε : ℝ) : err μ κ ε =
    ε * (2 * vol μ * ∫ y : ℝ, y ^ 2 * exp (-zeroAction μ κ y))
      + ε ^ 2 * (9 / 4 * vol μ * ∫ y : ℝ, exp (-zeroAction μ κ y)) := by
  have a := (weight_int hV κ 1).const_mul (vol μ * 2 * ε)
  have b := (weight_int hV κ 0).const_mul (vol μ * (9 / 4 * ε ^ 2))
  have : err μ κ ε = ∫ y : ℝ, (vol μ * 2 * ε * (y ^ (2 * 1) * exp (-zeroAction μ κ y))
      + vol μ * (9 / 4 * ε ^ 2) * (y ^ (2 * 0) * exp (-zeroAction μ κ y))) := by
    unfold err; congr 1; ext y; ring
  rw [this, integral_add a b, integral_const_mul, integral_const_mul]
  simp only [mul_one, mul_zero, pow_zero, one_mul]; ring

lemma action_measurable (h : FreeField μ P ψ G) (ℓ κ : ℝ) :
    Measurable (fun z : ℝ × Ω => action μ ℓ κ z.1 (ψ z.2)) := by
  have m : Measurable (fun w : (ℝ × Ω) × X => (w.1.1 + ℓ * ψ w.1.2 w.2) ^ 4 / 4) := by
    have : Measurable (fun w : (ℝ × Ω) × X => ψ w.1.2 w.2) :=
      h.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (((measurable_fst.comp measurable_fst).add (this.const_mul ℓ)).pow_const 4).div_const 4
  have m1 : Measurable (fun z : ℝ × Ω => ∫ x, (z.1 + ℓ * ψ z.2 x) ^ 4 / 4 ∂μ) :=
    (m.stronglyMeasurable.integral_prod_right').measurable
  unfold action
  fun_prop

/-- Anything dominated by the limiting weight can be integrated over the constant mode. -/
lemma outer_int (hV : 0 < vol μ) (κ : ℝ) (f : ℝ × Ω → ℝ) (hf : Measurable f)
    (hb : ∀ y ω, |f (y, ω)| ≤ exp (-zeroAction μ κ y)) :
    Integrable (fun y : ℝ => ∫ ω, f (y, ω) ∂P) := by
  have w0 : Integrable (fun y : ℝ => exp (-zeroAction μ κ y)) := by simpa using weight_int hV κ 0
  refine w0.mono' (hf.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  calc _ ≤ ∫ _ω, exp (-zeroAction μ κ y) ∂P :=
        norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun ω => hb y ω)
    _ = _ := by simp

/-- **Quantitative non-Gaussian limit.**  For every bounded observable `K` of the constant mode and of
the nonzero modes jointly, the interacting integral differs from the one in which the constant mode has
the quartic weight and is independent of the free field by at most `err μ κ (√λ G)`. -/
theorem main_estimate (hV : 0 < vol μ) (h : FreeField μ P ψ G) (ℓ κ : ℝ)
    (K : ℝ × Ω → ℝ) (hK : Measurable K) (hK1 : ∀ z, |K z| ≤ 1) :
    |(∫ y : ℝ, ∫ ω, K (y, ω) * exp (-action μ ℓ κ y (ψ ω)) ∂P)
      - ∫ y : ℝ, ∫ ω, K (y, ω) * exp (-zeroAction μ κ y) ∂P| ≤ err μ κ (ℓ ^ 2 * G) := by
  have mS := action_measurable h ℓ κ
  have mZ : Measurable (fun y : ℝ => zeroAction μ κ y) := by unfold zeroAction; fun_prop
  have inner1 : ∀ y, Integrable (fun ω => K (y, ω) * exp (-action μ ℓ κ y (ψ ω))) P := fun y => by
    refine (integrable_const (exp (-zeroAction μ κ y))).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((hK.mul mS.neg.exp).comp measurable_prodMk_left).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      calc _ ≤ 1 * exp (-zeroAction μ κ y) := by
            gcongr
            · exact hK1 _
            · exact h.action_lower ℓ κ y ω
        _ = _ := one_mul _
  have inner2 : ∀ y, Integrable (fun ω => K (y, ω) * exp (-zeroAction μ κ y)) P := fun y => by
    refine (integrable_const (exp (-zeroAction μ κ y))).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((hK.comp measurable_prodMk_left).mul_const _).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      calc _ ≤ 1 * exp (-zeroAction μ κ y) := by gcongr; exact hK1 _
        _ = _ := one_mul _
  have b1 : ∀ y ω, |K (y, ω) * exp (-action μ ℓ κ y (ψ ω))| ≤ exp (-zeroAction μ κ y) := fun y ω => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc _ ≤ 1 * exp (-zeroAction μ κ y) := by
          gcongr
          · exact hK1 _
          · exact h.action_lower ℓ κ y ω
      _ = _ := one_mul _
  have b2 : ∀ y ω, |K (y, ω) * exp (-zeroAction μ κ y)| ≤ exp (-zeroAction μ κ y) := fun y ω => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc _ ≤ 1 * exp (-zeroAction μ κ y) := by gcongr; exact hK1 _
      _ = _ := one_mul _
  have o1 := outer_int (P := P) hV κ (fun z => K z * exp (-action μ ℓ κ z.1 (ψ z.2))) (hK.mul mS.neg.exp) b1
  have o2 := outer_int (P := P) hV κ (fun z => K z * exp (-zeroAction μ κ z.1))
    (hK.mul (mZ.comp measurable_fst).neg.exp) b2
  rw [← integral_sub o1 o2, ← Real.norm_eq_abs]
  unfold err
  refine norm_integral_le_of_norm_le (err_int hV κ _) (ae_of_all _ fun y => ?_)
  rw [← integral_sub (inner1 y) (inner2 y)]
  obtain ⟨ei, eb⟩ := h.excess_mean ℓ y
  calc ‖∫ ω, (K (y, ω) * exp (-action μ ℓ κ y (ψ ω)) - K (y, ω) * exp (-zeroAction μ κ y)) ∂P‖
      ≤ ∫ ω, exp (-zeroAction μ κ y) * (2 * y ^ 2 * ℓ ^ 2 * (∫ x, ψ ω x ^ 2 ∂μ)
          + 3 / 4 * ℓ ^ 4 * ∫ x, ψ ω x ^ 4 ∂μ) ∂P := by
        refine norm_integral_le_of_norm_le (ei.const_mul _) (ae_of_all _ fun ω => ?_)
        have lo := h.action_lower ℓ κ y ω
        have up := h.action_upper ℓ κ y ω
        have e1 : exp (-action μ ℓ κ y (ψ ω)) = exp (-zeroAction μ κ y)
            * exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y)) := by rw [← exp_add]; congr 1; ring
        have e2 := add_one_le_exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y))
        have e3 : exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y)) ≤ 1 :=
          exp_le_one_iff.mpr (by linarith)
        have pos := exp_pos (-zeroAction μ κ y)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, e1]
        calc _ ≤ 1 * |exp (-zeroAction μ κ y) * exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y))
                - exp (-zeroAction μ κ y)| := by gcongr; exact hK1 _
          _ = exp (-zeroAction μ κ y) * (1 - exp (-(action μ ℓ κ y (ψ ω) - zeroAction μ κ y))) := by
              rw [one_mul, abs_sub_comm, abs_of_nonneg (by nlinarith)]; ring
          _ ≤ _ := by gcongr; linarith
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left eb (exp_pos _).le

/-! ## The limit -/

/-- Expectation in the interacting regularised theory. -/
noncomputable def expect (μ : Measure X) (P : Measure Ω) (ψ : Ω → X → ℝ) (ℓ κ : ℝ)
    (K : ℝ × Ω → ℝ) : ℝ :=
  (∫ y : ℝ, ∫ ω, K (y, ω) * exp (-action μ ℓ κ y (ψ ω)) ∂P)
    / ∫ y : ℝ, ∫ ω, exp (-action μ ℓ κ y (ψ ω)) ∂P

lemma weight_pos (hV : 0 < vol μ) (κ : ℝ) : 0 < ∫ y : ℝ, exp (-zeroAction μ κ y) :=
  integral_exp_pos (by simpa using weight_int hV κ 0)

/-- **The error bound of Theorem 3.**  For `|K| ≤ 1` the interacting expectation differs from the limiting
one by at most `2 err / Z₀`. -/
theorem expect_bound (hV : 0 < vol μ) (h : FreeField μ P ψ G) (ℓ κ : ℝ)
    (K : ℝ × Ω → ℝ) (hK : Measurable K) (hK1 : ∀ z, |K z| ≤ 1) :
    |expect μ P ψ ℓ κ K - (∫ y : ℝ, ∫ ω, K (y, ω) * exp (-zeroAction μ κ y) ∂P)
        / ∫ y : ℝ, exp (-zeroAction μ κ y)|
      ≤ 2 * err μ κ (ℓ ^ 2 * G) / ∫ y : ℝ, exp (-zeroAction μ κ y) := by
  have a := main_estimate hV h ℓ κ K hK hK1
  have b := main_estimate hV h ℓ κ (fun _ => 1) measurable_const (by simp)
  simp only [one_mul, integral_const, probReal_univ, one_smul] at b
  have p := weight_pos (μ := μ) hV κ
  have mS := action_measurable h ℓ κ
  have hN : |∫ y : ℝ, ∫ ω, K (y, ω) * exp (-action μ ℓ κ y (ψ ω)) ∂P|
      ≤ ∫ y : ℝ, ∫ ω, exp (-action μ ℓ κ y (ψ ω)) ∂P := by
    have lo : ∀ y ω, exp (-action μ ℓ κ y (ψ ω)) ≤ exp (-zeroAction μ κ y) := fun y ω =>
      exp_le_exp.mpr (neg_le_neg (h.action_lower ℓ κ y ω))
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (outer_int (P := P) hV κ (fun z => exp (-action μ ℓ κ z.1 (ψ z.2))) mS.neg.exp fun y ω => by
        rw [abs_of_pos (exp_pos _)]; exact lo y ω) (ae_of_all _ fun y => ?_)
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun ω => ?_)
    · refine (integrable_const (exp (-zeroAction μ κ y))).mono'
        (mS.neg.exp.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact lo y ω
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (exp_pos _).le (hK1 _)
  unfold expect
  set N := ∫ y : ℝ, ∫ ω, K (y, ω) * exp (-action μ ℓ κ y (ψ ω)) ∂P
  set Z := ∫ y : ℝ, ∫ ω, exp (-action μ ℓ κ y (ψ ω)) ∂P
  set N0 := ∫ y : ℝ, ∫ ω, K (y, ω) * exp (-zeroAction μ κ y) ∂P
  set Z0 := ∫ y : ℝ, exp (-zeroAction μ κ y)
  have hZ : 0 ≤ Z := (abs_nonneg _).trans hN
  have q : |N / Z| ≤ 1 := by rw [abs_div, abs_of_nonneg hZ]; exact div_le_one_of_le₀ hN hZ
  have c : N / Z * Z = N := div_mul_cancel_of_imp fun z => abs_nonpos_iff.mp (hN.trans z.le)
  have e : N / Z - N0 / Z0 = (N / Z * (Z0 - Z) + (N - N0)) / Z0 := by
    rw [mul_sub, c]; field_simp; ring
  rw [e, abs_div, abs_of_pos p]
  gcongr
  calc _ ≤ |N / Z * (Z0 - Z)| + |N - N0| := abs_add_le _ _
    _ ≤ 1 * err μ κ (ℓ ^ 2 * G) + err μ κ (ℓ ^ 2 * G) := by
        rw [abs_mul]
        refine add_le_add (mul_le_mul q ?_ (abs_nonneg _) zero_le_one) a
        rw [abs_sub_comm]; exact b
    _ = _ := by ring

/-- **Theorem 3.**  Take any sequence of regularised free fields `ψ n` with variance `G n` and couplings
`λ n = (ℓ n)^4` with `√(λ n) G n → 0`.  Then the law of the rescaled constant mode `y = λ^(1/4) φ₀`
converges to the density `exp(-V(y⁴/4 + κ y²/2))`, up to normalisation, on all bounded measurable `F`. -/
theorem constant_mode_limit (hV : 0 < vol μ) (κ : ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (ψ : ∀ n, Ω n → X → ℝ)
    (G ℓ : ℕ → ℝ) (h : ∀ n, FreeField μ (P n) (ψ n) (G n))
    (hε : Tendsto (fun n => ℓ n ^ 2 * G n) atTop (𝓝 0))
    (F : ℝ → ℝ) (hF : Measurable F) (hF1 : ∀ y, |F y| ≤ 1) :
    Tendsto (fun n => expect μ (P n) (ψ n) (ℓ n) κ (fun z => F z.1)) atTop
      (𝓝 ((∫ y : ℝ, F y * exp (-zeroAction μ κ y)) / ∫ y : ℝ, exp (-zeroAction μ κ y))) := by
  have e0 : Tendsto (fun n => err μ κ (ℓ n ^ 2 * G n)) atTop (𝓝 0) := by
    simp only [err_eq hV]
    simpa using (hε.mul_const (2 * vol μ * ∫ y : ℝ, y ^ 2 * exp (-zeroAction μ κ y))).add
      ((hε.pow 2).mul_const (9 / 4 * vol μ * ∫ y : ℝ, exp (-zeroAction μ κ y)))
  have key : ∀ F : ℝ → ℝ, Measurable F → (∀ y, |F y| ≤ 1) →
      Tendsto (fun n => ∫ y : ℝ, ∫ ω, F y * exp (-action μ (ℓ n) κ y (ψ n ω)) ∂(P n)) atTop
        (𝓝 (∫ y : ℝ, F y * exp (-zeroAction μ κ y))) := fun F hF hF1 => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) e0
    have := main_estimate hV (h n) (ℓ n) κ (fun z => F z.1) (hF.comp measurable_fst) (fun z => hF1 _)
    simpa using this
  have hd := key (fun _ => 1) measurable_const (by simp)
  simp only [one_mul] at hd
  exact (key F hF hF1).div hd (weight_pos hV κ).ne'

/-- **Asymptotic independence.**  Joint observables `F(y) H(ω)` factorise in the same limit. -/
theorem joint_limit (hV : 0 < vol μ) (κ : ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (ψ : ∀ n, Ω n → X → ℝ)
    (G ℓ : ℕ → ℝ) (h : ∀ n, FreeField μ (P n) (ψ n) (G n))
    (hε : Tendsto (fun n => ℓ n ^ 2 * G n) atTop (𝓝 0))
    (F : ℝ → ℝ) (hF : Measurable F) (hF1 : ∀ y, |F y| ≤ 1)
    (H : ∀ n, Ω n → ℝ) (hH : ∀ n, Measurable (H n)) (hH1 : ∀ n ω, |H n ω| ≤ 1) (m : ℝ)
    (hm : Tendsto (fun n => ∫ ω, H n ω ∂(P n)) atTop (𝓝 m)) :
    Tendsto (fun n => expect μ (P n) (ψ n) (ℓ n) κ (fun z => F z.1 * H n z.2)) atTop
      (𝓝 ((∫ y : ℝ, F y * exp (-zeroAction μ κ y)) / (∫ y : ℝ, exp (-zeroAction μ κ y)) * m)) := by
  have e0 : Tendsto (fun n => err μ κ (ℓ n ^ 2 * G n)) atTop (𝓝 0) := by
    simp only [err_eq hV]
    simpa using (hε.mul_const (2 * vol μ * ∫ y : ℝ, y ^ 2 * exp (-zeroAction μ κ y))).add
      ((hε.pow 2).mul_const (9 / 4 * vol μ * ∫ y : ℝ, exp (-zeroAction μ κ y)))
  have num : Tendsto (fun n => (∫ y : ℝ, ∫ ω, F y * H n ω * exp (-action μ (ℓ n) κ y (ψ n ω)) ∂(P n))
      - (∫ y : ℝ, F y * exp (-zeroAction μ κ y)) * ∫ ω, H n ω ∂(P n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) e0
    have := main_estimate hV (h n) (ℓ n) κ (fun z => F z.1 * H n z.2)
      ((hF.comp measurable_fst).mul ((hH n).comp measurable_snd)) (fun z => by
        rw [abs_mul]; simpa using mul_le_mul (hF1 z.1) (hH1 n z.2) (abs_nonneg _) zero_le_one)
    have e : (∫ y : ℝ, ∫ ω, F y * H n ω * exp (-zeroAction μ κ y) ∂(P n))
        = (∫ y : ℝ, F y * exp (-zeroAction μ κ y)) * ∫ ω, H n ω ∂(P n) := by
      rw [← integral_mul_const]; congr 1; ext y
      rw [← integral_const_mul]; congr 1; ext ω; ring
    simp only [e] at this
    exact this
  have num' := num.add (hm.const_mul (∫ y : ℝ, F y * exp (-zeroAction μ κ y)))
  simp only [sub_add_cancel, zero_add] at num'
  have hd : Tendsto (fun n => ∫ y : ℝ, ∫ ω, exp (-action μ (ℓ n) κ y (ψ n ω)) ∂(P n)) atTop
      (𝓝 (∫ y : ℝ, exp (-zeroAction μ κ y))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) e0
    have := main_estimate hV (h n) (ℓ n) κ (fun _ => 1) measurable_const (by simp)
    simpa using this
  have := num'.div hd (weight_pos hV κ).ne'
  rw [div_mul_eq_mul_div]
  exact this

end DSTriviality
