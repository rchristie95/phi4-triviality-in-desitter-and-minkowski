import DSTriviality.WickField

/-!
# Theorem 4: the law of the constant mode, assembled

Steps (i), (iv) and (v) of the proof are put together for the regularised action with the one-loop counterterm.
The variance bounds that the note derives from the Brascamp--Lieb inequality, rotation invariance and the covariance
cascade enter as the hypothesis `VarianceBounds`.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {μ : Measure X} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → X → ℝ} {G : ℝ}

/-- What steps (ii)--(iv) of the note give, as a hypothesis.  Expectations are in the measure proportional to
`exp(-t W_s) P`.  `I` is `∫ G(x,z)² dz`, and the bounds `|I₃| ≤ G I`, `I₄ ≤ G² I` are already inserted.
The last term of `varW` contains the mean of the second Wick power. -/
structure VarianceBounds (μ : Measure X) (P : Measure Ω) (ψ : Ω → X → ℝ) (G ℓ κ γ I : ℝ) : Prop where
  var2 : ∀ s, ∀ t ∈ Set.Icc (0:ℝ) 1,
    tcov P (wickW μ ψ G ℓ κ s) t (sp μ ψ (w2 G)) (sp μ ψ (w2 G)) ≤ 4 * γ ^ 2 * (vol μ * I)
  var3 : ∀ s, ∀ t ∈ Set.Icc (0:ℝ) 1,
    tcov P (wickW μ ψ G ℓ κ s) t (sp μ ψ (w3 G)) (sp μ ψ (w3 G)) ≤ 36 * γ ^ 3 * (vol μ * (G * I))
  varW : ∀ s, ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P (wickW μ ψ G ℓ κ s) t (wickW μ ψ G ℓ κ s) (wickW μ ψ G ℓ κ s)
    ≤ (12 * γ ^ 2 * (3 / 2 * s ^ 2 + κ / 2) ^ 2 * ℓ ^ 4 * (vol μ * I) + 108 * γ ^ 3 * ℓ ^ 6 * s ^ 2 * (vol μ * (G * I))
        + 108 * γ ^ 4 * ℓ ^ 8 * (vol μ * (G ^ 2 * I)))
      + 27 * γ ^ 2 * ℓ ^ 8 * (I / vol μ) * tm P (wickW μ ψ G ℓ κ s) t (sp μ ψ (w2 G)) ^ 2

/-- `r(s) = E exp(-W_s)`. -/
noncomputable def rfun (μ : Measure X) (P : Measure Ω) (ψ : Ω → X → ℝ) (G ℓ κ s : ℝ) : ℝ :=
  ∫ ω, exp (-wickW μ ψ G ℓ κ s ω) ∂P

namespace WickField

lemma rfun_pos (h : WickField μ P ψ G) (ℓ κ s : ℝ) : 0 < rfun μ P ψ G ℓ κ s := by
  obtain ⟨C, hC, low⟩ := h.W_lower ℓ κ |s|
  have := tilt_pos (P := P) (h.meas_W ℓ κ s) (low s le_rfl) hC (t := 1) (by simp)
  simpa [rfun] using this

/-- Derivative of `log r`: a combination of two tilted means. -/
lemma log_rfun_deriv (h : WickField μ P ψ G) (ℓ κ s : ℝ) :
    HasDerivAt (fun s => log (rfun μ P ψ G ℓ κ s))
      (-(3 * s * ℓ ^ 2 * tm P (wickW μ ψ G ℓ κ s) 1 (sp μ ψ (w2 G))
        + ℓ ^ 3 * tm P (wickW μ ψ G ℓ κ s) 1 (sp μ ψ (w3 G)))) s := by
  obtain ⟨C, hC, low⟩ := h.W_lower ℓ κ (|s| + 1)
  have i2 : Integrable (sp μ ψ (w2 G)) P := (h.memLp_sp (quartic_w2 G)).integrable one_le_two
  have i3 : Integrable (sp μ ψ (w3 G)) P := (h.memLp_sp (quartic_w3 G)).integrable one_le_two
  have m2 := h.meas_sp (quartic_w2 G)
  have m3 := h.meas_sp (quartic_w3 G)
  have near : ∀ x ∈ Metric.ball s 1, |x| ≤ |s| + 1 := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := abs_sub_abs_le_abs_sub x s
    linarith
  have elow : ∀ x ∈ Metric.ball s 1, ∀ ω, exp (-wickW μ ψ G ℓ κ x ω) ≤ exp C := fun x hx ω =>
    exp_le_exp.mpr (by linarith [low x (near x hx) ω])
  have hs : s ∈ Metric.ball s 1 := Metric.mem_ball_self one_pos
  have int0 : Integrable (fun ω => exp (-wickW μ ψ G ℓ κ s ω)) P :=
    (integrable_const (exp C)).mono' (h.meas_W ℓ κ s).neg.exp.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact elow s hs ω)
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun x ω => exp (-wickW μ ψ G ℓ κ x ω))
    (F' := fun x ω => -(3 * x * ℓ ^ 2 * sp μ ψ (w2 G) ω + ℓ ^ 3 * sp μ ψ (w3 G) ω) * exp (-wickW μ ψ G ℓ κ x ω))
    (bound := fun ω => (3 * (|s| + 1) * ℓ ^ 2 * |sp μ ψ (w2 G) ω| + |ℓ ^ 3| * |sp μ ψ (w3 G) ω|) * exp C)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun x => (h.meas_W ℓ κ x).neg.exp.aestronglyMeasurable) int0
    ((((m2.const_mul _).add (m3.const_mul _)).neg.mul (h.meas_W ℓ κ s).neg.exp).aestronglyMeasurable)
    (ae_of_all _ fun ω x hx => ?_) (((i2.abs.const_mul _).add (i3.abs.const_mul _)).mul_const _)
    (ae_of_all _ fun ω x _ => ?_)).2
  · have r0 := h.rfun_pos ℓ κ s
    refine (d.log r0.ne').congr_deriv ?_
    have E : ∀ f : Ω → ℝ, Integrable f P → Integrable (fun ω => f ω * exp (-wickW μ ψ G ℓ κ s ω)) P := fun f hf => by
      simpa using tilted_int (P := P) (h.meas_W ℓ κ s) (low s (near s hs)) hC hf (t := 1) (by simp)
    have e : ∫ ω, -(3 * s * ℓ ^ 2 * sp μ ψ (w2 G) ω + ℓ ^ 3 * sp μ ψ (w3 G) ω) * exp (-wickW μ ψ G ℓ κ s ω) ∂P
        = -(3 * s * ℓ ^ 2 * (∫ ω, sp μ ψ (w2 G) ω * exp (-wickW μ ψ G ℓ κ s ω) ∂P)
          + ℓ ^ 3 * ∫ ω, sp μ ψ (w3 G) ω * exp (-wickW μ ψ G ℓ κ s ω) ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((E _ i2).const_mul _) ((E _ i3).const_mul _),
        ← integral_neg]
      congr 1; ext ω; ring
    rw [e]
    simp only [tm, one_mul]
    ring
  · rw [norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _), norm_neg, Real.norm_eq_abs]
    refine mul_le_mul ?_ (elow x hx ω) (exp_pos _).le (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (ℓ ^ 3), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ℓ), abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have := near x hx
    gcongr
  · have h1 : HasDerivAt (fun x => -wickW μ ψ G ℓ κ x ω)
        (-(3 * x * ℓ ^ 2 * sp μ ψ (w2 G) ω + ℓ ^ 3 * sp μ ψ (w3 G) ω)) x := by
      have a := (((((hasDerivAt_pow 2 x).const_mul (3 / 2)).add_const (κ / 2)).mul_const (ℓ ^ 2)).mul_const
        (sp μ ψ (w2 G) ω))
      have b := ((hasDerivAt_id x).const_mul (ℓ ^ 3)).mul_const (sp μ ψ (w3 G) ω)
      exact ((a.add b).add_const (ℓ ^ 4 / 4 * sp μ ψ (w4 G) ω)).neg.congr_deriv (by push_cast; ring)
    exact h1.exp.congr_deriv (by ring)

/-- The constant `c` in `Var(W_s) ≤ 2 c V I (1 + s²)²`. -/
noncomputable def varC (κ γ K : ℝ) : ℝ :=
  12 * γ ^ 2 * (3 / 2 + |κ| / 2) ^ 2 + 108 * γ ^ 3 * K + 108 * γ ^ 4 * K ^ 2

/-- The constant in the bound on `log r`. -/
noncomputable def lawC (V κ γ K : ℝ) : ℝ :=
  4 * V * (3 * √(8 * γ ^ 2 * varC κ γ K) + √(72 * γ ^ 3 * varC κ γ K * K))

/-- The explicit part of the variance bound is at most `c V I (1 + s²)²`. -/
lemma explicit_le {V ℓ κ γ I K : ℝ} (hV : 0 ≤ V) (hG : 0 ≤ G) (hI : 0 ≤ I) (hγ : 0 ≤ γ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hK : ℓ ^ 4 * G ≤ K) (x : ℝ) :
    12 * γ ^ 2 * (3 / 2 * x ^ 2 + κ / 2) ^ 2 * ℓ ^ 4 * (V * I) + 108 * γ ^ 3 * ℓ ^ 6 * x ^ 2 * (V * (G * I))
        + 108 * γ ^ 4 * ℓ ^ 8 * (V * (G ^ 2 * I)) ≤ varC κ γ K * (V * I) * (1 + x ^ 2) ^ 2 := by
  have K0 : 0 ≤ K := (by positivity : 0 ≤ ℓ ^ 4 * G).trans hK
  have VI : 0 ≤ V * I := by positivity
  have x2 := sq_nonneg x
  have one : 1 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
  have l4 : ℓ ^ 4 ≤ 1 := pow_le_one₀ hℓ.le hℓ1
  have l2 : ℓ ^ 2 ≤ 1 := pow_le_one₀ hℓ.le hℓ1
  have t1 : (3 / 2 * x ^ 2 + κ / 2) ^ 2 ≤ (3 / 2 + |κ| / 2) ^ 2 * (1 + x ^ 2) ^ 2 := by
    rw [← mul_pow]
    refine sq_le_sq' ?_ ?_ <;> nlinarith [neg_abs_le κ, le_abs_self κ, abs_nonneg κ, mul_nonneg (abs_nonneg κ) x2]
  have t1' : (3 / 2 * x ^ 2 + κ / 2) ^ 2 * ℓ ^ 4 ≤ (3 / 2 + |κ| / 2) ^ 2 * (1 + x ^ 2) ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) l4).trans t1
  have t2 : ℓ ^ 6 * x ^ 2 * G ≤ K * (1 + x ^ 2) ^ 2 := by
    have a : ℓ ^ 2 * x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right l2 x2
      nlinarith
    calc ℓ ^ 6 * x ^ 2 * G = (ℓ ^ 4 * G) * (ℓ ^ 2 * x ^ 2) := by ring
      _ ≤ K * (1 + x ^ 2) ^ 2 := mul_le_mul hK a (by positivity) K0
  have t3 : ℓ ^ 8 * G ^ 2 ≤ K ^ 2 * (1 + x ^ 2) ^ 2 := by
    calc ℓ ^ 8 * G ^ 2 = (ℓ ^ 4 * G) ^ 2 * 1 := by ring
      _ ≤ K ^ 2 * (1 + x ^ 2) ^ 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hK 2) one zero_le_one (by positivity)
  calc _ = (12 * γ ^ 2 * ((3 / 2 * x ^ 2 + κ / 2) ^ 2 * ℓ ^ 4) + 108 * γ ^ 3 * (ℓ ^ 6 * x ^ 2 * G)
        + 108 * γ ^ 4 * (ℓ ^ 8 * G ^ 2)) * (V * I) := by ring
    _ ≤ (12 * γ ^ 2 * ((3 / 2 + |κ| / 2) ^ 2 * (1 + x ^ 2) ^ 2) + 108 * γ ^ 3 * (K * (1 + x ^ 2) ^ 2)
        + 108 * γ ^ 4 * (K ^ 2 * (1 + x ^ 2) ^ 2)) * (V * I) := by gcongr
    _ = _ := by unfold varC; ring

/-- The derivative of `log r` at each point: steps (iv) and (v). -/
lemma log_rfun_slope (h : WickField μ P ψ G) {ℓ κ γ I K : ℝ} (vb : VarianceBounds μ P ψ G ℓ κ γ I) (hV : 0 < vol μ)
    (hG : 0 ≤ G) (hI : 0 ≤ I) (hγ : 0 ≤ γ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hK : ℓ ^ 4 * G ≤ K)
    (small : 108 * γ ^ 4 * ℓ ^ 8 * I ^ 2 ≤ 1 / 2) (x : ℝ) :
    |-(3 * x * ℓ ^ 2 * tm P (wickW μ ψ G ℓ κ x) 1 (sp μ ψ (w2 G))
      + ℓ ^ 3 * tm P (wickW μ ψ G ℓ κ x) 1 (sp μ ψ (w3 G)))|
      ≤ vol μ * (3 * √(8 * γ ^ 2 * varC κ γ K) + √(72 * γ ^ 3 * varC κ γ K * K)) * (ℓ * I)
        * ((1 + |x|) * (1 + x ^ 2)) := by
  have K0 : 0 ≤ K := (by positivity : 0 ≤ ℓ ^ 4 * G).trans hK
  have c0 : 0 ≤ varC κ γ K := by unfold varC; positivity
  have D1 := explicit_le (G := G) (κ := κ) hV.le hG hI hγ hℓ hℓ1 hK x
  set V := vol μ
  set c := varC κ γ K
  set a := √(8 * γ ^ 2 * c)
  set b := √(72 * γ ^ 3 * c * K)
  have a2 : a ^ 2 = 8 * γ ^ 2 * c := Real.sq_sqrt (by positivity)
  have b2 : b ^ 2 = 72 * γ ^ 3 * c * K := Real.sq_sqrt (by positivity)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  obtain ⟨C, hC, low⟩ := h.W_lower ℓ κ |x|
  have mW := h.meas_W ℓ κ x
  have lowx := low x le_rfl
  have feed : 27 * γ ^ 2 * ℓ ^ 8 * (I / V) * (4 * γ ^ 2 * (V * I)) ≤ 1 / 2 := by
    have : 27 * γ ^ 2 * ℓ ^ 8 * (I / V) * (4 * γ ^ 2 * (V * I)) = 108 * γ ^ 4 * ℓ ^ 8 * I ^ 2 := by
      field_simp; ring
    rw [this]; exact small
  have L2 := h.memLp_sp (quartic_w2 G)
  have L3 := h.memLp_sp (quartic_w3 G)
  have LW := h.memLp_W ℓ κ x
  have vW : ∀ t ∈ Set.Icc (0:ℝ) 1, tcov P (wickW μ ψ G ℓ κ x) t (wickW μ ψ G ℓ κ x) (wickW μ ψ G ℓ κ x)
      ≤ 2 * (c * (V * I) * (1 + x ^ 2) ^ 2) :=
    self_consistent (P := P) mW lowx hC L2 LW h.mean_w2 (by positivity) (by positivity) (by positivity) feed (vb.var2 x)
      fun t ht => (vb.varW x t ht).trans (add_le_add D1 le_rfl)
  have m2 := tm_sq_le (P := P) mW lowx hC L2 LW h.mean_w2 (by positivity) (by positivity) (vb.var2 x) vW 1 (by simp)
  have m3 := tm_sq_le (P := P) mW lowx hC L3 LW h.mean_w3 (by positivity) (by positivity) (vb.var3 x) vW 1 (by simp)
  set M2 := tm P (wickW μ ψ G ℓ κ x) 1 (sp μ ψ (w2 G))
  set M3 := tm P (wickW μ ψ G ℓ κ x) 1 (sp μ ψ (w3 G))
  have B2 : |M2| ≤ V * I * a * (1 + x ^ 2) := by
    refine abs_le_of_sq_le_sq (m2.trans (le_of_eq ?_)) (by positivity)
    calc _ = (V * I) ^ 2 * (8 * γ ^ 2 * c) * (1 + x ^ 2) ^ 2 := by ring
      _ = _ := by rw [← a2]; ring
  have B3 : |ℓ ^ 3 * M3| ≤ ℓ * (V * I) * b * (1 + x ^ 2) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (ℓ ^ 3 * M3) ^ 2 = ℓ ^ 6 * M3 ^ 2 := by ring
      _ ≤ ℓ ^ 6 * (36 * γ ^ 3 * (V * (G * I)) * (2 * (c * (V * I) * (1 + x ^ 2) ^ 2))) :=
          mul_le_mul_of_nonneg_left m3 (by positivity)
      _ = ℓ ^ 2 * (V * I) ^ 2 * (72 * γ ^ 3 * c * (ℓ ^ 4 * G)) * (1 + x ^ 2) ^ 2 := by ring
      _ ≤ ℓ ^ 2 * (V * I) ^ 2 * (72 * γ ^ 3 * c * K) * (1 + x ^ 2) ^ 2 := by gcongr
      _ = _ := by rw [← b2]; ring
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  have l2 : ℓ ^ 2 ≤ ℓ := by nlinarith
  calc |3 * x * ℓ ^ 2 * M2| + |ℓ ^ 3 * M3| = 3 * |x| * ℓ ^ 2 * |M2| + |ℓ ^ 3 * M3| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ℓ), abs_of_pos (by norm_num : (0:ℝ) < 3)]
    _ ≤ 3 * |x| * ℓ * (V * I * a * (1 + x ^ 2)) + ℓ * (V * I) * b * (1 + x ^ 2) := by gcongr
    _ = V * (ℓ * I) * (1 + x ^ 2) * (3 * a * |x| + b) := by ring
    _ ≤ V * (ℓ * I) * (1 + x ^ 2) * ((3 * a + b) * (1 + |x|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg b0 (abs_nonneg x)]
    _ = _ := by ring

/-- **Step (v).**  `|log r(s) - log r(0)| ≤ C λ^(1/4) I (1 + s⁴)`. -/
theorem log_rfun_bound (h : WickField μ P ψ G) {ℓ κ γ I K : ℝ} (vb : VarianceBounds μ P ψ G ℓ κ γ I) (hV : 0 < vol μ)
    (hG : 0 ≤ G) (hI : 0 ≤ I) (hγ : 0 ≤ γ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hK : ℓ ^ 4 * G ≤ K)
    (small : 108 * γ ^ 4 * ℓ ^ 8 * I ^ 2 ≤ 1 / 2) (s : ℝ) :
    |log (rfun μ P ψ G ℓ κ s) - log (rfun μ P ψ G ℓ κ 0)| ≤ lawC (vol μ) κ γ K * (ℓ * I) * (1 + s ^ 4) := by
  have der := h.log_rfun_slope vb hV hG hI hγ hℓ hℓ1 hK small
  have e : lawC (vol μ) κ γ K
      = 4 * (vol μ * (3 * √(8 * γ ^ 2 * varC κ γ K) + √(72 * γ ^ 3 * varC κ γ K * K))) := by unfold lawC; ring
  rw [e]
  set A := vol μ * (3 * √(8 * γ ^ 2 * varC κ γ K) + √(72 * γ ^ 3 * varC κ γ K * K))
  have A0 : 0 ≤ A := by positivity
  have mv := (convex_uIcc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => log (rfun μ P ψ G ℓ κ x)) (C := A * (ℓ * I) * ((1 + |s|) * (1 + s ^ 2)))
    (fun x _ => (h.log_rfun_deriv ℓ κ x).hasDerivWithinAt)
    (fun x hx => by
      have hx' : |x| ≤ |s| := by simpa using Set.abs_sub_left_of_mem_uIcc hx
      rw [Real.norm_eq_abs]
      refine (der x).trans ?_
      have : x ^ 2 ≤ s ^ 2 := sq_le_sq.2 hx'
      gcongr)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at mv
  refine mv.trans ?_
  have poly : (1 + |s|) * (1 + s ^ 2) * |s| ≤ 4 * (1 + s ^ 4) := by
    rw [← sq_abs s, show s ^ 4 = |s| ^ 4 from ((by decide : Even 4).pow_abs s).symm]
    nlinarith [sq_nonneg (|s| ^ 2 - 1), sq_nonneg (|s| ^ 2 - |s|), sq_nonneg (|s| - 1), sq_nonneg (|s| ^ 2)]
  calc _ = A * (ℓ * I) * ((1 + |s|) * (1 + s ^ 2) * |s|) := by ring
    _ ≤ A * (ℓ * I) * (4 * (1 + s ^ 4)) := mul_le_mul_of_nonneg_left poly (by positivity)
    _ = _ := by ring

end WickField

/-! ## The theorem -/

/-- Expectation of a function of the rescaled constant mode in the regularised theory with the counterterm. -/
noncomputable def ctExpect (μ : Measure X) (P : Measure Ω) (ψ : Ω → X → ℝ) (G ℓ κ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∫ s : ℝ, ∫ ω, F s * exp (-ctAction μ ψ G ℓ κ s ω) ∂P) / ∫ s : ℝ, ∫ ω, exp (-ctAction μ ψ G ℓ κ s ω) ∂P

/-- The expectation is that of the quartic weight tilted by `log r(s) - log r(0)`. -/
lemma ctExpect_eq (h : WickField μ P ψ G) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (κ : ℝ) (F : ℝ → ℝ) :
    ctExpect μ P ψ G ℓ κ F = (∫ s, F s * exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))
        + (log (rfun μ P ψ G ℓ κ s) - log (rfun μ P ψ G ℓ κ 0))))
      / ∫ s, exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2)) + (log (rfun μ P ψ G ℓ κ s) - log (rfun μ P ψ G ℓ κ 0))) := by
  set c := vol μ * (κ * ℓ ^ 2 * G / 2 - 3 / 4 * ℓ ^ 4 * G ^ 2)
  set k := exp (-c) * rfun μ P ψ G ℓ κ 0 with hk
  set w : ℝ → ℝ := fun s => exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))
      + (log (rfun μ P ψ G ℓ κ s) - log (rfun μ P ψ G ℓ κ 0))) with hw
  have r0 := h.rfun_pos ℓ κ 0
  have k0 : k ≠ 0 := (mul_pos (exp_pos _) r0).ne'
  have e : ∀ s, ∫ ω, exp (-ctAction μ ψ G ℓ κ s ω) ∂P = k * w s := fun s => by
    have e1 : ∀ ω, exp (-ctAction μ ψ G ℓ κ s ω) = exp (-(zeroAction μ κ s + c)) * exp (-wickW μ ψ G ℓ κ s ω) :=
      fun ω => by rw [h.action_split hℓ, ← exp_add]; congr 1; ring
    simp only [e1]
    rw [integral_const_mul]
    change exp (-(zeroAction μ κ s + c)) * rfun μ P ψ G ℓ κ s = k * w s
    simp only [hw]
    rw [exp_add, exp_sub, exp_log (h.rfun_pos ℓ κ s), exp_log r0, hk, neg_add, exp_add]
    unfold zeroAction
    field_simp
  unfold ctExpect
  have e2 : ∀ s, ∫ ω, F s * exp (-ctAction μ ψ G ℓ κ s ω) ∂P = k * (F s * w s) := fun s => by
    rw [integral_const_mul, e]; ring
  simp only [e, e2]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ k0]

/-- **Theorem 4, the law of the constant mode, given the variance bounds.**  Let `λ_n = (ℓ n)^4 → 0` with `λ_n G_n`
bounded and `λ_n^(1/4) I_n → 0`.  Then the law of `y = λ^(1/4) φ₀` in the theory with bare mass `κ √λ - 3 λ G`
converges to the quartic law on every bounded measurable function. -/
theorem oneloop_law (hV : 0 < vol μ) (κ γ K : ℝ) (hγ : 0 ≤ γ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (ψ : ∀ n, Ω n → X → ℝ) (G ℓ I : ℕ → ℝ)
    (h : ∀ n, WickField μ (P n) (ψ n) (G n)) (vb : ∀ n, VarianceBounds μ (P n) (ψ n) (G n) (ℓ n) κ γ (I n))
    (hG : ∀ n, 0 ≤ G n) (hI : ∀ n, 0 ≤ I n) (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hK : ∀ n, ℓ n ^ 4 * G n ≤ K) (hI0 : Tendsto (fun n => ℓ n * I n) atTop (𝓝 0))
    (F : ℝ → ℝ) (hF : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) :
    Tendsto (fun n => ctExpect μ (P n) (ψ n) (G n) (ℓ n) κ F) atTop
      (𝓝 ((∫ s, F s * exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))))
        / ∫ s, exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))))) := by
  have e1 : ∀ᶠ n in atTop, ℓ n ≤ 1 := hℓ0.eventually_le_const one_pos
  have e2 : ∀ᶠ n in atTop, 108 * γ ^ 4 * (ℓ n * I n) ^ 2 ≤ 1 / 2 := by
    have : Tendsto (fun n => 108 * γ ^ 4 * (ℓ n * I n) ^ 2) atTop (𝓝 0) := by
      simpa using (hI0.pow 2).const_mul (108 * γ ^ 4)
    exact this.eventually_le_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
  rw [← tendsto_add_atTop_iff_nat N]
  simp only [ctExpect_eq (h _) (hℓ _).ne']
  refine tilted_law hV κ (fun n s => log (rfun μ (P (n + N)) (ψ (n + N)) (G (n + N)) (ℓ (n + N)) κ s)
      - log (rfun μ (P (n + N)) (ψ (n + N)) (G (n + N)) (ℓ (n + N)) κ 0))
    (fun n => WickField.lawC (vol μ) κ γ K * (ℓ (n + N) * I (n + N))) (fun n => ?_) (fun n s => ?_) ?_ F hF hF1
  · have c : Continuous fun s => log (rfun μ (P (n + N)) (ψ (n + N)) (G (n + N)) (ℓ (n + N)) κ s) :=
      continuous_iff_continuousAt.2 fun s => ((h (n + N)).log_rfun_deriv _ κ s).continuousAt
    exact (c.sub continuous_const).measurable
  · obtain ⟨l1, sm⟩ := hN (n + N) (Nat.le_add_left N n)
    refine (h (n + N)).log_rfun_bound (vb _) hV (hG _) (hI _) hγ (hℓ _) l1 (hK _) (le_trans ?_ sm) s
    have l0 := (hℓ (n + N)).le
    have : ℓ (n + N) ^ 8 ≤ ℓ (n + N) ^ 2 := pow_le_pow_of_le_one l0 l1 (by norm_num)
    calc 108 * γ ^ 4 * ℓ (n + N) ^ 8 * I (n + N) ^ 2 ≤ 108 * γ ^ 4 * ℓ (n + N) ^ 2 * I (n + N) ^ 2 := by gcongr
      _ = _ := by ring
  · have := (hI0.comp (tendsto_add_atTop_nat N)).const_mul (WickField.lawC (vol μ) κ γ K)
    simpa using this

end DSTriviality
