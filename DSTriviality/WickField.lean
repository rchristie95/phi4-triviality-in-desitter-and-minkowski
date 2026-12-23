import DSTriviality.OneLoop
import DSTriviality.Tilt

/-!
# The regularised action with the one-loop counterterm

Step (i) of the proof of Theorem 4 for the action itself, and the integrability facts that the later steps need.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The regularised free field without constant mode, now with the exact low moments of a Gaussian field. -/
structure WickField (μ : Measure X) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (ψ : Ω → X → ℝ) (G : ℝ) : Prop extends FreeField μ P ψ G where
  int8 : ∀ ω, Integrable (fun x => ψ ω x ^ 8) μ
  mom8_int : ∀ x, Integrable (fun ω => ψ ω x ^ 8) P
  mom8 : ∃ C, ∀ x, ∫ ω, ψ ω x ^ 8 ∂P ≤ C
  mom1_eq : ∀ x, ∫ ω, ψ ω x ∂P = 0
  mom2_eq : ∀ x, ∫ ω, ψ ω x ^ 2 ∂P = G
  mom3_eq : ∀ x, ∫ ω, ψ ω x ^ 3 ∂P = 0
  mom4_eq : ∀ x, ∫ ω, ψ ω x ^ 4 ∂P = 3 * G ^ 2

/-- The second, third and fourth Wick powers. -/
def w2 (G p : ℝ) : ℝ := p ^ 2 - G
def w3 (G p : ℝ) : ℝ := p ^ 3 - 3 * G * p
def w4 (G p : ℝ) : ℝ := p ^ 4 - 6 * G * p ^ 2 + 3 * G ^ 2

/-- Integral over space of a function of the field. -/
noncomputable def sp (μ : Measure X) (ψ : Ω → X → ℝ) (h : ℝ → ℝ) (ω : Ω) : ℝ := ∫ x, h (ψ ω x) ∂μ

/-- The interaction `W_s` of step (i), with `ℓ = λ^(1/4)`. -/
noncomputable def wickW (μ : Measure X) (ψ : Ω → X → ℝ) (G ℓ κ s : ℝ) (ω : Ω) : ℝ :=
  (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * sp μ ψ (w2 G) ω + ℓ ^ 3 * s * sp μ ψ (w3 G) ω + ℓ ^ 4 / 4 * sp μ ψ (w4 G) ω

/-- The regularised action, without the kinetic term of `ψ`, with bare mass `κ √λ - 3 λ G`. -/
noncomputable def ctAction (μ : Measure X) (ψ : Ω → X → ℝ) (G ℓ κ s : ℝ) (ω : Ω) : ℝ :=
  ∫ x, (ℓ ^ 4 / 4 * (s / ℓ + ψ ω x) ^ 4 + (κ * ℓ ^ 2 - 3 * ℓ ^ 4 * G) / 2 * (s / ℓ + ψ ω x) ^ 2) ∂μ

variable {μ : Measure X} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → X → ℝ} {G : ℝ}

namespace WickField

/-- Functions of at most quartic growth. -/
def Quartic (h : ℝ → ℝ) : Prop := Measurable h ∧ ∃ c, 0 ≤ c ∧ ∀ p, |h p| ≤ c * (1 + p ^ 4)

lemma sq_le_quartic (p : ℝ) : p ^ 2 ≤ 1 + p ^ 4 := by nlinarith [sq_nonneg (p ^ 2 - 1), sq_nonneg (p ^ 2)]

lemma abs_le_quartic (p : ℝ) : |p| ≤ 1 + p ^ 4 := by
  rw [abs_le]; constructor <;>
    nlinarith [sq_nonneg (p ^ 2 - 1), sq_nonneg (p - 1), sq_nonneg (p + 1), sq_nonneg (p ^ 2)]

lemma cube_le_quartic (p : ℝ) : |p ^ 3| ≤ 1 + p ^ 4 := by
  rw [abs_le]; constructor <;>
    nlinarith [sq_nonneg (p ^ 2 - 1), sq_nonneg (p ^ 2 - p), sq_nonneg (p ^ 2 + p), sq_nonneg (p ^ 2)]

lemma quartic_w2 (G : ℝ) : Quartic (w2 G) := by
  refine ⟨by unfold w2; fun_prop, 1 + |G|, by positivity, fun p => ?_⟩
  have h4 : 0 ≤ p ^ 4 := by positivity
  calc |w2 G p| ≤ |p ^ 2| + |G| := abs_sub _ _
    _ = p ^ 2 + |G| := by rw [abs_of_nonneg (sq_nonneg p)]
    _ ≤ (1 + p ^ 4) + |G| * (1 + p ^ 4) := by
        have := sq_le_quartic p
        nlinarith [mul_nonneg (abs_nonneg G) h4]
    _ = _ := by ring

lemma quartic_w3 (G : ℝ) : Quartic (w3 G) := by
  refine ⟨by unfold w3; fun_prop, 1 + 3 * |G|, by positivity, fun p => ?_⟩
  calc |w3 G p| ≤ |p ^ 3| + |3 * G * p| := abs_sub _ _
    _ = |p ^ 3| + 3 * |G| * |p| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    _ ≤ (1 + p ^ 4) + 3 * |G| * (1 + p ^ 4) :=
        add_le_add (cube_le_quartic p) (mul_le_mul_of_nonneg_left (abs_le_quartic p) (by positivity))
    _ = _ := by ring

lemma quartic_w4 (G : ℝ) : Quartic (w4 G) := by
  refine ⟨by unfold w4; fun_prop, 1 + 6 * |G| + 3 * G ^ 2, by positivity, fun p => ?_⟩
  have h4 : 0 ≤ p ^ 4 := by positivity
  calc |w4 G p| ≤ |p ^ 4 - 6 * G * p ^ 2| + |3 * G ^ 2| := abs_add_le _ _
    _ ≤ (|p ^ 4| + |6 * G * p ^ 2|) + |3 * G ^ 2| := add_le_add (abs_sub _ _) le_rfl
    _ = p ^ 4 + 6 * |G| * p ^ 2 + 3 * G ^ 2 := by
        rw [abs_of_nonneg h4, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p),
          abs_of_nonneg (by positivity : 0 ≤ 3 * G ^ 2), abs_of_pos (by norm_num : (0:ℝ) < 6)]
    _ ≤ (1 + p ^ 4) + 6 * |G| * (1 + p ^ 4) + 3 * G ^ 2 * (1 + p ^ 4) := by
        have a := mul_le_mul_of_nonneg_left (sq_le_quartic p) (by positivity : 0 ≤ 6 * |G|)
        have b := mul_nonneg (by positivity : 0 ≤ 3 * G ^ 2) h4
        linarith
    _ = _ := by ring

lemma int_sp (h : WickField μ P ψ G) {g : ℝ → ℝ} (hg : Quartic g) (ω : Ω) : Integrable (fun x => g (ψ ω x)) μ := by
  obtain ⟨mg, c, _, b⟩ := hg
  exact (((integrable_const (1:ℝ)).add (h.int4 ω)).const_mul c).mono'
    (mg.comp (h.measx ω)).aestronglyMeasurable (ae_of_all _ fun x => b _)

lemma meas_sp (h : WickField μ P ψ G) {g : ℝ → ℝ} (hg : Quartic g) : Measurable (sp μ ψ g) :=
  ((hg.1.comp h.meas).stronglyMeasurable.integral_prod_right').measurable

/-- Space integrals of functions of quartic growth are square integrable. -/
lemma memLp_sp (h : WickField μ P ψ G) {g : ℝ → ℝ} (hg : Quartic g) : MemLp (sp μ ψ g) 2 P := by
  obtain ⟨C8, hC8⟩ := h.mom8
  have q8 := (FreeField.prod_bound (μ := μ) h.meas 8 (by decide) C8 h.mom8_int hC8).1
  obtain ⟨mg, c, c0, b⟩ := id hg
  rw [memLp_two_iff_integrable_sq (h.meas_sp hg).aestronglyMeasurable]
  refine (((integrable_const (vol μ)).add q8).const_mul (2 * c ^ 2 * vol μ)).mono'
    ((h.meas_sp hg).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  -- `(∫ g)² ≤ V ∫ g²` and `g² ≤ 2 c² (1 + ψ⁸)`
  have i8 : Integrable (fun x => 2 * c ^ 2 * (1 + ψ ω x ^ 8)) μ := ((integrable_const _).add (h.int8 ω)).const_mul _
  have pt : ∀ x, g (ψ ω x) ^ 2 ≤ 2 * c ^ 2 * (1 + ψ ω x ^ 8) := fun x => by
    have h1 := b (ψ ω x)
    have h2 : g (ψ ω x) ^ 2 ≤ (c * (1 + ψ ω x ^ 4)) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (g (ψ ω x))]) ((le_abs_self _).trans h1)
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (ψ ω x ^ 4 - 1))]
  have ig2 : Integrable (fun x => g (ψ ω x) ^ 2) μ := i8.mono' ((mg.comp (h.measx ω)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt x)
  have cs : sp μ ψ g ω ^ 2 ≤ vol μ * ∫ x, g (ψ ω x) ^ 2 ∂μ := by
    have q : ∀ t : ℝ, 0 ≤ vol μ * (t * t) + (-2 * sp μ ψ g ω) * t + ∫ x, g (ψ ω x) ^ 2 ∂μ := fun t => by
      have nn : 0 ≤ ∫ x, (g (ψ ω x) - t) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
      have e : (fun x => (g (ψ ω x) - t) ^ 2) = fun x => g (ψ ω x) ^ 2 + (-2 * t * g (ψ ω x) + t * t) := by
        ext x; ring
      have i2 : Integrable (fun x => -2 * t * g (ψ ω x) + t * t) μ :=
        ((h.int_sp hg ω).const_mul _).add (integrable_const _)
      rw [e, integral_add ig2 i2, integral_add ((h.int_sp hg ω).const_mul _) (integrable_const _), integral_const_mul,
        integral_const] at nn
      simp only [smul_eq_mul] at nn
      unfold sp vol
      linarith
    have := discrim_le_zero q
    unfold discrim at this
    linarith
  have up : ∫ x, g (ψ ω x) ^ 2 ∂μ ≤ 2 * c ^ 2 * (vol μ + ∫ x, ψ ω x ^ 8 ∂μ) := by
    refine (integral_mono ig2 i8 pt).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const _) (h.int8 ω), integral_const]; simp [vol]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine cs.trans ((mul_le_mul_of_nonneg_left up vol_nonneg).trans (le_of_eq ?_))
  simp only [Pi.add_apply]; ring

lemma mean_sp (h : WickField μ P ψ G) {g : ℝ → ℝ} (hg : Quartic g) (g0 : ∀ x, ∫ ω, g (ψ ω x) ∂P = 0) :
    ∫ ω, sp μ ψ g ω ∂P = 0 := by
  obtain ⟨mg, c, _, b⟩ := hg
  have p4 := FreeField.prod_int (μ := μ) h.meas 4 (by decide) (3 * G ^ 2) h.mom4_int h.mom4
  have ip : Integrable (fun z : Ω × X => g (ψ z.1 z.2)) (P.prod μ) :=
    (((integrable_const (1:ℝ)).add p4).const_mul c).mono' (mg.comp h.meas).aestronglyMeasurable (ae_of_all _ fun z => b _)
  unfold sp
  rw [integral_integral_swap ip]
  simp [g0]

lemma mom1_int (h : WickField μ P ψ G) (x : X) : Integrable (fun ω => ψ ω x) P :=
  ((integrable_const (1:ℝ)).add (h.mom4_int x)).mono' (h.meas.comp measurable_prodMk_right).aestronglyMeasurable
    (ae_of_all _ fun ω => abs_le_quartic _)

lemma mom3_int (h : WickField μ P ψ G) (x : X) : Integrable (fun ω => ψ ω x ^ 3) P :=
  ((integrable_const (1:ℝ)).add (h.mom4_int x)).mono'
    ((h.meas.comp measurable_prodMk_right).pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω => cube_le_quartic _)

lemma mean_w2 (h : WickField μ P ψ G) : ∫ ω, sp μ ψ (w2 G) ω ∂P = 0 := h.mean_sp (quartic_w2 G) fun x => by
  unfold w2
  rw [integral_sub (h.mom2_int x) (integrable_const _), h.mom2_eq]; simp

lemma mean_w3 (h : WickField μ P ψ G) : ∫ ω, sp μ ψ (w3 G) ω ∂P = 0 := h.mean_sp (quartic_w3 G) fun x => by
  unfold w3
  rw [integral_sub (h.mom3_int x) ((h.mom1_int x).const_mul _), integral_const_mul, h.mom3_eq, h.mom1_eq]; simp

lemma memLp_W (h : WickField μ P ψ G) (ℓ κ s : ℝ) : MemLp (wickW μ ψ G ℓ κ s) 2 P :=
  (((h.memLp_sp (quartic_w2 G)).const_mul _).add ((h.memLp_sp (quartic_w3 G)).const_mul _)).add
    ((h.memLp_sp (quartic_w4 G)).const_mul _)

lemma meas_W (h : WickField μ P ψ G) (ℓ κ s : ℝ) : Measurable (wickW μ ψ G ℓ κ s) :=
  (((h.meas_sp (quartic_w2 G)).const_mul _).add ((h.meas_sp (quartic_w3 G)).const_mul _)).add
    ((h.meas_sp (quartic_w4 G)).const_mul _)

/-- **Step (i).**  The action splits into that of the constant mode, a constant, and `W_s`. -/
theorem action_split (h : WickField μ P ψ G) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (κ s : ℝ) (ω : Ω) :
    ctAction μ ψ G ℓ κ s ω = zeroAction μ κ s + vol μ * (κ * ℓ ^ 2 * G / 2 - 3 / 4 * ℓ ^ 4 * G ^ 2)
      + wickW μ ψ G ℓ κ s ω := by
  have i2 := h.int_sp (quartic_w2 G) ω
  have i3 := h.int_sp (quartic_w3 G) ω
  have i4 := h.int_sp (quartic_w4 G) ω
  have e : ∀ x, ℓ ^ 4 / 4 * (s / ℓ + ψ ω x) ^ 4 + (κ * ℓ ^ 2 - 3 * ℓ ^ 4 * G) / 2 * (s / ℓ + ψ ω x) ^ 2
      = (((s ^ 4 / 4 + κ * s ^ 2 / 2) + (κ * ℓ ^ 2 * G / 2 - 3 / 4 * ℓ ^ 4 * G ^ 2)) + ℓ * (s ^ 3 + κ * s) * ψ ω x)
        + (((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (ψ ω x) + ℓ ^ 3 * s * w3 G (ψ ω x)) + ℓ ^ 4 / 4 * w4 G (ψ ω x)) :=
    fun x => by rw [oneloop_split ℓ κ s (ψ ω x) G hℓ]; unfold w2 w3 w4; ring
  unfold ctAction
  simp only [e]
  have a1 : Integrable (fun x => ((s ^ 4 / 4 + κ * s ^ 2 / 2) + (κ * ℓ ^ 2 * G / 2 - 3 / 4 * ℓ ^ 4 * G ^ 2))
      + ℓ * (s ^ 3 + κ * s) * ψ ω x) μ := (integrable_const _).add ((h.int1 ω).const_mul _)
  have a2 : Integrable (fun x => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (ψ ω x) + ℓ ^ 3 * s * w3 G (ψ ω x)) μ :=
    (i2.const_mul _).add (i3.const_mul _)
  have a3 : Integrable (fun x => ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (ψ ω x) + ℓ ^ 3 * s * w3 G (ψ ω x))
      + ℓ ^ 4 / 4 * w4 G (ψ ω x)) μ := a2.add (i4.const_mul _)
  rw [integral_add a1 a3, integral_add (integrable_const _) ((h.int1 ω).const_mul _),
    integral_add a2 (i4.const_mul _), integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h.mean ω, integral_const]
  simp only [smul_eq_mul, zeroAction, wickW, sp, vol]
  ring

/-- `W_s` is bounded below, uniformly for bounded `s`. -/
lemma W_lower (h : WickField μ P ψ G) (ℓ κ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s, |s| ≤ R → ∀ ω, -C ≤ wickW μ ψ G ℓ κ s ω := by
  set g := ℓ ^ 2 * G with hg
  set B := R ^ 2 / 2 + |κ| / 2 + 3 / 2 * |g| + 1 with hB
  set c := 2 * B ^ 2 + 9 / 4 * g ^ 2 * R ^ 2 + (3 / 2 * R ^ 2 + |κ| / 2) * |g| with hc
  have c0 : 0 ≤ c := by positivity
  refine ⟨vol μ * c, mul_nonneg vol_nonneg c0, fun s hs ω => ?_⟩
  have s2 : s ^ 2 ≤ R ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have pt : ∀ p : ℝ, -c ≤ ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G p + ℓ ^ 3 * s * w3 G p) + ℓ ^ 4 / 4 * w4 G p := by
    intro p
    set q := ℓ * p with hq
    have e : ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G p + ℓ ^ 3 * s * w3 G p) + ℓ ^ 4 / 4 * w4 G p
        = q ^ 4 / 4 + s * q ^ 3 + (3 / 2 * s ^ 2 + κ / 2 - 3 / 2 * g) * q ^ 2 - 3 * g * s * q
          - (3 / 2 * s ^ 2 + κ / 2) * g + 3 / 4 * g ^ 2 := by
      unfold w2 w3 w4; rw [hq, hg]; ring
    rw [e]
    have q2 := sq_nonneg q
    have h1 : -(q ^ 4 / 8) - 2 * s ^ 2 * q ^ 2 ≤ s * q ^ 3 := by nlinarith [sq_nonneg (q * (q + 4 * s))]
    have h2 : -(|κ| / 2) * q ^ 2 ≤ κ / 2 * q ^ 2 := mul_le_mul_of_nonneg_right (by linarith [neg_abs_le κ]) q2
    have h3 : -(3 / 2 * |g|) * q ^ 2 ≤ -(3 / 2 * g) * q ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self g]) q2
    have h4 : -(q ^ 2) - 9 / 4 * g ^ 2 * R ^ 2 ≤ -(3 * g * s * q) := by
      nlinarith [sq_nonneg (q - 3 / 2 * g * s), mul_le_mul_of_nonneg_left s2 (sq_nonneg g)]
    have h5 : (3 / 2 * s ^ 2 + κ / 2) * g ≤ (3 / 2 * R ^ 2 + |κ| / 2) * |g| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg g)
      rw [abs_le]
      constructor <;> nlinarith [neg_abs_le κ, le_abs_self κ, sq_nonneg s]
    have h6 : -(2 * B ^ 2) ≤ q ^ 4 / 8 - B * q ^ 2 := by nlinarith [sq_nonneg (q ^ 2 - 4 * B)]
    have h7 : s ^ 2 * q ^ 2 ≤ R ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right s2 q2
    have h8 := sq_nonneg g
    have h9 : B * q ^ 2 = R ^ 2 * q ^ 2 / 2 + |κ| / 2 * q ^ 2 + 3 / 2 * |g| * q ^ 2 + q ^ 2 := by rw [hB]; ring
    rw [hc]
    linarith
  have i2 := h.int_sp (quartic_w2 G) ω
  have i3 := h.int_sp (quartic_w3 G) ω
  have i4 := h.int_sp (quartic_w4 G) ω
  have a2 : Integrable (fun x => (3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (ψ ω x) + ℓ ^ 3 * s * w3 G (ψ ω x)) μ :=
    (i2.const_mul _).add (i3.const_mul _)
  have m := integral_mono (g := fun x => ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * w2 G (ψ ω x) + ℓ ^ 3 * s * w3 G (ψ ω x))
      + ℓ ^ 4 / 4 * w4 G (ψ ω x)) (integrable_const (-c)) (a2.add (i4.const_mul (ℓ ^ 4 / 4))) fun x => pt (ψ ω x)
  rw [integral_const, integral_add a2 (i4.const_mul _), integral_add (i2.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, smul_eq_mul] at m
  unfold wickW sp vol
  linarith

end WickField

end DSTriviality
