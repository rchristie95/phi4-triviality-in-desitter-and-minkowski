import FixedCoupling.RgAuB3
import FixedCoupling.RgAuB4
import FixedCoupling.RgShDef
/-! Audit, part 5: the states, the sum `S` and the laws of the text are those of the project. -/
open MeasureTheory Filter Topology FlatTriviality ProbabilityTheory
namespace RgAu
open Rg DSTriviality DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm)

lemma stereo_sig (y : Fin 4 → ℝ) : sig (WithLp.toLp 2 y) = Ro (stereo y) := sig_st _
lemma Om_cf (a : ℝ) (x : Site) : Om (WithLp.toLp 2 fun i => a * (x i : ℝ)) = cf a x := Om_W _

lemma pair_fl {a : ℝ} (a0 : 0 < a) (F : E5 → ℝ) (hF : Smooth F) (V : Finset Z4) (φ : V → ℝ) : pair a F (Phi4.ext V φ) = fl a (pull F hF) (Phi4.ext V φ) := by
  have fs : ∀ x, x ∉ V → a ^ 4 * Om (WithLp.toLp 2 fun i => a * (x i : ℝ)) ^ 3 * F (sig (WithLp.toLp 2 fun i => a * (x i : ℝ))) * (a⁻¹ * Phi4.ext V φ x) = 0 := fun x hx => by
    rw [Phi4.ext_out φ hx]; ring
  unfold pair
  rw [fl_eq, finsum_eq_sum_of_support_subset _ (s := V) (fun x hx => by by_contra h; exact hx (fs x h)), tsum_eq_sum (s := V) fun x hx => by rw [Phi4.ext_out φ hx, mul_zero]]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [stereo_sig, Om_cf]
  unfold wt bxS_w pull
  simp only [ContinuousMap.coe_mk]
  field_simp

/-- `t = 2z/r`. -/
lemma nu_eq (b r a z : ℝ) : nuAt (2 * b - 8) r a z = fun x => 2 * b - 8 - 2 * z / r * a ^ 2 * cf a x ^ 2 := by
  funext x
  unfold nuAt
  rw [Om_cf]; ring

variable {l b r : ℝ}

/-- **The infinite lattice of the text is the state of the project.** -/
theorem box_state (hl : 0 < l) (r0 : 0 < r) {a z : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (z0 : 0 ≤ z) {σ : ProbabilityMeasure (Site → ℝ)} (h : bx_IsSt l b a (2 * z / r) σ)
    (c : ℝ) {k : ℕ} (F : Fin k → E5 → ℝ) (hF : ∀ i, Smooth (F i)) (G : ℝ → (Fin k → ℝ) → ℝ) (hG : Obs k G) :
    Tendsto (fun n => boxE l (nuAt (2 * b - 8) r a z) n fun φ => G (c * pair a (fun _ => 1) φ) fun i => pair a (F i) φ) atTop
      (𝓝 (∫ φ, G (c * fl a 1 φ) (fun i => fl a (pull (F i) (hF i)) φ) ∂(σ : Measure (Site → ℝ)))) := by
  obtain ⟨cG, C, m, hC⟩ := hG
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 0)
    simpa using this
  have := G_lim (b := b) hl a0 a1 (by positivity : 0 ≤ 2 * z / r) h c (fun i => pull (F i) (hF i)) cG (A := C * 2 ^ m) (m := m) fun x => by
    refine (hC x.1 x.2).trans ?_
    rw [mul_assoc, ← mul_pow]
    have h1 := norm_fst_le x
    have h2 := norm_snd_le x
    rw [Real.norm_eq_abs] at h1
    gcongr
    linarith
  refine this.congr fun n => ?_
  rw [nu_eq, boxE_bE]
  congr 1
  funext φ
  have one : pull (fun _ => 1) contDiff_const = 1 := by ext; rfl
  rw [pair_fl a0 _ contDiff_const, one]
  simp only [fun i => pair_fl a0 (F i) (hF i) (zb n) φ]
  rfl

lemma state_eq (hl : 0 < l) (r0 : 0 < r) {a z : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (z0 : 0 ≤ z) {σ : ProbabilityMeasure (Site → ℝ)} (h : bx_IsSt l b a (2 * z / r) σ)
    (c : ℝ) {k : ℕ} (F : Fin k → E5 → ℝ) (hF : ∀ i, Smooth (F i)) (G : ℝ → (Fin k → ℝ) → ℝ) (hG : Obs k G) :
    state l (2 * b - 8) r a z (fun φ => G (c * pair a (fun _ => 1) φ) fun i => pair a (F i) φ) = ∫ φ, G (c * fl a 1 φ) (fun i => fl a (pull (F i) (hF i)) φ) ∂(σ : Measure (Site → ℝ)) :=
  (box_state hl r0 a0 a1 z0 h c F hF G hG).limUnder_eq

lemma SS_eq (hl : 0 < l) (r0 : 0 < r) {a z : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (z0 : 0 ≤ z) {σ : ProbabilityMeasure (Site → ℝ)} (h : bx_IsSt l b a (2 * z / r) σ) :
    SS l (2 * b - 8) r a z = (bx_latSys a σ).S := by
  have := state_eq hl r0 a0 a1 z0 h 1 (k := 0) (fun _ _ => 1) (fun _ => contDiff_const) (fun s _ => s ^ 2) ⟨by fun_prop, 1, 2, fun s q => by
    rw [abs_pow, one_mul]
    have := abs_nonneg s; have := norm_nonneg q
    gcongr; linarith⟩
  simp only [one_mul] at this
  exact this

/-- The quartic laws agree. -/
lemma quart_eq (κ : ℝ) : quartic κ = quartP κ := by
  have p := bx_quartP_prob κ
  have e : ∀ y : ℝ, -vS * (y ^ 4 / 4 + κ * y ^ 2 / 2) = -(8 * Real.pi ^ 2 / 3 * (y ^ 4 / 4 + κ * y ^ 2 / 2)) := fun y => by unfold vS; ring
  set I : ℝ := ∫ y, quartL κ y
  set w : Measure ℝ := (volume : Measure ℝ).withDensity fun y => ENNReal.ofReal (quartL κ y) with hw
  have I0 : 0 ≤ I := integral_nonneg fun y => (Real.exp_pos _).le
  have mq : Measurable fun y => ENNReal.ofReal (quartL κ y) := by unfold quartL; fun_prop
  have q : quartP κ = ENNReal.ofReal I⁻¹ • w := by
    unfold quartP
    rw [hw, ← withDensity_smul _ mq]
    congr 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 I0), inv_mul_eq_div]
  have q1 : quartic κ = (w Set.univ)⁻¹ • w := by
    unfold quartic
    simp only [e]; rfl
  have u : ENNReal.ofReal I⁻¹ * w Set.univ = 1 := by
    have := p.measure_univ
    rw [q, Measure.smul_apply, smul_eq_mul] at this
    exact this
  rw [q1, q, ENNReal.eq_inv_of_mul_eq_one_left u]

/-- Free laws of the project are free laws of the text. -/
lemma law_free {M2 : ℝ} (r0 : 0 < r) {k : ℕ} (F : Fin k → E5 → ℝ) (hF : ∀ i, Smooth (F i)) (H : 0 < M2 ∨ M2 = 0 ∧ ∀ i, sphInt (F i) = 0) (ν : ProbabilityMeasure (Fin k → ℝ))
    (h : ∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = gaussianReal 0 (r * bx_sobo M2 fun p => ∑ i, e i * pull (F i) (hF i) p).toNNReal) :
    IsFreeLaw r M2 F (ν : Measure (Fin k → ℝ)) := by
  refine ⟨inferInstance, fun t => ⟨_, ?_, h t⟩⟩
  have sm : Smooth fun y => ∑ i, t i * F i y := ContDiff.sum fun i _ => contDiff_const.mul (hF i)
  refine free_var r0 sm (H.imp_right fun h => ⟨h.1, ?_⟩)
  rw [sphInt_eq _ sm.continuous, integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, ← sphInt_eq _ (hF i).continuous, h.2 i, mul_zero]
  · exact c_intg (continuous_const.mul (pull (F i) (hF i)).continuous)

/-- The law of the free field is unique. -/
lemma free_unique {M2 : ℝ} {k : ℕ} {F : Fin k → E5 → ℝ} {Q Q' : Measure (Fin k → ℝ)} (h : IsFreeLaw r M2 F Q) (h' : IsFreeLaw r M2 F Q') : Q = Q' := by
  obtain ⟨p, h⟩ := h
  obtain ⟨p', h'⟩ := h'
  have := bx_wold (ν := ⟨Q, p⟩) (ν' := ⟨Q', p'⟩) fun e => by
    obtain ⟨v, hv, e1⟩ := h e
    obtain ⟨v', hv', e2⟩ := h' e
    have : v = v' := NNReal.coe_injective (hv.unique hv')
    subst this
    exact e1.trans e2.symm
  exact congrArg Subtype.val this
end RgAu
