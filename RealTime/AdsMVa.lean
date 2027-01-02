import RealTime.MassQG
/-!
# A bounded potential, a function of the distance from a plane: definitions, Griffiths, the law of the coarse field
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.AdsM.V
open Rg RealTime.Mass
open RealTime.Mass.N (form_le cen_ar cen_ar2 kh kh_sum kh_TT Th_ev)
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open scoped ContDiff
/-- **A profile**: an even Lipschitz function `0 ≤ q ≤ 1` of the distance `y₃` from a plane, and a number `Λ ≥ 1` that bounds the strength: the added potential is `-t a² q(y₃)` with `-Λ z_* ≤ r_a t ≤ 0`.
It is not small at infinity. -/
structure Prof where
  q : ℝ → ℝ
  even : ∀ s, q (-s) = q s
  nn : ∀ s, 0 ≤ q s
  le : ∀ s, q s ≤ 1
  lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, |q s - q t| ≤ C * |s - t|
  Λ : ℝ
  Λ1 : 1 ≤ Λ

variable {F : sm_Fam} {Pv : Prof} {a t : ℝ} {k k' : ℕ}

/-- The potential at a site. -/
noncomputable def Wq (F : sm_Fam) (Pv : Prof) (a : ℝ) (x : F.Site a) : ℝ := Pv.q (bx_torY a x 3)
lemma Wq_nn (Pv : Prof) (x : F.Site a) : 0 ≤ Wq F Pv a x := Pv.nn _
lemma Wq_le1 (Pv : Prof) (x : F.Site a) : Wq F Pv a x ≤ 1 := Pv.le _

/-- The majorant of the lump: a constant, since the potential does not decay. -/
noncomputable def oW (F : sm_Fam) (a : ℝ) (_x : F.Site a) : ℝ := 6 * F.Ct * F.zs a * a ^ 2

/-- On the ball of radius `R + 1` a bounded function is at most a multiple of `Ω²`. -/
noncomputable def kR (R : ℝ) : ℝ := ((1 + (R + 1) ^ 2) / 2) ^ 2
lemma kR1 (R : ℝ) : 0 < kR R := by unfold kR; positivity
lemma Om_low {R : ℝ} {x : F.Site a} (h : F.nr a x ≤ R + 1) : 1 ≤ kR R * F.Om a x ^ 2 := by
  have n0 : 0 ≤ F.nr a x := Real.sqrt_nonneg _
  have eO : F.Om a x = 2 / (1 + F.nr a x ^ 2) := by
    unfold sm_Fam.Om sm_Fam.nr bx_nr conf; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have h2 : 1 ≤ (1 + (R + 1) ^ 2) / 2 * (2 / (1 + F.nr a x ^ 2)) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ n0 h 2
    linarith
  unfold kR; rw [eO, ← mul_pow]; exact one_le_pow₀ h2
lemma Wq_le (Pv : Prof) {R : ℝ} {x : F.Site a} (h : F.nr a x ≤ R + 1) : Wq F Pv a x ≤ kR R * F.Om a x ^ 2 := (Wq_le1 Pv x).trans (Om_low h)

/-- The site mass. -/
noncomputable def massV (F : sm_Fam) (Pv : Prof) (a t : ℝ) (x : F.Site a) : ℝ := F.νc - t * a ^ 2 * Wq F Pv a x + a ^ 2 * F.w a x
/-- The law of the spins. -/
noncomputable def muV (F : sm_Fam) (Pv : Prof) (a t : ℝ) : Measure (F.Fld a) := bx_torP (n := F.L ^ F.N a) F.l (massV F Pv a t)
/-- The lump in lattice units. -/
noncomputable def tlV (F : sm_Fam) (Pv : Prof) (a t : ℝ) (x : F.Site a) : ℝ := F.ra a * (massV F Pv a t x - crit_nu (F.m2 a) (F.V a 0))
/-- The flow with the lump. -/
noncomputable def flV (F : sm_Fam) (Pv : Prof) (a t : ℝ) : (F.par a).Pot × (F.par a).Act (F.J a) := (F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) (tlV F Pv a t)) (F.J a)
noncomputable def Z1V (F : sm_Fam) (Pv : Prof) (a t : ℝ) (χ : F.Fld a) : ℝ := sh_Z1 (F.par a) (F.m a) (flV F Pv a t).1 (flV F Pv a t).2 χ
/-- The law of the coarse field. -/
noncomputable def lawV (F : sm_Fam) (Pv : Prof) (a t : ℝ) : Measure (F.Fld a) := sh_coarse (F.C1 a)⁻¹ (Z1V F Pv a t)
noncomputable def G2V (F : sm_Fam) (Pv : Prof) (a t : ℝ) (x y : F.Site a) : ℝ := (∫ φ, φ x * φ y ∂muV F Pv a t) / (F.ra a * a ^ 2)
noncomputable def GGV (F : sm_Fam) (Pv : Prof) (a t : ℝ) (f f' : F.Site a → ℝ) : ℝ := a ^ 8 * ∑ x, ∑ y, |f x| * G2V F Pv a t x y * |f' y|
noncomputable def GGkV (F : sm_Fam) (Pv : Prof) (a t : ℝ) (h h' : F.Site a → ℝ) : ℝ := a ^ 2 * (∑ u, ∑ v, |F.kf a h u| * G2V F Pv a t u v * |F.kf a h' v|) + |∑ x, ∑ y, h x * F.DD a x y * h' y|
/-- The range of `t`. -/
def RngV (F : sm_Fam) (Pv : Prof) (a t : ℝ) : Prop := t ≤ 0 ∧ -(Pv.Λ * F.zs a) ≤ F.ra a * t
/-- The range of `t`, and `S ≤ K 𝖫^{1/2}` at `t = 0`. -/
def PathV (F : sm_Fam) (Pv : Prof) (K a t : ℝ) : Prop := RngV F Pv a t ∧ F.S a 0 ≤ K * √(bx_LL a)

/-- The last step with the lump. -/
structure BaseV (F : sm_Fam) (Pv : Prof) : Prop where
  last : ∀ k M, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C' : ℝ) (c' : ℕ), 0 < C' ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t, RngV F Pv a t →
    sh_LastOut (F.par a) (F.mm k a) a C' c' M (F.g a) (F.G a) (F.p a) (tlV F Pv a t) (oW F a) (fl_V0 (F.Vb a 0) (tlV F Pv a t)) (flV F Pv a t).1 (flV F Pv a t).2

/-- The direction `g`, which vanishes for `|y| ≥ R`, and the weight `v = Hg/a² - τ q g`. -/
structure DqV (F : sm_Fam) (Pv : Prof) (R a κ τ : ℝ) (v g : F.Site a → ℝ) : Prop where
  R0 : 0 ≤ R
  sR : ∀ y, R ≤ F.nr a y → g y = 0
  sg : ∀ y, 12 * sm_A a ≤ F.nr a y → g y = 0
  bg : ∀ y, |g y| ≤ κ * F.Om a y
  g1 : a ^ 4 * ∑ y, |g y| ≤ κ * sm_A a ^ 2
  g2 : a ^ 4 * ∑ y, F.Om a y ^ 2 * |g y| ≤ κ
  Hg : a ^ 2 * ∑ y, |smc_H g y| ≤ κ
  rem : a ^ 4 * ∑ y, |smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - 0| ≤ κ * bx_LL a ^ (-(5 / 8) : ℝ)
  kn : 0 ≤ κ * bx_LL a ^ (-(5 / 8) : ℝ)

lemma DqV.to0 {R₀ κ τ : ℝ} {v g : F.Site a → ℝ} (R : DqV F Pv R₀ a κ τ v g) : smc_Dq F a κ 0 (fun y => smc_H g y / a ^ 2) g :=
  ⟨R.sg, R.bg, R.g1, R.g2, R.Hg, by simpa using R.kn⟩

/-- The spins satisfy Newman's inequality. -/
lemma sm_mu_new (B : sm_Base F) (a t : ℝ) : nw_New ((muV F Pv a t)) fun (x : F.Site a) φ => φ x := by
  have hl : ∀ x : Tor (F.L ^ F.N a), 0 < (fun _ => F.l : Tor (F.L ^ F.N a) → ℝ) x := fun _ => B.l0
  have e : (muV F Pv a t) = nw_mu (fun _ => F.l) (fun x => massV F Pv a t x + 8 + (0 : Tor (F.L ^ F.N a) → ℝ) x) (bx_tK (F.L ^ F.N a) + Matrix.diagonal 0) := by
    show bx_torP F.l (massV F Pv a t) = _
    unfold bx_torP nw_mu
    simp only [bx_torE_weight F.l _ 0]
  rw [e]
  have d0 : Matrix.diagonal (0 : Tor (F.L ^ F.N a) → ℝ) = 0 := Matrix.diagonal_zero
  refine nw_newman hl _ (fun x y _ => ?_) fun x y => ?_
  · rw [d0, add_zero]; exact bx_tK_nn x y
  · rw [d0, add_zero]; exact (bx_tK_symm.apply y x)

/-- `G ≥ 0`. -/
lemma sm_G2_nn (B : sm_Base F) {a t : ℝ} (r : 0 ≤ F.ra a) (x y : F.Site a) : 0 ≤ (G2V F Pv a t) x y := div_nonneg ((sm_mu_new (Pv := Pv) B a t).two x y) (by positivity)

/-- The two-point function of the spins. -/
noncomputable def sma_cg (F : sm_Fam) (Pv : Prof) (a t : ℝ) (x y : F.Site a) : ℝ := smb_G (n := F.L ^ F.N a) F.l (massV F Pv a t) x y

lemma sma_cG2 (F : sm_Fam) (Pv : Prof) (a t : ℝ) (x y : F.Site a) : G2V F Pv a t x y = sma_cg F Pv a t x y / (F.ra a * a ^ 2) := rfl

lemma sma_cg_S2 (F : sm_Fam) (Pv : Prof) (a t : ℝ) (d : F.Site a → ℝ) (x y : F.Site a) :
    sma_cg F Pv a t x y = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => massV F Pv a t z + 8 + d z) (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) x y :=
  bx_tor_avg F.l (massV F Pv a t) d fun φ => φ x * φ y

lemma cg_le (B : sm_Base F) (t0 : t ≤ 0) (x y : F.Site a) : sma_cg F Pv a t x y ≤ Rg.sma_cg F a 0 x y := by
  set d : F.Site a → ℝ := fun z => -t * a ^ 2 * Wq F Pv a z with hd
  have d0 : ∀ z, 0 ≤ d z := fun z => by rw [hd]; have : 0 ≤ -t := by linarith
                                        have := Wq_nn (F := F) Pv (a := a) z; positivity
  have em : (fun z : Tor (F.L ^ F.N a) => (F.T 0).mass F.νc a 0 z + 8 + d z) = fun z => massV F Pv a t z + 8 := by
    funext z
    show F.νc - 0 * a ^ 2 * conf (bx_torY a z) ^ 2 * 1 + a ^ 2 * F.w a z + 8 + -t * a ^ 2 * Wq F Pv a z = F.νc - t * a ^ 2 * Wq F Pv a z + a ^ 2 * F.w a z + 8
    ring
  have e1 : Rg.sma_cg F a 0 x y = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => massV F Pv a t z + 8) (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) x y :=
    (Rg.sma_cg_S2 F a 0 d x y).trans (congrArg (fun e => S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) e (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) x y) em)
  have e2 : sma_cg F Pv a t x y = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => massV F Pv a t z + 8) (bx_tK (F.L ^ F.N a)) x y := by
    rw [sma_cg_S2 F Pv a t 0]
    congr 1
    · funext z; exact add_zero _
    · exact (congrArg _ Matrix.diagonal_zero).trans (add_zero _)
  rw [e1, e2]
  refine S2_mono (fun _ => B.l0) bx_tK_nn (fun u v => ?_) x y
  rw [Matrix.add_apply, Matrix.diagonal_apply]
  exact le_add_of_nonneg_right (by split_ifs; exacts [d0 _, le_rfl])

lemma G2_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (x y : F.Site a) : (G2V F Pv a t) x y ≤ F.G2 a 0 x y := by
  rw [sma_cG2, Rg.sma_cG2]; exact div_le_div_of_nonneg_right (cg_le (Pv := Pv) B t0 x y) (by positivity)

lemma GG_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (f g : F.Site a → ℝ) : (GGV F Pv a t) f g ≤ F.GG a 0 f g := by
  unfold GGV sm_Fam.GG
  exact mul_le_mul_of_nonneg_left (form_le (G2_le (Pv := Pv) B r0 t0) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) (by positivity)

lemma GGk_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (f g : F.Site a → ℝ) : (GGkV F Pv a t) f g ≤ F.GGk a 0 f g := by
  unfold GGkV sm_Fam.GGk
  exact add_le_add (mul_le_mul_of_nonneg_left (form_le (G2_le (Pv := Pv) B r0 t0) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) (by positivity)) le_rfl

lemma path0 {K : ℝ} (r0 : 0 ≤ F.zs a) (h : PathV F Pv K a t) : F.Path K a 0 := ⟨⟨le_rfl, by rw [mul_zero]; positivity⟩, h.2⟩

/-- What the measures need of one spacing. -/
structure sma_Ok2 (F : sm_Fam) (Pv : Prof) (a : ℝ) : Prop extends sma_Ok F a where
  ra : 0 < F.ra a
  g : (F.V a 0).1 = F.l * (1 + (F.V a 0).2.1) ^ 2
  last : ∀ t, RngV F Pv a t → ∃ B : ℝ, Measurable ((Z1V F Pv a t)) ∧ (∀ χ, 0 < (Z1V F Pv a t) χ) ∧ (∀ χ, (Z1V F Pv a t) χ ≤ B) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ χ : F.Fld a, ∫ ζ, Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t)) (χ + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) = c * (Z1V F Pv a t) χ

lemma sma_ok2 (B : sm_Base F) (BN : BaseV F Pv) : ∀ᶠ a in 𝓝[>] 0, sma_Ok2 F Pv a := by
  obtain ⟨C', c', -, hl⟩ := BN.last sh_k 1 sma_k.1 sma_k.2 le_rfl
  have r : ∀ᶠ a in 𝓝[>] 0, 0 < F.ra a := B.ra.eventually (lt_mem_nhds (by linarith [B.r0.1]))
  filter_upwards [sma_ok B, hl, B.good, r] with a h hl hG hr
  refine ⟨h, hr, hG.start.2, fun t ht => ?_⟩
  obtain ⟨⟨QW, Q3, EY, LS, -⟩, -⟩ := hl t ht
  have g0 : 0 < (F.V a 0).1 := by
    rw [hG.start.2]; have := B.l0; have : 0 < 1 + (F.V a 0).2.1 := hr; positivity
  obtain ⟨B1, hB⟩ := sma_U_low g0 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t))
  obtain ⟨c, hc⟩ := LS.exact
  have ex : ∀ χ : F.Fld a, ∫ ζ, Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t)) (χ + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) = Real.exp c * (Z1V F Pv a t) χ := fun χ => by
    have h1 := hc χ
    have h2 : ∀ φ : (F.par a).Fld, Complex.exp (-st_VX (fl_V0 (F.Vb a 0) ((tlV F Pv a t))) univ φ) = ((Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t)) φ) : ℝ) : ℂ) := fun φ => by
      have := sma_U_VX (E := F.par a) (F.V a 0) ((tlV F Pv a t)) φ
      rw [show F.Vb a 0 = (crit_V (F.V a 0) : (F.par a).Pot) from rfl, this]; push_cast; rfl
    unfold st_E at h1
    simp only [h2] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  refine ⟨B1 / Real.exp c, LS.smooth.continuous.measurable, LS.pos, fun χ => ?_, Real.exp c, Real.exp_pos _, ex⟩
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm, ← ex χ]
  have mU := sma_U_meas (M := F.L ^ F.N a) (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t))
  have i : Integrable (fun ζ : EuclideanSpace ℝ (F.Site a) => Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t)) (χ + WithLp.ofLp ζ))) (multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) := by
    refine Integrable.of_bound (C := B1) ?_ (ae_of_all _ fun ζ => ?_)
    · exact (Real.measurable_exp.comp (mU.comp ((WithLp.measurable_ofLp 2 _).const_add χ)).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hB _
  refine (integral_mono i (integrable_const B1) fun ζ => hB _).trans (by simp)

/-- The law of the coarse field at one spacing. -/
theorem sma_lawF (B : sm_Base F) {a : ℝ} (h : sma_Ok2 F Pv a) {t : ℝ} (ht : RngV F Pv a t) :
    (lawV F Pv a t) = (((muV F Pv a t)).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 := by
  obtain ⟨B', mZ, Z0, hB', c, c0, hZ⟩ := h.last t ht
  have hr : 0 < 1 + (F.V a 0).2.1 := h.ra
  have g0 : 0 < (F.V a 0).1 := by rw [h.g]; have := B.l0; positivity
  obtain ⟨B1, hB⟩ := sma_U_low g0 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t))
  have mU := sma_U_meas (M := F.L ^ F.N a) (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t))
  have p := sma_pd B h.tosma_Ok
  have pr : IsProbabilityMeasure ((muV F Pv a t)) := bx_torP_prob (n := F.L ^ F.N a) B.l0 _
  have hW : ((F.par a).w (F.J a + F.m a)).PosSemidef := by
    rw [sma_wW B h.tosma_Ok]; exact sma_W_psd (sma_Nc B) (sma_m0 B a) (sma_m1 B a)
  have hν : ∀ x : F.Site a, (1 + (F.V a 0).2.1) * massV F Pv a t x = F.m2 a + (F.V a 0).2.2 + (tlV F Pv a t) x := fun x => by
    unfold tlV crit_nu sm_Fam.ra; field_simp; ring
  refine sma_law (C := F.C0 a) (C1 := F.C1 a) (W := (F.par a).w (F.J a + F.m a)) (F := fun φ => Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 ((tlV F Pv a t)) φ)) (Z := (Z1V F Pv a t))
    (sma_C (sma_m0 B a)).1 p.1 hW (sub_add_cancel _ _).symm p.2 (Real.measurable_exp.comp mU.neg) mZ (fun _ => Real.exp_pos _) hB Z0 hB' c0 hZ (μ := (muV F Pv a t)) (s := (√(F.ra a))⁻¹) fun f => ?_
  have e : F.C0 a = (cov_lam (cov_unit (F.L ^ F.N a)) 1 (F.m2 a))⁻¹ := by
    unfold sm_Fam.C0; rw [cov_C, cov_lam, one_smul, add_zero, one_smul]
  rw [e]
  exact sma_spin (M := F.L ^ F.N a) B.l0 (sma_m0 B a) hr h.g hν f

/-- **The law of the coarse field, `t ≤ 0`.** -/
theorem sm_lawN (B : sm_Base F) (BN : BaseV F Pv) : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngV F Pv a t → IsProbabilityMeasure ((lawV F Pv a t)) ∧
    (lawV F Pv a t) = (((muV F Pv a t)).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 :=
  (sma_ok2 B BN).mono fun a h t ht => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    exact ⟨sma_co_prob (sma_pd B h.tosma_Ok).1.inv mZ Z0 hB', sma_lawF B h ht⟩

theorem sm_momN (B : sm_Base F) (BN : BaseV F Pv) : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngV F Pv a t → ∀ n : ℕ, Integrable (fun χ => ‖χ‖ ^ n) ((lawV F Pv a t)) :=
  (sma_ok2 B BN).mono fun a h t ht n => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    exact sma_co_mom (sma_pd B h.tosma_Ok).1.inv mZ Z0 hB' n

/-- **(N) for arbitrary linear forms of the coarse field.** -/
theorem sm_newk (B : sm_Base F) (D : sm_Dict F) (BN : BaseV F Pv) : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngV F Pv a t → ∀ (n : ℕ) (h : Fin n → F.Site a → ℝ),
    |∫ χ, ∏ i, ∑ x, h i x * χ x ∂(lawV F Pv a t)| ≤ sm_W fun i j => (GGkV F Pv a t) (h i) (h j) := by
  filter_upwards [sm_ev B, D.pd, sm_lawN B BN] with a ⟨a0, _, r1, _, _, _⟩ ⟨_, hD⟩ hlaw t ht n h
  have r0 : 0 < F.ra a := by linarith
  rw [(hlaw t ht).2, integral_map (by unfold Matrix.mulVec dotProduct; fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  have hW := (nw_wick_gauss (F.DD a)).lin (s := fun _ : Fin n => univ) (w := h)
  have key := nw_local (sm_mu_new (Pv := Pv) B a t) hW (fun _ => univ) (fun i u => (√(F.ra a))⁻¹ * F.kf a (h i) u)
    (G := Sym2.lift ⟨fun i j => max ((GGkV F Pv a t) (h i) (h j)) ((GGkV F Pv a t) (h j) (h i)), fun i j => max_comm _ _⟩) (fun i j => ?_) univ
  · refine le_of_eq_of_le ?_ key
    congr 2; ext o
    refine prod_congr rfl fun i _ => ?_
    unfold nw_Y sm_Fam.kf
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
  · have K : (GGkV F Pv a t) (h i) (h j) ≤ Sym2.lift ⟨fun i j => max ((GGkV F Pv a t) (h i) (h j)) ((GGkV F Pv a t) (h j) (h i)), fun i j => max_comm _ _⟩ s(i, j) := le_max_left _ _
    refine le_trans (le_of_eq ?_) K
    rw [nw_two_lin (nw_wick_gauss (F.DD a)).int]
    simp only [nw_cov_gauss hD]
    unfold GGkV G2V
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 r0))]
      have : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
      calc _ = ((√(F.ra a))⁻¹ * (√(F.ra a))⁻¹) * (|F.kf a (h i) u| * |F.kf a (h j) v| * ∫ ωo, ωo u * ωo v ∂(muV F Pv a t)) := by ring
        _ = _ := by rw [this]; field_simp
    · congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
end RealTime.AdsM.V
