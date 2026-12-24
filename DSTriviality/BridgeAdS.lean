module

public import DSTriviality.StatementAdS
public import DSTriviality.DomGauss
public import DSTriviality.Bridge

/-!
# Anti-de Sitter space: the statements of `StatementAdS.lean` hold

`ads_phi`, `ads_ising`, `ursell_mono_ising`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb zb_mono sg nrm Conf)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

/-! ### The flat models -/

lemma num {c S q v B cu W : ℝ} (c0 : 0 < c) (S0 : 0 < S) (h : c * S ≤ q) (hv : v ≤ B ^ 2 * S) (hc : cu ≤ B ^ 4 * W) (W0 : 0 ≤ W) :
    v / q ≤ B ^ 2 / c ∧ cu / q ^ 2 ≤ B ^ 4 / c ^ 2 * (W / S ^ 2) := by
  have p : 0 < c * S := mul_pos c0 S0
  have q0 : 0 < q := p.trans_le h
  constructor
  · rw [div_le_div_iff₀ q0 c0]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg B)]
  · calc cu / q ^ 2 ≤ B ^ 4 * W / q ^ 2 := div_le_div_of_nonneg_right hc (sq_nonneg q)
      _ ≤ B ^ 4 * W / (c * S) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ p.le h 2)
      _ = _ := by field_simp

/-- `FlatIn` from upper bounds: the lower bound `0` is Newman's inequality. -/
lemma flatIn_of {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) {J : ℕ → ℝ≥0} {M : ℕ → ℝ} (hM : ∀ n, Bdd (ρ n) (J n) (M n)) {μ : ℕ → ProbabilityMeasure Cfg} (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {S : ℕ → ℝ} {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (h : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → ∃ (K : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∫ σ, TT (S n) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) ≤ K ∧
      3 * (∫ σ, TT (S n) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, TT (S n) (L n) g σ ^ 4 ∂(μ n : Measure Cfg) ≤ e n) : FlatIn μ S L := by
  classical
  intro g gc gs g0
  obtain ⟨K, e, he, hK⟩ := h g gc gs g0
  refine ⟨⟨K, hK.mono fun n h => h.1⟩, squeeze_zero' ?_ (hK.mono fun n h => h.2) he⟩
  obtain ⟨R, hR⟩ := supp_cube gs
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have w0 : ∀ x : Z4, 0 ≤ 1 / √(S n) * g fun i => x i / L n := fun x => mul_nonneg (by positivity) (g0 _)
  obtain ⟨s, w, w0, e⟩ : ∃ (s : Finset Z4) (w : Z4 → ℝ), (∀ x, 0 ≤ w x) ∧ TT (S n) (L n) g = lin s w := ⟨_, _, w0, TT_lin hR hn (D := fun _ => True) (fun _ _ => trivial) _⟩
  rw [e]
  obtain ⟨-, -, a, b⟩ := cmp (N n) (below_fl (J n)) (hM n) (hμ n) (hμ n) (s := s) (fun _ _ => trivial) w0
  unfold lin
  linarith

lemma crit_phi_le {l : ℝ} (hl : 0 < l) (b : ℝ) {J : ℝ} (h : AtMostCritical (phiSpin l b) J) : J.toNNReal ≤ Jc (GS.nphi l (2 * b)) := by
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  refine le_Jc (GS.nphi_law hl) (bdd_phi hl _) ?_
  unfold AtMostCritical Subcrit at h ⊢
  simpa only [g] using h

lemma state_phi {l : ℝ} (hl : 0 < l) (b : ℝ) {J : ℝ} (hJ : 0 < J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State (phiSpin l b) J μ) : Phi4.IsState l (2 * b) J.toNNReal 0 1 μ := by
  obtain ⟨m, hm, st⟩ := h
  refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
  rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
    gibbs_ev _ _ _ _ (cp_flat _), gibbs_phi hl b, Real.coe_toNNReal _ hJ.le]
  rfl

/-- What is needed from the flat models, for one law. -/
def FlatOK (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, AtMostCritical ρ (J n)) → Tendsto L atTop atTop → (∀ n, State ρ (J n) (μ n)) →
  ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → ∃ (K : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) ≤ K ∧
      3 * (∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 4 ∂(μ n : Measure Cfg) ≤ e n

lemma TT_pow {r S X Y : ℝ} (r0 : 0 < r) (h : X = r * Y) (hS : 0 ≤ S) : (Y / √S) ^ 2 = X ^ 2 / (r ^ 2 * S) ∧ (Y / √S) ^ 4 = X ^ 4 / (r ^ 2 * S) ^ 2 := by
  have s2 : √S ^ 2 = S := Real.sq_sqrt hS
  have e : (Y / √S) ^ 2 = X ^ 2 / (r ^ 2 * S) := by rw [div_pow, s2, h, mul_pow, mul_div_mul_left _ _ (by positivity)]
  exact ⟨e, by rw [show (Y / √S) ^ 4 = ((Y / √S) ^ 2) ^ 2 by ring, e, div_pow]; ring⟩

lemma phi_low' {l : ℝ} (hl : 0 < l) (mu : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ {J : ℝ≥0}, 0 < J → J ≤ Jc (GS.nphi l mu) → ∀ {μ : ProbabilityMeasure Cfg}, Phi4.IsState l mu J 0 1 μ → ∀ {L : ℕ}, 8 ≤ L →
    c * Phi4.Sr l mu J 0 (1 / L) ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * phSig μ L :=
  ⟨_, one_div_pos.2 (mul_pos (by norm_num) cSl_pos), fun a b _ c _ d => phi_low hl a b c d⟩

lemma ising_low' : ∃ c : ℝ, 0 < c ∧ ∀ {J : ℝ≥0}, 0 < J → J ≤ Jc (Spin.ising 1) → ∀ {μ : ProbabilityMeasure Conf}, Current.IsState J 0 1 μ → ∀ {L : ℕ}, 8 ≤ L →
    c * Current.Sr J 0 (1 / L) ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * isSig μ L :=
  ⟨_, one_div_pos.2 (mul_pos (by norm_num) cSl_pos), fun a b _ c _ d => ising_low a b c d⟩

/-- What is needed from the flat models, for `φ⁴` with parameters that may change with `n`. -/
theorem flat_phi_seqL {l b : ℕ → ℝ} (hl : ∀ n, 0 < l n) {J : ℕ → ℝ} {L : ℕ → ℕ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hJ : ∀ n, AtMostCritical (phiSpin (l n) (b n)) (J n)) (hL : Tendsto L atTop atTop)
    (hμ : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)) : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → ∃ (K : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) ≤ K ∧
      3 * (∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 4 ∂(μ n : Measure Cfg) ≤ e n := by
  intro g gc gs g0
  have J0 : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (hJ n).1
  have Jc := fun n => crit_phi_le (hl n) (b n) (hJ n)
  have st := fun n => state_phi (hl n) (b n) (hJ n).1 (hμ n)
  have T := phi_near_triv_seq (l := l) (mu := fun n => 2 * b n) (J := fun n => (J n).toNNReal) hl hL J0 Jc
  obtain ⟨B, B0, hB⟩ := lift_le gc gs
  have cp := cSl_pos
  set c : ℝ := 1 / (4500000000000 * cSl) with hc
  have c0 : 0 < c := by positivity
  have T2 := T.lim.const_mul (B ^ 4 / c ^ 2)
  rw [mul_zero] at T2
  refine ⟨B ^ 2 / c, _, T2, ?_⟩
  filter_upwards [T.ev, hL.eventually_ge_atTop 8] with n ⟨a0, a1, _, _, hW⟩ hn
  have low := phi_low (hl n) (J0 n) (Jc n) (st n) hn
  have st' := ph_state (1 / (L n : ℝ)) (st n)
  have S0 := Phi4.S_pos (mu := 2 * b n) (t := 0) (hl n) a0 a1 le_rfl (J0 n)
  have l0 : ∀ x, 0 ≤ lift (L n) g x := fun x => by have := Spin.Om_pos (1 / (L n : ℝ)) x; have := g0 (pt (L n) x); unfold lift; positivity
  have v := Phi4.var_le a0 a1 le_rfl st' (hB (L n))
  have k := Phi4.cum_le a0 a1 le_rfl st' l0 (fun x => (le_abs_self _).trans (hB (L n) x)) hW
  obtain ⟨h1, h2⟩ := num c0 S0 low v k ENNReal.toReal_nonneg
  have r0 : 0 < (1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ) := mul_pos (pow_pos a0 3) (Real.sqrt_pos.2 (J0 n))
  have Sg : 0 ≤ Sig (μ n) (L n) := integral_nonneg fun _ => sq_nonneg _
  have ae : ∀ᵐ σ ∂(μ n : Measure Cfg), Phi4.Phi (J n).toNNReal (1 / (L n : ℝ)) (lift (L n) g) σ = (1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ) * ∑' x : Site, g (fun i => x i / L n) * σ x := by
    filter_upwards [Phi4.good_ae a0 a1 le_rfl st'] with σ gd
    have := phi_lift' (J n).toNNReal 1 _ (L n) rfl g gd
    simp only [one_mul, mul_one] at this
    exact this
  have e2 : ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)
      = (∫ σ, Phi4.Phi (J n).toNNReal (1 / (L n : ℝ)) (lift (L n) g) σ ^ 2 ∂(μ n : Measure Cfg)) / (((1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ)) ^ 2 * Sig (μ n) (L n)) := by
    rw [← integral_div]; exact integral_congr_ae (ae.mono fun σ h => (TT_pow r0 h Sg).1)
  have e4 : ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 4 ∂(μ n : Measure Cfg)
      = (∫ σ, Phi4.Phi (J n).toNNReal (1 / (L n : ℝ)) (lift (L n) g) σ ^ 4 ∂(μ n : Measure Cfg)) / (((1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ)) ^ 2 * Sig (μ n) (L n)) ^ 2 := by
    rw [← integral_div]; exact integral_congr_ae (ae.mono fun σ h => (TT_pow r0 h Sg).2)
  rw [e2, e4]
  refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
  change _ = _ / (((1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ)) ^ 2 * Sig (μ n) (L n)) ^ 2
  ring

theorem flat_phi_ok {l : ℝ} (hl : 0 < l) (b : ℝ) : FlatOK (phiSpin l b) := fun _ _ _ hJ hL hμ => flat_phi_seqL (l := fun _ => l) (b := fun _ => b) (fun _ => hl) hJ hL hμ

theorem flat_ising_ok : FlatOK isingSpin := by
  intro J L μ hJ hL hμ g gc gs g0
  have J0 : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (hJ n).1
  have Jc := fun n => le_Jc (Spin.ising_law 1) bdd_ising (hJ n)
  choose μ' st em using fun n => ising_state (J := (J n).toNNReal) (μ := μ n) (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)
  have T := ising_near_triv (J := fun n => (J n).toNNReal) hL J0 Jc
  obtain ⟨B, B0, hB⟩ := lift_le gc gs
  obtain ⟨c, c0, lw⟩ := ising_low'
  have T2 := T.lim.const_mul (B ^ 4 / c ^ 2)
  rw [mul_zero] at T2
  refine ⟨B ^ 2 / c, _, T2, ?_⟩
  filter_upwards [T.ev, hL.eventually_ge_atTop 8] with n ⟨a0, a1, _, _, hW⟩ hn
  have low := lw (J0 n) (Jc n) (st n) hn
  have st' := is_state (1 / (L n : ℝ)) (st n)
  have S0 := Current.S_pos (t := 0) a0 a1 le_rfl (J0 n)
  have l0 : ∀ x, 0 ≤ lift (L n) g x := fun x => by have := Spin.Om_pos (1 / (L n : ℝ)) x; have := g0 (pt (L n) x); unfold lift; positivity
  have v := Current.var_le a0 a1 le_rfl st' (hB (L n))
  have k := Current.cum_le a0 a1 le_rfl st' l0 (fun x => (le_abs_self _).trans (hB (L n) x)) hW
  have es : isSig (μ' n) (L n) = Sig (μ n) (L n) := by unfold isSig Sig; rw [em n, inc_emb.measurableEmbedding.integral_map]; rfl
  rw [es] at low
  obtain ⟨h1, h2⟩ := num c0 S0 low v k ENNReal.toReal_nonneg
  have r0 : 0 < (1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ) := mul_pos (pow_pos a0 3) (Real.sqrt_pos.2 (J0 n))
  have Sg : 0 ≤ Sig (μ n) (L n) := integral_nonneg fun _ => sq_nonneg _
  have ae : ∀ σ : Conf, Current.Phi (J n).toNNReal (1 / (L n : ℝ)) (lift (L n) g) σ = (1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ) * ∑' x : Site, g (fun i => x i / L n) * inc σ x := fun σ => by
    have := phi_lift (J n).toNNReal 1 _ (L n) rfl g σ
    simp only [one_mul, mul_one] at this
    exact this
  have e2 : ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)
      = (∫ σ, Current.Phi (J n).toNNReal (1 / (L n : ℝ)) (lift (L n) g) σ ^ 2 ∂(μ' n : Measure Conf)) / (((1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ)) ^ 2 * Sig (μ n) (L n)) := by
    rw [← integral_div, em n, inc_emb.measurableEmbedding.integral_map]; exact integral_congr_ae (ae_of_all _ fun σ => (TT_pow r0 (ae σ) Sg).1)
  have e4 : ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 4 ∂(μ n : Measure Cfg)
      = (∫ σ, Current.Phi (J n).toNNReal (1 / (L n : ℝ)) (lift (L n) g) σ ^ 4 ∂(μ' n : Measure Conf)) / (((1 / (L n : ℝ)) ^ 3 * √((J n).toNNReal : ℝ)) ^ 2 * Sig (μ n) (L n)) ^ 2 := by
    rw [← integral_div, em n, inc_emb.measurableEmbedding.integral_map]; exact integral_congr_ae (ae_of_all _ fun σ => (TT_pow r0 (ae σ) Sg).2)
  rw [e2, e4]
  refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
  ring

/-! ### From the definitions of the statement to those of the proofs -/

/-- The half-space. -/
def HS (x : Z4) : Prop := 0 < x 3

lemma mem_half {n : ℕ} {x : Site} : x ∈ half n ↔ x ∈ zb n ∧ 0 < x 3 := Finset.mem_filter

lemma exh_half {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) : Exh HS fun i => half (m i) :=
  ⟨fun _ _ hx => (mem_half.1 hx).2, fun x hx => (hm.eventually_ge_atTop (nrm x)).mono fun _ hi => mem_half.2 ⟨mem_zb.2 hi, hx⟩⟩

lemma exh_cube {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) : Exh (fun _ => True) fun i => cube (m i) :=
  ⟨fun _ _ _ => trivial, fun x _ => (hm.eventually_ge_atTop (nrm x)).mono fun _ hi => mem_zb.2 hi⟩

lemma gibbsK_ev (ρ : Measure ℝ) (K : Site → Site → ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) : Spin.ev ρ (res K V) (fun φ => F (Phi4.ext V φ)) = gibbsK ρ K V F := rfl

/-- The law `ρ` of the statement and the law `ρ'` of the proofs give the same averages. -/
def Same (ρ ρ' : Measure ℝ) : Prop := (∀ K V F, gibbsK ρ' K V F = gibbsK ρ K V F) ∧ ∀ J V F, gibbs ρ' J V F = gibbs ρ J V F

lemma lim_iff {ρ ρ' : Measure ℝ} (N : Nice ρ') (S : Same ρ ρ') {K : Site → Site → ℝ} {V : ℕ → Finset Site} {μ : ProbabilityMeasure (Site → ℝ)} :
    Tendsto (fun i => law N.law K (V i)) atTop (𝓝 μ) ↔ ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ, Tendsto (fun k => gibbsK ρ K (V k) F) atTop (𝓝 (∫ φ, F φ ∂(μ : Measure (Site → ℝ)))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun F => ?_
  have : ∀ i, ∫ σ, F σ ∂(law N.law K (V i) : Measure Cfg) = gibbsK ρ K (V i) F := fun i => by rw [law_ev N.law (V i) F.continuous.measurable, gibbsK_ev, S.1]
  simp only [this]

lemma flat_K (ρ : Measure ℝ) {J : ℝ} (hJ : 0 ≤ J) (V : Finset Site) (F : (Site → ℝ) → ℝ) : gibbsK ρ (fl J.toNNReal) V F = gibbs ρ J V F := by
  rw [← gibbsK_ev]
  refine (gibbs_ev ρ J.toNNReal V (fl J.toNNReal) (fun _ _ => rfl) F).trans ?_
  rw [Real.coe_toNNReal _ hJ]

/-- What the general argument needs from the single-spin law. -/
structure Good (ρ ρ' : Measure ℝ) : Prop where
  nice : Nice ρ'
  same : Same ρ ρ'
  bdd : ∀ J, ∃ M, Bdd ρ' J M
  flat : FlatOK ρ

/-- The couplings are at most those of `ℤ⁴`. -/
def Le (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2, 0 ≤ J → -2 ≤ M2 → Below J.toNNReal (K J M2) HS

/-- `z⁻³ f`. -/
noncomputable def ww (f : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := (y 3 ^ 3)⁻¹ * f y

lemma ww_ts (f : (Fin 4 → ℝ) → ℝ) : tsupport (ww f) ⊆ tsupport f := closure_mono fun y hy h => hy (by simp [ww, h])

lemma ww_cont {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) : Continuous (ww f) := by
  refine continuous_of_tsupport fun y hy => ?_
  have p : 0 < y 3 := h.2.2 (ww_ts f hy)
  have : ContinuousAt (fun y : Fin 4 → ℝ => (y 3 ^ 3)⁻¹) y := ContinuousAt.inv₀ ((continuous_apply (3 : Fin 4)).pow 3).continuousAt (pow_pos p 3).ne'
  exact this.mul h.1.continuousAt

lemma ww_supp {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) : HasCompactSupport (ww f) := h.2.1.mono' ((subset_tsupport _).trans (ww_ts f))

lemma TA_TT {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) (S : ℝ) (L : ℕ) (φ : Site → ℝ) : TA S L f φ = TT S L (ww f) φ := by
  unfold TA TT
  congr 1
  refine tsum_congr fun x => ?_
  unfold ww
  by_cases z : (x 3 / L : ℝ) = 0
  · have : f (fun i => x i / L) = 0 := by
      by_contra k
      have p := h.2.2 (subset_tsupport f k)
      exact (show (0 : ℝ) < x 3 / L from p).ne' z
    simp [this]
  · field_simp

lemma ww_dom {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) {L : ℕ} (hL : 0 < L) (x : Z4) (hx : ww f (fun i => x i / L) ≠ 0) : HS x := by
  have k : f (fun i => x i / L) ≠ 0 := fun k => hx (by simp [ww, k])
  have p : (0 : ℝ) < x 3 / L := h.2.2 (subset_tsupport f k)
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  have : (0 : ℝ) < x 3 := by rwa [lt_div_iff₀ l, zero_mul] at p
  exact_mod_cast this

/-- Linear combinations of smeared fields. -/
lemma TT_sum {k : ℕ} {F : Fin k → (Fin 4 → ℝ) → ℝ} (hs : ∀ i, HasCompactSupport (F i)) {L : ℕ} (hL : 0 < L) (S : ℝ) (c : Fin k → ℝ) (φ : Cfg) :
    TT S L (fun y => ∑ i, c i * F i y) φ = ∑ i, c i * TT S L (F i) φ := by
  classical
  choose R hR using fun i => supp_cube (hs i)
  have hR' : ∀ i y, F i y ≠ 0 → ∀ j, |y j| ≤ ((∑ i, R i : ℕ) : ℝ) := fun i y hy j => (hR i y hy j).trans (by exact_mod_cast Finset.single_le_sum (f := R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hR2 : ∀ y, ∑ i, c i * F i y ≠ 0 → ∀ j, |y j| ≤ ((∑ i, R i : ℕ) : ℝ) := fun y hy j => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact hR' i y (right_ne_zero_of_mul hi) j
  rw [TT_lin hR2 hL (D := fun _ => True) fun _ _ => trivial]
  simp only [fun i => TT_lin (hR' i) hL (D := fun _ => True) (fun _ _ => trivial) S]
  unfold lin
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- What the proof uses, for laws `ρ n` that may change with `n`. -/
structure SeqH (ρ ρ' : ℕ → Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) (J M2 : ℕ → ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  good : ∀ n, Good (ρ n) (ρ' n)
  J0 : ∀ n, 0 ≤ J n
  mass : ∀ n, -2 ≤ M2 n
  scale : Tendsto L atTop atTop
  flat : ∀ n, State (ρ n) (J n) (μ n)
  ads : ∀ n, AdsState (ρ n) (K (J n) (M2 n)) (σ n)
  est : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → ∃ (K : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) ≤ K ∧
      3 * (∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 4 ∂(μ n : Measure Cfg) ≤ e n

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K)

include g in
/-- The case of one law. -/
lemma seq_fixH {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : Seq ρ K J M2 L μ σ) : SeqH (fun _ => ρ) (fun _ => ρ') K J M2 L μ σ :=
  ⟨fun _ => g, fun n => (s.crit n).1.le, s.mass, s.scale, s.flat, s.ads, g.flat J L μ s.crit s.scale s.flat⟩

include hK

/-- The general theorem for one test function. -/
theorem near_core {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {F : (Fin 4 → ℝ) → ℝ} (hc : Continuous F) (hs : HasCompactSupport F)
    (hD : ∀ L : ℕ, 0 < L → ∀ x : Z4, F (fun i => x i / L) ≠ 0 → HS x) :
    (∃ C, ∀ᶠ n in atTop, ∫ φ, TT (Sig (μ n) (L n)) (L n) F φ ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TT (Sig (μ n) (L n)) (L n) F φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TT (Sig (μ n) (L n)) (L n) F φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have N := fun n => (s.good n).nice
  choose M hM using fun n => (s.good n).bdd (J n).toNNReal
  have lμ : ∀ n, IsLim (N n).law (fl (J n).toNNReal) (fun _ => True) (μ n) := fun n => by
    obtain ⟨m, hm, st⟩ := s.flat n
    refine ⟨_, exh_cube hm, (lim_iff (N n) (s.good n).same).2 fun F => ?_⟩
    simpa only [flat_K (ρ n) (s.J0 n)] using st F
  have lσ : ∀ n, IsLim (N n).law (K (J n) (M2 n)) HS (σ n) := fun n => by
    obtain ⟨m, hm, st⟩ := s.ads n
    exact ⟨_, exh_half hm, (lim_iff (N n) (s.good n).same).2 st⟩
  exact dom_gauss_seq N (fun n => hK (J n) (M2 n) (s.J0 n) (s.mass n)) hM lσ lμ s.scale (flatIn_of N hM lμ s.scale s.est) hc hs fun n hn => hD (L n) hn

set_option maxHeartbeats 2000000 in
/-- Bounded variances, and characteristic functions close to those of normal laws. -/
theorem near_allH {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) :
    (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(σ n : Measure (Site → ℝ))
      - Real.exp (-(∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2)) atTop (𝓝 0) := by
  obtain ⟨a, b⟩ := near_core hK s (ww_cont hf) (ww_supp hf) fun L hL => ww_dom hf hL
  simp only [TA_TT hf]
  refine ⟨a, (b 1).congr fun n => ?_⟩
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [one_mul, mul_comm]
  · rw [one_pow, mul_one]

include g in
theorem ads_near : AdsNear ρ K := fun _ _ _ _ _ s _ hf => near_allH hK (seq_fixH g s) hf

/-- Limits are Gaussian, and lower bounds for the variances hold for the limit. -/
theorem gauss_var {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, Inside (f i))
    {ν : ProbabilityMeasure (Fin k → ℝ)} (lim : ToLaw L μ σ f ν) (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v ∧
      ∀ c₀ : ℝ, (∀ᶠ n in atTop, c₀ ≤ ∫ φ, TT (Sig (μ n) (L n)) (L n) (fun y => ∑ i, c i * ww (f i) y) φ ^ 2 ∂(σ n : Measure Cfg)) → c₀ ≤ v := by
  set F : (Fin 4 → ℝ) → ℝ := fun y => ∑ i, c i * ww (f i) y with hF
  have Fn : ∀ {y}, F y ≠ 0 → ∃ i, ww (f i) y ≠ 0 := fun {y} hy => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact ⟨i, right_ne_zero_of_mul hi⟩
  have Fc : Continuous F := continuous_finsetSum _ fun i _ => (ww_cont (hf i)).const_mul _
  have Fs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun i => (ww_supp (hf i)).isCompact) fun y hy => ?_
    obtain ⟨i, hi⟩ := Fn hy
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  obtain ⟨⟨C, hC⟩, b⟩ := near_core hK s Fc Fs fun L hL x hx => by
    obtain ⟨i, hi⟩ := Fn hx
    exact ww_dom (hf i) hL x hi
  set V : ℕ → ℝ := fun n => ∫ φ, TT (Sig (μ n) (L n)) (L n) F φ ^ 2 ∂(σ n : Measure Cfg) with hV
  have Vb : ∀ᶠ n in atTop, V n ∈ Set.Icc 0 C := hC.mono fun n h => ⟨integral_nonneg fun _ => sq_nonneg _, h⟩
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' Vb.frequently
  refine ⟨v.toNNReal, ?_, fun c₀ h => by rw [Real.coe_toNNReal v hv.1]; exact ge_of_tendsto Lv (hφ.tendsto_atTop.eventually h)⟩
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have l1 := (lim E).comp hφ.tendsto_atTop
  have l2 := (b u).comp hφ.tendsto_atTop
  have l3 : Tendsto (fun m => (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * u ^ 2 / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((Lv.neg.mul_const _).div_const 2))
  have l4 := l2.add l3
  rw [zero_add] at l4
  have e := tendsto_nhds_unique l1 (l4.congr' ?_)
  · have e' : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)) = (Real.exp (-v * u ^ 2 / 2) : ℂ) := by
      rw [← e]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)
      push_cast; rfl
    rw [e', Real.coe_toNNReal v hv.1]
    push_cast; congr 1; ring
  · filter_upwards [hφ.tendsto_atTop.eventually (s.scale.eventually_gt_atTop 0)] with m hm
    simp only [Function.comp_apply]
    change _ - (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ) + _ = _
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    change _ = Complex.exp ((u * ∑ i, c i * TA (Sig (μ (φ m)) (L (φ m))) (L (φ m)) (f i) τ : ℝ) * Complex.I)
    simp only [fun i => TA_TT (hf i)]
    rw [← TT_sum (fun i => ww_supp (hf i)) hm]

include g in
theorem ads_gauss : AdsGauss ρ K := fun _ _ _ _ _ s _ _ hf _ lim c => (gauss_var hK (seq_fixH g s) hf lim c).imp fun _ h => h.1

omit hK in
lemma TT_meas {F : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport F) {L : ℕ} (hL : 0 < L) (S : ℝ) : ∃ (s : Finset Z4) (w : Z4 → ℝ), TT S L F = lin s w := by
  classical
  obtain ⟨R, hR⟩ := supp_cube hs
  exact ⟨_, _, TT_lin hR hL (D := fun _ => True) (fun _ _ => trivial) S⟩

/-- Limits along subsequences exist. -/
theorem exist_allH {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, Inside (f i)) :
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLaw (fun n => L (s n)) (fun n => μ (s n)) (fun n => σ (s n)) f ν := by
  have T : ∀ i, ∃ C, ∀ᶠ n in atTop, ∫ φ, TA (Sig (μ n) (L n)) (L n) (f i) φ ^ 2 ∂(σ n : Measure Cfg) ≤ C := fun i => (near_allH hK s (hf i)).1
  choose C hC using T
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((s.scale.eventually_gt_atTop 0).and (eventually_all.2 hC))
  have G := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set X : ℕ → Cfg → Fin k → ℝ := fun n φ i => TA (Sig (μ (n + n₀)) (L (n + n₀))) (L (n + n₀)) (f i) φ with hX
  have Xl : ∀ n i, ∃ (t : Finset Z4) (w : Z4 → ℝ), (fun φ => X n φ i) = lin t w := fun n i => by
    obtain ⟨t, w, h⟩ := TT_meas (ww_supp (hf i)) (G n).1 (Sig (μ (n + n₀)) (L (n + n₀)))
    exact ⟨t, w, by rw [← h]; ext φ; exact TA_TT (hf i) _ _ _⟩
  have Xm : ∀ n, Measurable (X n) := fun n => measurable_pi_iff.2 fun i => by obtain ⟨t, w, h⟩ := Xl n i; rw [h]; exact (lin_loc t w).1.measurable
  have Xi : ∀ n i, Integrable (fun φ => X n φ i ^ 2) (σ (n + n₀) : Measure Cfg) := fun n i => by
    obtain ⟨t, w, h⟩ := Xl n i
    obtain ⟨M, hM⟩ := (s.good (n + n₀)).bdd (J (n + n₀)).toNNReal
    obtain ⟨m, hm, st⟩ := s.ads (n + n₀)
    have := lim_int (s.good (n + n₀)).nice (hK _ _ (s.J0 (n + n₀)) (s.mass _)) hM ⟨_, exh_half hm, (lim_iff (s.good (n + n₀)).nice (s.good (n + n₀)).same).2 st⟩ ((lin_loc t w).pow 2)
    simpa only [← h] using this
  let P : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun n => ⟨(σ (n + n₀) : Measure Cfg).map (X n), (Measure.isProbabilityMeasure_map_iff (Xm n).aemeasurable).2 inferInstance⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) | μ ∈ Set.range P} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal ((∑ i, C i) / r ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (∑ i, C i : ℝ)) |>.div_atTop (tendsto_pow_atTop (two_ne_zero)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    set Q : Cfg → ℝ := fun φ => ∑ i, X n φ i ^ 2 with hQ
    have q0 : ∀ φ, 0 ≤ Q φ := fun φ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have QI : Integrable Q (σ (n + n₀) : Measure Cfg) := integrable_finsetSum _ fun i _ => Xi n i
    have qi : ∫ φ, Q φ ∂(σ (n + n₀) : Measure Cfg) ≤ ∑ i, C i := by
      rw [hQ, integral_finsetSum _ fun i _ => Xi n i]
      exact Finset.sum_le_sum fun i _ => (G n).2 i
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) QI (r ^ 2)
    change (σ (n + n₀) : Measure Cfg).map (X n) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply (Xm n) (measurableSet_lt measurable_const measurable_norm)]
    have sub : X n ⁻¹' {x | r < ‖x‖} ⊆ {φ | r ^ 2 ≤ Q φ} := fun φ hφ => by
      have hφ : r < ‖X n φ‖ := hφ
      change r ^ 2 ≤ Q φ
      by_contra k'
      rw [not_le] at k'
      refine absurd hφ (not_lt.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_))
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hr.le
      exact (Finset.single_le_sum (f := fun i => X n φ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans k'.le
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans qi
  obtain ⟨ν, -, ψ, hψ, Lm⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := P) fun m => subset_closure ⟨m, rfl⟩
  refine ⟨fun m => ψ m + n₀, ν, fun x y h => Nat.add_lt_add_right (hψ h) n₀, fun F => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 Lm F).congr fun m => ?_
  exact integral_map (Xm (ψ m)).aemeasurable F.continuous.aestronglyMeasurable

include g in
theorem ads_exist : AdsExist ρ K := by
  have N := g.nice
  refine ⟨fun J M2 hJ hM2 => ?_, fun J M2 L μ σ s k f hf => ?_⟩
  · obtain ⟨M, hM⟩ := g.bdd J.toNNReal
    constructor
    · obtain ⟨μ, φ, hφ, h⟩ := exists_lim N (below_fl J.toNNReal) hM (V := cube) fun _ _ _ => trivial
      refine ⟨μ, φ, hφ.tendsto_atTop, fun F => ?_⟩
      simpa only [flat_K ρ hJ.1.le] using (lim_iff N g.same).1 h F
    · obtain ⟨μ, φ, hφ, h⟩ := exists_lim N (hK J M2 hJ.1.le hM2) hM (V := half) fun n x hx => (mem_half.1 hx).2
      exact ⟨μ, φ, hφ.tendsto_atTop, (lim_iff N g.same).1 h⟩
  · exact exist_allH hK (seq_fixH g s) hf

include g in
theorem ads_all : Ads ρ K := ⟨ads_gauss g hK, ads_near g hK, ads_exist g hK⟩

end main

/-! ### The two models -/

lemma nbr_ne {x y : Site} (h : nbr x y) : x ≠ y := by rintro rfl; simp [nbr] at h

lemma nbr_symm {x y : Site} : nbr x y ↔ nbr y x := by rw [nbr_iff, nbr_iff, Spin.nn_symm]

lemma le_phi : Le phiK := by
  intro J M2 J0 hM
  refine ⟨fun x y _ _ h => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold phiK; rw [ite_eq_right h]; split_ifs <;> [exact J0; exact le_rfl]
  · unfold phiK fl
    rw [Real.coe_toNNReal _ J0]
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
    rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]
    split_ifs
    · have : 0 ≤ J * (M2 + 2) / (x 3 : ℝ) ^ 2 := div_nonneg (mul_nonneg J0 (by linarith)) (sq_nonneg _)
      linarith
    · exact le_rfl
  · unfold phiK
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases k : nbr x y
      · rw [ite_eq_left k, ite_eq_left (nbr_symm.1 k)]
      · rw [ite_eq_right k, ite_eq_right fun h => k (nbr_symm.1 h)]

lemma le_ising : Le isingK := by
  intro J M2 J0 hM
  refine ⟨fun x y _ _ _ => ?_, fun x y hx hy => ?_, fun x y _ _ => ?_⟩
  · unfold isingK; split_ifs <;> [exact mul_nonneg J0 (le_max_left _ _); exact le_rfl]
  · unfold isingK fl
    rw [Real.coe_toNNReal _ J0]
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
      refine mul_le_of_le_one_right J0 (max_le zero_le_one ?_)
      have a : (0 : ℝ) < x 3 := by exact_mod_cast (show 0 < x 3 from hx)
      have b : (0 : ℝ) < y 3 := by exact_mod_cast (show 0 < y 3 from hy)
      have : 0 ≤ (M2 + 2) / (8 * (x 3 : ℝ) * (y 3 : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]
  · unfold isingK
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left (nbr_symm.1 k), mul_right_comm (8 : ℝ)]
    · rw [ite_eq_right k, ite_eq_right fun h => k (nbr_symm.1 h)]

lemma good_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : Good (phiSpin l b) (GS.nphi l (2 * b)) := by
  refine ⟨nice_phi hl _, ⟨fun K V F => ?_, gibbs_phi hl b⟩, fun J => ⟨_, Dom.bdd_phi hl _ J⟩, flat_phi_ok hl b⟩
  obtain ⟨c, c0, c1, e⟩ := nphi_eq hl b
  have := (GS.nphi_law (mu := 2 * b) hl).fin
  rw [e] at this
  rw [e]
  unfold gibbsK
  rw [pi_smul' (phiSpin l b), integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  exact mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.2 ⟨pow_ne_zero _ c0, ENNReal.pow_ne_top c1⟩)

lemma good_ising : Good isingSpin (Spin.ising 1) := ⟨nice_ising, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun J => ⟨1, Dom.bdd_ising J⟩, flat_ising_ok⟩

/-- **Anti-de Sitter space, `φ⁴` spins**: `exp(-l φ⁴ - b φ²)` with any `l > 0` and any real `b`. -/
theorem ads_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : Ads (phiSpin l b) phiK := ads_all (good_phi hl b) le_phi

/-- **Anti-de Sitter space, Ising spins.** -/
theorem ads_ising : Ads isingSpin isingK := ads_all good_ising le_ising

/-! ### The inequality -/

/-- **`-U₄` increases with the couplings.** -/
theorem ursell_mono_ising : UrsellMono := by
  intro ι _ _ J J' s s' h0 h a b c d
  let e : ZMod 2 ≃ Bool := ⟨fun z => decide (z = 0), fun b => if b then 0 else 1, by decide, by decide⟩
  have se : ∀ z : ZMod 2, spin (e z) = sg z := fun z => by simp [spin, sg, e]
  have S : ∀ (A : ι → ι → ℝ) {F : (ι → ℝ) → ℝ}, Measurable F → Spin.ev (Spin.ising 1) A F = isAv A F := fun A F hF => by
    unfold Spin.ev isAv
    rw [Current.free_ising (f := fun φ => F φ * Real.exp (PhiFour.pair A φ)) (hF.mul (PhiFour.measurable_pair _).exp), Current.free_ising (f := fun φ => Real.exp (PhiFour.pair A φ)) (PhiFour.measurable_pair _).exp]
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl ι) e), ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl ι) e) (fun s : ι → Bool => Real.exp _)]
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, se]
    rfl
  have U : ∀ A : ι → ι → ℝ, U4 (Spin.ising 1) A a b c d = -ursell4 A a b c d := fun A => by
    unfold Dom.U4 ursell4 Spin.G Spin.G4
    rw [S A (F := fun s => s a * s b) (by fun_prop), S A (F := fun s => s c * s d) (by fun_prop), S A (F := fun s => s a * s c) (by fun_prop), S A (F := fun s => s b * s d) (by fun_prop),
      S A (F := fun s => s a * s d) (by fun_prop), S A (F := fun s => s b * s c) (by fun_prop), S A (F := fun s => s a * s b * (s c * s d)) (by fun_prop)]
    simp only [mul_assoc]; ring
  rw [← U, ← U]
  exact mon_ising h0 h s' s a b c d

end FlatTriviality
