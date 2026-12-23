module

public import DSTriviality.StatementCrit
public import DSTriviality.CritScale
public import DSTriviality.BridgeMink

/-!
# The massless free field at the critical coupling

`crit_free_ising`, `crit_free_phi`: the statement `CritFree` of `StatementCrit.lean` holds for the Ising model and for all `φ⁴` models with `l > 0`;
`massless_free`: the statement `MasslessFree`.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal CompactlySupported

namespace DSTriviality.Flat

open Current FlatTriviality OS Spin GS

/-! ### The free covariance -/

lemma kf_inv (z : PP) : kf z = (4 * Real.pi ^ 2)⁻¹ * invSq z := by unfold kf invSq; rw [one_div, mul_inv, one_div]

lemma invSq_nonneg (z : PP) : 0 ≤ invSq z := by unfold invSq; positivity

lemma invSq_meas : Measurable invSq := by unfold invSq; fun_prop

lemma kmu_int (h : PP → ℝ) : ∫ z, h z ∂kmu = (4 * Real.pi ^ 2)⁻¹ * ∫ z, h z * invSq z := by
  unfold kmu
  rw [integral_withDensity_eq_integral_toReal_smul kf_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (ENNReal.ofReal (kf z)).toReal • h z = (4 * Real.pi ^ 2)⁻¹ * (h z * invSq z)
  rw [ENNReal.toReal_ofReal (kf_nonneg z), smul_eq_mul, kf_inv]; ring

lemma kmu_box : (kmu (bx 1)).toReal = (4 * Real.pi ^ 2)⁻¹ * ∫ z in boxes 1, invSq z := by
  have e : (kmu (bx 1)).toReal = ∫ z, (bx 1).indicator 1 z ∂kmu := by rw [integral_indicator_one (bx_meas 1)]; rfl
  have e2 : ∫ z, (boxes 1).indicator invSq z = ∫ z in boxes 1, invSq z := integral_indicator (bx_meas 1 : MeasurableSet (boxes 1))
  rw [e, kmu_int, ← e2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z ∈ bx 1
  · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]; exact (Set.indicator_of_mem (s := boxes 1) h _).symm
  · simp only [Set.indicator_of_notMem h, zero_mul]; exact (Set.indicator_of_notMem (s := boxes 1) h _).symm

lemma free_eq (f g : Test) : free f g = freeCov f g := by
  have := Real.pi_pos
  unfold free freeCov
  rw [kmu_int, kmu_box, mul_div_mul_left _ _ (by positivity)]

lemma invSq_int (r : ℝ) : IntegrableOn invSq (boxes r) := by
  refine ⟨invSq_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ invSq_nonneg)]
  have k := kmu_bx r
  unfold kmu at k
  rw [withDensity_apply _ (bx_meas r)] at k
  have c : 0 < (4 * Real.pi ^ 2)⁻¹ := by have := Real.pi_pos; positivity
  simp only [kf_inv, ENNReal.ofReal_mul c.le] at k
  rw [lintegral_const_mul _ invSq_meas.ennreal_ofReal] at k
  exact ENNReal.lt_top_of_mul_ne_top_right k.ne (ENNReal.ofReal_pos.2 c).ne'

lemma box_int_pos : 0 < ∫ z in boxes 1, invSq z := by
  have := bx_pos
  rw [kmu_box] at this
  exact pos_of_mul_pos_right this (by positivity)

lemma tens_int (f g : Test) : Integrable fun z : PP => f z.1 * g z.2 * invSq z := by
  obtain ⟨R1, h1⟩ := test_box f
  obtain ⟨R2, h2⟩ := test_box g
  have c : Continuous fun z : PP => f z.1 * g z.2 := (tens_uc f g).continuous
  have k : HasCompactSupport fun z : PP => f z.1 * g z.2 := by
    refine HasCompactSupport.intro (f.hasCompactSupport.isCompact.prod g.hasCompactSupport.isCompact) fun z hz => ?_
    by_contra h
    exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  obtain ⟨C, hC⟩ := k.exists_bound_of_continuous c
  have s : ∀ z : PP, z ∉ boxes (max R1 R2 : ℕ) → f z.1 * g z.2 * invSq z = 0 := fun z hz => by
    by_contra h
    have h := left_ne_zero_of_mul h
    exact hz fun i => ⟨(h1 _ (left_ne_zero_of_mul h) i).trans (by exact_mod_cast le_max_left _ _), (h2 _ (right_ne_zero_of_mul h) i).trans (by exact_mod_cast le_max_right _ _)⟩
  refine (integrableOn_iff_integrable_of_support_subset (s := boxes (max R1 R2 : ℕ)) fun z hz => by_contra fun k => hz (s z k)).1 ?_
  exact (invSq_int _).bdd_mul c.aestronglyMeasurable (ae_of_all _ hC)

lemma free_pos {f g : Test} (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (f1 : ∃ y, f y ≠ 0) (g1 : ∃ y, g y ≠ 0) : 0 < freeCov f g := by
  refine div_pos ?_ box_int_pos
  rw [integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (mul_nonneg (hf _) (hg _)) (invSq_nonneg z)) (tens_int f g)]
  obtain ⟨y1, h1⟩ := f1
  obtain ⟨y2, h2⟩ := g1
  have o : IsOpen {z : PP | f z.1 ≠ 0 ∧ g z.2 ≠ 0} := (isOpen_ne_fun (f.continuous.comp continuous_fst) continuous_const).inter (isOpen_ne_fun (g.continuous.comp continuous_snd) continuous_const)
  have p : 0 < vp {z : PP | f z.1 ≠ 0 ∧ g z.2 ≠ 0} := o.measure_pos vp ⟨(y1, y2), h1, h2⟩
  have d : ∀ᵐ z ∂vp, z.1 ≠ z.2 := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine ae_of_all _ fun x => ?_
    have : (Prod.mk x ⁻¹' {z : PP | z.1 = z.2}) = {x} := by ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {z : PP | z.1 = z.2}) = 0
    rw [this]; exact measure_singleton x
  refine p.trans_le (measure_mono_ae ?_)
  filter_upwards [d] with z hz h
  refine mul_ne_zero (mul_ne_zero h.1 h.2) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have : 0 < ∑ i, (z.1 i - z.2 i) ^ 2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by have := sub_ne_zero.2 hi; positivity⟩
  exact (one_div_pos.2 this).ne'

lemma free_rot (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) (f g : Test) : freeCov (f.comp (rot O h)) (g.comp (rot O h)) = freeCov f g := by
  have dt : |O.det| = 1 := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg O.det) two_ne_zero).1 (by rw [sq_abs, sq]; exact this)
  have mp : MeasurePreserving (rot O h) (volume : Measure (Fin 4 → ℝ)) volume := by
    refine ⟨(rot O h).continuous.measurable, ?_⟩
    have d0 : O.det ≠ 0 := fun k => by rw [k, abs_zero] at dt; exact zero_ne_one dt
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi d0
    rw [abs_inv, dt, inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  have m2 := mp.prod mp
  have em : MeasurableEmbedding (Prod.map (rot O h) (rot O h)) := ((rot O h).prodCongr (rot O h)).measurableEmbedding
  unfold freeCov
  congr 1
  refine Eq.trans ?_ (m2.integral_comp em fun z : PP => f z.1 * g z.2 * invSq z)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : invSq (Prod.map (rot O h) (rot O h) z) = invSq z := by
    unfold invSq
    congr 1
    have a : ∀ i, (Prod.map (rot O h) (rot O h) z).1 i - (Prod.map (rot O h) (rot O h) z).2 i = O.mulVec (z.1 - z.2) i := fun i => by
      rw [Matrix.mulVec_sub]; rfl
    simp only [a]
    have b : ∀ v : Fin 4 → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => sum_congr rfl fun i _ => sq _
    have c := b (z.1 - z.2)
    simp only [Pi.sub_apply] at c
    rw [b, c, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
  change _ = f _ * g _ * invSq (Prod.map (rot O h) (rot O h) z)
  rw [e]; rfl

/-! ### The critical coupling -/

lemma sub_to {ρ : Measure ℝ} (hρ : Spin.Law ρ) (J : ℝ≥0) (h : J ∈ Flat.Sub ρ) : Subcrit ρ J := by
  have F := fld_of hρ h
  refine ⟨∑' x, GJ ρ J x, fun n => ?_⟩
  have z0 : (0 : Z4) ∈ zb n := mem_zb.2 (by rw [nrm_zero]; omega)
  have e : ∀ x ∈ zb n, gibbs ρ J (cube n) (fun φ => φ 0 * φ x) = Spin.gV ρ (fl J) (zb n) x 0 := fun x hx => by
    unfold Spin.gV Spin.G
    rw [dite_eq_left ⟨hx, z0⟩, cube_eq, ← gibbs_ev ρ J (zb n) (fl J) fun _ _ => rfl]
    congr 1
    ext φ
    simp only [z0, hx, dite_true]; ring
  refine (sum_congr rfl e).le.trans (le_trans (sum_le_sum fun x _ => ?_) (F.sum.sum_le_tsum (zb n) fun x _ => F.nonneg x))
  have := gV_le_lim hρ (fun x => SS_top h x) (zb n) x 0
  rwa [sub_zero] at this

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

lemma crit_iff (J : ℝ) : Critical ρ J ↔ J = Jc ρ := by
  have p : (0 : ℝ) < Jc ρ := by exact_mod_cast Jc_pos hρ hL fin bd
  have a : AtMostCritical ρ (Jc ρ) := ⟨p, fun J' h0 h1 => by
    have := sub_to hρ J'.toNNReal (lt_Jc hρ hL fin bd ((Real.toNNReal_lt_iff_lt_coe h0).2 h1))
    rwa [Real.coe_toNNReal _ h0] at this⟩
  have b : ∀ J', AtMostCritical ρ J' → J' ≤ Jc ρ := fun J' h => (Real.toNNReal_le_iff_le_coe).1 (le_Jc hρ bd h)
  constructor
  · intro h
    exact le_antisymm (b J h.1) (not_lt.1 fun k => h.2 _ k a)
  · rintro rfl
    exact ⟨a, fun J' h k => absurd (b J' k) (not_le.2 h)⟩

end crit

lemma thin_out {E : Set ℕ} (h : Thin E) (N : ℕ) : ∃ i, N ≤ i ∧ i ∉ E := by
  by_contra k
  push Not at k
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  set m := max M (2 * N + 1) with hm
  have a := hM m (le_max_left _ _)
  have m1 : 2 * N + 1 ≤ m := le_max_right _ _
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have b : m - N ≤ (E ∩ Set.Iio m).ncard := by
    have s : ((Finset.Ico N m : Finset ℕ) : Set ℕ) ⊆ E ∩ Set.Iio m := fun i hi => by
      have := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
      exact ⟨k i this.1, this.2⟩
    have := Set.ncard_le_ncard s ((Set.finite_Iio m).inter_of_right E)
    rwa [Set.ncard_coe_finset, Nat.card_Ico] at this
  rw [div_lt_iff₀ m0] at a
  have c : (m : ℝ) ≤ 2 * (E ∩ Set.Iio m).ncard := by exact_mod_cast (by omega : m ≤ 2 * (E ∩ Set.Iio m).ncard)
  linarith

/-- The free covariance as a limit of lattice covariances. -/
lemma free_euclid : EuclidCov freeCov := by
  obtain ⟨E, thin, H⟩ := crit_free (ising_law 1) lieb_ising fin_ising bdd_ising dcp_ising
  choose i hi hE using fun N => thin_out thin (N + 1)
  set L : ℕ → ℕ := fun n => 2 ^ i n with hL
  have lg : ∀ n, Nat.log 2 (L n) = i n := fun n => Nat.log_pow one_lt_two _
  have Lt : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => (by have := hi n; omega : n ≤ i n).trans Nat.lt_two_pow_self.le) tendsto_id
  have L2 : ∀ n, 2 ≤ L n := fun n => by
    have := Nat.pow_le_pow_right two_pos (by have := hi n; omega : 1 ≤ i n)
    simpa [hL] using this
  obtain ⟨μ, hμ⟩ := Current.exists_state (J := Jc (ising 1)) (t := 0) (a := 1)
  have T := ising_two (Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising) le_rfl hμ
  obtain ⟨ns, C, mono, eu, lim, -⟩ := cov_lim (S := fun _ => GJ (ising 1) (Jc (ising 1))) (fun _ => T) L2 Lt
  have e : C = freeCov := by
    funext f g
    rw [← free_eq]
    exact tendsto_nhds_unique (lim f g) ((H L Lt (fun n => by rw [lg]; exact hE n) f g).comp mono.tendsto_atTop)
  rwa [e] at eu

/-- Characteristic functions with the free covariance. -/
lemma to_free {S : Z4 → ℝ} {L : ℕ → ℕ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} {f : Test} (c : Tendsto (fun n => cov S (L n) f f) atTop (𝓝 (free f f)))
    (ch : Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * FlatTriviality.T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ)) - (Real.exp (-(cov S (L n) f f) / 2) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * FlatTriviality.T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(freeCov f f) / 2))) := by
  rw [free_eq] at c
  have b : Tendsto (fun n => (Real.exp (-(cov S (L n) f f) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(freeCov f f) / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (c.neg.div_const 2))
  have := ch.add b
  rw [zero_add] at this
  exact this.congr fun n => by ring

end DSTriviality.Flat

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS

/-- **Properties of the massless free field.** -/
theorem massless_free : MasslessFree :=
  ⟨invSq_int, box_int_pos, free_euclid, fun O h f g => free_rot O h f g, fun _ _ hf hg f1 g1 => free_pos hf hg f1 g1, OS.real_time free_euclid⟩

/-- **The Ising model at the critical coupling.** -/
theorem crit_free_ising : CritFree isingSpin := by
  have ci := crit_iff (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  obtain ⟨E, thin, H⟩ := crit_free (Spin.ising_law 1) lieb_ising fin_ising bdd_ising dcp_ising
  refine ⟨⟨_, (ci _).2 rfl⟩, E, thin, fun J hJ L hL hE μ hμ f => ?_⟩
  obtain rfl := (ci J).1 hJ
  have J0 := Jc_pos (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  choose μ' s e using fun n => ising_state (J := Jc (Spin.ising 1)) (μ := μ n) (hμ n)
  refine to_free (H L hL hE f f) ((ising_char hL (fun _ => J0) (fun _ => le_rfl) s f).congr fun n => ?_)
  congr 1
  rw [e n, inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Complex.exp _ = Complex.exp _
  congr 3
  unfold isT T isSig Sig Flat.pt
  rw [e n, inc_emb.measurableEmbedding.integral_map, one_div, inv_mul_eq_div]; rfl

/-- **`φ⁴` models at the critical coupling**, for every strength `l > 0` of the interaction. -/
theorem crit_free_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : CritFree (phiSpin l b) := by
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have cc : ∀ J, Critical (phiSpin l b) J ↔ J = Jc (GS.nphi l (2 * b)) := fun J => by
    rw [← crit_iff (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)]
    unfold Critical AtMostCritical Subcrit
    simp only [g]
  obtain ⟨E, thin, H⟩ := crit_free (GS.nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl _) (bdd_phi hl _) (dcp_phi hl _)
  refine ⟨⟨_, (cc _).2 rfl⟩, E, thin, fun J hJ L hL hE μ hμ f => ?_⟩
  obtain rfl := (cc J).1 hJ
  have J0 := Jc_pos (GS.nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl _) (bdd_phi hl _)
  have s : ∀ n, Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) 0 1 (μ n) := fun n => by
    obtain ⟨m, hm, st⟩ := hμ n
    refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g]
    rfl
  refine to_free (H L hL hE f f) ((phi_char hl _ hL (fun _ => J0) (fun _ => le_rfl) s f).congr fun n => ?_)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Complex.exp _ = Complex.exp _
  congr 3
  unfold phT T phSig Sig Flat.pt
  rw [one_div, inv_mul_eq_div]; rfl

end FlatTriviality
