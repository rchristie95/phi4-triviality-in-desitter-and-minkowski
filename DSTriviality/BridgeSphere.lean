module

public import DSTriviality.StatementSphere
public import DSTriviality.SphCov
public import DSTriviality.CritSmall

/-!
# The free field with `M² = 2H²` on the sphere

`sphere_free_ising`, `sphere_free_phi`: the statement `SphereFree` of `StatementSphere.lean` holds for the Ising model and for all `φ⁴` models with `l > 0`;
`conformal_field`: the statement `ConformalField`.

Two parts are combined: the characteristic functions of the averages are Gaussian up to an error that tends to zero (`ising_gauss`, `phi_gauss` with
`ising_small`, `phi_small` at offset zero), and the variances converge (`sph_lim`, from the flat theorem `crit_free`).
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal

namespace DSTriviality.S4

open FlatTriviality Flat Current
open Spin (Om Om_pos ising ising_law)
open GS (nphi nphi_law lieb_ising lieb_phi)

/-- A function on the sphere, on the lattice. -/
noncomputable def lat (a : ℝ) (f : C(S4, ℝ)) (x : Z4) : ℝ := f (sp (pa a x))

lemma lat_one (a : ℝ) : lat a 1 = 1 := rfl

lemma lat_bd (f : C(S4, ℝ)) : ∃ M : ℝ, ∀ a x, |lat a f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  exact ⟨M, fun a x => hM _ (Set.mem_univ _)⟩

lemma field_eq (J : ℝ≥0) (a : ℝ) (f : C(S4, ℝ)) (φ : Site → ℝ) : ∑' x, ww J a (lat a f) x * φ x = a ^ 3 * √J * sphField a f φ := by
  unfold sphField
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  unfold ww
  rw [Om_W]
  change a ^ 3 * √J * W (pa a x) ^ 3 * f (sp (pa a x)) * φ x = a ^ 3 * √J * (W (pa a x) ^ 3 * f (sp (pa a x)) * φ x)
  ring

/-- The sums over boxes that give the variances. -/
lemma box_var {G : Z4 → ℝ} {B : ℝ} (J : ℝ≥0) {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 ≤ G v) (GB : ∀ v, G v ≤ B) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * G (x - y)) atTop (𝓝 (a ^ 6 * J * qa G a h)) := by
  have p : Tendsto (fun N => zb N ×ˢ zb N) atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (zb_mono h) (zb_mono h)) fun q =>
    ⟨max (nrm q.1) (nrm q.2), mem_product.2 ⟨mem_zb.2 (le_max_left _ _), mem_zb.2 (le_max_right _ _)⟩⟩
  have l := ((qa_sum ha h1 G0 GB hh).hasSum.comp p).const_mul (a ^ 6 * (J : ℝ))
  refine l.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold ww ph
  have : √(J : ℝ) * √J = J := Real.mul_self_sqrt J.2
  symm
  calc _ = a ^ 6 * (√(J : ℝ) * √J) * (h x * h y * (Om a x ^ 3 * Om a y ^ 3 * G (x - y))) := by ring
    _ = _ := by rw [this]

lemma mono_top {G : Z4 → ℝ} (C3 : Mono4 G) (v : Z4) : G v ≤ G 0 := C3 0 v (by rw [nrm_zero]; omega)

lemma qa_pos {G : Z4 → ℝ} (Gp : ∀ v, 0 < G v) (C3 : Mono4 G) {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : 0 < qa G a 1 := by
  have s := qa_sum (B := G 0) (H := 1) ha h1 (fun v => (Gp v).le) (mono_top C3) (h := 1) fun x => by simp
  have p : ∀ q : Z4 × Z4, 0 < (1 : Z4 → ℝ) q.1 * (1 : Z4 → ℝ) q.2 * ph G a q := fun q => by
    have := Om_pos a q.1; have := Om_pos a q.2; have := Gp (q.1 - q.2)
    simp only [Pi.one_apply, one_mul]; unfold ph; positivity
  exact s.tsum_pos (fun q => (p q).le) 0 (p 0)

/-- The last step, for any model: the averages have the limit law if they do up to an error and the variances converge. -/
lemma finish {V : ℕ → ℝ} {v : ℝ} (l : Tendsto V atTop (𝓝 v)) {c : ℕ → ℂ} (h : Tendsto (fun n => c n - (Real.exp (-V n / 2) : ℂ)) atTop (𝓝 0)) :
    Tendsto c atTop (𝓝 (Real.exp (-v / 2))) := by
  have b : Tendsto (fun n => (Real.exp (-V n / 2) : ℂ)) atTop (𝓝 (Real.exp (-v / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (l.neg.div_const 2))
  have := h.add b
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- Normalisation: the constants cancel. -/
lemma cancel {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (ha : 0 < a) (x s : ℝ) : a ^ 3 * √J * x / √((a ^ 3 * √J) ^ 2 * s) = x / √s := by
  have j : 0 < √(J : ℝ) := Real.sqrt_pos.2 J0
  have k : 0 < a ^ 3 * √(J : ℝ) := by positivity
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.le, mul_div_mul_left _ _ k.ne']

/-! ### Ising -/

lemma ising_field {J : ℝ≥0} {a : ℝ} (f : C(S4, ℝ)) (σ : Conf) : Current.Phi J a (lat a f) σ = a ^ 3 * √J * sphField a f (inc σ) := field_eq J a f (inc σ)

lemma ising_var {J : ℝ≥0} {a : ℝ} {μ : ProbabilityMeasure Conf} (C3 : Mono4 (GJ (ising 1) J)) (ha : 0 < a) (h1 : a ≤ 1) (hμ : IsState J 0 1 μ) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    ∫ σ, Current.Phi J a h σ ^ 2 ∂(μ : Measure Conf) = a ^ 6 * J * qa (GJ (ising 1) J) a h := by
  have l := mom_lim (ww_summable (J := J) ha h1 hh) 2 μ
  refine tendsto_nhds_unique l ((box_var J ha h1 (fun v => ENNReal.toReal_nonneg) (mono_top C3) hh).congr fun N => ?_)
  exact (ising_sq hμ (zb N) _).symm

set_option maxHeartbeats 1000000 in
/-- The characteristic functions of the averages of the Ising field on the sphere. -/
theorem ising_sph {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
    (H : ∀ f g : Test, Tendsto (fun n => cov (GJ (ising 1) (Jc (ising 1))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) {μ : ℕ → ProbabilityMeasure Conf}
    (hμ : ∀ n, IsState (Jc (ising 1)) 0 1 (μ n)) (f : C(S4, ℝ)) :
    Tendsto (fun n => ∫ σ, Complex.exp (Complex.I * ((sphField (a n) f (inc σ) / √(∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(μ n : Measure Conf)) : ℝ) : ℂ)) ∂(μ n : Measure Conf)) atTop
      (𝓝 (Real.exp (-(sphCov f f) / 2))) := by
  set J := Jc (ising 1) with hJ
  have J0 : 0 < J := Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
  have Tw := ising_two J0 le_rfl (hμ 0)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F⟩ := facts_crit (ising_law 1) lieb_ising fin_ising bdd_ising
  have C3 : Mono4 (GJ (ising 1) J) := F.C3
  obtain ⟨M, hM⟩ := lat_bd f
  obtain ⟨t₀, p, Sig, Tr⟩ := ising_small
  have T : Triv a (fun _ => 0) fun _ => J := (Tr ha (Eventually.of_forall fun n => ⟨a0 n, le_rfl, p.le⟩)).2
  have L := sph_lim Tw C3 (mono_top C3) ha a0 H f
  refine finish L ((ising_gauss T (Eventually.of_forall fun n => is_state (a n) (hμ n)) (h := fun n => lat (a n) f) (fun n => hM (a n)) 1).congr' ?_)
  filter_upwards [ha.eventually_le_const one_pos] with n h1
  have e1 := S_eq (a0 n) h1 le_rfl (is_state (a n) (hμ n))
  have v1 := ising_var C3 (a0 n) h1 (hμ n) (h := 1) (M := 1) fun x => by simp
  have vf := ising_var C3 (a0 n) h1 (hμ n) (hM (a n))
  have c : 0 < a n ^ 6 * (J : ℝ) := by have := a0 n; have : (0 : ℝ) < J := J0; positivity
  have S : Sr J 0 (a n) = (a n ^ 3 * √J) ^ 2 * ∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(μ n : Measure Conf) := by
    rw [← e1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have := ising_field (J := J) (a := a n) 1 σ
    rw [lat_one] at this
    simp only [this]; ring
  have r : (∫ σ, Current.Phi J (a n) (lat (a n) f) σ ^ 2 ∂(μ n : Measure Conf)) / Sr J 0 (a n) = qa (GJ (ising 1) J) (a n) (lat (a n) f) / qa (GJ (ising 1) J) (a n) 1 := by
    rw [vf, ← e1, v1, mul_div_mul_left _ _ c.ne']
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [ising_field, S, cancel J0 (a0 n), one_mul, mul_comm Complex.I]
  · rw [r, one_pow, mul_one]; rfl

/-! ### `φ⁴` -/

section phi
variable {l : ℝ} (hl : 0 < l) (mu : ℝ)
include hl

omit hl in
lemma phi_field {J : ℝ≥0} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) {μ : ProbabilityMeasure Phi4.Cfg} (hμ : Phi4.IsState l mu J 0 1 μ) (f : C(S4, ℝ)) :
    ∀ᵐ σ ∂(μ : Measure Phi4.Cfg), Phi4.Phi J a (lat a f) σ = a ^ 3 * √J * sphField a f σ :=
  (Phi4.good_ae ha h1 le_rfl (ph_state a hμ)).mono fun σ g => by
    unfold Phi4.Phi
    rw [ite_eq_left g]; exact field_eq J a f σ

lemma phi_var {J : ℝ≥0} {a : ℝ} {μ : ProbabilityMeasure Phi4.Cfg} (C3 : Mono4 (GJ (nphi l mu) J)) (ha : 0 < a) (h1 : a ≤ 1) (hμ : Phi4.IsState l mu J 0 1 μ) {h : Z4 → ℝ} {M : ℝ}
    (hh : ∀ x, |h x| ≤ M) : ∫ σ, Phi4.Phi J a h σ ^ 2 ∂(μ : Measure Phi4.Cfg) = a ^ 6 * J * qa (GJ (nphi l mu) J) a h := by
  have L := Phi4.mom_lim (J := J) ha h1 le_rfl (ph_state a hμ) hh 2
  refine tendsto_nhds_unique L ((box_var J ha h1 (fun v => ENNReal.toReal_nonneg) (mono_top C3) hh).congr fun N => ?_)
  exact (phi_sq hl hμ (zb N) _).symm

set_option maxHeartbeats 1000000 in
/-- The characteristic functions of the averages of the `φ⁴` field on the sphere. -/
theorem phi_sph {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
    (H : ∀ f g : Test, Tendsto (fun n => cov (GJ (nphi l mu) (Jc (nphi l mu))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (Jc (nphi l mu)) 0 1 (μ n)) (f : C(S4, ℝ)) :
    Tendsto (fun n => ∫ σ, Complex.exp (Complex.I * ((sphField (a n) f σ / √(∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg)) : ℝ) : ℂ)) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (Real.exp (-(sphCov f f) / 2))) := by
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have Tw := phi_two hl J0 le_rfl (hμ 0)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F⟩ := facts_crit (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have C3 : Mono4 (GJ (nphi l mu) J) := F.C3
  obtain ⟨M, hM⟩ := lat_bd f
  obtain ⟨t₀, p, Sig, Tr⟩ := phi_small hl mu
  have T : Phi4.Triv (fun _ => l) (fun _ => mu) a (fun _ => 0) fun _ => J := (Tr ha (Eventually.of_forall fun n => ⟨a0 n, le_rfl, by simpa using p.le⟩)).2
  have L := sph_lim Tw C3 (mono_top C3) ha a0 H f
  refine finish L ((Phi4.phi_gauss T (Eventually.of_forall fun n => ph_state (a n) (hμ n)) (h := fun n => lat (a n) f) (fun n => hM (a n)) 1).congr' ?_)
  filter_upwards [ha.eventually_le_const one_pos] with n h1
  have e1 := Phi4.S_eq (a0 n) h1 le_rfl (ph_state (a n) (hμ n))
  have v1 := phi_var hl mu C3 (a0 n) h1 (hμ n) (h := 1) (M := 1) fun x => by simp
  have vf := phi_var hl mu C3 (a0 n) h1 (hμ n) (hM (a n))
  have c : 0 < a n ^ 6 * (J : ℝ) := by have := a0 n; have : (0 : ℝ) < J := J0; positivity
  have S : Phi4.Sr l mu J 0 (a n) = (a n ^ 3 * √J) ^ 2 * ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg) := by
    rw [← e1, ← integral_const_mul]
    refine integral_congr_ae ((phi_field mu (a0 n) h1 (hμ n) 1).mono fun σ h => ?_)
    rw [lat_one] at h
    simp only [h]; ring
  have r : (∫ σ, Phi4.Phi J (a n) (lat (a n) f) σ ^ 2 ∂(μ n : Measure Phi4.Cfg)) / Phi4.Sr l mu J 0 (a n) = qa (GJ (nphi l mu) J) (a n) (lat (a n) f) / qa (GJ (nphi l mu) J) (a n) 1 := by
    rw [vf, ← e1, v1, mul_div_mul_left _ _ c.ne']
  congr 1
  · refine integral_congr_ae ((phi_field mu (a0 n) h1 (hμ n) f).mono fun σ h => ?_)
    simp only [h, S, cancel J0 (a0 n), one_mul, mul_comm Complex.I]
  · rw [r, one_pow, mul_one]; rfl

end phi

/-- `1/a` tends to infinity along the scales. -/
lemma fl_top {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) : Tendsto (fun n => ⌊1 / a n⌋₊) atTop atTop := by
  have : Tendsto (fun n => (a n)⁻¹) atTop atTop := (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩ : Tendsto a atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  simp only [one_div]
  exact tendsto_nat_floor_atTop.comp this

/-- The covariance on the sphere is nonnegative, as a limit of variances. -/
lemma cov_nn (f : C(S4, ℝ)) : 0 ≤ sphCov f f := by
  obtain ⟨E, thin, H⟩ := crit_free (ising_law 1) lieb_ising fin_ising bdd_ising dcp_ising
  choose i hi hE using fun N => thin_out thin (N + 1)
  set a : ℕ → ℝ := fun n => ((2 ^ i n : ℕ) : ℝ)⁻¹ with ha
  have fl : ∀ n, ⌊1 / a n⌋₊ = 2 ^ i n := fun n => by rw [ha, one_div, inv_inv, Nat.floor_natCast]
  have Lt : Tendsto (fun n => 2 ^ i n) atTop atTop := tendsto_atTop_mono (fun n => (by have := hi n; omega : n ≤ i n).trans Nat.lt_two_pow_self.le) tendsto_id
  have at0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Lt)
  have a0 : ∀ n, 0 < a n := fun n => by positivity
  obtain ⟨μ, hμ⟩ := Current.exists_state (J := Jc (ising 1)) (t := 0) (a := 1)
  have T := ising_two (Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising) le_rfl hμ
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F⟩ := facts_crit (ising_law 1) lieb_ising fin_ising bdd_ising
  have C3 : Mono4 (GJ (ising 1) (Jc (ising 1))) := F.C3
  refine sph_nonneg T C3 (mono_top C3) at0 a0 (fun f g => ?_) f
  simp only [fl]
  exact H _ Lt (fun n => by rw [Nat.log_pow one_lt_two]; exact hE n) f g

end DSTriviality.S4

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS

/-- **The limit covariance is that of the free field with `M² = 2H²`.** -/
theorem conformal_field : ConformalField := by
  refine ⟨S4.green_int, ?_, S4.sphCov_symm, S4.cov_nn, fun R f g => S4.sphCov_turn R f g, fun F hF q => S4.green_all hF q⟩
  have := S4.green_pos
  unfold sphCov
  simp only [_root_.one_apply, one_mul]
  exact div_self this.ne'

/-- **The Ising model on the sphere at the critical coupling and zero offset.** -/
theorem sphere_free_ising : SphereFree isingSpin := by
  have ci := crit_iff (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  obtain ⟨E, thin, H⟩ := crit_free (Spin.ising_law 1) lieb_ising fin_ising bdd_ising dcp_ising
  refine ⟨⟨_, (ci _).2 rfl⟩, E, thin, fun J hJ a a0 ha hE μ hμ f => ?_⟩
  obtain rfl := (ci J).1 hJ
  choose μ' s e using fun n => ising_state (J := Jc (Spin.ising 1)) (μ := μ n) (hμ n)
  refine (S4.ising_sph ha a0 (fun f g => H _ (S4.fl_top ha a0) hE f g) s f).congr fun n => ?_
  rw [e n, inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  unfold sphT
  simp only [e n, inc_emb.measurableEmbedding.integral_map]

/-- **`φ⁴` models on the sphere at the critical coupling and zero offset**, for every strength `l > 0` of the interaction. -/
theorem sphere_free_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereFree (phiSpin l b) := by
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have cc : ∀ J, Critical (phiSpin l b) J ↔ J = Jc (GS.nphi l (2 * b)) := fun J => by
    rw [← crit_iff (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)]
    unfold Critical AtMostCritical Subcrit
    simp only [g]
  obtain ⟨E, thin, H⟩ := crit_free (GS.nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl _) (bdd_phi hl _) (dcp_phi hl _)
  refine ⟨⟨_, (cc _).2 rfl⟩, E, thin, fun J hJ a a0 ha hE μ hμ f => ?_⟩
  obtain rfl := (cc J).1 hJ
  have s : ∀ n, Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) 0 1 (μ n) := fun n => by
    obtain ⟨m, hm, st⟩ := hμ n
    refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g]
    rfl
  exact S4.phi_sph hl _ ha a0 (fun f g => H _ (S4.fl_top ha a0) hE f g) s f

end FlatTriviality
