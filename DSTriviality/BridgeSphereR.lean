module

public import DSTriviality.StatementSphereR
public import DSTriviality.RCrit
public import DSTriviality.Tune
public import DSTriviality.BridgeSphere2

/-!
# The sphere: bounded response implies Gaussian averages, the statement of `StatementSphereR.lean`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS DSTriviality.Tune DSTriviality.S4
open Spin (Om Om_pos)

/-- (R) from the bound for the response. -/
lemma R_of {G : Z4 → Z4 → ℝ≥0∞} {J : ℝ≥0} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) {B : ℝ} (bd : ∀ x y, G x y ≤ ENNReal.ofReal B) {Sig s : ℝ} (s0 : 0 ≤ s) {r : Z4 → ℝ}
    (hr : ∀ x, r x = J * a ^ 2 * (HI G a x).toReal / Om a x) (h : ∀ x, r x ≤ Sig * s) (x : Z4) :
    ENNReal.ofReal (a ^ 2 * J) * HI G a x ≤ Sig.toNNReal * ENNReal.ofReal s * ENNReal.ofReal (Om a x) := by
  have o := Om_pos a x
  have k := (h x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Sig) s0)
  rw [hr, div_le_iff₀ o] at k
  rw [← ENNReal.ofReal_toReal (HI_fin ha h1 bd x), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Sig.toNNReal.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg Sig.toNNReal.coe_nonneg s0)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A nonnegative function that is not zero is bounded below on a ball. -/
lemma ball_low {h : C(S4, ℝ)} (h0 : ∀ p, 0 ≤ h p) (hp : ∃ p, h p ≠ 0) :
    ∃ δ > 0, ∃ r > 0, ∃ z : Fin 4 → ℝ, ∀ (a : ℝ) (x : Z4), (∀ i, |a * x i - z i| ≤ r) → δ ≤ lat a h x := by
  obtain ⟨z, hz⟩ := chart_pt hp
  have pos : 0 < h (stereo z) := lt_of_le_of_ne (h0 _) (Ne.symm hz)
  have c : ContinuousAt (fun y => h (stereo y)) z := (h.continuous.comp stereo_cont).continuousAt
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (c.eventually_const_lt (half_lt_self pos))
  refine ⟨h (stereo z) / 2, half_pos pos, r / 2, half_pos r0, z, fun a x hx => (hr (y := fun i => a * x i) ?_).le⟩
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos r0).le).2 fun i => ?_) (half_lt_self r0)
  rw [Real.dist_eq]; exact hx i

/-- (R) for the Ising model on the sphere, from the bound for the response in the plain states. -/
lemma isingR_of {a t Sig : ℝ} (a0 : 0 < a) (h1 : a ≤ 1) (t0 : 0 ≤ t) {μ σ : ProbabilityMeasure (Site → ℝ)} {μ' σ' : ProbabilityMeasure Conf} (s : IsState (Jc (Spin.ising 1)) 0 1 μ')
    (e : (μ : Measure (Site → ℝ)) = (μ' : Measure Conf).map inc) (s' : IsState (Jc (Spin.ising 1)) t a σ') (e' : (σ : Measure (Site → ℝ)) = (σ' : Measure Conf).map inc)
    (hR : ∀ x, respS (Jc (Spin.ising 1)) a σ x ≤ Sig * unitS (Jc (Spin.ising 1)) a μ) : IsingR Sig.toNNReal a t := by
  set J := Jc (Spin.ising 1)
  have J0 : 0 < J := Jc_pos (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  have u : unitS J a μ = Sr J 0 a := by
    unfold unitS
    rw [e, inc_emb.measurableEmbedding.integral_map, S4.ising_S a0 h1 le_rfl (is_state a s), S4.sq_unit]
  have bd : ∀ x y, isG J t a x y ≤ ENNReal.ofReal 1 := fun x y => by simpa using isG_le_one t0 x y
  have eS : SP J (isG J 0 1) a = ENNReal.ofReal (Sr J 0 a) := by
    rw [← isG_zero a]; exact (ENNReal.ofReal_toReal (SP_fin a0 h1 le_rfl)).symm
  refine ⟨a0, t0, fun x => ?_⟩
  rw [eS]
  refine R_of a0 h1 bd (S_pos a0 h1 le_rfl J0).le (r := respS J a σ) (fun x => ?_) (fun x => u ▸ hR x) x
  unfold respS
  rw [cf_Om, resp_int a0 h1 zero_le_one bd (fun x y => ?_) x]
  rw [e']
  exact ⟨(inc_emb.measurableEmbedding.integrable_map_iff).2 (show Integrable (fun s : Conf => (s x : ℝ) * s y) (σ' : Measure Conf) from cont_int _ (by fun_prop) _), by
    rw [inc_emb.measurableEmbedding.integral_map]; exact state_two t0 s' x y⟩

/-- (R) for the `φ⁴` models on the sphere, from the bound for the response. -/
lemma phiR_of {l m a Sig : ℝ} {t : ℝ × ℝ} (hl : 0 < l) (a0 : 0 < a) (h1 : a ≤ 1) (d0 : 0 ≤ t) {μ σ : ProbabilityMeasure (Site → ℝ)}
    (s : Phi4.IsState l m (Jc (GS.nphi l m)) 0 1 μ) (s' : Phi4.IsState l m (Jc (GS.nphi l m)) t a σ)
    (hR : ∀ x, respS (Jc (GS.nphi l m)) a σ x ≤ Sig * unitS (Jc (GS.nphi l m)) a μ) : PhiR Sig.toNNReal l m a t := by
  set J := Jc (GS.nphi l m)
  have J0 : 0 < J := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  have u : unitS J a μ = Phi4.Sr l m J 0 a := by
    unfold unitS
    rw [S4.phi_S hl m a0 h1 le_rfl (ph_state a s), S4.sq_unit]
  have bd := Phi4.phG_le (mu := m) (J := J) (a := a) hl d0
  have eS : SP J (Phi4.phG l m J 0 1) a = ENNReal.ofReal (Phi4.Sr l m J 0 a) := by
    rw [← Phi4.phG_zero a]; exact (ENNReal.ofReal_toReal (Phi4.SP_fin hl a0 h1 le_rfl)).symm
  refine ⟨a0, d0, fun x => ?_⟩
  rw [eS]
  refine R_of a0 h1 bd (Phi4.S_pos hl a0 h1 le_rfl J0).le (r := respS J a σ) (fun x => ?_) (fun x => u ▸ hR x) x
  unfold respS
  rw [cf_Om, resp_int a0 h1 (zero_le_one.trans (GS.MB_pos hl d0)) bd (fun x y => ⟨?_, Phi4.state_two d0 s' x y⟩) x]
  obtain ⟨_, _, _, L⟩ := Phi4.state_lim s' d0
  exact (L (((Phi4.loc_coord x).mono (u := {x, y}) (by simp)).mul ((Phi4.loc_coord y).mono (by simp)))).1

/-- **Ising spins with the mass in the bonds.** -/
theorem sphere_reg_ising : SphereReg isingSpin bondK := fun J hJ a t a0 ha t0 μ σ hμ hσ Sig hR => by
  obtain rfl := (crit_iff (Spin.ising_law 1) lieb_ising fin_ising bdd_ising J).1 hJ
  set J := Jc (Spin.ising 1)
  have J0 : 0 < J := Jc_pos (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  choose μ' s e using fun n => ising_state (J := J) (hμ n)
  choose σ' s' e' using fun n => ising_stateK (J := J) (t := t n) (a := a n) (fun x y => by rw [bondK_cp _ (t0 n), cp_bond]) (hσ n)
  have a1 := ha.eventually_le_const one_pos
  have R : ∀ᶠ n in atTop, IsingR Sig.toNNReal (a n) (t n) := by
    filter_upwards [a1] with n h1 using isingR_of (a0 n) h1 (t0 n) (s n) (e n) (s' n) (e' n) (hR n)
  refine ⟨ising_ta ha R, fun h h0 hp F => ?_⟩
  obtain ⟨H, hH⟩ := lat_bd h
  obtain ⟨δ, d0, r, r0, z, low⟩ := ball_low h0 hp
  refine (ising_sphere_gauss_R ha R (Eventually.of_forall s') (h := fun n => lat (a n) h) (fun n x => h0 _) (fun n x => (le_abs_self _).trans (hH _ _)) d0 r0 (fun n => low (a n)) F).congr fun n => ?_
  rw [e', inc_emb.measurableEmbedding.integral_map, inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ising_field, mul_pow _ (sphField _ _ _), integral_const_mul]
  exact congrArg F (S4.cancel J0 (a0 n) _ _)

lemma sphere_reg_phi {l : ℝ} (hl : 0 < l) (m : ℝ) (b : Bool) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr b t) a x y) :
    SphereReg (phiSpin l m) K := fun J hJ a t a0 ha t0 μ σ hμ hσ Sig hR => by
  obtain rfl := (crit_phi_eq hl m J).1 hJ
  set J := Jc (GS.nphi l (2 * m))
  have J0 : 0 < J := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  have s : ∀ n, Phi4.IsState l (2 * m) J 0 1 (μ n) := fun n => by
    have := state_phi hl m (J := J) (by exact_mod_cast J0) (hμ n)
    rwa [Real.toNNReal_coe] at this
  have s' : ∀ n, Phi4.IsState l (2 * m) J (dr b (t n)) (a n) (σ n) := fun n => (phi_stateK hl fun x y => hK J (t n) (a n) x y (t0 n)).1 (hσ n)
  have d0 := fun n => dr_nonneg b (t0 n)
  have a1 := ha.eventually_le_const one_pos
  have R : ∀ᶠ n in atTop, PhiR Sig.toNNReal l (2 * m) (a n) (dr b (t n)) := by
    filter_upwards [a1] with n h1 using phiR_of hl (a0 n) h1 (d0 n) (s n) (s' n) (hR n)
  have ta := phi_ta hl ha R
  have T : Phi4.Triv (fun _ => l) (fun _ => 2 * m) a (fun n => dr b (t n)) fun _ => J := by
    cases b
    · exact site_sphere_R hl ha R
    · exact bond_sphere_R hl ha R
  refine ⟨by cases b; exacts [ta.2, ta.1], fun h h0 hp F => ?_⟩
  obtain ⟨H, hH⟩ := lat_bd h
  obtain ⟨δ, δ0, r, r0, z, low⟩ := ball_low h0 hp
  refine (phi_sphere_b hl ha R T (Eventually.of_forall s') (h := fun n => lat (a n) h) (fun n x => h0 _) (fun n x => (le_abs_self _).trans (hH _ _)) δ0 r0 (fun n => low (a n)) F).congr' ?_
  filter_upwards [a1] with n h1
  have f := S4.phi_field' (a0 n) h1 (d0 n) (s' n) h
  have v : ∫ τ, Phi4.Phi J (a n) (lat (a n) h) τ ^ 2 ∂(σ n : Measure Phi4.Cfg) = (a n ^ 3 * √J) ^ 2 * ∫ τ, sphField (a n) h τ ^ 2 ∂(σ n : Measure Phi4.Cfg) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (f.mono fun φ k => by simp only [k, mul_pow])
  refine integral_congr_ae (f.mono fun φ k => ?_)
  exact congrArg F ((congrArg₂ (fun x y => x / √y) k v).trans (S4.cancel J0 (a0 n) _ _))

/-- **`φ⁴` spins with the mass in a site term.** -/
theorem sphere_reg_site {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereReg (phiSpin l b) siteK := sphere_reg_phi hl b false fun J t a x y _ => siteK_cp J t a x y

/-- **`φ⁴` spins with the mass in the bonds.** -/
theorem sphere_reg_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereReg (phiSpin l b) bondK := sphere_reg_phi hl b true fun J _ a x y ht => bondK_cp J ht a x y

end FlatTriviality
