module

public import DSTriviality.StatementRight
public import DSTriviality.RightCrit
public import DSTriviality.CritSphere
public import DSTriviality.BridgeCrit
public import DSTriviality.Tune

/-!
# Continuity at the critical point: the statements, and the theorems on the sphere

`cont_ising`, `cont_phi`, `cont_mass`: the statements of `StatementRight.lean`.
`ising_sphere`, `ising_sphere_gauss`, `bond_sphere`, `site_sphere`, `bond_sphere_gauss`, `site_sphere_gauss`: the theorems of `CritSphere.lean`, now without the assumption that the flat two-point
function is continuous at the critical point.  What is still assumed is (R) and `t a² → 0`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current GS
open Spin (Law gV gInf ising ising_law)

variable {ρ : Measure ℝ}

/-- Continuity from both sides. -/
lemma both_J (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {v : Z4} (h : Tendsto (fun J' : ℝ≥0 => (SS ρ J' v).toReal) (𝓝[≥] (Jc ρ)) (𝓝 (SS ρ (Jc ρ) v).toReal)) :
    ContinuousAt (fun J : ℝ≥0 => (SS ρ J v).toReal) (Jc ρ) := by
  have l := SS_left hρ hL fin bd v
  unfold ContinuousAt
  rw [← nhdsLT_sup_nhdsGE]
  exact l.sup h

/-- Continuity from both sides in the mass. -/
lemma both_mass {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) {v : Z4} (h : Tendsto (fun m => (SS (nphi l m) J v).toReal) (𝓝[≤] mu) (𝓝 (SS (nphi l mu) J v).toReal)) :
    ContinuousAt (fun m => (SS (nphi l m) J v).toReal) mu := by
  classical
  unfold ContinuousAt
  rw [← nhdsLE_sup_nhdsGT]
  refine h.sup (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · have li := gV_lim (J := J) (nphi_law (mu := mu) hl) (fin_phi hl mu J) (V := zb) (fun _ => subset_rfl) v 0
    rw [sub_zero] at li
    obtain ⟨m, hm⟩ := (li.eventually_const_lt ha).exists
    have c := Tune.gV_contA (ρ := nphi l mu) (nphi_law hl) (K := fun t x y => fl J x y + t * if x = y then 1 else 0) (A := fl J) (B := fun x y => if x = y then 1 else 0) (fun _ _ _ => rfl) (zb m) v 0
    have e : ∀ s : ℝ, gV (nphi l mu) (fun x y => fl J x y + (mu - s) * if x = y then 1 else 0) (zb m) v 0 = gV (nphi l s) (fl J) (zb m) v 0 := fun s => by
      unfold gV
      split_ifs with k
      · have g := G_mass (V := (zb m : Finset Z4)) hl mu (fun a b => fl J a b) (s - mu) ⟨v, k.1⟩ ⟨0, k.2⟩
        rw [add_sub_cancel] at g
        rw [← g]
        congr 1
        ext a b
        change fl J a b + (mu - s) * (if (a : Z4) = b then 1 else 0) = fl J a b + -(s - mu) * (1 : Matrix _ _ ℝ) a b
        rw [Matrix.one_apply]
        simp only [Subtype.ext_iff, neg_sub]
      · rfl
    have c2 : Continuous fun s : ℝ => gV (nphi l s) (fl J) (zb m) v 0 := (c.comp (continuous_const.sub continuous_id)).congr e
    filter_upwards [((c2.tendsto mu).mono_left nhdsWithin_le_nhds).eventually_const_lt hm] with s hs
    have := gV_le_lim (nphi_law (mu := s) hl) (fin_phi hl s J) (zb m) v 0
    rw [sub_zero] at this
    exact hs.trans_le this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ENNReal.toReal_mono (fin_phi hl _ _ _) (SS_mass hl (le_of_lt hs) J v)).trans_lt ha

/-! ### The theorems on the sphere -/

section sphere
variable {Sig : ℝ≥0} {a : ℕ → ℝ}

/-- **`W/S² → 0` for the critical Ising bond model on the sphere**, from (R) and `t a² → 0`. -/
theorem ising_sphere {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n)) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) :
    Triv a t fun _ => Jc (ising 1) := ising_sphere_triv ha hR ising_right ta

/-- **Averages of the field against `h ≥ 0` are Gaussian in the limit.** -/
theorem ising_sphere_gauss {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n)) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0))
    {μ : ℕ → ProbabilityMeasure Conf} (hμ : ∀ᶠ n in atTop, IsState (Jc (ising 1)) (t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Current.Phi (Jc (ising 1)) (a n) (h n) σ / √(∫ τ, Current.Phi (Jc (ising 1)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Conf))) ∂(μ n : Measure Conf)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := ising_sphere_b ha hR ising_right ta hμ h0 hh hδ hρ low F

variable {l mu : ℝ} (hl : 0 < l) (ha : Tendsto a atTop (𝓝 0))
include hl ha

/-- **`W/S² → 0` for the critical `φ⁴` bond model on the sphere**, from (R) and `t a² → 0`. -/
theorem bond_sphere {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n, 0)) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) :
    Phi4.Triv (fun _ => l) (fun _ => mu) a (fun n => (t n, 0)) fun _ => Jc (nphi l mu) := bond_sphere_triv hl ha hR (phi_right hl mu) ta

/-- **`W/S² → 0` for the critical `φ⁴` site model on the sphere**, from (R) and `t a² → 0`. -/
theorem site_sphere {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (0, t n)) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) :
    Phi4.Triv (fun _ => l) (fun _ => mu) a (fun n => (0, t n)) fun _ => Jc (nphi l mu) := site_sphere_triv hl ha hR (phi_mass hl mu) ta

/-- **Averages of the field against `h ≥ 0` are Gaussian in the limit**, bond model. -/
theorem bond_sphere_gauss {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n, 0)) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0))
    {μ : ℕ → ProbabilityMeasure Phi4.Cfg} (hμ : ∀ᶠ n in atTop, Phi4.IsState l mu (Jc (nphi l mu)) (t n, 0) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi4.Phi (Jc (nphi l mu)) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi l mu)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := phi_sphere_b hl ha hR (bond_sphere hl ha hR ta) hμ h0 hh hδ hρ low F

/-- **Averages of the field against `h ≥ 0` are Gaussian in the limit**, site model. -/
theorem site_sphere_gauss {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (0, t n)) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0))
    {μ : ℕ → ProbabilityMeasure Phi4.Cfg} (hμ : ∀ᶠ n in atTop, Phi4.IsState l mu (Jc (nphi l mu)) (0, t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi4.Phi (Jc (nphi l mu)) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi l mu)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := phi_sphere_b hl ha hR (site_sphere hl ha hR ta) hμ h0 hh hδ hρ low F

end sphere

end DSTriviality.Flat

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat

lemma two_point {ρ : Measure ℝ} (hρ : Spin.Law ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (J : ℝ≥0) : TwoPoint ρ J fun x => (SS ρ J x).toReal := fun x => by
  have l := gV_lim (J := J) hρ (fin J) (V := zb) (fun _ => subset_rfl) x 0
  rw [sub_zero] at l
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop (nrm x)] with n hn
  have hx : x ∈ zb n := mem_zb.2 hn
  have z0 : (0 : Site) ∈ zb n := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  unfold Spin.gV Spin.G
  rw [dite_eq_left ⟨hx, z0⟩, cube_eq, ← gibbs_ev ρ J (zb n) (fl J) fun _ _ => rfl]
  congr 1
  ext φ
  simp only [z0, hx, dite_true]; ring

/-- **Ising spins.** -/
theorem cont_ising : ContCoupling isingSpin := by
  have ci := crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising
  refine ⟨fun J x => (SS (Spin.ising 1) J.toNNReal x).toReal, fun J hJ => ?_, ⟨_, (ci _).2 rfl⟩, fun J hJ x => ?_⟩
  · have := two_point (Spin.ising_law 1) fin_ising J.toNNReal
    rwa [Real.coe_toNNReal _ hJ] at this
  · obtain rfl := (ci J).1 hJ
    have c := both_J (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising (right_J (Spin.ising_law 1) Src.four_ising (fin_ising _) (fun m m0 => ising_mag m0) x)
    rw [← Real.toNNReal_coe (r := Jc (Spin.ising 1))] at c
    exact ContinuousAt.comp (f := Real.toNNReal) c continuous_real_toNNReal.continuousAt

lemma crit_phi_eq {l : ℝ} (hl : 0 < l) (b J : ℝ) : Critical (phiSpin l b) J ↔ J = Jc (GS.nphi l (2 * b)) := by
  rw [← crit_iff (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)]
  unfold Critical AtMostCritical Subcrit
  simp only [gibbs_phi hl b]

lemma two_phi {l : ℝ} (hl : 0 < l) (b J : ℝ) (hJ : 0 ≤ J) : TwoPoint (phiSpin l b) J fun x => (SS (GS.nphi l (2 * b)) J.toNNReal x).toReal := fun x => by
  have := two_point (GS.nphi_law hl) (fin_phi hl (2 * b)) J.toNNReal x
  rw [Real.coe_toNNReal _ hJ] at this
  simpa only [gibbs_phi hl b] using this

/-- **`φ⁴`, in the coupling.** -/
theorem cont_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : ContCoupling (phiSpin l b) := by
  refine ⟨fun J x => (SS (GS.nphi l (2 * b)) J.toNNReal x).toReal, two_phi hl b, ⟨_, (crit_phi_eq hl b _).2 rfl⟩, fun J hJ x => ?_⟩
  obtain rfl := (crit_phi_eq hl b J).1 hJ
  have r := phi_right hl (2 * b) x
  have e : ∀ J, Phi4.phG0 l (2 * b) J x = (SS (GS.nphi l (2 * b)) J x).toReal := fun J => by unfold Phi4.phG0; rw [phG_SS]
  simp only [e] at r
  have c := both_J (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _) r
  rw [← Real.toNNReal_coe (r := Jc (GS.nphi l (2 * b)))] at c
  exact ContinuousAt.comp (f := Real.toNNReal) c continuous_real_toNNReal.continuousAt

/-- **`φ⁴`, in the mass.** -/
theorem cont_mass {l : ℝ} (hl : 0 < l) : ContMass l := by
  refine ⟨fun b J x => (SS (GS.nphi l (2 * b)) J.toNNReal x).toReal, two_phi hl, fun b J hJ x => ?_⟩
  obtain rfl := (crit_phi_eq hl b J).1 hJ
  simp only [Real.toNNReal_coe]
  have r := phi_mass hl (2 * b) x
  have e : ∀ m J, Phi4.phG0 l m J x = (SS (GS.nphi l m) J x).toReal := fun m J => by unfold Phi4.phG0; rw [phG_SS]
  simp only [e] at r
  exact ContinuousAt.comp (f := fun b' : ℝ => 2 * b') (both_mass hl (2 * b) _ r) (by fun_prop)

end FlatTriviality
