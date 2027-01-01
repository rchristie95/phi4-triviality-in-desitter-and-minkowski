import RealTime.ScaleGauss
import RealTime.ScaleStatement
import DSTriviality.BridgeAdS3
import DSTriviality.BridgeCritSeq

/-!
# The scaling limits without exceptional scales

All statements of `ScaleStatement.lean` except `ZetaLimit`, for a critical `φ⁴` model at the coupling `1` whose two-point function has a profile `Prof` with `Z > 0`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)
open DSTriviality.GS (nphi nphi_law lieb_phi cp)
open FlatTriviality

/-! ### The constants -/

lemma unit_kmu : FlatTriviality.unit = (kmu (bx 1)).toReal := by rw [kmu_box]; unfold FlatTriviality.unit; rw [one_div]

theorem constants_of (ar : area.real Set.univ = 8 * Real.pi ^ 2 / 3) : Constants := by
  refine ⟨fun f g => ?_, fun f h => ?_⟩
  · have p := box_int_pos
    have q := Real.pi_pos
    have e : masslessCov f g = 1 / (4 * Real.pi ^ 2) * ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * g z.2 * invSq z := by
      unfold masslessCov
      rw [← integral_const_mul]
      congr 1; ext z; ring
    rw [e]
    unfold freeCov FlatTriviality.unit
    field_simp
  · have g1 := green_area
    rw [ar] at g1
    have e : greenCov 1 1 = ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area := by unfold greenCov; simp
    have q := Real.pi_pos
    unfold sphCov
    rw [← e, g1]
    unfold greenCov
    field_simp
    ring

section phi
variable {l b Z : ℝ} (hl : 0 < l) (hJ : Jc (nphi l (2 * b)) = 1) (P : Prof (GJ (nphi l (2 * b)) 1) Z)
include hl hJ P

/-- The coupling `1` is the critical one. -/
lemma one_of {J : ℝ} (h : Critical (phiSpin l b) J) : J = 1 := by rw [(crit_Jc hl b J).1 h, hJ]; rfl

lemma cov_all {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (f g : Test) : Tendsto (fun n => cov (GJ (nphi l (2 * b)) 1) (L n) f g) atTop (𝓝 (free f g)) :=
  (S4.sg_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ x => (P.two.pos x).le) P.pos hL fun m hm k => P.blk L hL m hm k).2 f g

theorem decay_all : Decay (phiSpin l b) Z := by
  refine ⟨GJ (nphi l (2 * b)) 1, fun x => ?_, P.dec⟩
  have t := two_phi hl b 1 zero_le_one x
  rw [Real.toNNReal_one] at t
  exact t

theorem flat_all' : CritFreeAll (phiSpin l b) := by
  intro J hc L hL μ hμ f
  obtain rfl := one_of hl hJ P hc
  have s : ∀ n, Phi4.IsState l (2 * b) 1 0 1 (μ n) := fun n => by simpa using state_phi hl b one_pos (hμ n)
  refine to_free (cov_all hl hJ P hL f f) ((phi_char hl _ hL (fun _ => one_pos) (fun _ => hJ.ge) s f).congr fun n => ?_)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Complex.exp _ = Complex.exp _
  congr 3
  unfold phT T phSig Sig Flat.pt
  rw [one_div, inv_mul_eq_div]; rfl

theorem unit_all : UnitLimit (phiSpin l b) Z := by
  intro μ hμ
  have s : ∀ n, Phi4.IsState l (2 * b) 1 0 1 (μ n) := fun n => by simpa using state_phi hl b one_pos (hμ n)
  have k := (S4.sg_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ x => (P.two.pos x).le) P.pos tendsto_id fun m hm k => P.blk _ tendsto_id m hm k).1
  rw [← unit_kmu] at k
  refine k.congr fun n => ?_
  have e := phi_sq hl (s n) (zb n) fun _ => 1
  simp only [one_mul] at e
  unfold Sig sg
  rw [id, ← e]; rfl

/-- The sphere, for both forms of the mass. -/
lemma near_all {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {i : ℝ → ℝ × ℝ} (hi : ∀ t, 0 ≤ t → 0 ≤ i t ∧ (i t).1 + (i t).2 = t)
    (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (i t) a x y) : SphereNearAll (phiSpin l b) Z K := by
  intro a a0 ha t t0 ht σ hσ
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l) (mu := 2 * b) (J := 1) (t := 0) (a := 1) hl le_rfl
  have sK : StateK (phiSpin l b) (siteK 1 1 (2 - 0)) μ := (phi_stateK hl fun x y => by have h := siteK_cp 1 0 1 x y; rw [NNReal.coe_one] at h; exact h).2 hμ
  have q := S4.qa_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ => P.two) (fun _ => P.mono) P.pos ha a0 (fun m hm k => P.blk _ (S4.fl_top ha a0) m hm k) 1
  have U : Tendsto (fun n => a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ))) atTop (𝓝 (Z * greenCov 1 1)) := by
    refine q.congr' ?_
    filter_upwards [ha.eventually_le_const one_pos] with n a1
    have k := S4.phi_var hl (2 * b) P.mono (a0 n) a1 hμ (h := 1) (M := 1) fun x => by simp
    have k2 := S4.phi_S hl (2 * b) (a0 n) a1 le_rfl (Flat.ph_state (a n) hμ)
    rw [← Phi4.S_eq (a0 n) a1 le_rfl (Flat.ph_state (a n) hμ), k, S4.sq_unit, NNReal.coe_one, mul_one, one_mul] at k2
    rw [← k2]; rfl
  have g0 : Z * greenCov 1 1 ≠ 0 := (gc_pos hl hJ P).ne'
  obtain ⟨A, B⟩ := S4.phi_off_seq (l := fun _ => l) (mu := fun _ => 2 * b) (fun _ => hl) (t := fun n => i (t n)) ha a0 (fun n => (hi _ (t0 n)).1)
    (by simp only [hJ]; exact fun f g => cov_all hl hJ P (S4.fl_top ha a0) f g) (μ := fun _ => μ) (σ := σ) (fun _ => by rw [hJ]; exact hμ)
    (fun n => by rw [hJ]; exact (phi_stateK hl fun x y => by simpa using hK 1 (t n) (a n) x y (t0 n)).1 (hσ n))
    (by
      have := ht.mul U
      rw [zero_mul] at this
      refine this.congr fun n => ?_
      rw [hJ, NNReal.coe_one, one_mul, (hi _ (t0 n)).2])
  refine ⟨?_, B⟩
  have := A.mul U
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [U.eventually_ne g0] with n hn
  have h := right_ne_zero_of_mul hn
  change _ / (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ))) * _ = _
  field_simp

omit P in
/-- Anti-de Sitter space: the proof of `conf_all`, with the covariances along all sequences. -/
lemma ads_all (P : Prof (GJ (nphi l (2 * b)) 1) Z) {K : ℝ → ℝ → Site → Site → ℝ} (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y) : AdsAll (phiSpin l b) K := by
  intro J hc L hL μ hμ
  have F := flat_all' hl hJ P J hc L hL μ hμ
  have hc' := hc.1
  have G : ∀ f g : Test, Tendsto (fun n => cov (GJ (nphi l (2 * b)) J.toNNReal) (L n) f g) atTop (𝓝 (freeCov f g)) := fun f g => by
    rw [one_of hl hJ P hc, Real.toNNReal_one, ← free_eq]
    exact cov_all hl hJ P hL f g
  refine ⟨fun f hf => ?_, fun f h hf hh => ?_, fun σ hσ f h hf hh f0 h0 ε ε0 => ?_⟩
  · have := F (WW hf)
    rw [(fc_image hf hf).2.1] at this
    refine this.congr fun n => ?_
    simp only [TA_TT hf]; rfl
  · have := F (HH (WW hf) (WW hh))
    rw [HH_cov hf hh, neg_add, add_div, Real.exp_add] at this
    refine (Tendsto.congr' ?_ this).trans (by push_cast; exact le_rfl)
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    simp only [T_HH hf hh (μ n) hn]
  · have a := G (WW hf) (WW hh)
    have b' := G (WW hf) ((WW hh).comp th)
    obtain ⟨-, e1, e2, e3⟩ := fc_image hf hh
    have c := a.sub b'
    rw [e1] at a
    rw [e1, e2, e3, show (covH green1 f h + covH green2 f h) / 2 - (covH green1 f h - covH green2 f h) / 2 = covH green2 f h by ring] at c
    filter_upwards [hL.eventually_gt_atTop 0, a.eventually_lt_const (show covH greenHalf f h < covH greenHalf f h + ε by linarith), c.eventually_const_lt (show covH green2 f h - ε < covH green2 f h by linarith)] with n hn h1 h2
    obtain ⟨k1, k2⟩ := between (good_phi hl b) (good2_phi hl b) hK hc' (hμ n) (hσ n) hn hf hh f0 h0
    exact ⟨h2.le.trans k1, k2.trans h1.le⟩

/-- **All limits along every sequence of scales.** -/
theorem all_scales (z : ZetaLimit (phiSpin l b) Z) : AllScales (phiSpin l b) Z where
  zeta := z
  decay := decay_all hl hJ P
  flat _ a0 ha _ hμ f := flat_Z hl hJ P ha a0 hμ f
  flat' := flat_all' hl hJ P
  unit := unit_all hl hJ P
  sphere _ a0 ha _ hμ h := sphere_Z hl hJ P ha a0 hμ h
  near := ⟨near_all hl hJ P (i := fun t => (0, t)) (fun t ht => ⟨⟨le_rfl, ht⟩, zero_add t⟩) fun J t a x y _ => siteK_cp J t a x y,
    near_all hl hJ P (i := fun t => (t, 0)) (fun _ ht => ⟨⟨ht, le_rfl⟩, add_zero _⟩) fun J _ a x y ht => bondK_cp J ht a x y⟩
  ads := ⟨ads_all hl hJ P flat_phiK, ads_all hl hJ P flat_isingK⟩

end phi

end RealTime.Scale
