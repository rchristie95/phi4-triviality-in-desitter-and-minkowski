import RealTime.GapStatement
import RealTime.GapModel
import RealTime.GapMom
import RealTime.GapCritB
import RealTime.GapSph

/-!
# From the proofs to the statements: momentum space and the criterion
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)

lemma tor4_eq : tor4 = (volume : Measure (Fin 4 → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by
  rw [volume_pi, Measure.restrict_pi_pi]

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ')
include M

lemma Mod.Jpos : (0 : ℝ) < Jc ρ' := by exact_mod_cast Jc_pos M.law M.lieb M.fin M.bdd

lemma Mod.tp {J : ℝ} (hJ : 0 ≤ J) : twoPt ρ J = GJ ρ' J.toNNReal := funext fun x => (M.two J hJ x).limUnder_eq

lemma Mod.tpc : twoPt ρ (Jc ρ' : ℝ) = GJ ρ' (Jc ρ') := by rw [M.tp M.Jpos.le, Real.toNNReal_coe]

lemma Mod.coe_lt : Tendsto Real.toNNReal (𝓝[<] (Jc ρ' : ℝ)) (𝓝[<] (Jc ρ')) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := continuous_real_toNNReal.tendsto (Jc ρ' : ℝ)
    rw [Real.toNNReal_coe] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with J (hJ : J < Jc ρ')
    have := Real.toNNReal_lt_toNNReal_iff M.Jpos |>.2 hJ
    rwa [Real.toNNReal_coe] at this

lemma Mod.ch_eq {g : (Fin 4 → ℝ) → ℝ} (gl : ∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ' J) p) (𝓝[<] (Jc ρ')) (𝓝 (g p))) {p : Fin 4 → ℝ} (hp : p ∈ D0) :
    Tendsto (fun J' => transf (twoPt ρ J') p) (𝓝[<] (Jc ρ' : ℝ)) (𝓝 (g p)) := by
  refine ((gl p hp).comp M.coe_lt).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT M.Jpos] with J hJ
  simp only [Function.comp_apply]
  rw [M.tp hJ.1.le]
  rfl

/-- The function `Ĝ` of the statement has the properties proved in `GapHat.lean`. -/
theorem Mod.hat : (∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ' J) p) (𝓝[<] (Jc ρ')) (𝓝 (critHat ρ (Jc ρ') p))) ∧
    (∀ p ∈ D0, Tendsto (fun J' => transf (twoPt ρ J') p) (𝓝[<] (Jc ρ' : ℝ)) (𝓝 (critHat ρ (Jc ρ') p))) ∧
    ContinuousOn (critHat ρ (Jc ρ')) D0 ∧ Integrable (critHat ρ (Jc ρ')) tor4 ∧
    ∀ x : Z4, ∫ p, critHat ρ (Jc ρ') p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ' (Jc ρ') x := by
  obtain ⟨g, gl, cg, gi, hg⟩ := crit_hat M.law M.lieb M.fin M.bdd
  have e : ∀ p ∈ D0, critHat ρ (Jc ρ') p = g p := fun p hp => (M.ch_eq gl hp).limUnder_eq
  have ae : critHat ρ (Jc ρ') =ᵐ[tor4] g := tor_ae.mono fun p hp => e p hp.1
  refine ⟨fun p hp => by rw [e p hp]; exact gl p hp, fun p hp => by rw [e p hp]; exact M.ch_eq gl hp, cg.congr e, gi.congr ae.symm, fun x => ?_⟩
  rw [← hg x]
  exact integral_congr_ae (ae.mono fun p hp => by simp only [hp])

omit M in
lemma zeta_eq (k : ℝ) : zeta ρ (Jc ρ') k = Jc ρ' * zc (critHat ρ (Jc ρ')) k := by
  unfold zeta zc
  have c := Real.cos_sq (k / 2)
  have d := Real.sin_sq_add_cos_sq (k / 2)
  rw [show 2 * (k / 2) = k by ring] at c
  have e : 4 * Real.sin (k / 2) ^ 2 = 2 * (1 - Real.cos k) := by linarith
  rw [e]
  change _ * (_ * critHat ρ (Jc ρ') (ax1 k)) = _
  ring

lemma Mod.zeta_ratio (k k' : ℝ) : zeta ρ (Jc ρ') k / zeta ρ (Jc ρ') k' = zc (critHat ρ (Jc ρ')) k / zc (critHat ρ (Jc ρ')) k' := by
  rw [zeta_eq, zeta_eq, mul_div_mul_left _ _ M.Jpos.ne']

lemma Mod.slow_iff {a : ℕ → ℝ} : Slow ρ (Jc ρ') a ↔ ∀ k : ℝ, 0 < k → Tendsto (fun n => zc (critHat ρ (Jc ρ')) (a n * k) / zc (critHat ρ (Jc ρ')) (a n)) atTop (𝓝 1) := by
  unfold Slow
  simp only [M.zeta_ratio, mul_comm]

lemma Mod.ex : ∃ J, Critical ρ J := ⟨_, (M.crit _).2 rfl⟩

lemma Mod.zp {k : ℝ} (k0 : 0 < k) (k1 : k < Real.pi) : 0 < zc (critHat ρ (Jc ρ')) k := zc_pos M.law M.lieb M.fin M.bdd M.hat.1 M.hat.2.2.2.2 k0 k1

/-- **The transform.** -/
theorem transform_of : Transform ρ := by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  refine ⟨M.ex, fun J hJ => ?_⟩
  obtain rfl := (M.crit J).1 hJ
  have Jp := M.Jpos
  refine ⟨fun J' h => by rw [M.tp h]; exact M.two J' h, fun J' h h' => ?_, fun p p0 hp => gt p ⟨p0, hp⟩, cg, ?_, fun x => ?_, fun k k0 k1 => ?_,
    ⟨Jc ρ' * (131072 * GJ ρ' (Jc ρ') 0), fun k k0 k1 => ?_⟩, fun k k' k0 h k1 => ?_, fun k k0 k1 => ?_⟩
  · rw [M.tp h]
    exact (fld_J M.law M.lieb M.fin M.bdd ((Real.toNNReal_lt_iff_lt_coe h).2 h')).sum
  · unfold IntegrableOn; rw [← tor4_eq]; exact gi
  · rw [M.tpc, ← tor4_eq]; exact hg x
  · rw [zeta_eq]; exact mul_pos Jp (M.zp k0 k1)
  · rw [zeta_eq]; exact mul_le_mul_of_nonneg_left (zc_bd M.law M.lieb M.fin M.bdd gl k0 k1) Jp.le
  · rw [zeta_eq, zeta_eq]; exact mul_le_mul_of_nonneg_left (zc_mono M.law M.lieb M.fin M.bdd gl k0 h k1) Jp.le
  · rw [zeta_eq, zeta_eq, mul_left_comm]; exact mul_le_mul_of_nonneg_left (zc_two M.law M.lieb M.fin M.bdd gl k0 k1) Jp.le

/-- **All scales.** -/
theorem allScales_of : AllScales ρ := fun J hJ a ap a0 => by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  obtain rfl := (M.crit J).1 hJ
  obtain ⟨φ, mono, κ, c, o, r, l⟩ := mom_all M.law M.lieb M.fin M.bdd gl hg ap a0
  refine ⟨φ, mono, κ, c, o, r, fun p p0 => (l p p0).congr fun n => ?_⟩
  rw [zeta_eq, mul_left_comm, mul_div_mul_left _ _ M.Jpos.ne']

/-- The first three parts of `CritA`. -/
theorem critA_cov {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ (Jc ρ') a) :
    (∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a n ^ 2 * (Jc ρ' * critHat ρ (Jc ρ') fun i => a n * p i) / zeta ρ (Jc ρ') (a n)) atTop (𝓝 (1 / ∑ i, p i ^ 2))) ∧
    (∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => a n * x n j) atTop (𝓝 (u j))) →
      Tendsto (fun n => (zeta ρ (Jc ρ') (a n))⁻¹ * (Jc ρ' * twoPt ρ (Jc ρ') (x n) / a n ^ 2)) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2)))) ∧
    (∀ f g : Test, Tendsto (fun n => (zeta ρ (Jc ρ') (a n))⁻¹ * (a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * g (fun i => a n * y i) * (Jc ρ' * twoPt ρ (Jc ρ') (x - y) / a n ^ 2))) atTop
      (𝓝 (massless f g))) := by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  have cr' := M.slow_iff.1 cr
  have Jp := M.Jpos
  refine ⟨fun p p0 => (mom_cr M.law M.lieb M.fin M.bdd gl hg ap a0 cr' p0).congr fun n => ?_, fun x u u0 hx => (crit_pt M.law M.lieb M.fin M.bdd gl hg ap a0 cr' u0 hx).congr fun n => ?_, fun f f' => ?_⟩
  · rw [zeta_eq, mul_left_comm, mul_div_mul_left _ _ Jp.ne']
  · rw [zeta_eq, M.tpc]
    have gen : ∀ J G a z : ℝ, J ≠ 0 → G / (a ^ 2 * z) = (J * z)⁻¹ * (J * G / a ^ 2) := fun J G a z h => by field_simp
    exact gen _ _ _ _ Jp.ne'
  · have e : massless f f' = ∫ z, f z.1 * f' z.2 ∂kmu := by
      rw [kmu_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have gen : ∀ F p s : ℝ, F * (1 / (4 * p * s)) = (4 * p)⁻¹ * (F * (1 / s)) := fun F p s => by rw [one_div, mul_inv, one_div]; ring
      exact gen _ _ _
    rw [e]
    refine (crit_dist M.law M.lieb M.fin M.bdd gl hg ap a0 cr' f f').congr fun n => ?_
    rw [zeta_eq, M.tpc]
    have gen : ∀ J N a z : ℝ, J ≠ 0 → a ≠ 0 → a ^ 6 * N / z = (J * z)⁻¹ * (a ^ 8 * (J / a ^ 2 * N)) := fun J N a z h h' => by field_simp
    rw [gen _ _ _ _ Jp.ne' (ap n).ne']
    unfold nur
    rw [← tsum_mul_left]
    congr 2
    refine tsum_congr fun x => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    change _ = f (ptr (a n) x) * f' (ptr (a n) y) * _
    ring

end RealTime.Gap
