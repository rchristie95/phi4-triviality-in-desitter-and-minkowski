import RealTime.GapCritA
import RealTime.GapRad

/-!
# The momentum-space statements at the critical coupling

`mom_all`: along a subsequence of any sequence `a → 0` the function `a² g(a p)/ζ(a)` converges to `κ(|p|)`, and `κ(r) = ∫ 1/(1 - v + v r²) dν(v)`.
`mom_cr`: under the criterion the limit is `1/|p|²` and no subsequence is needed.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

/-- `a² / (2 (1 - cos a)) → 1`. -/
lemma cos_norm : Tendsto (fun a : ℝ => a ^ 2 / (2 * (1 - Real.cos a))) (𝓝[≠] 0) (𝓝 1) := by
  have s : Tendsto (fun a : ℝ => Real.sinc (a / 2) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun a : ℝ => Real.sinc (a / 2) ^ 2 := (Real.continuous_sinc.comp (by fun_prop)).pow 2
    have := this.tendsto 0
    rw [zero_div, Real.sinc_zero, one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := s.inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  have h2 : a / 2 ≠ 0 := by simpa using ha
  have c := Real.cos_sq (a / 2)
  have d := Real.sin_sq_add_cos_sq (a / 2)
  rw [show 2 * (a / 2) = a by ring] at c
  have e : 2 * (1 - Real.cos a) = 4 * Real.sin (a / 2) ^ 2 := by linarith
  rw [Real.sinc_of_ne_zero h2, e, div_pow, inv_div, div_pow]
  ring

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
  {g : (Fin 4 → ℝ) → ℝ} (gl : ∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ J) p) (𝓝[<] (Jc ρ)) (𝓝 (g p)))
  (hg : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x)
  {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
include hρ hL fin bd gl hg ap a0

omit hρ hL fin bd gl hg in
/-- From `g(a p)/g(a, 0, 0, 0)` to the normalisation with `ζ`. -/
lemma mom_norm {φ : ℕ → ℕ} (mono : Tendsto φ atTop atTop) {p : Fin 4 → ℝ} {c : ℝ} (h : Tendsto (fun n => g (fun l => a (φ n) * p l) / g (ax1 (a (φ n)))) atTop (𝓝 c)) :
    Tendsto (fun n => a (φ n) ^ 2 * g (fun l => a (φ n) * p l) / zc g (a (φ n))) atTop (𝓝 c) := by
  have t : Tendsto (fun n => a (φ n)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨a0.comp mono, Eventually.of_forall fun n => (ap _).ne'⟩
  have := (cos_norm.comp t).mul h
  rw [one_mul] at this
  refine this.congr fun n => ?_
  unfold zc
  simp only [Function.comp]
  rw [div_mul_div_comm]

/-- **Every sequence of scales.** -/
theorem mom_all : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℝ → ℝ, ContinuousOn κ (Set.Ioi 0) ∧ κ 1 = 1 ∧ (∃ ν : Measure X01, IsFiniteMeasure ν ∧ ∀ r : ℝ, 0 < r → κ r = ∫ v, 1 / (1 - (v : ℝ) + v * r ^ 2) ∂ν) ∧
    ∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a (φ n) ^ 2 * g (fun l => a (φ n) * p l) / zc g (a (φ n))) atTop (𝓝 (κ √(∑ i, p i ^ 2))) := by
  obtain ⟨φ, mono, S, K, H, lim⟩ := crit_rot hρ hL fin bd gl hg ap a0
  refine ⟨φ, mono, fun r => K (ax1 r), fun r hr => ?_, H.one, ?_, fun p p0 => ?_⟩
  · have r0 : (0 : ℝ) < r := hr
    have c := H.cont.continuousAt (isOpen_compl_singleton.mem_nhds (ax1_ne r0.ne'))
    have e : Continuous ax1 := continuous_pi fun l => by fin_cases l <;> first | exact continuous_id | exact continuous_const
    exact (ContinuousAt.comp (f := ax1) (x := r) c e.continuousAt).continuousWithinAt
  · obtain ⟨ν, f, h⟩ := sti_rep (H.ax_sti 0 0 0)
    refine ⟨ν, f, fun r r0 => ?_⟩
    have := h (r ^ 2) (by positivity)
    rw [Real.sqrt_sq r0.le] at this
    exact this
  · change Tendsto _ _ (𝓝 (K (ax1 _)))
    rw [← H.radial p0]
    exact mom_norm ap a0 mono.tendsto_atTop (lim p p0)

/-- **The criterion.** -/
theorem mom_cr (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc g (a n * k) / zc g (a n)) atTop (𝓝 1)) {p : Fin 4 → ℝ} (p0 : p ≠ 0) :
    Tendsto (fun n => a n ^ 2 * g (fun l => a n * p l) / zc g (a n)) atTop (𝓝 (1 / ∑ i, p i ^ 2)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, mono, S, K, H, lim⟩ := crit_rot hρ hL fin bd gl hg (fun n => ap (ns n)) (a0.comp hns)
  refine ⟨φ, ?_⟩
  have nt : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp mono.tendsto_atTop
  have pos : 0 < ∑ i, p i ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 p0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by have : p j ≠ 0 := hj; positivity⟩
  set r := √(∑ i, p i ^ 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 pos
  have e : K p = 1 / ∑ i, p i ^ 2 := by
    rw [H.radial p0, ← hr]
    have c := (cr r r0).comp nt
    have l := lim (ax1 r) (ax1_ne r0.ne')
    have ax : ∀ n, (fun l => a (ns (φ n)) * ax1 r l) = ax1 (a (ns (φ n)) * r) := fun n => by ext l; fin_cases l <;> simp [ax1]
    simp only [ax] at l
    -- ratio of the cosines
    have t1 : Tendsto (fun n => a (ns (φ n))) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨a0.comp nt, Eventually.of_forall fun n => (ap _).ne'⟩
    have t2 : Tendsto (fun n => a (ns (φ n)) * r) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using (a0.comp nt).mul_const r, Eventually.of_forall fun n => (mul_pos (ap _) r0).ne'⟩
    have q := ((cos_norm.comp t1).div (cos_norm.comp t2) one_ne_zero).mul_const (r ^ 2)
    rw [div_one, one_mul] at q
    have m := q.mul l
    have lim2 : Tendsto (fun n => zc g (a (ns (φ n)) * r) / zc g (a (ns (φ n)))) atTop (𝓝 (r ^ 2 * K (ax1 r))) := by
      refine m.congr' ?_
      filter_upwards [(H.ev 1 1 one_pos), H.ev r 1 one_pos] with n h1 h2
      have a1 := ap (ns (φ n))
      have pi3 := Real.pi_gt_three
      have c1 := cos_lt_one a1 (by change a (ns (φ n)) * 1 ≤ 1 at h1; linarith)
      have c2 := cos_lt_one (mul_pos a1 r0) (by change a (ns (φ n)) * r ≤ 1 at h2; linarith)
      have g1 := (g_pos hρ hL fin bd gl hg a1 (by change a (ns (φ n)) * 1 ≤ 1 at h1; linarith)).ne'
      unfold zc
      simp only [Pi.div_apply, Function.comp]
      field_simp
    have := tendsto_nhds_unique lim2 c
    rw [hr, Real.sq_sqrt pos.le] at this
    rw [hr]
    field_simp; linarith
  rw [← e]
  exact mom_norm ap a0 nt (lim p p0)

end crit
end RealTime.Gap
