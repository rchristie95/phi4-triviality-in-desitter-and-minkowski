import RealTime.DsMThDefs
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The KMS boundary condition for pairs of functions

`IsKMS β F G`: the function `F` on the real line is the lower boundary value, and `G` the upper one, of one bounded continuous function on the strip `0 ≤ Im z ≤ β` that is
holomorphic inside.  The file has the algebra of such pairs (sums, multiples, exponentials, uniform limits), uniqueness, and the criterion `isKMS_of_vectors`.

This general file has the same content as `RealTime/KmsBasic.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.DsM.Th

variable {β : ℝ} {F G F' G' : ℝ → ℂ}

lemma strip'_open (β : ℝ) : IsOpen (strip' β) := (isOpen_Ioo (a := (0 : ℝ)) (b := β)).preimage continuous_im

lemma strip'_sub (β : ℝ) : strip' β ⊆ strip β := fun _ h => ⟨h.1.le, h.2.le⟩

lemma strip_closed (β : ℝ) : IsClosed (strip β) := (isClosed_Icc (a := (0 : ℝ)) (b := β)).preimage continuous_im

lemma strip'_conv (β : ℝ) : Convex ℝ (strip' β) := (convex_Ioo (0 : ℝ) β).linear_preimage imLm

lemma strip'_closure (h : 0 < β) : closure (strip' β) = strip β := by
  have e : strip' β = im ⁻¹' Ioo 0 β := rfl
  rw [e, closure_preimage_im, closure_Ioo h.ne]; rfl

lemma IsKMS.add (h : IsKMS β F G) (h' : IsKMS β F' G') : IsKMS β (fun s => F s + F' s) (fun s => G s + G' s) := by
  obtain ⟨f, c, d, ⟨C, hC⟩, b⟩ := h
  obtain ⟨f', c', d', ⟨C', hC'⟩, b'⟩ := h'
  exact ⟨fun z => f z + f' z, c.add c', d.add d', ⟨C + C', fun z hz => (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))⟩,
    fun s => ⟨by simp only [(b s).1, (b' s).1], by simp only [(b s).2, (b' s).2]⟩⟩

lemma IsKMS.const_mul (a : ℂ) (h : IsKMS β F G) : IsKMS β (fun s => a * F s) (fun s => a * G s) := by
  obtain ⟨f, c, d, ⟨C, hC⟩, b⟩ := h
  exact ⟨fun z => a * f z, c.const_mul a, d.const_mul a, ⟨‖a‖ * C, fun z hz => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)⟩,
    fun s => ⟨by simp only [(b s).1], by simp only [(b s).2]⟩⟩

lemma isKMS_zero : IsKMS β (fun _ => 0) (fun _ => 0) := ⟨fun _ => 0, continuousOn_const, differentiableOn_const _, ⟨0, by simp⟩, by simp⟩

lemma IsKMS.exp (h : IsKMS β F G) : IsKMS β (fun s => Complex.exp (F s)) (fun s => Complex.exp (G s)) := by
  obtain ⟨f, c, d, ⟨C, hC⟩, b⟩ := h
  refine ⟨fun z => Complex.exp (f z), c.cexp, d.cexp, ⟨Real.exp C, fun z hz => ?_⟩, fun s => ⟨by simp only [(b s).1], by simp only [(b s).2]⟩⟩
  rw [norm_exp]
  exact Real.exp_le_exp.2 ((re_le_norm _).trans (hC z hz))

lemma IsKMS.congr (h : IsKMS β F G) (e : ∀ s, F s = F' s) (e' : ∀ s, G s = G' s) : IsKMS β F' G' := by rwa [← funext e, ← funext e']

/-- **The maximum principle on the strip**: a bounded function is bounded by its boundary values. -/
theorem strip_max (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C) {M : ℝ}
    (h0 : ∀ s : ℝ, ‖f s‖ ≤ M) (h1 : ∀ s : ℝ, ‖f (s + I * β)‖ ≤ M) {z : ℂ} (hz : z ∈ strip β) : ‖f z‖ ≤ M := by
  refine PhragmenLindelof.horizontal_strip (a := 0) (b := β) ⟨d, ?_⟩ ?_ (fun w hw => ?_) (fun w hw => ?_) hz.1 hz.2
  · rw [show im ⁻¹' Ioo 0 β = strip' β from rfl, strip'_closure hβ]; exact c
  · refine ⟨0, by rw [sub_zero]; positivity, 0, Asymptotics.IsBigO.of_bound C ?_⟩
    refine (eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_))
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hC w (strip'_sub β hw)
  · have : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
    rw [this]; exact h0 _
  · have : w = (w.re : ℂ) + I * β := by apply Complex.ext <;> simp [hw]
    rw [this]; exact h1 _

/-- **Uniqueness**: the lower boundary value determines the function in the strip up to the upper one; both together determine it. -/
theorem strip_unique (hβ : 0 < β) {f g : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) (b : ∃ C : ℝ, ∀ z ∈ strip β, ‖f z‖ ≤ C)
    (c' : ContinuousOn g (strip β)) (d' : DifferentiableOn ℂ g (strip' β)) (b' : ∃ C : ℝ, ∀ z ∈ strip β, ‖g z‖ ≤ C)
    (h0 : ∀ s : ℝ, f s = g s) (h1 : ∀ s : ℝ, f (s + I * β) = g (s + I * β)) {z : ℂ} (hz : z ∈ strip β) : f z = g z := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨C', hC'⟩ := b'
  have := strip_max (M := 0) hβ (c.sub c') (d.sub d') (C := C + C') (fun z hz => (norm_sub_le _ _).trans (add_le_add (hC z hz) (hC' z hz)))
    (fun s => by simp [h0 s]) (fun s => by simp [h1 s]) hz
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **Uniform limits** of KMS pairs are KMS pairs. -/
theorem isKMS_lim (hβ : 0 < β) (h : ∀ ε : ℝ, 0 < ε → ∃ F' G' : ℝ → ℂ, IsKMS β F' G' ∧ (∀ s, ‖F s - F' s‖ ≤ ε) ∧ ∀ s, ‖G s - G' s‖ ≤ ε) : IsKMS β F G := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose Fn Gn k hF hG using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (pos n)
  choose f c d b e using k
  have mx : ∀ m n, ∀ z ∈ strip β, ‖f m z - f n z‖ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := fun m n z hz => by
    obtain ⟨C, hC⟩ := b m
    obtain ⟨C', hC'⟩ := b n
    refine strip_max hβ ((c m).sub (c n)) ((d m).sub (d n)) (C := C + C') (fun z hz => (norm_sub_le _ _).trans (add_le_add (hC z hz) (hC' z hz))) (fun s => ?_) (fun s => ?_) hz
    · rw [Pi.sub_apply, (e m s).1, (e n s).1]
      calc ‖Fn m s - Fn n s‖ = ‖(F s - Fn n s) - (F s - Fn m s)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hF m s, hF n s])
    · rw [Pi.sub_apply, (e m s).2, (e n s).2]
      calc ‖Gn m s - Gn n s‖ = ‖(G s - Gn n s) - (G s - Gn m s)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hG m s, hG n s])
  have t0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have uc : UniformCauchySeqOn f atTop (strip β) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε ε0 => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t0.eventually (gt_mem_nhds (half_pos ε0)))
    exact ⟨N, fun m hm n hn z hz => by rw [dist_eq_norm]; linarith [mx m n z hz, hN m hm, hN n hn]⟩
  have pt : ∀ z, ∃ l, z ∈ strip β → Tendsto (fun n => f n z) atTop (𝓝 l) := fun z => by
    by_cases hz : z ∈ strip β
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (uc.cauchySeq hz)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun k => (hz k).elim⟩
  choose L hL using pt
  have u : TendstoUniformlyOn f L atTop (strip β) := uc.tendstoUniformlyOn_of_tendsto fun z hz => hL z hz
  have cL : ContinuousOn L (strip β) := u.continuousOn (Frequently.of_forall fun n => c n)
  have bd : ∀ z ∈ strip β, ‖f 0 z - L z‖ ≤ 1 := fun z hz => by
    have a : Tendsto (fun n => ‖f 0 z - f n z‖) atTop (𝓝 ‖f 0 z - L z‖) := (tendsto_const_nhds.sub (hL z hz)).norm
    have b : Tendsto (fun n : ℕ => 1 / (((0 : ℕ) : ℝ) + 1) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / (((0 : ℕ) : ℝ) + 1) + 0)) := tendsto_const_nhds.add t0
    have := le_of_tendsto_of_tendsto' a b fun n => mx 0 n z hz
    simpa using this
  refine ⟨L, cL, ?_, ?_, fun s => ⟨?_, ?_⟩⟩
  · exact (u.mono (strip'_sub β)).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall d) (strip'_open β)
  · obtain ⟨C, hC⟩ := b 0
    refine ⟨C + 1, fun z hz => ?_⟩
    calc ‖L z‖ = ‖f 0 z - (f 0 z - L z)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hC z hz) (bd z hz))
  · refine tendsto_nhds_unique (hL s ⟨by simp, by simpa using hβ.le⟩) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t0
    rw [(e n s).1, norm_sub_rev]; exact hF n s
  · refine tendsto_nhds_unique (hL (s + I * β) ⟨by simpa using hβ.le, by simp⟩) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t0
    rw [(e n s).2, norm_sub_rev]; exact hG n s

end RealTime.DsM.Th
