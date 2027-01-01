import RealTime.DsMThFock

/-!
# KMS states are passive

A function in the strip `0 ≤ Im z ≤ β` that is bounded by its value `1` at `0` and has the derivative `iE` there along the real line has `E ≥ 0` (`angular`).  The function `⟨WΩ, Γ(s) WΩ⟩` of a KMS state is of
this kind for unitary `W`, which gives the second law `thermal_passive`.

This general file has the same content as `RealTime/KmsPass.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.DsM.Th

lemma im_le_norm_add {z : ℂ} (hz : 0 ≤ z.im) {δ : ℝ} (hδ : 0 < δ) : ‖z‖ ≤ ‖z + I * δ‖ ∧ δ ≤ ‖z + I * δ‖ := by
  have e : ‖z + I * δ‖ ^ 2 = z.re ^ 2 + (z.im + δ) ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have e' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  constructor
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [e, e']; nlinarith
  · refine (pow_le_pow_iff_left₀ hδ.le (norm_nonneg _) two_ne_zero).1 ?_
    rw [e]; nlinarith [sq_nonneg z.re]

/-- A holomorphic function in the strip that is small to first order on the real line near `0` is so on the imaginary axis. -/
lemma barrier {β : ℝ} (hβ : 0 < β) {R : ℂ → ℂ} (cR : ContinuousOn R (strip β)) (dR : DifferentiableOn ℂ R (strip' β)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (bR : ∀ z ∈ strip β, ‖R z‖ ≤ A + B * ‖z‖) {ε r : ℝ} (hε : 0 < ε) (r0 : 0 < r) (hr : ∀ s : ℝ, |s| < r → ‖R s‖ ≤ ε * |s|) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 < t → t ≤ κ → t ≤ β → ‖R (I * t)‖ ≤ 4 * ε * t := by
  obtain ⟨ρ, ρ0, ρr, ρβ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ρ ≤ β := ⟨min r β, lt_min r0 hβ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ A / ρ + B ≤ M := ⟨_, by positivity, le_rfl⟩
  obtain ⟨κ, κ0, κM⟩ : ∃ κ : ℝ, 0 < κ ∧ M * (κ / ρ) ≤ ε := by
    refine ⟨ε * ρ / (M + 1), by positivity, ?_⟩
    rw [show M * (ε * ρ / (M + 1) / ρ) = ε * (M / (M + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨κ, κ0, fun t t0 tκ tβ => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun z => R z / (z + I * t) * (I * κ / (z + I * κ)) := ⟨_, rfl⟩
  have nG : ∀ z ∈ strip β, ‖G z‖ = ‖R z‖ / ‖z + I * t‖ * (κ / ‖z + I * κ‖) := fun z _ => by
    rw [hG]; simp only
    rw [norm_mul, norm_div, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg κ0.le]
  have n1 : ∀ {δ : ℝ}, 0 < δ → ∀ z ∈ strip β, z + I * δ ≠ 0 := fun hδ z hz => norm_pos_iff.1 (hδ.trans_le (im_le_norm_add hz.1 hδ).2)
  have b1 : ∀ z ∈ strip β, κ / ‖z + I * κ‖ ≤ 1 := fun z hz => (div_le_one (κ0.trans_le (im_le_norm_add hz.1 κ0).2)).2 (im_le_norm_add hz.1 κ0).2
  have le1 : ∀ z ∈ strip β, ‖G z‖ ≤ ‖R z‖ / ‖z + I * t‖ := fun z hz => by rw [nG z hz]; exact mul_le_of_le_one_right (by positivity) (b1 z hz)
  have gen : ∀ z ∈ strip β, ∀ x, 0 < x → x ≤ ‖z + I * t‖ → ‖z‖ ≤ ‖z + I * t‖ → ‖R z‖ / ‖z + I * t‖ ≤ A / x + B := fun z hz x x0 h1 h2 => by
    have p0 : 0 < ‖z + I * t‖ := x0.trans_le h1
    rw [div_le_iff₀ p0, add_mul]
    refine (bR z hz).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left h2 hB))
    rw [div_mul_eq_mul_div, le_div_iff₀ x0]; exact mul_le_mul_of_nonneg_left h1 hA
  -- away from the origin
  have far : ∀ z ∈ strip β, ρ ≤ ‖z‖ → ‖G z‖ ≤ ε := fun z hz h => by
    obtain ⟨a1, a2⟩ := im_le_norm_add hz.1 t0
    obtain ⟨a3, a4⟩ := im_le_norm_add hz.1 κ0
    rw [nG z hz]
    exact (mul_le_mul ((gen z hz ρ ρ0 (h.trans a1) a1).trans hM) (div_le_div_of_nonneg_left κ0.le ρ0 (h.trans a3)) (by positivity) M0).trans κM
  have it : I * (t : ℂ) ∈ strip β := ⟨by simpa using t0.le, by simpa using tβ⟩
  have key : ‖G (I * t)‖ ≤ ε := by
    refine strip_max (C := A / t + B) hβ ?_ ?_ (fun z hz => ?_) (fun s => ?_) (fun s => ?_) it
    · have l : ∀ δ : ℝ, ContinuousOn (fun z : ℂ => z + I * δ) (strip β) := fun δ => by fun_prop
      have a := cR.div (l t) (n1 t0)
      have b := (continuousOn_const (c := I * (κ : ℂ))).div (l κ) (n1 κ0)
      rw [hG]; exact a.mul b
    · have l : ∀ δ : ℝ, DifferentiableOn ℂ (fun z : ℂ => z + I * δ) (strip' β) := fun δ => by fun_prop
      have a := dR.div (l t) fun z hz => n1 t0 z (strip'_sub β hz)
      have b := (differentiableOn_const (I * (κ : ℂ))).div (l κ) fun z hz => n1 κ0 z (strip'_sub β hz)
      rw [hG]; exact a.mul b
    · obtain ⟨a1, a2⟩ := im_le_norm_add hz.1 t0
      exact (le1 z hz).trans (gen z hz t t0 a2 a1)
    · have hs : (s : ℂ) ∈ strip β := ⟨by simp, by simpa using hβ.le⟩
      by_cases h : |s| < r
      · obtain ⟨a1, a2⟩ := im_le_norm_add hs.1 t0
        rw [norm_real, Real.norm_eq_abs] at a1
        refine (le1 s hs).trans ?_
        rw [div_le_iff₀ (t0.trans_le a2)]
        exact (hr s h).trans (mul_le_mul_of_nonneg_left a1 hε.le)
      · exact far s hs (by rw [norm_real, Real.norm_eq_abs]; exact ρr.trans (not_lt.1 h))
    · refine far _ ⟨by simpa using hβ.le, by simp⟩ (ρβ.trans ?_)
      have := abs_im_le_norm ((s : ℂ) + I * β)
      simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add, abs_of_pos hβ] at this
      exact this
  have e1 : ‖I * (t : ℂ) + I * t‖ = 2 * t := by rw [← two_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg t0.le]; simp
  have e2 : ‖I * (t : ℂ) + I * κ‖ = t + κ := by rw [← mul_add, norm_mul, norm_I, one_mul, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [nG _ it, e1, e2, div_mul_div_comm, div_le_iff₀ (by positivity)] at key
  refine le_of_mul_le_mul_right (key.trans ?_) κ0
  have : ε * (2 * t) * (t + κ) ≤ ε * (2 * t) * (2 * κ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- The derivative along the boundary is also the one along the imaginary axis. -/
theorem angular_deriv {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C)
    (h0 : f 0 = 1) {E : ℝ} (hd : HasDerivAt (fun s : ℝ => f s) (I * E) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 < t → t ≤ κ → t ≤ β → ‖f (I * t) - 1 + E * t‖ ≤ 4 * ε * t := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hβ.le⟩)
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| < r → ‖f s - 1 - I * E * s‖ ≤ ε * |s| := by
    have := (hasDerivAt_iff_isLittleO.1 hd).def hε
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨r, r0, fun s hs => ?_⟩
    have := hr (y := s) (by simpa using hs)
    simp only [ofReal_zero, h0, sub_zero, Real.norm_eq_abs, real_smul] at this
    convert this using 3; ring
  obtain ⟨κ, κ0, h⟩ := barrier hβ (R := fun z => f z - 1 - I * E * z) ((c.sub continuousOn_const).sub (by fun_prop)) ((d.sub (differentiableOn_const _)).sub (by fun_prop))
    (A := C + 1) (B := |E|) (by positivity) (abs_nonneg _) (fun z hz => by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hC z hz) (by simp))) ?_)
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]) hε r0 hr
  refine ⟨κ, κ0, fun t t0 h1 h2 => ?_⟩
  have := h t t0 h1 h2
  rwa [show f (I * t) - 1 - I * E * (I * t) = f (I * t) - 1 + E * t by linear_combination (-(E : ℂ) * t) * I_sq] at this

/-- The energy is not negative. -/
theorem angular {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) (hC : ∀ z ∈ strip β, ‖f z‖ ≤ 1)
    (h0 : f 0 = 1) {E : ℝ} (hd : HasDerivAt (fun s : ℝ => f s) (I * E) 0) : 0 ≤ E := by
  by_contra n
  have n := not_le.1 n
  obtain ⟨κ, κ0, h⟩ := angular_deriv hβ c d hC h0 hd (ε := -E / 8) (by linarith)
  set t := min κ β with ht
  have t0 : 0 < t := lt_min κ0 hβ
  have a := h t t0 (min_le_left _ _) (min_le_right _ _)
  have b := hC (I * t) ⟨by simpa using t0.le, by simp [ht]⟩
  have e : ((1 - E * t : ℝ) : ℂ) = f (I * t) - (f (I * t) - 1 + E * t) := by push_cast; ring
  have k : 1 - E * t ≤ 1 + 4 * (-E / 8) * t := by
    calc 1 - E * t ≤ ‖((1 - E * t : ℝ) : ℂ)‖ := by rw [norm_real]; exact le_abs_self _
      _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (add_le_add b a)
  nlinarith [mul_neg_of_neg_of_pos n t0]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The second law** for a KMS state. -/
theorem thermal_passive {β : ℝ} (hβ : 0 < β) {𝔄 : Set (H →L[ℂ] H)} (st : ∀ A ∈ 𝔄, star A ∈ 𝔄) {Γ : ℝ → H →L[ℂ] H} (hΓ : UGroup Γ) {Ω : H} (n : ‖Ω‖ = 1) (inv : ∀ s, Γ s Ω = Ω)
    (h : ThermalState β 𝔄 Γ Ω) : Passive 𝔄 Γ Ω := by
  intro W hW uW E hd
  obtain ⟨f, c, d, ⟨C, hC⟩, b⟩ := h _ (st W hW) W hW
  have adj : ∀ x : H, inner ℂ Ω (star W x) = inner ℂ (W Ω) x := fun x => by rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have b0 : ∀ s : ℝ, f s = inner ℂ (W Ω) (Γ s (W Ω)) := fun s => by rw [(b s).1]; simp only; rw [inv, adj]
  have nW : ∀ x, ‖W x‖ = ‖x‖ := fun x => ContinuousLinearMap.norm_map_of_mem_unitary uW x
  have nW' : ∀ x, ‖(star W) x‖ = ‖x‖ := fun x => ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem uW) x
  refine angular hβ c d (fun z hz => strip_max hβ c d hC (fun s => ?_) (fun s => ?_) hz) ?_ (hd.congr_of_eventuallyEq (Eventually.of_forall b0))
  · rw [b0]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hΓ.norm, nW, n, one_mul]
  · rw [(b s).2]; simp only
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hΓ.norm, nW, hΓ.norm, nW', n, one_mul]
  · have := b0 0
    rw [ofReal_zero, hΓ.zero] at this
    rw [this]
    change inner ℂ (W Ω) (W Ω) = 1
    rw [inner_self_eq_norm_sq_to_K, nW, n]; simp

/-- The von Neumann algebra of a set with adjoints contains its adjoints. -/
lemma vN_star {S : Set (H →L[ℂ] H)} (h : ∀ a ∈ S, star a ∈ S) : ∀ A ∈ vN S, star A ∈ vN S := fun _ hA =>
  Set.star_mem_centralizer' (fun _ hb => Set.star_mem_centralizer' h hb) hA

end RealTime.DsM.Th
