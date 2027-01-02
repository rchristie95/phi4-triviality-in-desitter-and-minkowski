import RealTime.SoftPl
/-!
# The mass law depends on the scale only up to a factor that tends to `1`

If `Zs'(a) / Zs(a) → 1`, then `AllMassAt`, `MassLawAt` and `LargeMassAt` for `Zs` give the same for `Zs'`.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.Soft.P
open Rg RealTime.Mass RealTime.Heavy

section
variable {g b r : ℝ} {Zs Zs' : ℝ → ℝ} (T : OneThird Zs) (T' : OneThird Zs') (h : Tendsto (fun a => Zs' a / Zs a) (𝓝[>] 0) (𝓝 1))
include T T' h

lemma swap : Tendsto (fun a => Zs a / Zs' a) (𝓝[>] 0) (𝓝 1) := by
  have := h.inv₀ one_ne_zero
  rw [inv_one] at this
  exact this.congr fun a => inv_div _ _

lemma tau_to {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {τ : ℝ} (k : Tendsto (fun n => t n / Zs' (a n)) atTop (𝓝 τ)) : Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) := by
  have := k.mul (h.comp (ev_of a0 ha))
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [scale_pos T a0 ha, scale_pos T' a0 ha] with n h1 h2
  simp only [Function.comp]; field_simp

lemma bot_to {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (k : Tendsto (fun n => t n / Zs' (a n)) atTop atBot) : Tendsto (fun n => t n / Zs (a n)) atTop atBot := by
  refine (k.atBot_mul_pos one_pos (h.comp (ev_of a0 ha))).congr' ?_
  filter_upwards [scale_pos T a0 ha, scale_pos T' a0 ha] with n h1 h2
  simp only [Function.comp]; field_simp

theorem all_to (ex : ∀ a t : ℝ, ∃ σ, StateK (phiSpin (g / 4) b) (siteK 1 a (2 - t)) σ) (A : AllMassAt g b r Zs) : AllMassAt g b r Zs' := by
  have h' := swap T T' h
  have law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    τ < 1 → Tendsto (fun n => t n / Zs' (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ ∧ DsM.ToSphere (2 * (1 - τ)) r a σ :=
    fun a t σ τ a0 ha hσ τ1 k => A.law a t σ τ a0 ha hσ τ1 (tau_to T T' h a0 ha k)
  refine ⟨law, fun a t σ M2 M0 a0 ha hσ k => tau_to T' T h' a0 ha (A.conv a t σ M2 M0 a0 ha hσ k), fun M2 h0 a a0 ha => ?_,
    fun a t σ a0 ha hσ k => A.off a t σ a0 ha hσ (bot_to T T' h a0 ha k), fun a t σ a0 ha hσ k => bot_to T' T h' a0 ha (A.off_conv a t σ a0 ha hσ k)⟩
  choose σ hσ using fun n => ex (a n) ((1 - M2 / 2) * Zs' (a n))
  refine ⟨_, σ, Eventually.of_forall fun n => rfl, hσ, ?_⟩
  have := law a _ σ (1 - M2 / 2) a0 ha hσ (by linarith) (tendsto_const_nhds.congr' (by
    filter_upwards [scale_pos T' a0 ha] with n h2
    rw [mul_div_cancel_right₀ _ h2.ne']))
  rwa [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this

theorem mass_to (ex : ∀ a t : ℝ, ∃ σ, StateK (phiSpin (g / 4) b) (siteK 1 a (2 - t)) σ) (A : MassLawAt g b r Zs) : MassLawAt g b r Zs' := by
  have h' := swap T T' h
  have law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    τ < 1 → Tendsto (fun n => t n / Zs' (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ :=
    fun a t σ τ a0 ha t0 hσ τ1 k => A.law a t σ τ a0 ha t0 hσ τ1 (tau_to T T' h a0 ha k)
  refine ⟨T', law, fun a t σ M2 M0 a0 ha t0 hσ k => ⟨(A.conv a t σ M2 M0 a0 ha t0 hσ k).1, tau_to T' T h' a0 ha (A.conv a t σ M2 M0 a0 ha t0 hσ k).2⟩, fun M2 h0 h2 a a0 ha => ?_⟩
  choose σ hσ using fun n => ex (a n) (max 0 ((1 - M2 / 2) * Zs' (a n)))
  have e : ∀ᶠ n in atTop, max 0 ((1 - M2 / 2) * Zs' (a n)) = (1 - M2 / 2) * Zs' (a n) := (scale_pos T' a0 ha).mono fun n hn => max_eq_right (mul_nonneg (by linarith) hn.le)
  refine ⟨_, σ, fun n => le_max_left _ _, e, hσ, ?_⟩
  have := law a _ σ (1 - M2 / 2) a0 ha (fun n => le_max_left _ _) hσ (by linarith) (tendsto_const_nhds.congr' (by
    filter_upwards [e, scale_pos T' a0 ha] with n h1 h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']))
  rwa [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this

theorem large_to (ex : ∀ a t : ℝ, ∃ σ, StateK (phiSpin (g / 4) b) (siteK 1 a (2 - t)) σ) (A : LargeMassAt g b r Zs) : LargeMassAt g b r Zs' := by
  have h' := swap T T' h
  have law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    -(3 / 2) < τ → Tendsto (fun n => t n / Zs' (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ :=
    fun a t σ τ a0 ha t0 hσ τ1 k => A.law a t σ τ a0 ha t0 hσ τ1 (tau_to T T' h a0 ha k)
  refine ⟨A.gauss, law, fun a t σ M2 M0 M5 a0 ha t0 hσ k => ⟨(A.conv a t σ M2 M0 M5 a0 ha t0 hσ k).1, tau_to T' T h' a0 ha (A.conv a t σ M2 M0 M5 a0 ha t0 hσ k).2⟩, fun M2 h0 h2 a a0 ha => ?_⟩
  choose σ hσ using fun n => ex (a n) (min 0 ((1 - M2 / 2) * Zs' (a n)))
  have e : ∀ᶠ n in atTop, min 0 ((1 - M2 / 2) * Zs' (a n)) = (1 - M2 / 2) * Zs' (a n) := (scale_pos T' a0 ha).mono fun n hn => min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
  refine ⟨_, σ, fun n => min_le_left _ _, e, hσ, ?_⟩
  have := law a _ σ (1 - M2 / 2) a0 ha (fun n => min_le_left _ _) hσ (by linarith) (tendsto_const_nhds.congr' (by
    filter_upwards [e, scale_pos T' a0 ha] with n h1 h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']))
  rwa [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this
end
end RealTime.Soft.P
