import RealTime.MassInputs
import RealTime.MassStatement
/-!
# Renormalised masses on the sphere at a fixed small bare coupling: the proofs

`bounded_mass_small : BoundedMassSmall`, `mass_law : MassLaw`, `solvable : Solvable`, the statements of `RealTime/MassStatement.lean`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg

theorem solvable : Solvable := fun _ h0 h2 _ hH => smc_reso h0 h2 hH

/-- Case 1 gives the free field. -/
lemma case1_free {l b r M2 : ℝ} (r0 : 0 < r) (M0 : 0 < M2) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (C : bx_Case1 r M2 fun n => bx_latSys (a n) (σ n)) : FreeLimit r M2 a σ := by
  intro F H h sF sH eH e'
  have e : ∀ p : S4, h p = -sphLap F p + M2 * F p := fun p => (eH p).trans (e' p)
  have sF2 : ContDiff ℝ 2 F := sF.of_le ((WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  have f1 : (fun p : S4 => -sphLap F p + M2 * F p) = h := funext fun p => (e p).symm
  have a1 := bx_sobo_eq (M2 := M2) M0.le sF2
  rw [f1] at a1
  simp only [← e] at a1
  have hh : bx_Smooth h := ⟨H, sH, eH⟩
  have cF : Continuous fun p : S4 => F p := sF2.continuous.comp continuous_subtypeVal
  have lF : Continuous fun p : S4 => sphLap F p := DSTriviality.S4.lap_cont sF2
  have p0 : 0 ≤ bx_sobo M2 h := by
    rw [a1]
    have f : ∀ p : S4, F p * h p = F p * -sphLap F p + M2 * F p ^ 2 := fun p => by rw [e]; ring
    simp only [f]
    rw [int_ad (g := fun p : S4 => F p * -sphLap F p) (by fun_prop) (by fun_prop), integral_const_mul]
    exact add_nonneg (lap_pos sF2) (mul_nonneg M0.le (integral_nonneg fun p => sq_nonneg _))
  have := case1_chf (s := fun n => bx_latSys (a n) (σ n)) (fun n => inferInstanceAs (IsProbabilityMeasure (σ n : Measure (Site → ℝ)))) (fun n f => bxS_lat_meas _ _ f) C hh (mul_nonneg r0.le p0)
  rw [a1] at this
  exact this

section
variable {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
include hl hl4 hb r0 g0 I

theorem law_at : ∃ Zs, MassLawAt l b r Zs := by
  obtain ⟨Zs, hZ, H⟩ := case1_tau hl hl4 hb r0 g0 I
  refine ⟨Zs, hZ, fun a t σ τ a0 ha t0 hσ τ1 hτ => case1_free (l := l) (b := b) r0 (by linarith) (H a t σ τ a0 ha t0 hσ τ1 hτ), fun a t σ M2 M0 a0 ha t0 hσ S => tau_case1 hl hb r0 hZ H M0 a0 ha t0 hσ S,
    fun M2 M0 M2' a a0 ha => ?_⟩
  have hl4' : 0 < l / 4 := by positivity
  have z0 := (hZ.atTop.comp (ev_of a0 ha)).eventually_gt_atTop 0
  have s0 : ∀ n, 0 ≤ max 0 ((1 - M2 / 2) * Zs (a n)) := fun n => le_max_left _ _
  have ex : ∀ n, ∃ σ, bx_IsSt l b (a n) (max 0 ((1 - M2 / 2) * Zs (a n))) σ := fun n => by
    obtain ⟨σ', h⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := (0, max 0 ((1 - M2 / 2) * Zs (a n)))) (a := a n) hl4' ⟨le_rfl, s0 n⟩
    exact ⟨σ', (phi_stateK hl4' fun x y => by have := siteK_cp 1 (max 0 ((1 - M2 / 2) * Zs (a n))) (a n) x y; simpa using this).2 h⟩
  choose σ hσ using ex
  have e : ∀ᶠ n in atTop, max 0 ((1 - M2 / 2) * Zs (a n)) = (1 - M2 / 2) * Zs (a n) := by
    filter_upwards [z0] with n hn
    exact max_eq_right (mul_nonneg (by linarith) (le_of_lt hn))
  refine ⟨_, σ, s0, e, hσ, ?_⟩
  have := H a _ σ (1 - M2 / 2) a0 ha s0 hσ (by linarith) (tendsto_const_nhds.congr' (by
    filter_upwards [e, z0] with n h1 h2
    have h2 : 0 < Zs (a n) := h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']))
  rw [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this
  exact case1_free (l := l) (b := b) r0 M0 this
end

/-- **The mass law and the bounded masses**, unconditionally. -/
theorem mass_law : MassLaw := by
  obtain ⟨ls, Cr, l0, H⟩ := all_inputs
  refine ⟨min ls 4, Cr, by positivity, fun g p hg b hb => ?_⟩
  have h1 := hg.le.trans (min_le_left _ _)
  have h4 := hg.le.trans (min_le_right _ _)
  obtain ⟨r, r0, r1, I, T, G, hu, hT⟩ := H g p h1 b hb
  have g0 := sm_cg_pos r0
  obtain ⟨Zs, hZ⟩ := law_at p h4 hb r0 g0 I
  exact ⟨r, Zs, r0, r1, hZ, bma p h4 hb r0 (at_inputs p h4 hb r0 g0 I hT) G hu le_rfl⟩

/-- **Bounded bare masses of either sign at a fixed small coupling**, unconditionally. -/
theorem bounded_mass_small : BoundedMassSmall := by
  obtain ⟨g₀, C, p, H⟩ := mass_law
  refine ⟨g₀, p, fun g g0 hg => ?_⟩
  obtain ⟨b, hb, un⟩ := sh_crit_unique g0
  obtain ⟨r, _, _, _, _, h⟩ := H g g0 hg b hb
  exact ⟨⟨b, hb, un⟩, r, fun b' hb' => by rw [un b' hb']; exact h⟩
end RealTime.Mass
