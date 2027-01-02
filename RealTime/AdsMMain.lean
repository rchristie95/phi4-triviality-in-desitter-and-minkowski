import RealTime.AdsMCore
import RealTime.AdsMVi
import RealTime.SoftMassMain
/-!
# The mass law on anti-de Sitter space: the proof

`green_ok : GreenOK` and `ads_mass_law : AdsMassLaw`, the statements of `RealTime/AdsMStatement.lean`.  Nothing is assumed.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft RealTime.Heavy DSTriviality

theorem green_ok : GreenOK := by
  refine ⟨fun M2 h => ?_, fun d hd => ?_, fun Δ h => ?_⟩
  · have α1 := al_one (show 0 ≤ M2 + 2 by linarith)
    have e := al_eq (show 0 ≤ M2 + 2 by linarith)
    have d := Del_al M2
    have dd : Del M2 = al (M2 + 2) + 1 := by linarith
    have G := greenA_only (α := al (M2 + 2)) (by linarith)
    refine ⟨by rw [dd]; linarith, by linarith, ?_, ?_⟩
    · unfold greenM; rw [d, dd]; exact G.1
    · unfold greenM; rw [d, dd]; exact G.2
  · unfold greenM
    rw [Del_al, show (-2 + 2 : ℝ) = 0 by norm_num, show al 0 = 1 by unfold al; rw [add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    exact (greenA_zero_one d hd).2
  · refine ⟨by nlinarith, ?_⟩
    unfold Del
    rw [show 9 / 4 + Δ * (Δ - 3) = (Δ - 3 / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring

lemma logScale_top {A : ℝ} (A0 : 0 < A) : Tendsto (logScale A) (𝓝[>] 0) atTop :=
  ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sm_LL).const_mul_atTop A0

set_option maxHeartbeats 1600000 in
/-- **The mass law on anti-de Sitter space at a small fixed bare coupling**, unconditionally. -/
theorem ads_mass_law : AdsMassLaw := by
  refine ⟨green_ok, ?_⟩
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, ls, Kc, Ct6, p1, Cg0, Kc0, H⟩ := V.familyA crE_crit_a crF_c crF_lim crG_asy
  obtain ⟨l2, p2, R⟩ := sm_run main_parts Nc L q Cp CR Cg Ct
  obtain ⟨l₀, l0, C', S⟩ := Scale.no_exceptional_scales
  obtain ⟨g₁, C₁, p3, M⟩ := mass_const
  refine ⟨min (min ls l2) (min (min l₀ 4) g₁), C₁, by positivity, fun g g0 hg => ?_⟩
  simp only [lt_min_iff] at hg
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hg
  obtain ⟨uq, M⟩ := M g g0 h5
  refine ⟨uq, fun b hb => ?_⟩
  obtain ⟨r, Am, r0, rC, A0, AC, FL, AM, -, -, -, -, -⟩ := M b hb
  have g4 : 0 < g / 4 := by positivity
  obtain ⟨r', r0', -, -, A⟩ := (S (g / 4) g4 (by linarith)).2 b hb
  obtain ⟨rf, ρ, rf1, rf2, ρ0, ρ1, H⟩ := H g g0 h1.le (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  have rf0 : 0 < rf := by linarith
  obtain ⟨q₁, K⟩ := P.mass_scale g0 h4.le hb rf0 r0 AM
  obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, zl, HM, HS, HF⟩ := H (max q₁ 12) (by omega)
  -- the constant of the sphere
  have key : r = rf ∧ Tendsto (fun a => F.zs a / F.ra a / logScale Am a) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    obtain ⟨B, BH⟩ := HM Ct le_rfl
    set F₀ : sm_Fam := { F with Ct := Ct } with hF₀
    obtain ⟨S0, M1, h⟩ := R F₀ e1 e2 e3 e4 e5 e6 rfl (by show F.l ≤ l2; rw [el]; exact h2.le) B
    have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F₀.zs a / F₀.ra a := by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F₀.ra a := by linarith
      positivity
    have G : sh_Geo (F₀.T fun a => 2 * F₀.zs a / F₀.ra a) F₀.pw := sm_geo B z (tendsto_const_nhds.congr' (by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F₀.ra a := by linarith
      unfold sm_Fam.tau; field_simp))
    have t := torLim B (Heavy.N.baseN_of B BH Ct6) S0 (h 1 one_pos).1 (fun a => 2 * F₀.zs a / F₀.ra a) (b := b) eν
    have el' : F₀.l = g := el
    have er' : F₀.r = rf := er
    have ep' : F₀.pw = max q₁ 12 := ep
    rw [el', er'] at t
    rw [ep'] at G
    exact K _ (le_max_left _ _) _ G t
  obtain ⟨er2, kz⟩ := key
  subst el
  have hq : 12 ≤ F.pw := by rw [ep]; exact le_max_right _ _
  obtain ⟨Q⟩ : Nonempty Soft.V.Prof := ⟨{ f := fun _ => 0, smooth := contDiff_const, nn := fun _ => le_rfl, le := fun _ => zero_le_one, cpt := HasCompactSupport.zero, Λ := 1, Λ1 := le_rfl }⟩
  obtain ⟨C₂, B, BN⟩ := HS Q
  have ers : F.r = r' := strength_eq B BN (F := { F with Ct := C₂ }) hb eν hq A.near.1
  have Fr : F.r = r := er.trans er2.symm
  rw [← ers] at A
  have Cx : Ctx F b := ⟨hb, eν, hq, HF, g4, by rw [Fr]; exact r0, by rw [Fr]; exact FL⟩
  have Z0 : 0 < Am / 2 := half_pos A0
  have hZ : Tendsto (fun a => scl F a / logScale (Am / 2) a) (𝓝[>] 0) (𝓝 1) := by
    have := kz.const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at this
    refine this.congr fun a => ?_
    unfold scl logScale
    rw [show Am / 2 * Real.log (1 / a) ^ (1 / 3 : ℝ) = Am * Real.log (1 / a) ^ (1 / 3 : ℝ) / 2 by ring, div_div_eq_mul_div]; ring
  have law := law_core Cx HS A hZ (logScale_top Z0)
  have ex : ∀ m : ℝ, 0 ≤ m → ∃ σ, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m)) σ := fun m m0 => ads_ex g4 hb m0
  refine ⟨r, Am, r0, rC, A0, AC, FL, AM, by rw [← Fr]; exact law, time_core Cx HS A hZ (logScale_top Z0), ex, fun M2 h a a0 ha => ?_⟩
  have t : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have Zp := ((logScale_top Z0).comp t).eventually_gt_atTop 0
  have m0 : ∀ n, 0 ≤ (M2 + 2) * max (logScale (Am / 2) (a n)) 0 := fun n => mul_nonneg (by linarith) (le_max_right _ _)
  choose σ hσ using fun n => ex _ (m0 n)
  have em : ∀ᶠ n in atTop, (M2 + 2) * max (logScale (Am / 2) (a n)) 0 = (M2 + 2) * logScale (Am / 2) (a n) := Zp.mono fun n h => by
    have h : 0 < logScale (Am / 2) (a n) := h
    rw [max_eq_left h.le]
  refine ⟨_, σ, m0, em, hσ, ?_⟩
  rw [← Fr]
  refine law.free a _ σ a0 ha m0 hσ M2 h (tendsto_const_nhds.congr' ?_)
  filter_upwards [em, Zp] with n h1 h2
  have h2 : 0 < logScale (Am / 2) (a n) := h2
  rw [h1, mul_div_cancel_right₀ _ h2.ne']

end RealTime.AdsM
