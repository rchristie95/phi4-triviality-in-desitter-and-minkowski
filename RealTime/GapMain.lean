import RealTime.GapBridge2
import RealTime.GapBridge4
import RealTime.GapScales
import RealTime.GapLight
import RealTime.GapSite
import RealTime.GapMix
import RealTime.GapCont2
import RealTime.GapConf2
import RealTime.GapSeqD
import RealTime.GapMass3

/-!
# The critical two-point function at all scales, the lowest mode, and the reflection inequality: theorems

Each theorem is a definition of `GapStatement.lean` for Ising spins or for `φ⁴` spins with any `l > 0` and any real `b`.
-/

open MeasureTheory

namespace RealTime.Gap

open FlatTriviality DSTriviality.Flat DSTriviality.Current

theorem ising_transform : Transform isingSpin := transform_of mod_ising
theorem phi_transform {l : ℝ} (hl : 0 < l) (b : ℝ) : Transform (phiSpin l b) := transform_of (mod_phi hl b)

/-- **Proposition rot**, Ising. -/
theorem ising_allScales : AllScales isingSpin := allScales_of mod_ising
/-- **Proposition rot**, `φ⁴`. -/
theorem phi_allScales {l : ℝ} (hl : 0 < l) (b : ℝ) : AllScales (phiSpin l b) := allScales_of (mod_phi hl b)

theorem ising_rotAsym : RotAsym isingSpin := fun _ hJ _ hL _ hμ f O h => rot_char mod_ising hJ hL hμ f O h
theorem phi_rotAsym {l : ℝ} (hl : 0 < l) (b : ℝ) : RotAsym (phiSpin l b) := fun _ hJ _ hL _ hμ f O h => rot_char (mod_phi hl b) hJ hL hμ f O h

theorem ising_rotLaws : RotLaws isingSpin := fun _ hJ _ hL _ hμ _ f O h ν ν' l1 l2 => rot_laws mod_ising hJ hL hμ f O h ν ν' l1 l2
theorem phi_rotLaws {l : ℝ} (hl : 0 < l) (b : ℝ) : RotLaws (phiSpin l b) := fun _ hJ _ hL _ hμ _ f O h ν ν' l1 l2 => rot_laws (mod_phi hl b) hJ hL hμ f O h ν ν' l1 l2

theorem ising_rotLimits : RotLimits isingSpin := fun _ hJ _ hL _ hμ => rot_real mod_ising hJ hL hμ
theorem phi_rotLimits {l : ℝ} (hl : 0 < l) (b : ℝ) : RotLimits (phiSpin l b) := fun _ hJ _ hL _ hμ => rot_real (mod_phi hl b) hJ hL hμ

/-- **Theorem crit (a), (c)**, Ising. -/
theorem ising_critA : CritA isingSpin := critA_of mod_ising
/-- **Theorem crit (a), (c)**, `φ⁴`. -/
theorem phi_critA {l : ℝ} (hl : 0 < l) (b : ℝ) : CritA (phiSpin l b) := critA_of (mod_phi hl b)

/-- **Theorem crit (b)**, Ising. -/
theorem ising_critScales : CritScales isingSpin := critScales_of mod_ising
/-- **Theorem crit (b)**, `φ⁴`. -/
theorem phi_critScales {l : ℝ} (hl : 0 < l) (b : ℝ) : CritScales (phiSpin l b) := critScales_of (mod_phi hl b)

/-- **Comparability of `ζ(a)`, `s` and `S₀`**, with constants that are the same for all models. -/
theorem comparable_all : ∃ c C : ℝ, 0 < c ∧ Comparable isingSpin c C ∧ ∀ l b : ℝ, 0 < l → Comparable (phiSpin l b) c C :=
  ⟨cLo / 64 * (2 / 5) ^ 6, max (4 * cUp * Real.pi ^ 2) (500000000000 * cSl * (4 * cUp * Real.pi ^ 2)), by have := cLo_pos; positivity,
    comparable_of mod_ising (le_max_left _ _) (le_max_right _ _), fun _ b hl => comparable_of (mod_phi hl b) (le_max_left _ _) (le_max_right _ _)⟩

/-- **Theorem dSconf under the criterion**, Ising, mass in the bonds. -/
theorem ising_sphereCrit : SphereCrit isingSpin bondK := sphereCrit_of mod_ising off_ising
/-- **Theorem dSconf under the criterion**, `φ⁴`, mass in the sites. -/
theorem phi_sphereCrit_site {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereCrit (phiSpin l b) siteK := sphereCrit_of (mod_phi hl b) (off_site hl b)
/-- **Theorem dSconf under the criterion**, `φ⁴`, mass in the bonds. -/
theorem phi_sphereCrit_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereCrit (phiSpin l b) bondK := sphereCrit_of (mod_phi hl b) (off_bond hl b)

/-! ### The lowest mode on the sphere -/

/-- **There is at most one lowest mode.** -/
theorem lowUnique : LowUnique := low_unique
/-- **Theorem light** with the lowest mode and all test functions of class `C³`. -/
theorem lightOne : LightOne := light_one

/-! ### The reflection inequality -/

/-- **Theorem refl** on finite sets, `φ⁴`. -/
theorem reflPhi : ReflPhi := refl_phi_all
/-- **Theorem refl** on finite sets, Ising. -/
theorem reflIsing : ReflIsing := refl_ising_all
/-- **Theorem refl** on finite sets, with Ising spins at some sites and `φ⁴` spins at the others. -/
theorem reflMix : ReflMix := refl_mix

theorem ising_reflHalf : ReflHalf isingSpin isingK := refl_half good_ising good2_ising flat_isingK
theorem ising_reflCont : ReflCont isingSpin isingK := refl_cont mod_ising good_ising good2_ising le_ising flat_isingK
theorem ising_reflCrit : ReflCrit isingSpin isingK := refl_crit mod_ising good_ising good2_ising le_ising flat_isingK
/-- **Theorem conf**, Ising. -/
theorem ising_confCrit : ConfCrit isingSpin isingK := conf_crit mod_ising good_ising good2_ising le_ising flat_isingK

section phi
variable {l : ℝ} (hl : 0 < l) (b : ℝ)
include hl

theorem phi_reflHalf : ReflHalf (phiSpin l b) phiK := refl_half (good_phi hl b) (good2_phi hl b) flat_phiK
theorem phi_reflCont : ReflCont (phiSpin l b) phiK := refl_cont (mod_phi hl b) (good_phi hl b) (good2_phi hl b) le_phi flat_phiK
theorem phi_reflCrit : ReflCrit (phiSpin l b) phiK := refl_crit (mod_phi hl b) (good_phi hl b) (good2_phi hl b) le_phi flat_phiK
/-- **Theorem conf**, `φ⁴`. -/
theorem phi_confCrit : ConfCrit (phiSpin l b) phiK := conf_crit (mod_phi hl b) (good_phi hl b) (good2_phi hl b) le_phi flat_phiK

end phi

/-! ### All models together -/

/-- **Bounds for `ζ`**, with constants that are the same for all models. -/
theorem zetaBounds_all : ∃ c C : ℝ, 0 < c ∧ ZetaBounds isingSpin c C ∧ ∀ l b : ℝ, 0 < l → ZetaBounds (phiSpin l b) c C := by
  obtain ⟨c, C, c0, h⟩ := zeta_bounds
  exact ⟨c, C, c0, h mod_ising, fun _ b hl => h (mod_phi hl b)⟩

/-- **Critical `φ⁴` models that change with the spacing.** -/
theorem critLaws : CritLaws := crit_laws

/-! ### The correlation length and the mass gap -/

theorem ising_corrLen : CorrLen isingSpin := corrLen_of mod_ising
theorem phi_corrLen {l : ℝ} (hl : 0 < l) (b : ℝ) : CorrLen (phiSpin l b) := corrLen_of (mod_phi hl b)

theorem ising_gapLimits : GapLimits isingSpin := gapLimits_of mod_ising
theorem phi_gapLimits {l : ℝ} (hl : 0 < l) (b : ℝ) : GapLimits (phiSpin l b) := gapLimits_of (mod_phi hl b)

theorem ising_massiveLimits : MassiveLimits isingSpin := massiveLimits_of mod_ising states_ising
theorem phi_massiveLimits {l : ℝ} (hl : 0 < l) (b : ℝ) : MassiveLimits (phiSpin l b) := massiveLimits_of (mod_phi hl b) (states_phi hl b)

end RealTime.Gap
