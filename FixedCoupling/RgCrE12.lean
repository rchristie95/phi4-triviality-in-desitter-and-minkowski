import FixedCoupling.RgCrE11
import FixedCoupling.RgCrO6
/-!
# Package C6, part 12: the matching `lam = g₀/(1+z₀)²`, and `crit_a`
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- **The critical flow for given constants.** -/
theorem crE_main {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CR A M gs B cc T : ℝ} (hL : 81 ≤ L) (pk : crE_Pk Nc L q Cp CR A M gs) (hR : 0 < CR)
    (l0 : 0 < q.l₀) (k0 : 0 < q.k₀) (κ0 : 0 < q.κ) (ρ0 : 0 < q.ρ) (hB : 0 < B) (hcc : 0 < cc) (hT : 0 ≤ T) (hC : bbs_Z cc 0 T + 2 ≤ Cp) (hC2 : 2 ≤ Cp)
    (hco : ∀ N σ m2, crE_cd L N σ m2 → crE_Co (crE_c Nc L N σ m2 cc) B cc T) :
    ∃ C ls : ℝ, 0 < C ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 →
      m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∃ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K := by
  obtain ⟨H, g1, H0, g10, g1s, ex⟩ := crE_ex hL pk hR l0 k0 κ0 ρ0 hB hcc hT hC
  have M0 := pk.M0
  have A0 : 0 ≤ A := by linarith [pk.A1]
  have r0 := flow_rad_pos A0
  have C0 : 0 < Cp := by linarith
  have c0 : 0 < 1 / cc := by positivity
  refine ⟨64 * A * Cp ^ 2 + H + 4 * B + M + 3 * Cp + 2 * CR + 1 / cc, min (g1 / 4) (min (1 / (8 * Cp)) (flow_rad A / (4 * (M + 1)))), by positivity,
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun lam hl hls N hN σ m2 h1 h2 h3 h4 => ?_⟩
  have cd : crE_cd L N σ m2 := ⟨h1, h2, h3, h4⟩
  simp only [le_min_iff] at hls
  obtain ⟨q1, q2, q3⟩ := hls
  rw [le_div_iff₀ (by positivity)] at q2 q3
  obtain ⟨g, zb, mb, U, F, cU⟩ := ex N σ m2 cd (hco N σ m2 cd) (lam / 4) (4 * lam) (by positivity) (by linarith)
  have xb : ∀ x : Set.Icc (lam / 4) (4 * lam), 0 < x.1 ∧ x.1 ≤ gs ∧ Cp * x.1 ≤ 1 / 2 ∧ M * x.1 ≤ flow_rad A := fun x => by
    have a := x.2.1; have b := x.2.2
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have z0 : ∀ x, |(U x 0).2.1| ≤ 1 / 2 := fun x => by
    have a := (crE_u pk cd hR (F x) (xb x).2.1 H0.le hC 0).1
    rw [(F x).g0] at a
    refine a.trans (le_trans ?_ (xb x).2.2.1)
    exact mul_le_mul_of_nonneg_right (by linarith) (xb x).1.le
  let a : Set.Icc (lam / 4) (4 * lam) := ⟨lam / 4, le_rfl, by linarith⟩
  let b : Set.Icc (lam / 4) (4 * lam) := ⟨4 * lam, by linarith, le_rfl⟩
  have : PreconnectedSpace (Set.Icc (lam / 4) (4 * lam)) := Subtype.preconnectedSpace isPreconnected_Icc
  have cf : Continuous fun x : Set.Icc (lam / 4) (4 * lam) => lam * (1 + (U x 0).2.1) ^ 2 := by
    have := cU 0
    fun_prop
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ (a := a) (b := b) continuous_subtypeVal cf
    (by have := abs_le.1 (z0 a); show lam / 4 ≤ lam * (1 + (U a 0).2.1) ^ 2; nlinarith [sq_nonneg ((U a 0).2.1 + 1 / 2)])
    (by have := abs_le.1 (z0 b); show lam * (1 + (U b 0).2.1) ^ 2 ≤ 4 * lam
        have : (1 + (U b 0).2.1) ^ 2 ≤ 4 := by nlinarith
        nlinarith)
  have p1 : 0 ≤ 32 * A * Cp ^ 2 := by positivity
  exact ⟨g x, _, _, crE_good pk cd hR (F x) (xb x).2.1 H0.le hC hC2 (xb x).2.2.2 (by linarith [(xb x).2.2.1]) hl hx
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩

/-- **`crit_a`**: the critical flow on every torus. -/
theorem crE_crit_a : crit_a := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, S⟩ := crO_own P hP Nc hNc k₀ hk hk1
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, S⟩ := S κ hκ hκ'
  refine ⟨max La (81 + 2 * P), fun L _ hL l₀ hl₀ => ?_⟩
  have L1 : 81 + 2 * P ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Ca, a2, S⟩ := S L ((le_max_left _ _).trans hL) l₀ hl₀
  obtain ⟨B, cc, T, B0, c0, T0, hco⟩ := crE_co12 (Nc := Nc) (L := L) (by omega) (by omega)
  obtain ⟨A, hA, hadm⟩ := crE_adm (Nc := Nc) (L := L) (by omega) (by omega)
  refine ⟨max Ca (max 2 (bbs_Z cc 0 T + 2)), a2.trans (le_max_left _ _), fun Cp hCp => ?_⟩
  obtain ⟨ρa, a3, S⟩ := S Cp ((le_max_left _ _).trans hCp)
  refine ⟨ρa, a3, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ra, a4, S⟩ := S ρ hρ hρ'
  refine ⟨ra, a4, fun CL CR Cc c1 c2 c3 Mc hst => ?_⟩
  have own := S CL CR Cc c1 c2 c3 Mc hst
  have hR : 0 < CR := a4.trans_le c2
  have l1 : (1 : ℝ) ≤ l₀ := by
    refine le_trans (one_le_pow₀ ?_) hl₀
    exact_mod_cast (by omega : 1 ≤ L)
  have l1' : 1 ≤ l₀ := by exact_mod_cast l1
  have C2 : 2 ≤ Cp := ((le_max_left _ _).trans (le_max_right _ _)).trans hCp
  obtain ⟨M, gs, pk⟩ := crE_pack (q := ⟨P, l₀, k₀, κ, ρ⟩) hP hNc (by omega) (by show 80 + 2 * P < L; omega) l1' C2 hR hst own hA hadm
  exact crE_main (by omega) pk hR (lt_of_lt_of_le one_pos l1') hk hκ hρ B0 c0 T0 (((le_max_right _ _).trans (le_max_right _ _)).trans hCp) C2 hco
end Rg
