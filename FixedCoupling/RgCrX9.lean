import FixedCoupling.RgCrX2
import FixedCoupling.RgCrX3
/-!
# The forms used in the last section: `sus_log` and `low_log_off`

`crX_sus_log`: `χ(μ_c + s) ≤ C s⁻¹ (1 + log s⁻¹)` at the critical coupling of any mass; `C` depends on `l`, `μ`.
`crX_low_log_off'`: `crX_low_log_off` with one pair of constants for all couplings `J ≤ J_c`.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Src DSTriviality.GS
open DSTriviality.Spin (Law)
variable {l : ℝ}

/-- **The susceptibility just above the critical mass**, at the critical coupling of any mass. -/
theorem crX_sus_log (hl : 0 < l) (mu : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∑' x, SS (nphi l (mu + s)) (Jc (nphi l mu)) x ≠ ∞ ∧
    Xi (nphi l (mu + s)) (Jc (nphi l mu)) ≤ C * s⁻¹ * (1 + Real.log s⁻¹) := by
  obtain ⟨K, A, K0, A0, F0, FA⟩ := phi_fam hl mu
  set J := Jc (nphi l mu) with hJ
  set b := 433 * K ^ 2 + K with hb
  have b0 : 0 < b := by positivity
  obtain ⟨C, C0, hC⟩ := crX_iter (c := 2 * (1 + 48 * l * b)) (by positivity)
  have su : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∑' x, SS (nphi l (mu + s)) J x ≠ ∞ := fun s hs => F0.sum s hs
  refine ⟨C, C0, fun s hs => ⟨su s hs, ?_⟩⟩
  have main := hC (fun s => Xi (nphi l (mu + s)) J) (fun s _ => ENNReal.toReal_nonneg) ⟨1 + A, fun s hs => ?_⟩ (fun s hs => ?_) s hs
  · rw [abs_of_nonpos (Real.log_nonpos hs.1.le hs.2)] at main
    rw [Real.log_inv, ← div_eq_mul_inv]; exact main
  · have s0 := hs.1
    refine le_of_pow_le_pow_left₀ (n := 49) (by norm_num) (by positivity) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have X0 : 0 ≤ Xi (nphi l (mu + s)) J := ENNReal.toReal_nonneg
    calc Xi (nphi l (mu + s)) J ^ 49 * (s ^ 2) ^ 49 ≤ Xi (nphi l (mu + s)) J ^ 49 * s ^ 50 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s0.le hs.2 (by norm_num)) (by positivity)
      _ ≤ 1 + A := by linarith [FA s hs]
      _ ≤ (1 + A) ^ 49 := le_self_pow₀ (by linarith) (by norm_num)
  · have s0 := hs.1
    have h2 : s / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    obtain ⟨F, hF⟩ := crX_grow hl mu J (s' := s / 2) (s := s) (by linarith) (su _ h2)
    have B := crX_bub (G := fun x => (SS (nphi l (mu + s / 2)) J x).toReal) (fun _ => ENNReal.toReal_nonneg) (F0.up0 _ h2) (F0.up _ h2) (Xi_sum (su _ h2)) F
    have X0 : 0 ≤ Xi (nphi l (mu + s / 2)) J := ENNReal.toReal_nonneg
    have L0 : 0 ≤ Real.log (2 + Xi (nphi l (mu + s / 2)) J) := Real.log_nonneg (by linarith)
    set L := Real.log (2 + Xi (nphi l (mu + s / 2)) J) with hL
    have B' := mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ 48 * l)
    change s * Xi (nphi l (mu + s)) J ≤ 2 * (1 + 48 * l * b) * (1 + L)
    nlinarith

/-- **`low_log'` below the critical coupling**, as long as no set in the box of radius `4 R` has flux below `1/2`. -/
theorem crX_low_log_off' {ρ : Measure ℝ} (hρ : Law ρ) (hD : DCPLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) {C : ℝ} (C0 : 0 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ J : ℝ≥0, (∀ v, v ≠ 0 → J * (SS ρ J v).toReal ≤ C / (nrm v : ℝ) ^ 2) → ∀ R : ℕ, N ≤ R →
      (∀ S W : Finset Z4, (0 : Z4) ∈ S → S ⊆ zb (4 * R) → (∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) → 1 / 2 ≤ Ys ρ J S W) →
      c * (R : ℝ) ^ 2 / (1 + Real.log R) ≤ J * chiB (fun x => (SS ρ J x).toReal) (4 * R) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * (4 + 64 * C))
  exact ⟨1 / 2 / (768 * (4 + 64 * C)), by positivity, N + 1, fun J h R hR hF => crX_low_log_off hρ hD (fin J) C0 h (by norm_num) hN hR hF⟩

end Rg
