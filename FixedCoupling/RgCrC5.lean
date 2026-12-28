import FixedCoupling.RgCrDef2
import FixedCoupling.RgCrC4
import DSTriviality.BridgeMass
/-!
# `crit_b → crit_c`

`crC_main`.
-/
open Finset MeasureTheory Filter Topology
namespace Rg
set_option linter.unusedVariables false

/-- The critical site mass. -/
lemma crC_nc {lam : ℝ} (hl : 0 < lam) : ∃ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 ∧ ∀ nu, FlatTriviality.Subcrit (crit_rho lam nu) 1 ↔ nc < nu := by
  obtain ⟨b, h1, -, h3⟩ := FlatTriviality.crit_mass (l := lam / 4) (J := 1) (by positivity) one_pos
  refine ⟨2 * b - 8, ?_, fun nu => ?_⟩
  · unfold crit_rho; rw [show (8 + (2 * b - 8)) / 2 = b by ring]; exact h1
  · unfold crit_rho; rw [h3]; constructor <;> intro h <;> linarith

/-- `L` may be taken above any number that does not depend on the constants. -/
lemma crC_big (L₀ : ℕ) : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => L₀ ≤ L := fun P hP Nc hNc k₀ hk hk1 =>
  ⟨1, one_pos, fun κ hκ hκ' => ⟨L₀, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ⟨1, one_pos, fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc c1 c2 c3 Mc h => hL⟩⟩⟩⟩⟩

/-- **`crit_c` follows from `crit_b`.** -/
theorem crC_main (hb : crit_b) : crit_c := by
  obtain ⟨L₀, core⟩ := crC_core
  refine fl_mono (fl_and hb (crC_big (L₀ + 1))) fun Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ ⟨H, hL⟩ C C0 => ?_
  obtain ⟨C', lb, C0', lb0, H⟩ := H C C0
  obtain ⟨D, D0, core⟩ := core L (by omega)
  refine ⟨D, min lb (min 1 (min (1 / (4 * C')) (1 / (4 * C)))), D0, by positivity, fun lam h0 h1 => ?_⟩
  have a1 := h1.trans (min_le_left _ _)
  have a2 := (h1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have a3 := ((h1.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have a4 := ((h1.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at a3 a4
  obtain ⟨nc, c1, c2⟩ := crC_nc h0
  refine ⟨nc, c1, c2, fun N hN σ m2 s0 s1 m0 m1 gb V K G => ?_⟩
  have h := H lam h0 a1 N hN σ m2 s0 s1 m0 m1 gb V K G 0 fun μ => by simp
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have sy : crit_sy (L ^ N) 0 = 0 := by simp [crit_sy]
  rw [sy, zero_add] at h
  have g0 := G.g0 (by omega) h0 (by linarith)
  have gn := (G.near 0 (N - 1) (by omega)).1
  rw [zero_add] at gn
  have z := (G.z_le 0 (by omega)).1
  have z2 : |(V 0).2.1| ≤ 1 / 2 := z.trans (by nlinarith)
  have e2 : C' * gb (N - 1) ≤ 1 / 2 := by nlinarith
  have h := abs_le.1 (h.trans e2)
  have z3 := abs_le.1 z2
  have p2 : ((L : ℝ) ^ N) ^ 2 = (L : ℝ) ^ (2 * N) := by rw [← pow_mul, mul_comm]
  have P0 : (0 : ℝ) < (L : ℝ) ^ (2 * N) := by positivity
  have mp : 0 < m2 := lt_of_lt_of_le (by positivity) m0
  have b1 : m2 * (L : ℝ) ^ (2 * N) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right m1 P0.le
    rwa [inv_mul_cancel₀ P0.ne'] at this
  have b2 : 1 ≤ m2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * N)) := by
    have := mul_le_mul_of_nonneg_right m0 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (2 * N + 2))
    rw [inv_mul_cancel₀ (by positivity)] at this
    calc (1 : ℝ) ≤ _ := this
      _ = _ := by rw [pow_add]; ring
  set r := 1 + (V 0).2.1 with hr
  set S := crit_S (L ^ N) lam (crit_nu m2 (V 0)) 0 with hS
  have r0 : 0 < r := by linarith [z3.1]
  have e : m2 / r * S * r = m2 * S := by field_simp
  have u1 : r / 2 ≤ m2 * S := by rw [← e]; nlinarith [h.1]
  have u2 : m2 * S ≤ 3 / 2 * r := by rw [← e]; nlinarith [h.2]
  have S0 : 0 < S := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) u1) mp.le
  have k := core lam h0 a2 nc c1 N inferInstance (by omega) (crit_nu m2 (V 0)) (by
    rw [p2, ← hS]
    nlinarith [mul_le_mul_of_nonneg_right b1 S0.le, mul_le_mul_of_nonneg_right u1 P0.le, z3.1]) (by
    rw [p2, ← hS]
    have w : 0 < (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * N) := by positivity
    calc S ≤ m2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * N)) * S := le_mul_of_one_le_left S0.le b2
      _ = m2 * S * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * N)) := by ring
      _ ≤ 4 * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * N)) := mul_le_mul_of_nonneg_right (by linarith [z3.2]) w.le
      _ = _ := by ring)
  rwa [p2] at k

end Rg
