import DSTriviality.FreeBd
import DSTriviality.SphSum

/-!
# Package P2, part 2: the free propagator `h` of `ℤ⁴`, `c/|v|² ≤ h(v) ≤ K/|v|²`, and the maximum principle in a cube
-/
open Finset Filter Topology
open DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le)
open DSTriviality.Current (mx)
namespace Rg

/-- `-Δ` on `ℤ⁴`. -/
def sma_lapZ (f : Z4 → ℝ) (v : Z4) : ℝ := ∑ i : Fin 4, (2 * f v - f (v + Pi.single i 1) - f (v - Pi.single i 1))

theorem sma_free : ∃ (h : Z4 → ℝ) (c K : ℝ), 0 < c ∧ 0 < K ∧ (∀ v, sma_lapZ h v = if v = 0 then 1 else 0) ∧ ∀ v, c / (mx v : ℝ) ^ 2 ≤ h v ∧ h v ≤ K / (mx v : ℝ) ^ 2 := by
  obtain ⟨h, ⟨h1, -⟩, h0, as⟩ := FlatTriviality.free_ex
  have p2 := Real.pi_pos
  have m0 : ∀ v : Z4, (0:ℝ) < mx v := fun v => by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_left 1 (nrm v)))
  have ev : ∀ᶠ v in cofinite, 1 / (32 * Real.pi ^ 2) ≤ h v * (mx v : ℝ) ^ 2 ∧ h v * (mx v : ℝ) ^ 2 ≤ 1 / (2 * Real.pi ^ 2) := by
    filter_upwards [as.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)), FlatTriviality.cof (P := fun v => 1 ≤ nrm v) 1 (fun v hv => by exact_mod_cast hv)] with v hv h2
    have e : mx v = nrm v := max_eq_right h2
    have a := FlatTriviality.sq2_low v
    have b : FlatTriviality.sq2 v ≤ 4 * (nrm v : ℝ) ^ 2 := by
      unfold FlatTriviality.sq2
      refine (sum_le_card_nsmul _ _ ((nrm v : ℝ) ^ 2) fun i _ => ?_).trans (by simp)
      have : ((v i).natAbs : ℝ) ≤ nrm v := by exact_mod_cast le_nrm v i
      have h3 : (v i : ℝ) ^ 2 = ((v i).natAbs : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [h3]; gcongr
    rw [e]
    have hp := h0 v
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4 * Real.pi ^ 2 * h v)
      nlinarith [hv.1]
    · rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 4 * Real.pi ^ 2 * h v)
      nlinarith [hv.2]
  have fin : ∀ s : Finset Z4, ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ v ∈ s, c ≤ h v * (mx v : ℝ) ^ 2 ∧ h v * (mx v : ℝ) ^ 2 ≤ K := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
    | insert v s _ ih =>
      obtain ⟨c, K, c0, K0, H⟩ := ih
      have hv : 0 < h v * (mx v : ℝ) ^ 2 := mul_pos (h0 v) (pow_pos (m0 v) 2)
      refine ⟨min c (h v * (mx v : ℝ) ^ 2), max K (h v * (mx v : ℝ) ^ 2), lt_min c0 hv, lt_max_of_lt_left K0, fun w hw => ?_⟩
      rcases mem_insert.1 hw with rfl | hw
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (H w hw).1, (H w hw).2.trans (le_max_left _ _)⟩
  rw [eventually_cofinite] at ev
  obtain ⟨c, K, c0, K0, H⟩ := fin ev.toFinset
  refine ⟨h, min c (1 / (32 * Real.pi ^ 2)), max K (1 / (2 * Real.pi ^ 2)), lt_min c0 (by positivity), lt_max_of_lt_left K0, fun v => ?_, fun v => ?_⟩
  · rw [← h1 v, sma_lapZ, Fin.sum_univ_four, Fin.sum_univ_four]; ring
  · have q := pow_pos (m0 v) 2
    rw [div_le_iff₀ q, le_div_iff₀ q]
    by_cases hv : v ∈ ev.toFinset
    · exact ⟨(min_le_left _ _).trans (H v hv).1, (H v hv).2.trans (le_max_left _ _)⟩
    · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
      exact ⟨(min_le_right _ _).trans hv.1, hv.2.trans (le_max_right _ _)⟩

lemma sma_step_nrm (v : Z4) (i : Fin 4) : nrm (v + Pi.single i 1) ≤ nrm v + 1 ∧ nrm (v - Pi.single i 1) ≤ nrm v + 1 := by
  constructor <;>
  · refine nrm_le.2 fun j => ?_
    have := le_nrm v j
    by_cases h : j = i
    · subst h; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne h]; omega

/-- **Maximum principle in a cube.** -/
theorem sma_max {f : Z4 → ℝ} {n : ℕ} {B : ℝ} (hf : ∀ v, nrm v ≤ n → sma_lapZ f v ≤ 0) (hb : ∀ v, nrm v = n + 1 → f v ≤ B) : ∀ v, nrm v ≤ n → f v ≤ B := by
  intro v hv
  obtain ⟨w, hw, mw⟩ := exists_max_image (zb (n + 1)) f ⟨v, mem_zb.2 (by omega)⟩
  refine (mw v (mem_zb.2 (by omega))).trans ?_
  obtain ⟨x, hx, mx'⟩ := exists_max_image ((zb (n + 1)).filter fun x => f x = f w) (fun x => x 0) ⟨w, by simp [hw]⟩
  rw [mem_filter, mem_zb] at hx
  rw [← hx.2]
  by_cases h : nrm x ≤ n
  · exfalso
    have l := hf x h
    unfold sma_lapZ at l
    have nb : ∀ i, f (x + Pi.single i 1) ≤ f x ∧ f (x - Pi.single i 1) ≤ f x := fun i => by
      rw [hx.2]
      have := sma_step_nrm x i
      exact ⟨mw _ (mem_zb.2 (by omega)), mw _ (mem_zb.2 (by omega))⟩
    rw [Fin.sum_univ_four] at l
    have a0 := nb 0; have a1 := nb 1; have a2 := nb 2; have a3 := nb 3
    have e : f (x + Pi.single 0 1) = f x := by linarith
    have := mx' (x + Pi.single 0 1) (by
      rw [mem_filter, mem_zb, e]
      exact ⟨by have := (sma_step_nrm x 0).1; omega, hx.2⟩)
    simp at this
  · exact hb x (by omega)
end Rg
