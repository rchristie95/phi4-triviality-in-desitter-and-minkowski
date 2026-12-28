import FixedCoupling.RgAuC1
/-! # Audit, reader 3: the three kinds of sequences, from `sh_MainClaim` as a hypothesis -/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg
/-- The three kinds of sequences exist, if the Claim holds, and `cg` is unique. -/
theorem auC_all (C : sh_MainClaim) : ∃ ls : ℝ, 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∃ b r cg : ℝ, 0 < r ∧ 0 < cg ∧ Critical (phiSpin (l / 4) b) 1 ∧
    (∀ M2, 0 < M2 → M2 ≤ 2 → ∃ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 ≤ t n) ∧ (∀ n, bx_IsSt l b (a n) (t n) (σ n)) ∧ bx_Case1 r M2 fun n => bx_latSys (a n) (σ n)) ∧
    (∃ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 ≤ t n) ∧ (∀ n, bx_IsSt l b (a n) (t n) (σ n)) ∧ bx_Case2 r a fun n => bx_latSys (a n) (σ n)) ∧
    (∀ κ, ∃ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 ≤ t n) ∧ (∀ n, bx_IsSt l b (a n) (t n) (σ n)) ∧ bx_Case3 r cg κ a fun n => bx_latSys (a n) (σ n)) ∧
    ∀ r' cg', 0 < cg' → sh_MainAt l b r' cg' → cg' = cg := by
  obtain ⟨ls, h0, Cr, H⟩ := C
  refine ⟨ls, h0, fun l l0 hl => ?_⟩
  obtain ⟨⟨b, hb, -⟩, H⟩ := H l l0 hl
  obtain ⟨r, cg, r0, -, g0, h⟩ := H b hb
  have h := h.tobx_MainAt
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => by positivity
  have e1 : ∀ n, e n ≤ 1 := fun n => by rw [he]; exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have eT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨b, r, cg, r0, g0, hb, fun M2 m0 m2 => ?_, auC_case2 r0 g0 h, fun κ => ?_, fun r' cg' g' h' => auC_cg_unique g0 h g' h'.tobx_MainAt⟩
  · obtain ⟨t, σ, t0, hσ, -, -, c⟩ := auC_fires1 r0 h m0 m2 e e0 e1 eT
    exact ⟨e, t, σ, e0, eT, t0, hσ, c⟩
  · obtain ⟨t, σ, t0, hσ, -, -, c⟩ := auC_fires3 g0 h κ e e0 e1 eT
    exact ⟨e, t, σ, e0, eT, t0, hσ, c⟩
end Rg
