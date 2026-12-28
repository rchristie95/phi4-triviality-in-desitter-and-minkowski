import FixedCoupling.RgShDef3

/-!
# The frozen statements fit together: the last step applied to the output of the flow

`sh_FlowLast` follows from `sh_OutThm`, `sh_ProdThm` and `sh_LastThm`. The order of the constants is the point: those of the flow first, then those of the last step.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- `g_J ≤ g_0` along the background. -/
theorem sh_g_le {E : fl_Par} {CR Cb : ℝ} {g : ℕ → ℝ} {V : ℕ → E.Pot} {K : ∀ j, E.Act j} {γ : ℕ → ℂ} (h : fl_Bgd E CR Cb g V K γ) : ∀ j ≤ E.J, g j ≤ g 0
  | 0, _ => le_rfl
  | j + 1, hj => ((h.gr j (by omega)).2).trans (sh_g_le h j (by omega))

/-- The linear flow, hence `p_j`, does not depend on the scale where the flow stops. -/
theorem sh_lin_J {Nc L N J J' : ℕ} [NeZero L] {q : st_Prm} {Cp σ aD a : ℝ} (γ : ℕ → ℂ) (Vb : ℕ → st_Pot L N) (Kb : ∀ j, st_Act L N j) : ∀ j,
    fl_Par.lin ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩ γ Vb Kb j = fl_Par.lin ⟨Nc, L, N, J', inferInstance, q, Cp, σ, aD, a⟩ γ Vb Kb j
  | 0 => rfl
  | j + 1 => by
    unfold fl_Par.lin
    rw [sh_lin_J γ Vb Kb j]
    rfl

/-- **The flow and the last step together**: for every lump and every admissible `J`, `m`. -/
def sh_FlowLast : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 4 ≤ q.P →
  ∃ δ : ℝ, 0 < δ ∧ ∀ Cb Cω B' k M : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' → 0 < k → k < 1 / 2 → 1 ≤ M →
  ∃ (B C C' Cz gs : ℝ) (c' : ℕ), 1 ≤ B ∧ 0 < C ∧ 0 < C' ∧ 0 < Cz ∧ 0 < gs ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E' CR Cb g Vb Kb γ →
    (L : ℝ) ^ (2 * J) ≤ g J * (L : ℝ) ^ (2 * N) →
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) → s * (L : ℝ) ^ (J + m) ≤ 1 →
    g J ^ (-k) ≤ (L : ℝ) ^ (2 * m) → (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g J ^ (-k) →
    let F := E.flow γ (fl_V0 (Vb 0) t) J
    (Cz⁻¹ * (g J / g 0) ^ (1 / 3 : ℝ) ≤ E.p γ Vb Kb J ∧ E.p γ Vb Kb J ≤ Cz * (g J / g 0) ^ (1 / 3 : ℝ)) ∧
    sh_Out E s C B B' δ (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (Vb 0) (Vb J) F.1 (Kb J) F.2 ∧
    sh_LastOut E m s C' c' M (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (fl_V0 (Vb 0) t) F.1 F.2

theorem sh_flow_last (h1 : sh_OutThm) (h3 : sh_ProdThm) (h2 : sh_LastThm) : sh_FlowLast := by
  unfold sh_OutThm sh_OutFrame at h1; unfold sh_LastThm at h2; unfold sh_ProdThm at h3; unfold sh_FlowLast
  refine fl_mono (fl_and (fl_and h1 h3) h2) ?_
  intro Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ H hP
  obtain ⟨⟨⟨δ1, d1, H1⟩, H3⟩, H2⟩ := H
  obtain ⟨δ2, d2, H2⟩ := H2 hP
  refine ⟨min δ1 δ2, lt_min d1 d2, fun Cb Cω B' k M b1 b2 b3 k0 k1 M1 => ?_⟩
  obtain ⟨B, C, c, g1, B1, C0, c0, p1, H1⟩ := H1 _ (lt_min d1 d2) (min_le_left _ _) Cb Cω B' b1 b2 b3
  obtain ⟨C', g2, c', C0', p2, H2⟩ := H2 _ (lt_min d1 d2) (min_le_right _ _) Cb Cω B' B C k M b1 b2 b3 B1 C0 k0 k1 M1
  obtain ⟨Cz, g3, z0, p3, H3⟩ := H3 Cb b1
  refine ⟨B, C, C', Cz, min (min g1 g2) g3, c', B1, C0, C0', z0, lt_min (lt_min p1 p2) p3, ?_⟩
  intro N J m σ aD a hJ1 hN E E' ok a1 a2 g Vb Kb γ hg bg hJ s t ω lu sz sS q1 q2 F
  have O := H1 N J σ aD a (by omega) ok a1 a2 g Vb Kb γ (hg.trans ((min_le_left _ _).trans (min_le_left _ _))) bg hJ s t ω lu sz
  have Q := H3 N σ aD a (by omega) ok a1 a2 g Vb Kb γ (hg.trans (min_le_right _ _)) bg J (by omega)
  have e : fl_Par.p ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ γ Vb Kb J = E.p γ Vb Kb J := by
    unfold fl_Par.p; exact congrArg (fun v : st_Pot L N × st_Act L N J => (2 * v.1 0 two).re) (sh_lin_J γ Vb Kb J)
  rw [e] at Q
  refine ⟨Q, O, H2 N J m σ aD a hJ1 hN ok a1 a2 s (g J) _ _ t ω (Vb 0) (Vb J) _ (Kb J) _ ?_ lu sS q1 q2 O⟩
  exact (sh_g_le bg J (by show J ≤ N - 2; omega)).trans (hg.trans ((min_le_left _ _).trans (min_le_right _ _)))

end Rg
