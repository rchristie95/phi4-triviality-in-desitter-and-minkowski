import FixedCoupling.RgStC6b
/-!
# Package 3, part 6c: the summands `J_b(X)`; Spec 3h
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

theorem stC_VX_sum {L N : ℕ} [NeZero L] {ι : Type*} (T : Finset ι) (A : ι → st_Pot L N) (s) : st_VX (∑ X ∈ T, A X) s = ∑ X ∈ T, st_VX (A X) s := by
  classical
  induction T using Finset.induction_on with
  | empty => funext φ; simp [st_VX, st_Vx]
  | insert a T ha ih => rw [sum_insert ha, sum_insert ha, st_VX_add, ih]

theorem stC_T_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) (F : E → ℂ) (φ : E) : norm_T p (-F) φ = norm_T p F φ :=
  norm_T_neg p F φ

open Classical in
theorem st_3h (h1a : Spec1a) (h1g : Spec1g) (h1j : Spec1j) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2f : Spec2f) (h3d : Spec3d) (h4f : Spec4f)
    (h4m : Spec4m) : Spec3h := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => C * C * (stC_N0 * (C * C))) (fun _ _ _ _ _ _ _ _ C hC => by
      have := stC_N0_one
      have h2 : 1 ≤ C * C := one_le_mul_of_one_le_of_one_le hC hC
      exact one_le_mul_of_one_le_of_one_le h2 (one_le_mul_of_one_le_of_one_le this h2)) ?_
    (st_lvl1_and (st_lvl1_and (st_lvl01 h1j) h2b) (st_lvl1_and (st_lvl01 h3d) (stC_KI h1a h1g h1j h2a h2e h2f h4f h4m)))
  rintro E hE C hC ⟨⟨Ca, ca1, ca, ⟨C₃, c3, c3', G3⟩, C₄, c4, c4', G4⟩, Cb, cb1, cb, ⟨C₁, c1, c1', G1⟩, C₂, c2, c2', G2⟩ V hV K hK M hM hKM b
  have hN := stC_N0_one
  have hC0 : 0 ≤ C := by linarith
  have hg := hE.g0
  refine ⟨?_, fun X hX hb => ⟨stF_J_Reg h1a hE V K b X, fun s φ => ?_⟩⟩
  · convert stF_J_sum E.w V K b
  have hD : ∀ X : Finset E.Bk, Small E.G X → E.nv false (st_LocX X (st_KI E.w V K X)) ≤ C * (C * M) := fun X hX => by
    obtain ⟨g1, g⟩ := G2 V hV X hX K hK
    have g2 := (g M hM hKM).1
    refine (G1 false X hX _ g1 (C₂ * M) (by positivity) g2).1.trans ?_
    gcongr <;> linarith
  have key : ∀ A : E.Pot, E.nv false A ≤ stC_N0 * (C * (C * M)) → E.T' s (st_Vb A b) φ ≤
      ENNReal.ofReal (C * C * (stC_N0 * (C * C)) * (if s then E.g⁻¹ else 1) * M * (1 + E.ph s (st_nb 15 b) φ) ^ 4) := fun A hA => by
    refine (((G3 s).2 A φ).2.2.1 b).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ E.ph s (st_nb 15 b) φ := apply_nonneg _ _
    have h1 : 0 ≤ E.nv false A := stC_nv_nonneg _ _
    have h2 : 0 ≤ E.nv s A := stC_nv_nonneg _ _
    have h3 : E.nv s A ≤ C * (if s then E.g⁻¹ else 1) * E.nv false A := by
      cases s
      · simp only [Bool.false_eq_true, ite_false]; nlinarith
      · simp only [ite_true]
        refine (G4 true A).2.2.1.trans ?_
        have : C₄ ≤ C := by linarith
        gcongr
    have h5 : 0 ≤ (if s then E.g⁻¹ else 1) := by split_ifs <;> positivity
    have h6 : C₃ ≤ C := by linarith
    calc _ ≤ C * (C * (if s then E.g⁻¹ else 1) * (stC_N0 * (C * (C * M)))) * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := by
          gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring
  have h1 : C * (C * M) ≤ stC_N0 * (C * (C * M)) := le_mul_of_one_le_left (by positivity) hN
  by_cases h : X = {b}
  · rw [st_J, ite_eq_left h]
    set T := univ.filter (fun X' : Finset E.Bk => Small E.G X' ∧ b ∈ X' ∧ X' ≠ {b})
    have e : ∑ X' ∈ T, st_Vb (st_LocX X' (st_KI E.w V K X')) b = st_Vb (∑ X' ∈ T, st_LocX X' (st_KI E.w V K X')) b := (stC_VX_sum _ _ _).symm
    have e2 := key _ (stC_nv_LocX (h := E.H false) (D := C * (C * M)) (E.H false).2 (by positivity) (fun X => st_KI E.w V K X) hD T fun X hX => (mem_filter.1 hX).2.1)
    rw [e, st_Env.T', stC_T_neg]
    exact e2
  · rw [st_J, ite_eq_right h, ite_eq_left ⟨hX, hb⟩]
    exact key _ ((hD X hX).trans h1)
end Rg
