import RealTime.SoftPe
import FixedCoupling.RgFlC17
import FixedCoupling.RgCrL12
/-!
# The product of the multipliers as a derivative of the flow in the mass

`p_i` is the derivative in `τ` of the `φ²` coefficient at the scale `i` of the flow from `V_0 + (τ/2) φ²`, with an error `O(τ)` that is uniform in the torus.
-/
open Finset Filter MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

/-- `p_i`. -/
noncomputable def pW (Nc L N : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) (W : ℕ → ℝ × ℝ × ℝ) (i : ℕ) : ℝ :=
  (crit_par Nc L N i q Cp σ m2).p (gW Nc L N σ m2 W) (fun j => crit_V (W j)) (crL_K Nc L N σ m2 W) i
/-- The flow from `V_0 + (τ/2) φ²`, with the counterterms of the background. -/
noncomputable def fW (Nc L N : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) (W : ℕ → ℝ × ℝ × ℝ) (i : ℕ) (τ : ℝ) (j : ℕ) : st_Pot L N × st_Act L N j :=
  (crit_par Nc L N i q Cp σ m2).flow (gW Nc L N σ m2 W) (fl_V0 (E := crit_par Nc L N i q Cp σ m2) (crit_V (W 0)) fun _ => τ) j

theorem fW_zero (Nc L N : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) (W : ℕ → ℝ × ℝ × ℝ) (i : ℕ) (τ : ℝ) :
    fW Nc L N q Cp σ m2 W i τ 0 = (fun x S => (crit_V (W 0) : st_Pot L N) x S + if S = two then (τ / 2 : ℂ) else 0, 0) := rfl
theorem fW_succ (Nc L N : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) (W : ℕ → ℝ × ℝ × ℝ) (i : ℕ) (τ : ℝ) (j : ℕ) :
    fW Nc L N q Cp σ m2 W i τ (j + 1) =
      (st_oV (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (gW Nc L N σ m2 W j) (fW Nc L N q Cp σ m2 W i τ j).1 (fW Nc L N q Cp σ m2 W i τ j).2,
       st_oK (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (gW Nc L N σ m2 W j) (fW Nc L N q Cp σ m2 W i τ j).1 (fW Nc L N q Cp σ m2 W i τ j).2) := rfl

/-- The derivative and the domain. -/
def Der (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR C gs B : ℝ) : Prop := ∀ (i : ℕ) (γ0 : ℝ), 0 < γ0 → ∃ τ0 C' : ℝ, 0 < τ0 ∧ 0 ≤ C' ∧
  ∀ (N : ℕ) (σ m2 : ℝ) (G : ℕ → ℝ) (W : ℕ → ℝ × ℝ × ℝ), Dt Nc L N i Cp C σ m2 G W → G 0 ≤ gs → γ0 ≤ G i → ∀ τ : ℝ, 0 < τ → τ ≤ τ0 →
    ‖2 * ((fW Nc L N q Cp σ m2 W i τ i).1 0 two - (crit_V (W i) : st_Pot L N) 0 two) - ((pW Nc L N q Cp σ m2 W i * τ : ℝ) : ℂ)‖ ≤ C' * τ ^ 2 ∧
    ∀ j ≤ i, st_DB j (G j) B Cp (fW Nc L N q Cp σ m2 W i τ j).1 ∧ st_Adm (fW Nc L N q Cp σ m2 W i τ j).2 ∧
      st_nK q 1 (G j) (fW Nc L N q Cp σ m2 W i τ j).2 ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * G j ^ 3)

theorem der : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 ≤ C → ∃ gs B : ℝ, 0 < gs ∧ 1 ≤ B ∧ Der Nc L q Cp CR C gs B := by
  refine fl_mono (fl_and flC_FlowThm crL_ctx) ?_
  rintro Nc L _ q Cp CL CR Cc Mc hCp _ hCR _ - ⟨H, A, C1, C2, M, gs1, c, BX, X⟩ C hC
  obtain ⟨B0, C0, gs0, hB0, hC0, hgs0, H⟩ := H (max 1 (max C (4 * CR))) 1 1 (le_max_left _ _) le_rfl le_rfl
  refine ⟨min gs0 gs1, max B0 (C0 / CR), lt_min hgs0 X.g0, hB0.trans (le_max_left _ _), fun i γ0 hγ0 => ?_⟩
  have L1 : (1:ℝ) ≤ L := by have := X.hL; exact_mod_cast (by omega : 1 ≤ L)
  set P := (1 + C0) ^ i with hP
  have P1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have Lp : 1 ≤ (L:ℝ) ^ (2 * i) := one_le_pow₀ L1
  have Li : 1 ≤ (L:ℝ) ^ i := one_le_pow₀ L1
  refine ⟨min 1 (γ0 / (P * (L:ℝ) ^ (2 * i))), C0 * (1 + P * (L:ℝ) ^ (2 * i)) * P, by positivity, by positivity, fun N σ m2 G W D h0 hi τ t0 t1 => ?_⟩
  have g1 : G 0 ≤ gs1 := h0.trans (min_le_right _ _)
  have bg := D.bgd X g1 hC ((le_max_left C (4 * CR)).trans (le_max_right 1 _)) ((le_max_right C (4 * CR)).trans (le_max_right 1 _))
  obtain ⟨F1, F2, F3⟩ := H N i σ 0 m2 (crit_ok D.hJ X.hL X.hLP D.t.s0 D.t.s1 D.t.m0 D.t.m1) G _ _ _ (h0.trans (min_le_left _ _)) bg
  have p0 : (crit_par Nc L N i q Cp σ m2).p (gW Nc L N σ m2 W) (fun j => crit_V (W j)) (crL_K Nc L N σ m2 W) 0 = 1 := by simp [fl_Par.p, fl_Par.lin, fl_Par.v0]
  have up : ∀ j ≤ i, (crit_par Nc L N i q Cp σ m2).p (gW Nc L N σ m2 W) (fun j => crit_V (W j)) (crL_K Nc L N σ m2 W) j ≤ (1 + C0) ^ j := fun j => by
    induction j with
    | zero => intro _; rw [p0]; simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := (abs_le.1 (F1 j (by show j < i; omega))).2
      have c := F2 j (by show j ≤ i; omega)
      have g := D.pos j (by omega)
      have g' : G j ≤ 1 := (D.le0 (by omega)).trans (g1.trans X.g1)
      have e : C0 * G j ≤ C0 := mul_le_of_le_one_right hC0.le g'
      have e2 := mul_le_mul_of_nonneg_right e c.le
      rw [pow_succ]
      have : (crit_par Nc L N i q Cp σ m2).p (gW Nc L N σ m2 W) (fun j => crit_V (W j)) (crL_K Nc L N σ m2 W) j * (1 + C0) ≤ (1 + C0) ^ j * (1 + C0) := by gcongr
      linarith
  have pp : 0 < pW Nc L N q Cp σ m2 W i := F2 i le_rfl
  have pu : pW Nc L N q Cp σ m2 W i ≤ P := up i le_rfl
  have t2 : τ * (P * (L:ℝ) ^ (2 * i)) ≤ γ0 := (le_div_iff₀ (by positivity)).1 (t1.trans (min_le_right _ _))
  have t3 : τ ≤ 1 := t1.trans (min_le_left _ _)
  have sL : τ / (L:ℝ) ^ i * (L:ℝ) ^ i = τ := div_mul_cancel₀ _ (by positivity)
  have R := F3 (τ / (L:ℝ) ^ i) (fun _ => τ) (fun _ => τ) ⟨by positivity, by show τ / (L:ℝ) ^ i * (L:ℝ) ^ i ≤ 1; rw [sL]; exact t3, fun _ => t0, fun _ => (abs_of_pos t0).le,
    fun x y => by rw [sub_self, abs_zero]; positivity, fun x y => by
      rw [one_mul]; exact le_mul_of_one_le_left t0.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))⟩
    (fun x => by
      show pW Nc L N q Cp σ m2 W i * (L:ℝ) ^ (2 * i) * τ ≤ 1 * G i
      have : pW Nc L N q Cp σ m2 W i * (L:ℝ) ^ (2 * i) * τ ≤ P * (L:ℝ) ^ (2 * i) * τ := by gcongr
      linarith)
  constructor
  · refine ((R i le_rfl).mass 0).trans ?_
    show C0 * (τ / (L:ℝ) ^ i * (L:ℝ) ^ i + pW Nc L N q Cp σ m2 W i * (L:ℝ) ^ (2 * i) * τ) * (pW Nc L N q Cp σ m2 W i * τ) ≤ _
    rw [sL]
    calc _ ≤ C0 * (τ + P * (L:ℝ) ^ (2 * i) * τ) * (P * τ) := by gcongr
      _ = _ := by ring
  · intro j hj
    obtain ⟨d, a, k, -⟩ := R j hj
    have g := D.pos j hj
    have hCp0 : 0 ≤ Cp := by linarith
    refine ⟨{ d with ν := fun x => (d.ν x).trans ?_ }, a, k.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · show B0 * Cp * G j / (L:ℝ) ^ (2 * j) ≤ max B0 (C0 / CR) * Cp * G j / (L:ℝ) ^ (2 * j)
      gcongr; exact le_max_left _ _
    · have b : C0 / CR ≤ max B0 (C0 / CR) := le_max_right _ _
      set B := max B0 (C0 / CR)
      have b0 : 1 ≤ 1 + B := by have : 0 ≤ C0 / CR := by positivity
                                linarith
      have b1 : 1 + B ≤ (1 + B) ^ 3 := le_self_pow₀ b0 (by norm_num)
      have : C0 ≤ CR * (1 + B) ^ 3 := by
        rw [div_le_iff₀ hCR] at b; nlinarith
      gcongr
end RealTime.Soft.P
