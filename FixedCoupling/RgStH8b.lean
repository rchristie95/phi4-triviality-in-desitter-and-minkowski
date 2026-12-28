import FixedCoupling.RgStH8
import FixedCoupling.RgStH5
import FixedCoupling.RgStShare2
/-!
# Package 8, file 8b: 8j from 8h and 8i
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
/-- Maps 3 to 6 see `k` on connected sets only. -/
theorem stH_f3_congr (V : E.Pot) {k k' : E.Act} (h : ∀ X, Conn E.G X → k X = k' X) : E.f3 V k = E.f3 V k' := by
  have e : ∀ (I : E.Bk → ℂ) (φ : E.Fld) Y, circ E.G I (fun Z => k Z φ) Y = circ E.G I (fun Z => k' Z φ) Y := fun I φ Y => by
    unfold circ
    exact sum_congr rfl fun W _ => by rw [alg_ext_congr fun Z _ hZ => congrFun (h Z hZ) φ]
  funext X φ
  unfold st_Env.f3 st_M3
  simp only [e]
theorem stH_fp_congr (γ : ℂ) (V : E.Pot) {k k' : E.Act} (h : ∀ X, Conn E.G X → k X = k' X) : E.fp γ V k = E.fp γ V k' := by
  unfold st_Env.fp st_Env.fKt st_Env.f5 st_Env.f4
  rw [stH_f3_congr V h]
/-- A quotient `f(t)/t` of an analytic function that vanishes at `0`. -/
theorem stH_quot {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (h0 : f 0 = 0) {d : ℂ} (hd : HasDerivAt f d 0) :
    AnalyticOnNhd ℂ (fun z => if z = 0 then d else z⁻¹ * f z) (Metric.ball 0 r) := by
  have h1 : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 r) := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).2 hf.differentiableOn
  have e : (fun z => if z = 0 then d else z⁻¹ * f z) = dslope f 0 := by
    funext z
    by_cases hz : z = 0
    · simp [hz, dslope_same, hd.deriv]
    · simp [hz, dslope_of_ne, slope, h0]
  rw [e]; exact h1.analyticOnNhd Metric.isOpen_ball
open Classical in
/-- `K⁽²⁾(V, z k)/z`. -/
noncomputable def stH_Hq (E : st_Env) (V : E.Pot) (k : E.Act) (z : ℂ) : E.Act := if z = 0 then E.Lin V k else z⁻¹ • st_K2 E.w V (z • k)
/-- The bound of `z₁ H(z₂)`. -/
theorem stH_Hq_ok (hE : E.Ok) {C : ℝ} (hC : 0 ≤ C) {V : E.Pot} {k : E.Act} (hj : 1 ≤ E.j) (hk : st_Adm k) (hkn : st_nK E.q 1 E.g k ≤ 1) (hV : st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V)
    (h7 : ∀ (l : ℝ) (K : E.Act), E.In l V K → ({ E with c := C } : st_Env).K2ok l (st_K2 E.w V K))
    (hL : st_Adm (E.Lin V k) ∧ ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (E.Lin V k X))
    {z₁ z₂ : ℂ} (h1 : ‖z₁‖ ≤ E.e * E.g ^ (9 / 4 : ℝ)) (h2 : ‖z₂‖ ≤ E.e * E.g ^ (9 / 4 : ℝ)) :
    ({ E with c := C } : st_Env).K2ok ‖z₁‖ (z₁ • stH_Hq E V k z₂) := by
  have key : st_Adm (stH_Hq E V k z₂) ∧ ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (stH_Hq E V k z₂ X) := by
    unfold stH_Hq
    split_ifs with hz
    · exact hL
    · have hn : 0 < ‖z₂‖ := norm_pos_iff.2 hz
      have hI := h7 ‖z₂‖ (z₂ • k) ⟨hV, stH_adm_smul _ hk, hn.le, h2, (stH_nK_smul hE.ρ0 _ hk).trans ((mul_le_mul_right hkn _).trans (by rw [mul_one, ofReal_norm])), fun h => by omega⟩
      refine ⟨stH_adm_smul _ hI.adm, fun X hX s φ => ?_⟩
      refine (stH_T_cmul (hI.adm.smooth X hX) z₂⁻¹ (hI.bd X hX s φ)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      change ‖z₂⁻¹‖ * (C * E.lam s ‖z₂‖ * st_A E.q (1 - 1 / 2500) X * E.R s 1 X φ) = _
      rw [stH_lam_mul s ‖z₂‖, norm_inv]
      field_simp
  refine ⟨stH_adm_smul _ key.1, norm_nonneg _, h1, fun X hX s φ => ?_, fun h => by change E.j = 0 at h; omega⟩
  refine (stH_T_cmul (key.1.smooth X hX) z₁ (key.2 X hX s φ)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  change _ = C * E.lam s ‖z₁‖ * st_A E.q (1 - 1 / 2500) X * E.R s 1 X φ
  rw [stH_lam_mul s ‖z₁‖]; ring
theorem stH_K2_zero (hE : E.Ok) {C : ℝ} {V : E.Pot} (hV : st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V)
    (h7 : ∀ (l : ℝ) (K : E.Act), E.In l V K → ({ E with c := C } : st_Env).K2ok l (st_K2 E.w V K)) {X} (hX : Conn E.G X) (φ) : st_K2 E.w V (0 : E.Act) X φ = 0 := by
  have h := ((norm_enorm_le_T _ _ _).trans ((h7 0 0 (stH_In0 hE hV)).bd X hX false φ))
  have e : E.lam false 0 = 0 := rfl
  change _ ≤ ENNReal.ofReal (C * E.lam false 0 * _ * _) at h
  rw [e, mul_zero, zero_mul, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero, enorm_eq_zero] at h
  exact h
/-- `K⁽²⁾(V, z k)/z` is analytic. -/
theorem stH_Hq_an (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {V : E.Pot} (hW : ∀ b : E.Bk, st_I E.w V b 0 ≠ 0) {k : E.Act} (hk : st_Adm k)
    {X} (hX : Conn E.G X) (φ) (h0 : st_K2 E.w V (0 : E.Act) X φ = 0) : ∀ z, AnalyticAt ℂ (fun z => stH_Hq E V k z X φ) z := by
  have hI : AnalyticOnNhd ℂ (fun t : ℂ => st_K2 E.w V (t • k) X φ) Set.univ := by
    obtain ⟨fa, fb⟩ := stH_fam_an (E := E) (k := 1) (V := V) (K := 0) (dV := fun _ => 0) (dK := fun _ => k) stH_adm_zero (fun _ => hk) Set.univ
    obtain ⟨-, -, v⟩ := stH_8a h1g h2a h2e E hE isOpen_univ (fun z _ X hX => (stH_adm_add stH_adm_zero (stH_nK_sum hE.ρ0 (a := 1) (g := E.g) univ (K := fun i => z i • k) fun i _ => stH_adm_smul _ hk).1).smooth X hX) fa fb
    have h3 : AnalyticOnNhd ℂ (fun t : ℂ => fun _ : Fin 1 => t) Set.univ := fun t _ => (ContinuousLinearMap.pi (R := ℂ) fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ).analyticAt t
    have := (v X φ).comp h3 fun _ _ => Set.mem_univ _
    simpa [Function.comp_def] using this
  intro z
  have := stH_quot (r := ‖z‖ + 1) (by positivity) (hI.mono (Set.subset_univ _)) (by rw [zero_smul]; exact h0) (st_8d h1g h2a h2e E hE V hW k hk X hX φ) z (by simp)
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  unfold stH_Hq; dsimp only
  split_ifs <;> rfl
