import FixedCoupling.RgStH8h
import FixedCoupling.RgStE2
/-!
# Package 8, file 8i: the derivative of Map 3 in the activity, as a sum over pairs with one component (`stH_f3_der`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_ext_smul (t : ℂ) (F : E.Act) (W : Finset E.Bk) (φ : E.Fld) : ext E.G (t • F) W φ = t ^ (comps E.G W).card * ext E.G F W φ := by
  simp only [ext, Finset.prod_apply, Pi.smul_apply, smul_eq_mul]
  rw [prod_mul_distrib, prod_const]
theorem stH_m3_smul (V : E.Pot) (t : ℂ) (F : E.Act) (X : Finset E.Bp) (Y W : Finset E.Bk) (φ : E.Fld) :
    E.m3 V (t • F) X Y W φ = t ^ (comps E.G W).card * E.m3 V F X Y W φ := by
  simp only [st_Env.m3, stH_ext_smul]
  have : ∀ ζ : EuclideanSpace ℝ E.Site, (∏ b ∈ Y \ W, E.dI V b φ (WithLp.ofLp ζ)) * (t ^ (comps E.G W).card * ext E.G F W (φ + WithLp.ofLp ζ)) =
      t ^ (comps E.G W).card * ((∏ b ∈ Y \ W, E.dI V b φ (WithLp.ofLp ζ)) * ext E.G F W (φ + WithLp.ofLp ζ)) := fun ζ => by ring
  simp only [this]
  rw [integral_const_mul]; ring
/-- The pairs with one component of `W = Y \ Z`. -/
noncomputable def stH_S (E : st_Env) (X : Finset E.Bp) : Finset (Finset E.Bk × Finset E.Bk) :=
  open Classical in (stG_pr E X).filter fun p => (comps E.G (p.1 \ p.2)).card = 1
theorem stH_f3_der (V : E.Pot) (F : E.Act) (X : Finset E.Bp) {r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℂ, ‖t‖ ≤ r → ∀ (Y W : Finset E.Bk), Y.image st_up = X → W ⊆ Y → ∀ φ : E.Fld,
      Integrable (fun ζ => (∏ b ∈ Y \ W, E.dI V b φ (WithLp.ofLp ζ)) * ext E.G (t • F) W (φ + WithLp.ofLp ζ)) (st_P E.Γ)) :
    (fun φ => deriv (fun t : ℂ => E.f3 V (t • F) X φ) 0) = ∑ p ∈ stH_S E X, E.m3 V F X p.1 (p.1 \ p.2) := by
  classical
  funext φ
  have e : (fun t : ℂ => E.f3 V (t • F) X φ) =ᶠ[𝓝 0] fun t => ∑ p ∈ stG_pr E X, t ^ (comps E.G (p.1 \ p.2)).card * E.m3 V F X p.1 (p.1 \ p.2) φ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr] with t ht
    rw [stG_f3_eq V (t • F) X (h t (by simpa using ht)), Finset.sum_apply]
    exact sum_congr rfl fun p _ => stH_m3_smul _ _ _ _ _ _ _
  rw [e.deriv_eq, Finset.sum_apply, stH_S, sum_filter]
  have d : ∀ n : ℕ, HasDerivAt (fun t : ℂ => t ^ n) (if n = 1 then 1 else 0) 0 := fun n => by
    have := hasDerivAt_pow n (0 : ℂ)
    convert this using 1
    rcases n with _ | _ | n <;> simp
  refine (HasDerivAt.fun_sum fun p _ => (d (comps E.G (p.1 \ p.2)).card).mul_const (E.m3 V F X p.1 (p.1 \ p.2) φ)).deriv.trans ?_
  exact sum_congr rfl fun p _ => by split_ifs <;> simp
theorem stH_S_mem {X : Finset E.Bp} {p : Finset E.Bk × Finset E.Bk} : p ∈ stH_S E X ↔ (p.2 ⊆ p.1 ∧ p.1.image st_up = X) ∧ (comps E.G (p.1 \ p.2)).card = 1 := by
  classical
  simp [stH_S, stG_pr]
/-- One component: connected. -/
theorem stH_comps_one {W : Finset E.Bk} (h : (comps E.G W).card = 1) : Conn E.G W := by
  obtain ⟨S, hS⟩ := card_eq_one.1 h
  have h1 := alg_sup_comps (G := E.G) W
  rw [hS, sup_singleton, id] at h1
  have : S ∈ comps E.G W := by rw [hS]; exact mem_singleton_self _
  rw [← h1]; exact (alg_mem_comps.1 this).2.1
end Rg
