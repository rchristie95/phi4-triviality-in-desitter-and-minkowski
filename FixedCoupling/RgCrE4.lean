import FixedCoupling.RgCrE2
import FixedCoupling.RgCrE3
import FixedCoupling.RgCrS8
import FixedCoupling.RgStRep
import FixedCoupling.RgStH7e
/-!
# Package C6, part 4: one step in the new variables
`U = T_j(V)`, `V` the scaled coordinates. `crE_in`, `crE_out`: from `U` to the physical coordinates and back at the next scale.
`crE_step`: the bounds of one step for pairs in a domain that is larger than that of the flow theorem.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section
variable (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ)
/-- `w̄^(1)_j`. -/
noncomputable def crE_a (j : ℕ) : ℝ := (∑ x, crit_w Nc L N j σ m2 0 x) / (L : ℝ) ^ (2 * j)
/-- `½ w̄^(**)_j`. -/
noncomputable def crE_b (j : ℕ) : ℝ := (∑ x : norm_Site 4 (L ^ N), (((x 0).valMinAbs : ℤ) : ℝ) ^ 2 * crit_w Nc L N j σ m2 0 x) / 2 / (L : ℝ) ^ (4 * j)
theorem crE_a_eq (j : ℕ) : (crit_coef Nc L N j σ m2).a = crE_a Nc L N σ m2 j ∧ (crit_coef Nc L N j σ m2).a' = crE_a Nc L N σ m2 (j + 1) := ⟨rfl, rfl⟩
theorem crE_b_eq (j : ℕ) : (crit_coef Nc L N j σ m2).b = crE_b Nc L N σ m2 j ∧ (crit_coef Nc L N j σ m2).b' = crE_b Nc L N σ m2 (j + 1) := by
  refine ⟨rfl, ?_⟩
  simp only [crit_coef, crE_b]
  rw [← pow_mul]; congr 2; ring
theorem crE_ab0 : crE_a Nc L N σ m2 0 = 0 ∧ crE_b Nc L N σ m2 0 = 0 := by
  have : ∀ x, crit_w Nc L N 0 σ m2 0 x = 0 := fun x => by simp [crit_w, st_wj]
  constructor <;> simp [crE_a, crE_b, this]

/-- The physical coordinates that belong to `U`. -/
noncomputable def crE_in (j : ℕ) (U : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := crE_us L j (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U)
/-- `T_j` of the scaled coordinates. -/
noncomputable def crE_out (j : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := flow_T (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (crE_sc L j v)
/-- `K₊` as a function of `K`, `U`. -/
noncomputable def crE_kp (j : ℕ) (K : st_Act L N j) (U : ℝ × ℝ × ℝ) : st_Act L N (j + 1) :=
  ct_K (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (crE_in Nc L N σ m2 j U)) K
/-- `V₊` in physical coordinates, as a function of `K`, `U`. -/
noncomputable def crE_vp (j : ℕ) (K : st_Act L N j) (U : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ct_crd (ct_V (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (crE_in Nc L N σ m2 j U)) K)
/-- The error `ρ_j`. -/
noncomputable def crE_rho (j : ℕ) (K : st_Act L N j) (U : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  crE_out Nc L N σ m2 (j + 1) (crE_vp Nc L N σ m2 j K U) - flow_tri (crit_coef Nc L N j σ m2) U
end

/-- The bounds on `U` in the larger domain. -/
def crE_Ud (Cp g : ℝ) (U : ℝ × ℝ × ℝ) : Prop := |U.1 - g| ≤ g / 4 ∧ |U.2.1| ≤ (Cp - 1 / 2) * g ∧ |U.2.2| ≤ (Cp - 1 / 2) * g
/-- The conditions on `K` in the larger domain. -/
structure crE_Kd {L N j : ℕ} [NeZero L] (q : st_Prm) (g CR : ℝ) (K : st_Act L N j) : Prop where
  adm : st_Adm K
  sym : ∀ T, st_pres L N j T → st_SymK T K K
  small : st_nK q 1 g K ≤ ENNReal.ofReal (4 * CR * g ^ 3)
  real : ∀ X φ, (K X φ).im = 0
theorem crE_Kd_zero {L N j : ℕ} [NeZero L] (q : st_Prm) (g CR : ℝ) : crE_Kd q g CR (0 : st_Act L N j) :=
  ⟨stH_adm_zero, fun _ _ _ _ _ => rfl, by rw [stH_nK_zero]; exact zero_le, fun _ _ => rfl⟩

/-- `crit_own` for one choice of the constants. -/
def crE_Own (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR M gs : ℝ) : Prop := ∀ (N j : ℕ) (σ m2 : ℝ),
  mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 → ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ g →
  let w := crit_w Nc L N j σ m2; let Γ := crit_G Nc L N j σ m2
  let ad := fun (V : ℝ × ℝ × ℝ) (K : st_Act L N j) => crit_Ad q g Cp (4 * CR) w Γ V K
  let kp := fun (V : ℝ × ℝ × ℝ) (K : st_Act L N j) => ct_K w Γ (crit_V V) K
  let vp := fun (V : ℝ × ℝ × ℝ) (K : st_Act L N j) => ct_V w Γ (crit_V V) K
  let nv := fun V : st_Pot L N => st_nV j (mom_l q.l₀ L j) V
  (∀ V, ad V 0 → st_nK q 1 gp (kp V 0) ≤ ENNReal.ofReal (CR * gp ^ 3)) ∧
  (∀ V K, ad V K → vp V K = crit_V (ct_crd (vp V K))) ∧
  (∀ V K V' K', ad V K → ad V' K' →
    st_nK q 1 gp (kp V K - kp V' K') ≤ ENNReal.ofReal (1 / 16) * st_nK q 1 g (K - K') + ENNReal.ofReal (M * g ^ 2 * nv (crit_V V - crit_V V')) ∧
    nv ((vp V K - vp V 0) - (vp V' K' - vp V' 0)) ≤ M * ((st_nK q 1 g (K - K')).toReal + g ^ 2 * nv (crit_V V - crit_V V')))

/-- From `U` to the physical coordinates. -/
theorem crE_in_bd {A Cp g : ℝ} (hA : 0 ≤ A) (hC : 2 ≤ Cp) (hg : 0 < g) (s1 : Cp * g ≤ flow_rad A / 2) (s2 : 32 * A * Cp ^ 2 * g ≤ 1 / 4)
    {a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) {U : ℝ × ℝ × ℝ} (h : crE_Ud Cp g U) :
    ‖U‖ ≤ Cp * g ∧ ‖flow_Tinv a b U - U‖ ≤ 32 * A * Cp ^ 2 * g ^ 2 ∧ ‖flow_Tinv a b U - U‖ ≤ g / 4 ∧ ‖flow_Tinv a b U‖ ≤ 2 * (Cp * g) := by
  obtain ⟨h1, h2, h3⟩ := h
  have r0 := flow_rad_pos hA
  have n : ‖U‖ ≤ Cp * g := by
    refine crE_le ?_ (h2.trans (by nlinarith)) (h3.trans (by nlinarith))
    have := abs_le.1 h1
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨i1, i2⟩ := crE_inv hA ha hb (n.trans (by linarith))
  have i3 : ‖flow_Tinv a b U - U‖ ≤ 32 * A * Cp ^ 2 * g ^ 2 := i2.trans (by
    calc _ ≤ 32 * A * (Cp * g) ^ 2 := by gcongr
      _ = _ := by ring)
  exact ⟨n, i3, i3.trans (by nlinarith), i1.trans (by linarith)⟩

section
variable {Nc L N j : ℕ} [NeZero L] {q : st_Prm} {A Cp CR g σ m2 : ℝ}

/-- The pair is an admissible background. `j = N - 1` is allowed. -/
theorem crE_Ad_of (hA : 0 ≤ A) (hC : 2 ≤ Cp) (hg : 0 < g) (s1 : Cp * g ≤ flow_rad A / 2) (s2 : 32 * A * Cp ^ 2 * g ≤ 1 / 4)
    (ha : |crE_a Nc L N σ m2 j| ≤ A) (hb : |crE_b Nc L N σ m2 j| ≤ A) {U : ℝ × ℝ × ℝ} (h : crE_Ud Cp g U) {K : st_Act L N j} (hK : crE_Kd q g CR K)
    (w Γ : st_Cov L N) : crit_Ad q g Cp (4 * CR) w Γ (crE_in Nc L N σ m2 j U) K := by
  obtain ⟨-, -, i, -⟩ := crE_in_bd hA hC hg s1 s2 ha hb h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨d1, d2, d3⟩ := crE_co (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U - U)
  simp only [Prod.fst_sub, Prod.snd_sub] at d1 d2 d3
  set V := flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U with hV
  have t1 := abs_le.1 (d1.trans i)
  have t1' := abs_le.1 h1
  have t2 : |V.2.1| ≤ Cp * g := by
    have := abs_add_le (V.2.1 - U.2.1) U.2.1
    rw [sub_add_cancel] at this
    have := d2.trans i
    nlinarith
  have t3 : |V.2.2| ≤ Cp * g := by
    have := abs_add_le (V.2.2 - U.2.2) U.2.2
    rw [sub_add_cancel] at this
    have := d3.trans i
    nlinarith
  refine crE_Ad (v := crE_in Nc L N σ m2 j U) hg.le (by linarith) ?_ ?_ t2 ?_ hK.adm hK.sym hK.small hK.real w Γ
  · show g / 4 ≤ V.1; linarith
  · show V.1 ≤ 4 * g; linarith
  · show |V.2.2 / (L : ℝ) ^ (2 * j)| ≤ _
    rw [abs_div, abs_of_pos (crE_Lp (L := L) _)]
    have := crE_Lp (L := L) (2 * j)
    gcongr

/-- The output is again an activity of the class. -/
theorem crE_kp_ok {CL Cc gs1 CB gp : ℝ} {Mc : ℕ → ℕ → ℝ} (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (hR : 0 ≤ CR)
    (hstep : ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
      ∀ g gp : ℝ, 0 < g → g ≤ gs1 → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
      st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
      ∀ (V : st_Pot L N) (K : st_Act L N j), st_DB j g 1 Cp V → st_Adm K → st_nK q 1 g K ≤ ENNReal.ofReal (CR * (1 + 1) ^ 3 * g ^ 3) →
      st_Concl q g gp 1 Cp CL CR CB Mc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K ∧
      st_Comp q g gp 1 Cc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ V K ∧
      fl_QuadV q g CB (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K)
    (hg : 0 < g) (hg1 : g ≤ gs1) (hgp : g / 2 ≤ gp) (hgp' : gp ≤ g) {v : ℝ × ℝ × ℝ} {K : st_Act L N j}
    (h : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v K) :
    let K' := ct_K (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V v) K
    st_Adm K' ∧ (∀ X φ, (K' X φ).im = 0) ∧ (∀ T, st_pres L N (j + 1) T → st_SymK T K' K') ∧ st_nK q 1 gp K' ≠ ⊤ := by
  have b := (h.mono hg.le (by linarith : 4 * CR ≤ 8 * CR)).1
  have c := (hstep N j σ 0 m2 _ hsc g gp hg hg1 hgp (by linarith) _ _ _ b _ _ b.dom b.adm
    (b.small.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))).1
  refine ⟨c.adm, ?_, fun T hT => ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top c.bdK⟩
  · exact (st_real (st_real_gam b.dom.real h.2 _ _) b.dom.real h.2).2.2
  · have hd := st_pres_down hsc.hj hT
    exact (c.sym T hd hT _ _ (b.symV T hd) (b.symK T hd) b.adm).2.2
end
end Rg
