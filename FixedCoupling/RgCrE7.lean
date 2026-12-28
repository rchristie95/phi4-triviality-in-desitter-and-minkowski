import FixedCoupling.RgCrE6
import FixedCoupling.RgStH7d
import FixedCoupling.RgStAu
import FixedCoupling.RgBbs8
/-!
# Package C6, part 7: one step as a map between the Banach spaces; the assumptions of the flow theorem
Beyond the scale `N - 1` the maps are zero and the coefficients are `β = cc`, `θ = η = ξ = π = 0`.
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section
variable (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ)
/-- The coefficients of the flow, continued beyond the last scale. -/
noncomputable def crE_c (cc : ℝ) : bbs_Coef where
  β j := if j + 1 < N then (crit_coef Nc L N j σ m2).β else cc
  θ j := if j + 1 < N then (crit_coef Nc L N j σ m2).θ else 0
  η j := if j + 1 < N then (crit_coef Nc L N j σ m2).η else 0
  ξ j := if j + 1 < N then (crit_coef Nc L N j σ m2).ξ else 0
  π j := if j + 1 < N then (crit_coef Nc L N j σ m2).π else 0
  Λ := (L : ℝ) ^ 2
  γ := 1 / 3
theorem crE_c_phi (cc : ℝ) {j : ℕ} (hj : j + 1 < N) (U : ℝ × ℝ × ℝ) :
    bbs_phi (crE_c Nc L N σ m2 cc) j U = flow_tri (crit_coef Nc L N j σ m2) U := by
  simp only [bbs_phi, crE_c, ite_eq_left hj]
  rfl
/-- `K₊` between activities. -/
noncomputable def crE_Psi (j : ℕ) (p : st_Act L N j × ℝ × ℝ × ℝ) : st_Act L N (j + 1) := if j + 1 < N then crE_cut (crE_kp Nc L N σ m2 j p.1 p.2) else 0
/-- `ρ` between activities. -/
noncomputable def crE_Phi (j : ℕ) (p : st_Act L N j × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := if j + 1 < N then crE_rho Nc L N σ m2 j p.1 p.2 else 0
end

section
variable {Nc L N : ℕ} [NeZero L] {σ m2 : ℝ} {q : st_Prm}
/-- `K₊` between the Banach spaces. -/
noncomputable def crE_psi (Nc : ℕ) (σ m2 : ℝ) {j : ℕ} {g gp : ℝ} (h : crE_ok q g) (h' : crE_ok q gp) (p : crE_E N j L h × ℝ × ℝ × ℝ) : crE_E N (j + 1) L h' :=
  Function.invFun (crE_i h') (crE_Psi Nc L N σ m2 j (crE_i h p.1, p.2))
/-- `ρ` on the Banach space. -/
noncomputable def crE_ph (Nc : ℕ) (σ m2 : ℝ) {j : ℕ} {g : ℝ} (h : crE_ok q g) (p : crE_E N j L h × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  crE_Phi Nc L N σ m2 j (crE_i h p.1, p.2)

/-- The larger domain. -/
def crE_Dz (CR Cp : ℝ) {j : ℕ} {g : ℝ} (h : crE_ok q g) : Set (crE_E N j L h × ℝ × ℝ × ℝ) := {p | ‖p.1‖ ≤ 4 * CR * g ^ 3 ∧ crE_Ud Cp g p.2}

theorem crE_Dz_nhds {CR Cp : ℝ} {j : ℕ} {g : ℝ} (hR : 0 < CR) (h : crE_ok q g) {p : crE_E N j L h × ℝ × ℝ × ℝ} (h1 : ‖p.1‖ ≤ 2 * CR * g ^ 3)
    (h2 : |p.2.1 - g| ≤ g / 8) (h3 : |p.2.2.1| ≤ (Cp - 1) * g) (h4 : |p.2.2.2| ≤ (Cp - 1) * g) : ∀ᶠ y in 𝓝 p, y ∈ crE_Dz (N := N) (L := L) CR Cp h := by
  have g0 := h.g0
  have g3 : 0 < CR * g ^ 3 := by positivity
  have e1 : ∀ᶠ y : crE_E N j L h × ℝ × ℝ × ℝ in 𝓝 p, ‖y.1‖ < 4 * CR * g ^ 3 :=
    (continuous_fst.norm.tendsto p).eventually (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ y : crE_E N j L h × ℝ × ℝ × ℝ in 𝓝 p, |y.2.1 - g| < g / 4 :=
    (((continuous_snd.fst).sub continuous_const).abs.tendsto p).eventually (gt_mem_nhds (show |p.2.1 - g| < g / 4 by linarith))
  have e3 : ∀ᶠ y : crE_E N j L h × ℝ × ℝ × ℝ in 𝓝 p, |y.2.2.1| < (Cp - 1 / 2) * g :=
    ((continuous_snd.snd.fst).abs.tendsto p).eventually (gt_mem_nhds (by linarith))
  have e4 : ∀ᶠ y : crE_E N j L h × ℝ × ℝ × ℝ in 𝓝 p, |y.2.2.2| < (Cp - 1 / 2) * g :=
    ((continuous_snd.snd.snd).abs.tendsto p).eventually (gt_mem_nhds (by linarith))
  filter_upwards [e1, e2, e3, e4] with y a b c d
  exact ⟨a.le, b.le, c.le, d.le⟩

theorem crE_Kd_i {CR : ℝ} {j : ℕ} {g : ℝ} (hj : j ≤ N) (h : crE_ok q g) {e : crE_E N j L h} (he : ‖e‖ ≤ 4 * CR * g ^ 3) : crE_Kd q g CR (crE_i h e) :=
  ⟨crE_i_adm e, crE_i_sym hj e, by rw [crE_i_nK]; exact ENNReal.ofReal_le_ofReal he, crE_i_real e⟩

theorem crE_cut_nK {j : ℕ} (a g : ℝ) (K : st_Act L N j) : st_nK q a g (crE_cut K) = st_nK q a g K := stH_nK_congr fun _ hX => crE_cut_eq K hX
theorem crE_cut_sub {j : ℕ} (K K' : st_Act L N j) : crE_cut K - crE_cut K' = crE_cut (K - K') := by
  funext X; rw [Pi.sub_apply]; unfold crE_cut; split_ifs
  · rfl
  · exact sub_zero _

/-- One step on the larger domain. -/
theorem crE_one {Cp CR A M gs : ℝ} (pk : crE_Pk Nc L q Cp CR A M gs) (cd : crE_cd L N σ m2) {j : ℕ} (hj : j + 1 < N) {g gp : ℝ} (h : crE_ok q g)
    (h' : crE_ok q gp) (hgs : g ≤ gs) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g) (hR : 0 < CR) :
    (∀ p ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h, crE_i h' (crE_psi Nc σ m2 h h' p) = crE_Psi Nc L N σ m2 j (crE_i h p.1, p.2)) ∧
    (∀ U, crE_Ud Cp g U → ‖crE_psi (N := N) (L := L) (j := j) Nc σ m2 h h' (0, U)‖ ≤ CR * gp ^ 3) ∧
    (∀ p ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h, ∀ r ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h,
      ‖crE_psi Nc σ m2 h h' p - crE_psi Nc σ m2 h h' r‖ ≤ 1 / 16 * ‖p.1 - r.1‖ + M * g ^ 2 * ‖p.2 - r.2‖) ∧
    (∀ p ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h, ‖crE_ph Nc σ m2 h p‖ ≤ M * g ^ 3) ∧
    ∀ p ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h, ∀ r ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h,
      ‖crE_ph Nc σ m2 h p - crE_ph Nc σ m2 h r‖ ≤ M * ‖p.1 - r.1‖ + M * g ^ 2 * ‖p.2 - r.2‖ := by
  have st := fun (p r : crE_E N j L h × ℝ × ℝ × ℝ) (hp : p ∈ crE_Dz CR Cp h) (hr : r ∈ crE_Dz CR Cp h) =>
    pk.step N j σ m2 cd hj g gp h.g0 hgs h1 h2 _ _ _ _ (crE_Kd_i (by omega) h hp.1) hp.2 (crE_Kd_i (by omega) h hr.1) hr.2
  have M0 := pk.M0
  have a1 : ∀ p ∈ crE_Dz (N := N) (L := L) (j := j) CR Cp h, crE_i h' (crE_psi Nc σ m2 h h' p) = crE_Psi Nc L N σ m2 j (crE_i h p.1, p.2) := fun p hp => by
    obtain ⟨⟨b1, b2, b3, b4⟩, -⟩ := st p p hp hp
    refine Function.invFun_eq ?_
    rw [crE_Psi, ite_eq_left hj]
    exact crE_lift h' b1 b2 b3 b4
  have g3 : 0 ≤ 4 * CR * g ^ 3 := by have := h.g0; positivity
  refine ⟨a1, fun U hU => ?_, fun p hp r hr => ?_, fun p hp => ?_, fun p hp r hr => ?_⟩
  · have hz : ((0 : crE_E N j L h), U) ∈ crE_Dz (N := N) (L := L) CR Cp h := ⟨by rw [norm_zero]; exact g3, hU⟩
    have b := (st _ _ hz hz).2.2.1
    have := h'.g0
    rw [crE_i_norm, a1 _ hz, crE_Psi, ite_eq_left hj, crE_cut_nK]
    simp only [crE_i_zero]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) b
  · have b := (st p r hp hr).2.2.2.1
    rw [crE_i_norm, crE_i_sub, a1 p hp, a1 r hr, crE_Psi, crE_Psi, ite_eq_left hj, ite_eq_left hj, crE_cut_sub, crE_cut_nK]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (b.trans (le_of_eq ?_))
    rw [← crE_i_sub, crE_i_nK, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · have b := (st p p hp hp).2.2.2.2.2.1
    simpa only [crE_ph, crE_Phi, ite_eq_left hj] using b
  · have b := (st p r hp hr).2.2.2.2.2.2
    rw [← crE_i_sub, ← crE_i_norm] at b
    simpa only [crE_ph, crE_Phi, ite_eq_left hj] using b

/-- Beyond the last scale. -/
theorem crE_triv {j : ℕ} (hj : ¬ j + 1 < N) {g gp : ℝ} (h : crE_ok q g) (h' : crE_ok q gp) (p : crE_E N j L h × ℝ × ℝ × ℝ) :
    crE_psi Nc σ m2 h h' p = 0 ∧ crE_Psi Nc L N σ m2 j (crE_i h p.1, p.2) = 0 ∧ crE_ph Nc σ m2 h p = 0 := by
  have e : crE_Psi Nc L N σ m2 j (crE_i h p.1, p.2) = 0 := ite_eq_right hj
  refine ⟨?_, e, ite_eq_right hj⟩
  unfold crE_psi
  rw [e]
  refine crE_i_inj h' ((Function.invFun_eq ⟨0, crE_i_zero h'⟩).trans (crE_i_zero h').symm)
end

/-- Continuity from a local Lipschitz bound. -/
theorem crE_cts {X Y Z P : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] {f : X × Y → Z} {x : X × Y} {a b : ℝ} (Fl : Filter P)
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ a * ‖y.1 - x.1‖ + b * ‖y.2 - x.2‖) : Tendsto (fun t : P × (X × Y) => f t.2) (Fl ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have c : Tendsto (fun y : X × Y => a * ‖y.1 - x.1‖ + b * ‖y.2 - x.2‖) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : X × Y => a * ‖y.1 - x.1‖ + b * ‖y.2 - x.2‖ := by fun_prop
    simpa using this.tendsto x
  exact (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h c)).comp tendsto_snd
end Rg
