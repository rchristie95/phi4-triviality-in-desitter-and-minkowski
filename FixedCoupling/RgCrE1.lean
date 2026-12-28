import FixedCoupling.RgStAu
import FixedCoupling.RgInf4
import FixedCoupling.RgStRep
import FixedCoupling.RgStF6d
/-!
# Package C6, part 1: the Banach spaces of real symmetric activities on one torus
`crE_E`: activities on connected polymers, smooth, even, dependent on `X^□`, real, invariant under the symmetries that preserve the blocks, with
finite norm `st_nK q 1 g`. `crE_i` is the embedding into all activities (zero on polymers that are not connected).
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The constants of the norm are positive. -/
structure crE_ok (q : st_Prm) (g : ℝ) : Prop where
  l0 : 0 < q.l₀
  k0 : 0 < q.k₀
  κ0 : 0 < q.κ
  ρ0 : 0 < q.ρ
  g0 : 0 < g

section
variable {L N j : ℕ} [NeZero L] {q : st_Prm} {g : ℝ}

theorem crE_actX_conn (hj : j ≤ N) {T : sY_Sym 4} (hT : st_pres L N j T) {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) :
    Conn (st_G L N j) (st_actX T X) := by
  obtain ⟨τ, hτ⟩ := stF_tau_exists hj hT
  rw [stF_tau_X hj hτ]
  exact (st_Conn_image (G := st_G L N j) (G' := st_G L N j) τ (stF_tau_adj hj hτ) X).2 hX

variable (L N j) in
/-- Connected polymers. -/
abbrev crE_P := {X : Finset (st_Blk L N j) // Conn (st_G L N j) X}

theorem crE_l0 (h : crE_ok q g) : mom_l q.l₀ L j ≠ 0 := by
  have hL : (0 : ℝ≥0) < L := by exact_mod_cast NeZero.pos L
  have := h.l0
  unfold mom_l; positivity
theorem crE_h0 (h : crE_ok q g) : st_h q.k₀ L j g ≠ 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have := h.k0; have := h.g0
  unfold st_h
  exact (Real.toNNReal_pos.2 (by positivity)).ne'
theorem crE_g0 (h : crE_ok q g) : g.toNNReal ≠ 0 := (Real.toNNReal_pos.2 h.g0).ne'

variable (N j) in
/-- The data of the norm. -/
noncomputable def crE_D (h : crE_ok q g) : norm_Dat (crE_P L N j) Bool fun _ => norm_Site 4 (L ^ N) → ℝ :=
  norm_latDat (fun X : crE_P L N j => X.1) st_bl (st_nb 16) st_cht (crE_l0 (j := j) (L := L) h) (crE_h0 (j := j) (L := L) h) ((L ^ j : ℕ) : ℝ≥0) q.P h.κ0
    (a := fun X => st_A q 1 X.1) (fun X => stAu_A_pos q h.ρ0 1 X.1) (crE_g0 h)

theorem crE_NN (h : crE_ok q g) (K : st_Act L N j) : norm_NN (crE_D N j h) (fun X => K X.1) = st_nK q 1 g K := by
  unfold norm_NN
  rw [Fintype.sum_bool, add_comm]
  have e1 : norm_N (crE_D N j h) false (fun X => K X.1) = st_nl q 1 K := by
    unfold norm_N st_nl
    rw [iSup_subtype]
    rfl
  have e2 : norm_N (crE_D N j h) true (fun X => K X.1) = st_nh q 1 g K := by
    unfold norm_N st_nh
    rw [iSup_subtype]
    rfl
  rw [e1, e2, st_nK]
  have c1 : (crE_D (L := L) N j h).c false = 1 := rfl
  have c2 : (crE_D (L := L) N j h).c true = g.toNNReal ^ (9 / 4 : ℝ) := rfl
  rw [c1, c2, ENNReal.coe_one, one_mul]
  congr 2
  rw [ENNReal.ofReal, Real.toNNReal_rpow_of_nonneg h.g0.le]

variable (N j) in
/-- The closed subspace of the text. -/
def crE_S (h : crE_ok q g) : Submodule ℝ (norm_Space ℂ (crE_D (L := L) N j h)) where
  carrier := {K | (∀ X, norm_Dep (K.1 X) (st_sq X.1)) ∧ (∀ X φ, K.1 X (-φ) = K.1 X φ) ∧ (∀ X φ, (K.1 X φ).im = 0) ∧
    ∀ T, st_pres L N j T → ∀ X Y : crE_P L N j, Y.1 = st_actX T X.1 → ∀ φ, K.1 Y φ = K.1 X fun x => φ (st_act T x)}
  add_mem' := fun h h' => ⟨fun X φ ψ he => congrArg₂ (· + ·) (h.1 X φ ψ he) (h'.1 X φ ψ he),
    fun X φ => congrArg₂ (· + ·) (h.2.1 X φ) (h'.2.1 X φ),
    fun X φ => (congrArg₂ (· + ·) (h.2.2.1 X φ) (h'.2.2.1 X φ)).trans (add_zero _),
    fun T hT X Y e φ => congrArg₂ (· + ·) (h.2.2.2 T hT X Y e φ) (h'.2.2.2 T hT X Y e φ)⟩
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  smul_mem' := fun r _ h => ⟨fun X φ ψ he => congrArg (r • ·) (h.1 X φ ψ he), fun X φ => congrArg (r • ·) (h.2.1 X φ),
    fun X φ => (Complex.smul_im r _).trans ((congrArg (r • ·) (h.2.2.1 X φ)).trans (smul_zero r)),
    fun T hT X Y e φ => congrArg (r • ·) (h.2.2.2 T hT X Y e φ)⟩

variable (N j) in
/-- **The Banach space of the flow at one scale.** -/
abbrev crE_E (L : ℕ) [NeZero L] {q : st_Prm} {g : ℝ} (h : crE_ok q g) : Type := ↥(crE_S (L := L) N j h)

instance crE_complete (h : crE_ok q g) : CompleteSpace (crE_E N j L h) := by
  have h0 : CompleteSpace (norm_Space ℂ (crE_D (L := L) N j h)) := norm_complete _
  have ev := fun X φ => norm_eval_continuous (A := ℂ) (crE_D (L := L) N j h) X φ
  have hc : IsClosed (crE_S (L := L) N j h : Set (norm_Space ℂ (crE_D (L := L) N j h))) := by
    have e : (crE_S (L := L) N j h : Set (norm_Space ℂ (crE_D (L := L) N j h))) =
        {K | ∀ X φ ψ, (∀ x ∈ st_sq X.1, φ x = ψ x) → K.1 X φ = K.1 X ψ} ∩ ({K | ∀ X φ, K.1 X (-φ) = K.1 X φ} ∩ ({K | ∀ X φ, (K.1 X φ).im = 0} ∩
        {K | ∀ T, st_pres L N j T → ∀ X Y : crE_P L N j, Y.1 = st_actX T X.1 → ∀ φ, K.1 Y φ = K.1 X fun x => φ (st_act T x)})) := rfl
    rw [e]
    simp only [Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun X => isClosed_iInter fun φ => isClosed_iInter fun ψ => isClosed_iInter fun _ => isClosed_eq (ev _ _) (ev _ _)
    · exact isClosed_iInter fun X => isClosed_iInter fun φ => isClosed_eq (ev _ _) (ev _ _)
    · exact isClosed_iInter fun X => isClosed_iInter fun φ => isClosed_eq (Complex.continuous_im.comp (ev _ _)) continuous_const
    · exact isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_iInter fun _ =>
        isClosed_iInter fun φ => isClosed_eq (ev _ _) (ev _ _)
  exact hc.completeSpace_coe

open Classical in
/-- An activity without its values on polymers that are not connected. -/
noncomputable def crE_cut (K : st_Act L N j) : st_Act L N j := fun X => if Conn (st_G L N j) X then K X else 0
theorem crE_cut_eq (K : st_Act L N j) {X} (hX : Conn (st_G L N j) X) : crE_cut K X = K X := ite_eq_left hX

open Classical in
/-- The embedding. -/
noncomputable def crE_i (h : crE_ok q g) (e : crE_E N j L h) : st_Act L N j := fun X => if hX : Conn (st_G L N j) X then e.1.1 ⟨X, hX⟩ else 0
theorem crE_i_eq {h : crE_ok q g} (e : crE_E N j L h) {X} (hX : Conn (st_G L N j) X) : crE_i h e X = e.1.1 ⟨X, hX⟩ := dite_eq_left hX
theorem crE_i_zero (h : crE_ok q g) : crE_i h (0 : crE_E N j L h) = 0 := by
  funext X; unfold crE_i; split_ifs <;> rfl
theorem crE_i_sub (h : crE_ok q g) (e e' : crE_E N j L h) : crE_i h (e - e') = crE_i h e - crE_i h e' := by
  funext X; rw [Pi.sub_apply]; unfold crE_i; split_ifs
  · rfl
  · exact (sub_zero _).symm
theorem crE_i_cut {h : crE_ok q g} (e : crE_E N j L h) : crE_cut (crE_i h e) = crE_i h e := by
  funext X; unfold crE_cut; split_ifs with hX
  · rfl
  · exact (show crE_i h e X = 0 from dite_eq_right hX).symm
theorem crE_i_inj (h : crE_ok q g) : Function.Injective (crE_i (L := L) (N := N) (j := j) h) := fun e e' H => by
  refine Subtype.ext (Subtype.ext (funext fun X => ?_))
  have := congrFun H X.1
  rwa [crE_i_eq _ X.2, crE_i_eq _ X.2] at this
theorem crE_i_NN {h : crE_ok q g} (e : crE_E N j L h) : norm_NN (crE_D N j h) e.1.1 = st_nK q 1 g (crE_i h e) := by
  rw [← crE_NN h]; congr 1; funext X; exact (crE_i_eq e X.2).symm
theorem crE_i_fin {h : crE_ok q g} (e : crE_E N j L h) : st_nK q 1 g (crE_i h e) ≠ ⊤ := by rw [← crE_i_NN]; exact e.1.2.2
theorem crE_i_norm {h : crE_ok q g} (e : crE_E N j L h) : ‖e‖ = (st_nK q 1 g (crE_i h e)).toReal := by
  rw [← crE_i_NN]; rfl
theorem crE_i_nK {h : crE_ok q g} (e : crE_E N j L h) : st_nK q 1 g (crE_i h e) = ENNReal.ofReal ‖e‖ := by
  rw [crE_i_norm, ENNReal.ofReal_toReal (crE_i_fin e)]
theorem crE_i_adm {h : crE_ok q g} (e : crE_E N j L h) : st_Adm (crE_i h e) where
  smooth X hX := by rw [crE_i_eq _ hX]; exact e.1.2.1 _
  even X hX φ := by rw [crE_i_eq _ hX]; exact e.2.2.1 _ _
  dep X hX := by rw [crE_i_eq _ hX]; exact e.2.1 _
theorem crE_i_real {h : crE_ok q g} (e : crE_E N j L h) (X φ) : (crE_i h e X φ).im = 0 := by
  unfold crE_i; split_ifs
  · exact e.2.2.2.1 _ _
  · rfl
theorem crE_i_sym {h : crE_ok q g} (hj : j ≤ N) (e : crE_E N j L h) (T) (hT : st_pres L N j T) : st_SymK T (crE_i h e) (crE_i h e) := fun X hX φ => by
  rw [crE_i_eq _ hX, crE_i_eq _ (crE_actX_conn hj hT hX)]
  exact e.2.2.2.2 T hT ⟨X, hX⟩ ⟨_, crE_actX_conn hj hT hX⟩ rfl φ

/-- What lies in the space. -/
theorem crE_lift (h : crE_ok q g) {K : st_Act L N j} (h1 : st_Adm K) (h2 : ∀ X φ, (K X φ).im = 0) (h3 : ∀ T, st_pres L N j T → st_SymK T K K)
    (h4 : st_nK q 1 g K ≠ ⊤) : ∃ e : crE_E N j L h, crE_i h e = crE_cut K := by
  refine ⟨⟨⟨fun X => K X.1, fun X => h1.smooth _ X.2, by rwa [crE_NN h]⟩, fun X => h1.dep _ X.2, fun X => h1.even _ X.2, fun X => h2 X.1, ?_⟩, ?_⟩
  · intro T hT X Y e φ
    have := h3 T hT X.1 X.2 φ
    rw [← e] at this
    exact this
  · funext X
    unfold crE_i crE_cut
    split_ifs <;> rfl
end
end Rg
