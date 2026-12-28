import FixedCoupling.RgFlB6
import FixedCoupling.RgStF7b
import FixedCoupling.RgStShare
import FixedCoupling.RgStRep
/-! # Package PROD, part 5: the linear flow of a constant perturbation stays constant (translations by blocks) -/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- Invariance under the translations by blocks. -/
def flP_SK {L N j : ℕ} [NeZero L] (K : st_Act L N j) : Prop := ∀ t, st_pres L N j (stF_tr t) → st_SymK (stF_tr t) K K

theorem flP_SK_comb {L N j : ℕ} [NeZero L] {K k : st_Act L N j} (h : flP_SK K) (h' : flP_SK k) (z : ℂ) : flP_SK (K + z • k) := fun t ht X hX φ => by
  simp only [Pi.add_apply, Pi.smul_apply, h t ht X hX φ, h' t ht X hX φ]
theorem flP_SV {L N : ℕ} [NeZero L] {V : st_Pot L N} (h : ∀ x, V x = V 0) (t) : st_SymV (stF_tr t) V V := fun x S => by
  rw [h, h x, stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul]
theorem flP_SV' {L N : ℕ} [NeZero L] {V : st_Pot L N} (h : ∀ t, st_SymV (stF_tr t) V V) (x) : V x = V 0 := by
  funext S
  have := h (fun i => ((x i).val : ℤ)) 0 S
  rw [stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul] at this
  rw [← this]; congr 1
  funext i; simp [st_act, stF_tr]

variable {E : st_Env}
theorem flP_const (hE : E.Ok) (γ : ℂ) {V : E.Pot} {K : E.Act} (hV : ∀ x, V x = V 0) (aK : st_Adm K) (hK : flP_SK K) (x) :
    st_oV E.w E.Γ γ V K x = st_oV E.w E.Γ γ V K 0 := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have hj' := hE.sc.hj.le
  have hj : E.j ≤ E.N := by omega
  have aK0 := stF_K0_adm aK
  set k := st_K0 K with hk
  set A := st_Vh E.w V k with hA
  have cA : ∀ x, A x = A 0 := fun x => by
    let b : E.Bk := st_bk E.j x
    let t : Fin 4 → ℤ := fun i => ((b i).val : ℤ) * (E.L : ℤ) ^ E.j
    have hT : st_pres E.L E.N E.j (stF_tr t) := stF_good hj fun i => Or.inl ⟨rfl, (b i).val, rfl⟩
    have e : st_act (stF_tr t) (0 : E.Site) = st_cor b := by
      funext i; simp [t, st_act, stF_tr, st_cor, mom_pr, st_co, mul_comm]
    obtain ⟨τ, h⟩ := stF_tau_exists hj hT
    have sA := (stF_6h st_1a st_2a h2e (st_3i st_6s) st_5d hE hT h aK0 (flP_SV hV t) (stF_SymK0 (hK t hT))).2.2.1
    have h1 : A (st_cor b) = A 0 := by
      funext S
      have := sA 0 S
      rwa [e, stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul] at this
    rw [← h1]
    simp only [hA, st_Vh, Pi.sub_apply]
    rw [hV x, hV (st_cor b), stF_Q_blk _ _ _ (stF_bk_cor hj b).symm]
  have cU : ∀ x, st_U E.w E.Γ V k x = st_U E.w E.Γ V k 0 := flP_SV' fun t =>
    stF_SymV_sub _ (stF_EV_sym _ st_1a st_2a st_5d hE (flP_SV cA t)) (stF_PP_sym _ st_1a st_2a h2e st_5d hE (flP_SV cA t))
  funext S
  simp only [st_oV, st_Vp, Pi.sub_apply, ← hk, st_cst, cU x]
  cases S <;> rfl

theorem flP_dV_const (hE : E.Ok) (γ : ℂ) {V v : E.Pot} {K k : E.Act} (hV : ∀ x, V x = V 0) (hv : ∀ x, v x = v 0) (aK : st_Adm K) (ak : st_Adm k)
    (hK : flP_SK K) (hk : flP_SK k) (x S) :
    flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k = flB_D (fun V K => st_oV E.w E.Γ γ V K 0 S) V K v k := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have a := flB_dir (flB_An_V st_1g st_2a h2e hE γ V aK x S) (v := v) ak
  have b := flB_dir (flB_An_V st_1g st_2a h2e hE γ V aK 0 S) (v := v) ak
  refine a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  refine congrFun (flP_const hE γ (V := V + t • v) (fun x => ?_) (stH_adm_add aK (stH_adm_smul t ak)) (flP_SK_comb hK hk t) x) S
  simp only [Pi.add_apply, Pi.smul_apply, hV x, hv x]

theorem flP_dK_sym (hE : E.Ok) {γ : ℂ} {V v : E.Pot} {K k : E.Act} (hV : ∀ x, V x = V 0) (hv : ∀ x, v x = v 0) (aK : st_Adm K) (ak : flB_P E.q E.g k)
    (hK : flP_SK K) (hk : flP_SK k) {B Cp CL CR CB : ℝ} {Mc : ℕ → ℕ → ℝ} {Vb : E.Pot} {Kb : E.Act}
    (hc : st_Concl E.q E.g E.gp B Cp CL CR CB Mc E.w E.Γ γ Vb Kb V K) :
    flP_SK (j := E.j + 1) (fun X φ => flB_D (fun V K => st_oK E.w E.Γ γ V K X φ) V K v k) := fun t ht X hX φ => by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have hj' := hE.sc.hj.le
  obtain ⟨τ, h⟩ := stF_tau_exists hj' ht
  have hX' : Conn (st_G E.L E.N (E.j + 1)) (st_actX (stF_tr t) X) := by
    rw [stF_tau_X hj' h]; exact (st_Conn_image τ (stF_tau_adj hj' h) X).2 hX
  have a := flB_dir (flB_An_K hE.ρ0 hc hX' φ) (v := v) ak
  have b := flB_dir (flB_An_K hE.ρ0 hc hX (fun x => φ (st_act (stF_tr t) x))) (v := v) ak
  refine a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_))
  have ad := stH_adm_add aK (stH_adm_smul z ak.1)
  have hVz : ∀ x, (V + z • v) x = (V + z • v) 0 := fun x => by simp only [Pi.add_apply, Pi.smul_apply, hV x, hv x]
  have hp := st_pres_down hE.sc.hj ht
  exact (st_T_sym st_1a st_2a h2e (st_3i st_6s) st_5d E hE γ _ hp ht _ _ _ _ ad ad (flP_SV hVz t) (flP_SK_comb hK hk z t hp)).2.2 X hX φ
end Rg
