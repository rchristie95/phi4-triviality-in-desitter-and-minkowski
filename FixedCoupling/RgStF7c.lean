import FixedCoupling.RgStF7
import FixedCoupling.RgStB4a
/-! # Package 6: locality, `V₊` and `K₊` depend on the input near by: `V̂`, `U` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section W
variable {E : st_Env}
theorem stF_range_mono {L N : ℕ} {C : st_Cov L N} {r r' : ℝ} (h : st_Range C r) (hr : r ≤ r') : st_Range C r' := fun x y ⟨i, hi⟩ => h x y ⟨i, hr.trans hi⟩
theorem stF_range_w (h2a : Spec2a) (hE : E.Ok) : st_Range E.w ((E.L : ℝ) ^ (E.j + 1) / 2) ∧ st_Range (E.w + E.Γ) ((E.L : ℝ) ^ (E.j + 1) / 2) := by
  have h1 : st_Range E.w ((E.L : ℝ) ^ (E.j + 1) / 2) := stF_range_mono (h2a E hE).2.2.2.2.2.1
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith [stF_L81 hE]) (Nat.le_succ _)) (by norm_num))
  exact ⟨h1, fun x y h => by rw [Matrix.add_apply, h1 x y h, (h2a E hE).2.2.2.2.1 x y h, add_zero]⟩
theorem stF_FC_far (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) (hr : st_Range C ((E.L : ℝ) ^ (E.j + 1) / 2))
    (A A' : E.Pot) {x y : E.Site} (h : y ∉ st_nb 1 (st_bk (E.j + 1) x : E.Bp)) : st_FC C (st_Vx A x) (st_Vx A' y) = 0 :=
  stB_FC_zero h1b h1d hE hC (h1a E hE A x).1 (h1a E hE A' y).1 (h1a E hE A x).2.dep (h1a E hE A' y).2.dep fun _ hu _ hv => by
    by_contra hn; exact h (stF_range_nb hE.sc.hj.le hr (stF_half hE) hu hv hn)
theorem stF_Vx_congr {L N : ℕ} {A A' : st_Pot L N} {x} (h : A x = A' x) : st_Vx A x = st_Vx A' x := by funext φ; simp [st_Vx, h]
theorem stF_self (hE : E.Ok) (x : E.Site) : x ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp) := stF_self_nb hE.sc.hj.le 1 x
/-- `W(x)` depends on the potential in the neighbourhood of the block of scale `j+1`. -/
theorem stF_W_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef)
    (hr : st_Range C ((E.L : ℝ) ^ (E.j + 1) / 2)) {A A' : E.Pot} {x : E.Site} (h : ∀ y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp), A y = A' y) :
    st_W C A x = st_W C A' x := by
  have e : st_FC C (st_Vx A x) (st_VX A univ) = st_FC C (st_Vx A' x) (st_VX A' univ) := by
    rw [stB_FC_sum h1a h1c hE hC (h1a E hE A x).1, stB_FC_sum h1a h1c hE hC (h1a E hE A' x).1]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp)
    · rw [stF_Vx_congr (h x (stF_self hE x)), stF_Vx_congr (h y hy)]
    · rw [stF_FC_far h1a h1b h1d hE hC hr _ _ hy, stF_FC_far h1a h1b h1d hE hC hr _ _ hy]
  rw [st_W, st_W, st_Wb, st_Wb, e]
theorem stF_Cv_loc (h1a : Spec1a) (h2a : Spec2a) (hE : E.Ok) {A A' : E.Pot} {x : E.Site} (h : ∀ y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp), A y = A' y) (s : Finset E.Site) :
    st_Cv E.Γ (st_Vx A x) (st_VX A s) = st_Cv E.Γ (st_Vx A' x) (st_VX A' s) := by
  rw [st_VX, st_VX, stF_Cv_sum_right E.Γ _ (h1a E hE A x).1 (st_Vx A) fun y => (h1a E hE A y).1,
    stF_Cv_sum_right E.Γ _ (h1a E hE A' x).1 (st_Vx A') fun y => (h1a E hE A' y).1]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp)
  · rw [stF_Vx_congr (h x (stF_self hE x)), stF_Vx_congr (h y hy)]
  · rw [stF_Cv_far h1a h2a hE _ _ hy, stF_Cv_far h1a h2a hE _ _ hy]
/-- `I(b)`, for blocks of any scale. -/
theorem stF_I_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef)
    (hr : st_Range C ((E.L : ℝ) ^ (E.j + 1) / 2)) {A A' : E.Pot} {i : ℕ} {b : st_Blk E.L E.N i}
    (h : ∀ x ∈ st_bl b, ∀ y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp), A y = A' y) :
    st_Vb A b = st_Vb A' b ∧ st_WB C A b = st_WB C A' b ∧ st_I C A b = st_I C A' b := by
  have h1 : st_Vb A b = st_Vb A' b := sum_congr rfl fun x hx => stF_Vx_congr (h x hx x (stF_self hE x))
  have h2 : st_WB C A b = st_WB C A' b := sum_congr rfl fun x hx => stF_W_loc h1a h1b h1c h1d hE hC hr (h x hx)
  exact ⟨h1, h2, by unfold st_I; rw [h1, h2]⟩
end W

section V
variable {E : st_Env} {D : Set E.Site} {V V' : E.Pot} {K K' : E.Act}
/-- The sites of a small polymer are near each of its blocks. -/
theorem stF_small_near (hE : E.Ok) {X : Finset E.Bk} (hX : Small E.G X) {b : E.Bk} (hb : b ∈ X) {z : E.Site} (hz : z ∈ st_sites X) : z ∈ st_nb 1 (st_up b) := by
  have hj := hE.sc.hj.le
  have h1 : st_bk E.j z ∈ X := by simpa [st_sites] using hz
  have h2 := bnd_box_mono (by have := hX.2; omega : X.card - 1 ≤ 15) b (bnd_conn_box (bnd_step_torus _) hX.1 hb h1)
  exact stF_nb_up hj (by have := hE.sc.hL; omega) b ((st_mem_nb (by omega) 15).2 h2)
theorem stF_nb1 (hE : E.Ok) {k : ℕ} {B : E.Bp} {z : E.Site} (hz : z ∈ st_nb k B) (m : ℕ) : st_nb m (st_bk (E.j + 1) z : E.Bp) ⊆ st_nb (k + m) B :=
  stF_nb_box hE.sc.hj.le ((st_mem_nb hE.sc.hj.le k).1 hz)
theorem stF_KI_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) (hE : E.Ok) (hV : ∀ x ∈ D, V x = V' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) {X : Finset E.Bk} (hX : Small E.G X) {b : E.Bk} (hb : b ∈ X)
    (h : st_nb 2 (st_up b) ⊆ D) : st_KI E.w V K X = st_KI E.w V' K' X := by
  have h1 := hK X hX.1 fun z hz => h (stF_nb_mono (by norm_num) _ (stF_small_near hE hX hb hz))
  have h2 : ∀ c ∈ X, st_I E.w V c = st_I E.w V' c := fun c hc => (stF_I_loc h1a h1b h1c h1d hE (h2a E hE).2.1 (stF_range_w h2a hE).1 fun x hx y hy =>
    hV y (h (stF_nb1 hE (stF_small_near hE hX hb (z := x) (by simp [st_sites, (st_mem_bl (by have := hE.sc.hj; omega)).1 hx, hc])) 1 hy))).2.2
  funext φ
  rw [st_KI, st_KI, h1, prod_congr rfl fun c hc => congrFun (h2 c hc) φ]
theorem stF_Vh_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) (hE : E.Ok) (hV : ∀ x ∈ D, V x = V' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) {y : E.Site} (h : st_nb 2 (st_bk (E.j + 1) y : E.Bp) ⊆ D) :
    st_Vh E.w V K y = st_Vh E.w V' K' y := by
  classical
  have e : st_Q E.w V K y = st_Q E.w V' K' y := by
    unfold st_Q
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun X hX => ?_
    funext S; unfold st_LocX
    by_cases hb : st_bk E.j y ∈ X
    · rw [stF_KI_loc h1a h1b h1c h1d h2a hE hV hK (mem_filter.1 hX).2 hb (by rwa [st_up_bk hE.sc.hj.le])]
    · rw [ite_eq_right hb, ite_eq_right hb]
  rw [st_Vh, st_Vh, Pi.sub_apply, Pi.sub_apply, e, hV y (h (stF_nb_mono (by norm_num) _ (stF_self hE y)))]
theorem stF_U_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) (hE : E.Ok) (hV : ∀ x ∈ D, V x = V' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) {x : E.Site} (h : st_nb 3 (st_bk (E.j + 1) x : E.Bp) ⊆ D) :
    st_U E.w E.Γ V K x = st_U E.w E.Γ V' K' x := by
  have hh : ∀ y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp), st_Vh E.w V K y = st_Vh E.w V' K' y := fun y hy =>
    stF_Vh_loc h1a h1b h1c h1d h2a hE hV hK ((stF_nb1 hE hy 2).trans h)
  have e1 := stF_W_loc h1a h1b h1c h1d hE (h2a E hE).2.1 (stF_range_w h2a hE).1 hh
  unfold st_W at e1
  rw [st_U, st_U, Pi.sub_apply, Pi.sub_apply, st_EV, st_EV, st_PP, st_PP, st_PPb, st_PPb, e1, stF_Cv_loc h1a h2a hE hh, stF_Vx_congr (hh x (stF_self hE x))]
theorem stF_K0_loc (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) (Z) (hZ : Conn E.G Z) (h : (st_sites Z : Set _) ⊆ D) :
    st_K0 K Z = st_K0 K' Z := by unfold st_K0; split_ifs <;> [rfl; exact hK Z hZ h]
end V

theorem st_T_locV (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) : SpecT_locV := by
  intro E hE γ V V' K K' B hV hK x hx
  have hU : st_U E.w E.Γ V (st_K0 K) x = st_U E.w E.Γ V' (st_K0 K') x :=
    stF_U_loc h1a h1b h1c h1d h2a hE (D := st_nb 4 B) hV (stF_K0_loc hK) (by
      rw [(st_mem_bl hE.sc.hj.le).1 hx]; exact stF_nb_mono (by norm_num) B)
  refine ⟨by rw [st_oU, st_oU, st_du, st_du, hU], ?_⟩
  funext S
  simp only [st_oV, st_Vp, Pi.sub_apply, st_cst, hU]
end Rg
