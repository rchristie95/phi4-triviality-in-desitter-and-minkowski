import FixedCoupling.RgStF7c
/-! # Package 6: `SpecT_locK` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- `Rp X` depends only on the arguments that belong to subsets of `X`: apply `stF_Rp_mem` to the diagonal of `R × R`. -/
theorem stF_Rp_loc {α R : Type*} [DecidableEq α] [CommRing R] {G : SimpleGraph α} {sm : Finset α → Prop} {Λ X : Finset α} {I I' : α → R}
    {K K' : Finset α → R} {J J' : α → Finset α → R} (hI : ∀ b ∈ X, I b = I' b) (hK : ∀ W ⊆ X, Conn G W → K W = K' W)
    (hJ : ∀ W ⊆ X, sm W → ∀ b ∈ W, J b W = J' b W) : alg_Rp G sm Λ I K J X = alg_Rp G sm Λ I' K' J' X := by
  have h := stF_Rp_mem (G := G) (S := (RingHom.fst R R).eqLocus (RingHom.snd R R)) (sm := sm) (Λ := Λ) (X := X) (I := fun b => (I b, I' b))
    (K := fun W => (K W, K' W)) (J := fun b W => (J b W, J' b W)) hI hK hJ
  have h' : RingHom.fst R R _ = RingHom.snd R R _ := h
  rwa [← st_Rp_map, ← st_Rp_map] at h'

section loc
variable {E : st_Env} {D : Set E.Site} {V V' : E.Pot} {K K' : E.Act}
theorem stF_up_bl (hE : E.Ok) {b : E.Bk} {x : E.Site} (hx : x ∈ st_bl b) : (st_bk (E.j + 1) x : E.Bp) = st_up b := by
  rw [← st_up_bk hE.sc.hj.le, (st_mem_bl (by have := hE.sc.hj; omega)).1 hx]
theorem stF_J_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) (hE : E.Ok) (hV : ∀ x ∈ D, V x = V' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) {b : E.Bk} (h : st_nb 2 (st_up b) ⊆ D) (X : Finset E.Bk) :
    st_J E.w V K b X = st_J E.w V' K' b X := by
  classical
  have key : ∀ X : Finset E.Bk, Small E.G X → b ∈ X → st_KI E.w V K X = st_KI E.w V' K' X := fun X hX hb =>
    stF_KI_loc h1a h1b h1c h1d h2a hE hV hK hX hb h
  unfold st_J
  split_ifs with h1 h2
  · refine congrArg Neg.neg (sum_congr rfl fun X' hX' => ?_)
    have := (mem_filter.1 hX').2
    rw [key X' this.1 this.2.1]
  · rw [key X h2.1 h2.2]
  · rfl
/-- `K⁽²⁾` on fine polymers below a region. -/
theorem stF_K2_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) (hE : E.Ok) (hV : ∀ x ∈ D, V x = V' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) {Z : Finset E.Bk} (h : ∀ b ∈ Z, st_nb 3 (st_up b) ⊆ D) :
    (∀ b ∈ Z, st_I E.w (st_Vh E.w V K) b = st_I E.w (st_Vh E.w V' K') b) ∧ st_K2 E.w V K Z = st_K2 E.w V' K' Z := by
  have hw := stF_range_w h2a hE
  have i1 : ∀ b ∈ Z, st_I E.w V b = st_I E.w V' b := fun b hb => (stF_I_loc h1a h1b h1c h1d hE (h2a E hE).2.1 hw.1 fun x hx y hy =>
    hV y (h b hb (stF_nb_mono (by norm_num : 1 ≤ 3) _ (by rwa [stF_up_bl hE hx] at hy)))).2.2
  have i2 : ∀ b ∈ Z, st_I E.w (st_Vh E.w V K) b = st_I E.w (st_Vh E.w V' K') b := fun b hb =>
    (stF_I_loc h1a h1b h1c h1d hE (h2a E hE).2.1 hw.1 fun x hx y hy =>
      stF_Vh_loc h1a h1b h1c h1d h2a hE hV hK ((stF_nb1 hE (by rwa [stF_up_bl hE hx] at hy) 2).trans (h b hb))).2.2
  refine ⟨i2, alg_circ_congr (fun b hb => by rw [i1 b hb, i2 b hb]) fun W hW _ => ?_⟩
  refine stF_Rp_loc (fun b hb => i1 b (hW hb)) (fun U hU hc => hK U hc fun z hz => ?_) fun U hU _ b hb =>
    stF_J_loc h1a h1b h1c h1d h2a hE hV hK ((stF_nb_mono (by norm_num) _).trans (h b (hW (hU hb)))) U
  have hz' : st_bk E.j z ∈ U := by simpa [st_sites] using hz
  exact h _ (hW (hU hz')) (by rw [st_up_bk hE.sc.hj.le]; exact stF_nb_mono (by norm_num) _ (stF_self hE z))
theorem stF_Kp_loc (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) (hE : E.Ok) (γ : ℂ) (hV : ∀ x ∈ D, V x = V' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ D → K Z = K' Z) {X : Finset E.Bp} (h : ∀ B ∈ X, st_nb 4 B ⊆ D) :
    st_Kp E.w E.Γ γ V K X = st_Kp E.w E.Γ γ V' K' X := by
  classical
  have hj := hE.sc.hj.le
  have hw := stF_range_w h2a hE
  have hC : (E.w + E.Γ).PosSemidef := (h2a E hE).2.1.add (h2a E hE).1
  have h3 : ∀ B ∈ X, st_nb 3 B ⊆ D := fun B hB => (stF_nb_mono (by norm_num) B).trans (h B hB)
  have hU : ∀ B ∈ X, ∀ y ∈ st_nb 1 B, st_U E.w E.Γ V K y = st_U E.w E.Γ V' K' y := fun B hB y hy =>
    stF_U_loc h1a h1b h1c h1d h2a hE hV hK ((stF_nb1 hE hy 3).trans (h B hB))
  have hVp : ∀ B ∈ X, ∀ y ∈ st_nb 1 B, st_Vp E.w E.Γ γ V K y = st_Vp E.w E.Γ γ V' K' y := fun B hB y hy => by
    funext S; simp only [st_Vp, Pi.sub_apply, st_cst, hU B hB y hy]
  have hIt : ∀ b : E.Bk, st_up b ∈ X → st_It E.w E.Γ V K b = st_It E.w E.Γ V' K' b := fun b hb =>
    (stF_I_loc h1a h1b h1c h1d hE hC hw.2 fun x hx y hy => hU _ hb y (by rwa [stF_up_bl hE hx] at hy)).2.2
  have cB : ∀ {A A' : E.Pot} {B : E.Bp}, (∀ y ∈ st_nb 1 B, A y = A' y) → ∀ x ∈ st_bl B, ∀ y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp), A y = A' y :=
    fun hA x hx y hy => hA y (by rwa [(st_mem_bl hj).1 hx] at hy)
  have hI := fun B hB => stF_I_loc h1a h1b h1c h1d hE hC hw.2 (cB (hU B hB))
  have hIp := fun B hB => stF_I_loc h1a h1b h1c h1d hE hC hw.2 (cB (hVp B hB))
  have hItB : ∀ B ∈ X, st_ItB E.w E.Γ V K B = st_ItB E.w E.Γ V' K' B := fun B hB =>
    prod_congr rfl fun b hb => hIt b (by rwa [mem_singleton.1 (stF_mem_pre.1 hb)])
  -- Map 3
  have k3 : ∀ W ⊆ X, st_K3 E.w E.Γ V K W = st_K3 E.w E.Γ V' K' W := fun W hW => by
    funext φ
    unfold st_K3 st_M3
    refine sum_congr rfl fun Y hY => ?_
    have hY' : ∀ b ∈ Y, st_up b ∈ X := fun b hb => hW ((mem_filter.1 hY).2 ▸ mem_image_of_mem _ hb)
    refine congrArg₂ (· * ·) (prod_congr rfl fun b hb => by rw [hIt b (hW (stF_mem_pre.1 (mem_sdiff.1 hb).1))]) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    refine alg_circ_congr (fun b hb => ?_) fun Z hZ _ => ?_
    · rw [hIt b (hY' b hb), (stF_K2_loc h1a h1b h1c h1d h2a hE hV hK (Z := Y) fun c hc => h3 _ (hY' c hc)).1 b hb]
    · rw [(stF_K2_loc h1a h1b h1c h1d h2a hE hV hK (Z := Z) fun c hc => h3 _ (hY' c (hZ hc))).2]
  -- `ϖ`
  have hCv : ∀ B ∈ X, ∀ s : Finset E.Site, st_Cv E.Γ (st_Vb (st_Vh E.w V K) B) (st_VX (st_Vh E.w V K) s) =
      st_Cv E.Γ (st_Vb (st_Vh E.w V' K') B) (st_VX (st_Vh E.w V' K') s) := fun B hB s => by
    have hh : ∀ y ∈ st_nb 1 B, st_Vh E.w V K y = st_Vh E.w V' K' y := fun y hy =>
      stF_Vh_loc h1a h1b h1c h1d h2a hE hV hK ((stF_nb1 hE hy 2).trans (h3 B hB))
    rw [st_Vb, st_Vb, st_VX, st_VX.eq_1 (st_Vh E.w V' K') (st_bl B),
      stF_Cv_sum_left E.Γ _ (stF_VX_pol h1a hE _ s) _ fun x => (h1a E hE _ x).1, stF_Cv_sum_left E.Γ _ (stF_VX_pol h1a hE _ s) _ fun x => (h1a E hE _ x).1]
    exact sum_congr rfl fun x hx => stF_Cv_loc h1a h2a hE (cB hh x hx) s
  have k4 : ∀ W ⊆ X, st_K4 E.w E.Γ V K W = st_K4 E.w E.Γ V' K' W := fun W hW =>
    stF_Rp_loc (fun B hB => hItB B (hW hB)) (fun U hU _ => k3 U (hU.trans hW)) fun U hU _ B hB => by
      unfold st_vpi; rw [hCv B (hW (hU hB)), hCv B (hW (hU hB))]
  have k5 : ∀ W ⊆ X, st_K5 E.w E.Γ V K W = st_K5 E.w E.Γ V' K' W := fun W hW =>
    alg_circ_congr (fun B hB => by rw [hItB B (hW hB), (hI B (hW hB)).2.2]) fun U hU _ => k4 U (hU.trans hW)
  have kt : ∀ W ⊆ X, st_Kt E.w E.Γ γ V K W = st_Kt E.w E.Γ γ V' K' W := fun W hW => by
    have e : st_VX (st_cst (st_U E.w E.Γ V K) + st_gN γ) (st_sites W) = st_VX (st_cst (st_U E.w E.Γ V' K') + st_gN γ) (st_sites W) := by
      refine sum_congr rfl fun x hx => stF_Vx_congr ?_
      have hx' : st_bk (E.j + 1) x ∈ W := by simpa [st_sites] using hx
      funext S; simp only [Pi.add_apply, st_cst, hU _ (hW hx') x (stF_self hE x)]
    unfold st_Kt; rw [e, k5 W hW]
  refine alg_circ_congr (fun B hB => ?_) fun W hW _ => kt W hW
  unfold st_DD; rw [(hIp B hB).1, (hI B hB).2.1, (hIp B hB).2.1]
end loc

theorem st_T_locK (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h2a : Spec2a) : SpecT_locK := by
  intro E hE γ V V' K K' X _ hV hK
  exact stF_Kp_loc h1a h1b h1c h1d h2a hE γ hV (stF_K0_loc hK) fun B hB x hx => ⟨B, hB, hx⟩
end Rg
