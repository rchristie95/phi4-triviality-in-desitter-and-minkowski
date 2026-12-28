import FixedCoupling.RgStF6d
/-! # Package 6: `SpecT_sym` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section pot
variable {L N : ℕ} {T : sY_Sym 4}
theorem stF_SymV_add {V V' A A' : st_Pot L N} (h : st_SymV T V V') (h' : st_SymV T A A') : st_SymV T (V + A) (V' + A') := fun x S => by
  simp only [Pi.add_apply, h x S, h' x S]; ring
theorem stF_cst_sym {V V' : st_Pot L N} (h : st_SymV T V V') : st_SymV T (st_cst V) (st_cst V') := fun x S => by
  cases S with
  | one => simpa [st_cst, sY_Sym.lab] using h x one
  | two => simp [st_cst, sY_Sym.lab]
  | four => simp [st_cst, sY_Sym.lab]
  | d1 μ => simp [st_cst, sY_Sym.lab]
  | dd p => simp [st_cst, sY_Sym.lab]
  | gg p => simp [st_cst, sY_Sym.lab]
theorem stF_SymK0 {L N j : ℕ} [NeZero L] {K K' : st_Act L N j} (h : st_SymK T K K') : st_SymK T (st_K0 K) (st_K0 K') := by
  unfold st_K0; split_ifs
  · exact fun _ _ _ => rfl
  · exact h
theorem stF_K0_adm {L N j : ℕ} [NeZero L] {K : st_Act L N j} (h : st_Adm K) : st_Adm (st_K0 K) := by
  unfold st_K0; split_ifs
  · exact stF_reg_adm fun _ _ => stF_Reg_zero
  · exact h
end pot

section maps
variable {E : st_Env} {T : sY_Sym 4} {τ : Equiv.Perm E.Bk} {τ' : Equiv.Perm E.Bp}
theorem stF_pre_act (hu : ∀ b : E.Bk, st_up (τ b) = τ' (st_up b)) (X : Finset E.Bp) : (st_pre (X.image τ') : Finset E.Bk) = (st_pre X).image τ := by
  ext b
  rw [stF_mem_pre, mem_image, mem_image]
  constructor
  · rintro ⟨B, hB, e⟩
    refine ⟨τ.symm b, stF_mem_pre.2 ?_, by simp⟩
    have := hu (τ.symm b)
    rw [Equiv.apply_symm_apply, ← e] at this
    rwa [← τ'.injective this]
  · rintro ⟨a, ha, rfl⟩; exact ⟨st_up a, stF_mem_pre.1 ha, (hu a).symm⟩
/-- Map 3 commutes with the symmetries. -/
theorem stF_M3_sym (h5d : Spec5d) (hE : E.Ok) (h : ∀ x : E.Site, st_bk E.j (st_act T x) = τ (st_bk E.j x))
    (hu : ∀ b : E.Bk, st_up (τ b) = τ' (st_up b)) {It It' Ih Ih' : E.Bk → E.Fn} {K K' : E.Act} (h1 : ∀ b, It' (τ b) = stF_th T (It b))
    (h2 : ∀ b, Ih' (τ b) = stF_th T (Ih b)) (hK : ∀ X, K' (X.image τ) = stF_th T (K X)) (X : Finset E.Bp) :
    st_M3 E.Γ It' Ih' K' (X.image τ') = stF_th T (st_M3 E.Γ It Ih K X) := by
  classical
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  funext φ
  change _ = st_M3 E.Γ It Ih K X (stF_R T φ)
  unfold st_M3
  refine stF_sum_image τ _ _ (fun Y => ?_) _ _ fun Y _ => ?_
  · have : (Y.image τ).image st_up = (Y.image st_up).image τ' := by
      rw [image_image, image_image]; exact image_congr fun b _ => hu b
    rw [this, (image_injective τ'.injective).eq_iff]
  · rw [stF_pre_act hu, ← image_sdiff _ _ τ.injective, prod_image fun _ _ _ _ e => τ.injective e]
    refine congrArg₂ (· * ·) (prod_congr rfl fun b _ => by rw [h1]; rfl) ?_
    rw [← (h5d E hE fun ζ => circ (st_G E.L E.N E.j) (fun b => Ih b (stF_R T φ + ζ) - It b (stF_R T φ)) (fun Z => K Z (stF_R T φ + ζ)) Y).2 T]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [st_circ_equiv τ (stF_tau_adj hj h)]
    refine alg_circ_congr (fun b _ => ?_) fun Z _ _ => ?_
    · rw [h1, h2]; rfl
    · rw [hK]; rfl
theorem stF_vpi_sym (h5d : Spec5d) (hE : E.Ok) (h' : ∀ x : E.Site, st_bk (E.j + 1) (st_act T x) = τ' (st_bk (E.j + 1) x))
    {V V' : E.Pot} (hV : st_SymV T V V') (B : E.Bp) (X : Finset E.Bp) :
    st_vpi E.Γ V' (τ' B) (X.image τ') = stF_th T (st_vpi E.Γ V B X) := by
  classical
  have hj := hE.sc.hj.le
  have e1 : X.image τ' = {τ' B} ↔ X = {B} := by rw [← image_singleton]; exact (image_injective τ'.injective).eq_iff
  have e2 := st_Conn_image τ' (stF_tau_adj hj h') X
  have e3 : (X.image τ').card = X.card := card_image_of_injective _ τ'.injective
  have e4 : τ' B ∈ X.image τ' ↔ B ∈ X := by simp
  have s1 : (univ \ st_bl (τ' B) : Finset E.Site) = (univ \ st_bl B).image (st_act T) := by
    rw [stF_bl_act hj h', image_sdiff (f := st_act T) _ _ (stF_perm T).injective, image_univ_of_surjective (f := st_act T) (stF_perm T).surjective]
  have s2 : ∀ Y : Finset E.Bp, st_sites (Y.image τ') = (st_sites Y).image (st_act T) := fun Y => by
    ext x
    simp only [st_sites, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨a, ha, e⟩
      refine ⟨stF_inv T x, ?_, stF_act_inv T x⟩
      have := h' (stF_inv T x)
      rw [stF_act_inv, ← e] at this
      rwa [← τ'.injective this]
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, hy, (h' y).symm⟩
  have s3 : (X.image τ').erase (τ' B) = (X.erase B).image τ' := (image_erase τ'.injective X B).symm
  have hb := stF_Vb_act hj h' hV B
  unfold st_vpi
  simp only [e1, e2, e3, e4]
  split_ifs
  · rw [map_neg, stF_th_smul, hb, s1, stF_SymV_VX T hV, stF_Cv_R T h5d hE]
  · rw [stF_th_smul, hb, s3, s2, stF_SymV_VX T hV, stF_Cv_R T h5d hE]
  · exact (map_zero _).symm
end maps

theorem st_T_sym (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h3i : Spec3i) (h5d : Spec5d) : SpecT_sym := by
  intro E hE γ T hT hT' V V' K K' aK aK' hV hK
  have hj' := hE.sc.hj.le
  have hj : E.j ≤ E.N := by omega
  obtain ⟨τ, h⟩ := stF_tau_exists hj hT
  obtain ⟨τ', h'⟩ := stF_tau_exists hj' hT'
  have hu := stF_tau_up hj' h h'
  unfold st_oU st_oV st_oK
  have aK0 := stF_K0_adm aK
  have hK0 := stF_SymK0 hK
  generalize st_K0 K = k at aK0 hK0 ⊢
  generalize st_K0 K' = k' at hK0 ⊢
  obtain ⟨-, -, hVh, hIh, h2⟩ := stF_6h h1a h2a h2e h3i h5d hE hT h aK0 hV hK0
  have hU : st_SymV T (st_U E.w E.Γ V k) (st_U E.w E.Γ V' k') :=
    stF_SymV_sub T (stF_EV_sym T h1a h2a h5d hE hVh) (stF_PP_sym T h1a h2a h2e h5d hE hVh)
  have hCs : st_CovInv (E.w + E.Γ) := fun S x y => by
    rw [Matrix.add_apply, Matrix.add_apply, (h2a E hE).2.2.2.1, (h2a E hE).2.2.1]
  have hW : ∀ {A A' : E.Pot}, st_SymV T A A' → ∀ x, st_W (E.w + E.Γ) A' (st_act T x) = stF_th T (st_W (E.w + E.Γ) A x) := fun {A A'} hA x =>
    stF_W_sym T h1a hE hCs hA x (h2e E hE A A x).2.1.1 (stF_dep_mono (h2e E hE A A x).2.2.2.dep (stF_nb_near hE le_rfl x))
  have hVp : st_SymV T (st_Vp E.w E.Γ γ V k) (st_Vp E.w E.Γ γ V' k') := stF_SymV_sub T (stF_SymV_sub T hU (stF_cst_sym hU)) (stF_gN_sym T γ)
  refine ⟨fun x => ?_, hVp, ?_⟩
  · simpa [st_du, sY_Sym.lab, sY_Sym.sg] using hU x one
  have hIt : ∀ b : E.Bk, st_It E.w E.Γ V' k' (τ b) = stF_th T (st_It E.w E.Γ V k b) := stF_I_act hj h hU (hW hU)
  have h3 := stF_M3_sym (E := E) h5d hE h hu hIt hIh h2
  have hItB : ∀ B : E.Bp, st_ItB E.w E.Γ V' k' (τ' B) = stF_th T (st_ItB E.w E.Γ V k B) := fun B => by
    unfold st_ItB
    rw [← image_singleton, stF_pre_act hu, prod_image fun _ _ _ _ e => τ.injective e, map_prod]
    exact prod_congr rfl fun b _ => hIt b
  have h4 : ∀ X, st_K4 E.w E.Γ V' k' (X.image τ') = stF_th T (st_K4 E.w E.Γ V k X) :=
    stF_Rp_sym hj' h' hItB (fun X _ => h3 X) (stF_vpi_sym h5d hE h' hVh)
  have h5 : ∀ X, st_K5 E.w E.Γ V' k' (X.image τ') = stF_th T (st_K5 E.w E.Γ V k X) :=
    stF_circ_sym hj' h' (fun B => by rw [hItB, stF_I_act hj' h' hU (hW hU), map_sub]) fun X _ => h4 X
  have hKt : ∀ X, st_Kt E.w E.Γ γ V' k' (X.image τ') = stF_th T (st_Kt E.w E.Γ γ V k X) := fun X => by
    funext φ
    have e1 : st_VX (st_cst (st_U E.w E.Γ V' k') + st_gN γ) (st_sites (X.image τ')) =
        stF_th T (st_VX (st_cst (st_U E.w E.Γ V k) + st_gN γ) (st_sites X)) := by
      rw [st_VX_sites hj', st_VX_sites hj', sum_image fun _ _ _ _ e => τ'.injective e, map_sum]
      exact sum_congr rfl fun B _ => stF_Vb_act hj' h' (stF_SymV_add (stF_cst_sym hU) (stF_gN_sym T γ)) B
    unfold st_Kt
    rw [e1, h5]; rfl
  have hD : ∀ B : E.Bp, st_DD E.w E.Γ γ V' k' (τ' B) = stF_th T (st_DD E.w E.Γ γ V k B) := fun B => by
    funext φ
    unfold st_DD
    rw [stF_Vb_act hj' h' hVp, stF_WB_act hj' h' (hW hU), stF_WB_act hj' h' (hW hVp)]; rfl
  exact (stF_SymK_iff hj' h' _ _).2 fun X _ => stF_circ_sym hj' h' hD (fun X _ => hKt X) X
end Rg
