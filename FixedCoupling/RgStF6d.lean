import FixedCoupling.RgStF6c
/-! # Package 6: 6h, `Q`, `K⁽¹⁾`, `K⁽²⁾` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section blk
variable {L N i : ℕ} [NeZero L] {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N i)}
theorem stF_bl_act (hi : i ≤ N) (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) (b : st_Blk L N i) :
    st_bl (τ b) = (st_bl b).image (st_act T) := by
  ext x
  rw [st_mem_bl hi, mem_image]
  constructor
  · intro hx
    refine ⟨stF_inv T x, (st_mem_bl hi).2 (τ.injective ?_), stF_act_inv T x⟩
    rw [← h, stF_act_inv, hx]
  · rintro ⟨y, hy, rfl⟩; rw [h, (st_mem_bl hi).1 hy]
theorem stF_Vb_act (hi : i ≤ N) (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) {V V' : st_Pot L N}
    (hV : st_SymV T V V') (b : st_Blk L N i) : st_Vb V' (τ b) = stF_th T (st_Vb V b) := by
  rw [st_Vb, stF_bl_act hi h, stF_SymV_VX T hV]; rfl
theorem stF_WB_act (hi : i ≤ N) (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) {w : st_Cov L N} {V V' : st_Pot L N}
    (hW : ∀ x, st_W w V' (st_act T x) = stF_th T (st_W w V x)) (b : st_Blk L N i) : st_WB w V' (τ b) = stF_th T (st_WB w V b) := by
  rw [st_WB, stF_bl_act hi h, sum_image (g := st_act T) fun _ _ _ _ e => (stF_perm T).injective e, st_WB, map_sum]
  exact sum_congr rfl fun x _ => hW x
theorem stF_I_act (hi : i ≤ N) (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) {w : st_Cov L N} {V V' : st_Pot L N}
    (hV : st_SymV T V V') (hW : ∀ x, st_W w V' (st_act T x) = stF_th T (st_W w V x)) (b : st_Blk L N i) :
    st_I w V' (τ b) = stF_th T (st_I w V b) := by
  funext φ
  have a := congrFun (stF_Vb_act hi h hV b) φ
  have c := congrFun (stF_WB_act hi h hW b) φ
  simp only [st_I, a, c]; rfl
theorem stF_KI_act (hi : i ≤ N) (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) {w : st_Cov L N} {V V' : st_Pot L N}
    {K K' : st_Act L N i} (hI : ∀ b : st_Blk L N i, st_I w V' (τ b) = stF_th T (st_I w V b)) (hK : st_SymK T K K')
    {X : Finset (st_Blk L N i)} (hX : Conn (st_G L N i) X) : st_KI w V' K' (X.image τ) = stF_th T (st_KI w V K X) := by
  funext φ
  have a := hK X hX φ
  rw [stF_tau_X hi h] at a
  simp only [st_KI, a, prod_image fun _ _ _ _ e => τ.injective e, hI]; rfl
end blk

/-- Sums over images. -/
theorem stF_sum_image {α A : Type*} [DecidableEq α] [Fintype α] [AddCommMonoid A] (τ : Equiv.Perm α) (p q : Finset α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ X, p (X.image τ) ↔ q X) (f g : Finset α → A) (hf : ∀ X, q X → f (X.image τ) = g X) :
    ∑ X ∈ univ.filter p, f X = ∑ X ∈ univ.filter q, g X := by
  symm
  refine sum_nbij' (fun X => X.image τ) (fun X => X.image τ.symm) ?_ ?_ ?_ ?_ ?_
  · intro X hX; simp only [mem_filter, mem_univ, true_and] at hX ⊢; exact (h X).2 hX
  · intro X hX; simp only [mem_filter, mem_univ, true_and] at hX ⊢
    refine (h _).1 ?_
    rwa [image_image, show (τ : α → α) ∘ τ.symm = id by funext b; simp, image_id]
  · intro X _; simp [image_image]
  · intro X _; simp [image_image]
  · intro X hX; simp only [mem_filter, mem_univ, true_and] at hX; exact (hf X hX).symm

section Q
variable {E : st_Env} {T : sY_Sym 4} {τ : Equiv.Perm E.Bk}
theorem stF_LocX_sym (h3i : Spec3i) (hE : E.Ok) (hT : st_pres E.L E.N E.j T) (h : ∀ x : E.Site, st_bk E.j (st_act T x) = τ (st_bk E.j x))
    (hr : ∀ (V : E.Pot) (b : E.Bk), st_Reg (st_I E.w V b) (st_nb 15 b)) {V V' : E.Pot} {K K' : E.Act}
    (hI : ∀ b, st_I E.w V' (τ b) = stF_th T (st_I E.w V b)) (aK : st_Adm K) (hK : st_SymK T K K') {X : Finset E.Bk} (hX : Small E.G X) :
    st_SymV T (st_LocX X (st_KI E.w V K X)) (st_LocX (X.image τ) (st_KI E.w V' K' (X.image τ))) := by
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  have g : st_Germ (st_KI E.w V K X) (st_sq X) := stF_KI_germ (stF_adm_reg aK hX.1) fun b hb => stF_Reg_mono (hr V b) (stF_nb_sq hb)
  have := (h3i E hE T hT X hX (st_KI E.w V K X) (st_KI E.w V' K' (X.image τ)) g fun φ => congrFun (stF_KI_act hj h hI hK hX.1) φ).2.2
  rwa [stF_tau_X hj h] at this
theorem stF_Q_sym (h3i : Spec3i) (hE : E.Ok) (hT : st_pres E.L E.N E.j T) (h : ∀ x : E.Site, st_bk E.j (st_act T x) = τ (st_bk E.j x))
    (hr : ∀ (V : E.Pot) (b : E.Bk), st_Reg (st_I E.w V b) (st_nb 15 b)) {V V' : E.Pot} {K K' : E.Act}
    (hI : ∀ b, st_I E.w V' (τ b) = stF_th T (st_I E.w V b)) (aK : st_Adm K) (hK : st_SymK T K K') : st_SymV T (st_Q E.w V K) (st_Q E.w V' K') := by
  classical
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  have hs := st_Small_image τ (stF_tau_adj hj h)
  intro x S
  unfold st_Q
  simp only [Finset.sum_apply, mul_sum]
  exact stF_sum_image τ _ _ hs _ _ fun X hX => stF_LocX_sym h3i hE hT h hr hI aK hK hX x S
theorem stF_J_sym (h3i : Spec3i) (hE : E.Ok) (hT : st_pres E.L E.N E.j T) (h : ∀ x : E.Site, st_bk E.j (st_act T x) = τ (st_bk E.j x))
    (hr : ∀ (V : E.Pot) (b : E.Bk), st_Reg (st_I E.w V b) (st_nb 15 b)) {V V' : E.Pot} {K K' : E.Act}
    (hI : ∀ b, st_I E.w V' (τ b) = stF_th T (st_I E.w V b)) (aK : st_Adm K) (hK : st_SymK T K K') (b : E.Bk) (X : Finset E.Bk) :
    st_J E.w V' K' (τ b) (X.image τ) = stF_th T (st_J E.w V K b X) := by
  classical
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  have hs := st_Small_image τ (stF_tau_adj hj h)
  have m : ∀ (X : Finset E.Bk) b, τ b ∈ X.image τ ↔ b ∈ X := fun X b => by simp
  have e1 : ∀ X : Finset E.Bk, X.image τ = {τ b} ↔ X = {b} := fun X => by
    rw [← image_singleton]; exact (image_injective τ.injective).eq_iff
  have key : ∀ X : Finset E.Bk, Small E.G X → st_Vb (st_LocX (X.image τ) (st_KI E.w V' K' (X.image τ))) (τ b) =
      stF_th T (st_Vb (st_LocX X (st_KI E.w V K X)) b) := fun X hX =>
    stF_Vb_act hj h (stF_LocX_sym h3i hE hT h hr hI aK hK hX) b
  unfold st_J
  simp only [e1, hs, m]
  split_ifs with h1 h2
  · rw [map_neg, map_sum]
    refine congrArg Neg.neg ?_
    exact stF_sum_image τ _ _ (fun X => by rw [hs, m, ne_eq, ne_eq, e1]) _ _ fun X hX => key X hX.1
  · exact key X h2.1
  · exact (map_zero _).symm
theorem stF_SymK_iff {L N i : ℕ} [NeZero L] {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N i)} (hi : i ≤ N)
    (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) (K K' : st_Act L N i) :
    st_SymK T K K' ↔ ∀ X, Conn (st_G L N i) X → K' (X.image τ) = stF_th T (K X) :=
  ⟨fun hK X hX => by funext φ; have := hK X hX φ; rwa [stF_tau_X hi h] at this,
    fun hK X hX φ => by rw [stF_tau_X hi h, hK X hX]; rfl⟩
/-- `Rp` and `circ` of symmetric arguments. -/
theorem stF_Rp_sym {L N i : ℕ} [NeZero L] {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N i)} (hi : i ≤ N)
    (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) {I I' : st_Blk L N i → st_Fn L N} {K K' : st_Act L N i}
    {J J' : st_Blk L N i → Finset (st_Blk L N i) → st_Fn L N} (hI : ∀ b, I' (τ b) = stF_th T (I b))
    (hK : ∀ X, Conn (st_G L N i) X → K' (X.image τ) = stF_th T (K X)) (hJ : ∀ b X, J' (τ b) (X.image τ) = stF_th T (J b X)) (X) :
    alg_Rp (st_G L N i) (Small (st_G L N i)) univ I' K' J' (X.image τ) = stF_th T (alg_Rp (st_G L N i) (Small (st_G L N i)) univ I K J X) := by
  have hu : (univ : Finset (st_Blk L N i)) = univ.image τ := (image_univ_of_surjective τ.surjective).symm
  conv_lhs => rw [hu]
  rw [st_Rp_equiv τ (stF_tau_adj hi h), ← st_Rp_map, funext hI]
  exact st_Rp_congr hK (fun W _ b _ => hJ b W) X
theorem stF_circ_sym {L N i : ℕ} [NeZero L] {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N i)} (hi : i ≤ N)
    (h : ∀ x : norm_Site 4 (L ^ N), st_bk i (st_act T x) = τ (st_bk i x)) {I I' : st_Blk L N i → st_Fn L N} {K K' : st_Act L N i}
    (hI : ∀ b, I' (τ b) = stF_th T (I b))
    (hK : ∀ X, Conn (st_G L N i) X → K' (X.image τ) = stF_th T (K X)) (X) :
    circ (st_G L N i) I' K' (X.image τ) = stF_th T (circ (st_G L N i) I K X) := by
  rw [st_circ_equiv τ (stF_tau_adj hi h), ← st_circ_map]
  exact alg_circ_congr (fun b _ => hI b) fun W _ hW => hK W hW
end Q

/-- What 6h says, with functions of the field instead of values. -/
theorem stF_6h (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h3i : Spec3i) (_h5d : Spec5d) {E : st_Env} (hE : E.Ok) {T : sY_Sym 4}
    {τ : Equiv.Perm E.Bk} (hT : st_pres E.L E.N E.j T) (h : ∀ x : E.Site, st_bk E.j (st_act T x) = τ (st_bk E.j x))
    {V V' : E.Pot} {K K' : E.Act} (aK : st_Adm K) (hV : st_SymV T V V') (hK : st_SymK T K K') :
    st_SymV T (st_Q E.w V K) (st_Q E.w V' K') ∧ (∀ b, st_I E.w V' (τ b) = stF_th T (st_I E.w V b)) ∧ st_SymV T (st_Vh E.w V K) (st_Vh E.w V' K') ∧
    (∀ b, st_I E.w (st_Vh E.w V' K') (τ b) = stF_th T (st_I E.w (st_Vh E.w V K) b)) ∧
    ∀ X, st_K2 E.w V' K' (X.image τ) = stF_th T (st_K2 E.w V K X) := by
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  have hr := stF_Iw_reg h1a h2e hE
  have hW : ∀ {A A' : E.Pot}, st_SymV T A A' → ∀ x, st_W E.w A' (st_act T x) = stF_th T (st_W E.w A x) := fun {A A'} hA x =>
    stF_W_sym T h1a hE (h2a E hE).2.2.2.1 hA x (h2e E hE A A x).1.1 (stF_dep_mono (h2e E hE A A x).2.2.1.dep (stF_nbj_near hE x))
  have hI := stF_I_act hj h (w := E.w) hV (hW hV)
  have hQ := stF_Q_sym h3i hE hT h hr hI aK hK
  have hVh : st_SymV T (st_Vh E.w V K) (st_Vh E.w V' K') := stF_SymV_sub T hV hQ
  have hIh := stF_I_act hj h (w := E.w) hVh (hW hVh)
  refine ⟨hQ, hI, hVh, hIh, fun X => stF_circ_sym hj h (fun b => ?_) (fun X _ => ?_) X⟩
  · rw [hI, hIh, map_sub]
  · exact stF_Rp_sym hj h hI ((stF_SymK_iff hj h K K').1 hK) (stF_J_sym h3i hE hT h hr hI aK hK) X

theorem st_6h (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h3i : Spec3i) (h5d : Spec5d) : Spec6h := by
  intro E hE T hT V V' K K' aK aK' hV hK
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  obtain ⟨τ, h⟩ := stF_tau_exists hj hT
  obtain ⟨hQ, -, -, -, h2⟩ := stF_6h h1a h2a h2e h3i h5d hE hT h aK hV hK
  have hCs : st_CovInv (E.w + E.Γ) := fun S x y => by
    rw [Matrix.add_apply, Matrix.add_apply, (h2a E hE).2.2.2.1, (h2a E hE).2.2.1]
  refine ⟨fun x φ => ?_, fun x φ => ?_, stF_PP_sym T h1a h2a h2e h5d hE hV, stF_EV_sym T h1a h2a h5d hE hV, hQ, stF_gN_sym T 1,
    (stF_SymK_iff hj h _ _).2 fun X _ => h2 X⟩
  · exact congrFun (stF_W_sym T h1a hE (h2a E hE).2.2.2.1 hV x (h2e E hE V V x).1.1
      (stF_dep_mono (h2e E hE V V x).2.2.1.dep (stF_nbj_near hE x))) φ
  · exact congrFun (stF_W_sym T h1a hE hCs hV x (h2e E hE V V x).2.1.1
      (stF_dep_mono (h2e E hE V V x).2.2.2.dep (stF_nb_near hE le_rfl x))) φ
end Rg
