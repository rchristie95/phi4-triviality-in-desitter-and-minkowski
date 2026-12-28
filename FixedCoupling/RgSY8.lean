import FixedCoupling.RgSY7

/-!
**Lemma 2 (d)** of `t1_t7_localisation.md` and the paragraph "Symmetric activities": `Loc` commutes with
lattice symmetries; for an invariant function only `1, φ², φ⁴, φΔφ, ∑_μ g_{μμ}` occur.

DIFFERENCE FROM THE TEXT. A symmetry is a signed permutation of the coordinates with a translation.
`F` is a function of the fields on `Y` and is transported to fields on `Y'`, `T Y ⊆ Y'`. The last
theorem is for one function `F` and one set `X`, invariant under reflections and exchanges of the
coordinates; the sum over the small `X` that contain a block, `Q(b)` of the text, is not formed.
-/

open Finset

namespace Rg
open sY_Idx

variable {d : ℕ} {Y Y' : Finset (sY_Site d)}

/-- A symmetry of the lattice: a signed permutation of the coordinates and a translation. -/
structure sY_Sym (d : ℕ) where
  σ : Equiv.Perm (Fin d)
  ε : Fin d → ℤ
  hε : ∀ i, ε i = 1 ∨ ε i = -1
  t : sY_Site d

namespace sY_Sym
variable (T : sY_Sym d)

/-- The action on sites. -/
def act (x : sY_Site d) : sY_Site d := fun i => T.ε i * x (T.σ.symm i) + T.t i

lemma act_add (x : sY_Site d) (μ : Fin d) :
    T.act (x + sY_e μ) = T.act x + T.ε (T.σ μ) • sY_e (T.σ μ) := by
  ext i
  simp only [act, sY_e, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Equiv.symm_apply_eq, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma act_sub (x : sY_Site d) (μ : Fin d) :
    T.act (x - sY_e μ) = T.act x - T.ε (T.σ μ) • sY_e (T.σ μ) := by
  ext i
  simp only [act, sY_e, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, Equiv.symm_apply_eq, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma act_inj : Function.Injective T.act := by
  intro x y h
  ext i
  have := congrFun h (T.σ i)
  simp only [act, Equiv.symm_apply_apply] at this
  rcases T.hε (T.σ i) with e | e <;> rw [e] at this <;> linarith

/-- The sign that goes with a direction. -/
noncomputable def s (μ : Fin d) : ℝ := T.ε (T.σ μ)

lemma s_sq (μ : Fin d) : T.s μ * T.s μ = 1 := by
  unfold s; rcases T.hε (T.σ μ) with e | e <;> rw [e] <;> norm_num

lemma D_act (μ : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_D μ (fun y => f (T.act y)) x = T.s μ * sY_D (T.σ μ) f (T.act x) := by
  unfold sY_D s; beta_reduce; rw [T.act_add, T.act_sub]
  rcases T.hε (T.σ μ) with e | e <;> rw [e]
  · simp
  · simp only [neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg]; push_cast; ring

lemma L_act (μ : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_L μ (fun y => f (T.act y)) x = sY_L (T.σ μ) f (T.act x) := by
  unfold sY_L; beta_reduce; rw [T.act_add, T.act_sub]
  rcases T.hε (T.σ μ) with e | e <;> rw [e]
  · simp
  · simp only [neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg]; ring

end sY_Sym

/-- The unordered pair of two directions. -/
def sY_sP (μ ν : Fin d) : sY_Pr d :=
  if h : μ ≤ ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), (not_le.1 h).le⟩

lemma sY_sP_eq {a b c e : Fin d} (h : sY_sP a b = sY_sP c e) : (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  unfold sY_sP at h
  split_ifs at h <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at h <;> tauto

lemma sY_sP_self (p : sY_Pr d) : sY_sP p.1.1 p.1.2 = p := by simp [sY_sP, p.2]

lemma sY_DD_comm (μ ν : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_DD μ ν f x = sY_DD ν μ f x := by
  unfold sY_DD
  by_cases h : μ = ν
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have e1 : x + sY_e ν + sY_e μ = x + sY_e μ + sY_e ν := by abel
    have e2 : x + sY_e ν - sY_e μ = x - sY_e μ + sY_e ν := by abel
    have e3 : x - sY_e ν + sY_e μ = x + sY_e μ - sY_e ν := by abel
    have e4 : x - sY_e ν - sY_e μ = x - sY_e μ - sY_e ν := by abel
    simp only [sY_D, e1, e2, e3, e4]; ring

lemma sY_mon_dd (μ ν : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_mon (dd (sY_sP μ ν)) f x = f x * sY_DD μ ν f x := by
  unfold sY_sP; split_ifs
  · rfl
  · simp only [sY_mon]; rw [sY_DD_comm]

lemma sY_mon_gg (μ ν : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_mon (gg (sY_sP μ ν)) f x = if μ = ν then
      ((f (x + sY_e μ) - f x) ^ 2 + (f (x - sY_e μ) - f x) ^ 2) / 2
      else sY_D μ f x * sY_D ν f x := by
  unfold sY_sP; split_ifs with h h' h'
  · simp only [sY_mon, h', ite_true]
  · simp only [sY_mon, h', ite_false]
  · exact absurd h'.le h
  · simp only [sY_mon, Ne.symm h', ite_false]; ring

namespace sY_Sym
variable (T : sY_Sym d)

/-- The action on the labels of the monomials. -/
def lab : sY_Idx d → sY_Idx d
  | one => one | two => two | four => four
  | d1 μ => d1 (T.σ μ)
  | dd p => dd (sY_sP (T.σ p.1.1) (T.σ p.1.2))
  | gg p => gg (sY_sP (T.σ p.1.1) (T.σ p.1.2))

/-- The sign of a monomial under the symmetry. -/
noncomputable def sg : sY_Idx d → ℝ
  | d1 μ => T.s μ
  | dd p => T.s p.1.1 * T.s p.1.2
  | gg p => T.s p.1.1 * T.s p.1.2
  | _ => 1

lemma lab_inj : Function.Injective T.lab := by
  have key : ∀ p q : sY_Pr d, sY_sP (T.σ p.1.1) (T.σ p.1.2) = sY_sP (T.σ q.1.1) (T.σ q.1.2) → p = q := by
    intro p q h
    have h1 := p.2
    have h2 := q.2
    rcases sY_sP_eq h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Subtype.ext (Prod.ext (T.σ.injective a) (T.σ.injective b))
    · have a := T.σ.injective a
      have b := T.σ.injective b
      rw [a, b] at h1
      have := le_antisymm h1 h2
      exact Subtype.ext (Prod.ext (a.trans this) (b.trans this.symm))
  intro S S' h
  cases S <;> cases S' <;> simp only [lab, reduceCtorEq, d1.injEq, dd.injEq, gg.injEq] at h ⊢
  · exact T.σ.injective h
  · exact key _ _ h
  · exact key _ _ h

/-- Transport of the monomials: each goes to a monomial, up to a sign. -/
theorem mon_act (S : sY_Idx d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_mon S (fun y => f (T.act y)) x = T.sg S * sY_mon (T.lab S) f (T.act x) := by
  cases S with
  | one => simp [sY_mon, sg, lab]
  | two => simp [sY_mon, sg, lab]
  | four => simp [sY_mon, sg, lab]
  | d1 μ => simp only [sY_mon, sg, lab, T.D_act]; ring
  | dd p =>
    simp only [lab, sg, sY_mon_dd]
    simp only [sY_mon, sY_DD, T.σ.injective.eq_iff]
    split_ifs with h
    · rw [h, T.s_sq, T.L_act]; ring
    · have : sY_D p.1.2 (fun y => f (T.act y)) =
          fun y => (fun y => T.s p.1.2 * sY_D (T.σ p.1.2) f y) (T.act y) := by
        ext y; exact T.D_act _ _ _
      rw [this, T.D_act p.1.1 (fun y => T.s p.1.2 * sY_D (T.σ p.1.2) f y) x]
      have e : ∀ (c : ℝ) (g : sY_Site d → ℝ) μ y, sY_D μ (fun y => c * g y) y = c * sY_D μ g y :=
        fun c g μ y => by simp only [sY_D]; ring
      rw [e]; ring
  | gg p =>
    simp only [lab, sg, sY_mon_gg]
    simp only [sY_mon, T.σ.injective.eq_iff]
    split_ifs with h
    · rw [h, T.s_sq, T.act_add, T.act_sub]
      rcases T.hε (T.σ p.1.2) with e | e <;> rw [e]
      · simp
      · simp only [neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    · rw [T.D_act, T.D_act]; ring

/-- The transported coefficients. -/
noncomputable def coe (c : sY_Idx d → ℝ) (S' : sY_Idx d) : ℝ :=
  ∑ S, if T.lab S = S' then T.sg S * c S else 0

lemma coe_lab (c : sY_Idx d → ℝ) (S : sY_Idx d) : T.coe c (T.lab S) = T.sg S * c S := by
  unfold coe
  rw [Finset.sum_eq_single S]
  · simp
  · intro S' _ h; simp [T.lab_inj.ne h]
  · simp

/-- The pull-back of a field on `Y'` to `Y`. -/
noncomputable def pull (Y Y' : Finset (sY_Site d)) : (Y' → ℝ) →L[ℝ] (Y → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ y => sY_ext Y' φ (T.act y)
      map_add' := fun φ ψ => by ext y; simp
      map_smul' := fun t φ => by ext y; simp }

lemma pull_apply (φ : Y' → ℝ) (y : Y) : T.pull Y Y' φ y = sY_ext Y' φ (T.act y) := rfl

/-- The transported function: `(T F)(φ) = F(φ ∘ T)`. -/
noncomputable def tr (Y' : Finset (sY_Site d)) (F : (Y → ℝ) → ℝ) : (Y' → ℝ) → ℝ :=
  F ∘ T.pull Y Y'

/-- The origin that is moved along. -/
noncomputable def mv (z : Fin d → ℝ) : Fin d → ℝ := fun i => T.ε i * z (T.σ.symm i) + T.t i

lemma u_mv (z : Fin d → ℝ) (i : Fin d) (x : sY_Site d) :
    sY_u (T.mv z) i (T.act x) = T.ε i * sY_u z (T.σ.symm i) x := by
  simp only [sY_u, mv, act]; push_cast; ring

end sY_Sym

lemma sY_near_map (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y') {x : sY_Site d} (h : sY_Near Y x) :
    sY_Near Y' (T.act x) := by
  intro a ha
  let b : sY_Site d := fun i => T.ε (T.σ i) * (a (T.σ i) - T.t (T.σ i))
  have hsq : ∀ i, T.ε i * T.ε i = 1 := fun i => by rcases T.hε i with e | e <;> rw [e] <;> norm_num
  have hb : T.act b = a := by
    ext i; simp only [sY_Sym.act, b, Equiv.apply_symm_apply]
    linear_combination (a i - T.t i) * hsq i
  rw [← hb]
  refine hT _ (h b fun i => ?_)
  have := ha (T.σ i)
  rw [← hb] at this
  simp only [sY_Sym.act, Equiv.symm_apply_apply] at this
  rcases T.hε (T.σ i) with e | e <;> rw [e] at this
  · convert this using 2; ring
  · rw [← abs_neg]; convert this using 2; ring

lemma sY_mon_near {x : sY_Site d} (h : sY_Near Y x) {f g : sY_Site d → ℝ} (hf : ∀ y ∈ Y, f y = g y)
    (S : sY_Idx d) : sY_mon S f x = sY_mon S g x := by
  obtain ⟨h0, h1, h2, h3⟩ := sY_near_mem h
  cases S with
  | one => rfl
  | two => simp only [sY_mon, hf _ h0]
  | four => simp only [sY_mon, hf _ h0]
  | d1 μ => simp only [sY_mon, sY_D, hf _ h0, hf _ (h1 _), hf _ (h2 _)]
  | dd p =>
    simp only [sY_mon, sY_DD]
    split_ifs with e
    · simp only [sY_L, hf _ h0, hf _ (h1 _), hf _ (h2 _)]
    · obtain ⟨a, b, c, e⟩ := h3 _ _ e
      simp only [sY_D, hf _ h0, hf _ a, hf _ b, hf _ c, hf _ e]
  | gg p => simp only [sY_mon, sY_D, hf _ h0, hf _ (h1 _), hf _ (h2 _)]

/-- Transport maps the elements of `V` to elements of `V`. -/
theorem sY_tr_G (T : sY_Sym d) {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x)
    (c : sY_Idx d → ℝ) :
    T.tr Y' (sY_G Y X c) = sY_G Y' (X.image T.act) (T.coe c) := by
  ext φ
  simp only [sY_Sym.tr, Function.comp, sY_G]
  rw [Finset.sum_image fun a _ b _ h => T.act_inj h]
  refine Finset.sum_congr rfl fun x hx => ?_
  have e : ∀ S, sY_mon S (sY_ext Y (T.pull Y Y' φ)) x =
      T.sg S * sY_mon (T.lab S) (sY_ext Y' φ) (T.act x) := fun S => by
    rw [← T.mon_act]
    refine sY_mon_near (hX x hx) (fun y hy => ?_) S
    simp [sY_ext, hy, T.pull_apply]
  simp only [e, sY_Sym.coe, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single (T.lab S)]
  · simp; ring
  · intro S' _ h; simp [h.symm]
  · simp

lemma sY_pull_res (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y') (f : sY_Site d → ℝ) :
    T.pull Y Y' (sY_res Y' f) = sY_res Y fun x => f (T.act x) := by
  ext y; rw [T.pull_apply, sY_ext_res _ (hT _ y.2)]; rfl

lemma sY_tr_contDiff (T : sY_Sym d) {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) :
    ContDiff ℝ 4 (T.tr Y' F) := hF.comp (T.pull Y Y').contDiff

lemma sY_tr_even (T : sY_Sym d) {F : (Y → ℝ) → ℝ} (eF : ∀ φ, F (-φ) = F φ) (φ : Y' → ℝ) :
    T.tr Y' F (-φ) = T.tr Y' F φ := by simp [sY_Sym.tr, eF]

lemma sY_tr_B (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y') {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F)
    (v w : sY_Site d → ℝ) :
    sY_B (T.tr Y' F) v w = sY_B F (fun x => v (T.act x)) (fun x => w (T.act x)) := by
  unfold sY_B sY_Sym.tr
  rw [(T.pull Y Y').iteratedFDeriv_comp_right hF 0 (by norm_num)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  congr 1; ext1 i; fin_cases i
  · exact sY_pull_res T hT v
  · exact sY_pull_res T hT w

lemma sY_tr_Q (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y') {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) :
    sY_Q (T.tr Y' F) = sY_Q F := by
  unfold sY_Q sY_Sym.tr
  rw [(T.pull Y Y').iteratedFDeriv_comp_right hF 0 (by norm_num)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  congr 1; ext1 i; exact sY_pull_res T hT 1

lemma sY_B_smul (F : (Y → ℝ) → ℝ) (a b : ℝ) (v w : sY_Site d → ℝ) :
    sY_B F (fun x => a * v x) (fun x => b * w x) = a * b * sY_B F v w := by
  simp only [sY_B, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show sY_res Y (fun x => a * v x) = a • sY_res Y v from rfl,
    show sY_res Y (fun x => b * w x) = b • sY_res Y w from rfl]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring

lemma sY_same_tr (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y') {F G : (Y → ℝ) → ℝ}
    (hF : ContDiff ℝ 4 F) (hG : ContDiff ℝ 4 G) {z : Fin d → ℝ} (h : sY_Same z F G) :
    sY_Same (T.mv z) (T.tr Y' F) (T.tr Y' G) := by
  have e1 : ∀ F : (Y → ℝ) → ℝ, ∀ v, sY_B F v (fun _ => 1) = sY_B F v 1 := fun F v => rfl
  have b1 : ∀ (F : (Y → ℝ) → ℝ) a v, sY_B F (fun x => a * v x) (fun _ => 1) = a * sY_B F v 1 :=
    fun F a v => by simpa using sY_B_smul F a 1 v 1
  refine ⟨by simp [sY_Sym.tr, h.h0], by rw [sY_tr_Q T hT hF, sY_tr_Q T hT hG, h.h4], ?_, fun μ => ?_,
    fun μ ν => ?_, fun μ ν => ?_⟩
  · rw [sY_tr_B T hT hF, sY_tr_B T hT hG]; exact h.h1
  · rw [sY_tr_B T hT hF, sY_tr_B T hT hG]
    simp only [T.u_mv, Pi.one_apply]
    rw [b1, b1, h.hu]
  · rw [sY_tr_B T hT hF, sY_tr_B T hT hG]
    simp only [Pi.mul_apply, T.u_mv, Pi.one_apply]
    have : ∀ x, (T.ε μ : ℝ) * sY_u z (T.σ.symm μ) x * (T.ε ν * sY_u z (T.σ.symm ν) x) =
        (T.ε μ * T.ε ν) * (sY_u z (T.σ.symm μ) * sY_u z (T.σ.symm ν)) x := fun x => by
      simp only [Pi.mul_apply]; ring
    simp only [this]
    rw [b1, b1, h.hs]
  · rw [sY_tr_B T hT hF, sY_tr_B T hT hG]
    simp only [T.u_mv]
    rw [sY_B_smul, sY_B_smul, h.ht]

/-- **Lemma 2 (d)**: the localisation of the transported function on the transported set is the
transported localisation. -/
theorem sY_loc_tr (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y') {X : Finset (sY_Site d)}
    (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty) {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F)
    (eF : ∀ φ, F (-φ) = F φ) : sY_loc (X.image T.act) (T.tr Y' F) = T.coe (sY_loc X F) := by
  have hX' : ∀ x ∈ X.image T.act, sY_Near Y' x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact sY_near_map T hT (hX y hy)
  symm
  rw [← sY_loc_iff hX' (h0.image _) (sY_tr_contDiff T hF) (sY_tr_even T eF), sY_IsLoc, ← sY_tr_G T hX]
  have hG := sY_G_contDiff (Y := Y) X (sY_loc X F) (n := 4)
  have eG := sY_G_even (Y := Y) X (sY_loc X F)
  have h := (sY_pair_iff hF hG eF eG 0).1 ((sY_loc_iff hX h0 hF eF _).2 rfl)
  exact (sY_pair_iff (sY_tr_contDiff T hF) (sY_tr_contDiff T hG) (sY_tr_even T eF) (sY_tr_even T eG)
    (T.mv 0)).2 (sY_same_tr T hT hF hG h)

/-- Invariant functions have invariant coefficients. -/
theorem sY_loc_inv (T : sY_Sym d) (hT : ∀ y ∈ Y, T.act y ∈ Y) {X : Finset (sY_Site d)}
    (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty) {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F)
    (eF : ∀ φ, F (-φ) = F φ) (iX : X.image T.act = X) (iF : T.tr Y F = F) (S : sY_Idx d) :
    sY_loc X F (T.lab S) = T.sg S * sY_loc X F S := by
  have := sY_loc_tr T hT hX h0 hF eF
  rw [iX, iF] at this
  conv_lhs => rw [this, T.coe_lab]

/-- `X`, `Y` and `F` are invariant under `T`. -/
def sY_Inv (T : sY_Sym d) (X : Finset (sY_Site d)) (F : (Y → ℝ) → ℝ) : Prop :=
  (∀ y ∈ Y, T.act y ∈ Y) ∧ X.image T.act = X ∧ T.tr Y F = F

/-- **Symmetric activities.** If `X` and `F` are invariant under a reflection of each coordinate and
under an exchange of any two coordinates (each with some translation, e.g. in the centre of a
block), then `Loc_X F` is a combination of `1`, `φ²`, `φ⁴`, `φ Δ φ` and `∑_μ g_{μμ}`. -/
theorem sY_loc_symmetric {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (eF : ∀ φ, F (-φ) = F φ)
    (hr : ∀ μ, ∃ T : sY_Sym d, T.σ = 1 ∧ (∀ i, T.ε i = if i = μ then -1 else 1) ∧ sY_Inv T X F)
    (hp : ∀ μ ν, ∃ T : sY_Sym d, T.σ = Equiv.swap μ ν ∧ (∀ i, T.ε i = 1) ∧ sY_Inv T X F) :
    ∃ a b : ℝ, ∀ φ, sY_G Y X (sY_loc X F) φ = ∑ x ∈ X, (sY_loc X F one +
      sY_loc X F two * sY_ext Y φ x ^ 2 + sY_loc X F four * sY_ext Y φ x ^ 4 +
      a * (sY_ext Y φ x * ∑ μ, sY_L μ (sY_ext Y φ) x) +
      b * ∑ μ, ((sY_ext Y φ (x + sY_e μ) - sY_ext Y φ x) ^ 2 +
        (sY_ext Y φ (x - sY_e μ) - sY_ext Y φ x) ^ 2) / 2) := by
  set c := sY_loc X F with hc
  have h1 : ∀ μ, c (d1 μ) = 0 := fun μ => by
    obtain ⟨T, hσ, hε, i1, i2, i3⟩ := hr μ
    have := sY_loc_inv T i1 hX h0 hF eF i2 i3 (d1 μ)
    simp only [sY_Sym.lab, sY_Sym.sg, sY_Sym.s, hσ, hε, Equiv.Perm.one_apply] at this
    simp at this; linarith
  have h2 : ∀ p : sY_Pr d, p.1.1 ≠ p.1.2 → c (dd p) = 0 ∧ c (gg p) = 0 := fun p hne => by
    obtain ⟨T, hσ, hε, i1, i2, i3⟩ := hr p.1.1
    have a := sY_loc_inv T i1 hX h0 hF eF i2 i3 (dd p)
    have b := sY_loc_inv T i1 hX h0 hF eF i2 i3 (gg p)
    simp only [sY_Sym.lab, sY_Sym.sg, sY_Sym.s, hσ, hε, Equiv.Perm.one_apply, sY_sP_self] at a b
    simp [hne.symm] at a b; constructor <;> linarith
  have h3 : ∀ μ ν, c (dd (sY_sP μ μ)) = c (dd (sY_sP ν ν)) ∧ c (gg (sY_sP μ μ)) = c (gg (sY_sP ν ν)) :=
    fun μ ν => by
    obtain ⟨T, hσ, hε, i1, i2, i3⟩ := hp ν μ
    have a := sY_loc_inv T i1 hX h0 hF eF i2 i3 (dd (sY_sP ν ν))
    have b := sY_loc_inv T i1 hX h0 hF eF i2 i3 (gg (sY_sP ν ν))
    have e : (sY_sP ν ν).1 = (ν, ν) := by simp [sY_sP]
    simp only [sY_Sym.lab, sY_Sym.sg, sY_Sym.s, hσ, hε, e, Equiv.swap_apply_left] at a b
    simp at a b; exact ⟨a, b⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ μ, c (dd (sY_sP μ μ)) = a ∧ c (gg (sY_sP μ μ)) = b := by
    rcases isEmpty_or_nonempty (Fin d) with h | ⟨⟨ν⟩⟩
    · exact ⟨0, 0, fun μ => h.elim μ⟩
    · exact ⟨_, _, fun μ => h3 μ ν⟩
  have diag : ∀ g : sY_Pr d → ℝ, (∀ p, p.1.1 ≠ p.1.2 → g p = 0) → ∑ p, g p = ∑ μ, g (sY_sP μ μ) := by
    intro g hg
    symm
    refine Finset.sum_of_injOn (fun μ => sY_sP μ μ) ?_ (by simp) ?_ (by simp)
    · intro μ _ ν _ h; rcases sY_sP_eq h with h | h <;> exact h.1
    · intro p _ hp
      refine hg p fun e => hp ⟨p.1.1, by simp, ?_⟩
      have := sY_sP_self p; rw [← e] at this; exact this
  refine ⟨a, b, fun φ => Finset.sum_congr rfl fun x _ => ?_⟩
  rw [sY_sum_idx, diag _ fun p hne => by rw [(h2 p hne).1, zero_mul],
    diag _ fun p hne => by rw [(h2 p hne).2, zero_mul]]
  simp only [h1, zero_mul, Finset.sum_const_zero, add_zero, sY_mon_dd, sY_mon_gg, (hab _).1, (hab _).2,
    sY_DD, ite_true, Finset.mul_sum]
  simp only [sY_mon, mul_one]
  ring

end Rg
