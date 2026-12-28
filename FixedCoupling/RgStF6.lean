import FixedCoupling.RgStF1b
/-! # Package 6: the pull-back of functions of the field by a lattice symmetry. `st_mon`, `st_Vx`, `Loc_x`, the heat operator. -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section pull
variable {L N : ℕ} [NeZero L] (T : sY_Sym 4)
/-- `φ ↦ φ ∘ T` as a linear equivalence. -/
noncomputable def stF_R : st_Fld L N ≃L[ℝ] st_Fld L N :=
  (LinearEquiv.funCongrLeft ℝ ℝ (stF_perm T : Equiv.Perm (norm_Site 4 (L ^ N)))).toContinuousLinearEquiv
theorem stF_R_apply (φ : st_Fld L N) : stF_R T φ = fun x => φ (st_act T x) := rfl
/-- The pull-back `F ↦ F(· ∘ T)`. -/
noncomputable def stF_th : st_Fn L N →+* st_Fn L N where
  toFun F φ := F (stF_R T φ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem stF_th_apply (F : st_Fn L N) (φ) : stF_th T F φ = F fun x => φ (st_act T x) := rfl
theorem stF_th_eq (F : st_Fn L N) : stF_th T F = F ∘ stF_R T := rfl
theorem stF_th_smul (a : ℂ) (F : st_Fn L N) : stF_th T (a • F) = a • stF_th T F := rfl
theorem stF_R_single (y : norm_Site 4 (L ^ N)) : stF_R T (Pi.single (st_act T y) 1 : st_Fld L N) = Pi.single y 1 := by
  funext z; rw [stF_R_apply]; dsimp only
  by_cases h : z = y
  · subst h; simp
  · have h' : st_act T z ≠ st_act T y := fun e => h ((stF_perm T).injective e)
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
theorem stF_deriv_R (F : st_Fn L N) (n : ℕ) (φ : st_Fld L N) (v : Fin n → st_Fld L N) :
    iteratedFDeriv ℝ n (stF_th T F) φ v = iteratedFDeriv ℝ n F (stF_R T φ) fun i => stF_R T (v i) := by
  have h := (stF_R T : st_Fld L N ≃L[ℝ] st_Fld L N).iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (x := φ) (Set.mem_univ _) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [stF_th_eq, h]; rfl
theorem stF_th_smooth {F : st_Fn L N} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (stF_th T F) := h.comp (stF_R T : st_Fld L N ≃L[ℝ] st_Fld L N).contDiff
theorem stF_th_pol {F : st_Fn L N} {K : ℕ} (h : mom_pol K F) : mom_pol K (stF_th T F) :=
  ⟨stF_th_smooth T h.1, fun ψ => by ext v; rw [stF_deriv_R, h.2]; rfl⟩
theorem stF_th_inj : Function.Injective (stF_th T : st_Fn L N → st_Fn L N) := fun F G h => by
  funext φ
  have := congrFun h ((stF_R T).symm φ)
  simpa [stF_th_eq] using this

/-- `Δ_C` commutes with the pull-back, for invariant `C`. -/
theorem stF_Dl_R {C : st_Cov L N} (hC : st_CovInv C) (F : st_Fn L N) : mom_Dl C (stF_th T F) = stF_th T (mom_Dl C F) := by
  funext φ
  change _ = mom_Dl C F (stF_R T φ)
  unfold mom_Dl
  rw [← Equiv.sum_comp (stF_perm T)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (stF_perm T)]
  refine sum_congr rfl fun y _ => ?_
  rw [stF_deriv_R, stF_perm_apply, stF_perm_apply, hC T x y]
  congr 2
  funext i; fin_cases i
  · exact stF_R_single T x
  · exact stF_R_single T y
theorem stF_heat_R {C : st_Cov L N} (hC : st_CovInv C) (c : ℝ) (F : st_Fn L N) : st_heat c C (stF_th T F) = stF_th T (st_heat c C F) := by
  have h : ∀ m, (mom_Dl C)^[m] (stF_th T F) = stF_th T ((mom_Dl C)^[m] F) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, stF_Dl_R T hC]
  funext φ
  change _ = mom_eDl c C 10 F (stF_R T φ)
  unfold st_heat mom_eDl
  simp only [h]; rfl
theorem stF_FC_R {C : st_Cov L N} (hC : st_CovInv C) (A A' : st_Fn L N) : st_FC C (stF_th T A) (stF_th T A') = stF_th T (st_FC C A A') := by
  unfold st_FC
  rw [stF_heat_R T hC, stF_heat_R T hC, ← map_mul, stF_heat_R T hC, ← map_mul, map_sub]

/-! ### Monomials -/
theorem stF_act_add {M : ℕ} (x : norm_Site 4 M) (μ : Fin 4) :
    st_act T (x + Pi.single μ 1) = st_act T x + Pi.single (T.σ μ) ((T.ε (T.σ μ) : ℤ) : ZMod M) := by
  funext i
  simp only [st_act, Pi.add_apply]
  by_cases h : i = T.σ μ
  · subst h; simp; ring
  · have : T.σ.symm i ≠ μ := fun e => h (by rw [← e]; simp)
    rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne h]; ring
theorem stF_act_sub {M : ℕ} (x : norm_Site 4 M) (μ : Fin 4) :
    st_act T (x - Pi.single μ 1) = st_act T x - Pi.single (T.σ μ) ((T.ε (T.σ μ) : ℤ) : ZMod M) := by
  rw [eq_sub_iff_add_eq, ← stF_act_add, sub_add_cancel]
theorem stF_D_act {M : ℕ} (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    st_D μ (fun y => f (st_act T y)) x = T.s μ * st_D (T.σ μ) f (st_act T x) := by
  unfold st_D sY_Sym.s; beta_reduce; rw [stF_act_add, stF_act_sub]
  rcases T.hε (T.σ μ) with e | e <;> rw [e]
  · simp
  · simp only [Int.cast_neg, Int.cast_one, Pi.single_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
theorem stF_L_act {M : ℕ} (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    st_L μ (fun y => f (st_act T y)) x = st_L (T.σ μ) f (st_act T x) := by
  unfold st_L; beta_reduce; rw [stF_act_add, stF_act_sub]
  rcases T.hε (T.σ μ) with e | e <;> rw [e]
  · simp
  · simp only [Int.cast_neg, Int.cast_one, Pi.single_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
theorem stF_DD_comm {M : ℕ} (μ ν : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : st_D μ (st_D ν f) x = st_D ν (st_D μ f) x := by
  unfold st_D
  have e1 : x + Pi.single ν 1 + Pi.single μ 1 = x + Pi.single μ 1 + Pi.single ν (1 : ZMod M) := by abel
  have e2 : x + Pi.single ν 1 - Pi.single μ 1 = x - Pi.single μ 1 + Pi.single ν (1 : ZMod M) := by abel
  have e3 : x - Pi.single ν 1 + Pi.single μ 1 = x + Pi.single μ 1 - Pi.single ν (1 : ZMod M) := by abel
  have e4 : x - Pi.single ν 1 - Pi.single μ 1 = x - Pi.single μ 1 - Pi.single ν (1 : ZMod M) := by abel
  simp only [e1, e2, e3, e4]; ring
theorem stF_mon_dd {M : ℕ} (μ ν : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    st_mon (dd (sY_sP μ ν)) f x = f x * if μ = ν then st_L μ f x else st_D μ (st_D ν f) x := by
  unfold sY_sP; split_ifs with h h' h'
  · simp only [st_mon, h', ite_true]
  · simp only [st_mon, h', ite_false]
  · exact absurd h'.le h
  · simp only [st_mon, Ne.symm h', ite_false]; rw [stF_DD_comm]
theorem stF_mon_gg {M : ℕ} (μ ν : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    st_mon (gg (sY_sP μ ν)) f x = if μ = ν then
      ((f (x + Pi.single μ 1) - f x) ^ 2 + (f (x - Pi.single μ 1) - f x) ^ 2) / 2 else st_D μ f x * st_D ν f x := by
  unfold sY_sP; split_ifs with h h' h'
  · simp only [st_mon, h', ite_true]
  · simp only [st_mon, h', ite_false]
  · exact absurd h'.le h
  · simp only [st_mon, Ne.symm h', ite_false]; ring
/-- Transport of the monomials on the torus. -/
theorem stF_mon_act {M : ℕ} (S : sY_Idx 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    st_mon S (fun y => f (st_act T y)) x = T.sg S * st_mon (T.lab S) f (st_act T x) := by
  cases S with
  | one => simp [st_mon, sY_Sym.sg, sY_Sym.lab]
  | two => simp [st_mon, sY_Sym.sg, sY_Sym.lab]
  | four => simp [st_mon, sY_Sym.sg, sY_Sym.lab]
  | d1 μ => simp only [st_mon, sY_Sym.sg, sY_Sym.lab, stF_D_act]; ring
  | dd p =>
    simp only [sY_Sym.lab, sY_Sym.sg, stF_mon_dd]
    simp only [st_mon, T.σ.injective.eq_iff]
    split_ifs with h
    · rw [h, T.s_sq, stF_L_act]; ring
    · have : st_D p.1.2 (fun y => f (st_act T y)) = fun y => (fun y => T.s p.1.2 * st_D (T.σ p.1.2) f y) (st_act T y) := by
        ext y; exact stF_D_act _ _ _ _
      rw [this, stF_D_act T p.1.1 (fun y => T.s p.1.2 * st_D (T.σ p.1.2) f y) x]
      have e : ∀ (c : ℝ) (g : norm_Site 4 M → ℝ) μ y, st_D μ (fun y => c * g y) y = c * st_D μ g y :=
        fun c g μ y => by simp only [st_D]; ring
      rw [e]; ring
  | gg p =>
    simp only [sY_Sym.lab, sY_Sym.sg, stF_mon_gg]
    simp only [st_mon, T.σ.injective.eq_iff]
    split_ifs with h
    · rw [h, T.s_sq, stF_act_add, stF_act_sub]
      rcases T.hε (T.σ p.1.2) with e | e <;> rw [e]
      · simp
      · simp only [Int.cast_neg, Int.cast_one, Pi.single_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    · rw [stF_D_act, stF_D_act]; ring
theorem stF_sg_sq (S : sY_Idx 4) : (T.sg S : ℂ) * T.sg S = 1 := by
  have h : ∀ μ, T.s μ * T.s μ = 1 := fun μ => T.s_sq μ
  have : T.sg S * T.sg S = 1 := by
    cases S <;> simp only [sY_Sym.sg, mul_one, h]
    all_goals rw [mul_mul_mul_comm, h, h, one_mul]
  exact_mod_cast this
theorem stF_lab_bij : Function.Bijective (T.lab : sY_Idx 4 → sY_Idx 4) := Finite.injective_iff_bijective.1 T.lab_inj
/-- **The potential of the image.** -/
theorem stF_Vx_sym {c c' : sY_Idx 4 → ℂ} (h : ∀ S, c' (T.lab S) = T.sg S * c S) (x : norm_Site 4 (L ^ N)) :
    st_Vx (L := L) (N := N) (fun _ => c') (st_act T x) = stF_th T (st_Vx (fun _ => c) x) := by
  funext φ
  rw [stF_th_apply]
  unfold st_Vx
  rw [← (stF_lab_bij T).sum_comp]
  refine sum_congr rfl fun S _ => ?_
  dsimp only; rw [h, stF_mon_act]; push_cast; ring
theorem stF_SymV_Vx {V V' : st_Pot L N} (h : st_SymV T V V') (x) : st_Vx V' (st_act T x) = stF_th T (st_Vx V x) :=
  stF_Vx_sym T (c := V x) (c' := V' (st_act T x)) (h x) x
theorem stF_SymV_VX {V V' : st_Pot L N} (h : st_SymV T V V') (s : Finset (norm_Site 4 (L ^ N))) :
    st_VX V' (s.image (st_act T)) = stF_th T (st_VX V s) := by
  unfold st_VX
  rw [sum_image (g := st_act T) fun _ _ _ _ e => (stF_perm T).injective e, map_sum]
  exact sum_congr rfl fun x _ => stF_SymV_Vx T h x
theorem stF_SymV_univ {V V' : st_Pot L N} (h : st_SymV T V V') : st_VX V' univ = stF_th T (st_VX V univ) := by
  rw [← stF_SymV_VX T h, image_univ_of_surjective (f := st_act T) (stF_perm T).surjective]
end pull
end Rg
