import FixedCoupling.RgStF4c
/-! # Package 6: 6f, 6g. Regularity of the factors and of the outputs. -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx

/-! ### Products of polynomials, `E₊θ` of polynomials -/
section pol
variable {L N : ℕ} [NeZero L] {Γ : st_Cov L N}
theorem stF_pol_mul {K K' n : ℕ} {F G : st_Fn L N} (hF : mom_pol K F) (hG : mom_pol K' G) (hn : K + K' ≤ n + 1) : mom_pol n (F * G) := by
  refine ⟨hF.1.mul hG.1, fun ψ => ?_⟩
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine (norm_iteratedFDeriv_mul_le hF.1 hG.1 ψ (n := n) (by exact_mod_cast le_top)).trans (le_of_eq ?_)
  refine sum_eq_zero fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  by_cases h : K ≤ i
  · rw [norm_deriv_zero hF.2 i h ψ]; simp
  · rw [norm_deriv_zero hG.2 (n - i) (by omega) ψ]; simp
theorem stF_E_smooth (hΓ : Γ.PosSemidef) {F : st_Fn L N} (hF : mom_pol 20 F) : ContDiff ℝ ∞ (st_E Γ F) := by
  rw [st_E_heat hΓ hF]
  unfold st_heat mom_eDl
  exact ContDiff.sum fun m _ => ((mom_Dl_iter_pol hΓ hF m).1).const_smul _
theorem stF_pol_le {K K' : ℕ} {F : st_Fn L N} (hF : mom_pol K F) (h : K ≤ K') : mom_pol K' F := ⟨hF.1, norm_deriv_zero hF.2 _ h⟩
end pol

section env
variable {E : st_Env}
theorem stF_E_even (h5d : Spec5d) (hE : E.Ok) {F : E.Fn} (hF : ∀ φ, F (-φ) = F φ) (φ : E.Fld) : st_E E.Γ F (-φ) = st_E E.Γ F φ := by
  have h := (h5d E hE fun ζ => F (φ + ζ)).1
  simp only [st_E]
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [← hF, neg_add, neg_neg]
theorem stF_Cv_reg (h1a : Spec1a) (h2a : Spec2a) (h5d : Spec5d) (hE : E.Ok) (A : E.Pot) (B : E.Bp) (T : Finset E.Site) :
    st_Reg (st_Cv E.Γ (st_Vb A B) (st_VX A T)) (st_nb 15 B) := by
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  have hΓ := (h2a E hE).1
  rw [st_Vb, stF_Cv_VX h1a hE]
  refine stF_Reg_sum _ _ fun x hx => stF_Reg_sum _ _ fun y _ => ?_
  by_cases h : y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp)
  · rw [(st_mem_bl hj).1 hx] at h
    have rx := h1a E hE A x
    have ry := h1a E hE A y
    have dx : norm_Dep (st_Vx A x) (st_nb 15 B) :=
      stF_dep_mono (stF_Vx_reg h1a hE hj A x).dep ((st_mem_bl hj).1 hx ▸ stF_nb_mono (by norm_num) _)
    have dy : norm_Dep (st_Vx A y) (st_nb 15 B) := by
      refine stF_dep_mono (stF_Vx_reg h1a hE hj A y).dep ((stF_nb_box hj ((st_mem_nb hj 1).1 h)).trans (stF_nb_mono (by norm_num) B))
    have exy : ∀ φ, (st_Vx A x * st_Vx A y) (-φ) = (st_Vx A x * st_Vx A y) φ := fun φ => by
      simp [rx.2.even φ, ry.2.even φ]
    refine ⟨?_, fun φ => ?_, stF_Cv_dep dx dy⟩
    · exact (stF_E_smooth hΓ (stF_pol_mul rx.1 ry.1 (by norm_num))).sub
        ((stF_E_smooth hΓ (stF_pol_le rx.1 (by norm_num))).mul (stF_E_smooth hΓ (stF_pol_le ry.1 (by norm_num))))
    · simp only [st_Cv, Pi.sub_apply, Pi.mul_apply]
      rw [stF_E_even h5d hE exy, stF_E_even h5d hE rx.2.even, stF_E_even h5d hE ry.2.even]
  · rw [stF_Cv_far h1a h2a hE A A h]; exact stF_Reg_zero
theorem stF_vpi_reg (h1a : Spec1a) (h2a : Spec2a) (h5d : Spec5d) (hE : E.Ok) (A : E.Pot) (B : E.Bp) (X : Finset E.Bp) :
    st_Reg (st_vpi E.Γ A B X) (st_nb 15 B) := by
  unfold st_vpi; split_ifs
  · exact stF_Reg_neg (stF_Reg_smul _ (stF_Cv_reg h1a h2a h5d hE A B _))
  · exact stF_Reg_smul _ (stF_Cv_reg h1a h2a h5d hE A B _)
  · exact stF_Reg_zero
theorem stF_WBp_reg (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (B : E.Bp) : st_Reg (st_WB (E.w + E.Γ) A B) (st_nb 15 B) :=
  stF_Reg_sum _ _ fun x hx => (st_mem_bl hE.sc.hj.le).1 hx ▸ (h2e E hE A A x).2.2.2
theorem stF_WBb_reg (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) : st_Reg (st_WB (E.w + E.Γ) A b) (st_nb 15 (st_up b)) := by
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  refine stF_Reg_sum _ _ fun x hx => ?_
  have h := (st_mem_bl (by omega)).1 hx
  have h2 := (h2e E hE A A x).2.2.2
  rwa [← st_up_bk hj, h] at h2
theorem stF_VbB_reg (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (B : E.Bp) : st_Reg (st_Vb A B) (st_nb 15 B) :=
  stF_Reg_mono (stF_Vb_reg h1a hE hE.sc.hj.le A B) (stF_nb_mono (by norm_num) B)
theorem stF_fIt_reg (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) : st_Reg (E.fIt A b) (st_nb 15 (st_up b)) := by
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  have hL := hE.sc.hL
  exact stF_I_reg (stF_Reg_mono (stF_Vb_reg h1a hE (by omega) _ b) (stF_nb_up hj (by omega) b)) (stF_WBb_reg h2e hE _ b)
theorem stF_fItB_reg (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (B : E.Bp) : st_Reg (E.fItB A B) (st_nb 15 B) :=
  stF_Reg_prod _ _ fun b hb => (mem_singleton.1 (stF_mem_pre.1 hb)) ▸ stF_fIt_reg h1a h2e hE A b
theorem stF_Ip_reg (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (B : E.Bp) :
    st_Reg (st_I (E.w + E.Γ) (E.fU A) B) (st_nb 15 B) := stF_I_reg (stF_VbB_reg h1a hE _ B) (stF_WBp_reg h2e hE _ B)
theorem stF_fD_reg (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) (γ : ℂ) (A : E.Pot) (B : E.Bp) : st_Reg (E.fD γ A B) (st_nb 15 B) := by
  have : E.fD γ A B = (fun φ => Complex.exp ((-st_Vb (E.fV γ A) B) φ)) * (st_WB (E.w + E.Γ) (E.fU A) B - st_WB (E.w + E.Γ) (E.fV γ A) B) := by
    funext φ; simp [st_Env.fD]
  rw [this]
  exact stF_Reg_mul (stF_Reg_exp (stF_Reg_neg (stF_VbB_reg h1a hE _ B))) (stF_Reg_sub (stF_WBp_reg h2e hE _ B) (stF_WBp_reg h2e hE _ B))
end env

theorem st_6f (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h5d : Spec5d) : Spec6f := by
  intro E hE γ A B
  refine ⟨fun b hb => (mem_singleton.1 (stF_mem_pre.1 hb)) ▸ stF_fIt_reg h1a h2e hE A b, stF_fItB_reg h1a h2e hE A B, stF_Ip_reg h1a h2e hE A B,
    stF_fD_reg h1a h2e hE γ A B, stF_vpi_reg h1a h2a h5d hE A B, fun b => ⟨stF_Iw_reg h1a h2e hE A b, ?_⟩⟩
  exact ((stF_Iw_reg h1a h2e hE A b).smooth.comp (contDiff_fst.add contDiff_snd)).sub ((stF_fIt_reg h1a h2e hE A b).smooth.comp contDiff_fst)

section m3
variable {E : st_Env}
theorem stF_int_even (h5d : Spec5d) (hE : E.Ok) (H : E.Fld → E.Fld → ℂ) (h : ∀ φ ζ, H (-φ) (-ζ) = H φ ζ) (φ : E.Fld) :
    ∫ ζ, H (-φ) (WithLp.ofLp ζ) ∂(st_P E.Γ) = ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ) := by
  rw [← (h5d E hE (H (-φ))).1]; simp only [h]
theorem stF_sq_up (hE : E.Ok) {W : Finset E.Bk} {X : Finset E.Bp} (h : W.image st_up ⊆ X) : (st_sq W : Set E.Site) ⊆ st_sq X := fun x ⟨b, hb, hx⟩ =>
    ⟨st_up b, h (mem_image_of_mem _ hb), stF_nb_up hE.sc.hj.le (by have := hE.sc.hL; omega) b hx⟩
/-- The integrand of Map 3. -/
noncomputable def stF_H (A : E.Pot) (k : E.Act) (Y W : Finset E.Bk) (φ ζ : E.Fld) : ℂ := (∏ b ∈ Y \ W, E.dI A b φ ζ) * ext E.G k W (φ + ζ)
theorem stF_m3_eq (A : E.Pot) (k : E.Act) (X : Finset E.Bp) (Y W : Finset E.Bk) :
    E.m3 A k X Y W = fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b φ) * ∫ ζ, stF_H A k Y W φ (WithLp.ofLp ζ) ∂(st_P E.Γ) := rfl
theorem stF_m3_reg (h1a : Spec1a) (h2e : Spec2e) (h5d : Spec5d) (hE : E.Ok) (A : E.Pot) {k : E.Act} (hk : st_Adm k) {X : Finset E.Bp}
    {Y W : Finset E.Bk} (hY' : Y.image st_up = X) (hW' : W ⊆ Y) (hs : ContDiff ℝ ∞ (E.m3 A k X Y W)) : st_Reg (E.m3 A k X Y W) (st_sq X) := by
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  have hL := hE.sc.hL
  have hWX : W.image st_up ⊆ X := hY' ▸ image_subset_image hW'
  have hI : ∀ b ∈ st_pre X \ Y, st_Reg (E.fIt A b) (st_sq X) := fun b hb =>
    stF_Reg_mono (stF_fIt_reg h1a h2e hE A b) (stF_nb_sq (stF_mem_pre.1 (mem_sdiff.1 hb).1))
  have hI2 : ∀ b ∈ Y \ W, st_Reg (E.fIt A b) (st_sq X) ∧ st_Reg (st_I E.w A b) (st_sq X) := fun b hb => by
    have hb' : st_up b ∈ X := hY' ▸ mem_image_of_mem _ (mem_sdiff.1 hb).1
    exact ⟨stF_Reg_mono (stF_fIt_reg h1a h2e hE A b) (stF_nb_sq hb'),
      stF_Reg_mono (stF_Iw_reg h1a h2e hE A b) ((stF_nb_up hj (by omega) b).trans (stF_nb_sq hb'))⟩
  have hK : st_Reg (ext E.G k W) (st_sq X) := stF_Reg_mono (stF_ext_reg hk W) (stF_sq_up hE hWX)
  have hH : ∀ φ ζ, stF_H A k Y W (-φ) (-ζ) = stF_H A k Y W φ ζ := fun φ ζ => by
    have e1 : -φ + -ζ = -(φ + ζ) := by rw [neg_add]
    unfold stF_H
    rw [e1, hK.even (φ + ζ)]
    refine congrArg (· * ext E.G k W (φ + ζ)) (prod_congr rfl fun b hb => ?_)
    unfold st_Env.dI
    rw [e1, (hI2 b hb).2.even (φ + ζ), (hI2 b hb).1.even φ]
  have hD : ∀ φ ψ ζ, (∀ x ∈ st_sq X, φ x = ψ x) → stF_H A k Y W φ ζ = stF_H A k Y W ψ ζ := fun φ ψ ζ h => by
    have h' : ∀ x ∈ st_sq X, (φ + ζ) x = (ψ + ζ) x := fun x hx => by simp [h x hx]
    unfold stF_H
    rw [hK.dep _ _ h']
    refine congrArg (· * ext E.G k W (ψ + ζ)) (prod_congr rfl fun b hb => ?_)
    unfold st_Env.dI
    rw [(hI2 b hb).2.dep _ _ h', (hI2 b hb).1.dep _ _ h]
  refine ⟨hs, fun φ => ?_, fun φ ψ h => ?_⟩
  · rw [stF_m3_eq]; dsimp only
    rw [prod_congr rfl fun b hb => (hI b hb).even φ, stF_int_even h5d hE _ hH]
  · rw [stF_m3_eq]; dsimp only
    rw [prod_congr rfl fun b hb => (hI b hb).dep φ ψ h]
    simp only [hD φ ψ _ h]
theorem stF_f3_eq (A : E.Pot) (k : E.Act) (X : Finset E.Bp)
    (H : ∀ Y W, Y.image st_up = X → W ⊆ Y → ∀ φ, Integrable (fun ζ => stF_H A k Y W φ (WithLp.ofLp ζ)) (st_P E.Γ)) :
    E.f3 A k X = ∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X), ∑ W ∈ Y.powerset, E.m3 A k X Y W := by
  funext φ
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun Y hY => ?_
  have hY' := (mem_filter.1 hY).2
  have e : ∀ ζ : E.Fld, circ (st_G E.L E.N E.j) (fun b => st_I E.w A b (φ + ζ) - E.fIt A b φ) (fun Z => k Z (φ + ζ)) Y =
      ∑ W ∈ Y.powerset, stF_H A k Y W φ ζ := fun ζ => by
    unfold circ; simp only [st_ext_eval]; rfl
  simp only [e, stF_m3_eq]
  rw [integral_finsetSum _ fun W hW => H Y W hY' (mem_powerset.1 hW) φ, mul_sum]
end m3

theorem st_6g (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h5d : Spec5d) : Spec6g := by
  intro E hE γ A k hk H
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  have h3 : st_Adm (E.f3 A k) := stF_reg_adm fun X hX => by
    rw [stF_f3_eq A k X fun Y W hY hW => (H X Y W hX hY hW).2]
    refine stF_Reg_sum _ _ fun Y hY => stF_Reg_sum _ _ fun W hW => ?_
    have hY' := (mem_filter.1 hY).2
    have hW' := mem_powerset.1 hW
    exact stF_m3_reg h1a h2e h5d hE A hk hY' hW' (H X Y W hX hY' hW').1
  have h4 : st_Adm (E.f4 A k) := stF_reg_adm fun X _ => stF_Rp_reg (stF_fItB_reg h1a h2e hE A) h3 (fun X _ B _ => stF_vpi_reg h1a h2a h5d hE A B X) univ X
  have h5 : st_Adm (E.f5 A k) := stF_reg_adm fun X _ => stF_circ_reg (fun B => stF_Reg_sub (stF_fItB_reg h1a h2e hE A B) (stF_Ip_reg h1a h2e hE A B)) h4 X
  have ht : st_Adm (E.fKt γ A k) := stF_reg_adm fun X hX => by
    refine stF_Reg_mul (F := fun φ => Complex.exp (st_VX (st_cst (E.fU A) + st_gN γ) (st_sites X) φ)) (stF_Reg_exp ?_) (stF_adm_reg h5 hX)
    rw [st_VX_sites hj]
    exact stF_Reg_sum _ _ fun B hB => stF_Reg_mono (stF_VbB_reg h1a hE _ B) (stF_nb_sq hB)
  exact ⟨h3, h4, h5, ht, stF_reg_adm fun X _ => stF_circ_reg (stF_fD_reg h1a h2e hE γ A) ht X⟩
end Rg
