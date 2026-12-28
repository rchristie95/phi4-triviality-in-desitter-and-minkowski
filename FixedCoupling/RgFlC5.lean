import FixedCoupling.RgFlC2
import FixedCoupling.RgFlC4
import FixedCoupling.RgStRep
import FixedCoupling.RgStH7b
/-!
# Packages F3, F4, part 5: the derivative of the step
`fl_Par.dstep` is the derivative along one direction, for both components; it is local, real, constant in `x`, symmetric.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {E : fl_Par} {j : ℕ} {g : ℝ} {γ : ℂ} {V v : E.Pot} {K k : E.Act j}

/-- `V₊`, `K₊` at scale `j`. -/
noncomputable abbrev fl_Par.oV (E : fl_Par) (j : ℕ) (γ : ℂ) (V : E.Pot) (K : E.Act j) : E.Pot := st_oV (E.w j) (E.Γ j) γ V K
noncomputable abbrev fl_Par.oK (E : fl_Par) (j : ℕ) (γ : ℂ) (V : E.Pot) (K : E.Act j) : E.Act (j + 1) := st_oK (E.w j) (E.Γ j) γ V K

theorem flC_oV_one (V : E.Pot) (K : E.Act j) (x) : E.oV j γ V K x one = 0 := by simp [fl_Par.oV, st_oV, st_Vp, st_cst, st_gN]

theorem flC_anV (h : flC_S E j) (hK : st_Adm K) (x S) : flC_An E.q g (fun V K => E.oV j γ V K x S) V K := by
  intro v k hk
  by_cases hS : S = one
  · subst hS; simp only [flC_oV_one]; exact analyticAt_const
  have hE := flC_envOk h
  have h1a : Spec1a := st_1a
  have h1g : Spec1g := st_1g
  have h2a : Spec2a := st_2a
  have h2e : Spec2e := st_2e h1a st_1b st_1c st_1d
  let A : (Fin 2 → ℂ) → E.Pot := fun z => st_Vh (E.w j) (V + ∑ i, z i • v i) (st_K0 (K + ∑ i, z i • k i))
  have eK : ∀ z : Fin 2 → ℂ, st_K0 (K + ∑ i, z i • k i) = st_K0 K + ∑ i, z i • st_K0 (k i) := fun z => by
    unfold st_K0; split_ifs <;> simp
  obtain ⟨a1, a2⟩ := stH_fam_an (E := flC_env E j) (V := V) (dV := v) (K := st_K0 K) (dK := fun i => st_K0 (k i)) (st_K0_adm hK) (fun i => st_K0_adm (hk i).1) Set.univ
  obtain ⟨-, u, -⟩ := stH_8a h1g h2a h2e (flC_env E j) hE (n := 2) (O := Set.univ) (V := fun z => V + ∑ i, z i • v i)
    (K := fun z => st_K0 K + ∑ i, z i • st_K0 (k i)) isOpen_univ (fun z _ => by
      have : st_Adm (st_K0 (K + ∑ i, z i • k i)) := st_K0_adm (stH_adm_add hK (by
        rw [Fin.sum_univ_two]; exact stH_adm_add (stH_adm_smul _ (hk 0).1) (stH_adm_smul _ (hk 1).1)))
      rw [eK] at this; exact this.smooth) a1 a2
  have hA : AnalyticAt ℂ A 0 := by
    refine analyticAt_pi_iff.2 fun x => analyticAt_pi_iff.2 fun S => ?_
    have := u x S 0 trivial
    simp only [A, eK]; exact this
  let l := (flA_l h1g h2a hE).toContinuousLinearMap
  let b := (flA_b h1g h2a hE).toContinuousBilinearMap
  have e : (fun z : Fin 2 → ℂ => E.oV j γ (V + ∑ i, z i • v i) (K + ∑ i, z i • k i) x S) = fun z => (l (A z) - b (A z) (A z)) x S - st_gN γ x S := by
    funext z; exact flA_oV _ _ _ _ _ x hS
  rw [e]
  have h1 : AnalyticAt ℂ (fun z => l (A z)) 0 := (l.analyticAt _).comp hA
  have h2 : AnalyticAt ℂ (fun z => b (A z) (A z)) 0 := AnalyticAt.comp (g := fun p : E.Pot × E.Pot => b p.1 p.2) (f := fun z => (A z, A z)) (b.analyticAt_bilinear (A 0, A 0)) (hA.prod hA)
  exact ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h1.sub h2) x)) S).sub analyticAt_const

theorem flC_ds1 (h : flC_S E j) (hK : st_Adm K) (hk : flC_Dir E.q g k) (v : E.Pot) (x S) :
    (E.dstep j γ V K v k).1 x S = flC_D (fun V K => E.oV j γ V K x S) V K v k := flC_der (flC_anV (g := g) h hK x S) v hk
theorem flC_hd1 (h : flC_S E j) (hK : st_Adm K) (hk : flC_Dir E.q g k) (v : E.Pot) (x S) :
    HasDerivAt (fun w : ℂ => E.oV j γ (V + w • v) (K + w • k) x S) ((E.dstep j γ V K v k).1 x S) 0 := by
  rw [flC_ds1 h hK hk]; exact flC_hd (flC_anV (g := g) h hK x S) v hk
theorem flC_ds2 {gp h' : ℝ} {Ch : ℕ → ℕ → ℝ} (hρ : 0 < E.q.ρ) (H : flC_bdD E.q g gp h' Ch (E.oK j γ) V K) (hk : flC_Dir E.q g k) (v : E.Pot) {X}
    (hX : Conn (st_G E.L E.N (j + 1)) X) : (E.dstep j γ V K v k).2 X = flC_DK (E.oK j γ) V K v k X := by
  funext φ; exact flC_der (flC_anK hρ H hX φ) v hk
theorem flC_hd2 {gp h' : ℝ} {Ch : ℕ → ℕ → ℝ} (hρ : 0 < E.q.ρ) (H : flC_bdD E.q g gp h' Ch (E.oK j γ) V K) (hk : flC_Dir E.q g k) (v : E.Pot) {X}
    (hX : Conn (st_G E.L E.N (j + 1)) X) (φ) : HasDerivAt (fun w : ℂ => E.oK j γ (V + w • v) (K + w • k) X φ) ((E.dstep j γ V K v k).2 X φ) 0 := by
  rw [flC_ds2 hρ H hk v hX]; exact flC_hd (flC_anK hρ H hX φ) v hk

/-! ### Locality -/
set_option maxHeartbeats 1000000 in
theorem flC_dlocV (h : flC_S E j) (hK : st_Adm K) (hk : flC_Dir E.q g k) (v : E.Pot) {U : Finset (E.Blk (j + 1))} {x : E.Site} (hx : st_bk (j + 1) x ∈ U) :
    (E.dstep j γ V K (flC_tV (flC_N U) v) (flC_tK (flC_N U) k)).1 x = (E.dstep j γ V K v k).1 x := by
  have hk' : flC_Dir E.q g (flC_tK (flC_N U) k) := ⟨flC_tK_adm hk.1, ne_top_of_le_ne_top hk.2 (flC_tK_le k)⟩
  funext S
  rw [flC_ds1 h hK hk, flC_ds1 h hK hk']
  unfold flC_D
  refine congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun w => ?_)
  exact congrFun (flC_locV h γ (U := U) (fun y hy => by simp [flC_tV_in v hy]) (fun Z _ hZ => by simp [flC_tK_in k hZ]) hx) S
set_option maxHeartbeats 1000000 in
theorem flC_dlocK {gp h' : ℝ} {Ch : ℕ → ℕ → ℝ} (h : flC_S E j) (H : flC_bdD E.q g gp h' Ch (E.oK j γ) V K) (hk : flC_Dir E.q g k) (v : E.Pot)
    {U : Finset (E.Blk (j + 1))} {X} (hX : Conn (st_G E.L E.N (j + 1)) X) (hXU : X ⊆ U) :
    (E.dstep j γ V K (flC_tV (flC_N U) v) (flC_tK (flC_N U) k)).2 X = (E.dstep j γ V K v k).2 X := by
  have hk' : flC_Dir E.q g (flC_tK (flC_N U) k) := ⟨flC_tK_adm hk.1, ne_top_of_le_ne_top hk.2 (flC_tK_le k)⟩
  rw [flC_ds2 h.Q.ρ0 H hk _ hX, flC_ds2 h.Q.ρ0 H hk' _ hX]
  funext φ; unfold flC_DK flC_D
  refine congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun w => ?_)
  exact congrFun (flC_locK h γ (U := U) (fun y hy => by simp [flC_tV_in v hy]) (fun Z _ hZ => by simp [flC_tK_in k hZ]) hX hXU) φ

/-! ### Reality -/
theorem flC_im {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) (hf : ∀ t : ℝ, (f t).im = 0) : d.im = 0 := by
  have h1 := (h.comp_ofReal (z := 0))
  have h2 : HasDerivAt (fun t : ℝ => (f t).im) d.im 0 := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def] using this
  simp only [hf] at h2
  exact h2.unique (hasDerivAt_const _ _)
theorem flC_im1 {ι : Type*} [Fintype ι] {G : (ι → ℂ) → ℂ} (hG : ∀ z : ι → ℝ, (G fun i => z i).im = 0) [DecidableEq ι] (i : ι) : (fderiv ℂ G 0 (Pi.single i 1)).im = 0 := by
  by_cases hd : DifferentiableAt ℂ G 0
  · refine flC_im (stH_ln hd (Pi.single i 1)) fun t => ?_
    have := hG (fun k => t * (Pi.single i (1 : ℝ) : ι → ℝ) k)
    convert this using 3
    funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
theorem flC_dreal (hγ : γ.im = 0) (hV : ∀ x S, (V x S).im = 0) (hK : ∀ X φ, (K X φ).im = 0) (hv : ∀ x S, (v x S).im = 0) (hk : ∀ X φ, (k X φ).im = 0) :
    (∀ x S, ((E.dstep j γ V K v k).1 x S).im = 0) ∧ ∀ X φ, ((E.dstep j γ V K v k).2 X φ).im = 0 := by
  have r1 : ∀ (F : E.Pot → E.Act j → ℂ), (∀ V K, (∀ x S, (V x S).im = 0) → (∀ X φ, (K X φ).im = 0) → (F V K).im = 0) →
      (st_der (m := 1) (n := 0) F V K (fun _ => v) (fun _ => 0) + st_der (m := 0) (n := 1) F V K (fun _ => 0) (fun _ => k)).im = 0 := fun F hF => by
    have a : (st_der (m := 1) (n := 0) F V K (fun _ => v) (fun _ => 0)).im = 0 := by
      have e : st_der (m := 1) (n := 0) F V K (fun _ => v) (fun _ => 0) = fderiv ℂ (st_line F V K (fun _ : Fin 1 => v) (fun _ : Fin 0 => 0)) 0 (Pi.single (.inl 0) 1) :=
        iteratedFDeriv_one_apply _
      rw [e]
      exact flC_im1 (fun z => hF _ _ (fun x S => by simp [hV, hv]) (fun X φ => by simp [hK])) _
    have b : (st_der (m := 0) (n := 1) F V K (fun _ => 0) (fun _ => k)).im = 0 := by
      have e : st_der (m := 0) (n := 1) F V K (fun _ => 0) (fun _ => k) = fderiv ℂ (st_line F V K (fun _ : Fin 0 => 0) (fun _ : Fin 1 => k)) 0 (Pi.single (.inr 0) 1) :=
        iteratedFDeriv_one_apply _
      rw [e]
      exact flC_im1 (fun z => hF _ _ (fun x S => by simp [hV]) (fun X φ => by simp [hK, hk])) _
    rw [Complex.add_im, a, b, add_zero]
  exact ⟨fun x S => r1 _ fun V K h1 h2 => (st_real hγ h1 h2).1 x S, fun X φ => r1 _ fun V K h1 h2 => (st_real hγ h1 h2).2.2 X φ⟩

/-! ### Constancy, symmetry, the constant part -/
set_option maxHeartbeats 1000000 in
theorem flC_dconst (h : flC_S E j) (hK : st_Adm K) (sK : flC_Sy K) (hV : ∀ x y, V x = V y) (hv : ∀ x y, v x = v y) (hk : flC_Dir E.q g k) (sk : flC_Sy k) (x y : E.Site) :
    (E.dstep j γ V K v k).1 x = (E.dstep j γ V K v k).1 y := by
  funext S
  rw [flC_ds1 h hK hk, flC_ds1 h hK hk]
  unfold flC_D; refine congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun w => ?_)
  exact congrFun (flC_const h γ (fun x y => by simp only [Pi.add_apply, Pi.smul_apply, hV x y, hv x y]) (stH_adm_add hK (stH_adm_smul w hk.1)) (flC_sy_comb sK sk w) x y) S
theorem flC_done (h : flC_S E j) (hK : st_Adm K) (hk : flC_Dir E.q g k) (x) : (E.dstep j γ V K v k).1 x one = 0 := by
  rw [flC_ds1 h hK hk]; unfold flC_D; simp only [flC_oV_one]; exact deriv_const _ _
set_option maxHeartbeats 1000000 in
theorem flC_dsym {gp h' : ℝ} {Ch : ℕ → ℕ → ℝ} (h : flC_S E j) (hK : st_Adm K) (sK : flC_Sy K) (hV : ∀ x y, V x = V y) (hv : ∀ x y, v x = v y)
    (H : flC_bdD E.q g gp h' Ch (E.oK j γ) V K) (hk : flC_Dir E.q g k) (sk : flC_Sy k) : flC_Sy (E.dstep j γ V K v k).2 := fun t ht X hX φ => by
  have hX' : Conn (st_G E.L E.N (j + 1)) (st_actX (stF_tr t) X) := by
    obtain ⟨τ, hτ⟩ := stF_tau_exists h.hj (stF_good (T := stF_tr t) h.hj fun i => Or.inl ⟨rfl, ht i⟩)
    rw [stF_tau_X h.hj hτ]; exact (st_Conn_image τ (stF_tau_adj h.hj hτ) X).2 hX
  refine (flC_hd2 h.Q.ρ0 H hk v hX' φ).unique ?_
  have e : (fun w : ℂ => E.oK j γ (V + w • v) (K + w • k) (st_actX (stF_tr t) X) φ) = fun w => E.oK j γ (V + w • v) (K + w • k) X fun x => φ (st_act (stF_tr t) x) := by
    funext w
    exact flC_symK h γ (fun x y => by simp only [Pi.add_apply, Pi.smul_apply, hV x y, hv x y]) (stH_adm_add hK (stH_adm_smul w hk.1)) (flC_sy_comb sK sk w) t ht X hX φ
  rw [e]; exact flC_hd2 h.Q.ρ0 H hk v hX _
end Rg
