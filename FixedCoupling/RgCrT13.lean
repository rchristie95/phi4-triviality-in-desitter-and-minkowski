import FixedCoupling.RgCrT12
import FixedCoupling.RgCrT2
/-!
# Continuity of one step, part 4: `K/I`, `Q`, `V̂`, `U`; Maps 1 and 2
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
/-! ### Limits of the algebraic operations -/
section alg
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {ι : Type*} {l : Filter ι}
def crT_Sg (l : Filter ι) : Subring ((ι → ℂ) × ℂ) where
  carrier := {p | Tendsto p.1 l (𝓝 p.2)}
  mul_mem' h h' := Tendsto.mul h h'
  one_mem' := tendsto_const_nhds
  add_mem' h h' := Tendsto.add h h'
  zero_mem' := tendsto_const_nhds
  neg_mem' h := Tendsto.neg h
def crT_ev (i : ι) : ((ι → ℂ) × ℂ) →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) i).comp (RingHom.fst (ι → ℂ) ℂ)
theorem crT_lim_circ {I : ι → α → ℂ} {I₀ : α → ℂ} {K : ι → Finset α → ℂ} {K₀ : Finset α → ℂ} (hI : ∀ b, Tendsto (fun i => I i b) l (𝓝 (I₀ b)))
    (hK : ∀ W, Conn G W → Tendsto (fun i => K i W) l (𝓝 (K₀ W))) (X : Finset α) :
    Tendsto (fun i => circ G (I i) (K i) X) l (𝓝 (circ G I₀ K₀ X)) := by
  have h := crT_circ_mem' (G := G) (crT_Sg l) (I := fun b => (fun i => I i b, I₀ b)) (K := fun W => (fun i => K i W, K₀ W)) (X := X)
    (fun b _ => hI b) fun W _ hW => hK W hW
  have e : ∀ i, circ G (I i) (K i) X = _ := fun i => st_circ_map (crT_ev i) (fun b => ((fun i => I i b, I₀ b) : (ι → ℂ) × ℂ)) (fun W => (fun i => K i W, K₀ W)) X
  have e0 : circ G I₀ K₀ X = _ := st_circ_map (RingHom.snd (ι → ℂ) ℂ) (fun b => (fun i => I i b, I₀ b)) (fun W => (fun i => K i W, K₀ W)) X
  rw [e0]; exact Tendsto.congr (fun i => (e i).symm) h
theorem crT_lim_Rp {sm : Finset α → Prop} {Λ : Finset α} {I : ι → α → ℂ} {I₀ : α → ℂ} {K : ι → Finset α → ℂ} {K₀ : Finset α → ℂ}
    {J : ι → α → Finset α → ℂ} {J₀ : α → Finset α → ℂ} (hI : ∀ b, Tendsto (fun i => I i b) l (𝓝 (I₀ b)))
    (hK : ∀ W, Conn G W → Tendsto (fun i => K i W) l (𝓝 (K₀ W))) (hJ : ∀ W, sm W → ∀ b ∈ W, Tendsto (fun i => J i b W) l (𝓝 (J₀ b W))) (X : Finset α) :
    Tendsto (fun i => alg_Rp G sm Λ (I i) (K i) (J i) X) l (𝓝 (alg_Rp G sm Λ I₀ K₀ J₀ X)) := by
  have h := stF_Rp_mem (G := G) (S := crT_Sg l) (sm := sm) (Λ := Λ) (I := fun b => (fun i => I i b, I₀ b)) (K := fun W => (fun i => K i W, K₀ W))
    (J := fun b W => (fun i => J i b W, J₀ b W)) (X := X) (fun b _ => hI b) (fun W _ hW => hK W hW) fun W _ hW b hb => hJ W hW b hb
  have e : ∀ i, alg_Rp G sm Λ (I i) (K i) (J i) X = _ := fun i => st_Rp_map (crT_ev i) sm Λ (fun b => ((fun i => I i b, I₀ b) : (ι → ℂ) × ℂ))
    (fun W => (fun i => K i W, K₀ W)) (fun b W => (fun i => J i b W, J₀ b W)) X
  have e0 : alg_Rp G sm Λ I₀ K₀ J₀ X = _ := st_Rp_map (RingHom.snd (ι → ℂ) ℂ) sm Λ (fun b => (fun i => I i b, I₀ b))
    (fun W => (fun i => K i W, K₀ W)) (fun b W => (fun i => J i b W, J₀ b W)) X
  rw [e0]; exact Tendsto.congr (fun i => (e i).symm) h
end alg

/-- A smooth function that is `1/z` near `z₀`. -/
theorem crT_sinv {z₀ : ℂ} (h0 : z₀ ≠ 0) : ∃ s : ℂ → ℂ, ContDiff ℝ ∞ s ∧ ∀ᶠ z in 𝓝 z₀, s z = z⁻¹ := by
  have hr : 0 < ‖z₀‖ := norm_pos_iff.2 h0
  let f : ContDiffBump z₀ := ⟨‖z₀‖ / 3, ‖z₀‖ / 2, by positivity, by linarith⟩
  refine ⟨fun z => (f z : ℂ) * z⁻¹, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : z = 0
    · subst hz
      have : (fun z : ℂ => (f z : ℂ) * z⁻¹) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr)] with z hz
        have h1 : ‖z₀‖ / 2 ≤ dist z z₀ := by
          have := norm_sub_norm_le z₀ z
          rw [Metric.mem_ball, dist_zero_right] at hz
          rw [dist_eq_norm, norm_sub_rev]; linarith
        rw [f.zero_of_le_dist h1]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact (Complex.ofRealCLM.contDiff.comp f.contDiff).contDiffAt.mul (contDiffAt_inv ℝ hz)
  · filter_upwards [f.eventuallyEq_one] with z hz
    rw [hz]; simp

section
variable {L N j : ℕ} [NeZero L] {w Γ : ℕ → st_Cov L N} {w₀ Γ₀ : st_Cov L N} {V : ℕ → st_Pot L N} {V₀ : st_Pot L N} {K : ℕ → st_Act L N j} {K₀ : st_Act L N j}
theorem crT_KI_Z (hw : crT_MC w w₀) (hV : crT_PC V V₀) {X : Finset (st_Blk L N j)} (hK : crT_LI (fun n => K n X) (K₀ X)) :
    crT_Z (fun n => st_KI (w n) (V n) (K n) X) (st_KI w₀ V₀ K₀ X) := by
  have hP : crT_LI (fun n => ∏ b ∈ X, st_I (w n) (V n) b) (∏ b ∈ X, st_I w₀ V₀ b) := fun m => crT_L.prod X fun b _ => crT_LI.I hw hV b m
  have h0 : (∏ b ∈ X, st_I w₀ V₀ b) 0 ≠ 0 := by rw [Finset.prod_apply]; exact prod_ne_zero_iff.2 fun b _ => stF_I_ne w₀ V₀ b
  obtain ⟨s, hs, hs'⟩ := crT_sinv h0
  have hG : crT_LI (fun n => K n X * fun φ => s ((∏ b ∈ X, st_I (w n) (V n) b) φ)) (K₀ X * fun φ => s ((∏ b ∈ X, st_I w₀ V₀ b) φ)) := fun m =>
    (hK m).mul ((hP m).comp m hs)
  have e : ∀ (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (φ : st_Fld L N), s ((∏ b ∈ X, st_I w V b) φ) = ((∏ b ∈ X, st_I w V b) φ)⁻¹ →
      (K X * fun φ => s ((∏ b ∈ X, st_I w V b) φ)) φ = st_KI w V K X φ := fun w V K φ h => by
    rw [Pi.mul_apply, h, Finset.prod_apply, ← div_eq_mul_inv]; rfl
  have g0 : (K₀ X * fun φ => s ((∏ b ∈ X, st_I w₀ V₀ b) φ)) =ᶠ[𝓝 0] st_KI w₀ V₀ K₀ X :=
    (((hP 0).s0.continuous.tendsto 0).eventually hs').mono fun φ h => e _ _ _ φ h
  have g : ∀ᶠ n in atTop, (K n X * fun φ => s ((∏ b ∈ X, st_I (w n) (V n) b) φ)) =ᶠ[𝓝 0] st_KI (w n) (V n) (K n) X :=
    (((hP 0).cc 0).eventually hs').curry.mono fun n h => h.mono fun φ h => e _ _ _ φ h
  refine ⟨?_, fun k v => ?_⟩
  · rw [← g0.self_of_nhds]
    exact hG.z.1.congr' (g.mono fun n h => h.self_of_nhds)
  · rw [← (g0.iteratedFDeriv ℝ k).self_of_nhds]
    exact (hG.z.2 k v).congr' (g.mono fun n h => by rw [(h.iteratedFDeriv ℝ k).self_of_nhds])
/-- The data of the first two maps converge. -/
structure crT_Sq (w : ℕ → st_Cov L N) (w₀ : st_Cov L N) (V : ℕ → st_Pot L N) (V₀ : st_Pot L N) (K : ℕ → st_Act L N j) (K₀ : st_Act L N j) : Prop where
  hw : crT_MC w w₀
  hV : crT_PC V V₀
  hK : ∀ X, Conn (st_G L N j) X → crT_LI (fun n => K n X) (K₀ X)
theorem crT_Sq.LX (H : crT_Sq w w₀ V V₀ K K₀) {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) :
    crT_PC (fun n => st_LocX X (st_KI (w n) (V n) (K n) X)) (st_LocX X (st_KI w₀ V₀ K₀ X)) := fun x S => by
  simp only [st_LocX]
  split_ifs
  · exact (crT_KI_Z H.hw H.hV (H.hK X hX)).loc _ _ S
  · exact tendsto_const_nhds
theorem crT_Sq.Q (H : crT_Sq w w₀ V V₀ K K₀) : crT_PC (fun n => st_Q (w n) (V n) (K n)) (st_Q w₀ V₀ K₀) := by
  classical
  unfold st_Q
  exact crT_PC.sum _ fun X hX => H.LX (mem_filter.1 hX).2.1
theorem crT_Sq.Vh (H : crT_Sq w w₀ V V₀ K K₀) : crT_PC (fun n => st_Vh (w n) (V n) (K n)) (st_Vh w₀ V₀ K₀) := H.hV.sub H.Q
theorem crT_Sq.U (H : crT_Sq w w₀ V V₀ K K₀) (hΓ : crT_MC Γ Γ₀) (p : ∀ n, (Γ n).PosSemidef) (p0 : Γ₀.PosSemidef) :
    crT_PC (fun n => st_U (w n) (Γ n) (V n) (K n)) (st_U w₀ Γ₀ V₀ K₀) := (crT_PC.EV hΓ p p0 H.Vh).sub (crT_PC.PP H.hw hΓ p p0 H.Vh)
/-- Convergence of the values for `n → ∞`, `y → x`. -/
def crT_c (F : ℕ → st_Fn L N) (F₀ : st_Fn L N) : Prop := ∀ x, Tendsto (fun p : ℕ × st_Fld L N => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F₀ x))
theorem crT_LI.c {F : ℕ → st_Fn L N} {F₀ : st_Fn L N} (h : crT_LI F F₀) : crT_c F F₀ := (h 0).cc
theorem crT_c.pt {F : ℕ → st_Fn L N} {F₀ : st_Fn L N} (h : crT_c F F₀) (φ : st_Fld L N) : Tendsto (fun n => F n φ) atTop (𝓝 (F₀ φ)) :=
  (h φ).comp (tendsto_id.prodMk tendsto_const_nhds)
theorem crT_Rp_eval {i : ℕ} {G : SimpleGraph (st_Blk L N i)} {sm : Finset (st_Blk L N i) → Prop} (I : st_Blk L N i → st_Fn L N) (K : st_Act L N i)
    (J : st_Blk L N i → st_Act L N i) (X) (φ : st_Fld L N) :
    alg_Rp G sm univ I K J X φ = alg_Rp G sm univ (fun b => I b φ) (fun W => K W φ) (fun b W => J b W φ) X :=
  (st_Rp_map (Pi.evalRingHom (fun _ => ℂ) φ) sm univ I K J X).symm
theorem crT_Sq.J (H : crT_Sq w w₀ V V₀ K K₀) (b : st_Blk L N j) {X : Finset (st_Blk L N j)} (hX : Small (st_G L N j) X) :
    crT_c (fun n => st_J (w n) (V n) (K n) b X) (st_J w₀ V₀ K₀ b X) := by
  classical
  refine crT_LI.c fun m => ?_
  unfold st_J
  split_ifs
  · exact (crT_L.sum _ fun X' hX' => crT_LI.VX (H.LX (mem_filter.1 hX').2.1.1) _ m).neg
  · exact crT_LI.VX (H.LX hX.1) _ m
  · exact crT_L.const contDiff_const
theorem crT_Sq.K1 (H : crT_Sq w w₀ V V₀ K K₀) (X : Finset (st_Blk L N j)) : crT_c (fun n => st_K1 (w n) (V n) (K n) X) (st_K1 w₀ V₀ K₀ X) := fun x => by
  simp only [st_K1, crT_Rp_eval]
  exact crT_lim_Rp (fun b => (crT_LI.I H.hw H.hV b).c x) (fun W hW => (H.hK W hW).c x) (fun W hW b _ => H.J b hW x) X
theorem crT_Sq.K2 (H : crT_Sq w w₀ V V₀ K K₀) (X : Finset (st_Blk L N j)) : crT_c (fun n => st_K2 (w n) (V n) (K n) X) (st_K2 w₀ V₀ K₀ X) := fun x => by
  simp only [st_K2, ← st_circ_eval, Pi.sub_apply]
  exact crT_lim_circ (fun b => ((crT_LI.I H.hw H.hV b).c x).sub ((crT_LI.I H.hw H.Vh b).c x)) (fun W _ => H.K1 W x) X
end
end Rg
