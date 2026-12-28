import FixedCoupling.RgStSpec9
import FixedCoupling.RgStSane
/-!
# Package 7, tools: `Bdp` as one statement for both scales, positivity, blocks, sums
`stG_wR E s q X φ` is the regulator of `Bdp`: `Rp true q X φ` at `𝔥₊`, `1` at `ℓ₊`; `Bdp` is a bound at all `φ` with `s = false → φ = 0`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

noncomputable def stG_wR (E : st_Env) (s : Bool) (q : ℝ) (X : Finset E.Bp) (φ : E.Fld) : ℝ := if s then E.Rp true q X φ else 1

theorem stG_Bdp {E : st_Env} {s : Bool} {M q : ℝ} {X : Finset E.Bp} {F : E.Fn} :
    E.Bdp s M q X F ↔ ∀ φ : E.Fld, (s = false → φ = 0) → E.Tp s F φ ≤ ENNReal.ofReal (M * stG_wR E s q X φ) := by
  cases s
  · simp only [Bdp, stG_wR, Bool.false_eq_true, ite_false, mul_one]
    exact ⟨fun h φ hφ => by rw [hφ trivial]; exact h, fun h => h 0 fun _ => rfl⟩
  · simp only [Bdp, stG_wR, ite_true, Bap]
    exact ⟨fun h φ _ => h φ, fun h φ => h φ (by simp)⟩

theorem stG_RcG_pos {L N j : ℕ} [NeZero L] (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ) : 0 < st_RcG q g γ X φ := by
  unfold st_RcG norm_cG norm_H norm_Gt; positivity
theorem stG_RG_pos {L N j : ℕ} [NeZero L] (q : st_Prm) (X : Finset (st_Blk L N j)) (φ) : 0 < st_RG q X φ := by
  unfold st_RG norm_G; positivity
theorem stG_Rp_pos (E : st_Env) (s : Bool) (γ : ℝ) (X : Finset E.Bp) (φ : E.Fld) : 0 < E.Rp s γ X φ := by
  unfold Rp; split_ifs
  · exact stG_RcG_pos _ _ _ _ _
  · exact Real.rpow_pos_of_pos (stG_RG_pos _ _ _) _
theorem stG_R_pos (E : st_Env) (s : Bool) (γ : ℝ) (X : Finset E.Bk) (φ : E.Fld) : 0 < E.R s γ X φ := by
  unfold R; split_ifs
  · exact stG_RcG_pos _ _ _ _ _
  · exact Real.rpow_pos_of_pos (stG_RG_pos _ _ _) _
theorem stG_wR_pos (E : st_Env) (s : Bool) (q : ℝ) (X : Finset E.Bp) (φ : E.Fld) : 0 < stG_wR E s q X φ := by
  unfold stG_wR; split_ifs
  · exact stG_Rp_pos _ _ _ _ _
  · exact one_pos

theorem stG_RcG_eq {L N j : ℕ} [NeZero L] (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ) : st_RcG q g γ X φ =
    Real.exp (∑ b ∈ X, (γ / 2 * norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2
      - q.κ / γ * norm_avg (st_bl b) (st_h q.k₀ L j g) φ)) := by
  rw [st_RcG, norm_cG_eq, sum_sub_distrib, mul_sum, mul_sum]
theorem stG_RcG_prod {L N j : ℕ} [NeZero L] (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ) :
    st_RcG q g γ X φ = ∏ b ∈ X, st_RcG q g γ {b} φ := by
  simp only [stG_RcG_eq, sum_singleton, ← Real.exp_sum]
theorem stG_wR_prod (E : st_Env) (s : Bool) (q : ℝ) (X : Finset E.Bp) (φ : E.Fld) :
    ∏ B ∈ X, stG_wR E s q {B} φ = stG_wR E s q X φ := by
  cases s
  · simp [stG_wR]
  · simp only [stG_wR, ite_true, Rp]; exact (stG_RcG_prod _ _ _ _ _).symm
theorem stG_RcG_mono {L N j : ℕ} [NeZero L] {q : st_Prm} (hκ : 0 ≤ q.κ) (g : ℝ) {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') (X : Finset (st_Blk L N j)) (φ) :
    st_RcG q g γ X φ ≤ st_RcG q g γ' X φ := by
  rw [stG_RcG_eq, stG_RcG_eq]
  refine Real.exp_le_exp.2 (sum_le_sum fun b _ => sub_le_sub (by gcongr) ?_)
  have : 0 ≤ norm_avg (st_bl b) (st_h q.k₀ L j g) φ := by unfold norm_avg; positivity
  gcongr
theorem stG_wR_mono {E : st_Env} (hE : E.Ok) (s : Bool) {q q' : ℝ} (h0 : 0 < q) (h : q ≤ q') (X : Finset E.Bp) (φ : E.Fld) :
    stG_wR E s q X φ ≤ stG_wR E s q' X φ := by
  cases s
  · simp [stG_wR]
  · simp only [stG_wR, ite_true, Rp]; exact stG_RcG_mono hE.κ0.le _ h0 h _ _

theorem stG_ep_pos {E : st_Env} (hE : E.Ok) (s : Bool) : 0 < E.ep s := by
  have := hE.g0; have := hE.B1
  unfold ep; split_ifs <;> positivity
theorem stG_lam_nonneg {E : st_Env} (hE : E.Ok) (s : Bool) {l : ℝ} (h : 0 ≤ l) : 0 ≤ E.lam s l := by
  have := hE.g0
  unfold lam; split_ifs <;> positivity
theorem stG_wt_pos {L N j : ℕ} [NeZero L] {ρ : ℝ} (hρ : 0 < ρ) (X : Finset (st_Blk L N j)) : 0 < wt (st_G L N j) ρ X := by
  unfold wt; positivity
theorem stG_A_pos {L N j : ℕ} [NeZero L] {q : st_Prm} (hρ : 0 < q.ρ) (a : ℝ) (X : Finset (st_Blk L N j)) : 0 < st_A q a X :=
  Real.rpow_pos_of_pos (stG_wt_pos hρ X) _
theorem stG_wt_le {L N j : ℕ} [NeZero L] {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (X : Finset (st_Blk L N j)) : wt (st_G L N j) ρ X ≤ 1 := by
  unfold wt; exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ => pow_le_one₀ hρ.le h1
theorem stG_A_anti {E : st_Env} (hE : E.Ok) {j : ℕ} {a a' : ℝ} (h : a ≤ a') (X : Finset (st_Blk E.L E.N j)) : st_A E.q a' X ≤ st_A E.q a X :=
  Real.rpow_le_rpow_of_exponent_ge (stG_wt_pos hE.ρ0 X) (stG_wt_le hE.ρ0 hE.ρ1.le X) h
theorem stG_A_small {L N j : ℕ} [NeZero L] {q : st_Prm} (a : ℝ) {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) (h : X.card ≤ 16) :
    st_A q a X = 1 := by
  rw [st_A, bnd_wt_conn _ hX, Nat.sub_eq_zero_of_le h, pow_zero, Real.one_rpow]

theorem stG_hj {E : st_Env} (hE : E.Ok) : E.j + 1 ≤ E.N := hE.sc.hj.le

section Bdp
variable {E : st_Env} {s : Bool} {M M' q : ℝ} {X : Finset E.Bp} {F F' : E.Fn}
theorem stG_Bdp_mono (h : M ≤ M') (H : E.Bdp s M q X F) : E.Bdp s M' q X F :=
  stG_Bdp.2 fun φ hφ => (stG_Bdp.1 H φ hφ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (stG_wR_pos _ _ _ _ _).le))
theorem stG_Bdp_q (hE : E.Ok) {q' : ℝ} (hM : 0 ≤ M) (h0 : 0 < q) (h : q ≤ q') (H : E.Bdp s M q X F) : E.Bdp s M q' X F :=
  stG_Bdp.2 fun φ hφ => (stG_Bdp.1 H φ hφ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (stG_wR_mono hE s h0 h X φ) hM))
theorem stG_Bdp_add (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (h0 : 0 ≤ M) (h0' : 0 ≤ M') (H : E.Bdp s M q X F) (H' : E.Bdp s M' q X F') :
    E.Bdp s (M + M') q X (F + F') := by
  rw [stG_Bdp] at *
  intro φ hφ
  have hp := (stG_wR_pos E s q X φ).le
  refine (norm_T_add_le _ hF hF' φ).trans ?_
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (H φ hφ) (H' φ hφ)
theorem stG_Bdp_neg (H : E.Bdp s M q X F) : E.Bdp s M q X (-F) := by
  rw [stG_Bdp] at *
  exact fun φ hφ => (norm_T_neg _ F φ).trans_le (H φ hφ)
theorem stG_Bdp_zero (_ : 0 ≤ M) : E.Bdp s M q X (0 : E.Fn) := by
  rw [stG_Bdp]
  exact fun φ _ => ((norm_T_const _ (0 : ℂ) φ).trans (by simp)).trans_le (zero_le (a := ENNReal.ofReal _))
theorem stG_Bdp_sum {ι : Type*} (T : Finset ι) {f : ι → E.Fn} {m : ι → ℝ} (hf : ∀ i ∈ T, ContDiff ℝ ∞ (f i)) (hm : ∀ i ∈ T, 0 ≤ m i)
    (H : ∀ i ∈ T, E.Bdp s (m i) q X (f i)) : E.Bdp s (∑ i ∈ T, m i) q X (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using stG_Bdp_zero le_rfl
  | insert a T ha ih =>
    rw [sum_insert ha, sum_insert ha]
    refine stG_Bdp_add (hf a (mem_insert_self _ _)) ?_ (hm a (mem_insert_self _ _)) (sum_nonneg fun i hi => hm i (mem_insert_of_mem hi))
      (H a (mem_insert_self _ _)) (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hm i (mem_insert_of_mem hi))
        fun i hi => H i (mem_insert_of_mem hi))
    have : (∑ i ∈ T, f i) = fun φ => ∑ i ∈ T, f i φ := by funext φ; simp
    rw [this]
    exact ContDiff.sum fun i hi => hf i (mem_insert_of_mem hi)
end Bdp

/-! ### Blocks -/
theorem stG_mem_pre {L N j : ℕ} [NeZero L] {X : Finset (st_Blk L N (j + 1))} {b : st_Blk L N j} : b ∈ st_pre X ↔ st_up b ∈ X := by simp [st_pre]
theorem stG_card_pre {E : st_Env} (hE : E.Ok) (X : Finset E.Bp) : (st_pre X : Finset E.Bk).card ≤ E.L ^ 4 * X.card := by
  have key : ∀ (n M : ℕ) [NeZero n] [NeZero M] (_ : n = E.L * M) (X : Finset (Fin 4 → ZMod M)),
      (univ.filter fun x : Fin 4 → ZMod n => st_ifUp E.L M x ∈ X).card ≤ E.L ^ 4 * X.card := by
    intro n M _ _ h X
    subst h
    exact (card_le_card fun x hx => bnd_mem_tpre (L := E.L) (M := M) (X := X) (mem_filter.1 hx).2).trans (bnd_card_tpre X)
  exact key _ _ (st_if_pow hE.sc.hj).1 X
theorem stG_clos {E : st_Env} (hE : E.Ok) : bnd_Closure E.G (st_up : E.Bk → E.Bp) (1 / 625) := by
  have h81 := hE.sc.hL
  exact (st_if_closure (L := E.L) (M := E.L ^ (E.N - (E.j + 1))) (st_if_pow hE.sc.hj).1 ((st_if_pow hE.sc.hj).2.2 (by omega)) h81).1
theorem stG_pre_biUnion {L N j : ℕ} [NeZero L] (X : Finset (st_Blk L N (j + 1))) : (st_pre X : Finset (st_Blk L N j)) = X.biUnion fun B => st_pre {B} := by
  ext b; simp [st_pre]
theorem stG_pre_disj {L N j : ℕ} [NeZero L] (X : Finset (st_Blk L N (j + 1))) (f : st_Blk L N (j + 1) → Finset (st_Blk L N j)) (hf : ∀ B, f B ⊆ st_pre {B}) :
    (X : Set (st_Blk L N (j + 1))).PairwiseDisjoint f := by
  intro B _ B' _ h
  refine disjoint_left.2 fun b h1 h2 => h ?_
  have a := hf _ h1; have b := hf _ h2
  simp only [st_pre, mem_filter, mem_univ, true_and, mem_singleton] at a b
  exact a.symm.trans b
theorem stG_itB_prod (E : st_Env) (A : E.Pot) (X : Finset E.Bp) : ∏ B ∈ X, E.fItB A B = ∏ b ∈ st_pre X, E.fIt A b := by
  rw [stG_pre_biUnion, prod_biUnion (stG_pre_disj X _ fun _ => Subset.rfl)]; rfl
/-- The Taylor norm of a finite product. -/
theorem stG_Tp_prod (E : st_Env) (s : Bool) {ι : Type*} (T : Finset ι) {f : ι → E.Fn} (h : ∀ i ∈ T, ContDiff ℝ ∞ (f i)) (φ : E.Fld) :
    E.Tp s (∏ i ∈ T, f i) φ ≤ ∏ i ∈ T, E.Tp s (f i) φ := by
  have := norm_T_prod_le (st_Ph E.q E.N (E.j + 1) (E.Hp s)) T h φ
  have e : (∏ i ∈ T, f i) = fun y => ∏ i ∈ T, f i y := by funext y; simp
  rw [e]; exact this
theorem stG_prod_smooth {L N : ℕ} [NeZero L] {ι : Type*} (T : Finset ι) {f : ι → st_Fn L N} (h : ∀ i ∈ T, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (∏ i ∈ T, f i) := by
  have e : (∏ i ∈ T, f i) = fun y => ∏ i ∈ T, f i y := by funext y; simp
  rw [e]; exact contDiff_prod h
theorem stG_sum_smooth {L N : ℕ} [NeZero L] {ι : Type*} (T : Finset ι) {f : ι → st_Fn L N} (h : ∀ i ∈ T, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (∑ i ∈ T, f i) := by
  have e : (∑ i ∈ T, f i) = fun y => ∑ i ∈ T, f i y := by funext y; simp
  rw [e]; exact ContDiff.sum h
end Rg
