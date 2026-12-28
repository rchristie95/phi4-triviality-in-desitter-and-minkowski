import FixedCoupling.RgStH2d
/-!
# Package 8, file 2e: 8d for the actual maps
-/
open Finset
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section
variable {L N j : ℕ} [NeZero L]
theorem stH_loc_smul (t : ℂ) {F : st_Fn L N} (h : ContDiffAt ℝ ∞ F 0) (z X S) : st_loc z X (t • F) S = t * st_loc z X F S := by
  have hp : ∀ (n : ℕ) f, st_pr n (t • F) f = t * st_pr n F f := fun n f => by
    simp only [st_pr, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [iteratedFDeriv_const_smul_apply (h.of_le (by exact_mod_cast le_top))]
    simp only [smul_apply, smul_eq_mul]; ring
  cases S <;> simp only [st_loc, hp, Pi.smul_apply, smul_eq_mul] <;> ring
theorem stH_loc_add {F G : st_Fn L N} (h : ContDiffAt ℝ ∞ F 0) (h' : ContDiffAt ℝ ∞ G 0) (z X S) :
    st_loc z X (F + G) S = st_loc z X F S + st_loc z X G S := by
  have hp : ∀ (n : ℕ) f, st_pr n (F + G) f = st_pr n F f + st_pr n G f := fun n f => by
    simp only [st_pr, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [iteratedFDeriv_add_apply (h.of_le (by exact_mod_cast le_top)) (h'.of_le (by exact_mod_cast le_top))]
    simp only [add_apply]
  cases S <;> simp only [st_loc, hp, Pi.add_apply] <;> ring
theorem stH_Vb_smul (t : ℂ) (V : st_Pot L N) (b : st_Blk L N j) : st_Vb (t • V) b = t • st_Vb V b := by
  funext φ
  simp only [st_Vb, st_VX, st_Vx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
theorem stH_Vb_sub (V W : st_Pot L N) (b : st_Blk L N j) : st_Vb (V - W) b = st_Vb V b - st_Vb W b := st_VX_sub _ _ _
theorem stH_Vb_sum {ι : Type*} (s : Finset ι) (V : ι → st_Pot L N) (b : st_Blk L N j) : st_Vb (∑ i ∈ s, V i) b = ∑ i ∈ s, st_Vb (V i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => funext φ; simp [st_Vb, st_VX, st_Vx]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; exact st_VX_add _ _ _
theorem stH_LocX_far (hj : j ≤ N) {X : Finset (st_Blk L N j)} {b : st_Blk L N j} (h : b ∉ X) (F : st_Fn L N) : st_Vb (st_LocX X F) b = 0 := by
  funext φ
  simp only [st_Vb, st_VX, st_Vx, Finset.sum_apply, Pi.zero_apply]
  refine sum_eq_zero fun x hx => sum_eq_zero fun S _ => ?_
  rw [st_mem_bl hj] at hx
  simp [st_LocX, hx, h]
theorem stH_KI_smooth {w : st_Cov L N} (hs : ∀ (A A' : st_Pot L N) x, ContDiff ℝ ∞ (st_Wb w A A' x)) (V : st_Pot L N) {k : st_Act L N j} (hk : st_Adm k) {X}
    (hX : Conn (st_G L N j) X) : ContDiffAt ℝ ∞ (st_KI w V k X) 0 := by
  unfold st_KI
  simp only [div_eq_mul_inv]
  refine (hk.smooth X hX).contDiffAt.mul (ContDiffAt.inv ?_ (prod_ne_zero_iff.2 fun b _ => stH_I_ne _ _ _))
  refine contDiffAt_prod fun b _ => ?_
  unfold st_I st_Vb st_VX st_Vx st_WB st_W
  simp only [Finset.sum_apply]
  refine ContDiffAt.mul (ContDiffAt.cexp (ContDiffAt.neg ?_)) (contDiffAt_const.add ?_)
  · exact ContDiffAt.sum fun x _ => ContDiffAt.sum fun S _ => contDiffAt_const.mul (stH_mon_smooth S x).contDiffAt
  · exact ContDiffAt.sum fun x _ => (hs _ _ x).contDiffAt
theorem stH_LocX_smul {w : st_Cov L N} (hs : ∀ (A A' : st_Pot L N) x, ContDiff ℝ ∞ (st_Wb w A A' x)) (V : st_Pot L N) {k : st_Act L N j} (hk : st_Adm k) {X}
    (hX : Conn (st_G L N j) X) (t : ℂ) : st_LocX X (st_KI w V (t • k) X) = t • st_LocX X (st_KI w V k X) := by
  have : st_KI w V (t • k) X = t • st_KI w V k X := by
    funext φ; simp only [st_KI, Pi.smul_apply, smul_eq_mul]; ring
  funext x S
  simp only [st_LocX, this, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact stH_loc_smul t (stH_KI_smooth hs V hk hX) _ _ _
  · simp
theorem stH_Q_smul {w : st_Cov L N} (hs : ∀ (A A' : st_Pot L N) x, ContDiff ℝ ∞ (st_Wb w A A' x)) (V : st_Pot L N) {k : st_Act L N j} (hk : st_Adm k) (t : ℂ) :
    st_Q w V (t • k) = t • st_Q w V k := by
  classical
  unfold st_Q; rw [smul_sum]
  exact sum_congr rfl fun X hX => stH_LocX_smul hs V hk (mem_filter.1 hX).2.1 t
theorem stH_J_smul {w : st_Cov L N} (hs : ∀ (A A' : st_Pot L N) x, ContDiff ℝ ∞ (st_Wb w A A' x)) (V : st_Pot L N) {k : st_Act L N j} (hk : st_Adm k) (t : ℂ) (b X) :
    st_J w V (t • k) b X = t • st_J w V k b X := by
  classical
  unfold st_J
  split_ifs with h1 h2
  · rw [smul_neg, smul_sum]
    refine congrArg _ (sum_congr rfl fun X hX => ?_)
    rw [stH_LocX_smul hs V hk (mem_filter.1 hX).2.1.1, stH_Vb_smul]
  · rw [stH_LocX_smul hs V hk h2.1.1, stH_Vb_smul]
  · rw [smul_zero]
/-- `Q(b)` as a sum over the small polymers that contain `b`. -/
theorem stH_Qb (hj : j ≤ N) (w : st_Cov L N) (V : st_Pot L N) (k : st_Act L N j) (b : st_Blk L N j) :
    st_Vb (st_Q w V k) b = st_Vb (st_LocX {b} (st_KI w V k {b})) b - st_J w V k b {b} := by
  classical
  have hb : Small (st_G L N j) {b} := ⟨alg_conn_singleton b, by simp⟩
  unfold st_Q st_J
  rw [ite_eq_left rfl, sub_neg_eq_add, stH_Vb_sum, ← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ _, hb⟩)]
  congr 1
  symm
  refine (sum_subset (fun X hX => ?_) fun X hX hX' => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_erase] at hX ⊢; exact ⟨hX.2.2, hX.1⟩
  · simp only [mem_filter, mem_univ, true_and, mem_erase, not_and, not_not] at hX hX'
    exact stH_LocX_far hj (fun h => hX.1 (hX' hX.2 h)) _
/-- `D_V W_V(b)[Q]`. -/
noncomputable def stH_DW (w : st_Cov L N) (V Q : st_Pot L N) (b : st_Blk L N j) : st_Fn L N := ∑ x ∈ st_bl b, (st_Wb w Q V x + st_Wb w V Q x)
/-- The derivative of `I(V) - I(V - tQ)`. -/
theorem stH_dI {w : st_Cov L N} (hl : ∀ (a : ℂ) (A B C : st_Pot L N), st_Wb w (a • A + B) C = a • st_Wb w A C + st_Wb w B C ∧
    st_Wb w C (a • A + B) = a • st_Wb w C A + st_Wb w C B) (V Q : st_Pot L N) (b : st_Blk L N j) (φ) :
    HasDerivAt (fun t : ℂ => st_I w V b φ - st_I w (V - t • Q) b φ) (-(st_Vb Q b φ * st_I w V b φ) + Complex.exp (-st_Vb V b φ) * stH_DW w V Q b φ) 0 := by
  have e1 : ∀ t : ℂ, st_WB w (V - t • Q) b φ = st_WB w V b φ - t * stH_DW w V Q b φ + t ^ 2 * ∑ x ∈ st_bl b, st_Wb w Q Q x φ := fun t => by
    have h1 : V - t • Q = (-t) • Q + V := by rw [neg_smul]; abel
    simp only [st_WB, st_W, stH_DW, h1, (hl _ _ _ _).1, (hl _ _ _ _).2, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have e2 : ∀ t : ℂ, st_I w (V - t • Q) b φ = Complex.exp (-st_Vb V b φ + t * st_Vb Q b φ) *
      (1 + (st_WB w V b φ - t * stH_DW w V Q b φ + t ^ 2 * ∑ x ∈ st_bl b, st_Wb w Q Q x φ)) := fun t => by
    simp only [st_I, e1, stH_Vb_sub, stH_Vb_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 2; ring
  simp only [e2]
  have d1 : HasDerivAt (fun t : ℂ => Complex.exp (-st_Vb V b φ + t * st_Vb Q b φ)) (Complex.exp (-st_Vb V b φ + 0 * st_Vb Q b φ) * (1 * st_Vb Q b φ)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).mul_const _).const_add _).cexp
  have d2 : HasDerivAt (fun t : ℂ => 1 + (st_WB w V b φ - t * stH_DW w V Q b φ + t ^ 2 * ∑ x ∈ st_bl b, st_Wb w Q Q x φ))
      (-(1 * stH_DW w V Q b φ) + (2 : ℕ) * (0 : ℂ) ^ (2 - 1) * ∑ x ∈ st_bl b, st_Wb w Q Q x φ) 0 :=
    (((((hasDerivAt_id' (0 : ℂ)).mul_const _).const_sub _).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const _)).const_add _)
  refine ((d1.mul d2).const_sub (st_I w V b φ)).congr_deriv ?_
  simp only [st_I]; simp; ring
end

/-- The derivative at `0` of `(I - I_t) ∘ Rp(I, tK, tJ)`. -/
theorem stH_lin_abs {α : Type*} [DecidableEq α] {G : SimpleGraph α} {Λ : Finset α} (I : α → ℂ) {dI : α → ℂ → ℂ} {dI' : α → ℂ} (h : ∀ b, HasDerivAt (dI b) (dI' b) 0)
    (h0 : ∀ b, dI b 0 = 0) (K : Finset α → ℂ) (J : α → Finset α → ℂ) {X : Finset α} (hX : Conn G X) :
    HasDerivAt (fun t => circ G (fun b => dI b t) (alg_Rp G (Small G) Λ I (fun W => t * K W) (fun b W => t * J b W)) X)
      (K X - alg_J (Small G) I J X + if X.card = 1 then ∏ b ∈ X, dI' b else 0) 0 := by
  classical
  have hl : ∀ c : ℂ, DifferentiableAt ℂ (fun t : ℂ => t * c) 0 := fun c => differentiableAt_id.mul_const c
  let dI₀ : α → stH_Df := fun b => ⟨dI b, (h b).differentiableAt⟩
  let I₀ : α → stH_Df := fun b => ⟨fun _ => I b, differentiableAt_const _⟩
  let K₀ : Finset α → stH_Df := fun W => ⟨fun t => t * K W, hl _⟩
  let J₀ : α → Finset α → stH_Df := fun b W => ⟨fun t => t * J b W, hl _⟩
  let F : stH_Df := circ G dI₀ (alg_Rp G (Small G) Λ I₀ K₀ J₀) X
  have hF : (fun t => circ G (fun b => dI b t) (alg_Rp G (Small G) Λ I (fun W => t * K W) (fun b W => t * J b W)) X) = F.1 := funext fun t => by
    let ev : stH_Df →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) t).comp stH_Df.subtype
    have h1 : F.1 t = ev F := rfl
    rw [h1, ← st_circ_map]
    simp only [← st_Rp_map]; rfl
  have hd : HasDerivAt F.1 (stH_dual F).snd 0 := F.2.hasDerivAt
  have hdl : ∀ c : ℂ, deriv (fun t : ℂ => t * c) 0 = c := fun c => by simp
  have mI : ∀ b, stH_dual (dI₀ b) = TrivSqZeroExt.inr (dI' b) := fun b => TrivSqZeroExt.ext (h0 b) (h b).deriv
  have mK : ∀ W, stH_dual (K₀ W) = TrivSqZeroExt.inr (K W) := fun W => TrivSqZeroExt.ext (zero_mul _) (hdl _)
  have mJ : ∀ b W, stH_dual (J₀ b W) = TrivSqZeroExt.inr (J b W) := fun b W => TrivSqZeroExt.ext (zero_mul _) (hdl _)
  have m0 : ∀ b, stH_dual (I₀ b) = TrivSqZeroExt.inl (I b) := fun b => TrivSqZeroExt.ext rfl (deriv_const _ _)
  have hR : ∀ W, Conn G W → alg_Rp G (Small G) Λ (fun b => stH_dual (I₀ b)) (fun W => stH_dual (K₀ W)) (fun b W => stH_dual (J₀ b W)) W =
      TrivSqZeroExt.inr (K W - alg_J (Small G) I J W) := fun W hW => by
    rw [stH_Rp_nil stH_eps_sq hW (fun W _ => by rw [mK, stH_eps_mem]; rfl) (fun b W => by rw [mJ, stH_eps_mem]; rfl), mK, alg_J, alg_J]
    simp only [m0, mJ]
    split_ifs
    · rw [TrivSqZeroExt.inr_sub, TrivSqZeroExt.inr_sum]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [show ∏ c ∈ W, (TrivSqZeroExt.inl (I c) : TrivSqZeroExt ℂ ℂ) = TrivSqZeroExt.inl (∏ c ∈ W, I c) from (map_prod (TrivSqZeroExt.inlHom ℂ ℂ) I W).symm,
        TrivSqZeroExt.inl_mul_inr]; rfl
    · simp
  have e : (stH_dual F).snd = K X - alg_J (Small G) I J X + if X.card = 1 then ∏ b ∈ X, dI' b else 0 := by
    change (stH_dual (circ G dI₀ _ X)).snd = _
    rw [← st_circ_map]
    simp only [← st_Rp_map]
    rw [stH_circ_nil stH_eps_sq hX (fun b => by rw [mI, stH_eps_mem]; rfl) fun W hW => by rw [hR W hW, stH_eps_mem]; rfl, hR X hX]
    simp only [mI, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr]
    congr 1
    split_ifs with hc
    · obtain ⟨b, rfl⟩ := card_eq_one.1 hc; simp
    · simp
  rw [hF, ← e]; exact hd

/-- 8d from the facts about `W`. -/
theorem stH_8d {E : st_Env} (hE : E.Ok) (hl : ∀ (a : ℂ) (A B C : E.Pot), st_Wb E.w (a • A + B) C = a • st_Wb E.w A C + st_Wb E.w B C ∧
    st_Wb E.w C (a • A + B) = a • st_Wb E.w C A + st_Wb E.w C B) (hs : ∀ (A A' : E.Pot) x, ContDiff ℝ ∞ (st_Wb E.w A A' x)) (V : E.Pot) {k : E.Act} (hk : st_Adm k)
    {X} (hX : Conn E.G X) (φ) : HasDerivAt (fun t : ℂ => st_K2 E.w V (t • k) X φ) (E.Lin V k X φ) 0 := by
  classical
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  set Q := st_Q E.w V k with hQ
  have hV : ∀ t : ℂ, st_Vh E.w V (t • k) = V - t • Q := fun t => by rw [st_Vh, stH_Q_smul hs V hk]
  have h1 := stH_lin_abs (G := E.G) (Λ := univ) (fun b => st_I E.w V b φ) (dI := fun b t => st_I E.w V b φ - st_I E.w (V - t • Q) b φ) (stH_dI hl V Q · φ)
    (fun b => by simp) (fun W => k W φ) (fun b W => st_J E.w V k b W φ) hX
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [st_K2]
    rw [← st_circ_eval, st_K1]
    simp only [stH_Rp_eval, hV, stH_J_smul hs V hk]
    rfl
  simp only [st_Env.Lin, Pi.add_apply, st_Env.Lin1, st_Env.Lin2, ← hQ, alg_J]
  by_cases hc : X.card = 1
  · obtain ⟨b, rfl⟩ := card_eq_one.1 hc
    have hsm : Small E.G {b} := ⟨hX, by simp⟩
    have hq := congrFun (stH_Qb hj E.w V k b) φ
    rw [← hQ] at hq
    simp only [Pi.sub_apply] at hq
    simp only [hsm, card_singleton, ite_true, prod_singleton, sum_singleton, st_VX_sites hj, stH_DW, Finset.sum_apply, Pi.add_apply]
    rw [hq]; ring
  · simp only [hc, ite_false, add_zero]
    congr 1
    split_ifs with hsm
    · rw [st_VX_sites hj, Finset.sum_apply, ← mul_sum]
      congr 1
      refine sum_congr rfl fun b hb => ?_
      have h1 : X ≠ {b} := fun h => hc (by rw [h, card_singleton])
      simp [st_J, h1, hsm, hb]
    · rfl
/-- 8d. -/
theorem st_8d (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) : Spec8d := fun E hE V _ _ hk _ hX φ => by
  obtain ⟨hl, hs⟩ := stH_Wfacts h1g h2a h2e E hE
  exact stH_8d hE hl hs V hk hX φ
end Rg
