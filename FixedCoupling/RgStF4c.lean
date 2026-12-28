import FixedCoupling.RgStF4
/-! # Package 6: 6e, `K⁽²⁾` is an activity -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx

section reg
variable {E : st_Env}
/-- The potential on a block of scale `j` or `j+1`. -/
theorem stF_Vx_reg (h1a : Spec1a) (hE : E.Ok) {i : ℕ} (hi : i ≤ E.N) (A : E.Pot) (x : E.Site) :
    st_Reg (st_Vx A x) (st_nb 1 (st_bk i x : st_Blk E.L E.N i)) :=
  stF_Reg_mono (h1a E hE A x).2 fun _ hy => stF_near_nb hi hy
theorem stF_Vb_reg (h1a : Spec1a) (hE : E.Ok) {i : ℕ} (hi : i ≤ E.N) (A : E.Pot) (b : st_Blk E.L E.N i) : st_Reg (st_Vb A b) (st_nb 1 b) :=
  stF_Reg_sum _ _ fun x hx => (st_mem_bl hi).1 hx ▸ stF_Vx_reg h1a hE hi A x
theorem stF_I_reg {L N j : ℕ} [NeZero L] {w : st_Cov L N} {V : st_Pot L N} {b : st_Blk L N j} {Y : Set (norm_Site 4 (L ^ N))}
    (hV : st_Reg (st_Vb V b) Y) (hW : st_Reg (st_WB w V b) Y) : st_Reg (st_I w V b) Y := by
  have : st_I w V b = (fun φ => Complex.exp ((-st_Vb V b) φ)) * (1 + st_WB w V b) := by funext φ; simp [st_I]
  rw [this]; exact stF_Reg_mul (stF_Reg_exp (stF_Reg_neg hV)) (stF_Reg_add stF_Reg_one hW)
theorem stF_WB_reg (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) : st_Reg (st_WB E.w A b) (st_nb 15 b) :=
  stF_Reg_sum _ _ fun x hx => (st_mem_bl (hE.sc.hj.le.trans' (Nat.le_succ _))).1 hx ▸ (h2e E hE A A x).2.2.1
theorem stF_Iw_reg (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) : st_Reg (st_I E.w A b) (st_nb 15 b) :=
  stF_I_reg (stF_Reg_mono (stF_Vb_reg h1a hE (hE.sc.hj.le.trans' (Nat.le_succ _)) A b) (stF_nb_mono (by norm_num) b)) (stF_WB_reg h2e hE A b)
theorem stF_J_Reg (h1a : Spec1a) (hE : E.Ok) (V : E.Pot) (K : E.Act) (b : E.Bk) (X : Finset E.Bk) :
    st_Reg (st_J E.w V K b X) (st_nb 15 b) := by
  have h : ∀ A : E.Pot, st_Reg (st_Vb A b) (st_nb 15 b) := fun A =>
    stF_Reg_mono (stF_Vb_reg h1a hE (hE.sc.hj.le.trans' (Nat.le_succ _)) A b) (stF_nb_mono (by norm_num) b)
  unfold st_J; split_ifs
  · exact stF_Reg_neg (stF_Reg_sum _ _ fun _ _ => h _)
  · exact h _
  · exact stF_Reg_zero
end reg

section zero
variable {L N j : ℕ} [NeZero L]
theorem stF_pr_zero (n : ℕ) (f : (Fin n → norm_Site 4 (L ^ N)) → ℝ) : st_pr n (0 : st_Fn L N) f = 0 := by
  have : iteratedFDeriv ℝ n (0 : st_Fn L N) = 0 := iteratedFDeriv_zero
  simp [st_pr, this]
theorem stF_loc_zero (z : norm_Site 4 (L ^ N)) (X : Finset (norm_Site 4 (L ^ N))) : st_loc z X (0 : st_Fn L N) = 0 := by
  funext S; cases S <;> simp [st_loc, stF_pr_zero]
theorem stF_LocX_zero (X : Finset (st_Blk L N j)) : st_LocX X (0 : st_Fn L N) = 0 := by
  funext x S; simp [st_LocX, stF_loc_zero]
theorem stF_KI_zero (w : st_Cov L N) (V : st_Pot L N) (X : Finset (st_Blk L N j)) : st_KI w V 0 X = 0 := by
  funext φ; simp [st_KI]
theorem stF_Q_zero (w : st_Cov L N) (V : st_Pot L N) : st_Q w V (0 : st_Act L N j) = 0 := by
  unfold st_Q; exact sum_eq_zero fun X _ => by rw [stF_KI_zero, stF_LocX_zero]
theorem stF_Vb_zero (b : st_Blk L N j) : st_Vb (0 : st_Pot L N) b = 0 := by
  funext φ; simp [st_Vb, st_VX, st_Vx]
theorem stF_J_zero (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N j) (X : Finset (st_Blk L N j)) : st_J w V 0 b X = 0 := by
  unfold st_J
  simp only [stF_KI_zero, stF_LocX_zero, stF_Vb_zero, sum_const_zero, neg_zero, ite_self]
/-- `Rp` without `K` and `J` is zero. -/
theorem stF_Rp_zero {α R : Type*} [DecidableEq α] [CommRing R] {G : SimpleGraph α} (sm : Finset α → Prop) (Λ X : Finset α) (I : α → R) :
    alg_Rp G sm Λ I 0 0 X = 0 := by
  unfold alg_Rp
  refine sum_eq_zero fun Y _ => sum_eq_zero fun Z _ => sum_eq_zero fun b _ => ?_
  classical
  split_ifs with h
  · by_cases hY : Y = ∅
    · have hc : (comps G Z).attach.Nonempty := by
        rw [attach_nonempty_iff, ← card_pos]
        by_contra hn; exact h.2 ⟨hY, by omega⟩
      obtain ⟨z, hz⟩ := hc
      rw [prod_eq_zero hz (by simp), mul_zero]
    · obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.1 hY
      obtain ⟨W, hW, -⟩ := alg_exists_comp (G := G) hy
      have : ext G (fun W => (0 : Finset α → R) W - alg_J sm I 0 W) Y = 0 := prod_eq_zero hW (by simp [alg_J])
      rw [this]; ring
  · rfl
theorem stF_K2_zero (w : st_Cov L N) (V : st_Pot L N) {X : Finset (st_Blk L N j)} (hX : X.Nonempty) : st_K2 w V (0 : st_Act L N j) X = 0 := by
  have h1 : st_K1 w V (0 : st_Act L N j) = 0 := by
    funext X
    rw [st_K1, show st_J w V (0 : st_Act L N j) = 0 by funext b X; exact stF_J_zero w V b X]
    exact stF_Rp_zero _ _ _ _
  have h2 : st_Vh w V (0 : st_Act L N j) = V := by rw [st_Vh, stF_Q_zero, sub_zero]
  rw [st_K2, h1, h2]
  unfold circ
  refine sum_eq_zero fun Y hY => ?_
  by_cases h : Y = X
  · obtain ⟨y, hy⟩ := hX
    obtain ⟨W, hW, -⟩ := alg_exists_comp (G := st_G L N j) (h ▸ hy : y ∈ Y)
    rw [ext, prod_eq_zero hW (by simp), mul_zero]
  · obtain ⟨b, hb⟩ : (X \ Y).Nonempty := sdiff_nonempty.2 fun h' => h (Subset.antisymm (mem_powerset.1 hY) h')
    rw [prod_eq_zero hb (by simp), zero_mul]
end zero

theorem stF_K1_adm (h1a : Spec1a) (h2e : Spec2e) {E : st_Env} (hE : E.Ok) (V : E.Pot) {K : E.Act} (hK : st_Adm K) : st_Adm (st_K1 E.w V K) :=
  stF_reg_adm fun W _ => stF_Rp_reg (stF_Iw_reg h1a h2e hE V) hK (fun X _ b _ => stF_J_Reg h1a hE V K b X) univ W

theorem st_6e (h1a : Spec1a) (h2e : Spec2e) : Spec6e := by
  intro E hE V K hK
  refine ⟨stF_reg_adm fun W _ => ?_, fun X hX => stF_K2_zero _ _ (alg_Conn.nonempty hX)⟩
  exact stF_circ_reg (fun b => stF_Reg_sub (stF_Iw_reg h1a h2e hE V b) (stF_Iw_reg h1a h2e hE (st_Vh E.w V K) b)) (stF_K1_adm h1a h2e hE V hK) W
end Rg
