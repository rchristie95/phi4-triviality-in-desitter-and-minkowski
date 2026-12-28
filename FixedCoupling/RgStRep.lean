import FixedCoupling.RgStF7b
/-!
# Repeating the step on the background

* `st_pres_down`: a lattice symmetry that maps blocks of scale `j+1` to blocks maps blocks of scale `j` to blocks, if `j + 1 < N`.
  Nothing is needed of `L` beyond `L ≠ 0`. For `j + 1 = N` there is one block and every translation preserves it, so `j + 1 < N` is needed (for `L ≥ 2`, `j ≥ 1`).
* `st_real`, `st_real_gam`: real input gives real output, and a real `γ̄`; for all matrices `w`, `Γ`.
* `st_next`: the output on the background satisfies all hypotheses on the background at the next scale, if its potential lies in the
  domain `𝒟₁` of the next scale. That last condition is not a consequence of prop:step: it is the choice of the initial mass, a later section.
-/
open Finset MeasureTheory ProbabilityTheory ComplexConjugate
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Rg
open sY_Idx

section pres
variable {L N j : ℕ} [NeZero L]
/-- The shape of a symmetry that preserves the blocks of a scale `i < N`, `L ≥ 2`: the converse of `stF_good`. -/
theorem st_pres_shape (hL : 2 ≤ L) (hj : j < N) {T : sY_Sym 4} (hT : st_pres L N j T) (i : Fin 4) :
    (T.ε i = 1 ∧ ∃ c : ℤ, T.t i = c * (L : ℤ) ^ j) ∨ (T.ε i = -1 ∧ ∃ c : ℤ, T.t i = c * (L : ℤ) ^ j - 1) := by
  have hR : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) j
  have hn : Fact (1 < L ^ (N - j)) := ⟨Nat.one_lt_pow (by omega) (by omega)⟩
  have h1 : (1 : ZMod (L ^ (N - j))) ≠ 0 := one_ne_zero
  set q := T.t i / (L : ℤ) ^ j with hq
  set r := T.t i % (L : ℤ) ^ j with hr
  have r0 : 0 ≤ r := Int.emod_nonneg _ hR.ne'
  have r1 : r < (L : ℤ) ^ j := Int.emod_lt_of_pos _ hR
  have ht : T.t i = q * (L : ℤ) ^ j + r := (Int.ediv_mul_add_emod _ _).symm
  -- two sites of the block at the origin
  have key : ∀ (y : ℤ), 0 ≤ y → y < (L : ℤ) ^ j → ∀ q' r' : ℤ, 0 ≤ r' → r' < (L : ℤ) ^ j → T.ε i * y + T.t i = q' * (L : ℤ) ^ j + r' →
      (q : ZMod (L ^ (N - j))) = q' ∨ T.ε i * 0 + T.t i ≠ q * (L : ℤ) ^ j + r := fun y y0 y1 q' r' a b e => by
    left
    have hb : (st_bk j (0 : norm_Site 4 (L ^ N)) : st_Blk L N j) = st_bk j (fun _ => (y : ZMod (L ^ N)) : norm_Site 4 (L ^ N)) := by
      funext k
      rw [stF_bk_int (x := (0 : norm_Site 4 (L ^ N))) (q := 0) (r := 0) hj.le le_rfl hR (by simp),
        stF_bk_int (x := (fun _ => (y : ZMod (L ^ N)) : norm_Site 4 (L ^ N))) (q := 0) (r := y) hj.le y0 y1 (by simp)]
    have h := congrFun (hT _ _ hb) i
    rwa [stF_bk_int (x := st_act T 0) (q := q) (r := r) hj.le r0 r1 (by simp only [st_act, ht]; simp),
      stF_bk_int (x := st_act T (fun _ => (y : ZMod (L ^ N)))) (q := q') (r := r') hj.le a b (by
        rw [← e]; simp only [st_act]; push_cast; ring)] at h
  rcases T.hε i with h | h
  · left
    refine ⟨h, q, ?_⟩
    by_contra hne
    have hr0 : 0 < r := lt_of_le_of_ne r0 fun e => hne (by rw [ht, ← e, add_zero])
    rcases key ((L : ℤ) ^ j - r) (by omega) (by omega) (q + 1) 0 le_rfl hR (by rw [h, ht]; ring) with e | e
    · push_cast at e; exact h1 (by linear_combination -e)
    · exact e (by rw [ht]; ring)
  · right
    refine ⟨h, q + 1, ?_⟩
    by_contra hne
    have hr0 : r + 1 < (L : ℤ) ^ j := lt_of_le_of_ne (by omega) fun e => hne (by rw [ht]; linear_combination e)
    rcases key (r + 1) (by omega) hr0 (q - 1) ((L : ℤ) ^ j - 1) (by omega) (by omega) (by rw [h, ht]; ring) with e | e
    · push_cast at e; exact h1 (by linear_combination e)
    · exact e (by rw [ht]; ring)
/-- **Symmetries of the larger blocks preserve the smaller blocks.** -/
theorem st_pres_down (hj : j + 1 < N) {T : sY_Sym 4} (hT : st_pres L N (j + 1) T) : st_pres L N j T := by
  rcases Nat.lt_or_ge L 2 with h | h
  · have h1 : L = 1 := by have := NeZero.pos L; omega
    refine stF_good (by omega) fun i => ?_
    rcases T.hε i with e | e
    · exact Or.inl ⟨e, T.t i, by simp [h1]⟩
    · exact Or.inr ⟨e, T.t i + 1, by simp [h1]⟩
  · refine stF_good (by omega) fun i => ?_
    rcases st_pres_shape h hj hT i with ⟨e, c, hc⟩ | ⟨e, c, hc⟩
    · exact Or.inl ⟨e, c * L, by rw [hc]; ring⟩
    · exact Or.inr ⟨e, c * L, by rw [hc]; ring⟩
/-- The same for all smaller scales. -/
theorem st_pres_le {i : ℕ} (hj : j < N) (hi : i ≤ j) {T : sY_Sym 4} (hT : st_pres L N j T) : st_pres L N i T := by
  induction j, hi using Nat.le_induction with
  | base => exact hT
  | succ j _ ih => exact ih (by omega) (st_pres_down hj hT)
end pres

/-! ### Reality -/
/-- the real numbers in `ℂ`. -/
def st_q_R : Subring ℂ where
  carrier := {z | conj z = z}
  mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, map_neg] at *; rw [ha]
lemma st_q_mem {z : ℂ} : z ∈ st_q_R ↔ conj z = z := Iff.rfl
lemma st_q_im {z : ℂ} : z ∈ st_q_R ↔ z.im = 0 := Complex.conj_eq_iff_im
lemma st_q_ofReal (r : ℝ) : (r : ℂ) ∈ st_q_R := Complex.conj_ofReal r
lemma st_q_inv {z : ℂ} (h : z ∈ st_q_R) : z⁻¹ ∈ st_q_R := by rw [st_q_mem] at *; rw [map_inv₀, h]
lemma st_q_div {z w : ℂ} (h : z ∈ st_q_R) (h' : w ∈ st_q_R) : z / w ∈ st_q_R := by rw [div_eq_mul_inv]; exact mul_mem h (st_q_inv h')
lemma st_q_smul (r : ℝ) {z : ℂ} (h : z ∈ st_q_R) : r • z ∈ st_q_R := by rw [Complex.real_smul]; exact mul_mem (st_q_ofReal r) h
lemma st_q_nat (n : ℕ) : (n : ℂ) ∈ st_q_R := natCast_mem _ n
lemma st_q_exp {z : ℂ} (h : z ∈ st_q_R) : Complex.exp z ∈ st_q_R := by rw [st_q_mem] at *; rw [← Complex.exp_conj, h]
lemma st_q_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℂ} (h : ∀ x, f x ∈ st_q_R) : ∫ x, f x ∂μ ∈ st_q_R := by
  rw [st_q_mem, ← integral_conj]; exact integral_congr_ae (.of_forall h)
lemma st_q_half : (1 / 2 : ℂ) ∈ st_q_R := by rw [st_q_im]; norm_num

variable {L N j : ℕ}
/-- real valued functions of the field -/
def st_q_F (L N : ℕ) : Subring (st_Fn L N) where
  carrier := {F | ∀ φ, F φ ∈ st_q_R}
  mul_mem' := fun ha hb φ => mul_mem (ha φ) (hb φ)
  one_mem' := fun _ => one_mem st_q_R
  add_mem' := fun ha hb φ => add_mem (ha φ) (hb φ)
  zero_mem' := fun _ => zero_mem st_q_R
  neg_mem' := fun ha φ => neg_mem (ha φ)
lemma st_q_der {n : ℕ} {F : st_Fn L N} [NeZero L] (h : F ∈ st_q_F L N) (φ : st_Fld L N) (v : Fin n → st_Fld L N) :
    iteratedFDeriv ℝ n F φ v ∈ st_q_R := by
  have h1 : (Complex.conjCLE : ℂ → ℂ) ∘ F = F := funext h
  have h2 := ContinuousLinearEquiv.iteratedFDeriv_comp_left (f := F) (x := φ) Complex.conjCLE (i := n)
  rw [h1] at h2
  rw [st_q_mem]
  conv_rhs => rw [h2]
  rfl
section
variable {α R : Type*} [DecidableEq α] [CommRing R] (S : Subring R) {G : SimpleGraph α}
lemma st_q_ext {K : Finset α → R} (h : ∀ X, K X ∈ S) (X) : ext G K X ∈ S := prod_mem fun _ _ => h _
lemma st_q_circ {I : α → R} {K : Finset α → R} (hI : ∀ b, I b ∈ S) (h : ∀ X, K X ∈ S) (X) : circ G I K X ∈ S :=
  sum_mem fun _ _ => mul_mem (prod_mem fun _ _ => hI _) (st_q_ext S h _)
lemma st_q_Rp {sm Λ} {I : α → R} {K : Finset α → R} {J : α → Finset α → R} (hI : ∀ b, I b ∈ S) (h : ∀ X, K X ∈ S)
    (hJ : ∀ b X, J b X ∈ S) (X) : alg_Rp G sm Λ I K J X ∈ S := by
  classical
  refine sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ => ?_
  split_ifs
  · refine mul_mem (mul_mem (prod_mem fun _ _ => hI _) (st_q_ext S (fun W => sub_mem (h _) ?_) _))
      (prod_mem fun _ _ => mul_mem (prod_mem fun _ _ => hI _) (hJ _ _))
    unfold alg_J; split_ifs
    · exact sum_mem fun _ _ => mul_mem (prod_mem fun _ _ => hI _) (hJ _ _)
    · exact zero_mem S
  · exact zero_mem S
end
variable [NeZero L]
def st_q_V (V : st_Pot L N) : Prop := ∀ x S, V x S ∈ st_q_R
lemma st_q_Vx {V : st_Pot L N} (h : st_q_V V) (x) : st_Vx V x ∈ st_q_F L N := fun _ => sum_mem fun S _ => mul_mem (h x S) (st_q_ofReal _)
lemma st_q_VX {V : st_Pot L N} (h : st_q_V V) (s) : st_VX V s ∈ st_q_F L N := sum_mem fun _ _ => st_q_Vx h _
lemma st_q_pr {F : st_Fn L N} (h : F ∈ st_q_F L N) (n f) : st_pr n F f ∈ st_q_R :=
  mul_mem (st_q_inv (st_q_nat _)) (sum_mem fun _ _ => mul_mem (st_q_ofReal _) (st_q_der h _ _))
lemma st_q_two : (2 : ℂ) ∈ st_q_R := st_q_nat 2
lemma st_q_loc {F : st_Fn L N} (h : F ∈ st_q_F L N) (z X S) : st_loc z X F S ∈ st_q_R := by
  have a := fun n f => st_q_div (st_q_pr h n f) (st_q_nat X.card)
  cases S <;> simp only [st_loc]
  · exact st_q_div (h 0) (st_q_nat _)
  · exact a _ _
  · exact a _ _
  · exact a _ _
  · exact mul_mem (st_q_ofReal _) (sub_mem (a _ _) (mul_mem (mul_mem st_q_two (a _ _)) (st_q_ofReal _)))
  · exact mul_mem (st_q_ofReal _) (sub_mem (a _ _) (mul_mem (mul_mem st_q_two (a _ _)) (st_q_ofReal _)))
lemma st_q_oml {F : st_Fn L N} (h : F ∈ st_q_F L N) (x) : st_oml x F ∈ st_q_F L N :=
  sub_mem h (st_q_Vx (fun _ S => st_q_loc h x {x} S) x)
lemma st_q_Dl {F : st_Fn L N} (C : st_Cov L N) (h : F ∈ st_q_F L N) : mom_Dl C F ∈ st_q_F L N := fun φ =>
  sum_mem fun _ _ => sum_mem fun _ _ => st_q_smul _ (st_q_der h _ _)
lemma st_q_heat {F : st_Fn L N} (c) (C : st_Cov L N) (h : F ∈ st_q_F L N) : st_heat c C F ∈ st_q_F L N := fun φ => by
  refine sum_mem fun m hm => st_q_smul _ ?_; clear hm
  have : (mom_Dl C)^[m] F ∈ st_q_F L N := by
    induction m with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact st_q_Dl C ih
  exact this φ
lemma st_q_FC {A A' : st_Fn L N} (C) (h : A ∈ st_q_F L N) (h' : A' ∈ st_q_F L N) : st_FC C A A' ∈ st_q_F L N :=
  sub_mem (st_q_heat _ _ (mul_mem (st_q_heat _ _ h) (st_q_heat _ _ h'))) (mul_mem h h')
lemma st_q_cs {F : st_Fn L N} {c : ℂ} (hc : c ∈ st_q_R) (h : F ∈ st_q_F L N) : c • F ∈ st_q_F L N := fun φ => mul_mem hc (h φ)
lemma st_q_E {F : st_Fn L N} (Γ) (h : F ∈ st_q_F L N) : st_E Γ F ∈ st_q_F L N := fun _ => st_q_int _ fun _ => h _
lemma st_q_Cv {A A' : st_Fn L N} (C) (h : A ∈ st_q_F L N) (h' : A' ∈ st_q_F L N) : st_Cv C A A' ∈ st_q_F L N :=
  sub_mem (st_q_E _ (mul_mem h h')) (mul_mem (st_q_E _ h) (st_q_E _ h'))
variable {w Γ : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j}
lemma st_q_W (h : st_q_V V) (x) : st_W w V x ∈ st_q_F L N := st_q_cs st_q_half (st_q_oml (st_q_FC _ (st_q_Vx h x) (st_q_VX h _)) x)
lemma st_q_WB (h : st_q_V V) (b : st_Blk L N j) : st_WB w V b ∈ st_q_F L N := sum_mem fun _ _ => st_q_W h _
lemma st_q_I (h : st_q_V V) (b : st_Blk L N j) : st_I w V b ∈ st_q_F L N := fun φ =>
  mul_mem (st_q_exp (neg_mem (st_q_VX h _ φ))) (add_mem (one_mem _) (st_q_WB h b φ))
lemma st_q_EV (h : st_q_V V) : st_q_V (st_EV Γ V) := fun x S => st_q_loc (st_q_E _ (st_q_Vx h x)) x {x} S
lemma st_q_PP (h : st_q_V V) : st_q_V (st_PP w Γ V) := fun x S =>
  st_q_loc (add_mem (st_q_E _ (st_q_W h x)) (st_q_cs st_q_half (st_q_Cv _ (st_q_Vx h x) (st_q_VX h _)))) x {x} S
def st_q_K (K : st_Act L N j) : Prop := ∀ X, K X ∈ st_q_F L N
lemma st_q_KI (h : st_q_V V) (hK : st_q_K K) (X) : st_KI w V K X ∈ st_q_F L N := fun φ =>
  st_q_div (hK X φ) (prod_mem fun b _ => st_q_I h b φ)
lemma st_q_LocX {F : st_Fn L N} (hF : F ∈ st_q_F L N) (X : Finset (st_Blk L N j)) : st_q_V (st_LocX X F) := fun x S => by
  unfold st_LocX; split_ifs
  · exact st_q_loc hF _ _ _
  · exact zero_mem _
lemma st_q_Vh (h : st_q_V V) (hK : st_q_K K) : st_q_V (st_Vh w V K) := fun x S => by
  refine sub_mem (h x S) ?_
  rw [st_Q, Finset.sum_apply, Finset.sum_apply]
  exact sum_mem fun X _ => st_q_LocX (st_q_KI h hK X) X x S
lemma st_q_U (h : st_q_V V) (hK : st_q_K K) : st_q_V (st_U w Γ V K) := fun x S =>
  sub_mem (st_q_EV (st_q_Vh h hK) x S) (st_q_PP (st_q_Vh h hK) x S)
lemma st_q_J (h : st_q_V V) (hK : st_q_K K) (b X) : st_J w V K b X ∈ st_q_F L N := by
  unfold st_J; split_ifs
  · exact neg_mem (sum_mem fun X' _ => st_q_VX (st_q_LocX (st_q_KI h hK X') X') _)
  · exact st_q_VX (st_q_LocX (st_q_KI h hK X) X) _
  · exact zero_mem _
lemma st_q_K2 (h : st_q_V V) (hK : st_q_K K) : st_q_K (st_K2 w V K) := fun X =>
  st_q_circ _ (fun b => sub_mem (st_q_I h b) (st_q_I (st_q_Vh h hK) b)) (fun X => st_q_Rp _ (st_q_I h) hK (st_q_J h hK) X) X
lemma st_q_It (h : st_q_V V) (hK : st_q_K K) (b) : st_It w Γ V K b ∈ st_q_F L N := st_q_I (st_q_U h hK) b
lemma st_q_K3 (h : st_q_V V) (hK : st_q_K K) : st_q_K (st_K3 w Γ V K) := fun X φ =>
  sum_mem fun Y _ => mul_mem (prod_mem fun b _ => st_q_It h hK b φ)
    (st_q_int _ fun ζ => st_q_circ st_q_R (fun b => sub_mem (st_q_I (st_q_Vh h hK) b _) (st_q_It h hK b φ)) (fun Z => st_q_K2 h hK Z _) Y)
lemma st_q_vpi (h : st_q_V V) (B : st_Blk L N (j + 1)) (X) : st_vpi Γ V B X ∈ st_q_F L N := by
  unfold st_vpi; split_ifs
  · exact neg_mem (st_q_cs st_q_half (st_q_Cv _ (st_q_VX h _) (st_q_VX h _)))
  · exact st_q_cs st_q_half (st_q_Cv _ (st_q_VX h _) (st_q_VX h _))
  · exact zero_mem _
lemma st_q_ItB (h : st_q_V V) (hK : st_q_K K) (B) : st_ItB w Γ V K B ∈ st_q_F L N := prod_mem fun b _ => st_q_It h hK b
lemma st_q_K5 (h : st_q_V V) (hK : st_q_K K) : st_q_K (st_K5 w Γ V K) := fun X =>
  st_q_circ _ (fun B => sub_mem (st_q_ItB h hK B) (st_q_I (st_q_U h hK) B))
    (fun X => st_q_Rp _ (st_q_ItB h hK) (st_q_K3 h hK) (st_q_vpi (st_q_Vh h hK)) X) X
variable {γ : ℂ}
lemma st_q_gN (hγ : γ ∈ st_q_R) : st_q_V (st_gN γ : st_Pot L N) := fun x S => by
  unfold st_gN; cases S <;> simp only <;> (try split_ifs) <;> first | exact hγ | exact zero_mem _
lemma st_q_cst (h : st_q_V V) : st_q_V (st_cst V) := fun x S => by
  unfold st_cst; split_ifs <;> first | exact h _ _ | exact zero_mem _
lemma st_q_Vp (hγ : γ ∈ st_q_R) (h : st_q_V V) (hK : st_q_K K) : st_q_V (st_Vp w Γ γ V K) := fun x S =>
  sub_mem (sub_mem (st_q_U h hK x S) (st_q_cst (st_q_U h hK) x S)) (st_q_gN hγ x S)
lemma st_q_Kp (hγ : γ ∈ st_q_R) (h : st_q_V V) (hK : st_q_K K) : st_q_K (st_Kp w Γ γ V K) := fun X =>
  st_q_circ _ (fun B φ => mul_mem (st_q_exp (neg_mem (st_q_VX (st_q_Vp hγ h hK) _ φ)))
      (sub_mem (st_q_WB (st_q_U h hK) B φ) (st_q_WB (st_q_Vp hγ h hK) B φ)))
    (fun X φ => mul_mem (st_q_exp (st_q_VX (fun x S => add_mem (st_q_cst (st_q_U h hK) x S) (st_q_gN hγ x S)) _ φ)) (st_q_K5 h hK X φ)) X
lemma st_q_K0 (hK : st_q_K K) : st_q_K (st_K0 K) := fun X => by
  unfold st_K0; split_ifs
  · exact zero_mem _
  · exact hK X
/-- **Real input gives real output**: what the iteration needs for the clause `st_DB.real` at the next scale. -/
theorem st_real (hγ : γ.im = 0) (h : ∀ x S, (V x S).im = 0) (hK : ∀ X φ, (K X φ).im = 0) :
    (∀ x S, (st_oV w Γ γ V K x S).im = 0) ∧ (∀ x, (st_oU w Γ V K x).im = 0) ∧ ∀ X φ, (st_oK w Γ γ V K X φ).im = 0 := by
  have hV : st_q_V V := fun x S => st_q_im.2 (h x S)
  have hK' := st_q_K0 (K := K) fun X φ => st_q_im.2 (hK X φ)
  exact ⟨fun x S => st_q_im.1 (st_q_Vp (st_q_im.2 hγ) hV hK' x S), fun x => st_q_im.1 (st_q_U hV hK' x one),
    fun X φ => st_q_im.1 (st_q_Kp (st_q_im.2 hγ) hV hK' X φ)⟩
/-- `γ̄` is real for a real background. -/
theorem st_real_gam (h : ∀ x S, (V x S).im = 0) (hK : ∀ X φ, (K X φ).im = 0) (x S) : (st_U w Γ V (st_K0 K) x S).im = 0 :=
  st_q_im.1 (st_q_U (fun x S => st_q_im.2 (h x S)) (st_q_K0 fun X φ => st_q_im.2 (hK X φ)) x S)

/-! ### The next scale -/
variable {q : st_Prm} {g gp Cp CL CR CB : ℝ} {Mc : ℕ → ℕ → ℝ} {w' Γ' : st_Cov L N}
/-- **The output on the background is a background for the next scale**, if its potential lies in the domain there. `γ̄` of the next step is
computed with the matrices `w'`, `Γ'` of the next step, which are arbitrary here; `w' = w + Γ` by `st_wj_succ`. The conclusions `st_Concl` are
used for `V = V̄`, `K = K̄`, `B = 1`. -/
theorem st_next (hj : j + 1 < N) (hb : st_Bg q g Cp (8 * CR) w Γ V K γ) (hc : st_Concl q g gp 1 Cp CL CR CB Mc w Γ γ V K V K)
    (hd : st_DB (j + 1) gp 1 Cp (st_oV w Γ γ V K)) :
    st_Bg q gp Cp (8 * CR) w' Γ' (st_oV w Γ γ V K) (st_oK w Γ γ V K)
      (st_U w' Γ' (st_oV w Γ γ V K) (st_K0 (st_oK w Γ γ V K)) 0 (gg ⟨(0, 0), le_rfl⟩)) where
  dom := hd
  const x y := by rw [hc.bgV x, hc.bgV y]
  no_gv x p := by rw [hc.bgV x]
  symV T hT := (hc.sym T (st_pres_down hj hT) hT V K (hb.symV T (st_pres_down hj hT)) (hb.symK T (st_pres_down hj hT)) hb.adm).2.1
  adm := hc.adm
  symK T hT := (hc.sym T (st_pres_down hj hT) hT V K (hb.symV T (st_pres_down hj hT)) (hb.symK T (st_pres_down hj hT)) hb.adm).2.2
  small := hc.bdK.trans (by norm_num [mul_comm])
  gam := rfl
/-- What the condition on the potential in `st_next` amounts to: the clauses `real`, `u` and the gradient terms other than `φΔφ` hold by
themselves for a real background; the coupling, the mass and the coefficient of `φΔφ` must be controlled. -/
theorem st_next_dom (hb : st_Bg q g Cp (8 * CR) w Γ V K γ) (hc : st_Concl q g gp 1 Cp CL CR CB Mc w Γ γ V K V K)
    (hK : ∀ X φ, (K X φ).im = 0) (hC : 0 ≤ Cp * gp)
    (h4 : gp / 4 ≤ (4 * st_oV w Γ γ V K 0 four).re ∧ (4 * st_oV w Γ γ V K 0 four).re ≤ 4 * gp)
    (h2 : ‖2 * st_oV w Γ γ V K 0 two‖ ≤ 1 * Cp * gp / (L : ℝ) ^ (2 * (j + 1)))
    (hz : ‖st_oV w Γ γ V K 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ Cp * gp) :
    st_DB (j + 1) gp 1 Cp (st_oV w Γ γ V K) := by
  have hc0 : ∀ x, st_oV w Γ γ V K x = st_oV w Γ γ V K 0 := fun x => by rw [hc.bgV x, hc.bgV 0]
  have hγ : γ.im = 0 := by rw [hb.gam]; exact st_real_gam hb.dom.real hK _ _
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  refine ⟨(st_real hγ hb.dom.real hK).1, fun x => by rw [hc.bgV x], fun x => by rw [hc0 x]; exact h4.1, fun x => by rw [hc0 x]; exact h4.2,
    fun x => by rw [hc0 x]; exact h2, fun x S s1 s2 s4 => ?_⟩
  have h0 : ∀ S : sY_Idx 4, 0 ≤ Cp * gp * ((L : ℝ) ^ (j + 1)) ^ (sY_dif S : ℤ) / (L : ℝ) ^ (2 * (j + 1)) := fun S => by positivity
  rw [hc0 x]
  cases S with
  | one => exact absurd rfl s1
  | two => exact absurd rfl s2
  | four => exact absurd rfl s4
  | d1 μ => rw [hc.bgV 0]; simpa using h0 (d1 μ)
  | gg p => rw [hc.bgV 0]; simpa using h0 (gg p)
  | dd p =>
    by_cases hp : p.1.1 = p.1.2
    · have e : st_oV w Γ γ V K 0 (dd p) = st_oV w Γ γ V K 0 (dd ⟨(0, 0), le_rfl⟩) := by rw [hc.bgV 0]; simp [hp]
      rw [e]
      refine hz.trans (le_of_eq ?_)
      have : sY_dif (dd p : sY_Idx 4) = 2 := rfl
      rw [this, ← zpow_natCast ((L : ℝ)) (2 * (j + 1)), ← zpow_natCast (L : ℝ) (j + 1), ← zpow_mul]
      push_cast
      rw [mul_comm ((j : ℤ) + 1) 2, mul_div_assoc, div_self (by positivity), mul_one]
    · have : st_oV w Γ γ V K 0 (dd p) = 0 := by rw [hc.bgV 0]; simp [hp]
      rw [this, norm_zero]; exact h0 (dd p)
end Rg
