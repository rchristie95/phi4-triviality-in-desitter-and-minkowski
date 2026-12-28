import FixedCoupling.RgStF7
/-! # Package 6: `SpecT_bg` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section sym
variable {L N j : ℕ} [NeZero L]
/-- The block of a site given by an integer. -/
theorem stF_bk_int (hj : j ≤ N) {x : norm_Site 4 (L ^ N)} {i : Fin 4} {q r : ℤ} (hr : 0 ≤ r) (hr' : r < (L : ℤ) ^ j)
    (h : x i = ((q * (L : ℤ) ^ j + r : ℤ) : ZMod (L ^ N))) : (st_bk j x : st_Blk L N j) i = (q : ZMod (L ^ (N - j))) := by
  have hR : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) j
  have hn : (0 : ℤ) < (L : ℤ) ^ (N - j) := pow_pos (by exact_mod_cast NeZero.pos L) _
  have hM : ((L ^ N : ℕ) : ℤ) = (L : ℤ) ^ (N - j) * (L : ℤ) ^ j := by push_cast; rw [← pow_add]; congr 1; omega
  have h1 : (((st_bk j x : st_Blk L N j) i).val : ℤ) = q % (L : ℤ) ^ (N - j) := by
    rw [st_bk_val hj]
    push_cast
    have h2 : (((x i).val : ℕ) : ℤ) = (q % (L : ℤ) ^ (N - j)) * (L : ℤ) ^ j + r := by
      rw [h, ZMod.val_intCast, hM]
      have e : q * (L : ℤ) ^ j + r = ((q % (L : ℤ) ^ (N - j)) * (L : ℤ) ^ j + r) + ((L : ℤ) ^ (N - j) * (L : ℤ) ^ j) * (q / (L : ℤ) ^ (N - j)) := by
        linear_combination (-(L : ℤ) ^ j) * Int.emod_add_mul_ediv q ((L : ℤ) ^ (N - j))
      rw [e, Int.add_mul_emod_self_left]
      refine Int.emod_eq_of_lt ?_ ?_
      · have := Int.emod_nonneg q hn.ne'; positivity
      · have a : q % (L : ℤ) ^ (N - j) + 1 ≤ (L : ℤ) ^ (N - j) := Int.emod_lt_of_pos q hn
        nlinarith
    rw [h2, Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hR.ne', Int.ediv_eq_zero_of_lt hr hr', add_zero]
  have h3 : (((st_bk j x : st_Blk L N j) i).val : ZMod (L ^ (N - j))) = ((q % (L : ℤ) ^ (N - j) : ℤ) : ZMod (L ^ (N - j))) := by
    rw [← h1]; push_cast; rfl
  rw [ZMod.natCast_zmod_val] at h3
  rw [h3]
  have := ZMod.intCast_mod q (L ^ (N - j))
  push_cast at this
  rw [← this]
/-- The symmetries that preserve the blocks: enough of them. -/
theorem stF_good (hj : j ≤ N) {T : sY_Sym 4} (h : ∀ i, (T.ε i = 1 ∧ ∃ c : ℤ, T.t i = c * (L : ℤ) ^ j) ∨ (T.ε i = -1 ∧ ∃ c : ℤ, T.t i = c * (L : ℤ) ^ j - 1)) :
    st_pres L N j T := by
  have hR : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) j
  have key : ∀ (x : norm_Site 4 (L ^ N)) i, ∃ q r : ℤ, 0 ≤ r ∧ r < (L : ℤ) ^ j ∧ x i = ((q * (L : ℤ) ^ j + r : ℤ) : ZMod (L ^ N)) := fun x i =>
    ⟨(x i).val / (L : ℤ) ^ j, (x i).val % (L : ℤ) ^ j, Int.emod_nonneg _ hR.ne', Int.emod_lt_of_pos _ hR, by
      rw [Int.ediv_mul_add_emod]; simp⟩
  intro x y hxy
  funext i
  have e := congrFun hxy (T.σ.symm i)
  obtain ⟨q, r, a, b, hx⟩ := key x (T.σ.symm i)
  obtain ⟨q', r', a', b', hy⟩ := key y (T.σ.symm i)
  rw [stF_bk_int hj a b hx, stF_bk_int hj a' b' hy] at e
  rcases h i with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩
  · rw [stF_bk_int (x := st_act T x) (q := q + c) hj a b (by simp only [st_act, hx, h1, hc]; push_cast; ring),
      stF_bk_int (x := st_act T y) (q := q' + c) hj a' b' (by simp only [st_act, hy, h1, hc]; push_cast; ring)]
    push_cast; rw [e]
  · rw [stF_bk_int (x := st_act T x) (q := -q + (c - 1)) (r := (L : ℤ) ^ j - 1 - r) hj (by omega) (by omega)
        (by simp only [st_act, hx, h1, hc]; push_cast; ring),
      stF_bk_int (x := st_act T y) (q := -q' + (c - 1)) (r := (L : ℤ) ^ j - 1 - r') hj (by omega) (by omega)
        (by simp only [st_act, hy, h1, hc]; push_cast; ring)]
    push_cast; rw [e]
/-- The translations. -/
def stF_tr (t : Fin 4 → ℤ) : sY_Sym 4 := ⟨1, fun _ => 1, fun _ => Or.inl rfl, t⟩
/-- The reflection of the coordinate `μ` that maps the block at `0` to itself. -/
def stF_rf (R : ℤ) (μ : Fin 4) : sY_Sym 4 := ⟨1, fun i => if i = μ then -1 else 1, fun i => by split_ifs <;> simp, fun i => if i = μ then R - 1 else 0⟩
/-- A transposition of two coordinates. -/
def stF_sw (μ : Fin 4) : sY_Sym 4 := ⟨Equiv.swap 0 μ, fun _ => 1, fun _ => Or.inl rfl, 0⟩
theorem stF_lab_id {T : sY_Sym 4} (h : T.σ = 1) (S : sY_Idx 4) : T.lab S = S := by
  cases S <;> simp [sY_Sym.lab, h, sY_sP_self]
theorem stF_sg_tr (t : Fin 4 → ℤ) (S : sY_Idx 4) : (stF_tr t).sg S = 1 := by cases S <;> simp [sY_Sym.sg, sY_Sym.s, stF_tr]
theorem stF_Q_blk (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) {x y : norm_Site 4 (L ^ N)} (h : (st_bk j x : st_Blk L N j) = st_bk j y) :
    st_Q w V K x = st_Q w V K y := by
  unfold st_Q
  rw [Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun X _ => ?_
  funext S; unfold st_LocX; rw [h]
end sym

theorem st_T_bg (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h3i : Spec3i) (h5d : Spec5d) : SpecT_bg := by
  intro E hE γ Vb Kb hb
  have hj' := hE.sc.hj.le
  have hj : E.j ≤ E.N := by omega
  have aK := stF_K0_adm hb.adm
  set k := st_K0 Kb with hk
  set A := st_Vh E.w Vb k with hA
  -- `V̂` is symmetric
  have sA : ∀ T, st_pres E.L E.N E.j T → st_SymV T A A := fun T hT => by
    obtain ⟨τ, h⟩ := stF_tau_exists hj hT
    exact (stF_6h h1a h2a h2e h3i h5d hE hT h aK (hb.symV T hT) (stF_SymK0 (hb.symK T hT))).2.2.1
  -- `V̂` is constant
  have cA : ∀ x, A x = A 0 := fun x => by
    let b : E.Bk := st_bk E.j x
    let T : sY_Sym 4 := stF_tr fun i => ((b i).val : ℤ) * (E.L : ℤ) ^ E.j
    have hT : st_pres E.L E.N E.j T := stF_good hj fun i => Or.inl ⟨rfl, (b i).val, rfl⟩
    have e : st_act T (0 : E.Site) = st_cor b := by
      funext i; simp [T, st_act, stF_tr, st_cor, mom_pr, st_co, mul_comm]
    have h1 : A (st_cor b) = A 0 := by
      funext S
      have := sA T hT 0 S
      rwa [e, stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul] at this
    rw [← h1]
    simp only [hA, st_Vh, Pi.sub_apply]
    rw [hb.const x (st_cor b), stF_Q_blk _ _ _ (stF_bk_cor hj b).symm]
  have sU : ∀ T, st_SymV T A A → st_SymV T (st_U E.w E.Γ Vb k) (st_U E.w E.Γ Vb k) := fun T h =>
    stF_SymV_sub T (stF_EV_sym T h1a h2a h5d hE h) (stF_PP_sym T h1a h2a h2e h5d hE h)
  set U := st_U E.w E.Γ Vb k with hU
  have cU : ∀ x, U x = U 0 := fun x => by
    have h := sU (stF_tr fun i => ((x i).val : ℤ)) fun y S => by
      rw [cA, cA y, stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul]
    funext S
    have := h 0 S
    rw [stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul] at this
    rw [← this]; congr 1
    funext i; simp [st_act, stF_tr]
  have gU : ∀ T, st_pres E.L E.N E.j T → ∀ S, U 0 (T.lab S) = T.sg S * U 0 S := fun T hT S => by
    have := sU T (sA T hT) 0 S; rwa [cU] at this
  have hrf : ∀ μ, st_pres E.L E.N E.j (stF_rf ((E.L : ℤ) ^ E.j) μ) := fun μ => stF_good hj fun i => by
    by_cases h : i = μ
    · exact Or.inr ⟨by simp [stF_rf, h], 1, by simp [stF_rf, h]⟩
    · exact Or.inl ⟨by simp [stF_rf, h], 0, by simp [stF_rf, h]⟩
  have hsw : ∀ μ, st_pres E.L E.N E.j (stF_sw μ) := fun μ => stF_good hj fun i => Or.inl ⟨rfl, 0, by simp [stF_sw]⟩
  have neg : ∀ {z : ℂ}, z = ((-1 : ℝ) : ℂ) * z → z = 0 := fun {z} h => by
    push_cast at h; linear_combination (1 / 2 : ℂ) * h
  refine ⟨cU, fun μ => ?_, fun p hp => ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
  · refine neg ?_
    have := gU _ (hrf μ) (d1 μ)
    rw [stF_lab_id rfl] at this
    rwa [show (stF_rf ((E.L : ℤ) ^ E.j) μ).sg (d1 μ) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf]] at this
  · refine neg ?_
    have := gU _ (hrf p.1.1) (dd p)
    rw [stF_lab_id rfl] at this
    rwa [show (stF_rf ((E.L : ℤ) ^ E.j) p.1.1).sg (dd p) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf, Ne.symm hp]] at this
  · refine neg ?_
    have := gU _ (hrf p.1.1) (gg p)
    rw [stF_lab_id rfl] at this
    rwa [show (stF_rf ((E.L : ℤ) ^ E.j) p.1.1).sg (gg p) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf, Ne.symm hp]] at this
  all_goals
    have hl : sY_sP ((stF_sw p.1.1).σ 0) ((stF_sw p.1.1).σ 0) = p := by
      simp only [stF_sw, Equiv.swap_apply_left]
      conv_lhs => rw [show sY_sP p.1.1 p.1.1 = sY_sP p.1.1 p.1.2 by rw [← hp]]
      exact sY_sP_self p
  · have := gU _ (hsw p.1.1) (gg ⟨(0, 0), le_rfl⟩)
    simp only [sY_Sym.lab, hl] at this
    rw [this, hb.gam]; simp [sY_Sym.sg, sY_Sym.s, stF_sw, hU, hk]
  · have := gU _ (hsw p.1.1) (dd ⟨(0, 0), le_rfl⟩)
    simp only [sY_Sym.lab, hl] at this
    rw [this]; simp [sY_Sym.sg, sY_Sym.s, stF_sw]
end Rg
