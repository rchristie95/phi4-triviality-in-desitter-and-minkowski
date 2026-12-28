import FixedCoupling.RgStF6
import FixedCoupling.RgStF4c
/-! # Package 6: `Loc_x` at a site commutes with the symmetries, for functions that depend on the field near `x` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section loc
variable {L N : ℕ} [NeZero L] (T : sY_Sym 4)
theorem stF_pr_R (n : ℕ) (F : st_Fn L N) (f : (Fin n → norm_Site 4 (L ^ N)) → ℝ) :
    st_pr n (stF_th T F) f = st_pr n F fun y => f fun i => st_act T (y i) := by
  unfold st_pr
  congr 1
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) (stF_perm T : Equiv.Perm (norm_Site 4 (L ^ N))))]
  refine sum_congr rfl fun y _ => ?_
  rw [stF_deriv_R, map_zero]
  congr 2
  funext i; exact stF_R_single T (y i)
theorem stF_pr_near (n : ℕ) {F : st_Fn L N} {Y : Set (norm_Site 4 (L ^ N))} (hF : ContDiff ℝ ∞ F) (hY : norm_Dep F Y)
    {f g : (Fin n → norm_Site 4 (L ^ N)) → ℝ} (h : ∀ y, (∀ i, y i ∈ Y) → f y = g y) : st_pr n F f = st_pr n F g := by
  unfold st_pr
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : ∀ i, y i ∈ Y
  · rw [h y hy]
  · obtain ⟨i, hi⟩ := not_forall.1 hy
    have h0 : iteratedFDeriv ℝ n F 0 (fun i => Pi.single (y i) 1) = 0 := by
      have e := norm_deriv_quot (n := n) (hF.of_le (by exact_mod_cast le_top)) (norm_Dep_van hY) 0
        (Function.update (fun i => (Pi.single (y i) 1 : st_Fld L N)) i 0) (Function.update 0 i (Pi.single (y i) 1)) (fun k => by
          by_cases hk : k = i
          · subst hk; rw [Function.update_self]
            exact fun x hx => Pi.single_eq_of_ne (fun e => hi (by rw [← e]; exact hx)) _
          · rw [Function.update_of_ne hk]; exact Submodule.zero_mem _)
      have e2 : (fun k => Function.update (fun i => (Pi.single (y i) 1 : st_Fld L N)) i 0 k + Function.update (0 : Fin n → st_Fld L N) i (Pi.single (y i) 1) k) =
          fun i => Pi.single (y i) 1 := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [e2] at e; rw [e]
      exact ContinuousMultilinearMap.map_coord_zero _ i (by simp)
    rw [h0, mul_zero, mul_zero]
theorem stF_pr_mul (n : ℕ) (F : st_Fn L N) (c : ℝ) (f : (Fin n → norm_Site 4 (L ^ N)) → ℝ) : st_pr n F (fun y => c * f y) = c * st_pr n F f := by
  unfold st_pr
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  push_cast; ring
theorem stF_u_site (x : norm_Site 4 (L ^ N)) (μ : Fin 4) (y) : st_u x {x} μ y = st_ctr x y μ := by simp [st_u, st_ctr]
theorem stF_M_site (x : norm_Site 4 (L ^ N)) (μ ν : Fin 4) : st_M x {x} μ ν = 0 := by simp [st_M, stF_u_site, st_ctr]
/-- The sites where the coordinates around `x` change sign under reflections. -/
def stF_near (x : norm_Site 4 (L ^ N)) : Set (norm_Site 4 (L ^ N)) := {y | ∀ i, 2 * (y i - x i).val ≠ L ^ N}
theorem stF_ctr_act {x y : norm_Site 4 (L ^ N)} (h : y ∈ stF_near x) (μ : Fin 4) : st_ctr (st_act T x) (st_act T y) (T.σ μ) = T.s μ * st_ctr x y μ := by
  have e : st_act T y (T.σ μ) - st_act T x (T.σ μ) = (T.ε (T.σ μ) : ZMod (L ^ N)) * (y μ - x μ) := by simp [st_act]; ring
  unfold st_ctr sY_Sym.s
  rw [e]
  rcases T.hε (T.σ μ) with h1 | h1 <;> rw [h1]
  · simp
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [ZMod.valMinAbs_neg_of_ne_half (h μ)]; push_cast; ring
/-- `Loc_x` at the symmetrised labels. -/
theorem stF_locx_dd (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) (μ ν : Fin 4) : st_locx x F (dd (sY_sP μ ν)) = ((if μ = ν then 2 else 1 : ℝ)⁻¹ : ℝ) *
    st_pr 2 F fun y => st_ctr x (y 0) μ * st_ctr x (y 0) ν + st_ctr x (y 1) μ * st_ctr x (y 1) ν := by
  simp only [st_locx, st_loc, stF_u_site, stF_M_site, sY_kap, card_singleton]
  by_cases h : μ = ν
  · subst h; simp [sY_sP]
  · by_cases h' : μ ≤ ν
    · simp [sY_sP, h, h']
    · simp [sY_sP, h, h', Ne.symm h, mul_comm]
theorem stF_locx_gg (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) (μ ν : Fin 4) : st_locx x F (gg (sY_sP μ ν)) = ((if μ = ν then 2 else 1 : ℝ)⁻¹ : ℝ) *
    st_pr 2 F fun y => st_ctr x (y 0) μ * st_ctr x (y 1) ν + st_ctr x (y 0) ν * st_ctr x (y 1) μ := by
  simp only [st_locx, st_loc, stF_u_site, stF_M_site, sY_kap, card_singleton]
  by_cases h : μ = ν
  · subst h; simp [sY_sP]
  · by_cases h' : μ ≤ ν
    · simp [sY_sP, h, h']
    · simp [sY_sP, h, h', Ne.symm h, add_comm]
/-- **`Loc_x` commutes with the symmetries.** -/
theorem stF_locx_act {F : st_Fn L N} {x : norm_Site 4 (L ^ N)} (hF : ContDiff ℝ ∞ F) (hd : norm_Dep F (stF_near x)) (S : sY_Idx 4) :
    st_locx (st_act T x) (stF_th T F) (T.lab S) = T.sg S * st_locx x F S := by
  have key : ∀ {n : ℕ} (f g : (Fin n → norm_Site 4 (L ^ N)) → ℝ) (c : ℝ), (∀ y, (∀ i, y i ∈ stF_near x) → f (fun i => st_act T (y i)) = c * g y) →
      st_pr n (stF_th T F) f = c * st_pr n F g := fun {n} f g c h => by
    rw [stF_pr_R, ← stF_pr_mul]; exact stF_pr_near n hF hd h
  have k : ∀ p : sY_Pr 4, sY_sP p.1.1 p.1.2 = p := sY_sP_self
  cases S with
  | one => simp [sY_Sym.lab, sY_Sym.sg, st_locx, st_loc, stF_th_eq]
  | two =>
    simp only [sY_Sym.lab, sY_Sym.sg, st_locx, st_loc, card_singleton]
    rw [key _ (fun _ => 1) 1 (fun _ _ => (one_mul _).symm)]; simp
  | four =>
    simp only [sY_Sym.lab, sY_Sym.sg, st_locx, st_loc, card_singleton]
    rw [key _ (fun _ => 1) 1 (fun _ _ => (one_mul _).symm)]; simp
  | d1 μ =>
    simp only [sY_Sym.lab, sY_Sym.sg, st_locx, st_loc, card_singleton, stF_u_site]
    rw [key _ (fun y => st_ctr x (y 0) μ + st_ctr x (y 1) μ) (T.s μ) (fun y hy => by rw [stF_ctr_act T (hy 0), stF_ctr_act T (hy 1)]; ring)]
    simp
  | dd p =>
    have e := stF_locx_dd x F p.1.1 p.1.2
    rw [k p] at e; rw [e]
    simp only [sY_Sym.lab, sY_Sym.sg, stF_locx_dd, T.σ.injective.eq_iff]
    rw [key _ (fun y => st_ctr x (y 0) p.1.1 * st_ctr x (y 0) p.1.2 + st_ctr x (y 1) p.1.1 * st_ctr x (y 1) p.1.2) (T.s p.1.1 * T.s p.1.2) (fun y hy => by
      rw [stF_ctr_act T (hy 0), stF_ctr_act T (hy 1), stF_ctr_act T (hy 0), stF_ctr_act T (hy 1)]; ring)]
    push_cast; ring
  | gg p =>
    have e := stF_locx_gg x F p.1.1 p.1.2
    rw [k p] at e; rw [e]
    simp only [sY_Sym.lab, sY_Sym.sg, stF_locx_gg, T.σ.injective.eq_iff]
    rw [key _ (fun y => st_ctr x (y 0) p.1.1 * st_ctr x (y 1) p.1.2 + st_ctr x (y 0) p.1.2 * st_ctr x (y 1) p.1.1) (T.s p.1.1 * T.s p.1.2) (fun y hy => by
      rw [stF_ctr_act T (hy 0), stF_ctr_act T (hy 1), stF_ctr_act T (hy 0), stF_ctr_act T (hy 1)]; ring)]
    push_cast; ring
theorem stF_oml_act {F : st_Fn L N} {x : norm_Site 4 (L ^ N)} (hF : ContDiff ℝ ∞ F) (hd : norm_Dep F (stF_near x)) :
    st_oml (st_act T x) (stF_th T F) = stF_th T (st_oml x F) := by
  unfold st_oml
  rw [map_sub, stF_Vx_sym T (stF_locx_act T hF hd) x]
end loc

section env
variable {E : st_Env}
theorem stF_nb_diff {L N j : ℕ} [NeZero L] (hj : j ≤ N) {k : ℕ} {x y : norm_Site 4 (L ^ N)} (h : y ∈ st_nb k (st_bk j x : st_Blk L N j)) :
    ∃ z : Fin 4 → ℤ, (∀ i, |z i| ≤ (k + 1) * (L : ℤ) ^ j) ∧ ∀ i, y i = x i + (z i : ZMod (L ^ N)) := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨m, hm, e⟩ := stF_self_nb hj 0 x
  refine ⟨fun i => n i - m i, fun i => ?_, fun i => ?_⟩
  · have h1 := hn i
    have h2 := hm i
    simp only [sob_sh] at h1 h2
    push_cast at h1 h2
    rw [abs_le]; dsimp only; constructor <;> nlinarith
  · rw [← e]; simp only [sob_pi]; push_cast; ring
theorem stF_nb_near (hE : E.Ok) {k : ℕ} (hk : k ≤ 15) (x : E.Site) : st_nb k (st_bk (E.j + 1) x : E.Bp) ⊆ stF_near x := by
  intro y hy i h
  have hj := hE.sc.hj
  have hL := hE.sc.hL
  obtain ⟨z, hz, h1⟩ := stF_nb_diff hj.le hy
  have hp : (0 : ℤ) < (E.L : ℤ) ^ (E.j + 1) := pow_pos (by omega) _
  have h2 : 81 * (E.L : ℤ) ^ (E.j + 1) ≤ (E.L ^ E.N : ℕ) := by
    have : E.L * E.L ^ (E.j + 1) ≤ E.L ^ E.N := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hj
    have h3 : 81 * E.L ^ (E.j + 1) ≤ E.L ^ E.N := (Nat.mul_le_mul_right _ hL).trans this
    exact_mod_cast h3
  have h3 : |z i| ≤ 16 * (E.L : ℤ) ^ (E.j + 1) := (hz i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hk) hp.le)
  have h4 : y i - x i = ((z i : ℤ) : ZMod (E.L ^ E.N)) := by rw [h1 i]; ring
  have h5 : ((2 * z i : ℤ) : ZMod (E.L ^ E.N)) = 0 := by
    have : ((2 * (y i - x i).val : ℕ) : ZMod (E.L ^ E.N)) = 0 := by rw [h]; exact ZMod.natCast_self _
    push_cast at this ⊢
    rwa [ZMod.natCast_zmod_val, h4] at this
  have h6 : 2 * z i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h5) ?_
    rw [abs_mul, abs_two]; linarith
  have h7 : z i = 0 := by omega
  rw [h4, h7] at h
  simp only [Int.cast_zero, ZMod.val_zero, mul_zero] at h
  exact (pow_ne_zero E.N (NeZero.ne E.L)) h.symm
end env
end Rg
