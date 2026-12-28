import FixedCoupling.RgStA2
/-!
# Package 1, part 3: `Loc_x` at a site is a projection. Spec1e
`stA_locx_*`: the 27 coefficients in terms of the second and fourth derivative at zero field.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N : ℕ} [NeZero L]
/-- The second derivative at zero. -/
noncomputable def stA_B (F : st_Fn L N) (v w : st_Fld L N) : ℂ := iteratedFDeriv ℝ 2 F 0 ![v, w]
/-- The fourth derivative at zero in the constant direction. -/
noncomputable def stA_Q (F : st_Fn L N) : ℂ := iteratedFDeriv ℝ 4 F 0 fun _ _ => 1
theorem stA_pr_prod (n : ℕ) (F : st_Fn L N) (g : Fin n → st_Fld L N) :
    st_pr n F (fun y => ∏ i, g i (y i)) = (n.factorial : ℂ)⁻¹ * iteratedFDeriv ℝ n F 0 g := by
  unfold st_pr
  congr 1
  have : g = fun i => ∑ y, g i y • (Pi.single y 1 : st_Fld L N) := by
    ext i y; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [this]
  change _ = (iteratedFDeriv ℝ n F 0).toMultilinearMap _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MultilinearMap.map_smul_univ, Complex.real_smul]; rfl
theorem stA_pr_add (n : ℕ) (F : st_Fn L N) (f g) : st_pr n F (fun y => f y + g y) = st_pr n F f + st_pr n F g := by
  simp only [st_pr, Complex.ofReal_add, add_mul, sum_add_distrib, mul_add]
theorem stA_pr_two (F : st_Fn L N) (v w : st_Fld L N) : st_pr 2 F (fun y => v (y 0) * w (y 1)) = stA_B F v w / 2 := by
  have := stA_pr_prod 2 F ![v, w]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this, stA_B]; norm_num [Nat.factorial]; ring
/-- The coordinate relative to `x`. -/
def stA_cr (x : norm_Site 4 (L ^ N)) (μ : Fin 4) : st_Fld L N := fun y => st_ctr x y μ
lemma stA_u_eq (x : norm_Site 4 (L ^ N)) (μ : Fin 4) (y) : st_u x {x} μ y = stA_cr x μ y := by
  simp [st_u, st_ctr, stA_cr]
lemma stA_M_eq (x : norm_Site 4 (L ^ N)) (μ ν : Fin 4) : st_M x {x} μ ν = 0 := by
  simp [st_M, stA_u_eq, stA_cr, st_ctr]

variable (x : norm_Site 4 (L ^ N)) (F : st_Fn L N)
lemma stA_pr_one_four : st_pr 4 F (fun _ => 1) = stA_Q F / 24 := by
  have := stA_pr_prod 4 F fun _ _ => 1
  simp only [Finset.prod_const_one] at this
  rw [this, stA_Q]; norm_num [Nat.factorial]; ring
lemma stA_pr_one_two : st_pr 2 F (fun _ => 1) = stA_B F 1 1 / 2 := by
  have := stA_pr_two F 1 1
  simpa using this
lemma stA_pr_fst (v : st_Fld L N) : st_pr 2 F (fun y => v (y 0)) = stA_B F v 1 / 2 := by
  have := stA_pr_two F v 1
  simpa using this
lemma stA_pr_snd (v : st_Fld L N) : st_pr 2 F (fun y => v (y 1)) = stA_B F 1 v / 2 := by
  have := stA_pr_two F 1 v
  simpa using this
lemma stA_locx_one : st_locx x F one = F 0 := by simp [st_locx, st_loc]
lemma stA_locx_four : st_locx x F four = stA_Q F / 24 := by simp only [st_locx, st_loc, stA_pr_one_four]; simp
lemma stA_locx_two : st_locx x F two = stA_B F 1 1 / 2 := by simp only [st_locx, st_loc, stA_pr_one_two]; simp
lemma stA_locx_d1 (μ) : st_locx x F (d1 μ) = (stA_B F (stA_cr x μ) 1 + stA_B F 1 (stA_cr x μ)) / 2 := by
  simp only [st_locx, st_loc, stA_u_eq]
  rw [stA_pr_add, stA_pr_fst, stA_pr_snd]; simp; ring
lemma stA_locx_dd (p : sY_Pr 4) : st_locx x F (dd p) = ((sY_kap p)⁻¹ : ℝ) *
    ((stA_B F (stA_cr x p.1.1 * stA_cr x p.1.2) 1 + stA_B F 1 (stA_cr x p.1.1 * stA_cr x p.1.2)) / 2) := by
  simp only [st_locx, st_loc, stA_u_eq, stA_M_eq]
  have h1 := stA_pr_fst F (stA_cr x p.1.1 * stA_cr x p.1.2)
  have h2 := stA_pr_snd F (stA_cr x p.1.1 * stA_cr x p.1.2)
  simp only [Pi.mul_apply] at h1 h2
  rw [stA_pr_add, h1, h2]; simp; left; ring
lemma stA_locx_gg (p : sY_Pr 4) : st_locx x F (gg p) = ((sY_kap p)⁻¹ : ℝ) *
    ((stA_B F (stA_cr x p.1.1) (stA_cr x p.1.2) + stA_B F (stA_cr x p.1.2) (stA_cr x p.1.1)) / 2) := by
  simp only [st_locx, st_loc, stA_u_eq, stA_M_eq]
  rw [stA_pr_add, stA_pr_two, stA_pr_two]; simp; left; ring

/-! ### Linearity -/
variable {F} {G : st_Fn L N}
lemma stA_iter_lin (n : ℕ) (a : ℂ) (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) (v) :
    iteratedFDeriv ℝ n (a • F + G) 0 v = a * iteratedFDeriv ℝ n F 0 v + iteratedFDeriv ℝ n G 0 v := by
  have h1 := hF.of_le (mom_le n)
  have h2 := hG.of_le (mom_le n)
  have h3 : ContDiffAt ℝ n (a • F) 0 := h1.const_smul a
  rw [iteratedFDeriv_add_apply h3 h2, iteratedFDeriv_const_smul_apply h1]; rfl
theorem stA_locx_lin (a : ℂ) (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) :
    st_locx x (a • F + G) = a • st_locx x F + st_locx x G := by
  have hB : ∀ v w, stA_B (a • F + G) v w = a * stA_B F v w + stA_B G v w := fun v w => stA_iter_lin 2 a hF hG _
  have hQ : stA_Q (a • F + G) = a * stA_Q F + stA_Q G := stA_iter_lin 4 a hF hG _
  funext S
  change _ = a * st_locx x F S + st_locx x G S
  cases S with
  | one => simp only [stA_locx_one]; rfl
  | two => simp only [stA_locx_two, hB]; ring
  | four => simp only [stA_locx_four, hQ]; ring
  | d1 μ => simp only [stA_locx_d1, hB]; ring
  | dd p => simp only [stA_locx_dd, hB]; ring
  | gg p => simp only [stA_locx_gg, hB]; ring

/-! ### Derivatives of the monomials -/
lemma stA_dd_clm (l : st_Fld L N →L[ℝ] ℂ) (v) : stA_dd v (fun φ => l φ) = fun _ => l v := by funext φ; simp [stA_dd]
lemma stA_dd_const (a : ℂ) (v : st_Fld L N) : stA_dd v (fun _ => a) = 0 := by funext φ; simp [stA_dd]
lemma stA_sm {n : ℕ∞ω} {F G : st_Fn L N} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) : ContDiff ℝ n (F * G) := hF.mul hG
/-- Second derivative of a product of two linear forms, at any field. -/
lemma stA_two_lin (l m : st_Fld L N →L[ℝ] ℂ) (φ v w) :
    iteratedFDeriv ℝ 2 ((fun φ => l φ) * (fun φ => m φ)) φ ![v, w] = l v * m w + l w * m v := by
  have hl : ContDiff ℝ ∞ fun φ => l φ := l.contDiff
  have hm : ContDiff ℝ ∞ fun φ => m φ := m.contDiff
  have c : ∀ a : ℂ, ContDiff ℝ ∞ fun _ : st_Fld L N => a := fun a => contDiff_const
  rw [stA_two (stA_sm hl hm), stA_dd_mul hl hm, stA_dd_clm, stA_dd_clm,
    stA_dd_add (stA_sm (c _) hm) (stA_sm hl (c _)), stA_dd_mul (c _) hm, stA_dd_mul hl (c _),
    stA_dd_clm, stA_dd_clm, stA_dd_const, stA_dd_const]
  simp; ring
lemma stA_dd_pow (l : st_Fld L N →L[ℝ] ℂ) (c : ℂ) (k : ℕ) (v) : stA_dd v (fun φ => c * l φ ^ (k + 1)) = fun φ => c * (k + 1) * l v * l φ ^ k := by
  funext φ
  have h : HasFDerivAt (fun φ => l φ) l φ := l.hasFDerivAt
  have h2 := (h.pow (k + 1)).const_mul c
  rw [stA_dd, h2.fderiv]; simp; ring
lemma stA_pow4 (l : st_Fld L N →L[ℝ] ℂ) : ((fun φ => l φ) * ((fun φ => l φ) * ((fun φ => l φ) * (fun φ => l φ)))) = fun φ => 1 * l φ ^ (3 + 1) := by
  funext φ; simp only [Pi.mul_apply]; ring
/-- Second derivative of a fourth power. -/
lemma stA_two_pow (l : st_Fld L N →L[ℝ] ℂ) (φ v w) :
    iteratedFDeriv ℝ 2 ((fun φ => l φ) * ((fun φ => l φ) * ((fun φ => l φ) * (fun φ => l φ)))) φ ![v, w] = 12 * l φ ^ 2 * (l v * l w) := by
  have hl : ContDiff ℝ ∞ fun φ => l φ := l.contDiff
  rw [stA_two (stA_sm hl (stA_sm hl (stA_sm hl hl))), stA_pow4, stA_dd_pow, stA_dd_pow]; push_cast; ring

/-- The quadratic form of a monomial. -/
noncomputable def stA_pol (S : sY_Idx 4) (x : norm_Site 4 (L ^ N)) (v w : st_Fld L N) : ℂ :=
  ∑ i, (stA_a S x i v * stA_b S x i w + stA_a S x i w * stA_b S x i v)
lemma stA_it_add {n : ℕ} {F G : st_Fn L N} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) (φ) : iteratedFDeriv ℝ n (F + G) φ = iteratedFDeriv ℝ n F φ + iteratedFDeriv ℝ n G φ :=
  iteratedFDeriv_add_apply hF.contDiffAt hG.contDiffAt
lemma stA_sma {n : ℕ∞ω} {F G : st_Fn L N} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) : ContDiff ℝ n (F + G) := hF.add hG
/-- Second derivative of a monomial at any field. -/
theorem stA_mon_two (S : sY_Idx 4) (φ v w) : iteratedFDeriv ℝ 2 (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) φ ![v, w] =
    stA_pol S x v w + if S = four then 12 * (φ x : ℂ) ^ 2 * ((v x : ℂ) * (w x : ℂ)) else 0 := by
  have sm : ∀ l : st_Fld L N →L[ℝ] ℂ, ContDiff ℝ (2 : ℕ) fun φ => l φ := fun l => l.contDiff
  have s2 : ∀ i, ContDiff ℝ (2 : ℕ) ((fun φ => stA_a S x i φ) * (fun φ => stA_b S x i φ)) := fun i => stA_sm (sm _) (sm _)
  have s4 : ContDiff ℝ (2 : ℕ) (if S = four then (fun φ => stA_ev x φ) * ((fun φ => stA_ev x φ) * ((fun φ => stA_ev x φ) * (fun φ => stA_ev x φ))) else 0) := by
    split_ifs
    · exact stA_sm (sm _) (stA_sm (sm _) (stA_sm (sm _) (sm _)))
    · exact contDiff_const
  have s0 : ContDiff ℝ (2 : ℕ) (fun _ : st_Fld L N => if S = one then (1 : ℂ) else 0) := contDiff_const
  rw [stA_mon_fun, Fin.sum_univ_two, stA_it_add (stA_sma s0 s4) (stA_sma (s2 0) (s2 1)),
    stA_it_add s0 s4, stA_it_add (s2 0) (s2 1), iteratedFDeriv_const_of_ne (by norm_num)]
  change (0 : ℂ) + iteratedFDeriv ℝ 2 (_ : st_Fn L N) φ ![v, w] + (iteratedFDeriv ℝ 2 (_ : st_Fn L N) φ ![v, w] + iteratedFDeriv ℝ 2 (_ : st_Fn L N) φ ![v, w]) = _
  rw [stA_two_lin, stA_two_lin, stA_pol, Fin.sum_univ_two, zero_add, add_comm]
  congr 1
  split_ifs
  · rw [stA_two_pow]; rfl
  · change iteratedFDeriv ℝ 2 (fun _ => (0 : ℂ)) φ ![v, w] = 0
    rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl
/-- Fourth derivative. -/
theorem stA_mon_Q (S : sY_Idx 4) : stA_Q (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) = if S = four then 24 else 0 := by
  by_cases h : S = four
  · subst h
    simp only [ite_true]
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (1 : st_Fld L N)).iteratedFDeriv_comp_right
      ((stA_mon_pol (four : sY_Idx 4) x).1.of_le (mom_le 4)) (0 : ℝ) (i := 4) le_rfl
    have h2 := congrFun (congrArg DFunLike.coe h1) fun _ => 1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    have h3 : stA_Q (fun φ : st_Fld L N => (st_mon four φ x : ℂ)) = iteratedFDeriv ℝ 4 (fun φ : st_Fld L N => (st_mon four φ x : ℂ)) 0 fun _ => 1 := rfl
    rw [h3, ← h2, ← iteratedDeriv_eq_iteratedFDeriv]
    have e : ((fun φ : st_Fld L N => (st_mon four φ x : ℂ)) ∘ (ContinuousLinearMap.toSpanSingleton ℝ (1 : st_Fld L N))) = fun t : ℝ => ((t ^ 4 : ℝ) : ℂ) := by
      ext t; simp [st_mon, ContinuousLinearMap.toSpanSingleton_apply]
    rw [e]
    have d : ∀ (c : ℝ) (k : ℕ), deriv (fun t : ℝ => ((c * t ^ (k + 1) : ℝ) : ℂ)) = fun t : ℝ => ((c * (k + 1) * t ^ k : ℝ) : ℂ) := fun c k => by
      funext t
      have := ((hasDerivAt_pow (k + 1) t).const_mul c).ofReal_comp
      rw [this.deriv, add_tsub_cancel_right]; push_cast; ring
    have e2 : (fun t : ℝ => ((t ^ 4 : ℝ) : ℂ)) = fun t : ℝ => ((1 * t ^ (3 + 1) : ℝ) : ℂ) := by funext t; norm_num
    rw [e2, iteratedDeriv_succ', d, iteratedDeriv_succ', d, iteratedDeriv_succ', d, iteratedDeriv_succ', d, iteratedDeriv_zero]
    norm_num
  · rw [ite_eq_right h, stA_Q, norm_deriv_zero (stA_mon_pol S x).2 4 (by cases S <;> simp_all [sY_deg])]; rfl
/-! ### The table of pairings, from `RgSY5` -/
lemma stA_pi (y : norm_Site 4 (L ^ N)) : ∃ x' : sY_Site 4, con_pi x' = y := ⟨fun i => (y i).val, by funext i; simp [con_pi]⟩
lemma stA_pi_add {M : ℕ} (x : sY_Site 4) (μ) : (con_pi x : norm_Site 4 M) + Pi.single μ 1 = con_pi (x + sY_e μ) := by
  funext i; by_cases h : i = μ
  · subst h; simp [con_pi, sY_e]
  · simp [con_pi, sY_e, h]
lemma stA_pi_sub {M : ℕ} (x : sY_Site 4) (μ) : (con_pi x : norm_Site 4 M) - Pi.single μ 1 = con_pi (x - sY_e μ) := by
  funext i; by_cases h : i = μ
  · subst h; simp [con_pi, sY_e]
  · simp [con_pi, sY_e, h]
/-- The quadratic form of a monomial, on `ℤ⁴`. -/
theorem stA_pol_lift (S : sY_Idx 4) (x' : sY_Site 4) (v w : st_Fld L N) :
    stA_pol S (con_pi x') v w = (sY_pol S (con_lift v) (con_lift w) x' : ℝ) := by
  have hD : ∀ μ (v : st_Fld L N), st_D μ v (con_pi x') = sY_D μ (con_lift v) x' := fun μ v => by
    simp only [st_D, sY_D, stA_pi_add, stA_pi_sub, con_lift]
  have hDD : ∀ (p : sY_Pr 4) (v : st_Fld L N), stA_fDD p (con_pi x') v = (sY_DD p.1.1 p.1.2 (con_lift v) x' : ℝ) := fun p v => by
    rw [stA_fDD_apply]; simp only [sY_DD, st_L, st_D, sY_L, sY_D, stA_pi_add, stA_pi_sub, con_lift]
  cases S with
  | one => simp [stA_pol, stA_a, sY_pol]
  | four => simp [stA_pol, stA_a, sY_pol]
  | two => simp [stA_pol, stA_a, stA_b, sY_pol, con_lift]; ring
  | d1 μ => simp [stA_pol, stA_a, stA_b, sY_pol, stA_fD_apply, hD, con_lift]
  | dd p => simp [stA_pol, stA_a, stA_b, sY_pol, hDD, con_lift]
  | gg p =>
    by_cases h : p.1.1 = p.1.2
    · simp [stA_pol, stA_a, stA_b, h, stA_fd, sY_pol, con_lift, stA_pi_add, stA_pi_sub]; ring
    · simp [stA_pol, stA_a, stA_b, h, stA_fD_apply, hD, sY_pol]
/-- The cube of side 3. -/
def stA_cube (x' : sY_Site 4) : Finset (sY_Site 4) := Fintype.piFinset fun i => Finset.Icc (x' i - 1) (x' i + 1)
lemma stA_mem_cube {x' a : sY_Site 4} : a ∈ stA_cube x' ↔ ∀ i, |a i - x' i| ≤ 1 := by
  simp only [stA_cube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
lemma stA_pol_congr (S : sY_Idx 4) (x' : sY_Site 4) {v v' w w' : sY_Site 4 → ℝ} (hv : ∀ a ∈ stA_cube x', v a = v' a) (hw : ∀ a ∈ stA_cube x', w a = w' a) :
    sY_pol S v w x' = sY_pol S v' w' x' := by
  have hn : sY_Near (stA_cube x') x' := fun a h => stA_mem_cube.2 h
  rw [← sY_pol_res hn S v w, ← sY_pol_res hn S v' w', show sY_res (stA_cube x') v = sY_res _ v' from funext fun a => hv a a.2,
    show sY_res (stA_cube x') w = sY_res _ w' from funext fun a => hw a a.2]
/-- The coordinates in the chart. -/
lemma stA_cr_lift (hM : 3 ≤ L ^ N) (x' : sY_Site 4) (μ) (a) (ha : a ∈ stA_cube x') : con_lift (stA_cr (L := L) (N := N) (con_pi x') μ) a = sY_u (fun i => x' i) μ a := by
  have h := stA_mem_cube.1 ha μ
  have h1 : ((con_pi a : norm_Site 4 (L ^ N)) μ - con_pi x' μ).valMinAbs = a μ - x' μ := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp [con_pi], ?_⟩
    rw [abs_le] at h
    have hM' : (3 : ℤ) ≤ ((L ^ N : ℕ) : ℤ) := by exact_mod_cast hM
    constructor <;> linarith [h.1, h.2]
  simp only [con_lift, stA_cr, st_ctr, h1, sY_u]; push_cast; ring

section table
variable (hM : 3 ≤ L ^ N) (S : sY_Idx 4)
include hM
lemma stA_t11 : stA_pol S x 1 1 = if S = two then 2 else 0 := by
  obtain ⟨x', rfl⟩ := stA_pi x
  rw [stA_pol_lift, show con_lift (1 : st_Fld L N) = 1 from rfl]
  cases S with
  | gg p => rw [sY_gg_one]; simp
  | _ => simp [sY_pol, sY_D_one, sY_DD_one]
lemma stA_tu1 (μ) : stA_pol S x (stA_cr x μ) 1 = if S = d1 μ then 1 else 0 := by
  obtain ⟨x', rfl⟩ := stA_pi x
  rw [stA_pol_lift, stA_pol_congr S x' (stA_cr_lift hM x' μ) (fun _ _ => rfl), show con_lift (1 : st_Fld L N) = 1 from rfl]
  have h0 : sY_u (fun i => (x' i : ℝ)) μ x' = 0 := by simp [sY_u]
  cases S with
  | gg p => rw [sY_gg_one]; simp
  | d1 ρ => simp only [sY_pol, sY_D_one, h0, sY_D_u, d1.injEq]; split_ifs <;> simp
  | _ => simp [sY_pol, sY_D_one, sY_DD_one, h0, sY_D_u, sY_DD_u]
lemma stA_tuu1 (q : sY_Pr 4) : stA_pol S x (stA_cr x q.1.1 * stA_cr x q.1.2) 1 = if S = dd q then (sY_kap q : ℂ) else 0 := by
  obtain ⟨x', rfl⟩ := stA_pi x
  have h0 : ∀ μ, sY_u (fun i => (x' i : ℝ)) μ x' = 0 := fun μ => by simp [sY_u]
  rw [stA_pol_lift, stA_pol_congr S x' (v' := sY_u (fun i => (x' i : ℝ)) q.1.1 * sY_u (fun i => (x' i : ℝ)) q.1.2)
    (fun a ha => by
      have h1 := stA_cr_lift (L := L) (N := N) hM x' q.1.1 a ha
      have h2 := stA_cr_lift (L := L) (N := N) hM x' q.1.2 a ha
      simp only [con_lift] at h1 h2
      simp only [con_lift, Pi.mul_apply, h1, h2]) (fun _ _ => rfl), show con_lift (1 : st_Fld L N) = 1 from rfl]
  cases S with
  | gg p => rw [sY_gg_one]; simp
  | dd p => simp only [sY_pol, sY_DD_one, sY_DD_uu, dd.injEq]; split_ifs <;> simp
  | _ => simp [sY_pol, sY_D_one, sY_D_uu, h0]
lemma stA_tuu (q : sY_Pr 4) : stA_pol S x (stA_cr x q.1.1) (stA_cr x q.1.2) = if S = gg q then (sY_kap q : ℂ) else 0 := by
  obtain ⟨x', rfl⟩ := stA_pi x
  have h0 : ∀ μ, sY_u (fun i => (x' i : ℝ)) μ x' = 0 := fun μ => by simp [sY_u]
  rw [stA_pol_lift, stA_pol_congr S x' (stA_cr_lift hM x' q.1.1) (stA_cr_lift hM x' q.1.2)]
  cases S with
  | gg p => rw [sY_gg_uu]; simp only [gg.injEq]; split_ifs <;> simp
  | _ => simp [sY_pol, h0]
omit hM in
lemma stA_pol_symm (v w : st_Fld L N) : stA_pol S x v w = stA_pol S x w v := by
  simp only [stA_pol]; exact sum_congr rfl fun i _ => add_comm _ _
end table

/-- **`Loc_x` recovers the coefficients of a constant vector.** -/
theorem stA_locx_Vx (hM : 3 ≤ L ^ N) (V : st_Pot L N) : st_locx x (st_Vx V x) = V x := by
  have hs : ∀ S, ContDiff ℝ ∞ (V x S • fun φ : st_Fld L N => (st_mon S φ x : ℂ)) := fun S => (stA_pol_smul (stA_mon_pol S x) _).1
  have hd : ∀ (n : ℕ) v, iteratedFDeriv ℝ n (st_Vx V x) 0 v = ∑ S, V x S * iteratedFDeriv ℝ n (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) 0 v := fun n v => by
    rw [stA_Vx_eq, show (∑ S, V x S • (fun φ : st_Fld L N => (st_mon S φ x : ℂ))) = fun φ => ∑ S, (V x S • (fun φ : st_Fld L N => (st_mon S φ x : ℂ))) φ by
      funext φ; rw [Finset.sum_apply], iteratedFDeriv_sum fun S _ => ((hs S).of_le (mom_le n))]
    simp only [Finset.sum_apply, _root_.sum_apply]
    refine sum_congr rfl fun S _ => ?_
    rw [iteratedFDeriv_const_smul_apply ((stA_mon_pol S x).1.of_le (mom_le n)).contDiffAt]; rfl
  have hB : ∀ v w, stA_B (st_Vx V x) v w = ∑ S, V x S * stA_pol S x v w := fun v w => by
    rw [stA_B, hd]; refine sum_congr rfl fun S _ => ?_
    rw [stA_mon_two]; simp
  have hk : ∀ p : sY_Pr 4, ((sY_kap p : ℝ) : ℂ) ≠ 0 := fun p => by exact_mod_cast sY_kap_ne p
  funext S
  cases S with
  | one =>
    rw [stA_locx_one]; simp only [st_Vx]
    rw [Finset.sum_eq_single one (fun S _ h => by cases S <;> simp_all [st_mon, st_D, st_L]) (by simp)]; simp [st_mon]
  | four =>
    rw [stA_locx_four, stA_Q, hd]
    have : ∀ S, iteratedFDeriv ℝ 4 (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) 0 (fun _ _ => 1) = _ := fun S => stA_mon_Q x S
    simp only [this]; simp
  | two => rw [stA_locx_two, hB]; simp only [stA_t11 x hM]; simp
  | d1 μ => rw [stA_locx_d1, hB, hB]; simp only [stA_pol_symm x _ 1, stA_tu1 x hM]; simp
  | dd p => rw [stA_locx_dd, hB, hB]; simp only [stA_pol_symm x _ 1, stA_tuu1 x hM]; simp; rw [mul_comm (V x _), inv_mul_cancel_left₀ (hk p)]
  | gg p =>
    rw [stA_locx_gg, hB, hB]; simp only [stA_pol_symm x _ (stA_cr x p.1.2) (stA_cr x p.1.1), stA_tuu x hM]; simp; rw [mul_comm (V x _), inv_mul_cancel_left₀ (hk p)]
theorem stA_locx_oml (hM : 3 ≤ L ^ N) (hF : ContDiffAt ℝ ∞ F 0) : st_locx x (st_oml x F) = 0 := by
  have e : st_oml x F = (-1 : ℂ) • st_Vx (fun _ => st_locx x F) x + F := by rw [st_oml]; module
  rw [e, stA_locx_lin x _ (stA_Vx_pol _ x).1.contDiffAt hF, stA_locx_Vx x hM]; module
lemma stA_big {E : st_Env} (hE : E.Ok) : 3 ≤ E.L ^ E.N := by
  have h1 := hE.sc.hL
  have h2 := hE.sc.hj
  exact (by omega : 3 ≤ E.L).trans (Nat.le_self_pow (by omega) _)
/-- **Spec1e.** -/
theorem st_1e : Spec1e := fun _ hE x => ⟨fun V => stA_locx_Vx x (stA_big hE) V, fun a _ _ hF hG => stA_locx_lin x a hF hG, fun _ hF => stA_locx_oml x (stA_big hE) hF⟩
end
end Rg
