import RealTime.LatHil
import RealTime.GapMain

/-!
# The field in `L²`

`fld μ f ∈ L²(μ)` is the class of `∑ f_x φ_x`.  `state_two`: for a state the second moments are the two-point function.  `Theory.near`: the vectors `v f`, `v g` of the lattice theory are at most as far apart as `fld f`, `fld g`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Phi4 (Cfg SubG loc_coord)

/-- The fields have all moments of order two. -/
def HasL2 (μ : ProbabilityMeasure (Site → ℝ)) : Prop := ∀ f, MemLp (pr f) 2 (μ : Measure (Site → ℝ))

open Classical in
/-- The field in `L²`. -/
noncomputable def fld {μ : ProbabilityMeasure (Site → ℝ)} (h : HasL2 μ) : (Site →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (μ : Measure (Site → ℝ)) where
  toFun f := (h f).toLp
  map_add' f g := by
    refine Eq.trans ?_ (MemLp.toLp_add (h f) (h g)); exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun φ => pr_add f g φ)
  map_smul' c f := by
    refine Eq.trans ?_ (MemLp.toLp_const_smul c (h f)); exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun φ => pr_smul c f φ)

/-- `∑ f_x g_y S(x - y)`. -/
noncomputable def cv (S : Site → ℝ) (f g : Site →₀ ℝ) : ℝ := f.sum fun x c => g.sum fun y d => c * d * S (x - y)

section one
variable {μ : ProbabilityMeasure (Site → ℝ)} (h : HasL2 μ)

lemma fld_ip (f g : Site →₀ ℝ) : inner ℝ (fld h f) (fld h g) = ∫ φ, pr f φ * pr g φ ∂(μ : Measure (Site → ℝ)) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(h f).coeFn_toLp, (h g).coeFn_toLp] with φ h1 h2
  change inner ℝ (((h f).toLp (pr f) : Lp ℝ 2 _) φ) (((h g).toLp (pr g) : Lp ℝ 2 _) φ) = _
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

include h in
lemma coord_mem (x : Site) : MemLp (fun φ : Site → ℝ => φ x) 2 (μ : Measure (Site → ℝ)) := by
  have := h (Finsupp.single x 1)
  refine (memLp_congr_ae (ae_of_all _ fun φ => ?_)).1 this
  simp [pr]

lemma fld_cv {S : Site → ℝ} (two : ∀ x y, ∫ φ, φ x * φ y ∂(μ : Measure (Site → ℝ)) = S (x - y)) (f g : Site →₀ ℝ) : inner ℝ (fld h f) (fld h g) = cv S f g := by
  rw [fld_ip]
  have I : ∀ x y : Site, Integrable (fun φ : Site → ℝ => φ x * φ y) (μ : Measure (Site → ℝ)) := fun x y => (coord_mem h x).integrable_mul (coord_mem h y)
  unfold pr cv Finsupp.sum
  have e : ∀ φ : Site → ℝ, (∑ x ∈ f.support, f x * φ x) * ∑ y ∈ g.support, g y * φ y = ∑ x ∈ f.support, ∑ y ∈ g.support, f x * g y * (φ x * φ y) := fun φ => by
    rw [sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (I x y).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (I x y).const_mul _]
  exact sum_congr rfl fun y _ => by rw [integral_const_mul, two]

/-- The characteristic functional is close to one for small fields. -/
lemma chr_near (f : Site →₀ ℝ) : 2 - 2 * (chr μ f).re ≤ ‖fld h f‖ ^ 2 := by
  have i1 := cexp_int μ f
  have e1 : (chr μ f).re = ∫ φ, Real.cos (pr f φ) ∂(μ : Measure (Site → ℝ)) := by
    have a := (Complex.reCLM.integral_comp_comm i1).symm
    change (chr μ f).re = ∫ φ, (Complex.exp ((pr f φ : ℂ) * Complex.I)).re ∂_ at a
    rw [a]; exact integral_congr_ae (ae_of_all _ fun φ => Complex.exp_ofReal_mul_I_re _)
  have e2 : ‖fld h f‖ ^ 2 = ∫ φ, pr f φ ^ 2 ∂(μ : Measure (Site → ℝ)) := by
    rw [← real_inner_self_eq_norm_sq, fld_ip]; simp only [sq]
  have i2 : Integrable (fun φ : Site → ℝ => Real.cos (pr f φ)) (μ : Measure (Site → ℝ)) :=
    Integrable.of_bound (Real.continuous_cos.comp (pr_cont f)).aestronglyMeasurable 1 (ae_of_all _ fun φ => Real.abs_cos_le_one _)
  rw [e1, e2]
  have : 2 - 2 * ∫ φ, Real.cos (pr f φ) ∂(μ : Measure (Site → ℝ)) = ∫ φ, (2 - 2 * Real.cos (pr f φ)) ∂(μ : Measure (Site → ℝ)) := by
    rw [integral_sub (integrable_const _) (i2.const_mul _), integral_const_mul]; simp
  rw [this]
  refine integral_mono ((integrable_const _).sub (i2.const_mul _)) (h f).integrable_sq fun φ => ?_
  have := Real.one_sub_sq_div_two_le_cos (x := pr f φ)
  dsimp only; linarith

/-- **Nearby fields give nearby vectors.** -/
theorem Theory.near (S : Sym μ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Fut → H} {T : H →L[ℂ] H} {W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H} {E : ℂ → H →L[ℂ] H}
    (Q : Theory μ v T W E) (f g : Fut) : ‖v f - v g‖ ≤ ‖fld h (f.1 - g.1)‖ := by
  refine le_of_sq_le_sq (le_trans ?_ (chr_near h _)) (norm_nonneg _)
  have n : ∀ f : Fut, ‖v f‖ ^ 2 = (chr μ (f.1 - mv th f.1)).re := fun f => by rw [← Q.ip]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v f)).symm
  have s : chr μ (f.1 - mv th g.1) = star (chr μ (g.1 - mv th f.1)) := by
    rw [← chr_neg, neg_sub, ← S.refl, mv_sub, mv_th]
  have e : ∀ f : Site →₀ ℝ, (chr μ f).re = ∫ φ, Real.cos (pr f φ) ∂(μ : Measure (Site → ℝ)) := fun f => by
    have a := (Complex.reCLM.integral_comp_comm (cexp_int μ f)).symm
    change (chr μ f).re = ∫ φ, (Complex.exp ((pr f φ : ℂ) * Complex.I)).re ∂_ at a
    rw [a]; exact integral_congr_ae (ae_of_all _ fun φ => Complex.exp_ofReal_mul_I_re _)
  have i : ∀ f : Site →₀ ℝ, Integrable (fun φ : Site → ℝ => Real.cos (pr f φ)) (μ : Measure (Site → ℝ)) := fun f =>
    Integrable.of_bound (Real.continuous_cos.comp (pr_cont f)).aestronglyMeasurable 1 (ae_of_all _ fun φ => Real.abs_cos_le_one _)
  rw [norm_sub_sq (𝕜 := ℂ), n, n, Q.ip]
  -- the squares of `exp(iθf) - exp(iθg) - exp(if) + exp(ig)`
  have e1 := S.refl (f.1 - g.1)
  have key : 0 ≤ (2 - 2 * (chr μ (f.1 - g.1)).re) + (2 - 2 * (chr μ (mv th f.1 - mv th g.1)).re) - 2 * ((chr μ (f.1 - mv th f.1)).re + (chr μ (g.1 - mv th g.1)).re - (chr μ (g.1 - mv th f.1)).re - (chr μ (f.1 - mv th g.1)).re) := by
    simp only [e]
    have t : (2 - 2 * ∫ φ, Real.cos (pr (f.1 - g.1) φ) ∂(μ : Measure (Site → ℝ))) + (2 - 2 * ∫ φ, Real.cos (pr (mv th f.1 - mv th g.1) φ) ∂(μ : Measure (Site → ℝ)))
        - 2 * (∫ φ, Real.cos (pr (f.1 - mv th f.1) φ) ∂(μ : Measure (Site → ℝ)) + ∫ φ, Real.cos (pr (g.1 - mv th g.1) φ) ∂(μ : Measure (Site → ℝ))
          - ∫ φ, Real.cos (pr (g.1 - mv th f.1) φ) ∂(μ : Measure (Site → ℝ)) - ∫ φ, Real.cos (pr (f.1 - mv th g.1) φ) ∂(μ : Measure (Site → ℝ)))
        = ∫ φ, ((2 - 2 * Real.cos (pr (f.1 - g.1) φ)) + (2 - 2 * Real.cos (pr (mv th f.1 - mv th g.1) φ))
          - 2 * (Real.cos (pr (f.1 - mv th f.1) φ) + Real.cos (pr (g.1 - mv th g.1) φ) - Real.cos (pr (g.1 - mv th f.1) φ) - Real.cos (pr (f.1 - mv th g.1) φ))) ∂(μ : Measure (Site → ℝ)) := by
      have c2 : Integrable (fun _ : Site → ℝ => (2 : ℝ)) (μ : Measure (Site → ℝ)) := integrable_const _
      have h1 : ∀ u, ∫ φ, (2 - 2 * Real.cos (pr u φ)) ∂(μ : Measure (Site → ℝ)) = 2 - 2 * ∫ φ, Real.cos (pr u φ) ∂(μ : Measure (Site → ℝ)) := fun u => by
        rw [integral_sub c2 ((i u).const_mul 2), integral_const_mul]; simp
      have j1 : ∀ u, Integrable (fun φ => 2 - 2 * Real.cos (pr u φ)) (μ : Measure (Site → ℝ)) := fun u => c2.sub ((i u).const_mul 2)
      have h2 : ∀ u1 u2 u3 u4, ∫ φ, 2 * (Real.cos (pr u1 φ) + Real.cos (pr u2 φ) - Real.cos (pr u3 φ) - Real.cos (pr u4 φ)) ∂(μ : Measure (Site → ℝ)) =
          2 * (∫ φ, Real.cos (pr u1 φ) ∂(μ : Measure (Site → ℝ)) + ∫ φ, Real.cos (pr u2 φ) ∂(μ : Measure (Site → ℝ)) - ∫ φ, Real.cos (pr u3 φ) ∂(μ : Measure (Site → ℝ)) - ∫ φ, Real.cos (pr u4 φ) ∂(μ : Measure (Site → ℝ))) := fun u1 u2 u3 u4 => by
        have k12 : Integrable (fun φ => Real.cos (pr u1 φ) + Real.cos (pr u2 φ)) (μ : Measure (Site → ℝ)) := (i u1).add (i u2)
        have k123 : Integrable (fun φ => Real.cos (pr u1 φ) + Real.cos (pr u2 φ) - Real.cos (pr u3 φ)) (μ : Measure (Site → ℝ)) := k12.sub (i u3)
        rw [integral_const_mul, integral_sub k123 (i u4), integral_sub k12 (i u3), integral_add (i u1) (i u2)]
      have j2 : ∀ u1 u2 u3 u4, Integrable (fun φ => 2 * (Real.cos (pr u1 φ) + Real.cos (pr u2 φ) - Real.cos (pr u3 φ) - Real.cos (pr u4 φ))) (μ : Measure (Site → ℝ)) := fun u1 u2 u3 u4 =>
        ((((i u1).add (i u2)).sub (i u3)).sub (i u4)).const_mul 2
      have j3 : ∀ u1 u2, Integrable (fun φ => 2 - 2 * Real.cos (pr u1 φ) + (2 - 2 * Real.cos (pr u2 φ))) (μ : Measure (Site → ℝ)) := fun u1 u2 => (j1 u1).add (j1 u2)
      rw [integral_sub (j3 _ _) (j2 _ _ _ _), integral_add (j1 _) (j1 _), h1, h1, h2]
    rw [t]
    refine integral_nonneg fun φ => ?_
    simp only [pr_sub, Pi.zero_apply]
    set A := pr (mv th f.1) φ
    set B := pr (mv th g.1) φ
    set C := pr f.1 φ
    set D := pr g.1 φ
    simp only [Real.cos_sub]
    nlinarith [sq_nonneg (Real.cos A - Real.cos B - Real.cos C + Real.cos D), sq_nonneg (Real.sin A - Real.sin B - Real.sin C + Real.sin D),
      Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B, Real.sin_sq_add_cos_sq C, Real.sin_sq_add_cos_sq D]
  rw [mv_sub] at e1
  rw [e1] at key
  have s' := congrArg Complex.re s
  have s' : (chr μ (f.1 - mv th g.1)).re = (chr μ (g.1 - mv th f.1)).re := by rw [s', RCLike.star_def, Complex.conj_re]
  rw [s'] at key
  rw [RCLike.re_to_complex]
  linarith

end one

/-! ### States -/

section state
variable {ρ ρ' : Measure ℝ} (G : Good ρ ρ') {J : ℝ} (J0 : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ)
include G J0 hμ

theorem state_L2 : HasL2 μ := fun f => by
  obtain ⟨M, hM⟩ := G.bdd J.toNNReal
  have l := lim_sub G.nice (below_fl _) hM (state_lim G J0 hμ)
  refine (memLp_two_iff_integrable_sq (pr_cont f).aestronglyMeasurable).2 ?_
  exact sub_loc l hM.1 ((loc_pr f).pow 2)

/-- **The second moments of a state.** -/
theorem state_two {g : Site → ℝ} (hg : TwoPoint ρ J g) (x y : Site) : ∫ φ, φ x * φ y ∂(μ : Measure (Site → ℝ)) = g (x - y) := by
  obtain ⟨M, hM⟩ := G.bdd J.toNNReal
  have l := state_lim G J0 hμ
  have U : ∀ x : Site, True → -(0 : ℝ) ≤ fl J.toNNReal x x := fun x _ => by rw [neg_zero]; exact fl_nonneg x x
  rw [show (fun φ : Site → ℝ => φ x * φ y) = fun φ => φ y * φ x from funext fun φ => mul_comm _ _]
  have m := mom_eq G.nice (below_fl _) hM le_rfl U l l (tr y) (fun _ => Iff.rfl) (fl_perm _ (nbr_tr y)) [0, x - y]
  simp only [List.map_cons, List.map_nil, tr_apply, zero_add, sub_add_cancel, mon_cons, mon_nil, mul_one] at m
  rw [m]
  obtain ⟨V, hV, st⟩ := hμ
  have st' : Tendsto (fun i => law G.nice.law (fl J.toNNReal) (cube (V i))) atTop (𝓝 μ) := (lim_iff G.nice G.same).2 fun F => by
    simpa only [flat_K ρ J0] using st F
  have t := (lim_loc G.nice (below_fl _) hM (exh_cube hV) st' (loc_mon [0, x - y])).2
  simp only [mon_cons, mon_nil, mul_one] at t
  refine tendsto_nhds_unique t (((hg (x - y)).comp hV).congr fun i => ?_)
  rw [law_ev G.nice.law _ (F := fun φ : Cfg => φ 0 * φ (x - y)) (by fun_prop), gibbsK_ev ρ' (fl J.toNNReal) (cube (V i)) fun φ => φ 0 * φ (x - y), G.same.1, flat_K ρ J0]; rfl

end state

end RealTime.Lat
