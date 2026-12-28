import FixedCoupling.RgStF1
/-! # Package 6: covariances of local functions; 6c -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section gen
variable {L N : ℕ} [NeZero L] {Γ : st_Cov L N}
/-- Polynomials are square integrable. -/
theorem stF_pol_L2 (Γ : st_Cov L N) {K : ℕ} {F : st_Fn L N} (hF : mom_pol K F) (φ : st_Fld L N) :
    MemLp (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => F (φ + WithLp.ofLp ζ)) 2 (st_P Γ) := by
  have e : (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => F (φ + WithLp.ofLp ζ)) = fun ζ => ∑ m ∈ range K,
      ((1:ℝ) ^ m / m.factorial) • iteratedFDeriv ℝ m F φ (fun _ => WithLp.ofLp ζ) := by
    funext ζ; simpa using mom_taylor hF φ (WithLp.ofLp ζ) 1
  rw [e]
  refine memLp_finsetSum _ fun m _ => ?_
  refine MemLp.const_smul (𝕜 := ℝ) (f := fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => iteratedFDeriv ℝ m F φ (fun _ => WithLp.ofLp ζ)) ?_ _
  have h1 : MemLp (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => ‖ζ‖ ^ m) 2 (st_P Γ) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    have h := IsGaussian.memLp_id (st_P Γ) ((m * 2 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)
    simpa [← pow_mul] using h.integrable_norm_pow'
  have hcont : Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => iteratedFDeriv ℝ m F φ (fun _ => WithLp.ofLp ζ) := by
    fun_prop
  refine (h1.const_mul ‖iteratedFDeriv ℝ m F φ‖).mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h2 : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le ζ i
  rw [prod_const, card_univ, Fintype.card_fin, norm_mul, norm_norm, norm_pow, norm_norm]
  gcongr

theorem stF_pol_mul_int (Γ : st_Cov L N) {K K' : ℕ} {F G : st_Fn L N} (hF : mom_pol K F) (hG : mom_pol K' G) (φ : st_Fld L N) :
    Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => F (φ + WithLp.ofLp ζ) * G (φ + WithLp.ofLp ζ)) (st_P Γ) :=
  (stF_pol_L2 Γ hF φ).integrable_mul (stF_pol_L2 Γ hG φ)
theorem stF_pol_int (Γ : st_Cov L N) {K : ℕ} {F : st_Fn L N} (hF : mom_pol K F) (φ : st_Fld L N) :
    Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => F (φ + WithLp.ofLp ζ)) (st_P Γ) :=
  (stF_pol_L2 Γ hF φ).integrable (by norm_num)

/-- `Cov` is additive in both arguments. -/
theorem stF_Cv_sum_right (Γ : st_Cov L N) {ι : Type*} (s : Finset ι) {K : ℕ} {A : st_Fn L N} (hA : mom_pol K A) (B : ι → st_Fn L N)
    (hB : ∀ i, mom_pol K (B i)) : st_Cv Γ A (∑ i ∈ s, B i) = ∑ i ∈ s, st_Cv Γ A (B i) := by
  funext φ
  simp only [st_Cv, st_E, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, mul_sum]
  rw [integral_finsetSum _ fun i _ => stF_pol_mul_int Γ hA (hB i) φ, integral_finsetSum _ fun i _ => stF_pol_int Γ (hB i) φ,
    mul_sum, sum_sub_distrib]
theorem stF_Cv_symm (Γ : st_Cov L N) (A B : st_Fn L N) : st_Cv Γ A B = st_Cv Γ B A := by
  unfold st_Cv; rw [mul_comm A B, mul_comm (st_E Γ A)]
theorem stF_Cv_sum_left (Γ : st_Cov L N) {ι : Type*} (s : Finset ι) {K : ℕ} {A : st_Fn L N} (hA : mom_pol K A) (B : ι → st_Fn L N)
    (hB : ∀ i, mom_pol K (B i)) : st_Cv Γ (∑ i ∈ s, B i) A = ∑ i ∈ s, st_Cv Γ (B i) A := by
  rw [stF_Cv_symm, stF_Cv_sum_right Γ s hA B hB]; exact sum_congr rfl fun i _ => stF_Cv_symm _ _ _

open Classical in
/-- The covariance of two functions of the noise in sets which `Γ` does not connect is zero. -/
theorem stF_Cv_zero (hΓ : Γ.PosSemidef) {A A' : st_Fn L N} {Y Y' : Set (norm_Site 4 (L ^ N))} (cA : Continuous A) (cA' : Continuous A')
    (dA : norm_Dep A Y) (dA' : norm_Dep A' Y') (h : ∀ x ∈ Y, ∀ y ∈ Y', Γ x y = 0) : st_Cv Γ A A' = 0 := by
  funext φ
  let S : Bool → Set (norm_Site 4 (L ^ N)) := fun i => if i then Y else Y'
  let G : Bool → st_Fn L N := fun i => if i then A else A'
  let ex : ∀ i, (S i → ℝ) → st_Fld L N := fun i u x => if h : x ∈ S i then u ⟨x, h⟩ else 0
  have hex : ∀ i, Continuous (ex i) := fun i => continuous_pi fun x => by
    by_cases hx : x ∈ S i
    · simp only [ex, hx, dite_true]; exact continuous_apply _
    · simp only [ex, hx, dite_false]; exact continuous_const
  have cG : ∀ i, Continuous (G i) := fun i => by cases i <;> simp [G, cA, cA']
  have dG : ∀ i, norm_Dep (G i) (S i) := fun i => by cases i <;> simp [G, S, dA, dA']
  have key := st_gauss_prod hΓ S (fun i i' hi x hx y hy => by
      cases i <;> cases i' <;> simp only [S, Bool.false_eq_true, ite_false, ite_true, ne_eq, not_true_eq_false] at hi hx hy
      · have := hΓ.1.apply x y
        rw [← this]; exact (congrArg star (h y hy x hx)).trans (star_zero _)
      · exact h x hx y hy)
    (fun i u => G i (φ + ex i u)) (fun i => ((cG i).comp (continuous_const.add (hex i))).measurable)
  have e : ∀ i (ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N))), G i (φ + ex i fun x => ζ x) = G i (φ + WithLp.ofLp ζ) := fun i ζ =>
    dG i _ _ fun x hx => by simp [ex, hx]
  simp only [e, Fintype.prod_bool, G, ite_true, Bool.false_eq_true, ite_false] at key
  simp only [st_Cv, st_E, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply]
  rw [key, sub_self]
theorem stF_E_dep {F : st_Fn L N} {Y : Set (norm_Site 4 (L ^ N))} (h : norm_Dep F Y) : norm_Dep (st_E Γ F) Y := fun φ ψ e => by
  unfold st_E; exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => h _ _ fun x hx => by simp [e x hx])
theorem stF_Cv_dep {A A' : st_Fn L N} {Y : Set (norm_Site 4 (L ^ N))} (h : norm_Dep A Y) (h' : norm_Dep A' Y) : norm_Dep (st_Cv Γ A A') Y :=
  fun φ ψ e => by
    simp only [st_Cv, Pi.sub_apply, Pi.mul_apply]
    rw [stF_E_dep h φ ψ e, stF_E_dep h' φ ψ e, stF_E_dep (F := A * A') (fun φ ψ e => by simp [h φ ψ e, h' φ ψ e]) φ ψ e]
end gen

/-! ### The finite range on the blocks -/
section range
variable {L N j : ℕ} [NeZero L]
theorem stF_val_add {n : ℕ} (a b : ZMod n) : |((a + b).valMinAbs : ℝ)| ≤ |(a.valMinAbs : ℝ)| + |(b.valMinAbs : ℝ)| := by
  have h := (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)
  have h2 : (((a + b).valMinAbs.natAbs : ℕ) : ℝ) ≤ (a.valMinAbs.natAbs : ℕ) + (b.valMinAbs.natAbs : ℕ) := by exact_mod_cast h
  simpa [Nat.cast_natAbs] using h2
theorem stF_val_neg {n : ℕ} [NeZero n] (a : ZMod n) : |((-a).valMinAbs : ℝ)| = |(a.valMinAbs : ℝ)| := by
  have h : (((-a).valMinAbs.natAbs : ℕ) : ℝ) = (a.valMinAbs.natAbs : ℕ) := by rw [ZMod.natAbs_valMinAbs_neg]
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h; exact h
/-- If `Γ` connects neighbours of `x₀` and `y₀`, then `y₀` lies in the block of `x₀` or in one that touches it. -/
theorem stF_range_nb (hj : j ≤ N) {Γ : st_Cov L N} {r : ℝ} (hr : st_Range Γ r) (hr' : r + 2 ≤ (L : ℝ) ^ j) {x₀ y₀ x y : norm_Site 4 (L ^ N)}
    (hx : ∀ i, |st_ctr x₀ x i| ≤ 1) (hy : ∀ i, |st_ctr y₀ y i| ≤ 1) (h : Γ x y ≠ 0) : y₀ ∈ st_nb 1 (st_bk j x₀ : st_Blk L N j) := by
  have h1 : ∀ i, |((y i - x i).valMinAbs : ℝ)| < r := fun i => by
    by_contra hn; exact h (hr x y ⟨i, not_lt.1 hn⟩)
  refine stF_nb_add (k := 0) (m := 1) (stF_self_nb hj 0 x₀) (fun i => (y₀ i - x₀ i).valMinAbs) (fun i => ?_) fun i => ?_
  · have h2 : |((y₀ i - x₀ i).valMinAbs : ℝ)| ≤ (L : ℝ) ^ j := by
      have e : y₀ i - x₀ i = (x i - x₀ i) + ((y i - x i) + -(y i - y₀ i)) := by ring
      rw [e]
      refine (stF_val_add _ _).trans ?_
      have a1 := stF_val_add (y i - x i) (-(y i - y₀ i))
      rw [stF_val_neg] at a1
      have a2 := hx i
      have a3 := hy i
      simp only [st_ctr] at a2 a3
      linarith [h1 i]
    rw [one_mul]
    have : ((|(y₀ i - x₀ i).valMinAbs| : ℤ) : ℝ) ≤ ((L ^ j : ℕ) : ℤ) := by push_cast; exact h2
    exact_mod_cast this
  · rw [ZMod.coe_valMinAbs]; ring
end range

/-! ### For the covariance of the step -/
section env
variable {E : st_Env}
theorem stF_L81 (hE : E.Ok) : (81 : ℝ) ≤ E.L := by exact_mod_cast hE.sc.hL
theorem stF_half (hE : E.Ok) : (E.L : ℝ) ^ (E.j + 1) / 2 + 2 ≤ (E.L : ℝ) ^ (E.j + 1) := by
  have h := stF_L81 hE
  have : (1 : ℝ) ≤ (E.L : ℝ) ^ E.j := one_le_pow₀ (by linarith)
  have : (4 : ℝ) ≤ (E.L : ℝ) ^ (E.j + 1) := by rw [pow_succ]; nlinarith
  linarith
/-- `Cov[θA_x;θA'_y]` vanishes unless `y` lies in the block of `x` of scale `j+1` or in a touching one. -/
theorem stF_Cv_far (h1a : Spec1a) (h2a : Spec2a) (hE : E.Ok) (A A' : E.Pot) {x y : E.Site}
    (h : y ∉ st_nb 1 (st_bk (E.j + 1) x : E.Bp)) : st_Cv E.Γ (st_Vx A x) (st_Vx A' y) = 0 := by
  have a := (h1a E hE A x).2
  have a' := (h1a E hE A' y).2
  obtain ⟨h1, -, -, -, h2, -⟩ := h2a E hE
  refine stF_Cv_zero h1 a.smooth.continuous a'.smooth.continuous a.dep a'.dep fun u hu v hv => ?_
  by_contra hn
  exact h (stF_range_nb hE.sc.hj.le h2 (stF_half hE) hu hv hn)
theorem stF_pol_sum {L N : ℕ} [NeZero L] {ι : Type*} (s : Finset ι) {K : ℕ} (F : ι → st_Fn L N) (h : ∀ i ∈ s, mom_pol K (F i)) : mom_pol K (∑ i ∈ s, F i) := by
  refine ⟨by
    have := ContDiff.sum (𝕜 := ℝ) (f := F) (s := s) (n := ∞) fun i hi => (h i hi).1
    convert this using 1; funext φ; simp, fun ψ => ?_⟩
  have : (∑ i ∈ s, F i) = fun φ => ∑ i ∈ s, F i φ := by funext φ; simp
  rw [this, iteratedFDeriv_sum fun i hi => (h i hi).1.of_le (by exact_mod_cast le_top)]
  simp only [Finset.sum_apply]
  exact sum_eq_zero fun i hi => (h i hi).2 ψ
theorem stF_VX_pol (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (s : Finset E.Site) : mom_pol 5 (st_VX A s) :=
  stF_pol_sum _ _ fun x _ => (h1a E hE A x).1
/-- The covariance of two sums of sites as a double sum. -/
theorem stF_Cv_VX (h1a : Spec1a) (hE : E.Ok) (A A' : E.Pot) (s t : Finset E.Site) :
    st_Cv E.Γ (st_VX A s) (st_VX A' t) = ∑ x ∈ s, ∑ y ∈ t, st_Cv E.Γ (st_Vx A x) (st_Vx A' y) := by
  rw [st_VX, stF_Cv_sum_left E.Γ s (stF_VX_pol h1a hE A' t) _ fun x => (h1a E hE A x).1]
  exact sum_congr rfl fun x _ => stF_Cv_sum_right E.Γ t (h1a E hE A x).1 _ fun y => (h1a E hE A' y).1
end env
end Rg
