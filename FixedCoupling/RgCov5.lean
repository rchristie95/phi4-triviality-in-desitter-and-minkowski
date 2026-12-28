import FixedCoupling.RgCov4

/-!
notes/small_coupling_revised.tex, Section sec:split, Lemma lem:split, the fields with a range that depends on the position.
`cov_Z T` is the covariance of the part of the field from the noise at `(t,u)` with `t ∈ T(u)`.
* `cov_Z_add`: the covariances of `t ≤ R(u)` and of the rest add up to `c M⁻¹`. `cov_Z_psd`: both are positive.
* `cov_Z_range`: if `R` has Lipschitz constant `l < 1/2`, the first one vanishes at distance `4 min(R(x),R(y))/(1-2l)`.
* `cov_gauss_add`, `cov_gauss_indep`: independent Gaussian fields with these covariances.
Difference: finite sets only. White noise on `(0,∞) × (-1/2,1/2) × ...` is not constructed: the fields are given
by their laws (independent Gaussian vectors with the covariances that the noise gives), not as functions of one
noise. The distance is explicit, where the text has `C max R`.
-/

open MeasureTheory Filter Topology Polynomial Matrix ProbabilityTheory
open scoped Real

namespace Rg

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
variable {N : ℕ} {h f : ℝ → ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {D : ι → Matrix V V ℝ} {F : κ → Matrix V V ℝ}

/-- The part of the `t`-integrand of the covariance that comes from the noise at the place `u`:
`∫ ∑ᵢ B_{t,v,i}(x,u) B_{t,v,i}(y,u) dv`. -/
noncomputable def cov_g (h : ℝ → ℝ) (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ) (F : κ → Matrix V V ℝ)
    (t : ℝ) (x y u : V) : ℝ :=
  ∫ v in (-(1/2):ℝ)..(1/2), ∑ i, cov_fac h M D F t v i x u * cov_fac h M D F t v i y u

/-- The weights in the expansion of the factors in the coefficients of `Q`. -/
noncomputable def cov_W (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ) (F : κ → Matrix V V ℝ) (k : ℤ) :
    Unit ⊕ (ι ⊕ κ) → Matrix V V ℝ
  | .inl _ => aeval M (cov_T k)
  | .inr (.inl e) => aeval M (C (1/4) * (4 - X) * cov_U k) * (D e)ᵀ
  | .inr (.inr e) => aeval M (C (1/4) * X * cov_U k) * (F e)ᵀ

omit [Fintype ι] [Fintype κ] in
lemma cov_fac_expand (t v : ℝ) (i : Unit ⊕ (ι ⊕ κ)) (x u : V) :
    cov_fac h M D F t v i x u = ∑ k ∈ cov_S t, cov_a h t v k * cov_W M D F k i x u := by
  have e : ∀ (q : ℝ[X]) (T : ℤ → ℝ[X]) (Y : Matrix V V ℝ),
      (aeval M (q * ∑ k ∈ cov_S t, C (cov_a h t v k) * T k) * Y) x u =
        ∑ k ∈ cov_S t, cov_a h t v k * (aeval M (q * T k) * Y) x u := by
    intro q T Y
    rw [Finset.mul_sum, map_sum, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, ← smul_eq_C_mul, map_smul, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
  rcases i with i | i | i
  · have := e 1 cov_T 1
    simpa [cov_fac, cov_W, cov_A] using this
  · exact e _ cov_U _
  · exact e _ cov_U _

omit [Fintype ι] [Fintype κ] in
lemma cov_fac_cont (H : cov_Cut N h f) (t : ℝ) (i : Unit ⊕ (ι ⊕ κ)) (x u : V) :
    Continuous fun v => cov_fac h M D F t v i x u := by
  simp only [cov_fac_expand]
  exact continuous_finsetSum _ fun k _ => (cov_a_cont H t k).mul_const _

lemma cov_g_expand (H : cov_Cut N h f) (t : ℝ) (x y u : V) :
    cov_g h M D F t x y u = ∑ k ∈ cov_S t, ∑ j ∈ cov_S t,
      cov_G h t k j * ∑ i, cov_W M D F k i x u * cov_W M D F j i y u := by
  have e : ∀ v, ∑ i, cov_fac h M D F t v i x u * cov_fac h M D F t v i y u =
      ∑ k ∈ cov_S t, ∑ j ∈ cov_S t, (cov_a h t v k * cov_a h t v j) *
        ∑ i, cov_W M D F k i x u * cov_W M D F j i y u := by
    intro v
    simp only [cov_fac_expand, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hc : ∀ (k j : ℤ) (w : ℝ), Continuous fun v => (cov_a h t v k * cov_a h t v j) * w := fun k j w =>
    ((cov_a_cont H t k).mul (cov_a_cont H t j)).mul_const _
  rw [cov_g]
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_finsetSum _ fun j _ => hc k j _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const, cov_G]

lemma cov_G_meas (H : cov_Cut N h f) (k j : ℤ) : Measurable fun t => cov_G h t k j := by
  have hm := H.cont.measurable
  simp only [cov_G, intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)]
  have : StronglyMeasurable (Function.uncurry fun t v : ℝ => cov_a h t v k * cov_a h t v j) := by
    refine Measurable.stronglyMeasurable ?_
    unfold cov_a Function.uncurry
    fun_prop
  exact this.integral_prod_right.measurable

lemma cov_g_meas (H : cov_Cut N h f) (x y u : V) :
    AEStronglyMeasurable (fun t => t * cov_g h M D F t x y u) (volume.restrict (Set.Ioi 0)) := by
  have hU : Set.Ioi (0:ℝ) = ⋃ n : ℕ, Set.Ioc 0 (n:ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun ht => ⟨⌈t⌉₊, ht, Nat.le_ceil t⟩, fun ⟨_, h1, _⟩ => h1⟩
  rw [hU, aestronglyMeasurable_iUnion_iff]
  intro n
  have hm0 : Measurable fun t : ℝ => ∑ k ∈ cov_S n, ∑ j ∈ cov_S n,
      cov_G h t k j * ∑ i, cov_W M D F k i x u * cov_W M D F j i y u :=
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
      (cov_G_meas H k j).mul_const _
  have hm := measurable_id.mul hm0
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hsub : cov_S t ⊆ cov_S n := fun k hk => by
    rw [cov_mem_S] at hk ⊢
    refine hk.trans ?_
    unfold cov_K
    exact Nat.sub_le_sub_right (Nat.ceil_mono ht.2) 1
  have key : ∑ k ∈ cov_S t, ∑ j ∈ cov_S t,
      cov_G h t k j * ∑ i, cov_W M D F k i x u * cov_W M D F j i y u =
      ∑ k ∈ cov_S n, ∑ j ∈ cov_S n,
      cov_G h t k j * ∑ i, cov_W M D F k i x u * cov_W M D F j i y u := by
   refine Finset.sum_subset_zero_on_sdiff hsub ?_ fun k _ => ?_
   · intro k hk
     exact Finset.sum_eq_zero fun j _ => by
       rw [cov_G_zero H ht.1 (Or.inl (Finset.mem_sdiff.1 hk).2), zero_mul]
   · exact Finset.sum_subset_zero_on_sdiff hsub (fun j hj => by
       rw [cov_G_zero H ht.1 (Or.inr (Finset.mem_sdiff.1 hj).2), zero_mul]) fun _ _ => rfl
  rw [cov_g_expand H, key]
  rfl

/-- What is needed of the operator `λ`: sums of squares for `λ` and `4 - λ`, and `λ > 0`. -/
structure cov_Op (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ) (F : κ → Matrix V V ℝ) : Prop where
  pos : M.PosDef
  sq : M = ∑ e, (D e)ᵀ * D e
  sq' : 4 - M = ∑ e, (F e)ᵀ * F e

lemma cov_Op.le (O : cov_Op M D F) : ((4 : Matrix V V ℝ) - M).PosSemidef := by
  rw [O.sq']
  refine Matrix.posSemidef_sum _ fun e _ => ?_
  simpa using Matrix.posSemidef_conjTranspose_mul_self (F e)

lemma cov_g_sum (H : cov_Cut N h f) (hN : 1 ≤ N) (O : cov_Op M D F) {t : ℝ} (ht : 0 < t) (x y : V) :
    ∑ u, cov_g h M D F t x y u = (aeval M (cov_P h t)) x y := by
  have hc : ∀ u, Continuous fun v => ∑ i, cov_fac h M D F t v i x u * cov_fac h M D F t v i y u :=
    fun u => continuous_finsetSum _ fun i _ => (cov_fac_cont H t i x u).mul (cov_fac_cont H t i y u)
  rw [cov_mat_split H hN ht]
  simp only [cov_g]
  rw [← intervalIntegral.integral_finsetSum fun u _ => (hc u).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [cov_fac_sum O.sq O.sq', Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma cov_g_diag_nonneg (t : ℝ) (x u : V) : 0 ≤ cov_g h M D F t x x u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma cov_g_abs (H : cov_Cut N h f) (t : ℝ) (x y u : V) :
    |cov_g h M D F t x y u| ≤ cov_g h M D F t x x u + cov_g h M D F t y y u := by
  have hc : ∀ x y, Continuous fun v => ∑ i, cov_fac h M D F t v i x u * cov_fac h M D F t v i y u :=
    fun x y => continuous_finsetSum _ fun i _ => (cov_fac_cont H t i x u).mul (cov_fac_cont H t i y u)
  have hle : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  rw [cov_g, cov_g, ← intervalIntegral.integral_add ((hc x x).intervalIntegrable _ _)
    ((hc y y).intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on hle ((hc x y).abs.intervalIntegrable _ _)
    (((hc x x).add (hc y y)).intervalIntegrable _ _) fun v _ => ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (cov_fac h M D F t v i x u + cov_fac h M D F t v i y u),
    sq_nonneg (cov_fac h M D F t v i x u - cov_fac h M D F t v i y u),
    mul_self_nonneg (cov_fac h M D F t v i x u), mul_self_nonneg (cov_fac h M D F t v i y u)]

/-- The noise at each place gives a convergent integral over `t`. -/
lemma cov_g_int (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (O : cov_Op M D F) (x y u : V) :
    IntegrableOn (fun t => t * cov_g h M D F t x y u) (Set.Ioi 0) := by
  have h1 := fun z : V => (cov_mat_int H hN h0 O.pos O.le z z).1
  refine ((h1 x).add (h1 y)).mono' (cov_g_meas H x y u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : 0 < t := ht
  have h2 : ∀ z, cov_g h M D F t z z u ≤ (aeval M (cov_P h t)) z z := fun z => by
    rw [← cov_g_sum H (by omega) O ht]
    exact Finset.single_le_sum (f := fun u => cov_g h M D F t z z u)
      (fun u _ => cov_g_diag_nonneg t z u) (Finset.mem_univ u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((cov_g_abs H t x y u).trans (add_le_add (h2 x) (h2 y))) ht.le

/-! ### The part of the noise with `t ∈ T(u)` -/

/-- The covariance of the part of the field from the noise with `t ∈ T(u)`, `u` the position of the
noise. -/
noncomputable def cov_Z (h : ℝ → ℝ) (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ) (F : κ → Matrix V V ℝ)
    (T : V → Set ℝ) : Matrix V V ℝ :=
  fun x y => ∑ u, ∫ t in T u, t * cov_g h M D F t x y u

/-- Splitting the noise splits the covariance. -/
theorem cov_Z_add (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (O : cov_Op M D F)
    (R : V → ℝ) (hR : ∀ u, 0 ≤ R u) :
    cov_Z h M D F (fun u => Set.Ioc 0 (R u)) + cov_Z h M D F (fun u => Set.Ioi (R u)) =
      cov_c f • M⁻¹ := by
  ext x y
  have hi := cov_g_int H hN h0 O x y
  rw [Matrix.add_apply, cov_Z, cov_Z, ← Finset.sum_add_distrib, Matrix.smul_apply, smul_eq_mul,
    ← (cov_mat_int H hN h0 O.pos O.le x y).2]
  have h1 : ∀ u, (∫ t in Set.Ioc 0 (R u), t * cov_g h M D F t x y u) +
      ∫ t in Set.Ioi (R u), t * cov_g h M D F t x y u = ∫ t in Set.Ioi 0, t * cov_g h M D F t x y u := by
    intro u
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hi u).mono_set Set.Ioc_subset_Ioi_self) ((hi u).mono_set (Set.Ioi_subset_Ioi (hR u))),
      Set.Ioc_union_Ioi_eq_Ioi (hR u)]
  simp only [h1]
  rw [← integral_finsetSum _ fun u _ => hi u]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← Finset.mul_sum, cov_g_sum H (by omega) O ht]

/-- Each part is a covariance: positive semidefinite. -/
theorem cov_Z_psd (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (O : cov_Op M D F)
    (T : V → Set ℝ) (hT : ∀ u, T u ⊆ Set.Ioi 0) (hTm : ∀ u, MeasurableSet (T u)) :
    (cov_Z h M D F T).PosSemidef := by
  have hsym : ∀ t x y u, cov_g h M D F t x y u = cov_g h M D F t y x u := fun t x y u => by
    simp only [cov_g, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, cov_Z, star_trivial]
    exact Finset.sum_congr rfl fun u _ => by simp only [hsym _ y x u]
  · have hi := fun x y u => (cov_g_int H hN h0 O x y u).mono_set (hT u)
    have e : star w ⬝ᵥ cov_Z h M D F T *ᵥ w =
        ∑ u, ∫ t in T u, t * ∑ x, ∑ y, w x * w y * cov_g h M D F t x y u := by
      have e1 : ∀ u, ∫ t in T u, t * ∑ x, ∑ y, w x * w y * cov_g h M D F t x y u =
          ∑ x, ∑ y, w x * w y * ∫ t in T u, t * cov_g h M D F t x y u := by
        intro u
        have : ∀ t, t * ∑ x, ∑ y, w x * w y * cov_g h M D F t x y u =
            ∑ x, ∑ y, w x * w y * (t * cov_g h M D F t x y u) := fun t => by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        simp only [this]
        rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y u).const_mul _]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ fun y _ => (hi x y u).const_mul _]
        exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
      simp only [e1]
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, cov_Z, star_trivial, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    refine Finset.sum_nonneg fun u _ => setIntegral_nonneg (hTm u) fun t ht => ?_
    have ht : 0 < t := hT u ht
    refine mul_nonneg ht.le ?_
    have e2 : ∑ x, ∑ y, w x * w y * cov_g h M D F t x y u =
        ∫ v in (-(1/2):ℝ)..(1/2), ∑ i, (∑ x, w x * cov_fac h M D F t v i x u) ^ 2 := by
      simp only [cov_g, ← intervalIntegral.integral_const_mul]
      have hc : ∀ x y, Continuous fun v => w x * w y *
          ∑ i, cov_fac h M D F t v i x u * cov_fac h M D F t v i y u := fun x y =>
        continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (cov_fac_cont H t i x u).mul (cov_fac_cont H t i y u))
      simp only [← intervalIntegral.integral_finsetSum fun y _ => (hc _ y).intervalIntegrable _ _]
      rw [← intervalIntegral.integral_finsetSum fun x _ =>
        (continuous_finsetSum _ fun y _ => hc x y).intervalIntegrable _ _]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e2]
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Range that depends on the position.** If `R` has Lipschitz constant `l < 1/2`, the part of the
noise with `t ≤ R(u)` has covariance zero between `x` and `y` as soon as
`ρ(x,y) ≥ 4 min(R(x), R(y)) / (1 - 2l)`. -/
theorem cov_Z_range {ρ : V → V → ℕ} (r0 : ∀ x, ρ x x = 0)
    (rs : ∀ x y, ρ x y = ρ y x) (rt : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hM : cov_rng ρ 1 M)
    (hD : ∀ e, cov_rng ρ 1 (D e)) (hF : ∀ e, cov_rng ρ 1 (F e)) (R : V → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hl2 : l < 1/2) (hR : ∀ x u, |R u - R x| ≤ l * ρ x u) (x y : V)
    (hxy : 4 * min (R x) (R y) / (1 - 2 * l) ≤ ρ x y) :
    cov_Z h M D F (fun u => Set.Ioc 0 (R u)) x y = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioc, integral_zero]
  intro t ht
  simp only
  rw [cov_g, intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  intro v _
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hc
  have h1 := (cov_fac_range r0 rs rt hM hD hF h ht.1 v i x u (left_ne_zero_of_mul hc)).1
  have h2 := (cov_fac_range r0 rs rt hM hD hF h ht.1 v i y u (right_ne_zero_of_mul hc)).1
  have h3 : (ρ x y : ℝ) ≤ ρ x u + ρ y u := by
    have := rt x u y; rw [rs u y] at this; exact_mod_cast this
  have h4 : ∀ z, (ρ z u : ℝ) < 2 * t → (1 - 2 * l) * t ≤ R z := fun z hz => by
    have h5 := (abs_le.1 (hR z u)).2
    have h6 : l * ρ z u ≤ l * (2 * t) := mul_le_mul_of_nonneg_left hz.le hl
    linarith [ht.2]
  have h7 : (1 - 2 * l) * t ≤ min (R x) (R y) := le_min (h4 x h1) (h4 y h2)
  rw [div_le_iff₀ (by linarith)] at hxy
  nlinarith

/-! ### Gaussian fields -/

/-- The sum of independent centred Gaussian vectors with covariances `S₁`, `S₂`. -/
theorem cov_gauss_add {S₁ S₂ : Matrix V V ℝ} (h1 : S₁.PosSemidef) (h2 : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map (fun p => p.1 + p.2) =
      multivariateGaussian 0 (S₁ + S₂) := by
  change (multivariateGaussian 0 S₁) ∗ (multivariateGaussian 0 S₂) = _
  refine Measure.ext_of_charFun ?_
  ext x
  rw [charFun_conv, charFun_multivariateGaussian h1, charFun_multivariateGaussian h2,
    charFun_multivariateGaussian (h1.add h2), ← Complex.exp_add]
  congr 1
  rw [Matrix.add_mulVec, dotProduct_add]
  simp; ring

/-- Two values of a centred Gaussian vector with covariance zero are independent. -/
theorem cov_gauss_indep {S : Matrix V V ℝ} (hS : S.PosSemidef) (x y : V) (hxy : S x y = 0) :
    IndepFun (fun w : EuclideanSpace ℝ V => w x) (fun w => w y) (multivariateGaussian 0 S) := by
  refine HasGaussianLaw.indepFun_of_covariance_eq_zero ?_ ?_
  · have h1 : HasGaussianLaw (id : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
        (multivariateGaussian 0 S) := ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
    exact h1.map ((EuclideanSpace.proj x : EuclideanSpace ℝ V →L[ℝ] ℝ).prod (EuclideanSpace.proj y))
  · rw [covariance_eval_multivariateGaussian hS, hxy]

end Rg
