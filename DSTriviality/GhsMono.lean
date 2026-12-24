module

public import DSTriviality.Ghs

/-!
# Means and covariances as functions of the source and the couplings
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean of `φ_x`. -/
noncomputable def mn (ν : Measure (ι → ℝ)) (x : ι) : ℝ := ∫ φ, φ x ∂ν

/-- The truncated two-point function. -/
noncomputable def cv (ν : Measure (ι → ℝ)) (x y : ι) : ℝ := ∫ φ, φ x * φ y ∂ν - (∫ φ, φ x ∂ν) * ∫ φ, φ y ∂ν

lemma cv_symm (ν : Measure (ι → ℝ)) (x y : ι) : cv ν x y = cv ν y x := by unfold cv; simp only [mul_comm]

section
variable {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-! ### Griffiths' inequalities -/

theorem mn_nonneg {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (x : ι) : 0 ≤ mn (st ρ K h) x := by
  have := st_prob hρ K h
  have k := two_pos hρ h0 (fun _ _ => le_rfl) n0 (fun _ => le_rfl) (Pos.coord (x, 0))
  rw [mean_sum (st_gauss hρ K h)] at k
  unfold mn; linarith

theorem cv_nonneg {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (x y : ι) : 0 ≤ cv (st ρ K h) x y := by
  have := st_prob hρ K h
  have k := two_pos hρ h0 (fun _ _ => le_rfl) n0 (fun _ => le_rfl) ((Pos.coord (x, 1)).mul (Pos.coord (y, 1)))
  rw [mean_dd (st_gauss hρ K h)] at k
  unfold cv; linarith

/-- **The means increase with the couplings and with the source.** -/
theorem mn_mono {K K' : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K' x y) (hK : ∀ x y, K' x y ≤ K x y) {h h' : ι → ℝ} (n0 : ∀ x, 0 ≤ h' x)
    (hh : ∀ x, h' x ≤ h x) (x : ι) : mn (st ρ K' h') x ≤ mn (st ρ K h) x := by
  have := st_prob hρ K h
  have := st_prob hρ K' h'
  have k := two_pos hρ h0 hK n0 hh (Pos.coord (x, 1))
  have b := bil (μ := st ρ K h) (ν := st ρ K' h') (f := ![fun φ => φ x, fun _ => -1]) (g := ![fun _ => 1, fun φ => φ x])
    (by intro a; fin_cases a; exacts [st_int hρ K h (tm_coord x), integrable_const _]) (by intro a; fin_cases a; exacts [integrable_const _, st_int hρ K' h' (tm_coord x)])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, neg_mul, one_mul, integral_const, probReal_univ, smul_eq_mul] at b
  simp only [sd, one_ne_zero, ite_false, sub_eq_add_neg] at k
  rw [b] at k
  unfold mn; linarith

/-! ### Derivatives along the source -/

omit hρ in
lemma tm_exp_abs (k : ι → ℝ) {c : ℝ} (c0 : 0 ≤ c) : Tm (nsq (ι := ι)) fun φ => exp (c * |lin k φ|) := by
  refine ⟨((lin_meas k).norm.const_mul c).exp, exp (c * ∑ i, |k i|), c * ∑ i, |k i|, (exp_pos _).le, by positivity, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (lin_le k φ) c0
  linarith

lemma num_deriv (K : Matrix ι ι ℝ) (h k : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ φ, f φ * exp (pair K φ + lin (h + s • k) φ) ∂free ι ρ) (∫ φ, f φ * lin k φ * exp (pair K φ + lin (h + s • k) φ) ∂free ι ρ) s := by
  have T := (hf.mul (tm_lin k)).abs.mul ((tm_exp_lin K h).mul (tm_exp_abs k (by positivity : 0 ≤ |s| + 1)))
  have e : ∀ (t : ℝ) φ, pair K φ + lin (h + t • k) φ = pair K φ + lin h φ + t * lin k φ := fun t φ => by rw [lin_add, lin_smul]; ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (s : ℝ) φ => f φ * exp (pair K φ + lin (h + s • k) φ))
    (F' := fun (s : ℝ) φ => f φ * lin k φ * exp (pair K φ + lin (h + s • k) φ)) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun t => (hf.mul (tm_exp_lin K _)).1.aestronglyMeasurable) (Tm.int (nsq_int hρ) (hf.mul (tm_exp_lin K _)))
    ((hf.mul (tm_lin k)).mul (tm_exp_lin K _)).1.aestronglyMeasurable (ae_of_all _ fun φ t ht => ?_) (Tm.int (nsq_int hρ) T) (ae_of_all _ fun φ t _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), e]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_pos _).le
    have h1 : |t| ≤ |s| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t s; linarith
    calc t * lin k φ ≤ |t * lin k φ| := le_abs_self _
      _ = |t| * |lin k φ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · simp only [e]
    have := (((hasDerivAt_id t).mul_const (lin k φ)).const_add (pair K φ + lin h φ)).exp.const_mul (f φ)
    refine this.congr_deriv ?_
    simp only [id]; ring

omit hρ in
lemma st_val (K : Matrix ι ι ℝ) (h : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    ∫ φ, f φ ∂st ρ K h = (∫ φ, f φ * exp (pair K φ + lin h φ) ∂free ι ρ) / ∫ φ, exp (pair K φ + lin h φ) ∂free ι ρ := by
  unfold st
  rw [integral_tilted, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun φ => by simp only [smul_eq_mul]; ring)

lemma zz_pos (K : Matrix ι ι ℝ) (h : ι → ℝ) : 0 < ∫ φ, exp (pair K φ + lin h φ) ∂free ι ρ := by
  have := free_ne (ι := ι) hρ
  exact integral_exp_pos (exp_int hρ K h)

/-- **The derivative of an expectation along the source is a covariance.** -/
theorem st_deriv (K : Matrix ι ι ℝ) (h k : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ φ, f φ ∂st ρ K (h + s • k))
      (∫ φ, f φ * lin k φ ∂st ρ K (h + s • k) - (∫ φ, f φ ∂st ρ K (h + s • k)) * ∫ φ, lin k φ ∂st ρ K (h + s • k)) s := by
  have a := num_deriv hρ K h k hf s
  have b := num_deriv hρ K h k (Tm.const 1) s
  simp only [one_mul] at b
  have z := zz_pos hρ K (h + s • k)
  simp only [st_val]
  refine (a.div b z.ne').congr_deriv ?_
  field_simp

lemma int_lin (K : Matrix ι ι ℝ) (h k : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : ∫ φ, f φ * lin k φ ∂st ρ K h = ∑ z, k z * ∫ φ, f φ * φ z ∂st ρ K h := by
  have : ∀ φ : ι → ℝ, f φ * lin k φ = ∑ z, k z * (f φ * φ z) := fun φ => by
    unfold lin; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [integral_finsetSum _ fun z _ => (st_int hρ K h (hf.mul (tm_coord z))).const_mul _]
  exact Finset.sum_congr rfl fun z _ => integral_const_mul _ _

lemma mn_deriv (K : Matrix ι ι ℝ) (h k : ι → ℝ) (x : ι) (s : ℝ) : HasDerivAt (fun s : ℝ => mn (st ρ K (h + s • k)) x) (∑ z, k z * cv (st ρ K (h + s • k)) x z) s := by
  refine (st_deriv hρ K h k (tm_coord x) s).congr_deriv ?_
  rw [int_lin hρ _ _ _ (tm_coord x)]
  have := int_lin hρ K (h + s • k) k (Tm.const 1)
  simp only [one_mul] at this
  rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by unfold cv; ring

lemma cv_deriv (K : Matrix ι ι ℝ) (h k : ι → ℝ) (x y : ι) (s : ℝ) : HasDerivAt (fun s : ℝ => cv (st ρ K (h + s • k)) x y) (∑ z, k z * k3 (st ρ K (h + s • k)) x y z) s := by
  have a := st_deriv hρ K h k ((tm_coord x).mul (tm_coord y)) s
  have b := mn_deriv hρ K h k x s
  have c := mn_deriv hρ K h k y s
  refine (a.sub (b.mul c)).congr_deriv ?_
  rw [int_lin hρ _ _ _ ((tm_coord x).mul (tm_coord y))]
  have := int_lin hρ K (h + s • k) k (Tm.const 1)
  simp only [one_mul] at this
  rw [this, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : ∀ φ : ι → ℝ, φ x * φ y * φ z = φ x * (φ y * φ z) := fun _ => mul_assoc _ _ _
  simp only [e]
  unfold cv k3 mn; ring

/-- **The covariances decrease when the source increases** (from GHS). -/
theorem ghs_cov (h4 : Four ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h h' : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ h' x) (x y : ι) :
    cv (st ρ K h') x y ≤ cv (st ρ K h) x y := by
  have d := cv_deriv hρ K h (h' - h) x y
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1) (f := fun s : ℝ => cv (st ρ K (h + s • (h' - h))) x y)
    (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => by
    rw [interior_Icc] at hs
    rw [(d s).deriv]
    refine Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hh z)) (ghs_three hρ h4 h0 (fun w => ?_) x y z)
    have := mul_nonneg hs.1.le (sub_nonneg.2 (hh w))
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith [n0 w]
  have := anti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simpa using this

end

/-! ## The laws -/

lemma sh_phi4 (C l mu : ℝ) : sh C (phi4 l mu) = phi4 l (mu + 2 * C) := by
  unfold sh phi4
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  ext s
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; ring

/-- The rotation of four copies. -/
noncomputable def ro : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun e := ((1 / 2 * (e.1.1 + e.1.2 + (e.2.1 + e.2.2)), 1 / 2 * (e.1.1 + e.1.2 - (e.2.1 + e.2.2))),
    (1 / 2 * (e.1.1 - e.1.2 + (e.2.1 - e.2.2)), 1 / 2 * (e.1.1 - e.1.2 - (e.2.1 - e.2.2))))
  map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' _ _ := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma ro_ro (e : (ℝ × ℝ) × (ℝ × ℝ)) : ro (ro e) = e := by
  ext <;> simp only [ro, LinearMap.coe_mk, AddHom.coe_mk] <;> ring

/-- Sign changes of the four coordinates. -/
def si (ε : Fin 4 → Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun e := ((sgn (ε 0) * e.1.1, sgn (ε 1) * e.1.2), (sgn (ε 2) * e.2.1, sgn (ε 3) * e.2.2))
  map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' _ _ := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma si_si (ε : Fin 4 → Fin 2) (e : (ℝ × ℝ) × (ℝ × ℝ)) : si ε (si ε e) = e := by
  have h := fun j => sgn_sq (ε j)
  ext <;> simp only [si, LinearMap.coe_mk, AddHom.coe_mk] <;> rw [← mul_assoc, h, one_mul]

/-- The coordinates; the last one has the opposite sign. -/
def co (k : Fin 4) (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := ![e.1.1, e.1.2, e.2.1, -e.2.2] k

lemma r4_ro (e : (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin 4) : r4 k (ro e) = 2 * co k e := by
  fin_cases k <;> simp [r4, co, ro] <;> ring

/-- The action of one site. -/
noncomputable def ac (l mu s : ℝ) : ℝ := -(l * s ^ 4 + 1 / 2 * mu * s ^ 2)

lemma haar4 : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).IsAddHaarMeasure :=
  @Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _ volume volume (Measure.prod.instIsAddHaarMeasure _ _) (Measure.prod.instIsAddHaarMeasure _ _) _ _ _

/-- The action of four copies. -/
noncomputable def V4 (l mu : ℝ) (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := ac l mu e.1.1 + ac l mu e.1.2 + (ac l mu e.2.1 + ac l mu e.2.2)

lemma V4_meas (l mu : ℝ) : Measurable (V4 l mu) := by unfold V4 ac; fun_prop

lemma phi4_four (l mu : ℝ) : ((phi4 l mu).prod (phi4 l mu)).prod ((phi4 l mu).prod (phi4 l mu))
    = (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).withDensity fun e => ENNReal.ofReal (exp (V4 l mu e)) := by
  unfold phi4
  rw [prod_withDensity (by fun_prop) (by fun_prop), prod_withDensity (by fun_prop) (by fun_prop)]
  change Measure.withDensity volume _ = _
  congr 1
  ext e
  simp only [V4, ac, exp_add, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (mul_pos (exp_pos _) (exp_pos _)).le]

/-- The size of four numbers. -/
def n4 (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := e.1.1 ^ 2 + e.1.2 ^ 2 + (e.2.1 ^ 2 + e.2.2 ^ 2)

lemma n4_nn (e : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ n4 e := by unfold n4; positivity

lemma tm_r4 (k : Fin 4) : Tm n4 (r4 k) := by
  have a1 : Tm n4 fun e => e.1.1 := .of_sq (by fun_prop) fun e => by unfold n4; nlinarith [sq_nonneg e.1.2, sq_nonneg e.2.1, sq_nonneg e.2.2]
  have a2 : Tm n4 fun e => e.1.2 := .of_sq (by fun_prop) fun e => by unfold n4; nlinarith [sq_nonneg e.1.1, sq_nonneg e.2.1, sq_nonneg e.2.2]
  have a3 : Tm n4 fun e => e.2.1 := .of_sq (by fun_prop) fun e => by unfold n4; nlinarith [sq_nonneg e.1.1, sq_nonneg e.1.2, sq_nonneg e.2.2]
  have a4 : Tm n4 fun e => e.2.2 := .of_sq (by fun_prop) fun e => by unfold n4; nlinarith [sq_nonneg e.1.1, sq_nonneg e.1.2, sq_nonneg e.2.1]
  fin_cases k
  · exact Tm.add n4_nn (Tm.add n4_nn a1 a2) (Tm.add n4_nn a3 a4)
  · exact tm_sub n4_nn (Tm.add n4_nn a1 a2) (Tm.add n4_nn a3 a4)
  · exact Tm.add n4_nn (tm_sub n4_nn a1 a2) (tm_sub n4_nn a3 a4)
  · have := (Tm.const (N := n4) (-1)).mul (tm_sub n4_nn (tm_sub n4_nn a1 a2) (tm_sub n4_nn a3 a4))
    simp only [neg_one_mul] at this
    exact this

/-- The even part of the rotated weight. -/
noncomputable def w4 (l mu : ℝ) (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := exp (-(l / 4 * (e.1.1 ^ 4 + e.1.2 ^ 4 + e.2.1 ^ 4 + e.2.2 ^ 4 + 6 * (e.1.1 ^ 2 * e.1.2 ^ 2 + e.1.1 ^ 2 * e.2.1 ^ 2
  + e.1.1 ^ 2 * e.2.2 ^ 2 + e.1.2 ^ 2 * e.2.1 ^ 2 + e.1.2 ^ 2 * e.2.2 ^ 2 + e.2.1 ^ 2 * e.2.2 ^ 2)) + 1 / 2 * mu * (e.1.1 ^ 2 + e.1.2 ^ 2 + e.2.1 ^ 2 + e.2.2 ^ 2)))

lemma V4_ro (l mu : ℝ) (e : (ℝ × ℝ) × (ℝ × ℝ)) : exp (V4 l mu (ro e)) = exp (6 * l * (co 0 e * co 1 e * (co 2 e * co 3 e))) * w4 l mu e := by
  unfold w4
  rw [← exp_add]
  congr 1
  simp only [V4, ac, ro, co, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma w4_si (l mu : ℝ) (ε : Fin 4 → Fin 2) (e : (ℝ × ℝ) × (ℝ × ℝ)) : w4 l mu (si ε e) = w4 l mu e := by
  have s2 : ∀ j x, (sgn (ε j) * x) ^ 2 = x ^ 2 := fun j x => by rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
  have s4 : ∀ j x, (sgn (ε j) * x) ^ 4 = x ^ 4 := fun j x => by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s2, ← pow_mul]
  simp only [w4, si, LinearMap.coe_mk, AddHom.coe_mk, s2, s4]

lemma co_si (ε : Fin 4 → Fin 2) (e : (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin 4) : co k (si ε e) = sgn (ε k) * co k e := by
  fin_cases k <;> simp [co, si]

/-- **`φ⁴` laws.** -/
theorem r4_phi4 {l : ℝ} (hl : 0 < l) (mu : ℝ) : R4 (phi4 l mu) := by
  intro a
  have hρ := phi4_law hl mu
  have := hρ.fin
  have gi : ∀ c : ℝ, Integrable (fun e => exp (c * n4 e)) (((phi4 l mu).prod (phi4 l mu)).prod ((phi4 l mu).prod (phi4 l mu))) := fun c =>
    (((hρ.gauss c).mul_prod (hρ.gauss c)).mul_prod ((hρ.gauss c).mul_prod (hρ.gauss c))).congr (ae_of_all _ fun e => by simp only [n4, mul_add, exp_add])
  have F : Integrable (fun e => ∏ k, r4 k e ^ a k) (((phi4 l mu).prod (phi4 l mu)).prod ((phi4 l mu).prod (phi4 l mu))) := Tm.int gi (Tm.prod _ fun k => (tm_r4 k).pow _)
  have dm : Measurable fun e => ENNReal.ofReal (exp (V4 l mu e)) := (V4_meas l mu).exp.ennreal_ofReal
  rw [phi4_four] at F ⊢
  rw [integrable_withDensity_iff_integrable_smul' dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at F
  rw [integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] at F ⊢
  have haar := haar4
  rw [← integral_involution volume ro ro_ro]
  have F' := integrable_involution volume ro ro_ro F
  have key : ∀ e, exp (V4 l mu (ro e)) * ∏ k, r4 k (ro e) ^ a k = (∏ k, (2 * co k e) ^ a k) * exp (6 * l * (co 0 e * co 1 e * (co 2 e * co 3 e))) * w4 l mu e := fun e => by
    simp only [r4_ro]
    rw [mul_comm (exp _), mul_assoc, V4_ro]
  simp only [key] at F' ⊢
  have hq : Pos fun x : Fin 4 → ℝ => ∏ k, (2 * x k) ^ a k := by
    simp only [Fin.prod_univ_four]
    have c := fun k => ((Pos.const (κ := Fin 4) (a := 2) (by norm_num)).mul (.coord k)).pow (a k)
    exact (((c 0).mul (c 1)).mul (c 2)).mul (c 3)
  have hp : Pos fun x : Fin 4 → ℝ => 6 * l * (x 0 * x 1 * (x 2 * x 3)) :=
    (Pos.const (by positivity)).mul (((Pos.coord _).mul (.coord _)).mul ((Pos.coord _).mul (.coord _)))
  have res := integral_nonneg_of_pos volume co si si_si co_si (w := w4 l mu) (fun e => (exp_pos _).le) (w4_si l mu) hq hp
  beta_reduce at res
  generalize (fun e => (∏ k, (2 * co k e) ^ a k) * exp (6 * l * (co 0 e * co 1 e * (co 2 e * co 3 e))) * w4 l mu e) = G at res F' ⊢
  exact res F'

theorem four_phi4 {l : ℝ} (hl : 0 < l) (mu : ℝ) : Four (phi4 l mu) := fun C => by rw [sh_phi4]; exact r4_phi4 hl _

lemma sh_ising (C : ℝ) : sh C (ising 1) = ENNReal.ofReal (exp (-C)) • ising 1 := by
  unfold sh ising
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_add, lintegral_add_measure, _root_.smul_apply, _root_.add_apply]
  rw [← lintegral_indicator hs, ← lintegral_indicator hs, lintegral_dirac' _ (Measurable.indicator (by fun_prop) hs), lintegral_dirac' _ (Measurable.indicator (by fun_prop) hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, mul_add]
  congr 1 <;>
  · by_cases h : (1:ℝ) ∈ s <;> by_cases h' : (-1:ℝ) ∈ s <;> simp [h, h']

/-- Finite sums of point masses: every function is integrable. -/
def Pt {E : Type*} [MeasurableSpace E] (μ : Measure E) : Prop := ∀ f : E → ℝ, Integrable f μ

lemma Pt.add {E : Type*} [MeasurableSpace E] {μ ν : Measure E} (h : Pt μ) (k : Pt ν) : Pt (μ + ν) := fun f => (h f).add_measure (k f)

lemma pt_dirac {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] (x : E) : Pt (Measure.dirac x) := fun _ => integrable_dirac (by simp)

lemma ising_two : (ising 1).prod (ising 1) = Measure.dirac ((1:ℝ), (1:ℝ)) + Measure.dirac (1, -1) + (Measure.dirac (-1, 1) + Measure.dirac (-1, -1)) := by
  unfold ising
  simp only [Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac]
  abel

lemma pt_two : Pt ((ising 1).prod (ising 1)) := by
  rw [ising_two]
  exact ((pt_dirac _).add (pt_dirac _)).add ((pt_dirac _).add (pt_dirac _))

lemma two_int (f : ℝ × ℝ → ℝ) : ∫ e, f e ∂(ising 1).prod (ising 1) = f (1, 1) + f (1, -1) + (f (-1, 1) + f (-1, -1)) := by
  rw [ising_two, integral_add_measure (((pt_dirac _).add (pt_dirac _)) f) (((pt_dirac _).add (pt_dirac _)) f), integral_add_measure (pt_dirac _ f) (pt_dirac _ f),
    integral_add_measure (pt_dirac _ f) (pt_dirac _ f)]
  simp only [integral_dirac]

lemma pt_four : Pt (((ising 1).prod (ising 1)).prod ((ising 1).prod (ising 1))) := by
  rw [ising_two]
  simp only [Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac]
  have a := fun x : (ℝ × ℝ) × (ℝ × ℝ) => pt_dirac x
  have b := fun x y : (ℝ × ℝ) × (ℝ × ℝ) => (a x).add (a y)
  have c := fun x y z w : (ℝ × ℝ) × (ℝ × ℝ) => (b x y).add (b z w)
  exact ((c _ _ _ _).add (c _ _ _ _)).add ((c _ _ _ _).add (c _ _ _ _))

/-- **Ising spins.** -/
theorem four_ising : Four (ising 1) := fun C a => by
  have := (ising_law 1).fin
  set c := ENNReal.ofReal (exp (-C))
  rw [sh_ising]
  have e : ((c • ising 1).prod (c • ising 1)).prod ((c • ising 1).prod (c • ising 1)) = (c * c * (c * c)) • ((ising 1).prod (ising 1)).prod ((ising 1).prod (ising 1)) := by
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [e, integral_smul_measure]
  refine smul_nonneg ENNReal.toReal_nonneg ?_
  rw [integral_prod _ (pt_four _)]
  simp only [two_int, Fin.prod_univ_four, r4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  have n2 : ∀ n : ℕ, (-2 : ℝ) ^ n = (-1) ^ n * 2 ^ n := fun n => by rw [← mul_pow]; norm_num
  have n4 : ∀ n : ℕ, (-4 : ℝ) ^ n = (-1) ^ n * 4 ^ n := fun n => by rw [← mul_pow]; norm_num
  simp only [n2, n4]
  have z : ∀ n : ℕ, (0:ℝ) ≤ 0 ^ n := fun n => pow_nonneg le_rfl n
  have f : ∀ n : ℕ, (0:ℝ) ≤ 4 ^ n := fun n => by positivity
  have A0 := mul_nonneg (mul_nonneg (mul_nonneg (f (a 0)) (z (a 1))) (z (a 2))) (z (a 3))
  have A1 := mul_nonneg (mul_nonneg (mul_nonneg (z (a 0)) (f (a 1))) (z (a 2))) (z (a 3))
  have A2 := mul_nonneg (mul_nonneg (mul_nonneg (z (a 0)) (z (a 1))) (f (a 2))) (z (a 3))
  have A3 := mul_nonneg (mul_nonneg (mul_nonneg (z (a 0)) (z (a 1))) (z (a 2))) (f (a 3))
  have P : (0:ℝ) ≤ 2 ^ a 0 * 2 ^ a 1 * 2 ^ a 2 * 2 ^ a 3 := by positivity
  rcases neg_one_pow_eq_or ℝ (a 0) with h0 | h0 <;> rcases neg_one_pow_eq_or ℝ (a 1) with h1 | h1 <;> rcases neg_one_pow_eq_or ℝ (a 2) with h2 | h2 <;>
    rcases neg_one_pow_eq_or ℝ (a 3) with h3 | h3 <;> rw [h0, h1, h2, h3] <;> ring_nf at A0 A1 A2 A3 P ⊢ <;> linarith only [A0, A1, A2, A3, P]

end DSTriviality.Src
