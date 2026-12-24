module

public import DSTriviality.WalkTree

/-!
# Lattice `φ⁴` at weak coupling, close to a given free model

The Proposition of Section 4 of `ads_weak_window.md`, for a finite set of sites and an abstract kernel `Ω`.
The free model has the quadratic form `½ ∑ d_x φ_x² - ½ ∑ J_xy φ_x φ_y` with the inverse `C`; the interacting one has in addition
`∑ (t φ_x⁴ - 6 t C_xx φ_x²)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

namespace DSTriviality.Weak4

open DSTriviality.PhiFour

set_option linter.unusedSectionVars false

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The two-point function of the model with coupling `t` and the first-order mass counterterm. -/
noncomputable def Gt (d : ι → ℝ) (J C : Matrix ι ι ℝ) (t : ℝ) (x y : ι) : ℝ := S2 (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J x y

/-- `-U₄(w,w,w,y)`. -/
noncomputable def ut (d : ι → ℝ) (J C : Matrix ι ι ℝ) (t : ℝ) (w y : ι) : ℝ := -U4 (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J w w w y

/-- The free model: `J ≥ 0` symmetric, a positive definite form, and its inverse `C`. -/
structure Free (d : ι → ℝ) (J C : Matrix ι ι ℝ) : Prop where
  nn : EntryNonneg J
  sym : J.IsSymm
  gap : ∃ κ : ℝ, 0 < κ ∧ ∀ φ : ι → ℝ, κ * nsq φ ≤ 1 / 2 * ∑ x, d x * φ x ^ 2 - pair J φ
  inv : C * (Matrix.diagonal d - J) = 1

lemma gauss_int {κ : ℝ} (h : 0 < κ) : Integrable fun φ : ι → ℝ => exp (-κ * nsq φ) := by
  have := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ)) (f := fun _ t => exp (-κ * t ^ 2)) fun _ => integrable_exp_neg_mul_sq h
  refine this.congr (ae_of_all _ fun φ => ?_)
  simp only [nsq, ← exp_sum, Finset.mul_sum]

variable {d : ι → ℝ} {J C : Matrix ι ι ℝ}

lemma wt_le {κ T : ℝ} (hκ : ∀ φ : ι → ℝ, κ * nsq φ ≤ 1 / 2 * ∑ x, d x * φ x ^ 2 - pair J φ) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) (φ : ι → ℝ) :
    weight (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J φ ≤ exp (9 * T * ∑ x, C x x ^ 2) * exp (-κ * nsq φ) := by
  unfold weight
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h := hκ φ
  have e : site (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) φ = 1 / 2 * ∑ x, d x * φ x ^ 2 + ∑ x, t * (φ x ^ 4 - 6 * C x x * φ x ^ 2) := by
    unfold site
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have q : -(9 * T * ∑ x, C x x ^ 2) ≤ ∑ x, t * (φ x ^ 4 - 6 * C x x * φ x ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have a := mul_nonneg t0 (sq_nonneg (φ x ^ 2 - 3 * C x x))
    have b := mul_le_mul_of_nonneg_right tT (sq_nonneg (C x x))
    nlinarith
  rw [e]; linarith

/-- Continuity in the coupling, down to zero. -/
lemma cont_int (F : Free d J C) (T : ℝ) {p : (ι → ℝ) → ℝ} (mp : Measurable p) {A : ℝ} (hp : ∀ φ, |p φ| ≤ 1 + A * nsq φ) (A0 : 0 ≤ A) :
    ContinuousOn (fun t => ∫ φ, p φ * weight (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J φ) (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, Integrable fun φ => p φ * weight (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J φ := by
  obtain ⟨κ, κ0, hκ⟩ := F.gap
  set E := exp (9 * T * ∑ x, C x x ^ 2)
  have dom : ∀ t ∈ Set.Icc 0 T, ∀ φ : ι → ℝ, ‖p φ * weight (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J φ‖
      ≤ (1 + 2 * A / κ) * E * exp (-(κ / 2) * nsq φ) := fun t ht φ => by
    have n := nsq_nonneg φ
    have w0 : 0 < weight (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J φ := exp_pos _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w0]
    have a : 1 + A * nsq φ ≤ (1 + 2 * A / κ) * exp (κ / 2 * nsq φ) := by
      have h1 := add_one_le_exp (κ / 2 * nsq φ)
      have h2 : 1 ≤ exp (κ / 2 * nsq φ) := one_le_exp (by positivity)
      have h3 : 2 * A / κ * (κ / 2 * nsq φ) = A * nsq φ := by field_simp
      have h4 : 0 ≤ 2 * A / κ := by positivity
      nlinarith
    calc _ ≤ ((1 + 2 * A / κ) * exp (κ / 2 * nsq φ)) * (E * exp (-κ * nsq φ)) :=
          mul_le_mul ((hp φ).trans a) (wt_le hκ ht.1 ht.2 φ) w0.le (by positivity)
      _ = _ := by
        have : exp (-(κ / 2) * nsq φ) = exp (κ / 2 * nsq φ) * exp (-κ * nsq φ) := by rw [← exp_add]; congr 1; ring
        rw [this]; ring
  have I := (gauss_int (ι := ι) (half_pos κ0)).const_mul ((1 + 2 * A / κ) * E)
  have ms : ∀ t : ℝ, AEStronglyMeasurable (fun φ : ι → ℝ => p φ * weight (fun _ => 4 * t) (fun x => d x - 12 * t * C x x) J φ) volume :=
    fun t => (mp.mul (measurable_weight _ _ _)).aestronglyMeasurable
  refine ⟨continuousOn_of_dominated (fun t _ => ms t) (fun t ht => ae_of_all _ (dom t ht)) I (ae_of_all _ fun φ => ?_), fun t ht => I.mono' (ms t) (ae_of_all _ (dom t ht))⟩
  unfold weight site
  fun_prop

lemma Gt_cont (F : Free d J C) (T : ℝ) (x y : ι) : ContinuousOn (fun t => Gt d J C t x y) (Set.Icc 0 T) := by
  have a := (cont_int F T (p := fun φ => φ x * φ y) (by fun_prop) (A := 1) (fun φ => by
    have h1 := sq_le_nsq φ x
    have h2 := sq_le_nsq φ y
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (φ x + φ y), sq_nonneg (φ x - φ y)]) zero_le_one).1
  have b := cont_int F T (p := fun _ => 1) measurable_const (A := 0) (fun φ => by simp) le_rfl
  simp only [one_mul] at b
  exact a.div b.1 fun t ht => (integral_exp_pos (b.2 t ht)).ne'

/-- **Integration by parts**, equation (3). -/
lemma ibp (F : Free d J C) {t : ℝ} (t0 : 0 < t) (x y : ι) : Gt d J C t x y = C x y
    - 12 * t * ∑ w, C x w * ((Gt d J C t w w - C w w) * Gt d J C t w y) + 4 * t * ∑ w, C x w * ut d J C t w y := by
  have hl : ∀ i : ι, 0 < (fun _ : ι => 4 * t) i := fun _ => by positivity
  set b : ι → ℝ := fun x => d x - 12 * t * C x x with hb
  have Z := part_pos (b := b) hl J
  set lam : ι → ℝ := fun _ => 4 * t with hlam
  have e2 : ∀ u v, wI lam b J (fun φ => φ u * φ v) = Gt d J C t u v * ∫ φ, weight lam b J φ := fun u v => by
    unfold Gt S2 avg wI; rw [div_mul_cancel₀ _ Z.ne']
  have sd : ∀ w, ∑ z, (Matrix.diagonal d - J) w z * Gt d J C t z y = (1 : Matrix ι ι ℝ) w y
      - 12 * t * ((Gt d J C t w w - C w w) * Gt d J C t w y) + 4 * t * ut d J C t w y := fun w => by
    have s := schwinger hl F.sym b w (p := fun φ => φ y) (p' := fun _ => if y = w then 1 else 0) (.coord y) (.const _) fun φ => by
      unfold HasLineDerivAt
      simp only [single_at]
      exact (((hasDerivAt_id (0:ℝ)).mul_const _).const_add (φ y)).congr_deriv (by simp)
    simp only [e2] at s
    have e4 : wI lam b J (fun φ => φ w ^ 2 * (φ w * φ y)) = S4 lam b J w w w y * ∫ φ, weight lam b J φ := by
      unfold S4 avg wI; rw [div_mul_cancel₀ _ Z.ne']
      exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; ring)
    have e0 : wI lam b J (fun _ => if y = w then 1 else 0) = (1 : Matrix ι ι ℝ) w y * ∫ φ, weight lam b J φ := by
      unfold wI; rw [integral_const_mul, Matrix.one_apply]; simp only [eq_comm]
    have es : ∑ z, J w z * (Gt d J C t z y * ∫ φ, weight lam b J φ) = (∑ z, J w z * Gt d J C t z y) * ∫ φ, weight lam b J φ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e4, e0, es] at s
    have s' : lam w * S4 lam b J w w w y + b w * Gt d J C t w y = (1 : Matrix ι ι ℝ) w y + ∑ z, J w z * Gt d J C t z y :=
      mul_right_cancel₀ Z.ne' (by linarith)
    have u4 : ut d J C t w y = -(S4 lam b J w w w y - 3 * (Gt d J C t w w * Gt d J C t w y)) := by unfold ut U4 Gt; ring
    have l : ∑ z, (Matrix.diagonal d - J) w z * Gt d J C t z y = d w * Gt d J C t w y - ∑ z, J w z * Gt d J C t z y := by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [l, u4]
    simp only [hlam, hb] at s' ⊢
    linear_combination s'
  have M : (C * ((Matrix.diagonal d - J) * Matrix.of (Gt d J C t))) x y = Gt d J C t x y := by rw [← Matrix.mul_assoc, F.inv, Matrix.one_mul]; rfl
  have o : ∑ w, C x w * (1 : Matrix ι ι ℝ) w y = C x y := by rw [← Matrix.mul_apply, Matrix.mul_one]
  rw [← M, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, sd]
  rw [Finset.mul_sum, Finset.mul_sum, ← o, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

lemma Gt_nn (F : Free d J C) {t : ℝ} (t0 : 0 < t) (x y : ι) : 0 ≤ Gt d J C t x y := S2_nonneg (fun _ => by positivity) F.nn x y

lemma Gt_symm (t : ℝ) (x y : ι) : Gt d J C t x y = Gt d J C t y x := S2_symm _ _ _ _ _

/-- The bounds (4). -/
lemma ut_bd (F : Free d J C) {t : ℝ} (t0 : 0 < t) (w y : ι) : 0 ≤ ut d J C t w y ∧ ut d J C t w y ≤ 24 * t * ∑ v, Gt d J C t w v ^ 3 * Gt d J C t v y := by
  have hl : ∀ i : ι, 0 < (fun _ : ι => 4 * t) i := fun _ => by positivity
  constructor
  · have := lebowitz hl (b := fun x => d x - 12 * t * C x x) F.nn w w w y
    unfold ut; linarith
  · refine (walk_tree hl F.nn F.sym (fun x => d x - 12 * t * C x x) w w w y).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Gt_symm t v y]; unfold Gt; ring

/-- At zero coupling the two-point function is `C`. -/
lemma Gt_zero (F : Free d J C) (x y : ι) : Gt d J C 0 x y = C x y := by
  have l : ∀ u v, Tendsto (fun t => Gt d J C t u v) (𝓝[>] 0) (𝓝 (Gt d J C 0 u v)) := fun u v =>
    ((Gt_cont F 1 u v) 0 (by simp)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos)) |>.mono_right le_rfl
  have t0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have u0 : ∀ w, Tendsto (fun t => ut d J C t w y) (𝓝[>] 0) (𝓝 0) := fun w => by
    have up : Tendsto (fun t => 24 * t * ∑ v, Gt d J C t w v ^ 3 * Gt d J C t v y) (𝓝[>] 0) (𝓝 (24 * 0 * ∑ v, Gt d J C 0 w v ^ 3 * Gt d J C 0 v y)) :=
      (t0.const_mul 24).mul (tendsto_finsetSum _ fun v _ => ((l w v).pow 3).mul (l v y))
    rw [mul_zero, zero_mul] at up
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (eventually_mem_nhdsWithin.mono fun t ht => (ut_bd F ht w y).1)
      (eventually_mem_nhdsWithin.mono fun t ht => (ut_bd F ht w y).2)
  have r : Tendsto (fun t => C x y - 12 * t * ∑ w, C x w * ((Gt d J C t w w - C w w) * Gt d J C t w y) + 4 * t * ∑ w, C x w * ut d J C t w y) (𝓝[>] 0)
      (𝓝 (C x y - 12 * 0 * ∑ w, C x w * ((Gt d J C 0 w w - C w w) * Gt d J C 0 w y) + 4 * 0 * ∑ w, C x w * 0)) :=
    (tendsto_const_nhds.sub ((t0.const_mul 12).mul (tendsto_finsetSum _ fun w _ => (((l w w).sub_const _).mul (l w y)).const_mul _))).add
      ((t0.const_mul 4).mul (tendsto_finsetSum _ fun w _ => (u0 w).const_mul _))
  have := tendsto_nhds_unique (l x y) (r.congr' (eventually_mem_nhdsWithin.mono fun t ht => (ibp F ht x y).symm))
  simpa using this

lemma C_nn (F : Free d J C) (x y : ι) : 0 ≤ C x y := by
  rw [← Gt_zero F]
  exact ge_of_tendsto (((Gt_cont F 1 x y) 0 (by simp)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))) (eventually_mem_nhdsWithin.mono fun t ht => Gt_nn F ht x y)

/-- The kernel and the three sums of Lemma 3. -/
structure Ker (C Ω : ι → ι → ℝ) (c₀ A1 A2 A3 : ℝ) : Prop where
  c0 : 0 < c₀
  pos : ∀ x y, 0 < Ω x y
  sym : ∀ x y, Ω x y = Ω y x
  le : ∀ x y, C x y ≤ c₀ * Ω x y
  s1 : ∀ x y, ∑ w, Ω x w * Ω w y ≤ A1 * Ω x y
  s2 : ∀ x y, ∑ w, Ω x w ^ 3 * Ω w y ≤ A2 * Ω x y
  s3 : ∀ x, ∑ w, Ω x w ^ 2 ≤ A3

variable {Ω : ι → ι → ℝ} {c₀ A1 A2 A3 : ℝ}

/-- One step: `G ≤ 2 c₀ Ω` improves itself. -/
lemma step (F : Free d J C) (K : Ker C Ω c₀ A1 A2 A3) {t : ℝ} (t0 : 0 < t) (h3 : 48 * c₀ ^ 2 * A3 * t ≤ 1)
    (h : ∀ x y, Gt d J C t x y ≤ 2 * c₀ * Ω x y) (x y : ι) : |Gt d J C t x y - C x y| ≤ 3072 * c₀ ^ 5 * A2 * A1 * t ^ 2 * Ω x y := by
  have hc := K.c0
  have : Nonempty ι := ⟨x⟩
  have A20 : 0 ≤ A2 := by
    have := (Finset.sum_nonneg fun w _ => mul_nonneg (pow_nonneg (K.pos x w).le 3) (K.pos w x).le).trans (K.s2 x x)
    exact nonneg_of_mul_nonneg_left this (K.pos x x)
  have A30 : 0 ≤ A3 := (Finset.sum_nonneg fun w _ => sq_nonneg _).trans (K.s3 x)
  set G := Gt d J C t with hG
  have G0 : ∀ x y, 0 ≤ G x y := Gt_nn F t0
  have C0 := C_nn F
  -- the cumulant
  have U : ∀ w y, |ut d J C t w y| ≤ 384 * c₀ ^ 4 * t * A2 * Ω w y := fun w y => by
    obtain ⟨a, b⟩ := ut_bd F t0 w y
    rw [abs_of_nonneg a]
    refine b.trans ?_
    calc _ ≤ 24 * t * ∑ v, (2 * c₀ * Ω w v) ^ 3 * (2 * c₀ * Ω v y) := by
          gcongr with v _
          · exact G0 v y
          · have := K.pos w v; positivity
          · exact G0 w v
          · exact h w v
          · exact h v y
      _ = 384 * c₀ ^ 4 * t * ∑ v, Ω w v ^ 3 * Ω v y := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ 384 * c₀ ^ 4 * t * (A2 * Ω w y) := by gcongr; exact K.s2 w y
      _ = _ := by ring
  -- the diagonal
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun x => |G x x - C x x|) Finset.univ_nonempty
  set E := |G z z - C z z| with hE
  have E0 : 0 ≤ E := abs_nonneg _
  have B : ∀ x y, |G x y - C x y| ≤ (24 * c₀ ^ 2 * t * E + 1536 * c₀ ^ 5 * t ^ 2 * A2) * ∑ w, Ω x w * Ω w y := fun x y => by
    have e := ibp F t0 x y
    have e' : G x y - C x y = ∑ w, (4 * t * (C x w * ut d J C t w y) - 12 * t * (C x w * ((G w w - C w w) * G w y))) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
    rw [e', Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (abs_sub _ _).trans ?_)
    have p := K.pos x w
    have q := K.pos w y
    have a1 : |4 * t * (C x w * ut d J C t w y)| ≤ 4 * t * (c₀ * Ω x w * (384 * c₀ ^ 4 * t * A2 * Ω w y)) := by
      rw [abs_mul (4 * t), abs_mul (C x w), abs_of_nonneg (C0 x w), abs_of_nonneg (by positivity : 0 ≤ 4 * t)]
      gcongr
      · exact K.le x w
      · exact U w y
    have a2 : |12 * t * (C x w * ((G w w - C w w) * G w y))| ≤ 12 * t * (c₀ * Ω x w * (E * (2 * c₀ * Ω w y))) := by
      rw [abs_mul (12 * t), abs_mul (C x w), abs_mul _ (G w y), abs_of_nonneg (C0 x w), abs_of_nonneg (G0 w y), abs_of_nonneg (by positivity : 0 ≤ 12 * t)]
      gcongr
      · exact mul_nonneg (abs_nonneg _) (G0 w y)
      · exact K.le x w
      · exact G0 w y
      · exact hz w (Finset.mem_univ w)
      · exact h w y
    calc _ ≤ _ := add_le_add a1 a2
      _ = _ := by ring
  have E1 : E ≤ 3072 * c₀ ^ 5 * t ^ 2 * A2 * A3 := by
    have b := B z z
    have s : ∑ w, Ω z w * Ω w z ≤ A3 := (Finset.sum_congr rfl fun w _ => by rw [K.sym w z]; ring).trans_le (K.s3 z)
    have b' := b.trans (mul_le_mul_of_nonneg_left s (by positivity))
    change E ≤ _ at b'
    have := mul_le_mul_of_nonneg_right h3 E0
    nlinarith
  have E2 : 24 * c₀ ^ 2 * t * E ≤ 1536 * c₀ ^ 5 * t ^ 2 * A2 := by
    have a := mul_le_mul_of_nonneg_left E1 (by positivity : 0 ≤ 24 * c₀ ^ 2 * t)
    have b := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1536 * c₀ ^ 5 * t ^ 2 * A2)
    nlinarith
  have s0 : 0 ≤ ∑ w, Ω x w * Ω w y := Finset.sum_nonneg fun w _ => (mul_pos (K.pos x w) (K.pos w y)).le
  calc _ ≤ _ := B x y
    _ ≤ (3072 * c₀ ^ 5 * t ^ 2 * A2) * ∑ w, Ω x w * Ω w y := mul_le_mul_of_nonneg_right (by linarith) s0
    _ ≤ (3072 * c₀ ^ 5 * t ^ 2 * A2) * (A1 * Ω x y) := by gcongr; exact K.s1 x y
    _ = _ := by ring

/-- **The Proposition of Section 4**, with explicit constants. -/
theorem weak_prop (F : Free d J C) (K : Ker C Ω c₀ A1 A2 A3) {t : ℝ} (t0 : 0 < t) (h1 : 6144 * c₀ ^ 4 * A2 * A1 * t ^ 2 ≤ 1)
    (h3 : 48 * c₀ ^ 2 * A3 * t ≤ 1) (x y : ι) : |Gt d J C t x y - C x y| ≤ 3072 * c₀ ^ 5 * A2 * A1 * t ^ 2 * Ω x y ∧ Gt d J C t x y ≤ 2 * c₀ * Ω x y := by
  have hc := K.c0
  have : Nonempty (ι × ι) := ⟨(x, y)⟩
  have pp : ∀ x y, 0 < c₀ * Ω x y := fun x y => mul_pos hc (K.pos x y)
  have A3n : 0 ≤ A3 := (Finset.sum_nonneg fun w _ => sq_nonneg _).trans (K.s3 x)
  have A20 : 0 ≤ A2 := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun w _ => mul_nonneg (pow_nonneg (K.pos x w).le 3) (K.pos w x).le).trans (K.s2 x x)) (K.pos x x)
  have A10 : 0 ≤ A1 := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun w _ => (mul_pos (K.pos x w) (K.pos w x)).le).trans (K.s1 x x)) (K.pos x x)
  let g : ℝ → ℝ := fun s => Finset.univ.sup' Finset.univ_nonempty fun q : ι × ι => Gt d J C s q.1 q.2 / (c₀ * Ω q.1 q.2)
  have gc : ContinuousOn g (Set.Icc 0 t) := ContinuousOn.finset_sup'_apply _ fun q _ => (Gt_cont F t q.1 q.2).div_const _
  have gle : ∀ {s c}, g s ≤ c ↔ ∀ x y, Gt d J C s x y ≤ c * (c₀ * Ω x y) := fun {s c} => by
    simp only [g, Finset.sup'_le_iff, Finset.mem_univ, true_imp_iff, Prod.forall]
    exact forall₂_congr fun x y => div_le_iff₀ (pp x y)
  have imp : ∀ s, 0 < s → s ≤ t → g s ≤ 2 → g s ≤ 3 / 2 := fun s s0 st gs => gle.2 fun x y => by
    have a := step F K s0 (by
      refine le_trans ?_ h3
      gcongr) (fun x y => (gle.1 gs x y).trans (le_of_eq (by ring))) x y
    have b : 6144 * c₀ ^ 4 * A2 * A1 * s ^ 2 ≤ 1 := le_trans (by gcongr) h1
    have c := mul_le_mul_of_nonneg_right b (pp x y).le
    have e := (abs_le.1 a).2
    have f := K.le x y
    nlinarith
  have g0 : g 0 ≤ 1 := gle.2 fun x y => by rw [Gt_zero F, one_mul]; exact K.le x y
  have fin : g t ≤ 2 := by
    by_contra k
    rw [not_le] at k
    obtain ⟨s, hs, es⟩ := intermediate_value_Icc t0.le gc (Set.mem_Icc.2 ⟨g0.trans (by norm_num), k.le⟩ : (2:ℝ) ∈ _)
    have s0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by rw [← e] at es; linarith
    have := imp s s0 hs.2 es.le
    linarith
  have G2 : ∀ x y, Gt d J C t x y ≤ 2 * c₀ * Ω x y := fun x y => (gle.1 fin x y).trans (le_of_eq (by ring))
  exact ⟨step F K t0 h3 G2 x y, G2 x y⟩

end DSTriviality.Weak4
