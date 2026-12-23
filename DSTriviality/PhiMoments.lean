import DSTriviality.PhiBlock

/-!
# Newman's inequalities and moment bounds for finite `φ⁴` systems

`phi_newman`: Newman's inequalities for linear functions with nonnegative coefficients.  `scale_ineq`: the inequality
`⟨(15/16) l φ_x⁴ + (3/8) μ φ_x² - ½ ∑_y J_xy φ_x φ_y + ⅛ J_xx φ_x²⟩ ≤ 1`, from the change of variable `φ_x → φ_x / 2`.  `gV_bound`: hence the two-point function of the bond
model is at most a constant `MB` that does not depend on the volume.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace DSTriviality.GS

open Current
open PhiFour (nsq pair avg weight site)
open Spin (Tm G G4 gV g4V gInf g4Inf)

set_option linter.unusedSectionVars false

variable {l mu : ℝ} {V : Type*} [Fintype V] [DecidableEq V]

@[fun_prop] lemma dens_meas : Measurable (dens l mu) := by unfold dens; fun_prop

/-! ### Densities -/

/-- The product of the laws has a density. -/
lemma free_dens (hl : 0 < l) : (Measure.pi fun _ : V => nphi l mu) = volume.withDensity fun φ : V → ℝ => ∏ x, ENNReal.ofReal (dens l mu (φ x) / nrmz l mu) := by
  have := nphi_prob (mu := mu) hl
  have m : Measurable fun s : ℝ => ENNReal.ofReal (dens l mu s / nrmz l mu) := by unfold dens; fun_prop
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have g0 : ∀ s, 0 ≤ dens l mu s / nrmz l mu := fun s => div_nonneg (Real.exp_pos _).le (nrmz_pos hl).le
  have gi : ∀ x, Integrable (fun s => dens l mu s / nrmz l mu) (volume.restrict (s x)) := fun x => ((dens_int hl).div_const _).restrict
  have e : ∀ φ : V → ℝ, ∏ x, ENNReal.ofReal (dens l mu (φ x) / nrmz l mu) = ENNReal.ofReal (∏ x, dens l mu (φ x) / nrmz l mu) := fun φ =>
    (ENNReal.ofReal_prod_of_nonneg fun x _ => g0 _).symm
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun _ s => dens l mu s / nrmz l mu) gi) (ae_of_all _ fun φ => prod_nonneg fun x _ => g0 _),
    integral_fintype_prod_eq_prod (fun (_ : V) s => dens l mu s / nrmz l mu), ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg fun s => g0 s]
  refine prod_congr rfl fun x _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (gi x) (ae_of_all _ g0)]
  exact (withDensity_apply _ (hs x)).symm

lemma free_int (hl : 0 < l) (f : (V → ℝ) → ℝ) :
    ∫ φ, f φ ∂(Measure.pi fun _ : V => nphi l mu) = (∫ φ, f φ * ∏ x, dens l mu (φ x)) / nrmz l mu ^ Fintype.card V := by
  have p := nrmz_pos (mu := mu) hl
  have m : Measurable fun s : ℝ => ENNReal.ofReal (dens l mu s / nrmz l mu) := by unfold dens; fun_prop
  rw [free_dens hl, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun φ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_prod]
  have e : ∀ x, (ENNReal.ofReal (dens l mu (φ x) / nrmz l mu)).toReal = dens l mu (φ x) / nrmz l mu := fun x =>
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le)
  simp only [e]
  rw [prod_div_distrib, prod_const, card_univ, smul_eq_mul]; ring

lemma weight_eq (J : Matrix V V ℝ) (φ : V → ℝ) : weight (fun _ => 4 * l) (fun _ => mu) J φ = (∏ x, dens l mu (φ x)) * Real.exp (pair J φ) := by
  unfold PhiFour.weight dens PhiFour.site
  rw [Real.exp_add, ← Real.exp_sum, ← sum_neg_distrib]
  congr 2
  exact sum_congr rfl fun x _ => by ring

/-- Averages in the two notations. -/
lemma ev_avg (hl : 0 < l) (J : Matrix V V ℝ) (f : (V → ℝ) → ℝ) : Spin.ev (nphi l mu) J f = avg (fun _ => 4 * l) (fun _ => mu) J f := by
  have p := pow_pos (nrmz_pos (mu := mu) hl) (Fintype.card V)
  unfold Spin.ev PhiFour.avg
  rw [free_int hl, free_int hl, div_div_div_cancel_right₀ p.ne']
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only; rw [weight_eq]; ring
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only; rw [weight_eq]; ring

/-! ### Newman's inequalities -/

lemma ev_cont (hl : 0 < l) (J : Matrix V V ℝ) {g : ℕ → (V → ℝ) → ℝ} {f : (V → ℝ) → ℝ} {B : (V → ℝ) → ℝ} (hB : Tm nsq B) (mg : ∀ n, Measurable (g n))
    (h : ∀ n φ, |g n φ| ≤ B φ) (L : ∀ φ, Tendsto (fun n => g n φ) atTop (𝓝 (f φ))) :
    Tendsto (fun n => Spin.ev (nphi l mu) J (g n)) atTop (𝓝 (Spin.ev (nphi l mu) J f)) := by
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence (fun φ => B φ * Real.exp (pair J φ))
    (fun n => ((mg n).mul (PhiFour.measurable_pair J).exp).aestronglyMeasurable) (Spin.ev_int (nphi_law hl) J hB) (fun n => ae_of_all _ fun φ => ?_)
    (ae_of_all _ fun φ => (L φ).mul_const _)) _
  change ‖g n φ * Real.exp (pair J φ)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (h n φ) (Real.exp_pos _).le

lemma tm_lin (c : V → ℝ) : Tm nsq fun φ : V → ℝ => ∑ x, c x * φ x := Tm.sum PhiFour.nsq_nonneg _ fun x => (Tm.const _).mul (Spin.tm_coord x)

lemma tm_expl (c : V → ℝ) : Tm nsq fun φ : V → ℝ => Real.exp (∑ x, |c x| * |φ x|) := by
  refine ⟨by fun_prop, Real.exp (∑ x, |c x| ^ 2), 1, (Real.exp_pos _).le, zero_le_one, fun φ => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  unfold PhiFour.nsq
  rw [one_mul, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [← sq_abs (φ x)]; nlinarith [sq_nonneg (|c x| - |φ x|), sq_nonneg (|c x| + |φ x|)]

lemma ev_exp_pos (hl : 0 < l) (J : Matrix V V ℝ) (c : V → ℝ) : 0 < Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, c x * φ x) := by
  have L := nphi_law (mu := mu) hl
  refine div_pos ?_ (Spin.Z_pos L J)
  have t : Tm nsq fun φ : V → ℝ => Real.exp (∑ x, c x * φ x) := by
    obtain ⟨m, C, k, C0, k0, h⟩ := tm_expl c
    refine ⟨by fun_prop, C, k, C0, k0, fun φ => le_trans ?_ (h φ)⟩
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (sum_le_sum fun x _ => by rw [← abs_mul]; exact le_abs_self _)
  have i := Spin.ev_int L J t
  have := L.fin
  have : NeZero (nphi l mu) := ⟨L.ne⟩
  have : NeZero (Spin.free V (nphi l mu)) := ⟨fun h => by have := Spin.Z_pos (ι := V) L J; rw [h, integral_zero_measure] at this; exact lt_irrefl _ this⟩
  simp only [← Real.exp_add] at i ⊢
  exact integral_exp_pos i

/-- **Newman's inequalities** for finite `φ⁴` systems and nonnegative weights. -/
theorem phi_newman (hl : 0 < l) {J : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ J x y) (hs : ∀ x y, J x y = J y x) {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) :
    Spin.ev (nphi l mu) J (fun φ => (∑ x, c x * φ x) ^ 2) / 2
        - (3 * Spin.ev (nphi l mu) J (fun φ => (∑ x, c x * φ x) ^ 2) ^ 2 - Spin.ev (nphi l mu) J fun φ => (∑ x, c x * φ x) ^ 4) / 24
      ≤ Real.log (Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, c x * φ x))
    ∧ Real.log (Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, c x * φ x)) ≤ Spin.ev (nphi l mu) J (fun φ => (∑ x, c x * φ x) ^ 2) / 2 := by
  set cn : ℕ → V → ℝ := fun n x => c x + 1 / ((n : ℝ) + 1) with hcn
  have e0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have N : ∀ n, Spin.ev (nphi l mu) J (fun φ => (∑ x, cn n x * φ x) ^ 2) / 2
        - (3 * Spin.ev (nphi l mu) J (fun φ => (∑ x, cn n x * φ x) ^ 2) ^ 2 - Spin.ev (nphi l mu) J fun φ => (∑ x, cn n x * φ x) ^ 4) / 24
      ≤ Real.log (Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, cn n x * φ x))
    ∧ Real.log (Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, cn n x * φ x)) ≤ Spin.ev (nphi l mu) J (fun φ => (∑ x, cn n x * φ x) ^ 2) / 2 := fun n => by
    have k := (LeeYang.newman (lam := fun _ : V => 4 * l) (b := fun _ => mu) (fun _ => by positivity) (J := J) h0
      (Matrix.IsSymm.ext fun i j => hs j i) (c := cn n) (fun x => by have := hc x; have := (e0 n).1; simp only [hcn]; linarith) rfl rfl rfl).2 1
    simp only [one_pow, mul_one, one_mul] at k
    rw [ev_avg hl, ev_avg hl, ev_avg hl]
    exact ⟨k.1, k.2.2⟩
  have lb : ∀ n (φ : V → ℝ), |∑ x, cn n x * φ x| ≤ ∑ x, |c x + 1| * |φ x| := fun n φ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := hc x; have := e0 n
    simp only [hcn]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  have Lc : ∀ φ : V → ℝ, Tendsto (fun n => ∑ x, cn n x * φ x) atTop (𝓝 (∑ x, c x * φ x)) := fun φ => by
    refine tendsto_finsetSum _ fun x _ => Tendsto.mul_const _ ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (c x)
    rwa [add_zero] at this
  have E := tm_expl (V := V) fun x => c x + 1
  have pw : ∀ k : ℕ, Tendsto (fun n => Spin.ev (nphi l mu) J fun φ => (∑ x, cn n x * φ x) ^ k) atTop (𝓝 (Spin.ev (nphi l mu) J fun φ => (∑ x, c x * φ x) ^ k)) := fun k => by
    refine ev_cont hl J (E.pow k) (fun n => by fun_prop) (fun n φ => ?_) fun φ => (Lc φ).pow k
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((lb n φ).trans ?_) k
    linarith [Real.add_one_le_exp (∑ x, |c x + 1| * |φ x|)]
  have le : Tendsto (fun n => Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, cn n x * φ x)) atTop (𝓝 (Spin.ev (nphi l mu) J fun φ => Real.exp (∑ x, c x * φ x))) := by
    refine ev_cont hl J E (fun n => by fun_prop) (fun n φ => ?_) fun φ => (Real.continuous_exp.tendsto _).comp (Lc φ)
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (lb n φ))
  have ll := le.log (ev_exp_pos hl J c).ne'
  exact ⟨le_of_tendsto_of_tendsto' (((pw 2).div_const 2).sub ((((pw 2).pow 2).const_mul 3).sub (pw 4) |>.div_const 24)) ll fun n => (N n).1,
    le_of_tendsto_of_tendsto' ll ((pw 2).div_const 2) fun n => (N n).2⟩

/-! ### The bound on the moments -/

/-- Half of the coordinate at `x`. -/
noncomputable def half (x : V) (i : V) : ℝ := if i = x then 1 / 2 else 1

lemma scale_int (x : V) (f : (V → ℝ) → ℝ) : ∫ φ : V → ℝ, f (fun i => half x i * φ i) = 2 * ∫ φ, f φ := by
  have hd : ∏ i, half x i = 1 / 2 := by
    rw [prod_eq_single x (fun i _ h => by simp [half, h]) fun h => absurd (mem_univ x) h]; simp [half]
  have D : (Matrix.diagonal (half x)).det = 1 / 2 := by rw [Matrix.det_diagonal, hd]
  have v := Real.smul_map_diagonal_volume_pi (D := half x) (by rw [D]; norm_num)
  have me : MeasurableEmbedding (fun φ : V → ℝ => fun i => half x i * φ i) := by
    have p : ∀ i, half x i ≠ 0 := fun i => by unfold half; split_ifs <;> norm_num
    exact (MeasurableEquiv.piCongrRight fun i => MeasurableEquiv.mulLeft₀ (half x i) (p i)).measurableEmbedding
  have e : ⇑(Matrix.diagonal (half x)).mulVecLin = fun φ : V → ℝ => fun i => half x i * φ i := by
    ext φ i; simp [Matrix.mulVec_diagonal]
  rw [e, D] at v
  conv_rhs => rw [← v]
  rw [integral_smul_measure, me.integral_map, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  change ∫ φ : V → ℝ, f (fun i => half x i * φ i) = 2 * (1 / 2 * ∫ φ : V → ℝ, f (fun i => half x i * φ i))
  ring

/-- The change of the exponent. -/
noncomputable def Dl (l mu : ℝ) (J : Matrix V V ℝ) (x : V) (φ : V → ℝ) : ℝ := 15 / 16 * l * φ x ^ 4 + 3 / 8 * mu * φ x ^ 2 - 1 / 2 * ∑ y, J x y * (φ x * φ y) + 1 / 8 * J x x * φ x ^ 2

lemma weight_half {J : Matrix V V ℝ} (hs : ∀ x y, J x y = J y x) (x : V) (φ : V → ℝ) :
    weight (fun _ => 4 * l) (fun _ => mu) J (fun i => half x i * φ i) = weight (fun _ => 4 * l) (fun _ => mu) J φ * Real.exp (Dl l mu J x φ) := by
  unfold PhiFour.weight
  rw [← Real.exp_add]
  congr 1
  set δ : V → ℝ := fun i => if i = x then 1 else 0 with hδ
  have hf : ∀ i, half x i = 1 - 1 / 2 * δ i := fun i => by simp only [half, hδ]; split_ifs <;> norm_num
  have s1 : site (fun _ => 4 * l) (fun _ => mu) (fun i => half x i * φ i) = site (fun _ => 4 * l) (fun _ => mu) φ - (15 / 16 * l * φ x ^ 4 + 3 / 8 * mu * φ x ^ 2) := by
    unfold PhiFour.site
    have : ∀ i, 4 * l / 4 * (half x i * φ i) ^ 4 + mu / 2 * (half x i * φ i) ^ 2
        = (4 * l / 4 * φ i ^ 4 + mu / 2 * φ i ^ 2) - if i = x then (15 / 16 * l * φ i ^ 4 + 3 / 8 * mu * φ i ^ 2) else 0 := fun i => by
      unfold half; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have s2 : pair J (fun i => half x i * φ i) = pair J φ - 1 / 2 * ∑ y, J x y * (φ x * φ y) + 1 / 8 * J x x * φ x ^ 2 := by
    unfold PhiFour.pair
    have : ∀ i j, J i j * (half x i * φ i) * (half x j * φ j) = J i j * φ i * φ j - (1 / 2 * if i = x then J i j * φ i * φ j else 0)
        - (1 / 2 * if j = x then J i j * φ i * φ j else 0) + (if i = x then (if j = x then 1 / 4 * J x x * φ x ^ 2 else 0) else 0) := fun i j => by
      unfold half
      by_cases a : i = x <;> by_cases b : j = x
      · subst a; subst b; simp only [ite_true]; ring
      · simp [a, b]; ring
      · simp [a, b]; ring
      · simp [a, b]
    have c1 : ∑ i, ∑ j, (1 / 2 * if i = x then J i j * φ i * φ j else 0) = 1 / 2 * ∑ y, J x y * (φ x * φ y) := by
      simp only [← mul_sum]
      congr 1
      rw [sum_eq_single x (fun i _ h => by simp [h]) fun h => absurd (mem_univ x) h]
      simp only [ite_true]; exact sum_congr rfl fun _ _ => by ring
    have c2 : ∑ i, ∑ j, (1 / 2 * if j = x then J i j * φ i * φ j else 0) = 1 / 2 * ∑ y, J x y * (φ x * φ y) := by
      simp only [← mul_sum, sum_ite_eq', mem_univ, ite_true]
      congr 1
      exact sum_congr rfl fun i _ => by rw [hs i x]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, c1, c2, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true, sum_const_zero]; ring
  rw [s1, s2]; unfold Dl; ring

lemma tm_Dl (J : Matrix V V ℝ) (x : V) : Tm nsq (Dl l mu J x) := by
  have a : Tm nsq fun φ : V → ℝ => φ x := Spin.tm_coord x
  have N := PhiFour.nsq_nonneg (ι := V)
  have b := Tm.add N (((Tm.const (15 / 16 * l)).mul (a.pow 4))) (((Tm.const (3 / 8 * mu)).mul (a.pow 2)))
  have c := (Tm.const (N := nsq (ι := V)) (-(1 / 2))).mul (Tm.sum N univ fun y => (Tm.const (J x y)).mul (a.mul (Spin.tm_coord y)))
  have := Tm.add N (Tm.add N b c) ((Tm.const (1 / 8 * J x x)).mul (a.pow 2))
  refine (congrArg (Tm (nsq (ι := V))) (funext fun φ => ?_)).mp this
  unfold Dl; ring

/-- **The scaling inequality.** -/
theorem scale_ineq (hl : 0 < l) {J : Matrix V V ℝ} (hs : ∀ x y, J x y = J y x) (x : V) : Spin.ev (nphi l mu) J (Dl l mu J x) ≤ 1 := by
  have L := nphi_law (mu := mu) hl
  have p := pow_pos (nrmz_pos (mu := mu) hl) (Fintype.card V)
  set w : (V → ℝ) → ℝ := weight (fun _ => 4 * l) (fun _ => mu) J with hw
  have w0 : ∀ φ, 0 < w φ := fun φ => Real.exp_pos _
  -- integrability with respect to Lebesgue measure
  have conv : ∀ f : (V → ℝ) → ℝ, Tm nsq f → Integrable fun φ => f φ * w φ := fun f hf => by
    have i := Spin.ev_int L J hf
    have m : Measurable fun s : ℝ => ENNReal.ofReal (dens l mu s / nrmz l mu) := by unfold dens; fun_prop
    unfold Spin.free at i
    rw [free_dens hl, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun φ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)] at i
    refine (i.const_mul (nrmz l mu ^ Fintype.card V)).congr (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [ENNReal.toReal_prod]
    have e : ∀ x, (ENNReal.ofReal (dens l mu (φ x) / nrmz l mu)).toReal = dens l mu (φ x) / nrmz l mu := fun x =>
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (nrmz_pos hl).le)
    simp only [e]
    rw [prod_div_distrib, prod_const, card_univ, smul_eq_mul, hw, weight_eq]
    field_simp
  have i1 : Integrable w := by simpa using conv _ (Tm.const 1)
  have iD := conv _ (tm_Dl (l := l) (mu := mu) J x)
  have Z0 : 0 < ∫ φ, w φ := by
    have z := Spin.Z_pos (ι := V) L J
    unfold Spin.free at z
    rw [free_int hl] at z
    have : ∫ φ : V → ℝ, Real.exp (pair J φ) * ∏ x, dens l mu (φ x) = ∫ φ, w φ := integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [hw, weight_eq]; ring)
    rw [this] at z
    exact (div_pos_iff_of_pos_right p).1 z
  have S := scale_int x w
  have iS : Integrable fun φ : V → ℝ => w fun i => half x i * φ i := by
    refine not_not.1 fun h => ?_
    rw [integral_undef h] at S; linarith
  have key : ∫ φ, (w φ + Dl l mu J x φ * w φ) ≤ ∫ φ : V → ℝ, w fun i => half x i * φ i := by
    refine integral_mono (i1.add iD) iS fun φ => ?_
    dsimp only
    rw [hw, weight_half hs, ← hw]
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Dl l mu J x φ)) (w0 φ).le
    linarith
  rw [integral_add i1 iD, S] at key
  rw [ev_avg hl]
  unfold PhiFour.avg
  rw [div_le_one Z0]
  linarith

/-! ### The two models on the sphere -/

/-- The bound on the sum of the couplings of one site. -/
noncomputable def BB (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) : ℝ := 81 * (J * (1 + t.1 * a ^ 2 / 2)) + 4 * (t.2 * J * a ^ 2)

/-- The bound on the two-point function. -/
noncomputable def MB (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) : ℝ := (1 + |mu| + BB J t a) * (16 / (15 * l)) + 1

variable {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ}

lemma BB_nonneg (ht : 0 ≤ t) : 0 ≤ BB J t a := by
  have h1 : 0 ≤ t.1 := ht.1
  have h2 : 0 ≤ t.2 := ht.2
  unfold BB; positivity

lemma MB_pos (hl : 0 < l) (ht : 0 ≤ t) : 1 ≤ MB l mu J t a := by
  have := BB_nonneg (J := J) (a := a) ht
  unfold MB; linarith [show 0 ≤ (1 + |mu| + BB J t a) * (16 / (15 * l)) by positivity]

lemma bond_le' {t : ℝ} (ht : 0 ≤ t) (x y : Z4) : bond J t a x y ≤ J * (1 + t * a ^ 2 / 2) := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have q := Spin.Om_pos a y
  have r : Spin.Om a x * Spin.Om a y ≤ 4 := (mul_le_mul (Om_two a x) (Om_two a y) q.le (by norm_num)).trans_eq (by norm_num)
  have s0 : 0 ≤ t * a ^ 2 / 8 := by positivity
  have k : t * a ^ 2 / 8 * (Spin.Om a x * Spin.Om a y) ≤ t * a ^ 2 / 2 := (mul_le_mul_of_nonneg_left r s0).trans_eq (by ring)
  have P : 0 ≤ (J : ℝ) * (1 + t * a ^ 2 / 2) := by positivity
  unfold bond Spin.cpl
  split_ifs
  · linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + t * a ^ 2 / 8 * (Spin.Om a x * Spin.Om a y) ≤ 1 + t * a ^ 2 / 2) J0]
  · linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + t * a ^ 2 / 8 * (Spin.Om a x * Spin.Om a y) ≤ 1 + t * a ^ 2 / 2) J0]
  · linarith
  · linarith

lemma bond_sum {t : ℝ} (ht : 0 ≤ t) (V : Finset Z4) (x : V) : ∑ y : V, bond J t a x y ≤ 81 * (J * (1 + t * a ^ 2 / 2)) := by
  classical
  have P : 0 ≤ (J : ℝ) * (1 + t * a ^ 2 / 2) := by have : (0 : ℝ) ≤ J := J.2; positivity
  rw [sum_coe_sort V fun y => bond J t a x y]
  set I := (zb 1).image fun v => (x : Z4) + v
  have sub : V.filter (fun y => nn (x : Z4) y) ⊆ I := fun y hy => by
    obtain ⟨j, e, rfl⟩ := (mem_filter.1 hy).2
    refine mem_image.2 ⟨_, mem_zb.2 (nrm_le.2 fun i => ?_), add_sub_cancel (x : Z4) _⟩
    rw [Pi.sub_apply]
    by_cases k : i = j
    · subst k; rw [Function.update_self]; cases e <;> simp
    · rw [Function.update_of_ne k]; simp
  rw [← sum_filter_of_ne (p := fun y => nn (x : Z4) y) fun y _ h => by by_contra k; exact h (bond_far k)]
  refine (sum_le_card_nsmul _ _ (J * (1 + t * a ^ 2 / 2)) fun y _ => bond_le' ht _ _).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ P
  have := (card_le_card sub).trans ((card_image_le (s := zb 1) (f := fun v => (x : Z4) + v)).trans_eq (zb_card 1))
  exact_mod_cast this

lemma cp_sum (ht : 0 ≤ t) (V : Finset Z4) (x : V) : ∑ y : V, cp J t a x y ≤ BB J t a := by
  have e : ∀ y : V, cp J t a x y = bond J t.1 a x y + if x = y then t.2 * J * a ^ 2 * (Spin.Om a (x : Z4) * Spin.Om a (x : Z4)) else 0 := fun y => by
    by_cases h : x = y
    · subst h; rw [ite_eq_left rfl, cp_diag, bond_diag, zero_add]
    · rw [ite_eq_right h, cp_off (Subtype.coe_injective.ne h), add_zero]
  have h2 : 0 ≤ t.2 := ht.2
  have q := Spin.Om_pos a (x : Z4)
  have r : Spin.Om a (x : Z4) * Spin.Om a (x : Z4) ≤ 4 := (mul_le_mul (Om_two a x) (Om_two a x) q.le (by norm_num)).trans_eq (by norm_num)
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have k := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ t.2 * J * a ^ 2)
  have := bond_sum (J := J) (a := a) ht.1 V x
  unfold BB; linarith

/-- `⟨φ_x²⟩ ≤ MB`, uniformly in the volume. -/
lemma diag_bound (hl : 0 < l) (ht : 0 ≤ t) (V : Finset Z4) (x : V) : G (nphi l mu) (fun x y : V => cp J t a x y) x x ≤ MB l mu J t a := by
  have L := nphi_law (mu := mu) hl
  set K : Matrix V V ℝ := fun x y => cp J t a x y with hK
  have K0 : ∀ x y, 0 ≤ K x y := fun _ _ => cp_nonneg ht _ _
  have N := PhiFour.nsq_nonneg (ι := V)
  -- the largest value
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun x => G (nphi l mu) K x x) ⟨x, mem_univ x⟩
  refine (hm x (mem_univ x)).trans ?_
  set M := G (nphi l mu) K m m with hM
  have ev_mono : ∀ {f g : (V → ℝ) → ℝ}, Tm nsq f → Tm nsq g → (∀ φ, f φ ≤ g φ) → Spin.ev (nphi l mu) K f ≤ Spin.ev (nphi l mu) K g := fun hf hg h => by
    refine div_le_div_of_nonneg_right (integral_mono (Spin.ev_int L K hf) (Spin.ev_int L K hg) fun φ => mul_le_mul_of_nonneg_right (h φ) (Real.exp_pos _).le) (Spin.Z_pos L K).le
  have ev_add : ∀ {f g : (V → ℝ) → ℝ}, Tm nsq f → Tm nsq g → Spin.ev (nphi l mu) K (fun φ => f φ + g φ) = Spin.ev (nphi l mu) K f + Spin.ev (nphi l mu) K g := fun hf hg => by
    unfold Spin.ev
    simp only [add_mul]
    rw [integral_add (Spin.ev_int L K hf) (Spin.ev_int L K hg), add_div]
  have ev_one : Spin.ev (nphi l mu) K (fun _ => 1) = 1 := by
    unfold Spin.ev; simp only [one_mul]; exact div_self (Spin.Z_pos L K).ne'
  have co := fun x : V => Spin.tm_coord (ι := V) x
  have M0 : 0 ≤ M := Spin.G_nonneg L K0 _ _
  have off : ∀ y, G (nphi l mu) K m y ≤ M := fun y => by
    have h := ev_mono ((co m).mul (co y)) (Tm.add N ((Tm.const (1 / 2)).mul ((co m).mul (co m))) ((Tm.const (1 / 2)).mul ((co y).mul (co y)))) fun φ => by
      nlinarith [sq_nonneg (φ m - φ y)]
    rw [ev_add ((Tm.const (1 / 2)).mul ((co m).mul (co m))) ((Tm.const (1 / 2)).mul ((co y).mul (co y))), Spin.ev_mul, Spin.ev_mul] at h
    have h2 : Spin.ev (nphi l mu) K (fun φ => φ y * φ y) ≤ M := hm y (mem_univ y)
    have h3 : Spin.ev (nphi l mu) K (fun φ => φ m * φ m) = M := rfl
    have h4 : G (nphi l mu) K m y = Spin.ev (nphi l mu) K (fun φ => φ m * φ y) := rfl
    rw [h4]; linarith
  -- the fourth moment
  set F := Spin.ev (nphi l mu) K fun φ => φ m ^ 4 with hF
  have four : 2 * M * M - M ^ 2 ≤ F := by
    have t1 : Tm (nsq (ι := V)) fun φ => 2 * M * (φ m * φ m) := (Tm.const (2 * M)).mul ((co m).mul (co m))
    have h := ev_mono t1 (Tm.add N ((co m).pow 4) (Tm.const (M ^ 2))) fun φ => by nlinarith [sq_nonneg (φ m ^ 2 - M)]
    have c : Spin.ev (nphi l mu) K (fun _ => M ^ 2) = M ^ 2 := by
      have := Spin.ev_mul (ρ := nphi l mu) K (M ^ 2) fun _ => 1
      rw [ev_one] at this; simpa using this
    rw [Spin.ev_mul, ev_add ((co m).pow 4) (Tm.const (M ^ 2)), c] at h
    have h3 : Spin.ev (nphi l mu) K (fun φ => φ m * φ m) = M := rfl
    rw [h3] at h; linarith
  -- the scaling inequality
  have S := scale_ineq (mu := mu) hl (J := K) (fun x y => cp_symm _ _) m
  have E : Spin.ev (nphi l mu) K (Dl l mu K m) = 15 / 16 * l * F + 3 / 8 * mu * M - 1 / 2 * ∑ y, K m y * G (nphi l mu) K m y + 1 / 8 * K m m * M := by
    have ts : Tm (nsq (ι := V)) fun φ => ∑ y, K m y * (φ m * φ y) := Tm.sum N _ fun y => (Tm.const _).mul ((co m).mul (co y))
    have tm := (co m).mul (co m)
    have e : Dl l mu K m = fun φ => ((15 / 16 * l * φ m ^ 4 + 3 / 8 * mu * (φ m * φ m)) + -(1 / 2) * ∑ y, K m y * (φ m * φ y)) + 1 / 8 * K m m * (φ m * φ m) := by
      ext φ; unfold Dl; ring
    rw [e, ev_add (Tm.add N (Tm.add N ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm)) ((Tm.const _).mul ts)) ((Tm.const _).mul tm),
      ev_add (Tm.add N ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm)) ((Tm.const _).mul ts),
      ev_add ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm), Spin.ev_mul, Spin.ev_mul, Spin.ev_mul, Spin.ev_mul,
      Spin.ev_sum L K _ fun y => (Tm.const _).mul ((co m).mul (co y))]
    simp only [Spin.ev_mul]
    change 15 / 16 * l * F + 3 / 8 * mu * M + -(1 / 2) * ∑ y, K m y * G (nphi l mu) K m y + 1 / 8 * K m m * M = _
    ring
  rw [E] at S
  have sm : ∑ y, K m y * G (nphi l mu) K m y ≤ BB J t a * M := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (off y) (K0 m y)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (cp_sum ht V m) M0
  have mm : -(mu * M) ≤ |mu| * M := by have := mul_le_mul_of_nonneg_right (neg_le_abs mu) M0; linarith
  have B0 : 0 ≤ BB J t a := BB_nonneg ht
  have D0 : 0 ≤ 1 / 8 * K m m * M := by have := K0 m m; positivity
  set B := BB J t a with hB
  rcases le_total M 1 with k | k
  · exact k.trans (MB_pos hl ht)
  · have q : 15 / 16 * l * M ^ 2 ≤ (1 + |mu| + B) * M := by
      have := mul_le_mul_of_nonneg_left (show M ^ 2 ≤ F by linarith) (by positivity : 0 ≤ 15 / 16 * l)
      have := mul_nonneg (abs_nonneg mu) M0
      have := mul_nonneg B0 M0
      linarith
    have q2 : 15 / 16 * l * M ≤ 1 + |mu| + B := le_of_mul_le_mul_right (by linarith) (by linarith : 0 < M)
    have q3 : M ≤ (1 + |mu| + B) * (16 / (15 * l)) := by
      have := mul_le_mul_of_nonneg_right q2 (by positivity : 0 ≤ 16 / (15 * l))
      calc M = 15 / 16 * l * M * (16 / (15 * l)) := by field_simp
        _ ≤ _ := this
    have e : MB l mu J t a = (1 + |mu| + B) * (16 / (15 * l)) + 1 := rfl
    rw [e]; linarith

/-- **The two-point function is bounded, uniformly in the volume.** -/
theorem gV_bound (hl : 0 < l) (ht : 0 ≤ t) (V : Finset Z4) (x y : Z4) : ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x y) ≤ ENNReal.ofReal (MB l mu J t a) := by
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gV
  split_ifs with h
  · have L := nphi_law (mu := mu) hl
    set K : Matrix V V ℝ := fun x y => cp J t a x y
    have co := fun x : V => Spin.tm_coord (ι := V) x
    have b1 := diag_bound (mu := mu) (J := J) (a := a) hl ht V ⟨x, h.1⟩
    have b2 := diag_bound (mu := mu) (J := J) (a := a) hl ht V ⟨y, h.2⟩
    have N := PhiFour.nsq_nonneg (ι := V)
    set x' : V := ⟨x, h.1⟩
    set y' : V := ⟨y, h.2⟩
    have t1 := Tm.add N ((Tm.const (1 / 2)).mul ((co x').mul (co x'))) ((Tm.const (1 / 2)).mul ((co y').mul (co y')))
    have h : Spin.ev (nphi l mu) K (fun φ => φ x' * φ y') ≤ Spin.ev (nphi l mu) K fun φ => 1 / 2 * (φ x' * φ x') + 1 / 2 * (φ y' * φ y') :=
      div_le_div_of_nonneg_right (integral_mono (Spin.ev_int L K ((co x').mul (co y'))) (Spin.ev_int L K t1) fun φ =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (φ x' - φ y')]) (Real.exp_pos _).le) (Spin.Z_pos L K).le
    have e : Spin.ev (nphi l mu) K (fun φ => 1 / 2 * (φ x' * φ x') + 1 / 2 * (φ y' * φ y')) = 1 / 2 * G (nphi l mu) K x' x' + 1 / 2 * G (nphi l mu) K y' y' := by
      unfold G
      rw [← Spin.ev_mul, ← Spin.ev_mul]
      unfold Spin.ev
      simp only [add_mul]
      rw [integral_add (Spin.ev_int L K ((Tm.const (1 / 2)).mul ((co x').mul (co x')))) (Spin.ev_int L K ((Tm.const (1 / 2)).mul ((co y').mul (co y')))), add_div]
    rw [e] at h
    change Spin.ev (nphi l mu) K (fun φ => φ x' * φ y') ≤ _
    linarith
  · linarith [MB_pos (mu := mu) (J := J) (a := a) hl ht]

lemma g4V_bound (hl : 0 < l) (ht : 0 ≤ t) (V : Finset Z4) (x y z w : Z4) :
    ENNReal.ofReal (g4V (nphi l mu) (cp J t a) V x y z w) ≤ 3 * ENNReal.ofReal (MB l mu J t a) ^ 2 := by
  by_cases h : (x ∈ V ∧ y ∈ V) ∧ z ∈ V ∧ w ∈ V
  · refine (lebowitz hl ht V ⟨x, h.1.1⟩ ⟨y, h.1.2⟩ ⟨z, h.2.1⟩ ⟨w, h.2.2⟩).trans ?_
    have b := gV_bound (mu := mu) (J := J) (a := a) hl ht V
    rw [show (3 : ℝ≥0∞) * ENNReal.ofReal (MB l mu J t a) ^ 2 = ENNReal.ofReal (MB l mu J t a) * ENNReal.ofReal (MB l mu J t a)
      + ENNReal.ofReal (MB l mu J t a) * ENNReal.ofReal (MB l mu J t a) + ENNReal.ofReal (MB l mu J t a) * ENNReal.ofReal (MB l mu J t a) by ring]
    exact add_le_add (add_le_add (mul_le_mul' (b _ _) (b _ _)) (mul_le_mul' (b _ _) (b _ _))) (mul_le_mul' (b _ _) (b _ _))
  · unfold g4V; rw [dite_eq_right h]; simp

end DSTriviality.GS
