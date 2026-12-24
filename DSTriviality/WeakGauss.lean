module

public import DSTriviality.SphereTree
public import DSTriviality.LeeYangPhi
public import DSTriviality.GaussLimit
public import DSTriviality.QuarticFluct

/-!
# Gaussian limits for a sequence of finite `φ⁴` models

No comparison with a flat model: the input is a bound on the variances and `3⟨X²⟩² - ⟨X⁴⟩ → 0` for nonnegative weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace DSTriviality.Weak4

open DSTriviality.PhiFour DSTriviality.GaussLimit

set_option linter.unusedSectionVars false

section one
variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hs : J.IsSymm)

/-- `∑ c_i φ_i`. -/
def ls (c φ : ι → ℝ) : ℝ := ∑ i, c i * φ i

lemma ls_comb (w v : ι → ℝ) (p q : ℝ) (φ : ι → ℝ) : ls (fun i => p * w i + q * v i) φ = p * ls w φ + q * ls v φ := by
  unfold ls; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma ls_neg (c φ : ι → ℝ) : ls c (-φ) = -ls c φ := by simp [ls]

lemma ls_tame (c : ι → ℝ) : Tame (ls c) := tame_lin (lam := fun _ => 1) (fun _ => one_pos) c

lemma npow_tame {p : (ι → ℝ) → ℝ} (hp : Tame p) (n : ℕ) : Tame fun φ => p φ ^ n := by
  induction n with
  | zero => simpa using Tame.const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

lemma exp_tame (c : ι → ℝ) : Tame fun φ => Real.exp (ls c φ) := by
  have := (ls_tame c).1
  refine ⟨by fun_prop, Real.exp (∑ i, c i ^ 2), 1, (Real.exp_pos _).le, fun φ => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  unfold ls nsq
  rw [one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (c i - φ i), sq_nonneg (c i), sq_nonneg (φ i)]

include hl in
lemma avg_lim {q : ℕ → (ι → ℝ) → ℝ} {p B : (ι → ℝ) → ℝ} (tB : Tame B) (mq : ∀ n, Measurable (q n)) (h : ∀ n φ, |q n φ| ≤ B φ)
    (l : ∀ φ, Tendsto (fun n => q n φ) atTop (𝓝 (p φ))) : Tendsto (fun n => avg lam b J (q n)) atTop (𝓝 (avg lam b J p)) := by
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence (fun φ => B φ * weight lam b J φ) (fun n => ((mq n).mul (measurable_weight _ _ _)).aestronglyMeasurable)
    (tame_int hl J tB) (fun n => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => (l φ).mul_const _)) _
  have w0 : 0 < weight lam b J φ := Real.exp_pos _
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w0]
  exact mul_le_mul_of_nonneg_right (h n φ) w0.le

include hl hJ hs in
/-- Newman's inequalities with weights that may vanish. -/
lemma newman0 {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    avg lam b J (fun φ => ls c φ ^ 2) / 2 - (3 * avg lam b J (fun φ => ls c φ ^ 2) ^ 2 - avg lam b J (fun φ => ls c φ ^ 4)) / 24
      ≤ Real.log (avg lam b J fun φ => Real.exp (ls c φ))
    ∧ Real.log (avg lam b J fun φ => Real.exp (ls c φ)) ≤ avg lam b J (fun φ => ls c φ ^ 2) / 2 := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => by positivity
  have e1 : ∀ n, e n ≤ 1 := fun n => by rw [he]; exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have el : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set S := ls c with hS
  set T : (ι → ℝ) → ℝ := ls fun _ => 1 with hT
  have eS : ∀ n φ, ls (fun i => c i + e n) φ = S φ + e n * T φ := fun n φ => by
    have := ls_comb c (fun _ => 1) 1 (e n) φ
    simpa only [one_mul, mul_one] using this
  have mS : Measurable S := (ls_tame c).1
  have mT : Measurable T := (ls_tame fun _ => 1).1
  have lp : ∀ φ, Tendsto (fun n => S φ + e n * T φ) atTop (𝓝 (S φ)) := fun φ => by
    have := (el.mul_const (T φ)).const_add (S φ); simpa using this
  have ab : ∀ n φ, |S φ + e n * T φ| ≤ |S φ| + |T φ| := fun n φ => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (e0 n)]
    linarith [mul_le_of_le_one_left (abs_nonneg (T φ)) (e1 n)]
  have tST := (ls_tame c).abs.add (ls_tame (ι := ι) fun _ => 1).abs
  have pw : ∀ k : ℕ, Tendsto (fun n => avg lam b J fun φ => ls (fun i => c i + e n) φ ^ k) atTop (𝓝 (avg lam b J fun φ => S φ ^ k)) := fun k => by
    simp only [eS]
    refine avg_lim hl (npow_tame tST k) (fun n => by fun_prop) (fun n φ => ?_) fun φ => (lp φ).pow k
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ab n φ) k
  have ex : Tendsto (fun n => avg lam b J fun φ => Real.exp (ls (fun i => c i + e n) φ)) atTop (𝓝 (avg lam b J fun φ => Real.exp (S φ))) := by
    simp only [eS]
    refine avg_lim hl ((exp_tame c).mul ((exp_tame (ι := ι) fun _ => 1).add (.const 1))) (fun n => by fun_prop) (fun n φ => ?_) fun φ => (Real.continuous_exp.tendsto _).comp (lp φ)
    rw [abs_of_pos (Real.exp_pos _), Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    change _ ≤ Real.exp (T φ) + 1
    rcases le_total 0 (T φ) with h | h
    · have := Real.exp_le_exp.2 (mul_le_of_le_one_left h (e1 n)); linarith
    · have := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (e0 n).le h); linarith [Real.exp_pos (T φ)]
  have pos : 0 < avg lam b J fun φ => Real.exp (S φ) := div_pos (integral_pos_iff_support_of_nonneg (fun φ => by unfold weight; positivity) (tame_int hl J (exp_tame c)) |>.2 (by
    have : Function.support (fun φ => Real.exp (S φ) * weight lam b J φ) = Set.univ := Set.eq_univ_of_forall fun φ => (by unfold weight; positivity : Real.exp (S φ) * weight lam b J φ ≠ 0)
    rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne _))) (part_pos hl J)
  have lg := (Real.continuousAt_log pos.ne').tendsto.comp ex
  have N := fun n => (LeeYang.newman hl hJ hs (b := b) (c := fun i => c i + e n) (fun i => add_pos_of_nonneg_of_pos (hc i) (e0 n)) rfl rfl rfl).2 1
  simp only [one_pow, mul_one, one_mul] at N
  exact ⟨le_of_tendsto_of_tendsto' (((pw 2).div_const 2).sub (((((pw 2).pow 2).const_mul 3).sub (pw 4)).div_const 24)) lg fun n => (N n).1,
    le_of_tendsto_of_tendsto' lg ((pw 2).div_const 2) fun n => (N n).2.2⟩

lemma wpos (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (φ : ι → ℝ) : 0 < weight lam b J φ := Real.exp_pos _

/-- The law of the finite model. -/
noncomputable def gib (lam b : ι → ℝ) (J : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun φ => ENNReal.ofReal ((∫ φ, weight lam b J φ)⁻¹ * weight lam b J φ)

include hl in
lemma gib_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → ℝ) → E) :
    ∫ φ, f φ ∂(gib lam b J) = (∫ φ, weight lam b J φ)⁻¹ • ∫ φ, weight lam b J φ • f φ := by
  have Z := part_pos (b := b) hl J
  unfold gib
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_pos.2 Z).le (wpos _ _ _ _).le), mul_smul]

include hl in
lemma gib_avg (f : (ι → ℝ) → ℝ) : ∫ φ, f φ ∂(gib lam b J) = avg lam b J f := by
  rw [gib_int hl, smul_eq_mul]; unfold avg
  rw [div_eq_inv_mul]; congr 1
  exact integral_congr_ae (ae_of_all _ fun φ => by simp only [smul_eq_mul]; ring)

include hl in
lemma gib_tame {f : (ι → ℝ) → ℝ} (hf : Tame f) : Integrable f (gib lam b J) := by
  unfold gib
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((tame_int (b := b) hl J hf).const_mul (∫ φ, weight lam b J φ)⁻¹).congr (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_pos.2 (part_pos hl J)).le (wpos _ _ _ _).le), smul_eq_mul]; ring

include hl in
lemma gib_prob : IsProbabilityMeasure (gib lam b J) := by
  constructor
  have Z := part_pos (b := b) hl J
  unfold gib
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((weight_int hl J).const_mul _)
    (ae_of_all _ fun φ => mul_nonneg (inv_pos.2 Z).le (Real.exp_pos _).le), integral_const_mul, inv_mul_cancel₀ Z.ne', ENNReal.ofReal_one]

lemma weight_neg (φ : ι → ℝ) : weight lam b J (-φ) = weight lam b J φ := by unfold weight site pair; simp [Even.neg_pow, show Even 4 by decide]

lemma gib_neg : (gib lam b J).map Neg.neg = gib lam b J := by
  ext A hA
  have hA' : MeasurableSet (Neg.neg ⁻¹' A : Set (ι → ℝ)) := measurable_neg hA
  rw [Measure.map_apply measurable_neg hA]
  unfold gib
  rw [withDensity_apply _ hA', withDensity_apply _ hA]
  rw [← (Measure.measurePreserving_neg (volume : Measure (ι → ℝ))).setLIntegral_comp_preimage hA (by fun_prop)]
  simp only [weight_neg]

end one

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {lam b : ∀ n, ι n → ℝ} {J : ∀ n, Matrix (ι n) (ι n) ℝ}

/-- **Gaussian limits.** -/
theorem fin_gauss (hl : ∀ n i, 0 < lam n i) (hJ : ∀ n, EntryNonneg (J n)) (hs : ∀ n, (J n).IsSymm) {w v : ∀ n, ι n → ℝ} (w0 : ∀ n i, 0 ≤ w n i) (v0 : ∀ n i, 0 ≤ v n i) {K : ℝ}
    (hw : ∀ n, avg (lam n) (b n) (J n) (fun φ => ls (w n) φ ^ 2) ≤ K) (hv : ∀ n, avg (lam n) (b n) (J n) (fun φ => ls (v n) φ ^ 2) ≤ K)
    (cu : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → Tendsto (fun n => 3 * avg (lam n) (b n) (J n) (fun φ => ls (fun i => p * w n i + q * v n i) φ ^ 2) ^ 2
      - avg (lam n) (b n) (J n) fun φ => ls (fun i => p * w n i + q * v n i) φ ^ 4) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => ∫ φ, Complex.exp ((u * ls (fun i => w n i - v n i) φ : ℝ) * Complex.I) ∂(gib (lam n) (b n) (J n))
      - (Real.exp (-(avg (lam n) (b n) (J n) fun φ => ls (fun i => w n i - v n i) φ ^ 2) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have pr : ∀ n, IsProbabilityMeasure (gib (lam n) (b n) (J n)) := fun n => gib_prob (hl n)
  have Pc : ∀ n, Measurable fun φ : ι n → ℝ => (ls (w n) φ, ls (v n) φ) := fun n => (ls_tame _).1.prodMk (ls_tame _).1
  have AB : ∀ n φ, ls (fun i => w n i - v n i) φ = ls (w n) φ - ls (v n) φ := fun n φ => by
    have := ls_comb (w n) (v n) 1 (-1) φ
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  let P : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨(gib (lam n) (b n) (J n)).map fun φ => (ls (w n) φ, ls (v n) φ),
    (Measure.isProbabilityMeasure_map_iff (Pc n).aemeasurable).2 inferInstance⟩
  have Pi : ∀ n {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E), AEStronglyMeasurable F (P n : Measure (ℝ × ℝ)) →
      ∫ x, F x ∂(P n : Measure (ℝ × ℝ)) = ∫ φ, F (ls (w n) φ, ls (v n) φ) ∂(gib (lam n) (b n) (J n)) := fun n E _ _ F hF => integral_map (Pc n).aemeasurable hF
  set α : ℕ → ℝ := fun n => avg (lam n) (b n) (J n) fun φ => ls (w n) φ ^ 2 with hα
  set β : ℕ → ℝ := fun n => avg (lam n) (b n) (J n) fun φ => ls (w n) φ * ls (v n) φ with hβ
  set γ : ℕ → ℝ := fun n => avg (lam n) (b n) (J n) fun φ => ls (v n) φ ^ 2 with hγ
  have quad : ∀ n p q, avg (lam n) (b n) (J n) (fun φ => (p * ls (w n) φ + q * ls (v n) φ) ^ 2) = α n * p ^ 2 + 2 * β n * p * q + γ n * q ^ 2 := fun n p q => by
    have e : ∀ φ : ι n → ℝ, (p * ls (w n) φ + q * ls (v n) φ) ^ 2 = p ^ 2 * ls (w n) φ ^ 2 + 2 * p * q * (ls (w n) φ * ls (v n) φ) + q ^ 2 * ls (v n) φ ^ 2 := fun φ => by ring
    simp only [e, hα, hβ, hγ]
    simp only [← gib_avg (hl n)]
    have i1 := (gib_tame (b := b n) (J := J n) (hl n) (npow_tame (ls_tame (w n)) 2)).const_mul (p ^ 2)
    have i2 := (gib_tame (b := b n) (J := J n) (hl n) ((ls_tame (w n)).mul (ls_tame (v n)))).const_mul (2 * p * q)
    have i3 := (gib_tame (b := b n) (J := J n) (hl n) (npow_tame (ls_tame (v n)) 2)).const_mul (q ^ 2)
    have i4 : Integrable (fun φ => p ^ 2 * ls (w n) φ ^ 2 + 2 * p * q * (ls (w n) φ * ls (v n) φ)) (gib (lam n) (b n) (J n)) := i1.add i2
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  have sq0 : ∀ n (X : (ι n → ℝ) → ℝ), 0 ≤ avg (lam n) (b n) (J n) fun φ => X φ ^ 2 := fun n X => by
    rw [← gib_avg (hl n)]; exact integral_nonneg fun _ => sq_nonneg _
  have q1 : ∀ n, 0 ≤ α n + 2 * β n + γ n := fun n => by
    have : 0 ≤ α n * 1 ^ 2 + 2 * β n * 1 * 1 + γ n * 1 ^ 2 := by rw [← quad]; exact sq0 n _
    linarith
  have q2 : ∀ n, 0 ≤ α n - 2 * β n + γ n := fun n => by
    have : 0 ≤ α n * 1 ^ 2 + 2 * β n * 1 * (-1) + γ n * (-1) ^ 2 := by rw [← quad]; exact sq0 n _
    linarith
  have bd : ∀ n, |α n| ≤ K ∧ |β n| ≤ K ∧ |γ n| ≤ K := fun n => by
    refine ⟨by rw [abs_of_nonneg (sq0 n _)]; exact hw n, ?_, by rw [abs_of_nonneg (sq0 n _)]; exact hv n⟩
    have a := hw n
    have b := hv n
    change α n ≤ K at a
    change γ n ≤ K at b
    rw [abs_le]
    constructor <;> linarith [q1 n, q2 n]
  have int : ∀ n p q, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (P n : Measure (ℝ × ℝ)) := fun n p q =>
    (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (Pc n).aemeasurable).2 (by
      have := gib_tame (b := b n) (J := J n) (hl n) (exp_tame fun i => p * w n i + q * v n i)
      simp only [ls_comb] at this; exact this)
  have sym : ∀ n, (P n : Measure (ℝ × ℝ)).map Neg.neg = P n := fun n => by
    change ((gib (lam n) (b n) (J n)).map fun φ => (ls (w n) φ, ls (v n) φ)).map Neg.neg = (gib (lam n) (b n) (J n)).map fun φ => (ls (w n) φ, ls (v n) φ)
    rw [Measure.map_map measurable_neg (Pc n)]
    conv_rhs => rw [← gib_neg, Measure.map_map (Pc n) measurable_neg]
    congr 1
    ext φ
    · simp only [Function.comp_apply, ls_neg, Prod.fst_neg]
    · simp only [Function.comp_apply, ls_neg, Prod.snd_neg]
  have key : ∀ p q, 0 ≤ p → 0 ≤ q → Tendsto (fun n => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(P n : Measure (ℝ × ℝ)) - Real.exp (qf (α n) (β n) (γ n) p q)) atTop (𝓝 0) := fun p q p0 q0 => by
    set c : ℕ → ℝ := fun n => 3 * avg (lam n) (b n) (J n) (fun φ => ls (fun i => p * w n i + q * v n i) φ ^ 2) ^ 2
      - avg (lam n) (b n) (J n) fun φ => ls (fun i => p * w n i + q * v n i) φ ^ 4 with hc
    have cl : Tendsto (fun n => Real.exp ((p + q) ^ 2 * K / 2) * (|c n| / 24)) atTop (𝓝 0) := by
      have := ((cu p q p0 q0).abs.div_const 24).const_mul (Real.exp ((p + q) ^ 2 * K / 2))
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) cl
    obtain ⟨n1, n2⟩ := newman0 (b := b n) (hl n) (hJ n) (hs n) (c := fun i => p * w n i + q * v n i) fun i => add_nonneg (mul_nonneg p0 (w0 n i)) (mul_nonneg q0 (v0 n i))
    have ep : 0 < avg (lam n) (b n) (J n) fun φ => Real.exp (ls (fun i => p * w n i + q * v n i) φ) := by
      rw [← gib_avg (hl n)]; exact integral_exp_pos (gib_tame (hl n) (exp_tame _))
    set E := avg (lam n) (b n) (J n) fun φ => Real.exp (ls (fun i => p * w n i + q * v n i) φ) with hE
    set V := avg (lam n) (b n) (J n) fun φ => ls (fun i => p * w n i + q * v n i) φ ^ 2 with hV
    have Vq : V = α n * p ^ 2 + 2 * β n * p * q + γ n * q ^ 2 := by rw [← quad, hV]; simp only [ls_comb]
    have Vb : V ≤ (p + q) ^ 2 * K := by
      obtain ⟨b0, b1, b2⟩ := bd n
      have b0 := (abs_le.1 b0).2
      have b1 := (abs_le.1 b1).2
      have b2 := (abs_le.1 b2).2
      have pq := mul_nonneg p0 q0
      rw [Vq]
      nlinarith [mul_le_mul_of_nonneg_right b0 (sq_nonneg p), mul_le_mul_of_nonneg_right b2 (sq_nonneg q), mul_le_mul_of_nonneg_right b1 pq]
    have e2 : qf (α n) (β n) (γ n) p q = V / 2 := by unfold qf; rw [Vq]
    rw [Pi n (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (Continuous.aestronglyMeasurable (by fun_prop)), e2]
    simp only [← ls_comb]
    rw [gib_avg (hl n), ← hE]
    have up : E ≤ Real.exp (V / 2) := (Real.log_le_iff_le_exp ep).1 n2
    have lo : Real.exp (V / 2 - |c n| / 24) ≤ E := (Real.le_log_iff_exp_le ep).1 (by
      have := le_abs_self (c n)
      change V / 2 - c n / 24 ≤ _ at n1
      linarith)
    have l2 : Real.exp (V / 2) * (1 - |c n| / 24) ≤ Real.exp (V / 2 - |c n| / 24) := by
      rw [sub_eq_add_neg (V / 2), Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-(|c n| / 24))]
    have vb : Real.exp (V / 2) ≤ Real.exp ((p + q) ^ 2 * K / 2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    calc _ ≤ Real.exp (V / 2) * (|c n| / 24) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right vb (by positivity)
  refine (diff_gauss int sym bd key u).congr fun n => ?_
  rw [Pi n (fun x : ℝ × ℝ => Complex.exp ((u * (x.1 - x.2) : ℝ) * Complex.I)) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [AB]
  congr 5
  have q := quad n 1 (-1)
  have e : ∀ φ, (1 * ls (w n) φ + -1 * ls (v n) φ) ^ 2 = (ls (w n) φ - ls (v n) φ) ^ 2 := fun φ => by ring
  simp only [e] at q
  rw [q]; ring

end DSTriviality.Weak4
