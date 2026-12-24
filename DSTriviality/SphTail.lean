module

public import DSTriviality.DomGauss
public import DSTriviality.PhiField

/-!
# Gaussian limits for infinite sums

`DomGauss.lean` treats finite sums.  Here the weights are summable, as they are for averages over the sphere.

* `L2sum`: for a law with bounded second moments `∑' w x φ x` converges almost surely, is in `L²`, and is the limit in `L²` of the sums over cubes.
* `tail_core`: Gaussian limits for `∑' W n x φ x`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Flat
open Current (Z4 zb nrm mem_zb zb_mono)
open Phi4 (Cfg SubG Loc loc_lin loc_coord)
open Current (zb_top)
open Spin (Law)

variable {ρ : Measure ℝ}

/-- An infinite sum. -/
noncomputable def ser (w : Z4 → ℝ) (σ : Cfg) : ℝ := ∑' x, w x * σ x

/-- What is known about an infinite sum. -/
structure L2sum (ν : Measure Cfg) (w : Z4 → ℝ) : Prop where
  sum : ∀ᵐ σ ∂ν, Summable fun x => w x * σ x
  meas : AEStronglyMeasurable (ser w) ν
  int : Integrable (fun σ => ser w σ ^ 2) ν
  near : Tendsto (fun N => ∫ σ, (ser w σ - lin (zb N) w σ) ^ 2 ∂ν) atTop (𝓝 0)
  sq : Tendsto (fun N => ∫ σ, lin (zb N) w σ ^ 2 ∂ν) atTop (𝓝 (∫ σ, ser w σ ^ 2 ∂ν))

theorem l2sum {ν : Measure Cfg} [IsProbabilityMeasure ν] {C : ℝ} (h2 : ∀ x : Z4, Integrable (fun σ : Cfg => σ x ^ 2) ν ∧ ∫ σ, σ x ^ 2 ∂ν ≤ C) {w : Z4 → ℝ} (hw : Summable w) : L2sum ν w := by
  have aw := hw.abs
  set A := ∑' x, |w x| with hA
  have A0 : 0 ≤ A := tsum_nonneg fun _ => abs_nonneg _
  -- `∑ |w| φ²` is integrable
  have i1 : ∀ x : Z4, Integrable (fun σ : Cfg => |w x| * σ x ^ 2) ν := fun x => (h2 x).1.const_mul _
  have nn : ∀ (x : Z4) (σ : Cfg), 0 ≤ |w x| * σ x ^ 2 := fun x σ => by positivity
  have s1 : Summable fun x : Z4 => ∫ σ : Cfg, ‖|w x| * σ x ^ 2‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun _ => norm_nonneg _) (fun x => ?_) (aw.mul_right C)
    simp only [Real.norm_of_nonneg (nn _ _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h2 x).2 (abs_nonneg _)
  have H := hasSum_integral_of_summable_integral_norm i1 s1
  have ae1 : ∀ᵐ σ ∂ν, Summable fun x : Z4 => |w x| * σ x ^ 2 := by
    have f : ∫⁻ σ, ∑' x : Z4, ENNReal.ofReal (|w x| * σ x ^ 2) ∂ν ≠ ∞ := by
      rw [lintegral_tsum fun x => (by fun_prop : Measurable fun σ : Cfg => ENNReal.ofReal (|w x| * σ x ^ 2)).aemeasurable]
      have e : ∀ x : Z4, ∫⁻ σ : Cfg, ENNReal.ofReal (|w x| * σ x ^ 2) ∂ν = ENNReal.ofReal (∫ σ : Cfg, ‖|w x| * σ x ^ 2‖ ∂ν) := fun x => by
        rw [← ofReal_integral_eq_lintegral_ofReal (i1 x) (ae_of_all _ (nn x))]
        congr 1; exact integral_congr_ae (ae_of_all _ fun σ => (Real.norm_of_nonneg (nn x σ)).symm)
      simp only [e]
      exact s1.tsum_ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum fun x => by fun_prop) f] with σ hσ
    have := ENNReal.summable_toReal hσ.ne
    refine this.congr fun x => ?_
    rw [ENNReal.toReal_ofReal (nn x σ)]
  set Y : Cfg → ℝ := fun σ => ∑' x : Z4, |w x| * σ x ^ 2 with hY
  have Ym : AEStronglyMeasurable Y ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N => fun σ : Cfg => ∑ x ∈ zb N, |w x| * σ x ^ 2) (fun N => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact ae1.mono fun σ h => h.hasSum.comp zb_top
  have Yi : Integrable Y ν := by
    refine ⟨Ym, ?_⟩
    have Y0 : ∀ σ, 0 ≤ Y σ := fun σ => tsum_nonneg fun x => nn x σ
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ Y0)]
    have e : ∫⁻ σ, ENNReal.ofReal (Y σ) ∂ν = ∫⁻ σ, ∑' x : Z4, ENNReal.ofReal (|w x| * σ x ^ 2) ∂ν :=
      lintegral_congr_ae (ae1.mono fun σ h => ENNReal.ofReal_tsum_of_nonneg (fun x => nn x σ) h)
    rw [e, lintegral_tsum fun x => (by fun_prop : Measurable fun σ : Cfg => ENNReal.ofReal (|w x| * σ x ^ 2)).aemeasurable]
    have e : ∀ x : Z4, ∫⁻ σ : Cfg, ENNReal.ofReal (|w x| * σ x ^ 2) ∂ν = ENNReal.ofReal (∫ σ : Cfg, ‖|w x| * σ x ^ 2‖ ∂ν) := fun x => by
      rw [← ofReal_integral_eq_lintegral_ofReal (i1 x) (ae_of_all _ (nn x))]
      congr 1; exact integral_congr_ae (ae_of_all _ fun σ => (Real.norm_of_nonneg (nn x σ)).symm)
    simp only [e]
    exact s1.tsum_ofReal_ne_top.lt_top
  -- the sum
  have ae2 : ∀ᵐ σ ∂ν, Summable fun x : Z4 => w x * σ x := ae1.mono fun σ h => by
    refine Summable.of_norm_bounded (aw.add h) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (σ x)]
    nlinarith [abs_nonneg (w x), sq_nonneg (|σ x| - 1), abs_nonneg (σ x)]
  have lim : ∀ᵐ σ ∂ν, Tendsto (fun N => lin (zb N) w σ) atTop (𝓝 (ser w σ)) := ae2.mono fun σ h => h.hasSum.comp zb_top
  have lm : ∀ N, AEStronglyMeasurable (lin (zb N) w) ν := fun N => (lin_loc _ _).1.aestronglyMeasurable
  have sm : AEStronglyMeasurable (ser w) ν := aestronglyMeasurable_of_tendsto_ae atTop lm lim
  have b1 : ∀ᵐ σ ∂ν, ∀ N, lin (zb N) w σ ^ 2 ≤ A * Y σ := ae1.mono fun σ h N => by
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (zb N) (r := fun x => w x * σ x) (f := fun x => |w x|) (g := fun x => |w x| * σ x ^ 2) (fun _ _ => abs_nonneg _) (fun x _ => nn x σ)
      fun x _ => le_of_eq (by rw [← mul_assoc, abs_mul_abs_self]; ring)
    exact cs.trans (mul_le_mul (aw.sum_le_tsum _ fun _ _ => abs_nonneg _) (h.sum_le_tsum _ fun x _ => nn x σ) (sum_nonneg fun x _ => nn x σ) A0)
  have b2 : ∀ᵐ σ ∂ν, ser w σ ^ 2 ≤ A * Y σ := by
    filter_upwards [lim, b1] with σ h1 h2
    exact le_of_tendsto' (h1.pow 2) h2
  have AYi : Integrable (fun σ => A * Y σ) ν := Yi.const_mul A
  refine ⟨ae2, sm, AYi.mono' (sm.pow 2) (b2.mono fun σ h => by rwa [Real.norm_of_nonneg (sq_nonneg _)]), ?_, ?_⟩
  · have z : (0 : ℝ) = ∫ _σ : Cfg, (0 : ℝ) ∂ν := by simp
    rw [z]
    refine tendsto_integral_of_dominated_convergence (fun σ => 4 * (A * Y σ)) (fun N => (sm.sub (lm N)).pow 2) (AYi.const_mul 4) (fun N => ?_) ?_
    · filter_upwards [b1, b2] with σ h1 h2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [h1 N, sq_nonneg (ser w σ + lin (zb N) w σ)]
    · filter_upwards [lim] with σ h
      have := (tendsto_const_nhds (x := ser w σ)).sub h
      simpa using this.pow 2
  · refine tendsto_integral_of_dominated_convergence (fun σ => A * Y σ) (fun N => (lm N).pow 2) AYi (fun N => ?_) (lim.mono fun σ h => h.pow 2)
    filter_upwards [b1] with σ h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h1 N

/-- Second moments in a limit. -/
lemma lim_two (N : Nice ρ) {J : ℝ≥0} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {ν : ProbabilityMeasure Cfg} (hν : IsLim N.law k D ν) (x : Z4) :
    Integrable (fun σ : Cfg => σ x ^ 2) (ν : Measure Cfg) ∧ ∫ σ, σ x ^ 2 ∂(ν : Measure Cfg) ≤ 4 * Real.exp (M / 2) := by
  obtain ⟨V, hV, l⟩ := hν
  obtain ⟨i, t⟩ := lim_loc N H hM hV l ((loc_coord x).pow 2)
  refine ⟨i, le_of_tendsto' t fun n => ?_⟩
  have sg := law_sub N H hM (hV.1 n)
  have b1 := sg x 1
  have b2 := sg x (-1)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((b1.1.add b2.1).const_mul 2) (ae_of_all _ fun σ => ?_)).trans ?_
  · simp only [Pi.add_apply, one_mul, neg_one_mul]
    rcases le_total 0 (σ x) with q | q
    · nlinarith [Real.quadratic_le_exp_of_nonneg q, Real.add_one_le_exp (-σ x), Real.exp_pos (-σ x)]
    · nlinarith [Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 q), Real.add_one_le_exp (σ x), Real.exp_pos (σ x)]
  · rw [integral_const_mul, integral_add' b1.1 b2.1]
    have c1 := b1.2
    have c2 := b2.2
    norm_num at c1 c2 ⊢
    linarith

/-- Characteristic functions and `L²` distance. -/
lemma exp_diff {ν : Measure Cfg} [IsProbabilityMeasure ν] {X Y : Cfg → ℝ} (hX : AEStronglyMeasurable X ν) (hY : AEStronglyMeasurable Y ν) (hd : Integrable (fun σ => (X σ - Y σ) ^ 2) ν) (u : ℝ) :
    ‖∫ σ, Complex.exp ((u * X σ : ℝ) * Complex.I) ∂ν - ∫ σ, Complex.exp ((u * Y σ : ℝ) * Complex.I) ∂ν‖ ≤ |u| * √(∫ σ, (X σ - Y σ) ^ 2 ∂ν) := by
  have i1 : ∀ {Z : Cfg → ℝ}, AEStronglyMeasurable Z ν → Integrable (fun σ => Complex.exp ((u * Z σ : ℝ) * Complex.I)) ν := fun {Z} hZ => by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    have ct : Continuous fun x : ℝ => Complex.exp ((u * x : ℝ) * Complex.I) := by fun_prop
    exact ct.comp_aestronglyMeasurable hZ
  have dl : MemLp (fun σ => X σ - Y σ) 2 ν := (memLp_two_iff_integrable_sq (hX.sub hY)).2 hd
  have di : Integrable (fun σ => X σ - Y σ) ν := dl.integrable one_le_two
  rw [← integral_sub (i1 hX) (i1 hY)]
  have pt : ∀ σ, ‖Complex.exp ((u * X σ : ℝ) * Complex.I) - Complex.exp ((u * Y σ : ℝ) * Complex.I)‖ ≤ |u| * |X σ - Y σ| := fun σ => by
    have : Complex.exp ((u * X σ : ℝ) * Complex.I) - Complex.exp ((u * Y σ : ℝ) * Complex.I)
        = Complex.exp ((u * Y σ : ℝ) * Complex.I) * (Complex.exp (Complex.I * (u * (X σ - Y σ) : ℝ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (norm_integral_le_of_norm_le (di.abs.const_mul _) (ae_of_all _ pt)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (abs_nonneg _)
  set E := ∫ σ, |X σ - Y σ| ∂ν with hE
  have nn := integral_nonneg (μ := ν) (f := fun ω => (|X ω - Y ω| - E) ^ 2) fun _ => sq_nonneg _
  have ex : ∀ ω, (|X ω - Y ω| - E) ^ 2 = (X ω - Y ω) ^ 2 - 2 * E * |X ω - Y ω| + E ^ 2 := fun ω => by rw [sub_sq, sq_abs]; ring
  simp only [ex] at nn
  rw [integral_add (f := fun ω => (X ω - Y ω) ^ 2 - 2 * E * |X ω - Y ω|) (hd.sub (di.abs.const_mul _)) (integrable_const _), integral_sub hd (di.abs.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul, ← hE] at nn
  linarith

lemma exp_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this ht hs (le_of_not_ge h)
  have e : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by rw [← Real.exp_add]; congr 1; ring
  have a := Real.add_one_le_exp (-(t - s))
  have b : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have c := Real.exp_pos (-s)
  have d : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), e]
  nlinarith

section seq
variable {J : ℕ → ℝ≥0} {k : ℕ → Z4 → Z4 → ℝ} {D : ℕ → Z4 → Prop} {M : ℕ → ℝ} {ν μ : ℕ → ProbabilityMeasure Cfg}

/-- **Gaussian limits for infinite sums**, for laws that may change with `n`.  `R n` is a weight for which the flat models are known to become trivial, and `|W n| ≤ B R n`. -/
theorem tail_core_seq {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) (H : ∀ n, Below (J n) (k n) fun _ => True) (hM : ∀ n, Bdd (ρ n) (J n) (M n)) (hν : ∀ n, IsLim (N n).law (k n) (fun _ => True) (ν n)) (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {R W : ℕ → Z4 → ℝ} (Rs : ∀ n, Summable (R n)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (flat : ∀ n (w : Z4 → ℝ) (A : ℝ) (m : ℕ), 0 ≤ A → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ A * R n x) →
      ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) ≤ A ^ 2 ∧
      3 * (∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) ≤ A ^ 4 * e n)
    {B : ℝ} (B0 : 0 ≤ B) (WB : ∀ n x, |W n x| ≤ B * R n x) :
    (∀ n, L2sum (ν n : Measure Cfg) (W n)) ∧ (∀ n, ∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg) ≤ 4 * B ^ 2) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ σ, Complex.exp ((u * ser (W n) σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have Ws : ∀ n, Summable (W n) := fun n => Summable.of_norm_bounded ((Rs n).mul_left B) (WB n)
  have L : ∀ n, L2sum (ν n : Measure Cfg) (W n) := fun n => l2sum (lim_two (N n) (H n) (hM n) (hν n)) (Ws n)
  -- positive and negative parts
  set w : ℕ → Z4 → ℝ := fun n x => max (W n x) 0 with hw
  set v : ℕ → Z4 → ℝ := fun n x => max (-W n x) 0 with hv
  have w0 : ∀ n x, 0 ≤ w n x := fun n x => le_max_right _ _
  have v0 : ∀ n x, 0 ≤ v n x := fun n x => le_max_right _ _
  have wv : ∀ n, (fun x => w n x - v n x) = W n := fun n => by
    ext x; simp only [hw, hv]
    rcases le_total 0 (W n x) with q | q
    · rw [max_eq_left q, max_eq_right (by linarith)]; ring
    · rw [max_eq_right q, max_eq_left (by linarith)]; ring
  have wB : ∀ n x, w n x ≤ B * R n x := fun n x => max_le ((le_abs_self _).trans (WB n x)) ((abs_nonneg _).trans (WB n x))
  have vB : ∀ n x, v n x ≤ B * R n x := fun n x => max_le ((neg_le_abs _).trans (WB n x)) ((abs_nonneg _).trans (WB n x))
  have bd : ∀ n m, ∫ σ, lin (zb m) (W n) σ ^ 2 ∂(ν n : Measure Cfg) ≤ 4 * B ^ 2 := fun n m => by
    have I : ∀ {F : Cfg → ℝ}, Loc (zb m) F → Integrable F (ν n : Measure Cfg) := fun hF => lim_int (N n) (H n) (hM n) (hν n) hF
    have i1 := (I ((lin_loc (zb m) (w n)).pow 2)).const_mul 2
    have i2 := (I ((lin_loc (zb m) (v n)).pow 2)).const_mul 2
    have a1 := (cmp (N n) (H n) (hM n) (hν n) (hμ n) (s := zb m) (fun _ _ => trivial) (w0 n)).1.trans (flat n (w n) B m B0 (w0 n) (wB n)).1
    have a2 := (cmp (N n) (H n) (hM n) (hν n) (hμ n) (s := zb m) (fun _ _ => trivial) (v0 n)).1.trans (flat n (v n) B m B0 (v0 n) (vB n)).1
    refine (integral_mono (I ((lin_loc _ _).pow 2)) (i1.add i2) fun σ => ?_).trans ?_
    · have := lin_comb (zb m) (w n) (v n) 1 (-1) σ
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, wv] at this
      simp only [Pi.add_apply, this]
      nlinarith [sq_nonneg (lin (zb m) (w n) σ + lin (zb m) (v n) σ)]
    · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
      unfold lin at *
      linarith
  refine ⟨L, fun n => le_of_tendsto' (L n).sq (bd n), fun u => ?_⟩
  -- the cubes
  have pick : ∀ n : ℕ, ∃ m, ∫ σ, (ser (W n) σ - lin (zb m) (W n) σ) ^ 2 ∂(ν n : Measure Cfg) < (1 / ((n : ℝ) + 1)) ^ 2 ∧
      |∫ σ, lin (zb m) (W n) σ ^ 2 ∂(ν n : Measure Cfg) - ∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg)| < 1 / ((n : ℝ) + 1) := fun n => by
    have p : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have a := (L n).near.eventually (gt_mem_nhds (pow_pos p 2))
    have b := (Metric.tendsto_nhds.1 (L n).sq) _ p
    exact (a.and b).exists
  choose m m1 m2 using pick
  have core := dom_core_seq N H hM hν hμ (s := fun n => zb (m n)) (fun _ _ _ => trivial) w0 v0 (K := B ^ 2) (fun n => (flat n _ B (m n) B0 (w0 n) (wB n)).1) (fun n => (flat n _ B (m n) B0 (v0 n) (vB n)).1)
    (fun p q p0 q0 => by
      have pq0 : ∀ n x, 0 ≤ p * w n x + q * v n x := fun n x => add_nonneg (mul_nonneg p0 (w0 n x)) (mul_nonneg q0 (v0 n x))
      have f := fun n => flat n (fun x => p * w n x + q * v n x) ((p + q) * B) (m n) (by positivity) (pq0 n) fun x => by nlinarith [mul_le_mul_of_nonneg_left (wB n x) p0, mul_le_mul_of_nonneg_left (vB n x) q0]
      have t := he.const_mul (((p + q) * B) ^ 4)
      rw [mul_zero] at t
      refine squeeze_zero (fun n => ?_) (fun n => (f n).2) t
      obtain ⟨-, -, a, b⟩ := cmp (N n) (below_fl (J n)) (hM n) (hμ n) (hμ n) (s := zb (m n)) (fun _ _ => trivial) (pq0 n)
      unfold lin
      linarith) u
  simp only [wv] at core
  have o : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have d1 : Tendsto (fun n => ∫ σ, Complex.exp ((u * ser (W n) σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg) - ∫ σ, Complex.exp ((u * lin (zb (m n)) (W n) σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)) atTop (𝓝 0) := by
    have t := o.const_mul |u|
    rw [mul_zero] at t
    refine squeeze_zero_norm (fun n => ?_) t
    have li : Integrable (fun σ => lin (zb (m n)) (W n) σ ^ 2) (ν n : Measure Cfg) := lim_int (N n) (H n) (hM n) (hν n) ((lin_loc _ _).pow 2)
    have lm : AEStronglyMeasurable (lin (zb (m n)) (W n)) (ν n : Measure Cfg) := (lin_loc _ _).1.aestronglyMeasurable
    have di : Integrable (fun σ => (ser (W n) σ - lin (zb (m n)) (W n) σ) ^ 2) (ν n : Measure Cfg) :=
      (((memLp_two_iff_integrable_sq (L n).meas).2 (L n).int).sub ((memLp_two_iff_integrable_sq lm).2 li)).integrable_sq
    refine (exp_diff (L n).meas lm di u).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact (Real.sqrt_le_sqrt (m1 n).le).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have d2 : Tendsto (fun n => (Real.exp (-(∫ σ, lin (zb (m n)) (W n) σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ) - (Real.exp (-(∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
    have t := o.mul_const (u ^ 2 / 2)
    rw [zero_mul] at t
    refine squeeze_zero_norm (fun n => ?_) t
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have a0 : 0 ≤ ∫ σ, lin (zb (m n)) (W n) σ ^ 2 ∂(ν n : Measure Cfg) := integral_nonneg fun _ => sq_nonneg _
    have b0 : 0 ≤ ∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg) := integral_nonneg fun _ => sq_nonneg _
    have l := exp_lip (mul_nonneg a0 (by positivity : 0 ≤ u ^ 2 / 2)) (mul_nonneg b0 (by positivity : 0 ≤ u ^ 2 / 2))
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)] at l
    have r : ∀ z : ℝ, -z * u ^ 2 / 2 = -(z * (u ^ 2 / 2)) := fun z => by ring
    rw [r, r]
    exact l.trans (mul_le_mul_of_nonneg_right (m2 n).le (by positivity))
  have s := (d1.add core).add d2
  rw [add_zero, add_zero] at s
  exact s.congr fun n => by ring

/-- **Gaussian limits for infinite sums.**  `R n` is a weight for which the flat models are known to become trivial, and `|W n| ≤ B R n`. -/
theorem tail_core (N : Nice ρ) (H : ∀ n, Below (J n) (k n) fun _ => True) (hM : ∀ n, Bdd ρ (J n) (M n)) (hν : ∀ n, IsLim N.law (k n) (fun _ => True) (ν n)) (hμ : ∀ n, IsLim N.law (fl (J n)) (fun _ => True) (μ n))
    {R W : ℕ → Z4 → ℝ} (Rs : ∀ n, Summable (R n)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (flat : ∀ n (w : Z4 → ℝ) (A : ℝ) (m : ℕ), 0 ≤ A → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ A * R n x) →
      ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) ≤ A ^ 2 ∧
      3 * (∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) ≤ A ^ 4 * e n)
    {B : ℝ} (B0 : 0 ≤ B) (WB : ∀ n x, |W n x| ≤ B * R n x) :
    (∀ n, L2sum (ν n : Measure Cfg) (W n)) ∧ (∀ n, ∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg) ≤ 4 * B ^ 2) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ σ, Complex.exp ((u * ser (W n) σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, ser (W n) σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) :=
  tail_core_seq (fun _ => N) H hM hν hμ Rs he flat B0 WB

end seq

end DSTriviality.Dom
