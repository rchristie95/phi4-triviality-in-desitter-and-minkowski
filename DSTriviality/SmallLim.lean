module

public import DSTriviality.SmallSph
public import DSTriviality.BridgeSphereR3
public import DSTriviality.RightCrit

/-!
# The limits of the averages for bounded offsets

`resp_le`: (R) in the form of the statement.  `chf_lim`: a limit of characteristic functions when the variances converge.
`gauss_pos`: the averages against bounded lattice functions for `0 ≤ t ≤ T`.  `gauss_neg`: the averages against functions on the sphere for `-T ≤ t ≤ 0`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Small

open Flat S4
open Current hiding W
open Spin (Om Om_pos gV)
open GS (nphi nphi_law lieb_phi cp)
open _root_.FlatTriviality (Site StateK phiSpin siteK siteK_cp phi_stateK le_site good_phi goodS_phi sphField respS unitS cf cf_Om phiR_of heavy_l2 near_s seq_fix SeqS Critical State)

variable {l b Z Sig ε a : ℝ} {σ : ProbabilityMeasure (Site → ℝ)}

/-- **The response.** -/
lemma resp_le (S0 : 0 ≤ Sig) (a0 : 0 < a) (a1 : a ≤ 1) (H : TwoPt l (2 * b) Sig ε a σ) (x : Site) : respS 1 a σ x ≤ Sig := by
  obtain ⟨B, hB⟩ := H.bd
  have B0 : 0 ≤ B := (H.nn 0 0).trans (hB 0 0)
  have o := Om_pos a x
  have k := Tune.resp_int (G := fun x y => ENNReal.ofReal (c2 σ x y)) a0 a1 B0 (fun x y => ENNReal.ofReal_le_ofReal (hB x y)) (σ := σ)
    (fun x y => ⟨H.int x y, (ENNReal.toReal_ofReal (H.nn x y)).symm⟩) x
  have u : HI (fun x y => ENNReal.ofReal (c2 σ x y)) a x ≤ ENNReal.ofReal (Sig * Om a x / a ^ 2) := by
    unfold HI
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    simp only [omw_enn, ← ENNReal.ofReal_mul (H.nn _ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (H.nn _ _) (pow_nonneg (Om_pos a y).le 3)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact H.row x s
  have v := ENNReal.toReal_mono ENNReal.ofReal_ne_top u
  rw [ENNReal.toReal_ofReal (by positivity)] at v
  unfold respS
  rw [k, cf_Om, div_le_iff₀ o, one_mul]
  calc _ ≤ a ^ 2 * (Sig * Om a x / a ^ 2) := mul_le_mul_of_nonneg_left v (sq_nonneg a)
    _ = _ := by field_simp

/-- Second moments in a box, compared with the critical ones. -/
lemma box_diff (a0 : 0 < a) (H : TwoPt l (2 * b) Sig ε a σ) {w : Z4 → ℝ} {M : ℝ} (hw : ∀ x, |w x| ≤ M * (a ^ 3 * Om a x ^ 3)) (N : ℕ) :
    |∑ x ∈ zb N, ∑ y ∈ zb N, w x * w y * c2 σ x y - ∑ x ∈ zb N, ∑ y ∈ zb N, w x * w y * GJ (nphi l (2 * b)) 1 (x - y)| ≤ M ^ 2 * ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.near N) (sq_nonneg M))
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  have p := mul_le_mul (hw x) (hw y) (abs_nonneg _) ((abs_nonneg _).trans (hw x))
  refine (mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans (le_of_eq (by ring))

lemma ww_bd (a0 : 0 < a) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) (x : Z4) : |ww 1 a h x| ≤ M * (a ^ 3 * Om a x ^ 3) := by
  have := Om_pos a x
  unfold ww
  rw [NNReal.coe_one, Real.sqrt_one, mul_one, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3 * Om a x ^ 3), mul_comm]
  exact mul_le_mul_of_nonneg_right (hh x) (by positivity)

/-- The critical second moment as a limit over boxes. -/
lemma flat_box (R : RGFlat l (2 * b) Z) (a0 : 0 < a) (a1 : a ≤ 1) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww 1 a h x * ww 1 a h y * GJ (nphi l (2 * b)) 1 (x - y)) atTop (𝓝 (a ^ 6 * qa (GJ (nphi l (2 * b)) 1) a h)) := by
  have hl := R.l_pos
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l) (mu := 2 * b) (J := 1) (t := 0) (a := 1) hl le_rfl
  have B := phi_box hl (2 * b) a0 a1 le_rfl (ph_state a hμ) hh
  rw [phi_var hl (2 * b) (mono4_mass R _) a0 a1 hμ hh, NNReal.coe_one, mul_one] at B
  refine B.congr fun N => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Phi4.phG_zero a, ← Phi4.flat_fun hl]
  unfold flat Phi4.phG0
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, phG_SS]; rfl

/-- **Characteristic functions**: if `s X` has the variance `V → v`, `s → r > 0`, and `X` is asymptotically Gaussian. -/
lemma chf_lim {ν : ℕ → ProbabilityMeasure (Site → ℝ)} {X : ℕ → (Site → ℝ) → ℝ} (mX : ∀ᶠ n in atTop, AEStronglyMeasurable (X n) (ν n : Measure (Site → ℝ)))
    (iX : ∀ᶠ n in atTop, Integrable (fun φ => X n φ ^ 2) (ν n : Measure (Site → ℝ))) {s : ℕ → ℝ} {r v : ℝ} (hs : Tendsto s atTop (𝓝 r)) (r0 : 0 < r)
    (V : Tendsto (fun n => s n ^ 2 * ∫ φ, X n φ ^ 2 ∂(ν n : Measure (Site → ℝ))) atTop (𝓝 v))
    (G : Tendsto (fun n => ∫ φ, Complex.exp ((r * X n φ : ℝ) * Complex.I) ∂(ν n : Measure (Site → ℝ)) - (Real.exp (-(∫ φ, X n φ ^ 2 ∂(ν n : Measure (Site → ℝ))) * r ^ 2 / 2) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((s n * X n φ : ℝ) : ℂ)) ∂(ν n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-v / 2))) := by
  have E : Tendsto (fun n => ∫ φ, X n φ ^ 2 ∂(ν n : Measure (Site → ℝ))) atTop (𝓝 (v / r ^ 2)) := by
    refine (V.div (hs.pow 2) (by positivity)).congr' ?_
    filter_upwards [hs.eventually_const_lt r0] with n h
    exact mul_div_cancel_left₀ _ (pow_pos h 2).ne'
  have g1 : Tendsto (fun n => (Real.exp (-(∫ φ, X n φ ^ 2 ∂(ν n : Measure (Site → ℝ))) * r ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v / 2) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    have := ((E.neg.mul_const (r ^ 2)).div_const 2)
    rwa [neg_mul, div_mul_cancel₀ _ (by positivity)] at this
  have g2 := G.add g1
  rw [zero_add] at g2
  have g3 : Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((s n * X n φ : ℝ) : ℂ)) ∂(ν n : Measure (Site → ℝ)) - ∫ φ, Complex.exp ((r * X n φ : ℝ) * Complex.I) ∂(ν n : Measure (Site → ℝ))) atTop (𝓝 0) := by
    have bd : Tendsto (fun n => |s n - r| * (1 + ∫ φ, X n φ ^ 2 ∂(ν n : Measure (Site → ℝ)))) atTop (𝓝 0) := by
      have := ((hs.sub_const r).abs).mul (E.const_add 1)
      rwa [sub_self, abs_zero, zero_mul] at this
    refine squeeze_zero_norm' ?_ bd
    filter_upwards [mX, iX] with n h1 h2
    have ie : ∀ c : ℝ, AEStronglyMeasurable (fun φ => Complex.exp ((c * X n φ : ℝ) * Complex.I)) (ν n : Measure (Site → ℝ)) := fun c =>
      Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable (h1.const_mul c)).mul_const _)
    have in1 : ∀ c : ℝ, Integrable (fun φ => Complex.exp ((c * X n φ : ℝ) * Complex.I)) (ν n : Measure (Site → ℝ)) := fun c =>
      Integrable.of_bound (ie c) 1 (ae_of_all _ fun φ => by rw [Complex.norm_exp_ofReal_mul_I])
    have in2 : Integrable (fun φ => |s n - r| * (1 + X n φ ^ 2)) (ν n : Measure (Site → ℝ)) := ((integrable_const _).add h2).const_mul _
    have c1 : ∀ φ, Complex.exp (Complex.I * ((s n * X n φ : ℝ) : ℂ)) = Complex.exp ((s n * X n φ : ℝ) * Complex.I) := fun φ => by rw [mul_comm]
    simp only [c1]
    rw [← integral_sub (in1 _) (in1 _)]
    refine (norm_integral_le_of_norm_le in2 (ae_of_all _ fun φ => ?_)).trans (le_of_eq ?_)
    · have e : Complex.exp ((s n * X n φ : ℝ) * Complex.I) - Complex.exp ((r * X n φ : ℝ) * Complex.I) = Complex.exp ((r * X n φ : ℝ) * Complex.I) * (Complex.exp (Complex.I * (((s n - r) * X n φ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← sq_abs (X n φ)]
      nlinarith [sq_nonneg (|X n φ| - 1), abs_nonneg (X n φ)]
    · rw [integral_const_mul, integral_add (integrable_const _) h2]
      simp
  have := g3.add g2
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- The second moment of an average, `t ≥ 0`. -/
lemma var_pos (R : RGFlat l (2 * b) Z) (a0 : 0 < a) (a1 : a ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (s : Phi4.IsState l (2 * b) 1 (0, t) a σ) (H : TwoPt l (2 * b) Sig ε a σ) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    |∫ φ, Phi4.Phi 1 a h φ ^ 2 ∂(σ : Measure (Site → ℝ)) - a ^ 6 * qa (GJ (nphi l (2 * b)) 1) a h| ≤ M ^ 2 * ε := by
  have d0 : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
  have B := phi_box R.l_pos (2 * b) a0 a1 d0 s hh
  simp only [← Phi4.state_two d0 s] at B
  exact le_of_tendsto' ((B.sub (flat_box R a0 a1 hh)).abs) fun N => box_diff a0 H (ww_bd a0 hh) N

/-- The second moment of an average over the sphere, `t ≤ 0`. -/
lemma var_neg (R : RGFlat l (2 * b) Z) (a0 : 0 < a) (a1 : a ≤ 1) {t : ℝ} (t0 : t ≤ 0) (s : StateK (phiSpin l b) (siteK 1 a (2 - t)) σ) (H : TwoPt l (2 * b) Sig ε a σ) {h : C(_root_.FlatTriviality.S4, ℝ)} {M : ℝ} (hh : ∀ x, |lat a h x| ≤ M) :
    |a ^ 6 * ∫ φ, sphField a h φ ^ 2 ∂(σ : Measure (Site → ℝ)) - a ^ 6 * qa (GJ (nphi l (2 * b)) 1) a (lat a h)| ≤ M ^ 2 * ε := by
  have B := (heavy_l2 (good_phi R.l_pos b) le_site zero_le_one a0 a1 (by linarith : 2 ≤ 2 - t) s 1 h).2.sq.const_mul (a ^ 6)
  refine le_of_tendsto' ((B.sub (flat_box R a0 a1 hh)).abs) fun N => ?_
  refine le_trans (le_of_eq ?_) (box_diff a0 H (ww_bd a0 hh) N)
  congr 2
  have e : ∀ x, ww 1 a (lat a h) x = a ^ 3 * (cf a x ^ 3 * h (_root_.FlatTriviality.stereo fun i => a * x i)) := fun x => by
    unfold ww
    rw [cf_Om, NNReal.coe_one, Real.sqrt_one, mul_one, mul_assoc]; rfl
  simp only [e]
  have q : ∀ φ : Site → ℝ, Dom.lin (zb N) (fun x => cf a x ^ 3 * h (_root_.FlatTriviality.stereo fun i => a * x i)) φ ^ 2
      = ∑ x ∈ zb N, ∑ y ∈ zb N, (cf a x ^ 3 * h (_root_.FlatTriviality.stereo fun i => a * x i)) * (cf a y ^ 3 * h (_root_.FlatTriviality.stereo fun i => a * y i)) * (φ x * φ y) := fun φ => by
    unfold Dom.lin
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [q]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (H.int x y).const_mul _, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (H.int x y).const_mul _, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  unfold c2
  ring

/-- Convergence up to any `ε`. -/
lemma lim_of_near {x y : ℕ → ℝ} {v M : ℝ} (hy : Tendsto y atTop (𝓝 v)) (h : ∀ ε, 0 < ε → ∀ᶠ n in atTop, |x n - y n| ≤ M ^ 2 * ε) : Tendsto x atTop (𝓝 v) := by
  have d : Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e0
    filter_upwards [h (ε / (M ^ 2 + 1)) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero]
    refine hn.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have := d.add hy
  rw [zero_add] at this
  exact this.congr fun n => by ring

lemma A_pos (R : RGFlat l (2 * b) Z) : 0 < Z * _root_.FlatTriviality.greenCov 1 1 := by
  refine mul_pos R.Z_pos ?_
  have := green_pos
  unfold _root_.FlatTriviality.greenCov
  simpa using this

/-- The unit of the averages in the critical state. -/
lemma unit_lim (R : RGFlat l (2 * b) Z) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : Phi4.IsState l (2 * b) 1 0 1 μ) :
    Tendsto (fun n => unitS 1 (a n) μ) atTop (𝓝 (Z * _root_.FlatTriviality.greenCov 1 1)) := by
  refine (qa_crit R ha a0 1).congr' ?_
  filter_upwards [ha.eventually_le_const one_pos] with n a1
  have k := phi_var R.l_pos (2 * b) (mono4_mass R _) (a0 n) a1 hμ (h := 1) (M := 1) fun x => by simp
  have k2 := phi_S R.l_pos (2 * b) (a0 n) a1 le_rfl (ph_state (a n) hμ)
  rw [← Phi4.S_eq (a0 n) a1 le_rfl (ph_state (a n) hμ), k, sq_unit, NNReal.coe_one, mul_one, one_mul] at k2
  unfold unitS
  rw [one_mul, ← k2]; rfl

/-- **Gaussian limits for `0 ≤ t ≤ T`**, against bounded lattice functions. -/
theorem gauss_pos (R : RGFlat l (2 * b) Z) {T : ℝ} {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (t0 : ∀ n, 0 ≤ t n) (tT : ∀ n, t n ≤ T)
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, StateK (phiSpin l b) (siteK 1 (a n) (2 - t n)) (σ n)) {h : ℕ → Z4 → ℝ} {M : ℝ} (hh : ∀ n x, |h n x| ≤ M) {v : ℝ}
    (hv : Tendsto (fun n => a n ^ 6 * qa (GJ (nphi l (2 * b)) 1) (a n) (h n)) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (Phi4.Phi 1 (a n) (h n) φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-v / 2))) := by
  have hl := R.l_pos
  have T0 : 0 ≤ T := (t0 0).trans (tT 0)
  have d0 : ∀ n, (0 : ℝ × ℝ) ≤ (0, t n) := fun n => ⟨le_rfl, t0 n⟩
  have st : ∀ n, Phi4.IsState l (2 * b) 1 (0, t n) (a n) (σ n) := fun n => (phi_stateK hl fun x y => by simpa using siteK_cp 1 (t n) (a n) x y).1 (hσ n)
  have a1 := ha.eventually_le_const one_pos
  obtain ⟨Sig, S0, H⟩ := two_main R T0
  have K : ∀ ε, 0 < ε → ∀ᶠ n in atTop, TwoPt l (2 * b) Sig ε (a n) (σ n) := fun ε e0 => by
    obtain ⟨a₁, p, -, k⟩ := H ε e0
    filter_upwards [ha.eventually_le_const p] with n hn
    exact k _ _ (a0 n) hn (by rw [abs_of_nonneg (t0 n)]; exact tT n) _ (hσ n)
  have V : ∀ {h : ℕ → Z4 → ℝ} {M v : ℝ}, (∀ n x, |h n x| ≤ M) → Tendsto (fun n => a n ^ 6 * qa (GJ (nphi l (2 * b)) 1) (a n) (h n)) atTop (𝓝 v) →
      Tendsto (fun n => ∫ φ, Phi4.Phi 1 (a n) (h n) φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 v) := fun hh hv =>
    lim_of_near hv fun ε e0 => by filter_upwards [K ε e0, a1] with n k h1; exact var_pos R (a0 n) h1 (t0 n) (st n) k (hh n)
  set A := Z * _root_.FlatTriviality.greenCov 1 1 with hA
  have A0 : 0 < A := A_pos R
  have S := V (h := fun _ => 1) (M := 1) (fun n x => by simp) (qa_crit R ha a0 1)
  have Se : ∀ᶠ n in atTop, ∫ φ, Phi4.Phi 1 (a n) 1 φ ^ 2 ∂(σ n : Measure (Site → ℝ)) = Phi4.Sr l (2 * b) 1 (0, t n) (a n) := a1.mono fun n h1 => Phi4.S_eq (a0 n) h1 (d0 n) (st n)
  have S := S.congr' Se
  -- the bound (R) and the Gaussian limit
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l) (mu := 2 * b) (J := 1) (t := 0) (a := 1) hl le_rfl
  have rR : ∀ᶠ n in atTop, PhiR (Sig * (2 / A)).toNNReal l (2 * b) (a n) (0, t n) := by
    filter_upwards [K 1 one_pos, a1, (unit_lim R ha a0 hμ).eventually_const_lt (half_lt_self A0)] with n k h1 u
    refine phiR_of hl (a0 n) h1 (d0 n) (μ := μ) (σ := σ n) (by rw [R.crit]; exact hμ) (by rw [R.crit]; exact st n) fun x => ?_
    rw [R.crit, NNReal.coe_one]
    refine (resp_le S0 (a0 n) h1 k x).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right S0 ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ A0]; linarith
  have ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (t0 n) (sq_nonneg _)) (fun n => mul_le_mul_of_nonneg_right (tT n) (sq_nonneg _)) (by simpa using (ha.pow 2).const_mul T)
  have Tr := site_sphere_triv hl ha rR (phi_mass hl (2 * b)) ta
  rw [R.crit] at Tr
  have G := Phi4.phi_gauss Tr (Eventually.of_forall st) hh √A
  have Sp := S.eventually_const_lt A0
  have q : ∀ᶠ n in atTop, ∫ φ, (Phi4.Phi 1 (a n) (h n) φ / √(Phi4.Sr l (2 * b) 1 (0, t n) (a n))) ^ 2 ∂(σ n : Measure (Site → ℝ)) = (∫ φ, Phi4.Phi 1 (a n) (h n) φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / Phi4.Sr l (2 * b) 1 (0, t n) (a n) := by
    filter_upwards [Sp] with n p
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [div_pow, Real.sq_sqrt p.le])
  have C := chf_lim (ν := σ) (X := fun n φ => Phi4.Phi 1 (a n) (h n) φ / √(Phi4.Sr l (2 * b) 1 (0, t n) (a n))) (s := fun n => √(Phi4.Sr l (2 * b) 1 (0, t n) (a n))) (r := √A) (v := v)
    (Eventually.of_forall fun n => ((Phi4.Phi_meas (a0 n) (hh n)).div_const _).aestronglyMeasurable)
    (by
      filter_upwards [a1] with n h1
      have := (Phi4.tm_int (a0 n) h1 (d0 n) (st n) ((Phi4.tm_Phi (J := 1) (a0 n) (hh n)).pow 2)).div_const (√(Phi4.Sr l (2 * b) 1 (0, t n) (a n)) ^ 2)
      simpa only [div_pow] using this)
    ((Real.continuous_sqrt.tendsto _).comp S) (Real.sqrt_pos.2 A0)
    (by
      refine (V hh hv).congr' ?_
      filter_upwards [q, Sp] with n h1 h2
      rw [h1, Real.sq_sqrt h2.le, mul_div_cancel₀ _ h2.ne'])
    (by
      refine G.congr' ?_
      filter_upwards [q] with n h1
      rw [h1])
  refine C.congr' ?_
  filter_upwards [Sp] with n p
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 p).ne']

/-- **Gaussian limits for `-T ≤ t ≤ 0`**, for averages over the sphere. -/
theorem gauss_neg (R : RGFlat l (2 * b) Z) {T : ℝ} {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (t0 : ∀ n, t n ≤ 0) (tT : ∀ n, -T ≤ t n)
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, StateK (phiSpin l b) (siteK 1 (a n) (2 - t n)) (σ n)) (h : C(_root_.FlatTriviality.S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(Z * _root_.FlatTriviality.greenCov h h) / 2))) := by
  have hl := R.l_pos
  have T0 : 0 ≤ T := by linarith [t0 0, tT 0]
  have a1 := ha.eventually_le_const one_pos
  obtain ⟨Sig, S0, H⟩ := two_main R T0
  obtain ⟨M, hM⟩ := lat_bd h
  have V : Tendsto (fun n => a n ^ 6 * ∫ φ, sphField (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Z * _root_.FlatTriviality.greenCov h h)) :=
    lim_of_near (M := M) (qa_crit R ha a0 h) fun ε e0 => by
      obtain ⟨a₁, p, -, k⟩ := H ε e0
      filter_upwards [ha.eventually_le_const p, a1] with n hn h1
      exact var_neg R (a0 n) h1 (t0 n) (hσ n) (k _ _ (a0 n) hn (by rw [abs_of_nonpos (t0 n)]; linarith [tT n]) _ (hσ n)) (hM (a n))
  set A := Z * _root_.FlatTriviality.greenCov 1 1 with hA
  have A0 : 0 < A := A_pos R
  have cr : Critical (phiSpin l b) 1 := (_root_.FlatTriviality.crit_nphi hl b 1).2 (by rw [R.crit]; simp)
  have g := good_phi hl b
  obtain ⟨⟨μ, hμ⟩, -⟩ := (_root_.FlatTriviality.heavy_phi_site hl b).1.2.2.1 1 1 2 cr le_rfl
  have hμ' : Phi4.IsState l (2 * b) 1 0 1 μ := by simpa using _root_.FlatTriviality.state_phi hl b one_pos hμ
  have U := unit_lim R ha a0 hμ'
  have sq : SeqS (phiSpin l b) siteK 1 a (fun n => 2 - t n) (fun _ => μ) σ := ⟨cr, a0, ha, fun n => by linarith [t0 n], fun _ => hμ, hσ⟩
  obtain ⟨L, -, G⟩ := near_s le_site (seq_fix g (goodS_phi hl b) sq) h
  have ue : ∀ n, (a n ^ 3 * √(_root_.FlatTriviality.NS μ (a n))) ^ 2 = unitS 1 (a n) μ := fun n => by
    unfold _root_.FlatTriviality.NS unitS
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; ring
  have up := U.eventually_const_lt A0
  have Np : ∀ᶠ n in atTop, 0 < _root_.FlatTriviality.NS μ (a n) := up.mono fun n h => by
    unfold unitS at h
    exact pos_of_mul_pos_right h (by have := a0 n; positivity)
  have s1 : Tendsto (fun n => a n ^ 3 * √(_root_.FlatTriviality.NS μ (a n))) atTop (𝓝 √A) := by
    refine ((Real.continuous_sqrt.tendsto _).comp U).congr fun n => ?_
    simp only [Function.comp, ← ue]
    exact Real.sqrt_sq (by have := a0 n; positivity)
  have e : ∀ᶠ n in atTop, ∀ φ, a n ^ 3 * √(_root_.FlatTriviality.NS μ (a n)) * _root_.FlatTriviality.sphT μ (a n) h φ = a n ^ 3 * sphField (a n) h φ := Np.mono fun n p φ => by
    unfold _root_.FlatTriviality.sphT
    have := (Real.sqrt_pos.2 p).ne'
    unfold _root_.FlatTriviality.NS at this ⊢
    field_simp
  have C := chf_lim (ν := σ) (X := fun n => _root_.FlatTriviality.sphT μ (a n) h) (s := fun n => a n ^ 3 * √(_root_.FlatTriviality.NS μ (a n))) (r := √A) (v := Z * _root_.FlatTriviality.greenCov h h)
    (L.mono fun n k => by rw [_root_.FlatTriviality.sphT_ser]; exact k.meas) (L.mono fun n k => by simp only [_root_.FlatTriviality.sphT_ser]; exact k.int) s1 (Real.sqrt_pos.2 A0)
    (by
      refine V.congr' (e.mono fun n k => ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [← mul_pow, k]; ring)
    (G √A)
  refine C.congr' (e.mono fun n k => ?_)
  simp only [k]

end DSTriviality.Small
