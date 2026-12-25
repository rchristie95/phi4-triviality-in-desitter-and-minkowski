module

public import DSTriviality.RegionLaw

/-!
# The average of a light field, for all regions that contain a large cube
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma Lf_smul (J a : ℝ) (V : Finset Site) (c : ℝ) (ρ φ : Site → ℝ) : Lf J a V (fun x => c * ρ x) φ = c * Lf J a V ρ φ := by
  unfold Lf; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma Lf_sub (J a : ℝ) (V : Finset Site) (ρ ρ' φ : Site → ℝ) : Lf J a V (fun x => ρ x - ρ' x) φ = Lf J a V ρ φ - Lf J a V ρ' φ := by
  unfold Lf; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma Lf_add (J a : ℝ) (V : Finset Site) (ρ ρ' φ : Site → ℝ) : Lf J a V (fun x => ρ x + ρ' x) φ = Lf J a V ρ φ + Lf J a V ρ' φ := by
  unfold Lf; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `∫` over a part. -/
lemma Lf_in (J a : ℝ) {U V : Finset Site} (h : U ⊆ V) (ρ φ : Site → ℝ) : Lf J a U ρ φ = Lf J a V (fun x => if x ∈ U then ρ x else 0) φ := by
  unfold Lf
  rw [← Finset.sum_subset h (f := fun x => vS a x * ((if x ∈ U then ρ x else 0) * chiL J a φ x)) fun x _ hx => by rw [ite_eq_right hx]; ring]
  exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]

lemma avgL_Lf (l J a : ℝ) (V : Finset Site) (φ : Site → ℝ) : avgL l J a V φ = √√(lamL l J) / volL a V * Lf J a V (fun _ => 1) φ := by
  unfold avgL Lf vS chiL
  simp only [one_mul]; ring

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a)
include hl J0 a0

/-- The average in the model of a region. -/
lemma Lf_lin (V : Finset Z4) (ρ : Site → ℝ) (χ : V → ℝ) : Lf J a V ρ (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) = Src.lin (fun x : V => ms a x.1 * ρ x.1) χ := by
  rw [Lf_all hl J0 a0 (Finset.Subset.refl V)]
  exact congrArg (fun k => Src.lin k χ) (funext fun x => ite_eq_left x.2)

lemma lin_sm (V : Finset Z4) (x : V) : 0 < lS l J.toNNReal * ms a x.1 := by
  refine mul_pos ?_ (ms_pos a0 x.1)
  have : (0 : ℝ) < J.toNNReal := by exact_mod_cast Real.toNNReal_pos.2 J0
  unfold lS; positivity

lemma all_nn (V : Finset Z4) {A : ℝ} (A0 : 0 ≤ A) : EntryNonneg (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) := fun x y => by
  rw [Matrix.add_apply, Matrix.diagonal_apply]
  refine add_nonneg (JS_nn _ a0.le _ x y) ?_
  split_ifs; exacts [mul_nonneg A0 (ms_pos a0 x.1).le, le_rfl]

lemma site_cos (V : Finset Z4) (A : ℝ) (ρ ρ' : Site → ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    |gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.cos (Lf J a V ρ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => Real.cos (Lf J a V ρ' φ)|
      ≤ gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V (fun x => ρ x - ρ' x) φ ^ 2) / δ + δ := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have h := cos_close (b := bS (2 * b) J.toNNReal a V) (lin_sm hl J0 a0 V) (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) (fun x : V => ms a x.1 * ρ x.1) (fun x : V => ms a x.1 * ρ' x.1) δ0
  have e : (fun x : V => ms a x.1 * ρ x.1) - (fun x : V => ms a x.1 * ρ' x.1) = fun x : V => ms a x.1 * (ρ x.1 - ρ' x.1) := by ext x; simp only [Pi.sub_apply]; ring
  rwa [e] at h

lemma site_sin (V : Finset Z4) (A : ℝ) (ρ : Site → ℝ) : gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.sin (Lf J a V ρ φ)) = 0 := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  refine avg_odd _ _ _ fun φ => ?_
  have : ∀ h : V → ℝ, Src.lin h (-φ) = -Src.lin h φ := fun h => by unfold Src.lin; simp
  rw [this, Real.sin_neg]

lemma site_exp (V : Finset Z4) {A : ℝ} (A0 : 0 ≤ A) {ρ : Site → ℝ} (h0 : ∀ x, 0 ≤ ρ x) {c : ℝ} (c0 : 0 ≤ c) :
    1 ≤ gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (c * |Lf J a V ρ φ|)) ∧
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (c * |Lf J a V ρ φ|)) ≤ 2 * Real.exp (c ^ 2 * gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => Lf J a V ρ φ ^ 2) := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have P := lin_sm hl J0 a0 V
  refine ⟨?_, gauss_abs P (all_nn hl J0 a0 V A0) (fun x => mul_nonneg (ms_pos a0 x.1).le (h0 _)) c0⟩
  rw [← avg_one (b := bS (2 * b) J.toNNReal a V) P (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1)]
  exact avg_mono' P _ (.const 1) (tame_expl _ c) fun φ => Real.one_le_exp (mul_nonneg c0 (abs_nonneg _))

lemma site_two (V : Finset Z4) (A : ℝ) (ρ ρ' : Site → ℝ) : gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V (fun x => ρ x + ρ' x) φ ^ 2)
    ≤ 2 * gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V ρ φ ^ 2) + 2 * gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V ρ' φ ^ 2) := by
  simp only [Lf_add]
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have P := lin_sm hl J0 a0 V
  have t : ∀ h : V → ℝ, Tame fun φ => 2 * Src.lin h φ ^ 2 := fun h => (Tame.const _).mul (tame_npow P (tame_ln h) 2)
  rw [← avg_smul', ← avg_smul', ← avg_add' P _ (t _) (t _)]
  refine avg_mono' P _ (tame_npow P ((tame_ln _).add (tame_ln _)) 2) ((t _).add (t _)) fun φ => ?_
  nlinarith [sq_nonneg (Src.lin (fun x : V => ms a x.1 * ρ x.1) φ - Src.lin (fun x : V => ms a x.1 * ρ' x.1) φ)]

lemma site_sq (V : Finset Z4) (A : ℝ) (F : (Site → ℝ) → ℝ) : 0 ≤ gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => F φ ^ 2 := by
  rw [to_all hl J0 a0]; exact avg_nonneg' (lin_sm hl J0 a0 V) _ fun φ => sq_nonneg _

omit J0 a0 in
/-- The law of a function of the field. -/
lemma site_law (V : Finset Z4) (K : Site → Site → ℝ) {Y : (Site → ℝ) → ℝ} (hY : Measurable Y) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ g : ℝ → ℝ, Measurable g → ∫ y, g y ∂(μ : Measure ℝ) = gibbsK (phiSpin l b) K V fun φ => g (Y φ) := by
  refine ⟨(Dom.law (nphi_law (mu := 2 * b) hl) K V).map Y, fun g hg => ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, integral_map hY.aemeasurable hg.aestronglyMeasurable, ← (good_phi hl b).same.1]
  exact Dom.law_ev _ _ (F := fun φ => g (Y φ)) (hg.comp hY)

end one

lemma Lf_meas (J a : ℝ) (V : Finset Site) (ρ : Site → ℝ) : Measurable (Lf J a V ρ) := by
  unfold Lf chiL; fun_prop

/-- **From the characteristic function of the average to all test functions**, when the second moments are bounded. -/
theorem law_of_cos {l b J a m : ℕ → ℝ} (hl : ∀ n, 0 < l n) (J0 : ∀ n, 0 < J n) (a0 : ∀ n, 0 < a n) {Λ : ℕ → Finset Site} (hm : ∀ᶠ n in atTop, m n ≤ 2 ∧ 0 < volL (a n) (Λ n)) {κ : ℝ}
    (h2 : ∃ K : ℝ, ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) ≤ K)
    (cosY : ∀ r : ℝ, Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) fun φ => Real.cos (r * avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ fun y => Real.cos (r * y))))
    {f : ℝ → ℝ} (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) :
    Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ f)) := by
  obtain ⟨K2, Y2⟩ := h2
  set A : ℕ → ℝ := fun n => 2 - m n with hA
  have mA : ∀ n, m n = 2 - A n := fun n => by simp only [hA]; ring
  simp only [mA] at cosY Y2 ⊢
  set c' : ℕ → ℝ := fun n => √√(lamL (l n) (J n)) / volL (a n) (Λ n) with hc'
  have ee : ∀ (r : ℝ) n φ, r * avgL (l n) (J n) (a n) (Λ n) φ = Lf (J n) (a n) (Λ n) (fun _ => r * c' n) φ := fun r n φ => by
    rw [avgL_Lf, ← mul_assoc, ← Lf_smul]; simp only [mul_one]; rfl
  have ms' : ∀ n, Measurable (avgL (l n) (J n) (a n) (Λ n)) := fun n => by
    have : avgL (l n) (J n) (a n) (Λ n) = fun φ => √√(lamL (l n) (J n)) / volL (a n) (Λ n) * Lf (J n) (a n) (Λ n) (fun _ => 1) φ := funext fun φ => avgL_Lf _ _ _ _ _
    rw [this]; exact (Lf_meas _ _ _ _).const_mul _
  choose μ hμ using fun n => site_law (b := b n) (hl n) (Λ n) (siteK (J n) (a n) (2 - A n)) (ms' n)
  have sin0 : ∀ r : ℝ, ∫ y, Real.sin (r * y) ∂muL κ = 0 := fun r => by
    have h : ∫ y, Real.sin (r * y) * quartL κ y = 0 := by
      have e := integral_neg_eq_self (fun y => Real.sin (r * y) * quartL κ y) volume
      have o : ∀ y, Real.sin (r * -y) * quartL κ (-y) = -(Real.sin (r * y) * quartL κ y) := fun y => by
        have : quartL κ (-y) = quartL κ y := by unfold quartL; congr 2; ring
        rw [this, mul_neg, Real.sin_neg, neg_mul]
      simp only [o, integral_neg] at e
      linarith
    rw [muL_int]; unfold meanL; rw [h, zero_div]
  have wk : Tendsto μ atTop (𝓝 (⟨muL κ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    refine wk_trig (fun r => ?_) fun r => ?_
    · change Tendsto _ _ (𝓝 (∫ y, Real.cos (r * y) ∂muL κ))
      rw [muL_int]
      exact (cosY r).congr fun n => (hμ n _ (by fun_prop)).symm
    · change Tendsto _ _ (𝓝 (∫ y, Real.sin (r * y) ∂muL κ))
      rw [sin0]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hμ n _ (by fun_prop)]
      simp only [ee]
      exact (site_sin (hl n) (J0 n) (a0 n) _ _ _).symm
  obtain ⟨Cf, cf', hf⟩ := hf
  have fin := wk_exp wk (fun q => ?_) (fun q => muL_exp κ q) cf hf
  · change Tendsto _ _ (𝓝 (∫ y, f y ∂muL κ)) at fin
    rw [muL_int] at fin
    exact fin.congr fun n => hμ n _ cf.measurable
  · refine ⟨2 * Real.exp (|q| ^ 2 * K2), ?_⟩
    filter_upwards [hm, Y2] with n h0 h1
    have cn : 0 ≤ c' n := div_nonneg (Real.sqrt_nonneg _) h0.2.le
    have k := site_exp (b := b n) (hl n) (J0 n) (a0 n) (Λ n) (A := A n) (by change 0 ≤ 2 - m n; linarith [h0.1]) (ρ := fun _ => 1 * c' n) (fun _ => by rw [one_mul]; exact cn) (abs_nonneg q)
    have e1 : ∀ φ, Lf (J n) (a n) (Λ n) (fun _ => 1 * c' n) φ = avgL (l n) (J n) (a n) (Λ n) φ := fun φ => (ee 1 n φ).symm.trans (one_mul _)
    simp only [e1] at k
    have i1 := hμ n (fun y => Real.exp (|q| * |y|)) (by fun_prop)
    have int : Integrable (fun y : ℝ => Real.exp (|q| * |y|)) (μ n : Measure ℝ) := Integrable.of_integral_ne_zero (by rw [i1]; linarith [k.1])
    have le : ∀ y : ℝ, Real.exp (q * |y|) ≤ Real.exp (|q| * |y|) := fun y => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self q) (abs_nonneg y))
    have int2 : Integrable (fun y : ℝ => Real.exp (q * |y|)) (μ n : Measure ℝ) := int.mono' (by fun_prop) (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact le y)
    refine ⟨int2, (integral_mono int2 int le).trans ?_⟩
    rw [i1]
    exact k.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) zero_le_two)

/-- A cube in the sequence, large enough. -/
structure BigCube (l J a : ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  one : ∀ n, 1 ≤ N n
  big : Tendsto (fun n => 1 / (lamL (l n) (J n) * (a n ^ 2 * N n))) atTop (𝓝 0)

/-- What is used of a sequence of models, cubes and offsets `A = 2 - M²`: the field is light, the cubes exhaust the sphere, and the regions that contain the cube are controlled by `Rgn`. -/
structure CubeSeq (l b J a A : ℕ → ℝ) (N : ℕ → ℕ) (R : ℝ) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  lam : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0)
  grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → x ∈ cube (N n)
  R0 : 0 < R
  rgn : ∀ᶠ n in atTop, 0 ≤ A n ∧ Rgn R (l n) (b n) (J n) (a n) (A n)

/-- The case `λ log² → 0`. -/
lemma cube_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) {A : ℕ → ℝ} (At : Tendsto A atTop (𝓝 2)) : ∃ R, CubeSeq l b J a A N R := by
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨R, a₀, R0, a00, a01, H⟩ := region I
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => by have := s.quartic n; have := J0 n; unfold lamL; positivity
  refine ⟨R, s.quartic, s.crit, s.pos, s.lim, ?_, s.grow, R0, ?_⟩
  · refine squeeze_zero (fun n => (L0 n).le) (fun n => ?_) (by simpa using s.small.const_mul 4)
    have q0 : 0 ≤ l n / J n ^ 2 := div_nonneg (s.quartic n).le (sq_nonneg _)
    have x1 : 1 ≤ (1 + Real.log (1 + (N n : ℝ))) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    have : lamL (l n) (J n) = 4 * (l n / J n ^ 2) := by unfold lamL; ring
    rw [this]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right q0 x1) (by norm_num)
  · filter_upwards [s.lim.eventually_le_const a00, At.eventually_const_le (by norm_num : (0:ℝ) < 2), At.eventually_le_const (by norm_num : (2:ℝ) < 3)] with n h1 h2 h3
    exact ⟨h2, H (s.quartic n) (s.crit n) (s.pos n) h1 h2 h3⟩

/-- **The transfer to larger regions**, for the average. -/
theorem mean_core {l b J a A : ℕ → ℝ} {N : ℕ → ℕ} {R : ℝ} (s : CubeSeq l b J a A N R) (B : BigCube l J a N) {κ : ℝ}
    (law : ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f)))
    {Λ : ℕ → Finset Site} (sub : ∀ n, cube (N n) ⊆ Λ n) {f : ℝ → ℝ} (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) :
    Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ f)) := by
  have I0 := I4_pos
  have R0 := s.R0
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have hl := s.quartic
  have a0 := s.pos
  set L : ℕ → ℝ := fun n => lamL (l n) (J n) with hL
  have L0 : ∀ n, 0 < L n := fun n => by have := hl n; have := J0 n; simp only [hL]; unfold lamL; positivity
  have Lt : Tendsto L atTop (𝓝 0) := s.lam
  -- volumes
  set v : ℕ → ℝ := fun n => volL (a n) (cube (N n)) with hv
  set v' : ℕ → ℝ := fun n => volL (a n) (Λ n) with hv'
  have ve : ∀ n (V : Finset Site), volL (a n) V = ∑ x ∈ V, ms (a n) x := fun n V => by unfold volL; simp only [ms_cf]
  have vlim : ∀ Λ : ℕ → Finset Site, (∀ n, cube (N n) ⊆ Λ n) → Tendsto (fun n => volL (a n) (Λ n)) atTop (𝓝 I4) := fun Λ sub => by
    refine Metric.tendsto_nhds.2 fun η η0 => ?_
    obtain ⟨r, a₁, r0, a10, -, hh⟩ := vol_ev (half_pos η0)
    have g := s.grow r
    filter_upwards [g, s.lim.eventually_le_const a10] with n g1 g2
    have k := hh (a n) (a0 n) g2 (Λ n)
    have k2 := k.2 fun x hx => sub n (g1 x fun i => by
      rw [abs_mul, abs_of_pos (a0 n)]
      have : |(x i : ℝ)| ≤ nrm x := by
        have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
        rwa [Nat.cast_natAbs, Int.cast_abs] at h
      exact (mul_le_mul_of_nonneg_left this (a0 n).le).trans hx)
    rw [ve, Real.dist_eq, abs_lt]; constructor <;> linarith [k.1]
  have vt : Tendsto v atTop (𝓝 I4) := vlim _ fun n => Finset.Subset.refl _
  have vt' : Tendsto v' atTop (𝓝 I4) := vlim Λ sub
  have rest : ∀ n, ∑ x ∈ Λ n \ zb (N n), ms (a n) x = v' n - v n := fun n => by
    simp only [hv, hv', ve]
    have h : zb (N n) ⊆ Λ n := sub n
    exact Finset.sum_sdiff_eq_sub h
  have dt : Tendsto (fun n => v' n - v n) atTop (𝓝 0) := by simpa using vt'.sub vt
  -- the second moment in the cube
  set S : ℕ → ℝ := fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2 with hS
  set σ := meanL κ fun y => y ^ 2 with hσ
  have St : Tendsto S atTop (𝓝 σ) := law (fun y => y ^ 2) (by fun_prop) ⟨2, 1, fun y => by
    have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
    rw [abs_of_nonneg (sq_nonneg y), one_mul, ← sq_abs]; nlinarith [abs_nonneg y]⟩
  set T : ℕ → ℝ := fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Lf (J n) (a n) (cube (N n)) (fun _ => 1) φ ^ 2 with hT
  have smul : ∀ n (V : Finset Site) (c : ℝ) (F : (Site → ℝ) → ℝ), gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) V (fun φ => c * F φ) = c * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) V F := fun n V c F => by
    rw [to_all (hl n) (J0 n) (a0 n), to_all (hl n) (J0 n) (a0 n), avg_smul']
  have ST : ∀ n, S n = √(L n) / v n ^ 2 * T n := fun n => by
    simp only [hS, hT, ← smul]
    congr 1; ext φ
    rw [avgL_Lf, mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have σ0 : 0 < σ := by rw [hσ, meanL_eq]; exact qav_pos I0 _
  set C1 := (I4 + 1) ^ 2 * (σ + 1) + 1 with hC1
  have C10 : 0 < C1 := by positivity
  have ev0 : ∀ᶠ n in atTop, Rgn R (l n) (b n) (J n) (a n) (A n) ∧ L n ≤ 1 ∧ 0 ≤ A n ∧ 0 ≤ A n ∧ I4 / 2 ≤ v n ∧ v n ≤ I4 + 1 ∧ I4 / 2 ≤ v' n ∧ S n ≤ σ + 1 := by
    filter_upwards [s.rgn, Lt.eventually_le_const one_pos, vt.eventually_const_le (half_lt_self I0),
      vt.eventually_le_const (by linarith : I4 < I4 + 1), vt'.eventually_const_le (half_lt_self I0), St.eventually_le_const (by linarith : σ < σ + 1)] with n h1 h2 h5 h6 h7 h8
    exact ⟨h1.2, h2, h1.1, h1.1, h5, h6, h7, h8⟩
  have Tb : ∀ᶠ n in atTop, √(L n) * (1 + T n) ≤ C1 ∧ 0 ≤ T n := by
    filter_upwards [ev0] with n ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have v0 : 0 < v n := by linarith
    have s0 := Real.sqrt_pos.2 (L0 n)
    have s1 : √(L n) ≤ 1 := Real.sqrt_le_one.2 h2
    have e : √(L n) * T n = v n ^ 2 * S n := by rw [ST]; field_simp
    have T0 : 0 ≤ T n := by
      simp only [hT, to_all (hl n) (J0 n) (a0 n)]
      exact avg_nonneg' (lin_sm (hl n) (J0 n) (a0 n) _) _ fun φ => sq_nonneg _
    have : v n ^ 2 * S n ≤ (I4 + 1) ^ 2 * (σ + 1) := mul_le_mul (pow_le_pow_left₀ v0.le h6 2) h8 (by rw [ST]; positivity) (by positivity)
    exact ⟨by rw [mul_add, mul_one, e]; linarith, T0⟩
  -- the size of the coupling between the cube and the rest
  set β : ℕ → ℝ := fun n => R / (a n ^ 2 * N n) with hβ
  have aN : ∀ n, 0 < a n ^ 2 * N n := fun n => mul_pos (pow_pos (a0 n) 2) (by exact_mod_cast B.one n)
  have β0 : ∀ n, 0 < β n := fun n => div_pos R0 (aN n)
  have bT : Tendsto (fun n => β n * (1 + T n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (β0 n).le (sq_nonneg _)) (Tb.mono fun n h => ?_) (by simpa using B.big.const_mul (R * C1 ^ 2))
    have k := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by linarith [h.2])) h.1 2
    rw [mul_pow, Real.sq_sqrt (L0 n).le] at k
    have := aN n; have l1 := L0 n
    calc β n * (1 + T n) ^ 2 = R / (L n * (a n ^ 2 * N n)) * (L n * (1 + T n) ^ 2) := by simp only [hβ]; field_simp
      _ ≤ R / (L n * (a n ^ 2 * N n)) * C1 ^ 2 := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by simp only [hL]; ring
  -- what `region` says
  have ev1 : ∀ᶠ n in atTop, R * (v' n - v n) ≤ 1 ∧ β n * (1 + T n) ≤ 1 := by
    have t1 : Tendsto (fun n => R * (v' n - v n)) atTop (𝓝 0) := by simpa using dt.const_mul R
    filter_upwards [t1.eventually_le_const one_pos, bT.eventually_le_const one_pos, Tb] with n h1 h2 h3
    refine ⟨h1, le_trans (mul_le_mul_of_nonneg_left ?_ (β0 n).le) h2⟩
    nlinarith [h3.2]
  have reg := fun n (h0 : Rgn R (l n) (b n) (J n) (a n) (A n) ∧ L n ≤ 1 ∧ 0 ≤ A n ∧ 0 ≤ A n ∧ I4 / 2 ≤ v n ∧ v n ≤ I4 + 1 ∧ I4 / 2 ≤ v' n ∧ S n ≤ σ + 1) (h1 : R * (v' n - v n) ≤ 1 ∧ β n * (1 + T n) ≤ 1) =>
    h0.1 (T := T n) (v := v' n - v n) (B.one n) (sub n) (rest n).le h1.1 le_rfl h1.2
  -- second moments in the region
  set c : ℕ → ℝ := fun n => √√(L n) / v n with hc
  set c' : ℕ → ℝ := fun n => √√(L n) / v' n with hc'
  set K2 := R * C1 * (2 / I4) ^ 2 with hK2
  have csq : ∀ n (w : ℝ), I4 / 2 ≤ w → (√√(L n) / w) ^ 2 ≤ √(L n) * (2 / I4) ^ 2 := fun n w hw => by
    have w0 : 0 < w := by linarith
    rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (Real.sqrt_nonneg _)
    rw [inv_le_comm₀ w0 (by positivity), inv_div]; exact hw
  have Y2 : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) ≤ K2 := by
    filter_upwards [ev0, ev1, Tb] with n h0 h1 h2
    have := (reg n h0 h1).1 (fun _ => 1) fun _ => by simp
    have e : gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = c' n ^ 2 * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) fun φ => Lf (J n) (a n) (Λ n) (fun _ => 1) φ ^ 2 := by
      rw [← smul]; congr 1; ext φ; rw [avgL_Lf, mul_pow]
    rw [e]
    have T1 : 0 ≤ R * (1 + T n) := mul_nonneg R0.le (by linarith [h2.2])
    calc _ ≤ √(L n) * (2 / I4) ^ 2 * (R * (1 + T n)) := (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (csq n _ h0.2.2.2.2.2.2.1) T1)
      _ = R * (2 / I4) ^ 2 * (√(L n) * (1 + T n)) := by ring
      _ ≤ R * (2 / I4) ^ 2 * C1 := mul_le_mul_of_nonneg_left h2.1 (by positivity)
      _ = K2 := by rw [hK2]; ring
  -- the average over the region and over the cube
  set D : ℕ → ℝ := fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) fun φ => Lf (J n) (a n) (Λ n) (fun x => c' n - if x ∈ cube (N n) then c n else 0) φ ^ 2 with hD
  have Dt : Tendsto D atTop (𝓝 0) := by
    have t : Tendsto (fun n => 2 * (R * C1 * (1 / v' n - 1 / v n) ^ 2) + 2 * (K2 * (v' n - v n))) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n => 1 / v' n - 1 / v n) atTop (𝓝 0) := by simpa using ((tendsto_const_nhds (x := (1:ℝ))).div vt' I0.ne').sub ((tendsto_const_nhds (x := (1:ℝ))).div vt I0.ne')
      have := (((t1.pow 2).const_mul (R * C1)).const_mul 2).add ((dt.const_mul K2).const_mul 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => site_sq (hl n) (J0 n) (a0 n) _ _ _) ?_ t
    filter_upwards [ev0, ev1, Tb] with n h0 h1 h2
    obtain ⟨r1, -, r2, -⟩ := reg n h0 h1
    have r1 := r1 (fun _ => 1) fun _ => by simp
    have r2 := r2 (fun _ => 1) fun _ => by simp
    have T1 : 0 ≤ 1 + T n := by linarith [h2.2]
    have dv : 0 ≤ v' n - v n := by rw [← rest]; exact Finset.sum_nonneg fun x _ => (ms_pos (a0 n) x).le
    have e : (fun x => c' n - if x ∈ cube (N n) then c n else 0) = fun x => (c' n - c n) * 1 + c n * (if x ∈ cube (N n) then 0 else 1) := by
      ext x; split_ifs <;> ring
    have k := site_two (b := b n) (hl n) (J0 n) (a0 n) (Λ n) (A n) (fun _ => (c' n - c n) * 1) fun x => c n * (if x ∈ cube (N n) then 0 else 1)
    simp only [Lf_smul, mul_pow, smul] at k
    have e2 : ∀ φ, Lf (J n) (a n) (Λ n \ zb (N n)) (fun _ => 1) φ = Lf (J n) (a n) (Λ n) (fun x => if x ∈ cube (N n) then 0 else 1) φ := fun φ => by
      rw [Lf_in _ _ Finset.sdiff_subset]
      unfold Lf
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 2
      simp only [Finset.mem_sdiff, hx, true_and]
      by_cases k : x ∈ zb (N n)
      · have k' : x ∈ cube (N n) := k
        simp [k, k']
      · have k' : x ∉ cube (N n) := k
        simp [k, k']
    simp only [e2] at r2
    simp only [hD, e]
    refine k.trans ?_
    have s0 := Real.sqrt_nonneg (L n)
    have c1 : (c' n - c n) ^ 2 = √(L n) * (1 / v' n - 1 / v n) ^ 2 := by
      simp only [hc, hc']
      rw [show √√(L n) / v' n - √√(L n) / v n = √√(L n) * (1 / v' n - 1 / v n) by ring, mul_pow, Real.sq_sqrt s0]
    have b1 : (c' n - c n) ^ 2 * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Lf (J n) (a n) (Λ n) (fun _ => 1) φ ^ 2) ≤ R * C1 * (1 / v' n - 1 / v n) ^ 2 := by
      calc _ ≤ √(L n) * (1 / v' n - 1 / v n) ^ 2 * (R * (1 + T n)) := by rw [c1]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
        _ = R * (1 / v' n - 1 / v n) ^ 2 * (√(L n) * (1 + T n)) := by ring
        _ ≤ R * (1 / v' n - 1 / v n) ^ 2 * C1 := mul_le_mul_of_nonneg_left h2.1 (by positivity)
        _ = _ := by ring
    have b2 : c n ^ 2 * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Lf (J n) (a n) (Λ n) (fun x => if x ∈ cube (N n) then 0 else 1) φ ^ 2) ≤ K2 * (v' n - v n) := by
      calc _ ≤ √(L n) * (2 / I4) ^ 2 * (R * (v' n - v n) * (1 + T n)) := (mul_le_mul_of_nonneg_left r2 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (csq n _ h0.2.2.2.2.1) (by positivity))
        _ = R * (v' n - v n) * (2 / I4) ^ 2 * (√(L n) * (1 + T n)) := by ring
        _ ≤ R * (v' n - v n) * (2 / I4) ^ 2 * C1 := mul_le_mul_of_nonneg_left h2.1 (by positivity)
        _ = _ := by rw [hK2]; ring
    linarith
  have cosY : ∀ r : ℝ, Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) fun φ => Real.cos (r * avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ fun y => Real.cos (r * y))) := by
    intro r
    have w := law (fun y => Real.cos (r * y)) (by fun_prop) ⟨1, 0, fun y => by simpa using Real.abs_cos_le_one _⟩
    -- the cube in the region
    have d1 : Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Real.cos (Lf (J n) (a n) (Λ n) (fun x => r * if x ∈ cube (N n) then c n else 0) φ))
        - gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Real.cos (r * avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 0) := by
      have g := law (fun y => Real.exp (|r| * y)) (by fun_prop) ⟨1, |r|, fun y => by
        rw [abs_of_pos (Real.exp_pos _), one_mul]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self y) (abs_nonneg r))⟩
      have x : Tendsto (fun n => Real.exp (r ^ 2 * (2 / I4) ^ 2 * (β n * (1 + T n) ^ 2)) - 1) atTop (𝓝 0) := by
        have := (Real.continuous_exp.tendsto _).comp (bT.const_mul (r ^ 2 * (2 / I4) ^ 2))
        rw [mul_zero, Real.exp_zero] at this
        simpa using this.sub_const 1
      refine squeeze_zero_norm' ?_ (by simpa using x.mul g)
      filter_upwards [ev0, ev1, Tb] with n h0 h1 h2
      have v0 : 0 < v n := by linarith [h0.2.2.2.2.1]
      have cn : 0 ≤ c n := div_nonneg (Real.sqrt_nonneg _) v0.le
      have q := ((reg n h0 h1).2.2.2 (|r| * c n) (by positivity) _ rfl).2 (fun _ => r * c n) fun x _ => by rw [abs_mul, abs_of_nonneg cn]
      have q := q.1
      have e1 : ∀ φ, Lf (J n) (a n) (zb (N n)) (fun _ => r * c n) φ = Lf (J n) (a n) (Λ n) (fun x => r * if x ∈ cube (N n) then c n else 0) φ := fun φ => by
        rw [Lf_in _ _ (show zb (N n) ⊆ Λ n from sub n)]
        congr 1; ext x
        change (if x ∈ cube (N n) then r * c n else 0) = _
        split_ifs <;> ring
      have e2 : ∀ (t : ℝ) φ, t * avgL (l n) (J n) (a n) (cube (N n)) φ = t * c n * Lf (J n) (a n) (cube (N n)) (fun _ => 1) φ := fun t φ => by rw [avgL_Lf]; ring
      have e3 : ∀ φ, Lf (J n) (a n) (zb (N n)) (fun _ => r * c n) φ = r * avgL (l n) (J n) (a n) (cube (N n)) φ := fun φ => by
        rw [e2, ← Lf_smul]; simp only [mul_one]; rfl
      rw [Real.norm_eq_abs]
      have q' : |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Real.cos (Lf (J n) (a n) (zb (N n)) (fun _ => r * c n) φ)) - gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Real.cos (Lf (J n) (a n) (zb (N n)) (fun _ => r * c n) φ)|
          ≤ (Real.exp ((|r| * c n) ^ 2 * β n * (1 + T n) ^ 2) - 1) * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Real.exp (|r| * avgL (l n) (J n) (a n) (cube (N n)) φ) := by
        simp only [e2 |r|]; exact q
      have q2 : |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Real.cos (Lf (J n) (a n) (Λ n) (fun x => r * if x ∈ cube (N n) then c n else 0) φ)) - gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Real.cos (r * avgL (l n) (J n) (a n) (cube (N n)) φ)|
          ≤ (Real.exp ((|r| * c n) ^ 2 * β n * (1 + T n) ^ 2) - 1) * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Real.exp (|r| * avgL (l n) (J n) (a n) (cube (N n)) φ) := by
        simp only [← e1, ← e3]; exact q'
      refine q2.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) ?_)
      · have c2 := csq n _ h0.2.2.2.2.1
        have s1 : √(L n) ≤ 1 := Real.sqrt_le_one.2 h0.2.1
        have c3 : c n ^ 2 ≤ (2 / I4) ^ 2 := c2.trans (mul_le_of_le_one_left (sq_nonneg _) s1)
        rw [mul_pow, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c3 (sq_nonneg r)) (mul_nonneg (β0 n).le (sq_nonneg _))
      · rw [to_all (hl n) (J0 n) (a0 n)]; exact avg_nonneg' (lin_sm (hl n) (J0 n) (a0 n) _) _ fun φ => (Real.exp_pos _).le
    -- the average over the region
    have d2 : Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Real.cos (r * avgL (l n) (J n) (a n) (Λ n) φ))
        - gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (Λ n) (fun φ => Real.cos (Lf (J n) (a n) (Λ n) (fun x => r * if x ∈ cube (N n) then c n else 0) φ))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
      have t := (Dt.const_mul (r ^ 2)).div_const (ε / 2)
      rw [mul_zero, zero_div] at t
      filter_upwards [t.eventually_lt_const (half_pos ε0)] with n hn
      have k := site_cos (b := b n) (hl n) (J0 n) (a0 n) (Λ n) (A n) (fun _ => r * c' n) (fun x => r * if x ∈ cube (N n) then c n else 0) (half_pos ε0)
      have e1 : ∀ φ, r * avgL (l n) (J n) (a n) (Λ n) φ = Lf (J n) (a n) (Λ n) (fun _ => r * c' n) φ := fun φ => by
        rw [avgL_Lf, ← mul_assoc, ← Lf_smul]; simp only [mul_one]; rfl
      have e2 : ∀ φ, Lf (J n) (a n) (Λ n) (fun x => r * c' n - r * if x ∈ cube (N n) then c n else 0) φ ^ 2 = r ^ 2 * Lf (J n) (a n) (Λ n) (fun x => c' n - if x ∈ cube (N n) then c n else 0) φ ^ 2 := fun φ => by
        rw [← mul_pow, ← Lf_smul]; simp only [mul_sub]
      simp only [e2, smul] at k
      rw [Real.dist_0_eq_abs]
      simp only [e1]
      refine k.trans_lt ?_
      change r ^ 2 * D n / (ε / 2) + ε / 2 < ε
      linarith
    have := (d2.add d1).add w
    rw [add_zero, zero_add] at this
    exact this.congr fun n => by ring
  refine law_of_cos hl J0 a0 (m := fun n => 2 - A n) ?_ ⟨K2, Y2⟩ cosY cf hf
  filter_upwards [ev0] with n h0
  exact ⟨by linarith [h0.2.2.1], by linarith [h0.2.2.2.2.2.2.1]⟩

/-- **The transfer to larger regions**, for the average. -/
theorem mean_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {κ : ℝ}
    (law : ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f)))
    {Λ : ℕ → Finset Site} (sub : ∀ n, cube (N n) ⊆ Λ n) {f : ℝ → ℝ} (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) :
    Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ f)) := by
  obtain ⟨R, S⟩ := cube_seq s (A := fun n => 2 - m n) (by simpa using m0.const_sub 2)
  have := mean_core S B (κ := κ) (by simpa only [sub_sub_cancel] using law) sub cf hf
  simpa only [sub_sub_cancel] using this

end FlatTriviality
