import DSTriviality.Wells
import DSTriviality.PhiBlock

/-!
# Ising spins as limits of `φ⁴` spins on a finite set, site by site

The normalised law with density `exp(-B (s² - 1)²)` converges weakly to `½(δ₁ + δ₋₁)` as `B → ∞`, with bounded Gaussian moments (`wp_lim`, `wp_sq`).
`site_lim`: on a finite set, integrals of tame continuous functions converge if the single-spin laws converge at each site, with bounded Gaussian moments; the laws may be different at different sites.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Spin DSTriviality.PhiFour

/-! ### One site -/

/-- The partition function of one spin. -/
noncomputable def zW (B : ℝ) : ℝ := ∫ s : ℝ, Real.exp (-(B * (s ^ 2 - 1) ^ 2))

lemma w_int {B : ℝ} (hB : 0 < B) : Integrable fun s : ℝ => Real.exp (-(B * (s ^ 2 - 1) ^ 2)) := by simpa using well_gauss hB 0

lemma zW_lo {B : ℝ} (hB : 1 ≤ B) : Real.exp (-9) / √B ≤ zW B := by
  have B0 : 0 < B := by linarith
  have r1 : 1 ≤ √B := Real.one_le_sqrt.2 hB
  have r0 : 0 < √B := by linarith
  have sq := Real.sq_sqrt B0.le
  set e := 1 / √B with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := by rw [he, div_le_one r0]; exact r1
  have ee : B * e ^ 2 = 1 := by rw [he]; field_simp; exact sq.symm
  have h : ∫ _ in Set.Icc 1 (1 + e), Real.exp (-9) ≤ ∫ s in Set.Icc 1 (1 + e), Real.exp (-(B * (s ^ 2 - 1) ^ 2)) := by
    refine setIntegral_mono_on (integrable_const _) (w_int B0).integrableOn measurableSet_Icc fun s hs => Real.exp_le_exp.2 ?_
    have a : 0 ≤ s ^ 2 - 1 := by nlinarith [hs.1]
    have b : s ^ 2 - 1 ≤ 3 * e := by nlinarith [hs.1, hs.2]
    have c : (s ^ 2 - 1) ^ 2 ≤ (3 * e) ^ 2 := pow_le_pow_left₀ a b 2
    nlinarith
  have k : ∫ s in Set.Icc 1 (1 + e), Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ zW B := setIntegral_le_integral (w_int B0) (ae_of_all _ fun _ => (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) (h.trans k)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, he]; ring

lemma zW_up {B : ℝ} (hB : 0 < B) : zW B ≤ 2 * √(Real.pi / B) := by
  have g := integrable_exp_neg_mul_sq hB
  have i1 : Integrable fun s : ℝ => Real.exp (-B * (s + 1) ^ 2) := g.comp_add_right 1
  have i2 : Integrable fun s : ℝ => Real.exp (-B * (s - 1) ^ 2) := g.comp_sub_right 1
  have v1 : ∫ s : ℝ, Real.exp (-B * (s + 1) ^ 2) = √(Real.pi / B) := by rw [integral_add_right_eq_self fun s : ℝ => Real.exp (-B * s ^ 2)]; exact integral_gaussian B
  have v2 : ∫ s : ℝ, Real.exp (-B * (s - 1) ^ 2) = √(Real.pi / B) := by rw [integral_sub_right_eq_self fun s : ℝ => Real.exp (-B * s ^ 2)]; exact integral_gaussian B
  have : zW B ≤ ∫ s : ℝ, (Real.exp (-B * (s + 1) ^ 2) + Real.exp (-B * (s - 1) ^ 2)) := integral_mono (w_int hB) (i1.add i2) fun s => by
    dsimp only
    rcases le_total 0 s with h | h
    · have : Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ Real.exp (-B * (s - 1) ^ 2) := Real.exp_le_exp.2 (by
        have : (s - 1) ^ 2 ≤ (s ^ 2 - 1) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (s - 1)) (show 0 ≤ s * (s + 2) by positivity)]
        nlinarith)
      linarith [Real.exp_pos (-B * (s + 1) ^ 2)]
    · have : Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ Real.exp (-B * (s + 1) ^ 2) := Real.exp_le_exp.2 (by
        have : (s + 1) ^ 2 ≤ (s ^ 2 - 1) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (s + 1)) (show 0 ≤ s * (s - 2) by nlinarith)]
        nlinarith)
      linarith [Real.exp_pos (-B * (s - 1) ^ 2)]
  rw [integral_add i1 i2, v1, v2] at this
  linarith

/-- The constant in the comparison of the partition functions. -/
noncomputable def cW : ℝ := 2 * √(2 * Real.pi) * Real.exp 9

lemma cW_nn : 0 ≤ cW := by unfold cW; positivity

lemma zW_pos {B : ℝ} (hB : 1 ≤ B) : 0 < zW B := lt_of_lt_of_le (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by linarith))) (zW_lo hB)

lemma zW_half {B : ℝ} (hB : 1 ≤ B) : zW (B / 2) ≤ cW * zW B := by
  have B0 : 0 < B := by linarith
  refine (zW_up (by linarith : 0 < B / 2)).trans ?_
  have : 2 * √(Real.pi / (B / 2)) = cW * (Real.exp (-9) / √B) := by
    have e : Real.exp 9 * Real.exp (-9) = 1 := by rw [← Real.exp_add]; norm_num
    rw [show Real.pi / (B / 2) = 2 * Real.pi / B by field_simp, Real.sqrt_div (by positivity)]
    unfold cW
    linear_combination (-(2 * √(2 * Real.pi) / √B)) * e
  rw [this]
  exact mul_le_mul_of_nonneg_left (zW_lo hB) cW_nn

/-- The law `exp(-B (s²-1)²)`, normalised, for `B = n + 1`. -/
noncomputable def wp (n : ℕ) : ProbabilityMeasure ℝ :=
  have h := well_law (B := (n + 1 : ℕ)) (by positivity)
  have := h.fin
  have : NeZero (well (n + 1 : ℕ)) := ⟨h.ne⟩
  ⟨(well (n + 1 : ℕ) Set.univ)⁻¹ • well (n + 1 : ℕ), inferInstance⟩

/-- The law `½(δ₁ + δ₋₁)`. -/
noncomputable def ip : ProbabilityMeasure ℝ :=
  have := (ising_law 1).fin
  have : NeZero (ising 1) := ⟨(ising_law 1).ne⟩
  ⟨(ising 1 Set.univ)⁻¹ • ising 1, inferInstance⟩

lemma mass_well (n : ℕ) : (well (n + 1 : ℕ) Set.univ).toReal = zW (n + 1 : ℕ) := by
  have := (well_law (B := (n + 1 : ℕ)) (by positivity)).fin
  have h := well_int (B := (n + 1 : ℕ)) fun _ => 1
  rw [integral_const, smul_eq_mul, mul_one] at h
  simp only [one_mul] at h
  exact h

lemma wp_int (n : ℕ) (f : ℝ → ℝ) : ∫ s, f s ∂(wp n : Measure ℝ) = (∫ s, f s * Real.exp (-((n + 1 : ℕ) * (s ^ 2 - 1) ^ 2))) / zW (n + 1 : ℕ) := by
  change ∫ s, f s ∂((well (n + 1 : ℕ) Set.univ)⁻¹ • well (n + 1 : ℕ)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, mass_well, well_int, smul_eq_mul, div_eq_inv_mul]

lemma ip_int (f : ℝ → ℝ) : ∫ s, f s ∂(ip : Measure ℝ) = (f 1 + f (-1)) / 2 := by
  change ∫ s, f s ∂((ising 1 Set.univ)⁻¹ • ising 1) = _
  have : ising 1 Set.univ = 2 := by unfold ising; simp; norm_num
  rw [integral_smul_measure, ENNReal.toReal_inv, this, ising_int, smul_eq_mul]
  simp; ring

lemma wp_integrable (n : ℕ) {f : ℝ → ℝ} (h : Integrable fun s => f s * Real.exp (-((n + 1 : ℕ) * (s ^ 2 - 1) ^ 2))) : Integrable f (wp n : Measure ℝ) :=
  (well_integrable.2 h).smul_measure (ENNReal.inv_ne_top.2 fun h => (well_law (B := (n + 1 : ℕ)) (by positivity)).ne (Measure.measure_univ_eq_zero.1 h))

/-- Gaussian moments are finite. -/
lemma wp_gauss (n : ℕ) (c : ℝ) : Integrable (fun s => Real.exp (c * s ^ 2)) (wp n : Measure ℝ) := wp_integrable n (well_gauss (by positivity) c)

/-- Gaussian moments are bounded. -/
lemma wp_sq {c : ℝ} (hc : 0 ≤ c) : ∀ᶠ n in atTop, ∫ s, Real.exp (c * s ^ 2) ∂(wp n : Measure ℝ) ≤ Real.exp (2 * c) * cW := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * c)
  filter_upwards [eventually_ge_atTop N] with n hn
  set B : ℝ := ((n + 1 : ℕ) : ℝ) with hBd
  have B1 : 1 ≤ B := by rw [hBd]; push_cast; linarith [n.cast_nonneg (α := ℝ)]
  have B2 : 2 * c ≤ B := hN.trans (by rw [hBd]; exact_mod_cast hn.trans (Nat.le_succ n))
  rw [wp_int, div_le_iff₀ (zW_pos B1), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (zW_half B1) (Real.exp_pos _).le)
  unfold zW
  rw [← integral_const_mul]
  refine integral_mono (well_gauss (by linarith) c) ((w_int (by linarith)).const_mul _) fun s => ?_
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have a : s ^ 2 - 1 ≤ 1 + (s ^ 2 - 1) ^ 2 := by nlinarith [sq_nonneg (s ^ 2 - 1 - 1)]
  nlinarith [mul_le_mul_of_nonneg_left a hc, mul_le_mul_of_nonneg_right B2 (sq_nonneg (s ^ 2 - 1))]

/-- The law concentrates at `s² = 1`. -/
lemma wp_conc (n : ℕ) : Integrable (fun s => (s ^ 2 - 1) ^ 2) (wp n : Measure ℝ) ∧ ∫ s, (s ^ 2 - 1) ^ 2 ∂(wp n : Measure ℝ) ≤ 2 * cW / (n + 1 : ℕ) := by
  set B : ℝ := ((n + 1 : ℕ) : ℝ) with hBd
  have B1 : 1 ≤ B := by rw [hBd]; push_cast; linarith [n.cast_nonneg (α := ℝ)]
  have B0 : 0 < B := by linarith
  have b : ∀ s : ℝ, (s ^ 2 - 1) ^ 2 * Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ 2 / B * Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) := fun s => by
    set u := (s ^ 2 - 1) ^ 2
    have h := Real.add_one_le_exp (B / 2 * u)
    have e : Real.exp (-(B / 2 * u)) = Real.exp (B / 2 * u) * Real.exp (-(B * u)) := by rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc u = 2 / B * (B / 2 * u) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have i : Integrable fun s : ℝ => (s ^ 2 - 1) ^ 2 * Real.exp (-(B * (s ^ 2 - 1) ^ 2)) :=
    ((w_int (by linarith : 0 < B / 2)).const_mul (2 / B)).mono' (by fun_prop) (ae_of_all _ fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact b s)
  refine ⟨wp_integrable n i, ?_⟩
  rw [wp_int, div_le_iff₀ (zW_pos B1)]
  refine (integral_mono i ((w_int (by linarith : 0 < B / 2)).const_mul (2 / B)) b).trans ?_
  rw [integral_const_mul]
  calc _ ≤ 2 / B * (cW * zW B) := mul_le_mul_of_nonneg_left (zW_half B1) (by positivity)
    _ = _ := by ring

lemma wp_neg (n : ℕ) (f : ℝ → ℝ) : ∫ s, f (-s) ∂(wp n : Measure ℝ) = ∫ s, f s ∂(wp n : Measure ℝ) := by
  rw [wp_int, wp_int, ← integral_neg_eq_self fun s : ℝ => f s * Real.exp (-((n + 1 : ℕ) * (s ^ 2 - 1) ^ 2))]
  simp only [neg_sq]

/-- **The normalised law `exp(-B (s²-1)²)` converges to `½(δ₁ + δ₋₁)`.** -/
theorem wp_lim : Tendsto wp atTop (𝓝 ip) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
  rw [ip_int]
  set G : ℝ → ℝ := fun s => (F s + F (-s)) / 2 with hG
  have Gc : Continuous G := by have := F.continuous; fun_prop
  have Ge : ∀ s, G (-s) = G s := fun s => by simp only [hG, neg_neg]; ring
  have Gb : ∀ s, |G s| ≤ ‖F‖ := fun s => by
    have a := F.norm_coe_le_norm s
    have b := F.norm_coe_le_norm (-s)
    rw [Real.norm_eq_abs, abs_le] at a b
    rw [abs_le]; constructor <;> simp only [hG] <;> linarith
  have iF : ∀ n, Integrable F (wp n : Measure ℝ) := fun n => F.integrable _
  have iF' : ∀ n, Integrable (fun s => F (-s)) (wp n : Measure ℝ) := fun n =>
    (integrable_const ‖F‖).mono' (by have := F.continuous; fun_prop) (ae_of_all _ fun s => F.norm_coe_le_norm _)
  have iG : ∀ n, Integrable G (wp n : Measure ℝ) := fun n => ((iF n).add (iF' n)).div_const 2
  have eG : ∀ n, ∫ s, G s ∂(wp n : Measure ℝ) = ∫ s, F s ∂(wp n : Measure ℝ) := fun n => by
    simp only [hG]
    rw [integral_div, integral_add (iF n) (iF' n), wp_neg]; ring
  change Tendsto _ _ (𝓝 (G 1))
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuous_iff.1 Gc 1 (ε / 2) (by linarith)
  -- a quadratic bound
  have q : ∀ s, |G s - G 1| ≤ ε / 2 + 2 * ‖F‖ / δ ^ 2 * (s ^ 2 - 1) ^ 2 := fun s => by
    have p : |G s - G 1| = |G |s| - G 1| := by rcases abs_choice s with h | h <;> rw [h]; rw [Ge]
    by_cases h : |(|s| - 1)| < δ
    · have := hδ |s| (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at this
      rw [p]
      have : 0 ≤ 2 * ‖F‖ / δ ^ 2 * (s ^ 2 - 1) ^ 2 := by positivity
      linarith
    · have h := not_lt.1 h
      have a : δ ^ 2 ≤ (s ^ 2 - 1) ^ 2 := by
        have h1 : δ ^ 2 ≤ (|s| - 1) ^ 2 := by rw [← sq_abs (|s| - 1)]; exact pow_le_pow_left₀ δ0.le h 2
        refine h1.trans ?_
        have h2 := abs_nonneg s
        have h3 : (s ^ 2 - 1) ^ 2 = (|s| - 1) ^ 2 * (|s| + 1) ^ 2 := by rw [← sq_abs s]; ring
        rw [h3]
        exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      have b : |G s - G 1| ≤ 2 * ‖F‖ := (abs_sub _ _).trans (by linarith [Gb s, Gb 1])
      have c : 2 * ‖F‖ ≤ 2 * ‖F‖ / δ ^ 2 * (s ^ 2 - 1) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left a (by positivity)
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖F‖ / δ ^ 2 * (2 * cW) / (ε / 2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨i, v⟩ := wp_conc n
  have pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [Real.dist_eq, ← eG, show ∫ s, G s ∂(wp n : Measure ℝ) - G 1 = ∫ s, (G s - G 1) ∂(wp n : Measure ℝ) by rw [integral_sub (iG n) (integrable_const _)]; simp]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  refine (integral_mono ((iG n).sub (integrable_const _)).abs ((integrable_const (ε / 2)).add (i.const_mul (2 * ‖F‖ / δ ^ 2))) q).trans_lt ?_
  rw [integral_add' (integrable_const _) (i.const_mul _), integral_const_mul]
  have k : 2 * ‖F‖ / δ ^ 2 * ∫ s, (s ^ 2 - 1) ^ 2 ∂(wp n : Measure ℝ) < ε / 2 := by
    refine (mul_le_mul_of_nonneg_left v (by positivity)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ pos]
    rw [div_lt_iff₀ (by linarith)] at hN
    have : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn.trans (Nat.le_succ n)
    nlinarith
  simpa using (add_lt_add_right k (ε / 2)).trans_eq (add_halves ε)

/-! ### Finite sets -/

section fin
variable {V : Type} [Fintype V]

theorem site_lim0 {ν : ℕ → V → ProbabilityMeasure ℝ} {ν0 : V → ProbabilityMeasure ℝ} (h : ∀ x, Tendsto (fun n => ν n x) atTop (𝓝 (ν0 x)))
    (g : ∀ n x (c : ℝ), Integrable (fun s => Real.exp (c * s ^ 2)) (ν n x : Measure ℝ)) (b : ∀ x (c : ℝ), 0 ≤ c → ∃ A, ∀ᶠ n in atTop, ∫ s, Real.exp (c * s ^ 2) ∂(ν n x : Measure ℝ) ≤ A)
    {f : (V → ℝ) → ℝ} (fc : Continuous f) (f0 : ∀ φ, 0 ≤ f φ) (hf : Tm nsq f) :
    Integrable f (Measure.pi fun x => (ν0 x : Measure ℝ)) ∧ Tendsto (fun n => ∫ φ, f φ ∂Measure.pi fun x => (ν n x : Measure ℝ)) atTop (𝓝 (∫ φ, f φ ∂Measure.pi fun x => (ν0 x : Measure ℝ))) := by
  obtain ⟨C, c, C0, c0, hC⟩ := hf.2
  choose A hA using fun x => b x (2 * c) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hA)
  have L : Tendsto (fun n => ProbabilityMeasure.pi (ν n)) atTop (𝓝 (ProbabilityMeasure.pi ν0)) := (ProbabilityMeasure.continuous_pi.tendsto ν0).comp (tendsto_pi_nhds.2 h)
  have int : ∀ n (c : ℝ), Integrable (fun φ : V → ℝ => Real.exp (c * nsq φ)) (Measure.pi fun x => (ν n x : Measure ℝ)) := fun n c => by
    have := Integrable.fintype_prod (μ := fun x => (ν n x : Measure ℝ)) (f := fun _ (s : ℝ) => Real.exp (c * s ^ 2)) fun x => g n x c
    refine this.congr (ae_of_all _ fun φ => ?_)
    simp only [nsq, ← Real.exp_sum, Finset.mul_sum]
  have key := GaussLimit.tendsto_int (L.comp (tendsto_add_atTop_nat N)) fc f0 (K := C ^ 2 * ∏ x, A x) (fun n => Tm.int (int _) (hf.pow 2)) fun n => by
    refine (integral_mono (Tm.int (int _) (hf.pow 2)) ((int (n + N) (2 * c)).const_mul (C ^ 2)) fun φ => ?_).trans ?_
    · dsimp only
      have := pow_le_pow_left₀ (abs_nonneg _) (hC φ) 2
      rw [sq_abs, mul_pow, ← Real.exp_natCast_mul] at this
      refine this.trans_eq ?_
      congr 2; push_cast; ring
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : ∀ φ : V → ℝ, Real.exp (2 * c * nsq φ) = ∏ x, Real.exp (2 * c * φ x ^ 2) := fun φ => by unfold PhiFour.nsq; rw [mul_sum, Real.exp_sum]
      simp only [e]
      change ∫ φ : V → ℝ, ∏ x, Real.exp (2 * c * φ x ^ 2) ∂(Measure.pi fun x => (ν (n + N) x : Measure ℝ)) ≤ _
      rw [integral_fintype_prod_eq_prod (μ := fun x => (ν (n + N) x : Measure ℝ)) (fun _ s => Real.exp (2 * c * s ^ 2))]
      exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun x _ => hN (n + N) (by omega) x
  exact ⟨key.1, (tendsto_add_atTop_iff_nat N).1 key.2⟩

/-- **Convergence on finite sets, with laws that depend on the site.** -/
theorem site_lim {ν : ℕ → V → ProbabilityMeasure ℝ} {ν0 : V → ProbabilityMeasure ℝ} (h : ∀ x, Tendsto (fun n => ν n x) atTop (𝓝 (ν0 x)))
    (g : ∀ n x (c : ℝ), Integrable (fun s => Real.exp (c * s ^ 2)) (ν n x : Measure ℝ)) (b : ∀ x (c : ℝ), 0 ≤ c → ∃ A, ∀ᶠ n in atTop, ∫ s, Real.exp (c * s ^ 2) ∂(ν n x : Measure ℝ) ≤ A)
    {f : (V → ℝ) → ℝ} (fc : Continuous f) (hf : Tm nsq f) :
    Tendsto (fun n => ∫ φ, f φ ∂Measure.pi fun x => (ν n x : Measure ℝ)) atTop (𝓝 (∫ φ, f φ ∂Measure.pi fun x => (ν0 x : Measure ℝ))) := by
  have p := (site_lim0 h g b (f := fun φ => max (f φ) 0) (by fun_prop) (fun _ => le_max_right _ _) ⟨hf.1.max measurable_const, by
    obtain ⟨C, c, C0, c0, k⟩ := hf.2
    exact ⟨C, c, C0, c0, fun φ => le_trans (by rcases le_total (f φ) 0 with h | h <;> simp [h]) (k φ)⟩⟩)
  have m := (site_lim0 h g b (f := fun φ => max (-f φ) 0) (by fun_prop) (fun _ => le_max_right _ _) ⟨hf.1.neg.max measurable_const, by
    obtain ⟨C, c, C0, c0, k⟩ := hf.2
    exact ⟨C, c, C0, c0, fun φ => le_trans (by rcases le_total (f φ) 0 with h | h <;> simp [h]) (k φ)⟩⟩)
  have int : ∀ n (c : ℝ), Integrable (fun φ : V → ℝ => Real.exp (c * nsq φ)) (Measure.pi fun x => (ν n x : Measure ℝ)) := fun n c => by
    have := Integrable.fintype_prod (μ := fun x => (ν n x : Measure ℝ)) (f := fun _ (s : ℝ) => Real.exp (c * s ^ 2)) fun x => g n x c
    refine this.congr (ae_of_all _ fun φ => ?_)
    simp only [nsq, ← Real.exp_sum, Finset.mul_sum]
  have e : ∀ φ, max (f φ) 0 - max (-f φ) 0 = f φ := fun φ => by rcases le_total (f φ) 0 with h | h <;> simp [h]
  have t := p.2.sub m.2
  rw [← integral_sub p.1 m.1] at t
  simp only [e] at t
  refine t.congr fun n => ?_
  have i := Tm.int (int n) hf
  rw [← integral_sub i.pos_part i.neg_part]
  simp only [e]

end fin
end RealTime.Gap
