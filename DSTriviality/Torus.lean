import DSTriviality.Fourier4

/-!
# The Fejér kernel on the torus

Integrals over `(-π, π]⁴` against the product of the kernels `|∑_{n < M} e^{int}|²`: the momenta `|p_i| ≤ π/(4M)` give a fixed part of the integral of a
function that is decreasing in every `|p_i|` (`cheb4`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace DSTriviality.Flat

open Current Hankel

/-- Lebesgue measure on `(-π, π]`. -/
noncomputable abbrev tor : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

/-- Lebesgue measure on `(-π, π]⁴`. -/
noncomputable abbrev tor4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ => tor

lemma exp_int (n : ℤ) : ∫ t, Complex.exp (((t * n : ℝ) : ℂ) * Complex.I) ∂tor = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  have pi0 := Real.pi_pos
  rw [← intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi)]
  split_ifs with h
  · subst h; simp; ring
  · have nz : ((n : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ t : ℝ, Complex.exp (((t * n : ℝ) : ℂ) * Complex.I) = Complex.exp ((n : ℂ) * Complex.I * t) := fun t => by congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex nz, div_eq_zero_iff]
    left
    have : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℝ)) = Complex.exp ((n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) * Complex.exp (n * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

lemma cos_int (x : Z4) : ∫ p, Real.cos (dt p x) ∂tor4 = if x = 0 then (2 * Real.pi) ^ 4 else 0 := by
  have e : ∀ p : Fin 4 → ℝ, Complex.exp ((dt p x : ℂ) * Complex.I) = ∏ j, Complex.exp (((p j * x j : ℝ) : ℂ) * Complex.I) := fun p => by
    rw [← Complex.exp_sum]; congr 1; unfold dt; push_cast; rw [sum_mul]
  have I : Integrable (fun p : Fin 4 → ℝ => Complex.exp ((dt p x : ℂ) * Complex.I)) tor4 :=
    Integrable.of_bound (by unfold dt; exact (by fun_prop : Continuous _).aestronglyMeasurable) 1 (ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  have k : ∫ p, Complex.exp ((dt p x : ℂ) * Complex.I) ∂tor4 = if x = 0 then ((2 * Real.pi) ^ 4 : ℂ) else 0 := by
    simp only [e]
    rw [integral_fintype_prod_eq_prod (fun j (t : ℝ) => Complex.exp (((t * x j : ℝ) : ℂ) * Complex.I))]
    simp only [exp_int]
    split_ifs with h
    · subst h; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  have r := integral_re I
  have c : ∀ p : Fin 4 → ℝ, RCLike.re (Complex.exp ((dt p x : ℂ) * Complex.I)) = Real.cos (dt p x) := fun p => Complex.exp_ofReal_mul_I_re _
  simp only [c] at r
  rw [r, k]
  split_ifs
  · change ((2 * Real.pi) ^ 4 : ℂ).re = _
    have : ((2 * Real.pi) ^ 4 : ℂ) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  · rfl

/-- The square of a sum of phases. -/
lemma nsq_sum {α : Type*} (s : Finset α) (θ : α → ℝ) : ‖∑ a ∈ s, Complex.exp ((θ a : ℂ) * Complex.I)‖ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, Real.cos (θ a - θ b) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sum_mul_sum, ← sum_add_distrib, Real.cos_sub]

/-- `∑_{n < M} e^{int}`. -/
noncomputable def Eg (M : ℕ) (t : ℝ) : ℂ := ∑ n ∈ Ico (0 : ℤ) M, Complex.exp (((t * n : ℝ) : ℂ) * Complex.I)

lemma Eg_cont (M : ℕ) : Continuous (Eg M) := by unfold Eg; fun_prop

lemma Eg_prod (M : ℕ) (p : Fin 4 → ℝ) : ∏ j, ‖Eg M (p j)‖ ^ 2 = ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Real.cos (dt p (y - z)) := by
  rw [prod_pow, ← norm_prod]
  unfold Eg
  rw [prod_univ_sum]
  have e : ∀ y : Z4, ∏ j, Complex.exp (((p j * y j : ℝ) : ℂ) * Complex.I) = Complex.exp ((dt p y : ℂ) * Complex.I) := fun y => by
    rw [← Complex.exp_sum]; congr 1; unfold dt; push_cast; rw [sum_mul]
  simp only [e]
  rw [nsq_sum]
  simp only [dt_sub]; rfl

lemma Eg_le (M : ℕ) (t : ℝ) : ‖Eg M t‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I]
  simp

/-- The kernel is of size `M²` for `|t| ≤ π/(4M)`. -/
lemma Eg_ge {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : |t| ≤ Real.pi / (4 * M)) : (M : ℝ) ^ 2 / 2 ≤ ‖Eg M t‖ ^ 2 := by
  have pi0 := Real.pi_pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have r : (M : ℝ) * (√2 / 2) ≤ (Eg M t).re := by
    unfold Eg
    rw [Complex.re_sum]
    have := card_nsmul_le_sum (Ico (0 : ℤ) M) (fun n => (Complex.exp (((t * n : ℝ) : ℂ) * Complex.I)).re) (√2 / 2) fun n hn => by
      rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_four]
      have hn := mem_Ico.1 hn
      have n0 : (0 : ℝ) ≤ n := by exact_mod_cast hn.1
      have n1 : (n : ℝ) ≤ M := by exact_mod_cast hn.2.le
      refine cos_abs_le ?_ (by rw [abs_of_pos (by positivity)]; linarith)
      rw [abs_mul, abs_of_nonneg n0, abs_of_pos (by positivity : 0 < Real.pi / 4)]
      calc |t| * n ≤ Real.pi / (4 * M) * M := by gcongr
        _ = Real.pi / 4 := by field_simp
    simpa using this
  have s : (M : ℝ) * (√2 / 2) ≤ ‖Eg M t‖ := r.trans (Complex.re_le_norm _)
  have := pow_le_pow_left₀ (by positivity) s 2
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at this
  linarith

/-- The kernel in one variable, with values in `[0, ∞]`. -/
noncomputable def ker (M : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖Eg M t‖ ^ 2)

lemma ker_meas (M : ℕ) : Measurable (ker M) := by
  have := Eg_cont M
  exact (by fun_prop : Continuous fun t => ‖Eg M t‖ ^ 2).measurable.ennreal_ofReal

lemma ker_int (M : ℕ) : ∫⁻ t, ker M t ∂tor = ENNReal.ofReal (2 * Real.pi * M) := by
  have c := Eg_cont M
  unfold ker
  rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun t => ‖Eg M t‖ ^ 2).integrableOn_Ioc) (ae_of_all _ fun t => by positivity)]
  congr 1
  unfold Eg
  simp only [nsq_sum]
  have I : ∀ n : ℤ, Integrable (fun t : ℝ => Complex.exp (((t * n : ℝ) : ℂ) * Complex.I)) tor := fun n => (by fun_prop : Continuous _).integrableOn_Ioc
  have one : ∀ n : ℤ, ∫ t, Real.cos (t * n) ∂tor = if n = 0 then 2 * Real.pi else 0 := fun n => by
    have r := integral_re (I n)
    have c : ∀ t : ℝ, RCLike.re (Complex.exp (((t * n : ℝ) : ℂ) * Complex.I)) = Real.cos (t * n) := fun t => Complex.exp_ofReal_mul_I_re _
    simp only [c, exp_int] at r
    rw [r]
    split_ifs
    · change (2 * Real.pi : ℂ).re = _; simp
    · rfl
  have ic : ∀ a b : ℤ, Integrable (fun t : ℝ => Real.cos (t * a - t * b)) tor := fun a b => (by fun_prop : Continuous _).integrableOn_Ioc
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ic a b]
  have two : ∀ a b : ℤ, ∫ t, Real.cos (t * a - t * b) ∂tor = if a = b then 2 * Real.pi else 0 := fun a b => by
    have := one (a - b)
    simp only [sub_eq_zero] at this
    rw [← this]; refine integral_congr_ae (ae_of_all _ fun t => ?_); push_cast; rw [mul_sub]
  rw [sum_congr rfl fun a ha => (integral_finsetSum _ fun b _ => ic a b).trans (sum_congr rfl fun b _ => two a b)]
  simp only [sum_ite_eq]
  rw [sum_congr rfl fun a ha => ite_eq_left ha]
  simp; ring

/-- The small momenta. -/
noncomputable def sm1 (M : ℕ) : Set ℝ := Set.Icc (-(Real.pi / (4 * M))) (Real.pi / (4 * M))

lemma mem_sm1 {M : ℕ} {t : ℝ} : t ∈ sm1 M ↔ |t| ≤ Real.pi / (4 * M) := by rw [sm1, Set.mem_Icc, abs_le]

lemma sm1_sub {M : ℕ} (hM : 1 ≤ M) : sm1 M ⊆ Set.Ioc (-Real.pi) Real.pi := fun t ht => by
  have pi0 := Real.pi_pos
  have M0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have b : Real.pi / (4 * M) < Real.pi := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  exact ⟨by linarith [ht.1], ht.2.trans b.le⟩

lemma ker_small {M : ℕ} (hM : 1 ≤ M) : ENNReal.ofReal (Real.pi * M / 4) ≤ ∫⁻ t in sm1 M, ker M t ∂tor := by
  have pi0 := Real.pi_pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have ms : MeasurableSet (sm1 M) := measurableSet_Icc
  have vol : tor (sm1 M) = ENNReal.ofReal (Real.pi / (2 * M)) := by
    rw [Measure.restrict_apply ms, Set.inter_eq_left.2 (sm1_sub hM), sm1, Real.volume_Icc]
    congr 1; field_simp; ring
  calc _ = ENNReal.ofReal ((M : ℝ) ^ 2 / 2) * tor (sm1 M) := by
        rw [vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
    _ = ∫⁻ _ in sm1 M, ENNReal.ofReal ((M : ℝ) ^ 2 / 2) ∂tor := by rw [setLIntegral_const]
    _ ≤ _ := setLIntegral_mono' ms fun t ht => ENNReal.ofReal_le_ofReal (Eg_ge hM (mem_sm1.1 ht))

/-- For a function that is decreasing in `|t|` the small momenta give a fixed part of the integral. -/
lemma cheb1 {M : ℕ} (hM : 1 ≤ M) {g : ℝ → ℝ≥0∞} (hg : ∀ s t, |s| ≤ |t| → |t| ≤ Real.pi → g t ≤ g s) :
    ∫⁻ t, g t * ker M t ∂tor ≤ 9 * ∫⁻ t in sm1 M, g t * ker M t ∂tor := by
  have pi0 := Real.pi_pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ms : MeasurableSet (sm1 M) := measurableSet_Icc
  set δ := Real.pi / (4 * M) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ Real.pi := by rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  have out : ∫⁻ t in (sm1 M)ᶜ, g t * ker M t ∂tor ≤ g δ * ∫⁻ t, ker M t ∂tor := by
    rw [← lintegral_const_mul _ (ker_meas M)]
    refine le_trans ?_ (setLIntegral_le_lintegral (sm1 M)ᶜ _)
    refine lintegral_mono_ae ?_
    have h1 : ∀ᵐ t ∂(tor.restrict (sm1 M)ᶜ), t ∈ (sm1 M)ᶜ := ae_restrict_mem ms.compl
    have h2 : ∀ᵐ t ∂(tor.restrict (sm1 M)ᶜ), t ∈ Set.Ioc (-Real.pi) Real.pi := ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1, h2] with t a b
    refine mul_le_mul_left (hg _ _ ?_ (abs_le.2 ⟨b.1.le, b.2⟩)) _
    rw [abs_of_pos δ0]
    exact (not_le.1 fun k => a (mem_sm1.2 k)).le
  have inn : g δ * ∫⁻ t in sm1 M, ker M t ∂tor ≤ ∫⁻ t in sm1 M, g t * ker M t ∂tor := by
    rw [← lintegral_const_mul _ (ker_meas M)]
    refine setLIntegral_mono' ms fun t ht => mul_le_mul_left (hg _ _ ?_ (by rwa [abs_of_pos δ0])) _
    rw [abs_of_pos δ0]; exact mem_sm1.1 ht
  have k : ∫⁻ t, ker M t ∂tor ≤ 8 * ∫⁻ t in sm1 M, ker M t ∂tor := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (ker_small hM) 8)
    rw [ker_int, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [← lintegral_add_compl _ ms]
  calc _ ≤ ∫⁻ t in sm1 M, g t * ker M t ∂tor + g δ * (8 * ∫⁻ t in sm1 M, ker M t ∂tor) := by gcongr; exact out.trans (by gcongr)
    _ ≤ ∫⁻ t in sm1 M, g t * ker M t ∂tor + 8 * ∫⁻ t in sm1 M, g t * ker M t ∂tor := by
        refine add_le_add le_rfl ?_
        rw [← mul_assoc, mul_comm (g δ), mul_assoc]; exact mul_le_mul_right inn _
    _ = _ := by rw [show (9 : ℝ≥0∞) = 1 + 8 by norm_num, add_mul, one_mul]

/-- The same for one of the four coordinates. -/
lemma cheb4 {M : ℕ} (hM : 1 ≤ M) (i : Fin 4) {G : (Fin 4 → ℝ) → ℝ≥0∞} (mG : Measurable G)
    (hG : ∀ (y : Fin 3 → ℝ) s t, |s| ≤ |t| → |t| ≤ Real.pi → G (i.insertNth t y) ≤ G (i.insertNth s y)) :
    ∫⁻ p, G p * ∏ j, ker M (p j) ∂tor4 ≤ 9 * ∫⁻ p, (sm1 M).indicator 1 (p i) * G p * ∏ j, ker M (p j) ∂tor4 := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => tor) i).symm
  have mK : Measurable fun p : Fin 4 → ℝ => ∏ j, ker M (p j) := Finset.measurable_fun_prod _ fun j _ => (ker_meas M).comp (measurable_pi_apply j)
  have ms : MeasurableSet (sm1 M) := measurableSet_Icc
  have mI : Measurable fun p : Fin 4 → ℝ => (sm1 M).indicator (1 : ℝ → ℝ≥0∞) (p i) := (measurable_one.indicator ms).comp (measurable_pi_apply i)
  have mi : Measurable fun x : ℝ × (Fin 3 → ℝ) => (i.insertNth x.1 x.2 : Fin 4 → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm.measurable
  have fub : ∀ {H : (Fin 4 → ℝ) → ℝ≥0∞}, Measurable H → ∫⁻ p, H p ∂tor4 = ∫⁻ y, ∫⁻ t, H (i.insertNth t y) ∂tor ∂(Measure.pi fun _ : Fin 3 => tor) := fun {H} mH => by
    rw [← mp.lintegral_comp mH]
    exact lintegral_prod_symm' (fun x : ℝ × (Fin 3 → ℝ) => H (i.insertNth x.1 x.2)) (mH.comp mi)
  have m1 : Measurable fun p : Fin 4 → ℝ => G p * ∏ j, ker M (p j) := mG.mul mK
  have m2 : Measurable fun p : Fin 4 → ℝ => (sm1 M).indicator 1 (p i) * G p * ∏ j, ker M (p j) := (mI.mul mG).mul mK
  have m3 : Measurable fun y : Fin 3 → ℝ => ∫⁻ t, (fun p : Fin 4 → ℝ => (sm1 M).indicator 1 (p i) * G p * ∏ j, ker M (p j)) (i.insertNth t y) ∂tor :=
    Measurable.lintegral_prod_left' (m2.comp mi)
  rw [fub m1, fub m2, ← lintegral_const_mul _ m3]
  refine lintegral_mono fun y => ?_
  have pr : ∀ t, ∏ j, ker M ((i.insertNth t y : Fin 4 → ℝ) j) = ker M t * ∏ j, ker M (y j) := fun t => by
    rw [Fin.prod_univ_succAbove _ i]; simp
  have mt : Measurable fun t : ℝ => G (i.insertNth t y) := mG.comp (mi.comp measurable_prodMk_right)
  simp only [pr, Fin.insertNth_apply_same]
  have e1 : ∀ t, G (i.insertNth t y) * (ker M t * ∏ j, ker M (y j)) = (∏ j, ker M (y j)) * (G (i.insertNth t y) * ker M t) := fun t => by ring
  have e2 : ∀ t, (sm1 M).indicator 1 t * G (i.insertNth t y) * (ker M t * ∏ j, ker M (y j)) = (∏ j, ker M (y j)) * (sm1 M).indicator (fun t => G (i.insertNth t y) * ker M t) t := fun t => by
    by_cases h : t ∈ sm1 M
    · simp only [Set.indicator_of_mem h, Pi.one_apply]; ring
    · simp only [Set.indicator_of_notMem h]; ring
  simp only [e1, e2]
  have m4 : Measurable fun t : ℝ => G (i.insertNth t y) * ker M t := mt.mul (ker_meas M)
  rw [lintegral_const_mul _ m4, lintegral_const_mul _ (m4.indicator ms), lintegral_indicator ms, mul_left_comm]
  exact mul_le_mul_right (cheb1 hM (hG y)) _

/-- The box of small momenta. -/
noncomputable def smb (M : ℕ) : Set (Fin 4 → ℝ) := Set.Icc (fun _ => -(Real.pi / (4 * M))) fun _ => Real.pi / (4 * M)

lemma mem_smb {M : ℕ} {p : Fin 4 → ℝ} : p ∈ smb M ↔ ∀ i, p i ∈ sm1 M := by
  simp only [smb, sm1, Set.mem_Icc, Pi.le_def, forall_and]

lemma smb_restrict {M : ℕ} (hM : 1 ≤ M) (H : (Fin 4 → ℝ) → ℝ≥0∞) : ∫⁻ p in smb M, H p ∂tor4 = ∫⁻ p in smb M, H p := by
  have e : (tor4 : Measure (Fin 4 → ℝ)) = volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have m : MeasurableSet (smb M) := measurableSet_Icc
  have sub : smb M ⊆ Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi := fun p hp j _ => sm1_sub hM (mem_smb.1 hp j)
  rw [e, Measure.restrict_restrict m, Set.inter_eq_left.2 sub]

end DSTriviality.Flat
