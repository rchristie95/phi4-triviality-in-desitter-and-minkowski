import DSTriviality.Torus

/-!
# The sliding-scale infrared bound (C4)

`Fld.slide`: `χ_{ℓ'}/ℓ'² ≤ C χ_ℓ/ℓ²` for `1 ≤ ℓ ≤ ℓ'`, with an absolute constant (Aizenman and Duminil-Copin, Theorem 5.6), for a summable symmetric
reflection positive function on `ℤ⁴`.  The paper smears `χ_L` with a Gaussian function; here the Fejér kernel is used.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace DSTriviality.Flat

open Current Hankel

variable {S : Z4 → ℝ} (h : Fld S)
include h

/-- All four coordinates. -/
lemma cheb_all {M : ℕ} (hM : 1 ≤ M) :
    ∫⁻ p, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) ∂tor4 ≤ 9 ^ 4 * ∫⁻ p in smb M, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) ∂tor4 := by
  classical
  have ms : MeasurableSet (sm1 M) := measurableSet_Icc
  have mI : ∀ s : Finset (Fin 4), Measurable fun p : Fin 4 → ℝ => ∏ j ∈ s, (sm1 M).indicator (1 : ℝ → ℝ≥0∞) (p j) := fun s =>
    Finset.measurable_fun_prod _ fun j _ => (measurable_one.indicator ms).comp (measurable_pi_apply j)
  have mF : Measurable fun p => ENNReal.ofReal (Fh S p) := (Fh_cont h).measurable.ennreal_ofReal
  have step : ∀ s : Finset (Fin 4), ∫⁻ p, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) ∂tor4
      ≤ 9 ^ #s * ∫⁻ p, ((∏ j ∈ s, (sm1 M).indicator 1 (p j)) * ENNReal.ofReal (Fh S p)) * ∏ j, ker M (p j) ∂tor4 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
      refine mul_le_mul_right ((cheb4 hM i ((mI s).mul mF) fun y a b ab bp => ?_).trans_eq ?_) _
      · refine mul_le_mul' (Finset.prod_le_prod fun j _ => ?_) (ENNReal.ofReal_le_ofReal (Fh_anti h _ _ fun j => ?_))
        · refine Fin.succAboveCases i ?_ (fun j => ?_) j
          · simp only [Fin.insertNth_apply_same]
            by_cases k : b ∈ sm1 M
            · rw [Set.indicator_of_mem k, Set.indicator_of_mem (mem_sm1.2 (ab.trans (mem_sm1.1 k)))]; rfl
            · rw [Set.indicator_of_notMem k]; exact zero_le
          · simp only [Fin.insertNth_apply_succAbove]; exact le_rfl
        · refine Fin.succAboveCases i ?_ (fun j => ?_) j
          · simp only [Fin.insertNth_apply_same]; exact cos_abs_le ab bp
          · simp only [Fin.insertNth_apply_succAbove]; exact le_rfl
      · congr 1
        refine lintegral_congr fun p => ?_
        rw [prod_insert hi]
        change (sm1 M).indicator 1 (p i) * ((∏ x ∈ s, (sm1 M).indicator 1 (p x)) * ENNReal.ofReal (Fh S p)) * ∏ j, ker M (p j) = _
        ring
  refine (step univ).trans_eq ?_
  have mb : MeasurableSet (smb M) := measurableSet_Icc
  rw [card_univ, Fintype.card_fin, ← lintegral_indicator mb]
  congr 1
  refine lintegral_congr fun p => ?_
  by_cases k : p ∈ smb M
  · rw [Set.indicator_of_mem k, prod_eq_one fun j _ => ?_, one_mul]
    rw [Set.indicator_of_mem (mem_smb.1 k j)]; rfl
  · rw [Set.indicator_of_notMem k]
    obtain ⟨j, hj⟩ := not_forall.1 fun a => k (mem_smb.2 a)
    rw [prod_eq_zero (mem_univ j) (Set.indicator_of_notMem hj _), zero_mul, zero_mul]

lemma Fld.neg (x : Z4) : S (-x) = S x := by
  have f : ∀ (i : Fin 4) x, S (Spin.refl i 0 x) = S x := fun i x => by
    rw [← h.perm (Equiv.swap 0 i) x, ← h.perm (Equiv.swap 0 i) (Spin.refl i 0 x)]
    have a : (fun j => Spin.refl i 0 x (Equiv.swap 0 i j)) = (Fin.cons (-x i) fun j => x (Equiv.swap 0 i j.succ) : Fin 4 → ℤ) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Spin.refl]
      · simp only [Fin.cons_succ]; exact Spin.refl_other (swap_ne j) 0 x
    have b : (fun j => x (Equiv.swap 0 i j)) = (Fin.cons (x i) fun j => x (Equiv.swap 0 i j.succ) : Fin 4 → ℤ) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
    rw [a, b]; exact h.ax.even _ _
  have : -x = Spin.refl 0 0 (Spin.refl 1 0 (Spin.refl 2 0 (Spin.refl 3 0 x))) := by
    ext j; fin_cases j <;> simp [Spin.refl, Function.update]
  rw [this, f, f, f, f]

/-- Fourier inversion. -/
lemma inversion (u : Z4) : ∫ p, Fh S p * Real.cos (dt p u) ∂tor4 = (2 * Real.pi) ^ 4 * S u := by
  have ic : ∀ x : Z4, Integrable (fun p : Fin 4 → ℝ => Real.cos (dt p x)) tor4 := fun x =>
    Integrable.of_bound (by unfold dt; exact (by fun_prop : Continuous _).aestronglyMeasurable) 1 (ae_of_all _ fun p => Real.abs_cos_le_one _)
  have one : ∀ x : Z4, ∫ p, S x * Real.cos (dt p x) * Real.cos (dt p u) ∂tor4 = S x * (1 / 2 * ((if x = u then (2 * Real.pi) ^ 4 else 0) + if x = -u then (2 * Real.pi) ^ 4 else 0)) := fun x => by
    have e : ∀ p : Fin 4 → ℝ, S x * Real.cos (dt p x) * Real.cos (dt p u) = S x * (1 / 2 * (Real.cos (dt p (x - u)) + Real.cos (dt p (x - -u)))) := fun p => by
      have : dt p (-u) = - dt p u := by unfold dt; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [Pi.neg_apply]; push_cast; ring
      rw [dt_sub, dt_sub, this, Real.cos_sub, Real.cos_sub, Real.cos_neg, Real.sin_neg]; ring
    simp only [e]
    rw [integral_const_mul, integral_const_mul, integral_add (ic _) (ic _), cos_int, cos_int]
    simp only [sub_eq_zero]
  have H := hasSum_integral_of_dominated_convergence (μ := tor4) (F := fun x p => S x * Real.cos (dt p x) * Real.cos (dt p u)) (f := fun p => Fh S p * Real.cos (dt p u))
    (fun x _ => S x) (fun x => by unfold dt; exact (by fun_prop : Continuous _).aestronglyMeasurable) (fun x => ae_of_all _ fun p => by
      rw [mul_assoc, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg x), abs_mul]
      exact mul_le_of_le_one_right (h.nonneg x) ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)))
    (ae_of_all _ fun _ => h.sum) (integrable_const _) (ae_of_all _ fun p => ((h.bd fun x => Real.abs_cos_le_one _).hasSum).mul_right _)
  rw [← H.tsum_eq]
  simp only [one]
  have s1 : Summable fun x : Z4 => S x * (1 / 2 * if x = u then (2 * Real.pi) ^ 4 else 0) := summable_of_ne_finset_zero (s := {u}) fun x hx => by
    simp [mem_singleton.not.1 hx]
  have s2 : Summable fun x : Z4 => S x * (1 / 2 * if x = -u then (2 * Real.pi) ^ 4 else 0) := summable_of_ne_finset_zero (s := {-u}) fun x hx => by
    simp [mem_singleton.not.1 hx]
  simp only [mul_add]
  rw [s1.tsum_add s2, tsum_eq_single u fun x hx => by simp [hx], tsum_eq_single (-u) fun x hx => by simp [hx], h.neg]
  simp only [ite_true]; ring

/-- The pairing with the kernel. -/
lemma pairing (M : ℕ) : ∫⁻ p, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) ∂tor4
    = ENNReal.ofReal ((2 * Real.pi) ^ 4 * ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, S (y - z)) := by
  have e : ∀ p : Fin 4 → ℝ, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) = ENNReal.ofReal (∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Fh S p * Real.cos (dt p (y - z))) := fun p => by
    unfold ker
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, ← ENNReal.ofReal_mul (Fh_nonneg h p), Eg_prod]
    simp only [mul_sum]
  have pos : ∀ p : Fin 4 → ℝ, 0 ≤ ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Fh S p * Real.cos (dt p (y - z)) := fun p => by
    simp only [← mul_sum]; rw [← Eg_prod]; exact mul_nonneg (Fh_nonneg h p) (prod_nonneg fun j _ => by positivity)
  have bdF : ∀ p, |Fh S p| ≤ ∑' x, S x := fun p => by
    refine (norm_tsum_le_tsum_norm (h.bd fun x => Real.abs_cos_le_one _).norm).trans (Summable.tsum_le_tsum (fun x => ?_) (h.bd fun x => Real.abs_cos_le_one _).norm h.sum)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]
    exact mul_le_of_le_one_right (h.nonneg x) (Real.abs_cos_le_one _)
  have I : ∀ u : Z4, Integrable (fun p : Fin 4 → ℝ => Fh S p * Real.cos (dt p u)) tor4 := fun u =>
    Integrable.of_bound (((Fh_cont h).mul (by unfold dt; fun_prop)).aestronglyMeasurable) (∑' x, S x) (ae_of_all _ fun p => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (bdF p))
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => I _) (ae_of_all _ pos)]
  congr 1
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => I _, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => I _, mul_sum]
  exact sum_congr rfl fun z _ => inversion h _

omit h in
/-- The integral over small momenta. -/
noncomputable def sI (S : Z4 → ℝ) (M : ℕ) : ℝ := ∫ p in smb M, Fh S p

lemma sI_int (M : ℕ) : IntegrableOn (Fh S) (smb M) := (Fh_cont h).continuousOn.integrableOn_compact isCompact_Icc

lemma sI_eq (M : ℕ) : ENNReal.ofReal (sI S M) = ∫⁻ p in smb M, ENNReal.ofReal (Fh S p) :=
  ofReal_integral_eq_lintegral_ofReal (sI_int h M) (ae_of_all _ fun p => Fh_nonneg h p)

lemma sI_nonneg (M : ℕ) : 0 ≤ sI S M := integral_nonneg fun p => Fh_nonneg h p

omit h in
/-- The sum over pairs in the cube. -/
noncomputable def X2 (S : Z4 → ℝ) (M : ℕ) : ℝ := ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, S (y - z)

lemma X2_nonneg (M : ℕ) : 0 ≤ X2 S M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nonneg _

lemma X2_le {M : ℕ} (hM : 1 ≤ M) : (2 * Real.pi) ^ 4 * X2 S M ≤ 9 ^ 4 * ((M : ℝ) ^ 8 * sI S M) := by
  have k := cheb_all h hM
  rw [pairing h, smb_restrict hM] at k
  have b : ∫⁻ p in smb M, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) ≤ ENNReal.ofReal ((M : ℝ) ^ 8 * sI S M) := by
    rw [ENNReal.ofReal_mul (by positivity), sI_eq h, ← lintegral_const_mul _ (Fh_cont h).measurable.ennreal_ofReal]
    refine lintegral_mono fun p => ?_
    rw [mul_comm]
    refine mul_le_mul_left ?_ _
    calc _ ≤ ∏ _j : Fin 4, ENNReal.ofReal ((M : ℝ) ^ 2) := Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (Eg_le M _) 2)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]; congr 1; ring
  have k2 := k.trans (mul_le_mul_right b _)
  rw [show (9 : ℝ≥0∞) ^ 4 = ENNReal.ofReal (9 ^ 4) by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by norm_num)] at k2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sI_nonneg h M)))).1 k2

lemma sI_le {M : ℕ} (hM : 1 ≤ M) : ((M : ℝ) ^ 2 / 2) ^ 4 * sI S M ≤ (2 * Real.pi) ^ 4 * X2 S M := by
  have b : ENNReal.ofReal (((M : ℝ) ^ 2 / 2) ^ 4 * sI S M) ≤ ∫⁻ p, ENNReal.ofReal (Fh S p) * ∏ j, ker M (p j) ∂tor4 := by
    refine le_trans ?_ (setLIntegral_le_lintegral (smb M) _)
    rw [smb_restrict hM, ENNReal.ofReal_mul (by positivity), sI_eq h, ← lintegral_const_mul _ (Fh_cont h).measurable.ennreal_ofReal]
    refine setLIntegral_mono' measurableSet_Icc fun p hp => ?_
    rw [mul_comm]
    refine mul_le_mul_right ?_ _
    calc _ = ∏ _j : Fin 4, ENNReal.ofReal ((M : ℝ) ^ 2 / 2) := by rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
      _ ≤ _ := Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal (Eg_ge hM (mem_sm1.1 (mem_smb.1 hp j)))
  rw [pairing h] at b
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (X2_nonneg h M))).1 b

/-- The change of variables. -/
lemma sI_scale {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) : (m : ℝ) ^ 2 * sI S (m * ℓ) ≤ 32 * Real.pi ^ 2 * sI S ℓ := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ℓ0 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have pi0 := Real.pi_pos
  have e := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin 4 → ℝ))) (Fh S) (smb ℓ) (inv_pos.2 m0)
  have sc : (m : ℝ)⁻¹ • smb ℓ = smb (m * ℓ) := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero m0.ne'), inv_inv, mem_smb, mem_smb]
    refine forall_congr' fun i => ?_
    rw [mem_sm1, mem_sm1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos m0, ← le_div_iff₀' m0, div_div]
    push_cast; rw [show 4 * (ℓ : ℝ) * m = 4 * (m * ℓ) by ring]
  rw [sc, Module.finrank_fin_fun, smul_eq_mul] at e
  have l : ∫ x in smb ℓ, Fh S ((m : ℝ)⁻¹ • x) ≤ ∫ x in smb ℓ, 32 * Real.pi ^ 2 * m ^ 2 * Fh S x := by
    refine setIntegral_mono_on (((Fh_cont h).comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc) ((sI_int h ℓ).const_mul _) measurableSet_Icc fun q hq => ?_
    have : (m : ℝ)⁻¹ • q = fun i => q i / m := by ext i; simp [div_eq_inv_mul]
    rw [this]
    refine Fh_scale h hm q fun i => (mem_sm1.1 (mem_smb.1 hq i)).trans ?_
    exact div_le_div_of_nonneg_left pi0.le (by norm_num) (by linarith)
  rw [e, integral_const_mul] at l
  change (((m : ℝ)⁻¹) ^ 4)⁻¹ * sI S (m * ℓ) ≤ _ * sI S ℓ at l
  have : (((m : ℝ)⁻¹) ^ 4)⁻¹ = m ^ 2 * m ^ 2 := by field_simp
  rw [this] at l
  have m2 : (0 : ℝ) < m ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ m2
  linarith

lemma X2_chi (M : ℕ) : X2 S M ≤ (M : ℝ) ^ 4 * chiB S M := by
  classical
  unfold X2
  rw [sum_comm]
  have : ∀ z ∈ cube 4 M, ∑ y ∈ cube 4 M, S (y - z) ≤ chiB S M := fun z hz => by
    unfold chiB
    rw [← sum_image (f := S) (g := fun y => y - z) fun a _ b _ e => sub_left_injective e]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun _ _ _ => h.nonneg _
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    refine mem_zb.2 (nrm_le.2 fun i => ?_)
    have a := mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
    have b := mem_Ico.1 (Fintype.mem_piFinset.1 hz i)
    rw [Pi.sub_apply]; omega
  refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
  rw [card_cube, nsmul_eq_mul]; push_cast; ring

lemma chi_X2 {r M : ℕ} (hr : 2 * r ≤ M) : ((M : ℝ) / 2) ^ 4 * chiB S r ≤ X2 S M := by
  unfold X2 chiB
  have nn : ∀ u : Z4, 0 ≤ (∏ j, ((M - (u j).natAbs : ℕ) : ℝ)) * S u := fun u => mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (h.nonneg u)
  rw [avg_eq h.sum, mul_sum]
  have s : Summable fun u : Z4 => (∏ j, ((M - (u j).natAbs : ℕ) : ℝ)) * S u := Summable.of_nonneg_of_le nn (fun u => mul_le_mul_of_nonneg_right
    ((prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => (Nat.cast_le (α := ℝ)).2 (Nat.sub_le M _)).trans_eq (by simp)) (h.nonneg u)) (h.sum.mul_left ((M : ℝ) ^ 4))
  refine le_trans (sum_le_sum fun u hu => ?_) (s.sum_le_tsum _ fun u _ => nn u)
  refine mul_le_mul_of_nonneg_right ?_ (h.nonneg u)
  calc _ = ∏ _j : Fin 4, ((M : ℝ) / 2) := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
      have a := (le_nrm u j).trans (mem_zb.1 hu)
      rw [Nat.cast_sub (by omega)]
      have : 2 * ((u j).natAbs : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * (u j).natAbs ≤ M)
      linarith

omit h in
/-- The constant in (C4). -/
noncomputable def cSl : ℝ := 16 * (9 ^ 4 * 2 ^ 13 * Real.pi ^ 2)

omit h in
lemma cSl_pos : 0 < cSl := by have := Real.pi_pos; unfold cSl; positivity

/-- **The sliding-scale infrared bound (C4).** -/
theorem Fld.slide : Slide S cSl := fun ℓ ℓ' h1 h2 => by
  have pi0 := Real.pi_pos
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast h1
  have ℓ0' : (0 : ℝ) < ℓ' := by exact_mod_cast h1.trans h2
  -- the ratio of the scales
  set m := 2 * (ℓ' / ℓ + 1) with hm
  have m1 : 1 ≤ m := Nat.mul_pos two_pos (Nat.succ_pos _)
  have r1 : 2 * ℓ' ≤ m * ℓ := by
    have := Nat.lt_div_mul_add (a := ℓ') (b := ℓ) h1
    rw [hm]; nlinarith
  have r2 : m * ℓ ≤ 4 * ℓ' := by
    have := Nat.div_mul_le_self ℓ' ℓ
    rw [hm]; nlinarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  have r2' : (m : ℝ) * ℓ ≤ 4 * ℓ' := by exact_mod_cast r2
  have a1 := chi_X2 h r1
  have a2 := X2_le h (one_le_mul m1 h1)
  have a3 := sI_scale h m1 h1
  have a4 := sI_le h h1
  have a5 := X2_chi h ℓ
  push_cast at a1 a2
  set c := chiB S ℓ
  set c' := chiB S ℓ'
  set P := (2 * Real.pi) ^ 4 with hP
  have P0 : 0 < P := by positivity
  have c0 : 0 ≤ c := sum_nonneg fun _ _ => h.nonneg _
  have b1 : P * ((m * ℓ / 2) ^ 4 * c') ≤ 9 ^ 4 * ((m * ℓ) ^ 8 * sI S (m * ℓ)) := (mul_le_mul_of_nonneg_left a1 P0.le).trans a2
  have b2 : ((ℓ : ℝ) ^ 2 / 2) ^ 4 * sI S ℓ ≤ P * (ℓ ^ 4 * c) := a4.trans (mul_le_mul_of_nonneg_left a5 P0.le)
  have b3 : (m : ℝ) ^ 2 * (P * ((m * ℓ / 2) ^ 4 * c')) ≤ 9 ^ 4 * (m * ℓ) ^ 8 * (32 * Real.pi ^ 2 * sI S ℓ) :=
    calc _ ≤ (m : ℝ) ^ 2 * (9 ^ 4 * ((m * ℓ) ^ 8 * sI S (m * ℓ))) := by gcongr
      _ = 9 ^ 4 * (m * ℓ) ^ 8 * (m ^ 2 * sI S (m * ℓ)) := by ring
      _ ≤ _ := by gcongr
  have b4 : (m : ℝ) ^ 2 * (P * ((m * ℓ / 2) ^ 4 * c')) ≤ 9 ^ 4 * m ^ 8 * (32 * Real.pi ^ 2) * 16 * (P * (ℓ ^ 4 * c)) :=
    calc _ ≤ 9 ^ 4 * (m * ℓ) ^ 8 * (32 * Real.pi ^ 2 * sI S ℓ) := b3
      _ = 9 ^ 4 * m ^ 8 * (32 * Real.pi ^ 2) * 16 * (((ℓ : ℝ) ^ 2 / 2) ^ 4 * sI S ℓ) := by ring
      _ ≤ _ := by gcongr
  have b5 : c' ≤ 9 ^ 4 * 2 ^ 13 * Real.pi ^ 2 * m ^ 2 * c := by
    have q : 0 < (m : ℝ) ^ 6 * P * ℓ ^ 4 / 16 := by positivity
    refine le_of_mul_le_mul_left ?_ q
    calc _ = (m : ℝ) ^ 2 * (P * ((m * ℓ / 2) ^ 4 * c')) := by ring
      _ ≤ _ := b4
      _ = _ := by ring
  have b6 : (m : ℝ) ^ 2 * ℓ ^ 2 ≤ 16 * ℓ' ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) r2' 2
    rw [mul_pow, mul_pow] at this; linarith
  rw [div_le_iff₀ (by positivity)]
  refine b5.trans ?_
  have K0 : 0 ≤ 9 ^ 4 * 2 ^ 13 * Real.pi ^ 2 * c := by positivity
  rw [show cSl * (c / ℓ ^ 2) * ℓ' ^ 2 = 9 ^ 4 * 2 ^ 13 * Real.pi ^ 2 * c * (16 * ℓ' ^ 2) / ℓ ^ 2 by unfold cSl; ring, le_div_iff₀ (by positivity)]
  calc _ = 9 ^ 4 * 2 ^ 13 * Real.pi ^ 2 * c * (m ^ 2 * ℓ ^ 2) := by ring
    _ ≤ _ := by gcongr

end DSTriviality.Flat
