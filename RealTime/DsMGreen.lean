import RealTime.DsMCov
import RealTime.DsMHeat
import RealTime.DsMZon
import FixedCoupling.BridgeSphereLaw

/-!
# The Green function of `-Δ + M²` on the sphere

`green_mass`: `∫ gM m (p, q) (-ΔF + m F)(p) dp = F(q)`.  The kernel is an integral over `t` of the functions `(cosh t - p·q)^(-3/2)`, on which `-Δ + m` is an ordinary differential operator
in `t`, so the integral over `t > ε` is a boundary term at `ε`.  The limit of this term does not depend on `m` up to a factor that tends to one, and for `m = 2` it is known.
-/

open MeasureTheory Filter Topology FlatTriviality

namespace RealTime.DsM

variable {m : ℝ}

/-- `p·q`. -/
noncomputable def ipq (q p : S4) : ℝ := inner ℝ (p : R5) (q : R5)

lemma ipq_cont (q : S4) : Continuous (ipq q) := by unfold ipq; fun_prop
lemma ipq_le (q p : S4) : ipq q p ≤ 1 := by
  by_cases h : p = q
  · subst h; unfold ipq; rw [real_inner_self_eq_norm_sq, nrm]; norm_num
  · exact (ip_lt h).le

/-- A smooth extension of the kernel to `ℝ⁵`. -/
noncomputable def PE (t : ℝ) (q : S4) (x : R5) : ℝ := (‖x - (q : R5)‖ ^ 2 / 2 + (Real.cosh t - 1)) ^ (-(3 / 2) : ℝ)

lemma PE_val (t : ℝ) (q p : S4) : PE t q (p : R5) = (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ) := by
  unfold PE ipq; congr 1; rw [norm_sub_sq_real, nrm, nrm]; ring

lemma PE_smooth {t : ℝ} (ht : 0 < t) (q : S4) : ContDiff ℝ 2 (PE t q) := by
  have c := Real.one_lt_cosh.2 ht.ne'
  unfold PE
  exact ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2).add contDiff_const).rpow_const_of_ne fun x => by have := sq_nonneg ‖x - (q : R5)‖; simp only [id]; linarith

/-- `-Δ + m` on the kernel. -/
lemma PE_lap {t : ℝ} (ht : 0 < t) (q p : S4) : -sphLap (PE t q) p + m * PE t q p = DD m t (ipq q p) := by
  have X : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < Real.cosh t - c := fun c hc => X_pos ht hc.2
  have d : ∀ a : ℝ, ∀ c ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun c : ℝ => (Real.cosh t - c) ^ (-a)) (a * (Real.cosh t - c) ^ (-(a + 1))) c := fun a c hc => by
    refine (((hasDerivAt_id c).const_sub (Real.cosh t)).rpow_const (p := -a) (Or.inl (X c hc).ne')).congr_deriv ?_
    simp only [id]; rw [show -a - 1 = -(a + 1) by ring]; ring
  have z : sphLap (PE t q) p = (1 - ipq q p ^ 2) * (3 / 2 * (5 / 2 * (Real.cosh t - ipq q p) ^ (-(7 / 2) : ℝ))) - 4 * ipq q p * (3 / 2 * (Real.cosh t - ipq q p) ^ (-(5 / 2) : ℝ)) := zonal (PE_smooth ht q) q (h := fun c => (Real.cosh t - c) ^ (-(3 / 2) : ℝ)) (h' := fun c => 3 / 2 * (Real.cosh t - c) ^ (-(5 / 2) : ℝ))
    (h'' := fun c => 3 / 2 * (5 / 2 * (Real.cosh t - c) ^ (-(7 / 2) : ℝ))) (fun p => PE_val t q p) (fun c hc => by
      have a := d (3 / 2) c hc
      have b := (d (5 / 2) c hc).const_mul (3 / 2)
      rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num] at a
      rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num] at b
      exact ⟨a, b⟩) p
  rw [z, PE_val]
  generalize hc : ipq q p = c
  have X0 : 0 < Real.cosh t - c := X_pos ht (hc ▸ ipq_le q p)
  have r5 : (Real.cosh t - c) ^ (-(5 / 2) : ℝ) = (Real.cosh t - c) * (Real.cosh t - c) ^ (-(7 / 2) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (Real.cosh t - c)]; rw [← Real.rpow_add X0]; norm_num
  have r3 : (Real.cosh t - c) ^ (-(3 / 2) : ℝ) = (Real.cosh t - c) ^ 2 * (Real.cosh t - c) ^ (-(7 / 2) : ℝ) := by
    rw [← Real.rpow_natCast (Real.cosh t - c) 2, ← Real.rpow_add X0]; norm_num
  have s := Real.cosh_sq t
  simp only [DD]; rw [r5, r3]
  linear_combination (15 / 4 * (Real.cosh t - c) ^ (-(7 / 2) : ℝ)) * s

/-- Interchange of the integrals over `t > ε` and the sphere. -/
lemma fub (km : kap m < 3 / 2) {ε C : ℝ} {G : ℝ → S4 → ℝ} (mG : Measurable fun z : S4 × ℝ => G z.2 z.1) (b : ∀ t, ε ≤ t → ∀ p, |G t p| ≤ C * gg m t) :
    ∫ t in Set.Ioi ε, (∫ p, G t p ∂area) = ∫ p, (∫ t in Set.Ioi ε, G t p) ∂area ∧ Integrable (fun p => ∫ t in Set.Ioi ε, G t p) area := by
  have I : Integrable (fun z : S4 × ℝ => G z.2 z.1) (area.prod (volume.restrict (Set.Ioi ε))) := by
    have i := (integrable_const (μ := area) (1 : ℝ)).mul_prod (((gg_int km).const_mul C).integrableOn (s := Set.Ioi ε))
    refine i.mono' mG.aestronglyMeasurable ?_
    have : ∀ᵐ z ∂area.prod (volume.restrict (Set.Ioi ε)), z.2 ∈ Set.Ioi ε := (Measure.quasiMeasurePreserving_snd (μ := area) (ν := volume.restrict (Set.Ioi ε))).ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [this] with z hz
    rw [one_mul]; exact b z.2 (le_of_lt hz) z.1
  exact ⟨(integral_integral_swap (f := fun p t => G t p) I).symm, I.integral_prod_left⟩

lemma meas_pow (a : ℝ) (q : S4) : Measurable fun z : S4 × ℝ => (Real.cosh z.2 - ipq q z.1) ^ a :=
  ((Real.continuous_cosh.comp continuous_snd).sub ((ipq_cont q).comp continuous_fst)).measurable.pow_const a

variable {F : R5 → ℝ}

/-- The function `-ΔF + mF`. -/
noncomputable def LL (m : ℝ) (F : R5 → ℝ) (p : S4) : ℝ := -sphLap F p + m * F p

lemma LL_cont (m : ℝ) (hF : ContDiff ℝ 2 F) : Continuous (LL m F) := (DSTriviality.S4.lap_cont hF).neg.add (continuous_const.mul (c_sph hF))

lemma LL_symm {G : R5 → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) : ∫ p : S4, G p * LL m F p ∂area = ∫ p : S4, F p * LL m G p ∂area := by
  have cF := c_sph hF; have cG := c_sph hG
  have lF : Continuous fun p : S4 => sphLap F p := DSTriviality.S4.lap_cont hF
  have lG : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont hG
  have e1 : ∀ p : S4, G p * LL m F p = G p * -sphLap F p + m * (F p * G p) := fun p => by unfold LL; ring
  have e2 : ∀ p : S4, F p * LL m G p = F p * -sphLap G p + m * (F p * G p) := fun p => by unfold LL; ring
  simp only [e1, e2]
  have i0 : Integrable (fun p : S4 => m * (F p * G p)) area := c_intg (continuous_const.mul (cF.mul cG))
  have i1 : Integrable (fun p : S4 => G p * -sphLap F p) area := c_intg (cG.mul lF.neg)
  have i2 : Integrable (fun p : S4 => F p * -sphLap G p) area := c_intg (cF.mul lG.neg)
  rw [integral_add i1 i0, integral_add i2 i0, lap_symm hF hG]

/-- The identity at `ε > 0`. -/
lemma at_eps (km : kap m < 3 / 2) (hF : ContDiff ℝ 2 F) (q : S4) {ε : ℝ} (h : 0 < ε) :
    ∫ p, LL m F p * (∫ t in Set.Ioi ε, cM m t * (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ)) ∂area = ∫ p : S4, F p * -BB m ε (ipq q p) ∂area := by
  obtain ⟨C, C0, H⟩ := ray m h
  have cF := c_sph hF
  obtain ⟨M, M0, hM⟩ := c_bd cF
  obtain ⟨L, L0, hL⟩ := c_bd (LL_cont m hF)
  have mc : Measurable fun z : S4 × ℝ => cM m z.2 := ((cM_cont m).comp continuous_snd).measurable
  have f1 := (fub km (ε := ε) (C := L * C) (G := fun t p => LL m F p * (cM m t * (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ)))
    (((LL_cont m hF).comp continuous_fst).measurable.mul (mc.mul (meas_pow _ q))) fun t ht p => by
      rw [abs_mul, mul_assoc]; exact mul_le_mul (hL p) (H t ht _ (ipq_le q p)).1 (abs_nonneg _) L0).1
  have mD : Measurable fun z : S4 × ℝ => DD m z.2 (ipq q z.1) := by
    unfold DD
    have s1 : Measurable fun z : S4 × ℝ => Real.sinh z.2 := (Real.continuous_sinh.comp continuous_snd).measurable
    have s2 : Measurable fun z : S4 × ℝ => Real.cosh z.2 := (Real.continuous_cosh.comp continuous_snd).measurable
    exact (((s1.pow_const 2).const_mul _).mul (meas_pow _ q) |>.sub ((s2.const_mul _).mul (meas_pow _ q))).sub ((meas_pow _ q).const_mul _)
  have f2 := (fub km (ε := ε) (C := M * C) (G := fun t p => F p * (cM m t * DD m t (ipq q p)))
    ((cF.comp continuous_fst).measurable.mul (mc.mul mD)) fun t ht p => by
      rw [abs_mul, mul_assoc]; exact mul_le_mul (hM p) (H t ht _ (ipq_le q p)).2.1 (abs_nonneg _) M0).1
  have e : ∀ t ∈ Set.Ioi ε, ∫ p, LL m F p * (cM m t * (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ)) ∂area = ∫ p : S4, F p * (cM m t * DD m t (ipq q p)) ∂area := fun t ht => by
    have t0 : 0 < t := h.trans ht
    have s := LL_symm (m := m) hF (PE_smooth t0 q)
    have l : ∀ p : S4, LL m (PE t q) p = DD m t (ipq q p) := fun p => PE_lap t0 q p
    simp only [l, PE_val] at s
    have a1 : ∀ p : S4, LL m F p * (cM m t * (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ)) = cM m t * ((Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ) * LL m F p) := fun p => by ring
    have a2 : ∀ p : S4, F p * (cM m t * DD m t (ipq q p)) = cM m t * (F p * DD m t (ipq q p)) := fun p => by ring
    simp only [a1, a2]; rw [integral_const_mul, integral_const_mul, s]
  rw [setIntegral_congr_fun measurableSet_Ioi e, f2] at f1
  simp only [integral_const_mul] at f1
  rw [← f1]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [BB_int km h (ipq_le q p)])

end RealTime.DsM
