import FixedCoupling.RgCrB3
/-!
Package S4b (second half), part 13: the value at the diagonal of the covariance that is left above the cut `T`, on the torus of side `n`:
`|C(0,0) - Γ_{0,T}(0,0)| ≤ C (T⁻² + (n⁴ a)⁻¹)` (`lsB_rem`). The second term is the zero mode.
-/
open Finset MeasureTheory Filter Topology Matrix Polynomial
open scoped Real
namespace Rg
variable {N : ℕ} {h f : ℝ → ℝ}

lemma lsB_ker0 (H : cov_Cut N h f) (hk : 5 ≤ N) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a t : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t → ∀ z,
    |cov_ker (cov_unit n) (1/7) (a / (1 + aD)) (cov_P h t) z| ≤ C * ((t ^ 4)⁻¹ + ((n:ℝ) ^ 4)⁻¹ * ((1 + t ^ 2 * (a / 16)) ^ 2)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := cov_P_decay H (by omega)
  refine ⟨C * 6 ^ 4, by positivity, fun n _ aD a t hD ha ha1 ht z => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht0 : 0 < t := by linarith
  have h0 := mom_kerT_le (n := n) (1/7) (a / (1 + aD)) (cov_P h t) [] (by simp) z
  simp only [List.map_nil, cov_diffs, List.length_nil, pow_zero, mul_one] at h0
  refine h0.trans ?_
  set κ := t / n with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ : norm_Site 4 n → ℝ := fun p => n / 5 * ‖mom_th p‖ with hρ
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => by positivity
  set z0 := ((1 + t ^ 2 * (a / 16)) ^ 2)⁻¹ with hz0
  have z00 : 0 ≤ z0 := by positivity
  have key : ∀ m : ℝ, 0 < m → m ≤ κ → ∀ p : norm_Site 4 n,
      |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) (mom_th p))| ≤
        C * ((max 1 κ) ^ 4)⁻¹ * ((1 + m * ρ p) ^ 6)⁻¹ + if p = 0 then C * z0 else 0 := by
    intro m hm0 hm p
    obtain ⟨h1, h2⟩ := cov_sym_ge hD ha (mom_th_box p)
    obtain ⟨h3, h4⟩ := cov_sym_mem hD ha ha1 (mom_th p)
    set x := cov_sym (1/7) (a / (1 + aD)) (mom_th p) with hx
    have hP := cov_P_nonneg H (by omega) ht0 h3 h4
    have h5 := hC t x ht h3 h4
    have hs := Real.sqrt_nonneg x
    have hs2 := Real.sq_sqrt h3
    set Pv := (cov_P h t).eval x
    set u := 1 + t * √x with hu
    have hu1 : 1 ≤ u := by rw [hu]; nlinarith [mul_nonneg ht0.le hs]
    have h6 : Pv * u ^ 10 ≤ C := le_trans (by gcongr <;> first | exact hu1 | omega) h5
    rw [abs_of_nonneg hP]
    by_cases hp : p = 0
    · rw [ite_eq_left hp]
      refine le_trans ?_ (le_add_of_nonneg_left (by have := hρ0 p; positivity))
      rw [hz0, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hP) h6
      have h7 : 1 + t ^ 2 * (a / 16) ≤ u ^ 2 := by
        have h8 : t ^ 2 * (a / 16) ≤ t ^ 2 * x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h9 : u ^ 2 = 1 + 2 * (t * √x) + t ^ 2 * x := by rw [hu]; linear_combination t ^ 2 * hs2
        rw [h9]; nlinarith [mul_nonneg ht0.le hs]
      calc _ ≤ (u ^ 2) ^ 2 := by gcongr
        _ = u ^ 4 := by ring
        _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
    · rw [ite_eq_right hp, add_zero, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by have := hρ0 p; positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hP) h6
      have h7 : 1 ≤ ρ p := by
        obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
          by_contra hc; push Not at hc; exact hp (funext hc)
        refine le_trans ?_ (mom_th_norm p i)
        have : 1 ≤ (p i).valMinAbs.natAbs := by
          rw [Nat.one_le_iff_ne_zero, Int.natAbs_ne_zero]
          exact fun h => hi ((ZMod.valMinAbs_eq_zero _).1 h)
        exact_mod_cast this
      have hb : κ * ρ p = t / 5 * ‖mom_th p‖ := by simp only [hκ, hρ]; field_simp
      have h8 : 1 + κ * ρ p ≤ u := by rw [hb, hu]; nlinarith
      have h9 : max 1 κ ≤ u := (max_le (by nlinarith) (by nlinarith)).trans h8
      have h10 : 1 + m * ρ p ≤ u := le_trans (by nlinarith) h8
      calc _ ≤ u ^ 4 * u ^ 6 := by have := hρ0 p; gcongr
        _ = _ := by ring
  have fin : ∀ m : ℝ, 0 < m → m ≤ κ → ((n:ℝ) ^ 4)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * (2 + 4 / m) ^ 4 ≤ 6 ^ 4 * (t ^ 4)⁻¹ →
      ((n:ℝ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) (mom_th p))| ≤ C * 6 ^ 4 * ((t ^ 4)⁻¹ + ((n:ℝ) ^ 4)⁻¹ * z0) := by
    intro m hm0 hm hs
    calc _ ≤ ((n:ℝ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, (C * ((max 1 κ) ^ 4)⁻¹ * ((1 + m * ρ p) ^ 6)⁻¹ + if p = 0 then C * z0 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => key m hm0 hm p) (by positivity)
      _ = C * (((n:ℝ) ^ 4)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, ((1 + m * ρ p) ^ 6)⁻¹) + C * (((n:ℝ) ^ 4)⁻¹ * z0) := by
          rw [sum_add_distrib, ← Finset.mul_sum, sum_ite_eq' univ (0 : norm_Site 4 n), ite_eq_left (mem_univ _)]; ring
      _ ≤ C * (((n:ℝ) ^ 4)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * (2 + 4 / m) ^ 4) + C * (((n:ℝ) ^ 4)⁻¹ * z0) := by
          gcongr; exact mom_sum_torus hm0 ρ mom_th_norm
      _ ≤ C * (6 ^ 4 * (t ^ 4)⁻¹) + C * (6 ^ 4 * (((n:ℝ) ^ 4)⁻¹ * z0)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hs hC0
          · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num)) hC0
      _ = _ := by ring
  have ek : t = κ * n := by rw [hκ]; field_simp
  rcases le_total κ 1 with hc | hc
  · refine fin κ hκ0 le_rfl ?_
    rw [max_eq_left hc, one_pow, inv_one, mul_one]
    have a1 : 2 + 4 / κ ≤ 6 / κ := by
      have : 2 ≤ 2 / κ := by rw [le_div_iff₀ hκ0]; linarith
      calc _ ≤ 2 / κ + 4 / κ := by linarith
        _ = _ := by ring
    calc _ ≤ ((n:ℝ) ^ 4)⁻¹ * (6 / κ) ^ 4 := by gcongr
      _ = _ := by rw [ek]; field_simp
  · refine fin 1 one_pos hc ?_
    rw [max_eq_right hc]
    exact le_of_eq (by rw [ek]; norm_num; field_simp)

/-- `∫_T^∞ t (1+t²b)⁻² dt ≤ (2b)⁻¹`. -/
lemma lsB_int1 {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) : IntegrableOn (fun t : ℝ => t * ((1 + t ^ 2 * b) ^ 2)⁻¹) (Set.Ioi T) ∧ ∫ t in Set.Ioi T, t * ((1 + t ^ 2 * b) ^ 2)⁻¹ ≤ (2 * b)⁻¹ := by
  have hd : ∀ t ∈ Set.Ici T, HasDerivAt (fun t : ℝ => -(2 * b * (1 + t ^ 2 * b))⁻¹) (t * ((1 + t ^ 2 * b) ^ 2)⁻¹) t := fun t _ => by
    have h0 : 2 * b * (1 + t ^ 2 * b) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 2 * b * (1 + t ^ 2 * b)) (2 * b * (2 * t * b)) t := by
      have := (((hasDerivAt_pow 2 t).mul_const b).const_add 1).const_mul (2 * b)
      simpa using this
    refine (h1.inv h0).neg.congr_deriv ?_
    have : (1 + t ^ 2 * b) ≠ 0 := by positivity
    field_simp
  have hl : Tendsto (fun t : ℝ => -(2 * b * (1 + t ^ 2 * b))⁻¹) atTop (𝓝 (-0)) := by
    refine Tendsto.neg (tendsto_inv_atTop_zero.comp ?_)
    refine Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_pow_atTop (by norm_num)).atTop_mul_const hb
  have hp : ∀ t ∈ Set.Ioi T, 0 ≤ t * ((1 + t ^ 2 * b) ^ 2)⁻¹ := fun t ht => mul_nonneg (hT.trans (le_of_lt ht)) (by positivity)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp only [neg_zero, zero_sub, neg_neg]
  refine inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg (sq_nonneg T) hb.le]))

theorem lsB_rem (H : cov_Cut N h f) (hN : 5 ≤ N) (h0 : f 0 ≠ 0) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a T : ℝ), |aD| ≤ 1/2 → 0 < a → a ≤ 1 → 1/2 ≤ T → ∀ x y,
    |cov_C n aD a x y - cov_Gam h f (cov_unit n) aD a 0 T (y - x)| ≤ C * ((T ^ 2)⁻¹ + ((n:ℝ) ^ 4 * a)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := lsB_ker0 H hN
  have hc := H.c_pos (by omega) h0
  refine ⟨(cov_c f)⁻¹ * (C * 8), by positivity, fun n _ aD a T hD ha ha1 hT x y => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hT0 : 0 < T := by linarith
  obtain ⟨hD1, hm, h4⟩ := cov_param hD ha.le ha1
  have hm' : 0 < a / (1 + aD) := div_pos ha hD1
  have p := cov_lam_pos (cov_unit n) (by norm_num : (0:ℝ) < 1/7) hm'
  have q : ((4 : Matrix (Fin 4 → ZMod n) (Fin 4 → ZMod n) ℝ) - cov_lam (cov_unit n) (1/7) (a / (1 + aD))).PosSemidef := by
    rw [cov_lam_sq' (cov_unit n) (by norm_num) (by simpa using h4)]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have := Matrix.posSemidef_conjTranspose_mul_self (cov_Fd (cov_unit n) (1/7) (a / (1 + aD)) i)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨i1, i2⟩ := cov_mat_int H (by omega) h0 p q x y
  simp only [cov_aeval_ker] at i1 i2
  set K := fun t => t * cov_ker (cov_unit n) (1/7) (a / (1 + aD)) (cov_P h t) (y - x) with hK
  have e1 : cov_C n aD a x y = (7 * cov_c f * (1 + aD))⁻¹ * ∫ t in Set.Ioi (0:ℝ), K t := by
    rw [i2, cov_C, cov_C_eq (cov_unit n) hD1 ha, Matrix.smul_apply, smul_eq_mul]
    field_simp
  have dj : Disjoint (Set.Ioc 0 T) (Set.Ioi T) := Set.disjoint_left.2 fun t a b => not_lt.2 a.2 b
  have e2 : cov_C n aD a x y - cov_Gam h f (cov_unit n) aD a 0 T (y - x) = (7 * cov_c f * (1 + aD))⁻¹ * ∫ t in Set.Ioi T, K t := by
    rw [e1, cov_Gam, ← Set.Ioc_union_Ioi_eq_Ioi hT0.le,
      setIntegral_union dj measurableSet_Ioi (i1.mono_set Set.Ioc_subset_Ioi_self) (i1.mono_set (Set.Ioi_subset_Ioi hT0.le))]
    ring
  obtain ⟨q0, q1⟩ := cov_q_le hc hD
  obtain ⟨r1, r2⟩ := lsB_int1 (b := a / 16) (by positivity) hT0.le
  obtain ⟨s1, s2⟩ : IntegrableOn (fun t : ℝ => t * (t ^ 4)⁻¹) (Set.Ioi T) ∧ ∫ t in Set.Ioi T, t * (t ^ 4)⁻¹ ≤ (T ^ 2)⁻¹ := by
    have e : ∀ t ∈ Set.Ioi T, t ^ (-(3:ℝ)) = t * (t ^ 4)⁻¹ := fun t ht => by
      have : 0 < t := hT0.trans ht
      rw [Real.rpow_neg this.le, show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]; field_simp
    refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) hT0).congr_fun e measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) hT0, show (-(3:ℝ) + 1) = -(2:ℝ) by norm_num,
      Real.rpow_neg hT0.le, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
    have : 0 ≤ (T ^ 2)⁻¹ := by positivity
    push_cast; linarith
  have hb : ∀ t ∈ Set.Ioi T, ‖K t‖ ≤ C * (t * (t ^ 4)⁻¹) + C * ((n:ℝ) ^ 4)⁻¹ * (t * ((1 + t ^ 2 * (a / 16)) ^ 2)⁻¹) := fun t ht => by
    have ht0 : 0 < t := hT0.trans ht
    rw [hK, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
    refine (mul_le_mul_of_nonneg_left (hC n aD a t hD ha.le ha1 (hT.trans (le_of_lt ht)) _) ht0.le).trans (le_of_eq (by ring))
  have hI : |∫ t in Set.Ioi T, K t| ≤ C * (T ^ 2)⁻¹ + C * ((n:ℝ) ^ 4)⁻¹ * (2 * (a / 16))⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((s1.const_mul C).add (r1.const_mul (C * ((n:ℝ) ^ 4)⁻¹))) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hb))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (s1.const_mul C) (r1.const_mul (C * ((n:ℝ) ^ 4)⁻¹)), integral_const_mul, integral_const_mul]
    gcongr
  rw [e2, abs_mul, abs_of_nonneg q0, mul_assoc (cov_c f)⁻¹]
  refine mul_le_mul q1 (hI.trans ?_) (abs_nonneg _) (by positivity)
  have : C * ((n:ℝ) ^ 4)⁻¹ * (2 * (a / 16))⁻¹ = C * 8 * ((n:ℝ) ^ 4 * a)⁻¹ := by field_simp; ring
  rw [this, mul_add]
  have : 0 ≤ C * (T ^ 2)⁻¹ := by positivity
  linarith
end Rg
