import FixedCoupling.RgMom10

/-!
`notes/t3_covariance.md`, Section 4: the covariance of the noise with `t ∈ T(u)`, `u` the position of the noise.

* `mom_noise`: for linear functionals `c`, `c'` of the field. If the parts with `t ∈ T(u)` that reach both functionals
  have `t > m`, and `E_c(t) = ∑ c c P_t(λ) ≤ C t^(-4-2a)`, the same for `c'` with `b`, then
  `|E c(ζ) c'(ζ)| ≤ C m^(-2-a-b)`. This is the Schwarz inequality of the text in the variables of the noise.
* `mom_noise_entry`: for the torus, `T(u) = (r(u), R(u)]`, `r ≥ 1` with Lipschitz constant at most 1, `R` arbitrary,
  and differences of orders `1 ≤ |α|, |β| ≤ Q`:
  `|E D^α ζ(x) D^β ζ(x')| ≤ C max(r(x), r(x'), |x - x'|)^(-2-|α|-|β|)`.

Differences from the text. Torus only, `0 < a ≤ 1` (as in `RgCov6`; the constants do not depend on `a`). The text asks
for a small Lipschitz constant, here 1 is enough. It takes `|α|, |β| ≥ 2`, here `≥ 1`. `|x - x'|` is the graph distance.
`mom_Zt` is the covariance of `ζ`, as in `cov_torus_fields`.
-/

open Finset MeasureTheory ProbabilityTheory Matrix Polynomial

namespace Rg

section abs
variable {V : Type*} [Fintype V] [DecidableEq V] {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {M : Matrix V V ℝ} {D : ι → Matrix V V ℝ} {F : κ → Matrix V V ℝ} {N : ℕ} {h f : ℝ → ℝ}

/-- `c(B_(t,v,i)(·, u))`. -/
noncomputable def mom_fc (h : ℝ → ℝ) (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ) (F : κ → Matrix V V ℝ)
    (c : V → ℝ) (t : ℝ) (u : V) (v : ℝ) (i : Unit ⊕ (ι ⊕ κ)) : ℝ := ∑ x, c x * cov_fac h M D F t v i x u

lemma mom_fc_cont (H : cov_Cut N h f) (c : V → ℝ) (t : ℝ) (u : V) (i : Unit ⊕ (ι ⊕ κ)) :
    Continuous fun v => mom_fc h M D F c t u v i :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (cov_fac_cont H t i x u)

/-- The part of the noise at `(t, u)` in `E c(ζ) c'(ζ)`. -/
noncomputable def mom_G (h : ℝ → ℝ) (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ) (F : κ → Matrix V V ℝ)
    (c c' : V → ℝ) (t : ℝ) (u : V) : ℝ := ∑ x, ∑ y, c x * c' y * cov_g h M D F t x y u

lemma mom_G_eq (H : cov_Cut N h f) (c c' : V → ℝ) (t : ℝ) (u : V) :
    mom_G h M D F c c' t u =
      ∫ v in (-(1/2):ℝ)..(1/2), ∑ i, mom_fc h M D F c t u v i * mom_fc h M D F c' t u v i := by
  simp only [mom_G, cov_g, ← intervalIntegral.integral_const_mul]
  have hc : ∀ x y, Continuous fun v => c x * c' y *
      ∑ i, cov_fac h M D F t v i x u * cov_fac h M D F t v i y u := fun x y =>
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (cov_fac_cont H t i x u).mul (cov_fac_cont H t i y u))
  simp only [← intervalIntegral.integral_finsetSum fun y _ => (hc _ y).intervalIntegrable _ _]
  rw [← intervalIntegral.integral_finsetSum fun x _ =>
    (continuous_finsetSum _ fun y _ => hc x y).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [mom_fc, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring

lemma mom_G_diag (H : cov_Cut N h f) (c : V → ℝ) (t : ℝ) (u : V) : 0 ≤ mom_G h M D F c c t u := by
  rw [mom_G_eq H]
  exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The Schwarz inequality, in the form with a weight. -/
lemma mom_G_le (H : cov_Cut N h f) (c c' : V → ℝ) (t : ℝ) (u : V) {s : ℝ} (hs : 0 < s) :
    |mom_G h M D F c c' t u| ≤ 1/2 * (s * mom_G h M D F c c t u + s⁻¹ * mom_G h M D F c' c' t u) := by
  have hc : ∀ c c' : V → ℝ, Continuous fun v => ∑ i, mom_fc h M D F c t u v i * mom_fc h M D F c' t u v i :=
    fun c c' => continuous_finsetSum _ fun i _ => (mom_fc_cont H c t u i).mul (mom_fc_cont H c' t u i)
  have hci : ∀ (s : ℝ) (c : V → ℝ), IntervalIntegrable
      (fun v => s * ∑ i, mom_fc h M D F c t u v i * mom_fc h M D F c t u v i) volume (-(1/2)) (1/2) :=
    fun s c => (continuous_const.mul (hc c c)).intervalIntegrable _ _
  have hle : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  rw [mom_G_eq H, mom_G_eq H, mom_G_eq H]
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  rw [← intervalIntegral.integral_const_mul s, ← intervalIntegral.integral_const_mul s⁻¹,
    ← intervalIntegral.integral_add (hci s c) (hci s⁻¹ c'), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hle ((hc c c').abs.intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_const.mul (hc c c)).add
      (continuous_const.mul (hc c' c')))).intervalIntegrable _ _) fun v _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set A := mom_fc h M D F c t u v i
  set B := mom_fc h M D F c' t u v i
  have h1 : s * (A * A) + s⁻¹ * (B * B) - 2 * (A * B) = s⁻¹ * (s * A - B) ^ 2 := by field_simp; ring
  have h2 : s * (A * A) + s⁻¹ * (B * B) + 2 * (A * B) = s⁻¹ * (s * A + B) ^ 2 := by field_simp; ring
  have h3 : 0 ≤ s⁻¹ * (s * A - B) ^ 2 := by positivity
  have h4 : 0 ≤ s⁻¹ * (s * A + B) ^ 2 := by positivity
  rw [abs_le]; constructor <;> linarith

/-- `E_c(t) = ∑ c c' P_t(λ)`. -/
noncomputable def mom_E (h : ℝ → ℝ) (M : Matrix V V ℝ) (c c' : V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ∑ y, c x * c' y * (aeval M (cov_P h t)) x y

lemma mom_G_sum (H : cov_Cut N h f) (hN : 1 ≤ N) (O : cov_Op M D F) (c c' : V → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ u, mom_G h M D F c c' t u = mom_E h M c c' t := by
  simp only [mom_G, mom_E]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, cov_g_sum H hN O ht]

/-- The part at `(t, u)` vanishes unless `u` is at distance below `2t` from the supports of `c` and `c'`. -/
lemma mom_G_range {ρ : V → V → ℕ} (H : cov_Cut N h f) (r0 : ∀ x, ρ x x = 0)
    (rs : ∀ x y, ρ x y = ρ y x) (rt : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hM : cov_rng ρ 1 M)
    (hD : ∀ e, cov_rng ρ 1 (D e)) (hF : ∀ e, cov_rng ρ 1 (F e)) (c c' : V → ℝ) {t : ℝ} (ht : 0 < t) (u : V)
    (h0 : mom_G h M D F c c' t u ≠ 0) :
    (∃ x, c x ≠ 0 ∧ (ρ x u : ℝ) < 2 * t) ∧ ∃ x, c' x ≠ 0 ∧ (ρ x u : ℝ) < 2 * t := by
  have key : ∀ (c : V → ℝ), (¬ ∃ x, c x ≠ 0 ∧ (ρ x u : ℝ) < 2 * t) → ∀ v i, mom_fc h M D F c t u v i = 0 := by
    intro c hc v i
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra h1
    exact hc ⟨x, left_ne_zero_of_mul h1, (cov_fac_range r0 rs rt hM hD hF h ht v i x u (right_ne_zero_of_mul h1)).1⟩
  rw [mom_G_eq H] at h0
  constructor <;> by_contra hc <;> refine h0 ?_
  · simp [key c hc]
  · simp [key c' hc]

/-- **The covariance of two functionals of the noise with `t ∈ T(u)`.** -/
theorem mom_noise {ρ : V → V → ℕ} (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (O : cov_Op M D F)
    (r0 : ∀ x, ρ x x = 0) (rs : ∀ x y, ρ x y = ρ y x) (rt : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hM : cov_rng ρ 1 M) (hD : ∀ e, cov_rng ρ 1 (D e)) (hF : ∀ e, cov_rng ρ 1 (F e))
    (T : V → Set ℝ) (hT : ∀ u, T u ⊆ Set.Ioi 0) (hTm : ∀ u, MeasurableSet (T u))
    (c c' : V → ℝ) {a b : ℕ} {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (h1 : ∀ t, m < t → mom_E h M c c t ≤ C * (t ^ (2 * a + 4))⁻¹)
    (h2 : ∀ t, m < t → mom_E h M c' c' t ≤ C * (t ^ (2 * b + 4))⁻¹)
    (h3 : ∀ u, ∀ t ∈ T u, (∃ x, c x ≠ 0 ∧ (ρ x u : ℝ) < 2 * t) → (∃ x, c' x ≠ 0 ∧ (ρ x u : ℝ) < 2 * t) → m < t) :
    |∑ x, ∑ y, c x * c' y * cov_Z h M D F T x y| ≤ C * (m ^ (a + b + 2))⁻¹ := by
  have hi : ∀ x y u, IntegrableOn (fun t => t * cov_g h M D F t x y u) (T u) := fun x y u =>
    (cov_g_int H hN h0 O x y u).mono_set (hT u)
  have hG : ∀ t u, t * mom_G h M D F c c' t u = ∑ x, ∑ y, c x * c' y * (t * cov_g h M D F t x y u) := fun t u => by
    simp only [mom_G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hGi : ∀ u, IntegrableOn (fun t => t * mom_G h M D F c c' t u) (T u) := fun u => by
    simp only [hG]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y u).const_mul _
  have e1 : ∑ x, ∑ y, c x * c' y * cov_Z h M D F T x y = ∑ u, ∫ t in T u, t * mom_G h M D F c c' t u := by
    have : ∀ u, ∫ t in T u, t * mom_G h M D F c c' t u =
        ∑ x, ∑ y, c x * c' y * ∫ t in T u, t * cov_g h M D F t x y u := fun u => by
      simp only [hG]
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y u).const_mul _]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => (hi x y u).const_mul _]
      exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    simp only [this, cov_Z, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have e2 : ∑ u, ∫ t in T u, t * mom_G h M D F c c' t u =
      ∫ t, ∑ u, (T u).indicator (fun t => t * mom_G h M D F c c' t u) t := by
    rw [integral_finsetSum _ fun u _ => (integrable_indicator_iff (hTm u)).2 (hGi u)]
    exact Finset.sum_congr rfl fun u _ => (integral_indicator (hTm u)).symm
  obtain ⟨i1, i2⟩ := cov_rpow_int hm (a + b)
  rw [e1, e2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := (Set.Ioi m).indicator fun t => C * (t ^ (a + b + 3))⁻¹)
    ((integrable_indicator_iff measurableSet_Ioi).2 (i1.const_mul C)) (ae_of_all _ fun t => ?_)).trans ?_
  · by_cases ht : m < t
    · have ht0 : 0 < t := hm.trans ht
      rw [Set.indicator_of_mem (show t ∈ Set.Ioi m from ht)]
      set s : ℝ := t ^ a / t ^ b with hs
      have hs0 : 0 < s := by positivity
      calc _ ≤ ∑ u, t * (1/2 * (s * mom_G h M D F c c t u + s⁻¹ * mom_G h M D F c' c' t u)) := by
            refine norm_sum_le_of_le _ fun u _ => ?_
            have hb := mom_G_le (M := M) (D := D) (F := F) H c c' t u hs0
            by_cases hu : t ∈ T u
            · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left hb ht0.le
            · rw [Set.indicator_of_notMem hu, norm_zero]
              exact mul_nonneg ht0.le ((abs_nonneg _).trans hb)
        _ = t * (1/2 * (s * mom_E h M c c t + s⁻¹ * mom_E h M c' c' t)) := by
            rw [← mom_G_sum H (by omega) O c c ht0, ← mom_G_sum H (by omega) O c' c' ht0]
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ ≤ t * (1/2 * (s * (C * (t ^ (2 * a + 4))⁻¹) + s⁻¹ * (C * (t ^ (2 * b + 4))⁻¹))) := by
            have := h1 t ht; have := h2 t ht
            gcongr
        _ = _ := by rw [hs]; field_simp; ring
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi m from ht), norm_le_zero_iff]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : t ∈ T u
      · rw [Set.indicator_of_mem hu]
        by_contra hne
        obtain ⟨k1, k2⟩ := mom_G_range H r0 rs rt hM hD hF c c' (hT u hu) u (right_ne_zero_of_mul hne)
        exact ht (h3 u t hu k1 k2)
      · exact Set.indicator_of_notMem hu _
  · rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    exact mul_le_mul_of_nonneg_left i2 hC

end abs

/-! ### The torus -/

section torus
variable {n : ℕ} [NeZero n] {N : ℕ} {h f : ℝ → ℝ}

/-- The covariance of the part of the field from the noise with `r(u) < t ≤ R(u)`. -/
noncomputable def mom_Zt (h f : ℝ → ℝ) (n : ℕ) [NeZero n] (aD a : ℝ) (r R : norm_Site 4 n → ℝ) :
    Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ :=
  (7 * cov_c f * (1 + aD))⁻¹ • cov_Z h (cov_L n aD a) (cov_Dd (cov_unit n) (1/7) (a / (1 + aD)))
    (cov_Fd (cov_unit n) (1/7) (a / (1 + aD))) fun u => Set.Ioc (r u) (R u)

lemma mom_Zt_psd (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {aD a : ℝ} (hD : |aD| ≤ 1/2)
    (ha : 0 < a) (ha1 : a ≤ 1) (r R : norm_Site 4 n → ℝ) (hr : ∀ u, 0 ≤ r u) :
    (mom_Zt h f n aD a r R).PosSemidef :=
  (cov_Z_psd H hN h0 (cov_L_op hD ha ha1) _ (fun u => Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (hr u)))
    fun u => measurableSet_Ioc).smul (cov_q_le (H.c_pos hN h0) hD).1

lemma mom_D_len (l : List (Fin 4 × Bool)) (v x : norm_Site 4 n) (h : mom_D l (Pi.single v 1) x ≠ 0) :
    cov_len (x - v) ≤ l.length := by
  induction l generalizing x with
  | nil =>
    have : x = v := by by_contra hc; exact h (by simp [hc])
    rw [this, sub_self, cov_len_ok.zero]
    exact Nat.zero_le _
  | cons e l ih =>
    rw [mom_D_cons, mom_diff_apply] at h
    have hst : cov_len (mom_pr n (mom_st e)) ≤ 1 := by
      have L := cov_len_ok (n := n)
      have h2 := mom_steps_ok [] [e] (mom_st e) (by simp [mom_steps])
      obtain ⟨i, hi⟩ := h2
      have h1 : mom_pr n (cov_unitZ i) = cov_unit n i := (congrFun mom_unit_pr i).symm
      rcases hi with hi | hi
      · rw [hi, h1]; exact L.step i
      · rw [hi, map_neg, h1, L.neg]; exact L.step i
    rw [List.length_cons]
    by_cases h1 : mom_D l (Pi.single v 1) x = 0
    · have h2 := ih _ (fun h2 => h (by rw [h1, h2, sub_zero]))
      have h3 := (cov_len_ok (n := n)).tri x (x + mom_pr n (mom_st e)) v
      rw [show x - (x + mom_pr n (mom_st e)) = -mom_pr n (mom_st e) by abel, cov_len_ok.neg] at h3
      omega
    · exact (ih x h1).trans (Nat.le_succ _)

/-- `E D^α ζ(x) D^β ζ(x')` for the noise with `r(u) < t ≤ R(u)`. -/
theorem mom_noise_entry (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {Q : ℕ} (hQ : Q + 5 ≤ N) : ∃ C, 0 ≤ C ∧
    ∀ (n : ℕ) [NeZero n] (aD a : ℝ), |aD| ≤ 1/2 → 0 < a → a ≤ 1 → ∀ r R : norm_Site 4 n → ℝ, (∀ u, 1 ≤ r u) →
      (∀ x u, |r u - r x| ≤ cov_len (x - u)) → ∀ l l' : List (Fin 4 × Bool), 1 ≤ l.length → l.length ≤ Q →
      1 ≤ l'.length → l'.length ≤ Q → ∀ x x',
      |mom_DD (mom_Zt h f n aD a r R) l l' x x'| ≤
        C * ((max (max (r x) (r x')) (cov_len (x - x'))) ^ (l.length + l'.length + 2))⁻¹ := by
  -- the diagonal bound, with one constant for all orders
  have hE : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a t : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t →
      ∀ l : List (Fin 4 × Bool), 1 ≤ l.length → l.length ≤ Q → ∀ x : norm_Site 4 n,
      mom_DD (aeval (cov_L n aD a) (cov_P h t)) l l x x ≤ C * (t ^ (2 * l.length + 4))⁻¹ := by
    have h1 : ∀ q : ℕ, ∃ C, 0 ≤ C ∧ (1 ≤ q → q ≤ Q → ∀ (n : ℕ) [NeZero n] (aD a t : ℝ), |aD| ≤ 1/2 → 0 ≤ a →
        a ≤ 1 → 1/2 ≤ t → ∀ l : List (Fin 4 × Bool), l.length = q → ∀ x : norm_Site 4 n,
        mom_DD (aeval (cov_L n aD a) (cov_P h t)) l l x x ≤ C * (t ^ (2 * q + 4))⁻¹) := fun q => by
      by_cases hq : 1 ≤ q ∧ q ≤ Q
      · obtain ⟨C, hC0, hC⟩ := mom_ker_torus H (k := 2 * q) (by omega) (by omega)
        refine ⟨C, hC0, fun _ _ n _ aD a t hD ha ha1 ht l hl x => ?_⟩
        have e : aeval (cov_L n aD a) (cov_P h t) =
            fun x y => cov_ker (cov_unit n) (1/7) (a / (1 + aD)) (cov_P h t) (y - x) := by
          ext x y; exact cov_aeval_ker _ _ _ _ x y
        rw [e, mom_DD_ker]
        exact (le_abs_self _).trans (hC n aD a t hD ha ha1 ht _ (mom_steps_ok l l)
          (by rw [mom_steps_length, hl]; ring) _)
      · exact ⟨0, le_rfl, fun a b => absurd ⟨a, b⟩ hq⟩
    choose C hC0 hC using h1
    refine ⟨∑ q ∈ range (Q + 1), C q, Finset.sum_nonneg fun q _ => hC0 q,
      fun n _ aD a t hD ha ha1 ht l hl hl' x => ?_⟩
    refine (hC l.length hl hl' n aD a t hD ha ha1 ht l rfl x).trans ?_
    have h2 := Finset.single_le_sum (f := C) (fun q _ => hC0 q) (Finset.mem_range.2 (Nat.lt_succ_of_le hl'))
    have : 0 < t := by linarith
    gcongr
  obtain ⟨C, hC0, hC⟩ := hE
  have hcp := H.c_pos (by omega : 2 ≤ N) h0
  set K : ℝ := 4 + 2 * Q with hK
  have hK0 : 4 ≤ K := by rw [hK]; have : (0:ℝ) ≤ Q := Nat.cast_nonneg _; linarith
  refine ⟨(cov_c f)⁻¹ * (C * (K ^ (2 * Q + 2))), by positivity,
    fun n _ aD a hD ha ha1 r R hr hLip l l' hl hl2 hl' hl2' x x' => ?_⟩
  have L := cov_len_ok (n := n)
  set Z := cov_Z h (cov_L n aD a) (cov_Dd (cov_unit n) (1/7) (a / (1 + aD)))
    (cov_Fd (cov_unit n) (1/7) (a / (1 + aD))) fun u => Set.Ioc (r u) (R u) with hZ
  set mx : ℝ := max (max (r x) (r x')) (cov_len (x - x')) with hmx
  have hmx1 : 1 ≤ mx := (hr x).trans ((le_max_left _ _).trans (le_max_left _ _))
  set c : norm_Site 4 n → ℝ := fun v => mom_D l (Pi.single v 1) x with hc
  set c' : norm_Site 4 n → ℝ := fun v => mom_D l' (Pi.single v 1) x' with hc'
  have hDD : ∀ (S : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (l l' : List (Fin 4 × Bool)) (x x' : norm_Site 4 n),
      mom_DD S l l' x x' = ∑ v, ∑ v', mom_D l (Pi.single v 1) x * mom_D l' (Pi.single v' 1) x' * S v v' := by
    intro S l l' x x'
    rw [mom_DD_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hQ0 : (0:ℝ) ≤ Q := Nat.cast_nonneg _
  have hmain := mom_noise (ρ := fun x y => cov_len (x - y)) H (by omega) h0 (cov_L_op (n := n) hD ha ha1) L.self L.symm L.tri
    (cov_lam_rng L _ _) (cov_Dd_rng L _ _) (cov_Fd_rng L _ _) (fun u => Set.Ioc (r u) (R u))
    (fun u => Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith [hr u]))) (fun u => measurableSet_Ioc)
    c c' (a := l.length) (b := l'.length) (m := max (mx / K) 1) hC0 (lt_max_of_lt_right one_pos)
    (fun t ht => by
      have ht1 := (le_max_right _ _).trans_lt ht
      have := hC n aD a t hD ha.le ha1 (by linarith) l hl hl2 x
      rwa [hDD] at this)
    (fun t ht => by
      have ht1 := (le_max_right _ _).trans_lt ht
      have := hC n aD a t hD ha.le ha1 (by linarith) l' hl' hl2' x'
      rwa [hDD] at this)
    (fun u t ht hv hv' => by
      obtain ⟨v, hv, hvu⟩ := hv
      obtain ⟨v', hv', hvu'⟩ := hv'
      have ht1 : 1 < t := (hr u).trans_lt ht.1
      have a1 : (cov_len (x - v) : ℝ) ≤ Q := by exact_mod_cast (mom_D_len l v x hv).trans hl2
      have a2 : (cov_len (x' - v') : ℝ) ≤ Q := by exact_mod_cast (mom_D_len l' v' x' hv').trans hl2'
      have a3 : (cov_len (x - u) : ℝ) ≤ cov_len (x - v) + cov_len (v - u) := by exact_mod_cast L.tri x v u
      have a4 : (cov_len (x' - u) : ℝ) ≤ cov_len (x' - v') + cov_len (v' - u) := by exact_mod_cast L.tri x' v' u
      have a5 : (cov_len (x - x') : ℝ) ≤ cov_len (x - u) + cov_len (x' - u) := by
        have := L.tri x u x'
        rw [L.symm u x'] at this
        exact_mod_cast this
      have a6 : (Q:ℝ) ≤ Q * t := le_mul_of_one_le_right hQ0 ht1.le
      have b1 := (abs_le.1 (hLip x u)).1
      have b2 := (abs_le.1 (hLip x' u)).1
      have b3 := ht.1
      refine max_lt ?_ ht1
      rw [div_lt_iff₀ (by linarith), hK]
      refine max_lt (max_lt ?_ ?_) ?_ <;> nlinarith)
  have hq := cov_q_le hcp hD
  have e : mom_DD (mom_Zt h f n aD a r R) l l' x x' = (7 * cov_c f * (1 + aD))⁻¹ * ∑ v, ∑ v', c v * c' v' * Z v v' := by
    rw [hDD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [mom_Zt, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul, abs_of_nonneg hq.1, mul_assoc (cov_c f)⁻¹]
  refine mul_le_mul hq.2 (hmain.trans ?_) (abs_nonneg _) (by positivity)
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  set p := l.length + l'.length + 2 with hp
  have hpQ : p ≤ 2 * Q + 2 := by omega
  calc ((max (mx / K) 1) ^ p)⁻¹ ≤ ((mx / K) ^ p)⁻¹ := by
        gcongr; exact le_max_left _ _
    _ = K ^ p * (mx ^ p)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
    _ ≤ K ^ (2 * Q + 2) * (mx ^ p)⁻¹ := by gcongr; linarith

end torus
end Rg
