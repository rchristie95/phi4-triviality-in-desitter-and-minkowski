import FixedCoupling.RgLsB10
import FixedCoupling.RgShDef3
/-!
Package S4b (second half), part 11: rules for `lsB_Rp`, and **Theorem J** from it (`lsB_J`): (J1) by integration of the representation, (J2a) from (J2b)
along the segment from `0` to `χ` (`DQ(0) = 0` since `Q` is even, and a typical field is a smooth direction of size `u/S`).
-/
open Finset MeasureTheory
open scoped NNReal
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Rg

section rules
variable {P : ℕ} {S : ℝ} {M : ℕ} [NeZero M] {ω0 : norm_Site 4 M → ℝ} {A A' : ℝ} {U : Set (norm_Site 4 M → ℝ)} {Q Q' : (norm_Site 4 M → ℝ) → ℝ}
  {k k' : ∀ i : Fin 33, norm_Site 4 M → (Fin (2 * i + 1) → norm_Site 4 M) → ℝ}

theorem lsB_Rp.add (h : lsB_Rp P S ω0 A U Q k) (h' : lsB_Rp P S ω0 A' U Q' k') : lsB_Rp P S ω0 (A + A') U (fun χ => Q χ + Q' χ) (fun i x y => k i x y + k' i x y) where
  sm := h.sm.add h'.sm
  ev χ := by rw [h.ev, h'.ev]
  k0 i x y := add_nonneg (h.k0 i x y) (h'.k0 i x y)
  k3 i x j := by simp only [add_mul, sum_add_distrib]; exact add_le_add (h.k3 i x j) (h'.k3 i x j)
  k4 i j z := by
    refine le_trans (le_of_eq ?_) (add_le_add (h.k4 i j z) (h'.k4 i j z))
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rep f H hf := by
    obtain ⟨c, h1, h2⟩ := h.rep f H hf
    obtain ⟨c', h1', h2'⟩ := h'.rep f H hf
    refine ⟨fun i β y => c i β y + c' i β y, fun χ => ?_, fun i β y => ?_⟩
    · have : fderiv ℝ (fun χ => Q χ + Q' χ) χ = fderiv ℝ Q χ + fderiv ℝ Q' χ := fderiv_fun_add (h.sm.differentiable (by simp) χ) (h'.sm.differentiable (by simp) χ)
      rw [this, _root_.add_apply, h1, h1']
      simp only [add_mul, sum_add_distrib]
    · refine (abs_add_le _ _).trans ((add_le_add (h2 i β y) (h2' i β y)).trans (le_of_eq ?_))
      rw [← mul_add, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun x _ => by ring
  J2 χ hχ f H f' H' hf hf' := by
    have : iteratedFDeriv ℝ 2 (fun χ => Q χ + Q' χ) χ = iteratedFDeriv ℝ 2 Q χ + iteratedFDeriv ℝ 2 Q' χ :=
      iteratedFDeriv_add_apply (h.sm.contDiffAt.of_le (by exact_mod_cast mom_le 2)) (h'.sm.contDiffAt.of_le (by exact_mod_cast mom_le 2))
    rw [this, _root_.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.J2 χ hχ f H f' H' hf hf') (h'.J2 χ hχ f H f' H' hf hf'))

set_option maxHeartbeats 1000000 in
/-- (J2a). -/
theorem lsB_Rp.J2a (h : lsB_Rp P S ω0 A U Q k) (hU : Convex ℝ U) (hU0 : 0 ∈ U) (hS : 0 < S) {χ : norm_Site 4 M → ℝ} (hχ : χ ∈ U) {r : ℝ}
    (hr : lsB_Sd P S χ (fun _ => r)) {f H : norm_Site 4 M → ℝ} (hf : lsB_Sd P S f H) : |fderiv ℝ Q χ f| ≤ r * (A * ∑ x, ω0 x * H x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ Q) := h.sm.fderiv_right (by simp)
  have h0 : fderiv ℝ Q 0 f = 0 := by
    have := lsB_odd h.ev h.sm (n := 1) odd_one
    have := congrArg (fun T => T ![f]) this
    simpa [iteratedFDeriv_one_apply] using this
  set g : ℝ → ℝ := fun s => fderiv ℝ Q (s • χ) f with hg
  have h1 : ∀ s, HasDerivAt g (iteratedFDeriv ℝ 2 Q (s • χ) ![χ, f]) s := fun s => by
    have a1 : HasFDerivAt (fderiv ℝ Q) (fderiv ℝ (fderiv ℝ Q) (s • χ)) (s • χ) := ((hd.differentiable (by simp)) _).hasFDerivAt
    have a2 : HasDerivAt (fun s : ℝ => s • χ) χ s := by simpa using (hasDerivAt_id s).smul_const χ
    have a3 := (a1.comp_hasDerivAt s a2).clm_apply (hasDerivAt_const s f)
    simp only [map_zero, add_zero] at a3
    rw [iteratedFDeriv_two_apply]; exact a3
  have h2 : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 2 Q (s • χ) ![χ, f]‖ ≤ r * (A * ∑ x, ω0 x * H x) := fun s hs => by
    have a1 : s • χ ∈ U := by
      have := hU hχ hU0 hs.1 (sub_nonneg.2 hs.2) (by ring)
      simpa using this
    refine (h.J2 _ a1 χ _ f H hr hf).trans (le_of_eq ?_)
    rw [mul_left_comm]; congr 1; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) (fun s hs => (h1 s).hasDerivWithinAt) fun s hs => h2 s ⟨hs.1, hs.2.le⟩
  simpa [hg, h0] using h3
end rules

lemma lsB_prod_bd {M n : ℕ} [NeZero M] {P : ℕ} (S : ℝ) (β : Fin n → lsB_Di P) (y : Fin n → norm_Site 4 M) :
    ∃ C : ℝ, ∀ χ : norm_Site 4 M → ℝ, |∏ l, (S ^ ((β l).1 : ℕ) * norm_diffs (β l).2 χ (y l))| ≤ C * ‖χ‖ ^ n := by
  let T : Fin n → ((norm_Site 4 M → ℝ) →L[ℝ] ℝ) := fun l => LinearMap.toContinuousLinearMap ((LinearMap.proj (y l)).comp (norm_diffs (β l).2))
  refine ⟨∏ l, (|S ^ ((β l).1 : ℕ)| * ‖T l‖), fun χ => ?_⟩
  rw [abs_prod]
  calc _ ≤ ∏ l, ((|S ^ ((β l).1 : ℕ)| * ‖T l‖) * ‖χ‖) := by
        gcongr with l _
        rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ((T l).le_opNorm χ) (abs_nonneg _)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

lemma lsB_meas {M n : ℕ} [NeZero M] {P : ℕ} (S : ℝ) (β : Fin n → lsB_Di P) (y : Fin n → norm_Site 4 M) :
    Continuous fun χ : norm_Site 4 M → ℝ => ∏ l, (S ^ ((β l).1 : ℕ) * norm_diffs (β l).2 χ (y l)) :=
  continuous_finsetProd _ fun l _ => continuous_const.mul ((LinearMap.toContinuousLinearMap ((LinearMap.proj (y l)).comp (norm_diffs (β l).2)) : (norm_Site 4 M → ℝ) →L[ℝ] ℝ).continuous)

lemma lsB_Sd_iff {E : fl_Par} {m : ℕ} {f H : E.Site → ℝ} (h : sh_SmDir E m f H) : lsB_Sd E.q.P ((E.L:ℝ) ^ (E.J + m)) f H := ⟨h.slow, h.bd⟩

set_option maxHeartbeats 1000000 in
/-- **Theorem J.** -/
theorem lsB_J {E : fl_Par} {m : ℕ} {A C : ℝ} {c' : ℕ} {M g p : ℝ} {ω ω0 : E.Site → ℝ} {Q R : E.Fld → ℝ} {k} (hA : 1 ≤ A) (hC : A ≤ C) (hu : 0 < sh_u M g) (h00 : ∀ x, 0 ≤ ω0 x)
    (hω : ∀ x, ω0 x ≤ sh_u M g ^ c' * (g ^ 2 / (E.L : ℝ) ^ (2 * E.J) + g * (p * ω x) + sh_S E m ^ 2 * (p * ω x) ^ 2))
    (h : lsB_Rp E.q.P ((E.L:ℝ) ^ (E.J + m)) ω0 A (sh_Typ E m M g) Q k)
    (J3a : ∀ χ ∈ sh_Typ E m M g, ∀ f H, sh_SmDir E m f H → |fderiv ℝ R χ f| ≤ C * sh_u M g ^ 9 * g ^ 3 / (E.L : ℝ) ^ (3 * E.J) * ∑ x, H x)
    (J3b : ∀ χ ∈ sh_Typ E m M g, ∀ f H f' H', sh_SmDir E m f H → sh_SmDir E m f' H' →
      |iteratedFDeriv ℝ 2 R χ ![f, f']| ≤ C * sh_u M g ^ 9 * g ^ 3 / (E.L : ℝ) ^ (2 * E.J) * ∑ x, H x * H' x) :
    sh_J E m C c' M g p ω Q R (fun x => A * ω0 x) (fun i x y => k i x y / A) := by
  have A0 : 0 < A := by linarith
  have S0 : 0 < sh_S E m := lsB_S_pos E.L (E.J + m)
  have hexp : ∀ (n : ℕ), (1:ℝ) ≤ Real.exp (n / (100 * sh_S E m)) := fun n => Real.one_le_exp (by positivity)
  have hk3 : ∀ (i : Fin 33) x (j : Fin (2 * i + 1)), ∑ y, k i x y / A * Real.exp (cov_len (y j - x) / (100 * sh_S E m)) ≤ 1 := fun i x j => by
    rw [sum_congr rfl fun y _ => by rw [div_mul_eq_mul_div], ← sum_div, div_le_one A0]; exact h.k3 i x j
  have hk4 : ∀ (i : Fin 33) (j : Fin (2 * i + 1)) z, ∑ x, ∑ y, (if y j = z then k i x y / A * Real.exp (cov_len (z - x) / (100 * sh_S E m)) else 0) ≤ 1 := fun i j z => by
    have e : ∑ x, ∑ y, (if y j = z then k i x y / A * Real.exp (cov_len (z - x) / (100 * sh_S E m)) else 0) =
        (∑ x, ∑ y, (if y j = z then k i x y * Real.exp (cov_len (z - x) / (100 * sh_S E m)) else 0)) / A := by
      simp only [sum_div]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [e, div_le_one A0]; exact h.k4 i j z
  have hkA : ∀ i x y, 0 ≤ k i x y / A := fun i x y => div_nonneg (h.k0 i x y) A0.le
  refine ⟨fun x => mul_nonneg A0.le (h00 x), fun x => ?_, hkA, fun i x => ?_, fun i j z => ?_, fun i x j => (hk3 i x j).trans (by linarith),
    fun i j z => (hk4 i j z).trans (by linarith), ?_, fun χ hχ f H hf => ?_, fun χ hχ f H f' H' hf hf' => ?_, J3a, J3b⟩
  · rw [mul_assoc]; exact mul_le_mul hC (hω x) (h00 x) (by linarith)
  · exact (sum_le_sum fun y _ => le_mul_of_one_le_right (hkA i x y) (hexp _)).trans (hk3 i x ⟨0, by omega⟩)
  · refine (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_).trans ((hk4 i j z).trans (by linarith))
    split_ifs
    · exact le_mul_of_one_le_right (hkA i x y) (hexp _)
    · exact le_rfl
  · intro f H hf Ω _ μ _ χ F hχ hF hint
    obtain ⟨c, h1, h2⟩ := h.rep f H (lsB_Sd_iff hf)
    have hI : ∀ (i : Fin 33) (β : Fin (2 * i + 1) → lsB_Di E.q.P) (y : Fin (2 * i + 1) → E.Site), Integrable (fun o => (∏ l, (sh_S E m ^ ((β l).1 : ℕ) * norm_diffs (β l).2 (χ o) (y l))) * F o) μ := fun i β y => by
      obtain ⟨B, hB⟩ := lsB_prod_bd (sh_S E m) β y
      refine ((hint (2 * i + 1)).const_mul B).mono' (((lsB_meas (sh_S E m) β y).measurable.comp hχ).mul hF).aestronglyMeasurable (ae_of_all _ fun o => ?_)
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
    have e : ∫ o, fderiv ℝ Q (χ o) f * F o ∂μ = ∑ i, ∑ β, ∑ y, c i β y * ∫ o, (∏ l, (sh_S E m ^ ((β l).1 : ℕ) * norm_diffs (β l).2 (χ o) (y l))) * F o ∂μ := by
      have : ∀ o, fderiv ℝ Q (χ o) f * F o = ∑ i, ∑ β, ∑ y, c i β y * ((∏ l, (sh_S E m ^ ((β l).1 : ℕ) * norm_diffs (β l).2 (χ o) (y l))) * F o) := fun o => by
        rw [h1]; simp only [sum_mul, mul_assoc]; rfl
      simp only [this]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun β _ => integrable_finsetSum _ fun y _ => (hI i β y).const_mul _]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun β _ => integrable_finsetSum _ fun y _ => (hI i β y).const_mul _]
      refine sum_congr rfl fun β _ => ?_
      rw [integral_finsetSum _ fun y _ => (hI i β y).const_mul _]
      exact sum_congr rfl fun y _ => integral_const_mul _ _
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun β _ => (abs_sum_le_sum_abs _ _).trans ?_))
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (h2 i β y) (abs_nonneg _)).trans (le_of_eq ?_)
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    change sh_S E m ^ (2 * (i:ℕ)) * _ * _ = _
    field_simp
  · have hT := sh_Typ_ok E m M g
    have hr : lsB_Sd E.q.P ((E.L:ℝ) ^ (E.J + m)) χ (fun _ => sh_u M g / sh_S E m) := by
      refine ⟨fun x y => le_mul_of_one_le_left (by positivity) (hexp _), fun n hn w x => ?_⟩
      have h0 : 0 < sh_u M g / sh_S E m := by positivity
      have h1 : sh_Ph E m (sh_u M g / sh_S E m) χ ≤ 1 := le_of_lt hχ
      have := (norm_Phi_le_iff (by simpa using h0) χ zero_le_one).1 h1 n hn w x
      rw [Real.coe_toNNReal _ h0.le, one_mul, NNReal.coe_natCast, Nat.cast_pow] at this
      exact this
    refine (h.J2a hT.2.1 hT.2.2.2 S0 hχ hr (lsB_Sd_iff hf)).trans (le_of_eq ?_)
    simp only [mul_sum, mul_assoc]
  · refine (h.J2 χ hχ f H f' H' (lsB_Sd_iff hf) (lsB_Sd_iff hf')).trans (le_of_eq ?_)
    simp only [mul_sum, mul_assoc]
end Rg
