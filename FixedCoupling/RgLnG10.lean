import FixedCoupling.RgLnG9
/-!
Package S4a, the gas part of **Lemma 15** of `laststep.md`: `‖[t^i t'^j] F_Y‖ ≤ ρ^{-i} σ^{-j} (4/R)^{|Y|}`, and `[t^n] F_Y(t, t) = ∑_{i+j=n} [t^i t'^j] F_Y`.
-/
open Finset Filter Topology MeasureTheory
open scoped ContDiff Nat Real
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- A convergent power series determines the iterated derivatives. -/
lemma ln_coeff {h : ℂ → ℂ} {b : ℕ → ℂ} {r : ℝ} (hr : 0 < r) (H : ∀ t : ℂ, ‖t‖ < r → HasSum (fun n => t ^ n * b n) (h t)) (n : ℕ) :
    (n ! : ℂ)⁻¹ * iteratedDeriv n h 0 = b n := by
  set q : FormalMultilinearSeries ℂ ℂ ℂ := fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (b n) with hq
  have h1 : HasFPowerSeriesAt h q 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
    rw [zero_add]
    refine (H z (by simpa using hz)).congr_fun fun n => ?_
    simp [hq, FormalMultilinearSeries.coeff]
  obtain ⟨s, h2⟩ := h1
  have h3 := h2.factorial_smul 1 n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h3, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
  simp [hq]

/-- Double power series on the diagonal. -/
lemma ln_diag_coeff {h : ℂ → ℂ} {c : ℕ → ℕ → ℂ} {c1 : ℕ → ℂ → ℂ} {ρ σ A : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hc : ∀ i j, ‖c i j‖ ≤ ρ⁻¹ ^ i * σ⁻¹ ^ j * A)
    (h1 : ∀ i, ∀ t : ℂ, ‖t‖ < σ → HasSum (fun j => t ^ j * c i j) (c1 i t))
    (h2 : ∀ t : ℂ, ‖t‖ < ρ → ‖t‖ < σ → HasSum (fun i => t ^ i * c1 i t) (h t)) (n : ℕ) :
    (n ! : ℂ)⁻¹ * iteratedDeriv n h 0 = ∑ x ∈ antidiagonal n, c x.1 x.2 := by
  refine ln_coeff (b := fun n => ∑ x ∈ antidiagonal n, c x.1 x.2) (lt_min hρ hσ) (fun t ht => ?_) n
  obtain ⟨a1, a2⟩ := lt_min_iff.1 ht
  set F : ℕ × ℕ → ℂ := fun x => t ^ x.1 * (t ^ x.2 * c x.1 x.2) with hF
  have hs : Summable F := by
    have q1 : ‖t‖ * ρ⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hρ]; exact a1
    have q2 : ‖t‖ * σ⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hσ]; exact a2
    have s1 := (summable_geometric_of_lt_one (by positivity) q1).mul_of_nonneg (summable_geometric_of_lt_one (by positivity) q2)
      (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded (s1.mul_right A) fun x => ?_
    rw [hF, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖t‖ ^ x.1 * (‖t‖ ^ x.2 * ‖c x.1 x.2‖) ≤ ‖t‖ ^ x.1 * (‖t‖ ^ x.2 * (ρ⁻¹ ^ x.1 * σ⁻¹ ^ x.2 * A)) := by gcongr; exact hc _ _
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have h3 : HasSum F (h t) := by
    have e := hs.hasSum.prod_fiberwise fun i => (h1 i t a2).mul_left (t ^ i)
    have q := hs.hasSum
    rwa [← (h2 t a1 a2).unique e] at q
  have h4 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h3
  have h5 := h4.sigma fun n => hasSum_fintype _
  refine h5.congr_fun fun n => ?_
  rw [mul_sum, ← sum_coe_sort]
  refine sum_congr rfl fun x _ => ?_
  have hx := mem_antidiagonal.1 x.2
  simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hF]
  rw [← mul_assoc, ← pow_add, hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} [LinearOrder α] {G : SimpleGraph α}
variable {D : ℕ} {p : Seminorm ℝ E} {U : Set E} {κ R ρ σ : ℝ} {I : Finset (ℕ × ℕ)} {a : ℕ × ℕ → Finset α → E → ℂ}

/-- **Two parameters.** -/
theorem ln_app_tt (H : ln_Act2 G D p U κ R ρ σ I a) (Y : Finset α) :
    (∀ i j, ContDiffOn ℝ ∞ (ln_c2 G I a Y i j) U ∧ ∀ χ ∈ U, norm_T p (ln_c2 G I a Y i j) χ ≤
      ENNReal.ofReal (ρ⁻¹ ^ i * σ⁻¹ ^ j) * ENNReal.ofReal (4 / R) ^ Y.card) ∧
    ∀ χ ∈ U, ∀ n, (n ! : ℂ)⁻¹ * iteratedDeriv n (fun t => ln_Ft G I a Y t t χ) 0 = ∑ x ∈ antidiagonal n, ln_c2 G I a Y x.1 x.2 χ := by
  obtain ⟨Φ, h1, h2⟩ := ln_core H Y
  have hρ := H.hρ
  have hσ := H.hσ
  set T : ℕ → ℕ → C((Unit × ln_Dc σ) × ln_Dc ρ, ℂ) →L[ℝ] ℂ := fun i j => (ln_pe ()).comp ((ln_co Unit hσ j).comp (ln_co _ hρ i)) with hT
  have hTe : ∀ i j f, T i j f = ln_co Unit hσ j (ln_co _ hρ i f) () := fun _ _ _ => rfl
  have hTn : ∀ i j f, ‖T i j f‖ ≤ ρ⁻¹ ^ i * σ⁻¹ ^ j * ‖f‖ := fun i j f => by
    rw [hTe]
    refine ((ln_co Unit hσ j _).norm_coe_le_norm ()).trans ((ln_co_le hσ j _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (ln_co_le hρ i f) (by positivity)).trans (le_of_eq (by ring))
  have hAn : ∀ i, ∀ χ ∈ U, ln_co _ hρ i (Φ χ) ∈ ln_An Unit hσ.le := fun i χ hχ =>
    ln_co_mem hρ i _ _ (ln_An_closed _) fun θ k => ((h2 χ hχ).2.2.2 (ln_ci hρ.le θ)).const_mul _
  have e1 : ∀ i, ∀ χ ∈ U, ∀ t', ‖t'‖ ≤ σ → ln_c1 G I a Y i t' χ = ln_co _ hρ i (Φ χ) ((), ln_in σ hσ.le t') := fun i χ hχ t' ht' => by
    obtain ⟨e1, -, e3, -⟩ := h2 χ hχ
    rw [ln_co_deriv hρ i e3 _, ln_c1]
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
    filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) hρ] with t ht
    rw [e1, ln_in_val hρ.le (by simpa using ht), ln_in_val hσ.le ht']
  have e2 : ∀ i j, ∀ χ ∈ U, ln_c2 G I a Y i j χ = T i j (Φ χ) := fun i j χ hχ => by
    rw [hTe, ln_co_deriv hσ j (hAn i χ hχ) (), ln_c2]
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) hσ] with t' ht'
    exact e1 i χ hχ t' (by simpa using ht')
  refine ⟨fun i j => ⟨((T i j).contDiff.comp_contDiffOn h1).congr (e2 i j), fun χ hχ => ?_⟩, fun χ hχ n => ?_⟩
  · rw [ln_T_congrU H.op p (e2 i j) hχ]
    exact (ln_T_lin H.op p hχ ⊤ (by simp) _ (by positivity : 0 ≤ ρ⁻¹ ^ i * σ⁻¹ ^ j) (fun f _ => hTn i j f) h1 fun _ _ => trivial).trans
      (mul_le_mul_right (h2 χ hχ).2.1 _)
  · refine ln_diag_coeff (c := fun i j => ln_c2 G I a Y i j χ) (c1 := fun i t' => ln_c1 G I a Y i t' χ) (A := ‖Φ χ‖) hρ hσ (fun i j => ?_) (fun i t ht => ?_) (fun t ht ht' => ?_) n
    · rw [e2 i j χ hχ]; exact hTn i j _
    · have := ln_co_sum hσ (hAn i χ hχ) () ht
      rw [e1 i χ hχ t ht.le]
      exact this.congr_fun fun j => by rw [e2 i j χ hχ]; rfl
    · have := ln_co_sum hρ (h2 χ hχ).2.2.1 ((), ln_in σ hσ.le t) ht
      rw [(h2 χ hχ).1, ln_in_val hρ.le ht.le, ln_in_val hσ.le ht'.le] at this
      exact this.congr_fun fun i => by rw [e1 i χ hχ t ht'.le]
end Rg
