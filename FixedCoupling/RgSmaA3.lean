import FixedCoupling.RgCrB3

/-!
# Package P1, part 3: the covariance above the cut is strictly positive

`sma_C1_pos`. In the eigenbasis of `-Δ+m²` the eigenvalue is `c ∫_T^∞ t φ*_t(θ) dt` with `φ*_t(θ) ≥ f₀(tθ)²`, and `f₀` vanishes on a discrete set only.
-/
open Finset MeasureTheory Filter Topology Matrix Polynomial
open scoped Real
namespace Rg

lemma sma_phi_ge {Nh : ℕ} {h f : ℝ → ℝ} (H : cov_Cut Nh h f) (hN : 1 ≤ Nh) {t θ : ℝ} (ht : 0 < t) (hθ : |θ| ≤ π) : f (t * θ) ^ 2 ≤ cov_phi f t θ := by
  obtain ⟨C, C0, hC⟩ := H.sq_decay
  have b1 : ∀ x, f x ^ 2 ≤ C := fun x => by
    refine le_trans (le_mul_of_one_le_right (sq_nonneg _) ?_) (hC x)
    exact one_le_pow₀ (by linarith [abs_nonneg x])
  have s : Summable fun n : ℤ => f (t * (θ + 2 * π * n)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (f := fun n : ℤ => (if n = 0 then C else 0) + C / t ^ 2 * (1 / (n:ℝ) ^ 2)) (fun n => ?_)
      ((hasSum_ite_eq (0:ℤ) C).summable.add ((Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)).mul_left _))
    by_cases hn : n = 0
    · subst hn; simpa using b1 _
    · rw [ite_eq_right hn, zero_add]
      have n1 : (1:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      set x := t * (θ + 2 * π * n) with hx
      have h1 : |(n:ℝ)| ≤ |θ + 2 * π * n| := by
        have h3 := abs_sub_abs_le_abs_sub (2 * π * n) (-θ)
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, add_comm] at h3
        nlinarith [Real.pi_gt_three]
      have h2 : t * |(n:ℝ)| ≤ 1 + |x| := by rw [hx, abs_mul, abs_of_pos ht]; nlinarith
      have h4 : (t * |(n:ℝ)|) ^ 2 ≤ (1 + |x|) ^ (2 * Nh) := by
        calc _ ≤ (1 + |x|) ^ 2 := by gcongr
          _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by omega)
      have h5 := (mul_le_mul_of_nonneg_left h4 (sq_nonneg (f x))).trans (hC x)
      rw [mul_pow, sq_abs] at h5
      have hn2 : (0:ℝ) < (n:ℝ) ^ 2 := by rw [← sq_abs]; positivity
      have : f x ^ 2 ≤ C / (t ^ 2 * (n:ℝ) ^ 2) := by rwa [le_div_iff₀ (by positivity)]
      refine this.trans (le_of_eq (by field_simp))
  have := s.le_tsum 0 fun n _ => sq_nonneg _
  simpa [cov_phi] using this

/-- An interval above `T` on which `f₀(tθ) ≠ 0`. -/
lemma sma_f0_ne {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 0 ≤ T) : ∃ a b : ℝ, T ≤ a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b, cov_f0 N (t * θ) ≠ 0 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨k, hk⟩ := exists_nat_ge (T * θ / (2 * N * π) + 1)
  refine ⟨2 * N * (k * π) / θ, 2 * N * ((k + 1) * π) / θ, ?_, by gcongr; linarith, fun t ht => ?_⟩
  · rw [le_div_iff₀ hθ]
    have : T * θ / (2 * N * π) ≤ k := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · rw [Set.mem_Ioo, div_lt_iff₀ hθ, lt_div_iff₀ hθ] at ht
    set x := t * θ / (2 * N) with hx
    have h1 : k * π < x := by rw [hx, lt_div_iff₀ (by positivity)]; linarith [ht.1]
    have h2 : x < (k + 1) * π := by rw [hx, div_lt_iff₀ (by positivity)]; linarith [ht.2]
    have x0 : 0 < x := lt_of_le_of_lt (by positivity) h1
    unfold cov_f0
    refine pow_ne_zero _ ?_
    rw [← hx, Real.sinc_of_ne_zero x0.ne']
    refine div_ne_zero (fun hs => ?_) x0.ne'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    rw [← hn] at h1 h2
    have a1 := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
    have a2 := lt_of_mul_lt_mul_right h2 Real.pi_pos.le
    have a3 : (k:ℤ) < n := by exact_mod_cast a1
    have a4 : n < (k:ℤ) + 1 := by exact_mod_cast a2
    omega

theorem sma_C1_pos {Nc : ℕ} (hN : 2 ≤ Nc) {M : ℕ} [NeZero M] {m2 T : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) :
    (Matrix.of fun x y : Fin 4 → ZMod M => crB_G (st_cuth Nc) (cov_f0 Nc) M m2 T (y - x)).PosDef := by
  have H := cov_cut_f0 hN
  have h0 := cov_f0_zero Nc
  have h4 : 4 * (1/7 : ℝ) * Fintype.card (Fin 4) + 1/7 * m2 ≤ 4 := by simp; linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (crB_G_psd H hN h0 hm hm1 hT).1 fun w hw => ?_
  have hc := H.c_pos hN h0
  have L := cov_lam_pos (cov_unit M) (by norm_num : (0:ℝ) < 1/7) hm
  have q : ((algebraMap ℝ _ 4 : Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ) - cov_lam (cov_unit M) (1/7) m2).PosSemidef := by
    rw [show (algebraMap ℝ (Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ) 4) = 4 from map_ofNat _ 4, cov_lam_sq' (cov_unit M) (by norm_num) h4]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have := Matrix.posSemidef_conjTranspose_mul_self (cov_Fd (cov_unit M) (1/7) m2 i)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set e1 := L.1.eigenvectorBasis with he1
  set μ := L.1.eigenvalues with hμ
  set Q : ℝ → ℝ := fun t => t * ∑ x, ∑ y, w x * w y * (aeval (cov_lam (cov_unit M) (1/7) m2) (cov_P (st_cuth Nc) t)) x y with hQ
  have hi := fun z => crB_int H hN h0 hm hm1 hT (M := M) z
  have eQ : ∀ t : ℝ, Q t = ∑ x, ∑ y, w x * w y * (t * cov_ker (cov_unit M) (1/7) m2 (cov_P (st_cuth Nc) t) (y - x)) := fun t => by
    simp only [hQ, Finset.mul_sum, cov_aeval_ker]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have iQ : IntegrableOn Q (Set.Ioi T) := by
    rw [funext eQ]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi (y - x)).const_mul _
  have e : star w ⬝ᵥ (Matrix.of fun x y : Fin 4 → ZMod M => crB_G (st_cuth Nc) (cov_f0 Nc) M m2 T (y - x)) *ᵥ w = (7 * cov_c (cov_f0 Nc))⁻¹ * ∫ t in Set.Ioi T, Q t := by
    simp only [eQ]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi (y - x)).const_mul _, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => (hi (y - x)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul, crB_G]; ring
  have sp : ∀ t, Q t = t * ∑ k, (cov_P (st_cuth Nc) t).eval (μ k) * (∑ x, w x * e1 k x) ^ 2 := fun t => by
    simp only [hQ]
    congr 1
    simp only [cov_aeval_spec L.1, Finset.mul_sum, sq, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have μ0 : ∀ k, 0 < μ k := L.eigenvalues_pos
  have μ4 : ∀ k, μ k ≤ 4 := cov_eig_le L.1 q
  have Q0 : ∀ t, 0 < t → ∀ k, 0 ≤ (cov_P (st_cuth Nc) t).eval (μ k) := fun t ht k => cov_P_nonneg H (by omega) ht (μ0 k).le (μ4 k)
  obtain ⟨j, hj⟩ : ∃ j, ∑ x, w x * e1 j x ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hw
    have : WithLp.toLp 2 w = 0 := by
      refine e1.repr.injective ?_
      rw [map_zero]
      ext k
      rw [e1.repr_apply_apply, PiLp.zero_apply, ← hc k, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    simpa using congrArg WithLp.ofLp this
  obtain ⟨θ, hθ, θ0, θ1⟩ : ∃ θ, μ j = 2 - 2 * Real.cos θ ∧ 0 < θ ∧ θ ≤ π := by
    refine ⟨Real.arccos (1 - μ j / 2), ?_, ?_, Real.arccos_le_pi _⟩
    · rw [Real.cos_arccos (by linarith [μ4 j]) (by linarith [μ0 j])]; ring
    · exact Real.arccos_pos.2 (by linarith [μ0 j])
  obtain ⟨a, b, ha, hab, hf⟩ := sma_f0_ne (N := Nc) (by omega) θ0 hT
  rw [e]
  refine mul_pos (by positivity) ((setIntegral_pos_iff_support_of_nonneg_ae ?_ iQ).2 ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have t0 : 0 < t := lt_of_le_of_lt hT ht
    rw [sp]
    exact mul_nonneg t0.le (sum_nonneg fun k _ => mul_nonneg (Q0 t t0 k) (sq_nonneg _))
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo a b) fun t ht => ?_)
    · rw [Real.volume_Ioo]; simpa using hab
    · have tT : T < t := lt_of_le_of_lt ha ht.1
      have t0 : 0 < t := lt_of_le_of_lt hT tT
      refine ⟨ne_of_gt ?_, tT⟩
      rw [sp]
      refine mul_pos t0 (sum_pos' (fun k _ => mul_nonneg (Q0 t t0 k) (sq_nonneg _)) ⟨j, mem_univ _, mul_pos ?_ (by positivity)⟩)
      rw [hθ, ← cov_phi_eq_P H (by omega) t0]
      refine lt_of_lt_of_le ?_ (sma_phi_ge H (by omega) t0 (abs_le.2 ⟨by linarith, θ1⟩))
      have := hf t ht
      positivity
end Rg
