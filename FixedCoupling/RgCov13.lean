import FixedCoupling.RgCov12

/-!
notes/small_coupling_revised.tex, Section sec:split, Lemma lem:split, for convolution kernels on any abelian group, so
also on `ℤ⁴`: `φ*_t(λ) = ∫ ∑ᵢ B_{t,v,i} B*_{t,v,i} dv` with kernels of finite support, of range below `2t` and diagonal for `t ≤ 1`.
`cov_lemma1b_f0`, `cov_CZ_f0`: the main results for the cutoff function `f₀` of the text, without hypotheses on it.
`cov_CZ_inv`: the Fourier integral `C` on `ℤ⁴` satisfies `((1+a_Δ)(-Δ) + a) C = δ₀`.
Difference: the splitting of the field with `R(u)` is proved on tori only (`RgCov6`).
-/

open MeasureTheory Polynomial
open scoped Real

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

section alg
variable {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]

/-- The adjoint kernel `b*(x) = b(-x)`. -/
noncomputable def cov_dag : cov_Alg G →ₐ[ℝ] cov_Alg G :=
  AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ (negAddMonoidHom : G →+ G)

lemma cov_dag_s (x : G) : cov_dag (cov_s x) = cov_s (-x) := by
  simp [cov_dag, cov_s, AddMonoidAlgebra.mapDomainAlgHom]

lemma cov_dag_coeff (b : cov_Alg G) (x : G) : (cov_dag b).coeff x = b.coeff (-x) := by
  have := Finsupp.mapDomain_apply' (f := (negAddMonoidHom : G →+ G)) Set.univ b.coeff
    (Set.subset_univ _) (fun a _ c _ h => neg_injective h) (Set.mem_univ (-x))
  simp only [negAddMonoidHom_apply, neg_neg] at this
  exact this

lemma cov_dag_al (e : ι → G) (k m2 : ℝ) : cov_dag (cov_al e k m2) = cov_al e k m2 := by
  simp only [cov_al, map_smul, map_add, map_sum, map_sub, map_one, cov_dag_s, neg_neg]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by abel

/-- The kernels `B_{t,v,i}` on any abelian group, for instance `ℤ⁴`. -/
noncomputable def cov_bk (h : ℝ → ℝ) (e : ι → G) (k m2 t v : ℝ) :
    Unit ⊕ (Option ι ⊕ Option ι) → cov_Alg G
  | .inl _ => aeval (cov_al e k m2) (cov_A h t v)
  | .inr (.inl none) => aeval (cov_al e k m2) (cov_D h t v) * (√(k * m2) • 1)
  | .inr (.inl (some i)) => aeval (cov_al e k m2) (cov_D h t v) * (√k • (cov_s (e i) - 1))
  | .inr (.inr none) => aeval (cov_al e k m2) (cov_E h t v) *
      (√(4 - 4 * k * Fintype.card ι - k * m2) • 1)
  | .inr (.inr (some i)) => aeval (cov_al e k m2) (cov_E h t v) * (√k • (cov_s (e i) + 1))

/-- `A² + λD² + (4-λ)E² = ∑ᵢ Bᵢ Bᵢ*` for the convolution kernels. -/
theorem cov_bk_sum (e : ι → G) {k m2 : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m2)
    (h4 : 4 * k * Fintype.card ι + k * m2 ≤ 4) (t v : ℝ) :
    aeval (cov_al e k m2) (cov_R h t v) = ∑ i, cov_bk h e k m2 t v i * cov_dag (cov_bk h e k m2 t v i) := by
  have hd : ∀ p : ℝ[X], cov_dag (aeval (cov_al e k m2) p) = aeval (cov_al e k m2) p := fun p => by
    rw [← Polynomial.aeval_algHom_apply, cov_dag_al]
  have e1 : ∀ (P : cov_Alg G) (b : ℝ), 0 ≤ b → P * (√b • 1) * (P * (√b • 1)) = b • P ^ 2 := by
    intro P b hb
    have := Real.mul_self_sqrt hb
    rw [mul_smul_comm, mul_one, smul_mul_smul_comm, this, pow_two]
  have hs : ∀ i, cov_s (e i) * cov_s (-e i) = (1 : cov_Alg G) := fun i => by
    rw [cov_s_mul, add_neg_cancel, cov_s_zero]
  have e2 : ∀ (P : cov_Alg G) i, P * (√k • (cov_s (e i) - 1)) * (P * (√k • (cov_s (-e i) - 1))) =
      P ^ 2 * (k • ((2:ℝ) • 1 - cov_s (e i) - cov_s (-e i))) := by
    intro P i
    have h1 := Real.mul_self_sqrt hk
    rw [mul_mul_mul_comm, smul_mul_smul_comm, h1, pow_two, two_smul]
    congr 2
    linear_combination hs i
  have e3 : ∀ (P : cov_Alg G) i, P * (√k • (cov_s (e i) + 1)) * (P * (√k • (cov_s (-e i) + 1))) =
      P ^ 2 * ((4 * k) • 1 - k • ((2:ℝ) • 1 - cov_s (e i) - cov_s (-e i))) := by
    intro P i
    have h1 := Real.mul_self_sqrt hk
    rw [mul_mul_mul_comm, smul_mul_smul_comm, h1, pow_two, mul_comm 4 k, ← smul_smul, ← smul_sub]
    congr 2
    rw [two_smul, show (4:ℝ) • (1 : cov_Alg G) = 1 + 1 + 1 + 1 by
      rw [show (4:ℝ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]]
    linear_combination hs i
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [cov_bk, map_mul, map_smul, map_sub, map_add, map_one, cov_dag_s, hd, Finset.univ_unique,
    Finset.sum_singleton]
  rw [e1 _ _ (mul_nonneg hk hm), e1 _ _ (by linarith)]
  simp only [e2, e3]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, cov_R]
  simp only [map_add, map_mul, map_pow, aeval_X, map_sub, map_ofNat]
  set Y := ∑ i, ((2:ℝ) • (1 : cov_Alg G) - cov_s (e i) - cov_s (-e i)) with hS
  have hal : cov_al e k m2 = k • Y + (k * m2) • 1 := by rw [cov_al, smul_add, smul_smul]
  have h4' : (4 : cov_Alg G) = (4:ℝ) • 1 := by rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  set A := aeval (cov_al e k m2) (cov_A h t v)
  set D := aeval (cov_al e k m2) (cov_D h t v)
  set E := aeval (cov_al e k m2) (cov_E h t v)
  rw [h4', hal]
  simp only [Algebra.smul_def, mul_one, map_mul, map_sub]
  ring

/-- **Lemma `lem:split`, first claim, for the kernels** on any abelian group: `φ*_t(λ)` has the kernel
`∫ ∑ᵢ (B_{t,v,i} B*_{t,v,i})(x) dv`. -/
theorem cov_ker_split (H : cov_Cut N h f) (hN : 1 ≤ N) (e : ι → G) {k m2 : ℝ} (hk : 0 ≤ k)
    (hm : 0 ≤ m2) (h4 : 4 * k * Fintype.card ι + k * m2 ≤ 4) {t : ℝ} (ht : 0 < t) (x : G) :
    cov_ker e k m2 (cov_P h t) x = ∫ v in (-(1/2):ℝ)..(1/2),
      (∑ i, cov_bk h e k m2 t v i * cov_dag (cov_bk h e k m2 t v i)).coeff x := by
  have h1 : ∀ v, (∑ i, cov_bk h e k m2 t v i * cov_dag (cov_bk h e k m2 t v i)).coeff x =
      ∑ n ∈ Finset.range (2 * cov_K t + 2), (cov_R h t v).coeff n * ((cov_al e k m2) ^ n).coeff x := by
    intro v
    rw [← cov_bk_sum e hk hm h4, aeval_eq_sum_range' (n := 2 * cov_K t + 2)
      (by have := cov_R_deg h t v; omega), AddMonoidAlgebra.coeff_sum, sum_apply]
    exact Finset.sum_congr rfl fun n _ => by
      rw [AddMonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul]
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum fun n _ => ((cov_R_cc H t n).mul_const _).intervalIntegrable _ _,
    cov_ker, aeval_eq_sum_range' (n := 2 * cov_K t + 2) (by have := cov_P_natDegree_le h t; omega),
    AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_mul_const, ← cov_split_coeff H hN ht, AddMonoidAlgebra.coeff_smul,
    _root_.smul_apply, smul_eq_mul]

lemma cov_poly_rng {e : ι → G} {l : G → ℕ} (L : cov_Len e l) (k m2 : ℝ) {p : ℝ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (x : G) (hx : (aeval (cov_al e k m2) p).coeff x ≠ 0) : l x ≤ d := by
  by_contra hc
  exact hx (cov_ker_rng L k m2 p x (hp.trans_lt (not_le.1 hc)))

/-- The kernels `B_{t,v,i}` have range below `2t`, and are diagonal for `t ≤ 1`. -/
theorem cov_bk_range {e : ι → G} {l : G → ℕ} (L : cov_Len e l) (h : ℝ → ℝ) (k m2 : ℝ) {t : ℝ}
    (ht : 0 < t) (v : ℝ) (i : Unit ⊕ (Option ι ⊕ Option ι)) (x : G)
    (hx : (cov_bk h e k m2 t v i).coeff x ≠ 0) : (l x : ℝ) < 2 * t ∧ (t ≤ 1 → l x = 0) := by
  classical
  have hs : ∀ y : G, l y ≤ 1 → ∀ x, (cov_s y).coeff x ≠ 0 → l x ≤ 1 := fun y hy x hx => by
    rw [cov_s, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hx
    split_ifs at hx with hyx
    · rw [hyx]; exact hy
    · exact absurd rfl hx
  have h1 : ∀ x, (1 : cov_Alg G).coeff x ≠ 0 → l x ≤ 1 := by
    rw [← cov_s_zero]; exact hs 0 (by rw [L.zero]; exact Nat.zero_le _)
  have h2 : ∀ (b : ℝ) (Y : cov_Alg G), (∀ x, Y.coeff x ≠ 0 → l x ≤ 1) →
      ∀ x, (b • Y).coeff x ≠ 0 → l x ≤ 1 := fun b Y hY x hx => hY x fun h0 => hx (by
    rw [AddMonoidAlgebra.coeff_smul, _root_.smul_apply, h0, smul_zero])
  have h3 : ∀ i, ∀ x, (cov_s (e i) - 1).coeff x ≠ 0 → l x ≤ 1 := fun i x hx => by
    by_contra hc
    apply hx
    rw [AddMonoidAlgebra.coeff_sub, _root_.sub_apply]
    rw [not_not.1 fun h0 => hc (hs _ (L.step i) x h0), not_not.1 fun h0 => hc (h1 x h0), sub_zero]
  have h3' : ∀ i, ∀ x, (cov_s (e i) + 1).coeff x ≠ 0 → l x ≤ 1 := fun i x hx => by
    by_contra hc
    apply hx
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply]
    rw [not_not.1 fun h0 => hc (hs _ (L.step i) x h0), not_not.1 fun h0 => hc (h1 x h0), add_zero]
  have key : cov_K t = 0 ∧ l x = 0 ∨ l x ≤ cov_K t + 1 ∧ cov_K t ≠ 0 := by
    by_cases h0 : cov_K t = 0
    · left; refine ⟨h0, ?_⟩
      rcases i with i | (_ | i) | (_ | i)
      · exact Nat.le_zero.1 (cov_poly_rng L k m2 ((cov_A_deg h t v).trans h0.le) x hx)
      all_goals simp [cov_bk, cov_D, cov_E, cov_B_zero h t v h0] at hx
    · right; refine ⟨?_, h0⟩
      have hD := cov_poly_rng L k m2 (cov_D_deg h t v)
      have hE := cov_poly_rng L k m2 (cov_E_deg h t v)
      rcases i with i | (_ | i) | (_ | i)
      · exact (cov_poly_rng L k m2 (cov_A_deg h t v) x hx).trans (Nat.le_succ _)
      · exact cov_sup_mul L.add hD (h2 _ _ h1) x hx
      · exact cov_sup_mul L.add hD (h2 _ _ (h3 i)) x hx
      · exact cov_sup_mul L.add hE (h2 _ _ h1) x hx
      · exact cov_sup_mul L.add hE (h2 _ _ (h3' i)) x hx
  rcases key with ⟨_, h5⟩ | ⟨h5, h6⟩
  · rw [h5]; exact ⟨by simpa using ht, fun _ => rfl⟩
  · rcases cov_K_range ht with h7 | ⟨h7, h8⟩
    · exact absurd h7 h6
    · have : (l x : ℝ) ≤ cov_K t + 1 := by exact_mod_cast h5
      exact ⟨by linarith, fun h => by linarith⟩

end alg

/-! ### The cutoff of the text -/

lemma cov_f0_zero (N : ℕ) : cov_f0 N 0 ≠ 0 := by simp [cov_f0]

/-- The value of `f₀` away from zero, as printed in the text. -/
lemma cov_f0_eq (N : ℕ) {x : ℝ} (hx : x / (2 * N) ≠ 0) :
    cov_f0 N x = (Real.sin (x / (2 * N)) / (x / (2 * N))) ^ N := by
  rw [cov_f0, Real.sinc_of_ne_zero hx]

/-- Lemma 1 (b) for the cutoff of the text, `N₀ ≥ p + 12`, `|α| + |β| ≤ 2p + 8`. -/
theorem cov_lemma1b_f0 {N p : ℕ} (hN : p + 12 ≤ N) :
    ∃ C, 0 ≤ C ∧ ∀ (L σ aD a T : ℝ) (j jm : ℕ), 2 ≤ L → L⁻¹ < σ → σ ≤ 1 → |aD| ≤ 1/2 → 0 ≤ a →
      a ≤ 1 → (jm < j → 1/2 * L ^ (2 * (j - jm)) ≤ L ^ (2 * j) * a) →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ 2 * p + 8 → ∀ z,
      |cov_diffs as (cov_Gam (cov_spl (1 / (2 * N)) (N - 1)) (cov_f0 N) cov_unitZ aD a
        (cov_Tj L σ j) T) z| ≤
        C * (σ ^ (2 + as.length))⁻¹ * (2 ^ (j - jm))⁻¹ * (L ^ ((2 + as.length) * j))⁻¹ :=
  cov_lemma1b (cov_cut_f0 (by omega)) (cov_f0_zero N) (by omega)

/-- The decomposition on `ℤ⁴` for the cutoff of the text. -/
theorem cov_CZ_f0 {N : ℕ} (hN : 4 ≤ N) {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (x : Fin 4 → ℤ) :
    cov_CZ aD a x = (7 * cov_c (cov_f0 N) * (1 + aD))⁻¹ * ∫ t in Set.Ioi (0:ℝ),
      t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P (cov_spl (1 / (2 * N)) (N - 1)) t) x :=
  ((cov_CZ_dec (cov_cut_f0 (by omega)) hN (cov_f0_zero N) hD ha ha1).2 x).2

/-- The Fourier integral `C` is a fundamental solution: `((1+a_Δ)(-Δ) + a) C = δ₀` on `ℤ⁴`. -/
theorem cov_CZ_inv {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1) (x : Fin 4 → ℤ) :
    (1 + aD) * ∑ i, (2 * cov_CZ aD a x - cov_CZ aD a (x + cov_unitZ i) - cov_CZ aD a (x - cov_unitZ i)) +
      a * cov_CZ aD a x = if x = 0 then 1 else 0 := by
  have hD' := abs_le.1 hD
  have hD1 : 0 < 1 + aD := by linarith
  have hpi := Real.pi_pos
  set s : (Fin 4 → ℝ) → ℝ := fun p => (1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) + a with hs
  have hint : IntegrableOn (fun p => 1 / s p) cov_box4 :=
    (cov_CZ_dec (cov_cut_f0 (N := 4) (by norm_num)) le_rfl (cov_f0_zero 4) hD ha ha1).1
  have hi : ∀ y, IntegrableOn (fun p => Real.cos (cov_dot p y) / s p) cov_box4 := fun y => by
    have hc : Continuous fun p : Fin 4 → ℝ => Real.cos (cov_dot p y) := by unfold cov_dot; fun_prop
    have hsc : Continuous s := by rw [hs]; fun_prop
    refine Integrable.mono' hint.norm (hc.measurable.div hsc.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_div, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
  have hdot : ∀ p i, cov_dot p (cov_unitZ i) = p i := fun p i => by
    rw [cov_dot, Finset.sum_eq_single i]
    · simp [cov_unitZ]
    · intro j _ hj; simp [cov_unitZ, hj]
    · simp
  have hd : ∀ i, 2 * cov_CZ aD a x - cov_CZ aD a (x + cov_unitZ i) - cov_CZ aD a (x - cov_unitZ i) =
      ((2 * π) ^ 4)⁻¹ * ∫ p in cov_box4, (2 - 2 * Real.cos (p i)) * (Real.cos (cov_dot p x) / s p) := by
    intro i
    have e : ∀ p, (2 - 2 * Real.cos (p i)) * (Real.cos (cov_dot p x) / s p) =
        2 * (Real.cos (cov_dot p x) / s p) - Real.cos (cov_dot p (x + cov_unitZ i)) / s p -
          Real.cos (cov_dot p (x - cov_unitZ i)) / s p := fun p => by
      have h1 := cov_dot_add p (x - cov_unitZ i) (cov_unitZ i)
      rw [sub_add_cancel, hdot] at h1
      rw [show cov_dot p (x - cov_unitZ i) = cov_dot p x - p i by linarith, cov_dot_add, hdot,
        Real.cos_add, Real.cos_sub]
      ring
    simp only [e]
    have j1 : IntegrableOn (fun p => 2 * (Real.cos (cov_dot p x) / s p)) cov_box4 := (hi x).const_mul 2
    have j2 : IntegrableOn (fun p => 2 * (Real.cos (cov_dot p x) / s p) -
      Real.cos (cov_dot p (x + cov_unitZ i)) / s p) cov_box4 := j1.sub (hi _)
    rw [integral_sub j2 (hi _), integral_sub j1 (hi _), integral_const_mul]
    simp only [cov_CZ]; ring
  have hi2 : ∀ i, IntegrableOn (fun p : Fin 4 → ℝ => (2 - 2 * Real.cos (p i)) *
      (Real.cos (cov_dot p x) / s p)) cov_box4 := fun i => by
    refine Integrable.bdd_mul (c := 4) (hi x) (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (p i), Real.cos_le_one (p i)]
  simp only [hd]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hi2 i]
  have h1 : (1 + aD) * (((2 * π) ^ 4)⁻¹ * ∫ p in cov_box4, ∑ i, (2 - 2 * Real.cos (p i)) *
      (Real.cos (cov_dot p x) / s p)) + a * cov_CZ aD a x =
      ((2 * π) ^ 4)⁻¹ * ∫ p in cov_box4, Real.cos (cov_dot p x) := by
    have e : ∫ p in cov_box4, Real.cos (cov_dot p x) = ∫ p in cov_box4,
        ((1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) * (Real.cos (cov_dot p x) / s p) +
          a * (Real.cos (cov_dot p x) / s p)) := by
      refine integral_congr_ae ?_
      filter_upwards [cov_sym_pos hD ha] with p hp
      have hsp : s p ≠ 0 := by
        have : s p = 7 * (1 + aD) * cov_sym (1/7) (a / (1 + aD)) p := by
          rw [cov_sym]; simp only [hs]; field_simp
        rw [this]; positivity
      rw [← Finset.sum_mul, ← mul_assoc, ← add_mul]
      change _ = s p * _
      field_simp
    rw [e, integral_add ((integrable_finsetSum _ fun i _ => hi2 i).const_mul _) ((hi x).const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [cov_CZ]; ring
  rw [h1]
  have h2 := cov_ker_cos (1/7) 0 1 x
  simp only [eval_one, one_mul] at h2
  rw [← h2, cov_ker, map_one, ← cov_s_zero, cov_s, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

end Rg
