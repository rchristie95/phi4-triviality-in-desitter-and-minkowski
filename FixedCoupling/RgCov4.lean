import FixedCoupling.RgCov3

/-!
notes/small_coupling_revised.tex, Section sec:split, Lemma lem:split, for operators on a finite set.
* `cov_rng_aeval`, `cov_rng_graph`: a polynomial of degree `d` in a nearest-neighbour matrix has range `d`.
* `cov_mat_int`: `c M⁻¹ = ∫₀^∞ t P_t(M) dt` for a symmetric matrix `0 < M ≤ 4`.
* `cov_mat_split`, `cov_fac_sum`: `P_t(M) = ∫ ∑ᵢ Bᵢ Bᵢᵀ dv`. `cov_fac_range`: `Bᵢ` has range below `2t`, zero for `t ≤ 1`.
Difference: finite sets only, so tori but not `ℤ⁴`; for `ℤ⁴` see `RgCov7`, `RgCov12`, `RgCov13`. The operators and
their sums of squares are general here and are made concrete in `RgCov6`.
-/

open MeasureTheory Filter Topology Polynomial Matrix
open scoped Real

namespace Rg

/-! ### Finite range -/

section range
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M` has range at most `r` for the length `ρ`. -/
def cov_rng (ρ : V → V → ℕ) (r : ℕ) (M : Matrix V V ℝ) : Prop := ∀ x y, M x y ≠ 0 → ρ x y ≤ r

variable {ρ : V → V → ℕ}

omit [Fintype V] [DecidableEq V] in
lemma cov_rng.mono {r s : ℕ} {M : Matrix V V ℝ} (h : cov_rng ρ r M) (hrs : r ≤ s) : cov_rng ρ s M :=
  fun x y hxy => (h x y hxy).trans hrs

omit [Fintype V] in
lemma cov_rng_one (h0 : ∀ x, ρ x x = 0) : cov_rng ρ 0 (1 : Matrix V V ℝ) := fun x y hxy => by
  by_cases h : x = y
  · subst h; simp [h0]
  · exact absurd (Matrix.one_apply_ne h) hxy

omit [DecidableEq V] in
lemma cov_rng.mul (ht : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {r s : ℕ} {M M' : Matrix V V ℝ}
    (h : cov_rng ρ r M) (h' : cov_rng ρ s M') : cov_rng ρ (r + s) (M * M') := fun x z hxz => by
  rw [Matrix.mul_apply] at hxz
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
  exact (ht x y z).trans (add_le_add (h x y (left_ne_zero_of_mul hy)) (h' y z (right_ne_zero_of_mul hy)))

omit [Fintype V] [DecidableEq V] in
lemma cov_rng.transpose (hs : ∀ x y, ρ x y = ρ y x) {r : ℕ} {M : Matrix V V ℝ}
    (h : cov_rng ρ r M) : cov_rng ρ r Mᵀ := fun x y hxy => by rw [hs]; exact h y x hxy

lemma cov_rng.pow (h0 : ∀ x, ρ x x = 0) (ht : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {M : Matrix V V ℝ}
    (h : cov_rng ρ 1 M) (n : ℕ) : cov_rng ρ n (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact cov_rng_one h0
  | succ n ih => rw [pow_succ]; exact ih.mul ht h

lemma cov_aeval_apply (M : Matrix V V ℝ) (p : ℝ[X]) {D : ℕ} (hD : p.natDegree < D) (x y : V) :
    (aeval M p) x y = ∑ n ∈ Finset.range D, p.coeff n * (M ^ n) x y := by
  rw [aeval_eq_sum_range' hD, Matrix.sum_apply]
  simp

/-- A polynomial of degree at most `d` in a matrix of range one has range at most `d`. -/
theorem cov_rng_aeval (h0 : ∀ x, ρ x x = 0) (ht : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {M : Matrix V V ℝ} (h : cov_rng ρ 1 M) {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    cov_rng ρ d (aeval M p) := fun x y hxy => by
  rw [cov_aeval_apply M p (Nat.lt_succ_of_le hp)] at hxy
  obtain ⟨n, hn, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact (h.pow h0 ht n x y (right_ne_zero_of_mul hy)).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))

/-- The case of a connected graph: a polynomial of degree at most `d` in a nearest-neighbour matrix
vanishes at graph distance more than `d`. -/
theorem cov_rng_graph {G : SimpleGraph V} (hG : G.Connected) {M : Matrix V V ℝ}
    (hM : ∀ x y, M x y ≠ 0 → x = y ∨ G.Adj x y) {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (x y : V)
    (hxy : d < G.dist x y) : (aeval M p) x y = 0 := by
  by_contra hc
  refine absurd (cov_rng_aeval (ρ := G.dist) (fun _ => G.dist_self) (fun _ _ _ => hG.dist_triangle)
    (fun a b hab => ?_) hp x y hc) (not_le.2 hxy)
  rcases hM a b hab with h | h
  · subst h; simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le

end range

/-! ### Functions of a symmetric matrix -/

section spec
variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

lemma cov_conj_apply (hM : M.IsHermitian) (d : V → ℝ) (x y : V) :
    (Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary (diagonal d)) x y =
      ∑ k, d k * (hM.eigenvectorBasis k x * hM.eigenvectorBasis k y) := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  simp; ring

/-- `p(M)` through the eigenvectors. -/
lemma cov_aeval_spec (hM : M.IsHermitian) (p : ℝ[X]) (x y : V) :
    (aeval M p) x y = ∑ k, p.eval (hM.eigenvalues k) *
      (hM.eigenvectorBasis k x * hM.eigenvectorBasis k y) := by
  have h1 : aeval M p = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
      (diagonal fun k => p.eval (hM.eigenvalues k)) := by
    have h2 := Polynomial.aeval_algHom_apply
      ((Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hM.eigenvectorUnitary).toAlgEquiv.toAlgHom)
      (diagonal hM.eigenvalues) p
    have h3 := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (n := V) (α := ℝ) ℝ) hM.eigenvalues p
    have h4 : aeval (diagonal hM.eigenvalues) p = diagonal fun k => p.eval (hM.eigenvalues k) := by
      refine h3.trans ?_
      change diagonal _ = _
      congr 1; ext k
      simp
    rw [h4] at h2
    have h5 := hM.spectral_theorem
    conv_lhs => rw [h5]
    exact h2
  rw [h1, cov_conj_apply]

lemma cov_inv_spec (hM : M.PosDef) (x y : V) :
    M⁻¹ x y = ∑ k, (hM.1.eigenvalues k)⁻¹ *
      (hM.1.eigenvectorBasis k x * hM.1.eigenvectorBasis k y) := by
  have h1 : M⁻¹ = Unitary.conjStarAlgAut ℝ _ hM.1.eigenvectorUnitary
      (diagonal fun k => (hM.1.eigenvalues k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    refine (congrArg (fun Z => Z * _) hM.1.spectral_theorem).trans ?_
    rw [← map_mul, diagonal_mul_diagonal]
    have : (fun k => (RCLike.ofReal ∘ hM.1.eigenvalues : V → ℝ) k * (hM.1.eigenvalues k)⁻¹) = 1 := by
      ext k; simp [(hM.eigenvalues_pos k).ne']
    rw [this]; simp
  rw [h1, cov_conj_apply]

lemma cov_eig_le (hM : M.IsHermitian) {b : ℝ} (hb : (algebraMap ℝ _ b - M).PosSemidef) (k : V) :
    hM.eigenvalues k ≤ b := by
  have h1 := hb.dotProduct_mulVec_nonneg (⇑(hM.eigenvectorBasis k))
  have h2 := hM.eigenvalues_eq k
  have h3 : star (⇑(hM.eigenvectorBasis k)) ⬝ᵥ ⇑(hM.eigenvectorBasis k) = (1:ℝ) := by
    have := hM.eigenvectorBasis.orthonormal.1 k
    have h4 := EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) (hM.eigenvectorBasis k) (hM.eigenvectorBasis k)
    rw [real_inner_self_eq_norm_sq, this] at h4
    rw [dotProduct_comm]; simpa using h4.symm
  rw [Matrix.sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
    dotProduct_smul, h3] at h1
  simp only [RCLike.re_to_real] at h2
  rw [h2]; simpa using h1

end spec

/-! ### The decomposition for an operator -/

section dec
variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
variable {N : ℕ} {h f : ℝ → ℝ}

/-- `c M⁻¹ = ∫₀^∞ t P_t(M) dt`, entry by entry, for `0 < M ≤ 4`. -/
theorem cov_mat_int (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (hM : M.PosDef)
    (h4 : ((4 : Matrix V V ℝ) - M).PosSemidef) (x y : V) :
    IntegrableOn (fun t => t * (aeval M (cov_P h t)) x y) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0:ℝ), t * (aeval M (cov_P h t)) x y = cov_c f * M⁻¹ x y := by
  have h4' : (algebraMap ℝ (Matrix V V ℝ) 4 - M).PosSemidef := by
    rwa [show algebraMap ℝ (Matrix V V ℝ) 4 = 4 from map_ofNat _ 4]
  have hk := fun k => cov_int_P H hN h0 (hM.eigenvalues_pos k) (cov_eig_le hM.1 h4' k)
  have e : ∀ t : ℝ, t * (aeval M (cov_P h t)) x y = ∑ k, (t * (cov_P h t).eval (hM.1.eigenvalues k)) *
      (hM.1.eigenvectorBasis k x * hM.1.eigenvectorBasis k y) := fun t => by
    rw [cov_aeval_spec hM.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun k _ => (hk k).1.mul_const _, ?_⟩
  rw [integral_finsetSum _ fun k _ => (hk k).1.mul_const _, cov_inv_spec hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, (hk k).2]; ring

/-- `P_t(M) = ∫ (A² + M D² + (4 - M) E²) dv`, entry by entry, for every matrix `M`. -/
theorem cov_mat_split (H : cov_Cut N h f) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (M : Matrix V V ℝ)
    (x y : V) :
    (aeval M (cov_P h t)) x y = ∫ v in (-(1/2):ℝ)..(1/2), (aeval M (cov_R h t v)) x y := by
  have h1 : ∀ v, (aeval M (cov_R h t v)) x y =
      ∑ n ∈ Finset.range (2 * cov_K t + 2), (cov_R h t v).coeff n * (M ^ n) x y :=
    fun v => cov_aeval_apply M _ (by have := cov_R_deg h t v; omega) x y
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum fun n _ => ((cov_R_cc H t n).mul_const _).intervalIntegrable _ _,
    cov_aeval_apply M _ (D := 2 * cov_K t + 2) (by have := cov_P_natDegree_le h t; omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_mul_const, ← cov_split_coeff H hN ht]

/-- The factors: `A(M)`, `D(M) Dᵀ_e`, `E(M) Fᵀ_e`. -/
noncomputable def cov_fac {ι κ : Type*} (h : ℝ → ℝ) (M : Matrix V V ℝ) (D : ι → Matrix V V ℝ)
    (F : κ → Matrix V V ℝ) (t v : ℝ) : Unit ⊕ (ι ⊕ κ) → Matrix V V ℝ
  | .inl _ => aeval M (cov_A h t v)
  | .inr (.inl e) => aeval M (cov_D h t v) * (D e)ᵀ
  | .inr (.inr e) => aeval M (cov_E h t v) * (F e)ᵀ

lemma cov_aeval_transpose (hM : Mᵀ = M) (p : ℝ[X]) : (aeval M p)ᵀ = aeval M p := by
  rw [aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, hM]

/-- `A² + M D² + (4 - M) E² = ∑ᵢ Bᵢ Bᵢᵀ`. -/
theorem cov_fac_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {D : ι → Matrix V V ℝ}
    {F : κ → Matrix V V ℝ} (hD : M = ∑ e, (D e)ᵀ * D e) (hF : 4 - M = ∑ e, (F e)ᵀ * F e) (t v : ℝ) :
    aeval M (cov_R h t v) = ∑ i, cov_fac h M D F t v i * (cov_fac h M D F t v i)ᵀ := by
  have hM : Mᵀ = M := by
    conv_lhs => rw [hD]
    rw [Matrix.transpose_sum]
    conv_rhs => rw [hD]
    exact Finset.sum_congr rfl fun e _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hT := cov_aeval_transpose hM
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [cov_fac, Matrix.transpose_mul, Matrix.transpose_transpose, hT, Finset.univ_unique,
    Finset.sum_singleton]
  have e1 : ∀ (p : ℝ[X]) (Y : Matrix V V ℝ), aeval M p * Yᵀ * (Y * aeval M p) =
      aeval M p * (Yᵀ * Y) * aeval M p := fun p Y => by simp only [Matrix.mul_assoc]
  simp only [e1, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← hD, ← hF, cov_R]
  have e2 : (4 - M : Matrix V V ℝ) = aeval M (4 - X : ℝ[X]) := by
    rw [map_sub, aeval_X, map_ofNat]
  have e3 : ∀ q p : ℝ[X], aeval M p * aeval M q * aeval M p = aeval M (q * p ^ 2) := fun q p => by
    rw [← map_mul, ← map_mul]; congr 1; ring
  have e4 : ∀ p : ℝ[X], aeval M p * M * aeval M p = aeval M (X * p ^ 2) := fun p => by
    have := e3 X p
    rwa [aeval_X] at this
  rw [e2, e3, e4, map_add, map_add, add_assoc, pow_two (cov_A h t v), map_mul]

/-- The range of the factors: at most `K + 1 < 2t` for `t > 1`, `K < t` the largest wave number,
and `0` if only the constant occurs. -/
theorem cov_fac_range {ρ : V → V → ℕ} (r0 : ∀ x, ρ x x = 0) (rs : ∀ x y, ρ x y = ρ y x)
    (rt : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hM : cov_rng ρ 1 M) {ι κ : Type*}
    {D : ι → Matrix V V ℝ} {F : κ → Matrix V V ℝ} (hD : ∀ e, cov_rng ρ 1 (D e))
    (hF : ∀ e, cov_rng ρ 1 (F e)) (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (v : ℝ) (i : Unit ⊕ (ι ⊕ κ))
    (x y : V) (hxy : cov_fac h M D F t v i x y ≠ 0) :
    (ρ x y : ℝ) < 2 * t ∧ (t ≤ 1 → ρ x y = 0) := by
  have key : cov_K t = 0 ∧ ρ x y = 0 ∨ ρ x y ≤ cov_K t + 1 ∧ cov_K t ≠ 0 := by
    by_cases h0 : cov_K t = 0
    · left; refine ⟨h0, ?_⟩
      rcases i with i | i | i
      · exact Nat.le_zero.1 (cov_rng_aeval r0 rt hM ((cov_A_deg h t v).trans h0.le) x y hxy)
      · simp [cov_fac, cov_D, cov_B_zero h t v h0] at hxy
      · simp [cov_fac, cov_E, cov_B_zero h t v h0] at hxy
    · right; refine ⟨?_, h0⟩
      rcases i with i | i | i
      · exact ((cov_rng_aeval r0 rt hM (cov_A_deg h t v)).mono (Nat.le_succ _)) x y hxy
      · exact (cov_rng_aeval r0 rt hM (cov_D_deg h t v)).mul rt ((hD i).transpose rs) x y hxy
      · exact (cov_rng_aeval r0 rt hM (cov_E_deg h t v)).mul rt ((hF i).transpose rs) x y hxy
  rcases key with ⟨_, h2⟩ | ⟨h2, h3⟩
  · rw [h2]; exact ⟨by simpa using ht, fun _ => rfl⟩
  · rcases cov_K_range ht with h4 | ⟨h4, h5⟩
    · exact absurd h4 h3
    · have : (ρ x y : ℝ) ≤ cov_K t + 1 := by exact_mod_cast h2
      exact ⟨by linarith, fun h => by linarith⟩

end dec

end Rg
