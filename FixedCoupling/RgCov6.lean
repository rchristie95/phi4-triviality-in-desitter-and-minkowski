import FixedCoupling.RgCov5

/-!
notes/small_coupling_revised.tex, Section sec:split, Lemma lem:split on the torus `(ℤ/n)⁴`, every `n ≥ 1`, with the
constants of the text: `λ = (1/7)(-Δ + a/(1+a_Δ))`, `|a_Δ| ≤ 1/2`, `0 < a ≤ 1`.
* `cov_torus_split`: the integral of `∑ᵢ Bᵢ Bᵢᵀ` and the range. `cov_torus_fields`: the splitting of the field.
Difference: `a > 0`, since for `a = 0` the operator has no inverse on a torus. As in `RgCov5` the fields are given by
their laws. That each `B` is smooth on scale `t` is not stated; for `∑∫BB*` see `RgCov10`.
-/

open MeasureTheory Filter Topology Polynomial Matrix ProbabilityTheory
open scoped Real

namespace Rg

/-! ### The operators on a finite abelian group -/

section group
variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
variable {ι : Type*} [Fintype ι]

/-- The shift, `(S f)(x) = f(x + a)`. -/
def cov_sh (a : V) : Matrix V V ℝ := fun x y => if y = x + a then 1 else 0

lemma cov_sh_mul (a : V) : (cov_sh a)ᵀ * cov_sh a = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (x - a)]
  · simp [cov_sh, Matrix.one_apply, eq_comm]
  · intro z _ hz
    have : x ≠ z + a := fun h => hz (by rw [h]; abel)
    simp [cov_sh, this]
  · simp

lemma cov_sh_mulVec (a : V) (w : V → ℝ) (x : V) : (cov_sh a *ᵥ w) x = w (x + a) := by
  simp [Matrix.mulVec, dotProduct, cov_sh]

lemma cov_sh_transpose_mulVec (a : V) (w : V → ℝ) (x : V) : ((cov_sh a)ᵀ *ᵥ w) x = w (x - a) := by
  simp only [Matrix.mulVec, dotProduct, cov_sh, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (x - a)]
  · simp
  · intro z _ hz
    have : x ≠ z + a := fun h => hz (by rw [h]; abel)
    simp [this]
  · simp

/-- `-Δ = ∑ᵢ (2 - Sᵢ - Sᵢᵀ)`. -/
def cov_lap (e : ι → V) : Matrix V V ℝ := ∑ i, ((2:ℝ) • 1 - cov_sh (e i) - (cov_sh (e i))ᵀ)

/-- `(-Δw)(x) = ∑ᵢ (2w(x) - w(x+eᵢ) - w(x-eᵢ))`. -/
lemma cov_lap_mulVec (e : ι → V) (w : V → ℝ) (x : V) :
    (cov_lap e *ᵥ w) x = ∑ i, (2 * w x - w (x + e i) - w (x - e i)) := by
  rw [cov_lap, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply, cov_sh_mulVec,
    cov_sh_transpose_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- `λ = k(-Δ + m²)`. -/
def cov_lam (e : ι → V) (k m2 : ℝ) : Matrix V V ℝ := k • (cov_lap e + m2 • 1)

/-- `λ` as a sum of squares: differences and a constant. -/
noncomputable def cov_Dd (e : ι → V) (k m2 : ℝ) : Option ι → Matrix V V ℝ
  | none => √(k * m2) • 1
  | some i => √k • (cov_sh (e i) - 1)

/-- `4 - λ` as a sum of squares: sums over neighbours and a constant. -/
noncomputable def cov_Fd (e : ι → V) (k m2 : ℝ) : Option ι → Matrix V V ℝ
  | none => √(4 - 4 * k * Fintype.card ι - k * m2) • 1
  | some i => √k • (cov_sh (e i) + 1)

omit [DecidableEq V] [AddCommGroup V] in
lemma cov_sq_smul {b : ℝ} (hb : 0 ≤ b) (Y : Matrix V V ℝ) : (√b • Y)ᵀ * (√b • Y) = b • (Yᵀ * Y) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hb]

lemma cov_lam_sq (e : ι → V) {k m2 : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m2) :
    cov_lam e k m2 = ∑ i, (cov_Dd e k m2 i)ᵀ * cov_Dd e k m2 i := by
  rw [Fintype.sum_option]
  simp only [cov_Dd]
  rw [cov_sq_smul (mul_nonneg hk hm)]
  have : ∀ i, (√k • (cov_sh (e i) - 1))ᵀ * (√k • (cov_sh (e i) - 1)) =
      k • ((2:ℝ) • 1 - cov_sh (e i) - (cov_sh (e i))ᵀ) := fun i => by
    rw [cov_sq_smul hk]; congr 1
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, mul_sub, cov_sh_mul, two_smul]
    simp only [mul_one, one_mul]; abel
  simp only [this]
  rw [← Finset.smul_sum, cov_lam, cov_lap, smul_add, smul_smul, add_comm]; simp

lemma cov_lam_sq' (e : ι → V) {k m2 : ℝ} (hk : 0 ≤ k)
    (h4 : 4 * k * Fintype.card ι + k * m2 ≤ 4) :
    4 - cov_lam e k m2 = ∑ i, (cov_Fd e k m2 i)ᵀ * cov_Fd e k m2 i := by
  rw [Fintype.sum_option]
  simp only [cov_Fd]
  rw [cov_sq_smul (by linarith)]
  have : ∀ i, (√k • (cov_sh (e i) + 1))ᵀ * (√k • (cov_sh (e i) + 1)) =
      (4 * k) • (1 : Matrix V V ℝ) - k • ((2:ℝ) • 1 - cov_sh (e i) - (cov_sh (e i))ᵀ) := fun i => by
    rw [cov_sq_smul hk, mul_comm 4 k, ← smul_smul, ← smul_sub]; congr 1
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, mul_add, cov_sh_mul]
    simp only [mul_one, one_mul]
    module
  simp only [this]
  have hs : ∑ i, k • ((2:ℝ) • (1 : Matrix V V ℝ) - cov_sh (e i) - (cov_sh (e i))ᵀ) = k • cov_lap e := by
    rw [← Finset.smul_sum]; rfl
  rw [Finset.sum_sub_distrib, hs, cov_lam, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have h4' : (4 : Matrix V V ℝ) = (4:ℝ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [h4', Matrix.mul_one, Matrix.transpose_one]
  module

lemma cov_lam_pos (e : ι → V) {k m2 : ℝ} (hk : 0 < k) (hm : 0 < m2) : (cov_lam e k m2).PosDef := by
  have h1 : cov_lam e k m2 = (k * m2) • 1 + ∑ i, (√k • (cov_sh (e i) - 1))ᵀ * (√k • (cov_sh (e i) - 1)) := by
    rw [cov_lam_sq e hk.le hm.le, Fintype.sum_option]
    simp only [cov_Dd]
    rw [cov_sq_smul (by positivity)]; simp
  rw [h1]
  refine Matrix.PosDef.add_posSemidef ?_ (Matrix.posSemidef_sum _ fun i _ => ?_)
  · exact Matrix.PosDef.one.smul (by positivity)
  · have := Matrix.posSemidef_conjTranspose_mul_self (√k • (cov_sh (e i) - 1))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- The hypotheses of the splitting hold for `λ = k(-Δ + m²)`, `k, m² > 0`, `4k·d + km² ≤ 4`. -/
theorem cov_lam_op (e : ι → V) {k m2 : ℝ} (hk : 0 < k) (hm : 0 < m2)
    (h4 : 4 * k * Fintype.card ι + k * m2 ≤ 4) :
    cov_Op (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) :=
  ⟨cov_lam_pos e hk hm, cov_lam_sq e hk.le hm.le, cov_lam_sq' e hk.le h4⟩

/-- A length on the group for which the steps `eᵢ` have length at most one. -/
structure cov_Len (e : ι → V) (l : V → ℕ) : Prop where
  zero : l 0 = 0
  neg : ∀ x, l (-x) = l x
  add : ∀ x y, l (x + y) ≤ l x + l y
  step : ∀ i, l (e i) ≤ 1

variable {e : ι → V} {l : V → ℕ}

omit [Fintype V] [DecidableEq V] [Fintype ι] in
lemma cov_Len.self (L : cov_Len e l) (x : V) : l (x - x) = 0 := by rw [sub_self, L.zero]
omit [Fintype V] [DecidableEq V] [Fintype ι] in
lemma cov_Len.symm (L : cov_Len e l) (x y : V) : l (x - y) = l (y - x) := by rw [← L.neg, neg_sub]
omit [Fintype V] [DecidableEq V] [Fintype ι] in
lemma cov_Len.tri (L : cov_Len e l) (x y z : V) : l (x - z) ≤ l (x - y) + l (y - z) := by
  have := L.add (x - y) (y - z); rwa [sub_add_sub_cancel] at this

omit [Fintype V] [Fintype ι] in
lemma cov_sh_rng (L : cov_Len e l) (i : ι) (x y : V) (h : cov_sh (e i) x y ≠ 0) : l (x - y) ≤ 1 := by
  have : y = x + e i := by by_contra hc; exact h (by simp [cov_sh, hc])
  rw [this, show x - (x + e i) = -e i by abel, L.neg]; exact L.step i

omit [Fintype V] [Fintype ι] in
lemma cov_one_rng (L : cov_Len e l) (x y : V) (h : (1 : Matrix V V ℝ) x y ≠ 0) : l (x - y) ≤ 1 := by
  have : x = y := by by_contra hc; exact h (Matrix.one_apply_ne hc)
  rw [this, L.self]; exact Nat.zero_le _

omit [Fintype V] in
lemma cov_lam_rng (L : cov_Len e l) (k m2 : ℝ) : cov_rng (fun x y => l (x - y)) 1 (cov_lam e k m2) := by
  intro x y hxy
  by_contra hc
  have h1 : (1 : Matrix V V ℝ) x y = 0 := by by_contra h; exact hc (cov_one_rng L x y h)
  have h2 : ∀ i, cov_sh (e i) x y = 0 := fun i => by by_contra h; exact hc (cov_sh_rng L i x y h)
  have h3 : ∀ i, cov_sh (e i) y x = 0 := fun i => by
    by_contra h; exact hc (by simp only; rw [L.symm]; exact cov_sh_rng L i y x h)
  apply hxy
  simp [cov_lam, cov_lap, Matrix.sum_apply, h1, h2, h3]

omit [Fintype V] [Fintype ι] in
lemma cov_Dd_rng (L : cov_Len e l) (k m2 : ℝ) (i : Option ι) :
    cov_rng (fun x y => l (x - y)) 1 (cov_Dd e k m2 i) := by
  intro x y hxy
  by_contra hc
  have h1 : (1 : Matrix V V ℝ) x y = 0 := by by_contra h; exact hc (cov_one_rng L x y h)
  have h2 : ∀ i, cov_sh (e i) x y = 0 := fun i => by by_contra h; exact hc (cov_sh_rng L i x y h)
  apply hxy
  rcases i with _ | i <;> simp [cov_Dd, h1, h2]

omit [Fintype V] in
lemma cov_Fd_rng (L : cov_Len e l) (k m2 : ℝ) (i : Option ι) :
    cov_rng (fun x y => l (x - y)) 1 (cov_Fd e k m2 i) := by
  intro x y hxy
  by_contra hc
  have h1 : (1 : Matrix V V ℝ) x y = 0 := by by_contra h; exact hc (cov_one_rng L x y h)
  have h2 : ∀ i, cov_sh (e i) x y = 0 := fun i => by by_contra h; exact hc (cov_sh_rng L i x y h)
  apply hxy
  rcases i with _ | i <;> simp [cov_Fd, h1, h2]

/-- `C = [(1+a_Δ)(-Δ) + a]⁻¹ = (7(1+a_Δ))⁻¹ λ⁻¹`, `λ = (1/7)(-Δ + a/(1+a_Δ))`. -/
lemma cov_C_eq (e : ι → V) {aD a : ℝ} (hD : 0 < 1 + aD) (ha : 0 < a) :
    ((1 + aD) • cov_lap e + a • (1 : Matrix V V ℝ))⁻¹ =
      (7 * (1 + aD))⁻¹ • (cov_lam e (1/7) (a / (1 + aD)))⁻¹ := by
  have h1 : (1 + aD) • cov_lap e + a • (1 : Matrix V V ℝ) =
      (7 * (1 + aD)) • cov_lam e (1/7) (a / (1 + aD)) := by
    rw [cov_lam, smul_smul, smul_add, smul_smul]
    congr 2 <;> field_simp
  have h7 : 7 * (1 + aD) ≠ 0 := by positivity
  rw [h1]
  have h2 := (cov_lam_pos e (by norm_num : (0:ℝ) < 1/7) (div_pos ha hD)).isUnit
  exact Matrix.inv_smul' (cov_lam e (1/7) (a / (1 + aD))) (Units.mk0 _ h7)
    ((Matrix.isUnit_iff_isUnit_det _).1 h2)

end group

/-! ### The torus `(ℤ/n)⁴` -/

section torus
variable {n : ℕ} [NeZero n]

/-- The unit vectors of the torus. -/
def cov_unit (n : ℕ) (i : Fin 4) : Fin 4 → ZMod n := Pi.single i 1

/-- The graph (`ℓ¹`) length on the torus. -/
def cov_len (x : Fin 4 → ZMod n) : ℕ := ∑ i, (x i).valMinAbs.natAbs

lemma cov_len_ok : cov_Len (cov_unit n) (cov_len (n := n)) where
  zero := by simp [cov_len]
  neg x := by simp [cov_len, ZMod.natAbs_valMinAbs_neg]
  add x y := by
    rw [cov_len, cov_len, cov_len, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => 
      (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  step i := by
    rw [cov_len, Finset.sum_eq_single i]
    · rw [cov_unit, Pi.single_eq_same, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    · intro j _ hj; simp [cov_unit, hj]
    · simp

variable {N : ℕ} {h f : ℝ → ℝ}

/-- The operator `λ` of the text on the torus. -/
noncomputable def cov_L (n : ℕ) [NeZero n] (aD a : ℝ) : Matrix (Fin 4 → ZMod n) (Fin 4 → ZMod n) ℝ :=
  cov_lam (cov_unit n) (1/7) (a / (1 + aD))

/-- The covariance `C = [(1+a_Δ)(-Δ) + a]⁻¹` on the torus. -/
noncomputable def cov_C (n : ℕ) [NeZero n] (aD a : ℝ) : Matrix (Fin 4 → ZMod n) (Fin 4 → ZMod n) ℝ :=
  ((1 + aD) • cov_lap (cov_unit n) + a • 1)⁻¹

/-- The kernels `B_{t,v,i}` of the text on the torus. -/
noncomputable def cov_Bk (h : ℝ → ℝ) (n : ℕ) [NeZero n] (aD a t v : ℝ) :
    Unit ⊕ (Option (Fin 4) ⊕ Option (Fin 4)) → Matrix (Fin 4 → ZMod n) (Fin 4 → ZMod n) ℝ :=
  cov_fac h (cov_L n aD a) (cov_Dd (cov_unit n) (1/7) (a / (1 + aD)))
    (cov_Fd (cov_unit n) (1/7) (a / (1 + aD))) t v

lemma cov_L_op {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 < a) (ha1 : a ≤ 1) :
    cov_Op (cov_L n aD a) (cov_Dd (cov_unit n) (1/7) (a / (1 + aD)))
      (cov_Fd (cov_unit n) (1/7) (a / (1 + aD))) := by
  have hD' := abs_le.1 hD
  refine cov_lam_op _ (by norm_num) (div_pos ha (by linarith)) ?_
  have h2 : a / (1 + aD) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  simp; linarith

/-- **Lemma `lem:split` on the torus `(ℤ/n)⁴`**: `C = q ∫₀^∞ t ∫ ∑ᵢ B_{t,v,i} B_{t,v,i}ᵀ dv dt`,
`q = 1/(7c(1+a_Δ))`, entry by entry, with `B_{t,v,i}` of range below `2t`, diagonal for `t ≤ 1`. -/
theorem cov_torus_split (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {aD a : ℝ} (hD : |aD| ≤ 1/2)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (∀ x y, cov_C n aD a x y = (7 * cov_c f * (1 + aD))⁻¹ * ∫ t in Set.Ioi (0:ℝ),
      t * ∫ v in (-(1/2):ℝ)..(1/2), (∑ i, cov_Bk h n aD a t v i * (cov_Bk h n aD a t v i)ᵀ) x y) ∧
    ∀ t v i x y, 0 < t → cov_Bk h n aD a t v i x y ≠ 0 →
      (cov_len (x - y) : ℝ) < 2 * t ∧ (t ≤ 1 → x = y) := by
  have O := cov_L_op (n := n) hD ha ha1
  have hD' := abs_le.1 hD
  have hD1 : 0 < 1 + aD := by linarith
  have hc := H.c_pos hN h0
  have L := cov_len_ok (n := n)
  constructor
  · intro x y
    rw [cov_C, cov_C_eq _ hD1 ha]
    have h1 := (cov_mat_int H hN h0 O.pos O.le x y).2
    have h2 : ∫ t in Set.Ioi (0:ℝ), t * ∫ v in (-(1/2):ℝ)..(1/2),
        (∑ i, cov_Bk h n aD a t v i * (cov_Bk h n aD a t v i)ᵀ) x y =
        ∫ t in Set.Ioi (0:ℝ), t * (aeval (cov_L n aD a) (cov_P h t)) x y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [cov_mat_split H (by omega) ht]
      simp only [cov_fac_sum O.sq O.sq', cov_Bk]
    rw [h2, h1, Matrix.smul_apply, smul_eq_mul, cov_L]
    field_simp
  · intro t v i x y ht hxy
    obtain ⟨h1, h2⟩ := cov_fac_range (ρ := fun x y => cov_len (x - y)) L.self L.symm L.tri
      (cov_lam_rng L _ _) (cov_Dd_rng L _ _) (cov_Fd_rng L _ _) h ht v i x y hxy
    refine ⟨h1, fun h3 => ?_⟩
    have h4 := h2 h3
    simp only [cov_len, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Int.natAbs_eq_zero,
      ZMod.valMinAbs_eq_zero] at h4
    exact sub_eq_zero.1 (funext h4)

/-- **Lemma `lem:split`, the fields.** For every `R ≥ 0` on the torus there are covariances `Z` (the
noise with `t ≤ R(u)`) and `X` (the rest) with `C = Z + X`. For independent centred Gaussian fields
`ζ`, `χ'` with these covariances the sum has covariance `C`. If `R` has Lipschitz constant
`l < 1/2`, then `ζ(x)`, `ζ(y)` are independent for `|x - y| ≥ 4 min(R(x),R(y))/(1-2l)`. -/
theorem cov_torus_fields (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {aD a : ℝ}
    (hD : |aD| ≤ 1/2) (ha : 0 < a) (ha1 : a ≤ 1) (R : (Fin 4 → ZMod n) → ℝ) (hR : ∀ u, 0 ≤ R u) :
    let W := fun T : (Fin 4 → ZMod n) → Set ℝ => (7 * cov_c f * (1 + aD))⁻¹ •
      cov_Z h (cov_L n aD a) (cov_Dd (cov_unit n) (1/7) (a / (1 + aD)))
        (cov_Fd (cov_unit n) (1/7) (a / (1 + aD))) T
    let Z := W fun u => Set.Ioc 0 (R u)
    let X := W fun u => Set.Ioi (R u)
    Z.PosSemidef ∧ X.PosSemidef ∧ Z + X = cov_C n aD a ∧
    ((multivariateGaussian 0 Z).prod (multivariateGaussian 0 X)).map (fun p => p.1 + p.2) =
      multivariateGaussian 0 (cov_C n aD a) ∧
    ∀ l : ℝ, 0 ≤ l → l < 1/2 → (∀ x u, |R u - R x| ≤ l * cov_len (x - u)) → ∀ x y,
      4 * min (R x) (R y) / (1 - 2 * l) ≤ cov_len (x - y) →
      IndepFun (fun w : EuclideanSpace ℝ (Fin 4 → ZMod n) => w x) (fun w => w y)
        (multivariateGaussian 0 Z) := by
  intro W Z X
  have O := cov_L_op (n := n) hD ha ha1
  have hD' := abs_le.1 hD
  have hD1 : 0 < 1 + aD := by linarith
  have hc := H.c_pos hN h0
  have L := cov_len_ok (n := n)
  have hq : 0 ≤ (7 * cov_c f * (1 + aD))⁻¹ := by positivity
  have hZ : Z.PosSemidef := (cov_Z_psd H hN h0 O _ (fun u => Set.Ioc_subset_Ioi_self)
    fun u => measurableSet_Ioc).smul hq
  have hX : X.PosSemidef := (cov_Z_psd H hN h0 O _ (fun u => Set.Ioi_subset_Ioi (hR u))
    fun u => measurableSet_Ioi).smul hq
  have hs : Z + X = cov_C n aD a := by
    simp only [Z, X, W]
    rw [← smul_add, cov_Z_add H hN h0 O R hR, cov_C, cov_C_eq _ hD1 ha, smul_smul, cov_L]
    congr 1; field_simp
  refine ⟨hZ, hX, hs, by rw [cov_gauss_add hZ hX, hs], ?_⟩
  intro l hl hl2 hRl x y hxy
  refine cov_gauss_indep hZ x y ?_
  have := cov_Z_range (h := h) (ρ := fun x y => cov_len (x - y)) L.self L.symm L.tri
    (cov_lam_rng L (1/7) (a / (1 + aD))) (cov_Dd_rng L (1/7) (a / (1 + aD)))
    (cov_Fd_rng L (1/7) (a / (1 + aD))) R hl hl2 hRl x y hxy
  simp only [Z, W, Matrix.smul_apply]
  rw [cov_L, this, smul_zero]

end torus
end Rg
