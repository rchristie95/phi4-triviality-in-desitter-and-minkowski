import RealTime.WickFlow

/-!
# Large isometries contract a null direction

For an isometry `M` of de Sitter or anti-de Sitter space with large matrix elements there is a rotation `k` such that `M k` maps the null vector `nul S` to a small vector and the unit vector `e₁` to a vector
of Euclidean length one (`kak`).  This is the part of the decomposition of Cartan that is used in `WickHowe.lean`.
-/

open FlatTriviality
open scoped Matrix

namespace RealTime.Wick

/-- The null vector of the isometries `trans S a`. -/
def nul : Space → Fin 5 → ℝ
  | .dS => ![-1, 0, 0, 0, 1]
  | .adS => ![0, 0, 0, 1, -1]

/-- The square of the Euclidean length. -/
def sq5 (x : Fin 5 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The sum of the squares of the matrix elements of `M` that map space to time. -/
def boo (S : Space) (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := match S with
  | .dS => M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 + M 0 4 ^ 2
  | .adS => M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 + (M 4 1 ^ 2 + M 4 2 ^ 2 + M 4 3 ^ 2)

variable {S : Space} {M : Matrix (Fin 5) (Fin 5) ℝ}

lemma isom_left (h : Mᵀ * gm S * M = gm S) : gm S * Mᵀ * gm S * M = 1 := by rw [mul_assoc (gm S), mul_assoc (gm S), h, gm_sq]

lemma isom_right (h : Mᵀ * gm S * M = gm S) : M * (gm S * Mᵀ * gm S) = 1 := mul_eq_one_comm.1 (isom_left h)

lemma isom_rows (h : Mᵀ * gm S * M = gm S) : M * gm S * Mᵀ = gm S := by
  have := congrArg (· * gm S) (isom_right h)
  simpa only [mul_assoc, gm_sq, mul_one, one_mul] using this

lemma isom_form (h : Mᵀ * gm S * M = gm S) (x : Fin 5 → ℝ) : form S (M *ᵥ x) (M *ᵥ x) = form S x x := by
  have e : ∀ x, form S x x = x ⬝ᵥ (gm S *ᵥ x) := fun x => by
    simp [form, gm, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_five]; ring
  rw [e, e, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, ← mul_assoc, h]

/-- Extension of an orthonormal family to an orthonormal basis, in coordinates. -/
lemma ext_basis {n : ℕ} (v : Fin n → Fin n → ℝ) (s : Set (Fin n)) (h : ∀ i ∈ s, ∀ j ∈ s, ∑ k, v i k * v j k = if i = j then 1 else 0) :
    ∃ r : Fin n → Fin n → ℝ, (∀ i j, ∑ k, r i k * r j k = if i = j then 1 else 0) ∧ ∀ i ∈ s, r i = v i := by
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (v i)
  have o : Orthonormal ℝ (s.domRestrict w) := orthonormal_iff_ite.2 fun i j => by
    have := h i i.2 j j.2
    rw [Set.domRestrict_apply, Set.domRestrict_apply, PiLp.inner_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.trans (by simp only [Subtype.ext_iff]))
    simp [w, mul_comm]
  obtain ⟨b, hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨fun i k => b i k, fun i j => ?_, fun i hi => by funext k; simp only [hb i hi, w]⟩
  have := orthonormal_iff_ite.1 b.orthonormal i j
  rw [← this, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma near_root {l : ℝ} (h : 0 < l) : (√(1 + l) - √l) ^ 2 ≤ 1 / (4 * l) := by
  have a := Real.sq_sqrt h.le
  have b := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + l)
  have a0 := Real.sqrt_pos.2 h
  have c : √l ≤ √(1 + l) := Real.sqrt_le_sqrt (by linarith)
  have p : (√(1 + l) - √l) * (√(1 + l) + √l) = 1 := by ring_nf; nlinarith
  rw [le_div_iff₀ (by positivity)]
  have q : (√(1 + l) - √l) * (2 * √l) ≤ 1 := by
    refine le_trans ?_ p.le
    have c1 : 0 ≤ √(1 + l) - √l := sub_nonneg.2 c
    have c2 : 2 * √l ≤ √(1 + l) + √l := by linarith
    exact mul_le_mul_of_nonneg_left c2 c1
  have q0 : 0 ≤ (√(1 + l) - √l) * (2 * √l) := mul_nonneg (by linarith) (by positivity)
  calc _ = ((√(1 + l) - √l) * (2 * √l)) ^ 2 := by rw [mul_pow, mul_pow, a]; ring
    _ ≤ 1 := pow_le_one₀ q0 q

lemma kak_dS (h : Isom .dS M) (b0 : 0 < boo .dS M) : ∃ k, Isom .dS k ∧ kᵀ * k = 1 ∧ sq5 (M *ᵥ (k *ᵥ nul .dS)) ≤ 1 / boo .dS M ∧ sq5 (M *ᵥ (k *ᵥ Pi.single 1 1)) = 1 := by
  set b := boo .dS M with hb
  have e : b = M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 + M 0 4 ^ 2 := rfl
  have s0 : 0 < √b := Real.sqrt_pos.2 b0
  have s2 : √b ^ 2 = b := Real.sq_sqrt b0.le
  have row : M 0 0 ^ 2 = 1 + b := by
    have := congrFun (congrFun (isom_rows h.1) 0) 0
    simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn, Matrix.diagonal] at this
    rw [e]; linarith
  have M0 : M 0 0 = √(1 + b) := by rw [← row, Real.sqrt_sq (le_of_lt h.2)]
  obtain ⟨r, hr, hr3⟩ := ext_basis (n := 4) (fun _ => ![M 0 1 / √b, M 0 2 / √b, M 0 3 / √b, M 0 4 / √b]) {3} fun i hi j hj => by
    rw [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [Fin.sum_univ_four]; field_simp; rw [s2, e]
  have r3 := hr3 3 rfl
  have r31 : √b * r 3 0 = M 0 1 := by rw [r3]; simp; field_simp
  have r32 : √b * r 3 1 = M 0 2 := by rw [r3]; simp; field_simp
  have r33 : √b * r 3 2 = M 0 3 := by rw [r3]; simp; field_simp
  have r34 : √b * r 3 3 = M 0 4 := by rw [r3]; simp; field_simp
  simp only [Fin.sum_univ_four] at hr
  set k : Matrix (Fin 5) (Fin 5) ℝ := !![1, 0, 0, 0, 0; 0, r 0 0, r 1 0, r 2 0, r 3 0; 0, r 0 1, r 1 1, r 2 1, r 3 1; 0, r 0 2, r 1 2, r 2 2, r 3 2; 0, r 0 3, r 1 3, r 2 3, r 3 3] with hk
  have k1 : kᵀ * k = 1 := by
    ext i j
    have a := fun i j => hr i j
    fin_cases i <;> fin_cases j <;> simp [hk, Matrix.mul_apply, Fin.sum_univ_five] <;>
      first
      | simpa using hr 0 0 | simpa using hr 0 1 | simpa using hr 0 2 | simpa using hr 0 3 | simpa using hr 1 0 | simpa using hr 1 1 | simpa using hr 1 2 | simpa using hr 1 3
      | simpa using hr 2 0 | simpa using hr 2 1 | simpa using hr 2 2 | simpa using hr 2 3 | simpa using hr 3 0 | simpa using hr 3 1 | simpa using hr 3 2 | simpa using hr 3 3
  have k2 : gm .dS * k = k * gm .dS := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hk, gm, Space.sgn]
  have kI : Isom .dS k := ⟨by rw [mul_assoc, k2, ← mul_assoc, k1, one_mul], by simp [hk]⟩
  have v1 : k *ᵥ nul .dS = ![-1, r 3 0, r 3 1, r 3 2, r 3 3] := by
    ext i; fin_cases i <;> simp [hk, nul, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have v2 : k *ᵥ Pi.single 1 1 = ![0, r 0 0, r 0 1, r 0 2, r 0 3] := by
    ext i; fin_cases i <;> simp [hk, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.single_apply]
  have f1 := isom_form h.1 (k *ᵥ nul .dS)
  have f2 := isom_form h.1 (k *ᵥ Pi.single 1 1)
  have t1 : (M *ᵥ (k *ᵥ nul .dS)) 0 = √b - √(1 + b) := by
    rw [v1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [← r31, ← r32, ← r33, ← r34, M0]
    have := hr 3 3; simp at this; linear_combination √b * this
  have t2 : (M *ᵥ (k *ᵥ Pi.single 1 1)) 0 = 0 := by
    rw [v2]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [← r31, ← r32, ← r33, ← r34]
    have := hr 3 0; simp at this; linear_combination √b * this
  rw [isom_form kI.1] at f1 f2
  refine ⟨k, kI, k1, ?_, ?_⟩
  · have n : form .dS (nul .dS) (nul .dS) = 0 := by simp [form, nul, Space.sgn]
    rw [n] at f1
    have := near_root b0
    simp only [sq5, Fin.sum_univ_five]
    simp only [form, Space.sgn, t1] at f1
    rw [t1]
    have q : 1 / (4 * b) = (1 / b) / 4 := by field_simp
    have q' : 0 < 1 / b := by positivity
    nlinarith
  · have n : form .dS (Pi.single 1 1) (Pi.single 1 1) = 1 := by simp [form, Pi.single_apply]
    rw [n] at f2
    simp only [sq5, Fin.sum_univ_five]
    simp only [form, Space.sgn, t2] at f2
    rw [t2]; linarith

/-- The largest eigenvalue of a symmetric matrix of size two. -/
lemma top_eig (p q r : ℝ) (h : 0 < p + r) : ∃ l y0 y4 : ℝ, 0 < l ∧ p + r ≤ 2 * l ∧ y0 ^ 2 + y4 ^ 2 = 1 ∧ p * y0 + q * y4 = l * y0 ∧ q * y0 + r * y4 = l * y4 := by
  obtain ⟨d, d2, d0⟩ : ∃ d : ℝ, d ^ 2 = ((p - r) / 2) ^ 2 + q ^ 2 ∧ 0 ≤ d := ⟨√(((p - r) / 2) ^ 2 + q ^ 2), Real.sq_sqrt (by positivity), Real.sqrt_nonneg _⟩
  obtain ⟨z, z0, hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := !![p - ((p + r) / 2 + d), q; q, r - ((p + r) / 2 + d)])).2 (by rw [Matrix.det_fin_two_of]; linear_combination d2)
  have z1 := congrFun hz 0
  have z2 := congrFun hz 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at z1 z2
  have zn : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    by_contra k
    have a : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have a' : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    exact z0 (by ext i; fin_cases i; exacts [a, a'])
  obtain ⟨m, m2, m0⟩ : ∃ m : ℝ, m ^ 2 = z 0 ^ 2 + z 1 ^ 2 ∧ 0 < m := ⟨√(z 0 ^ 2 + z 1 ^ 2), Real.sq_sqrt zn.le, Real.sqrt_pos.2 zn⟩
  exact ⟨(p + r) / 2 + d, z 0 / m, z 1 / m, by linarith, by linarith, by field_simp; linarith, by field_simp; linarith, by field_simp; linarith⟩

/-- Two vectors of `ℝ³` are orthogonal to a unit vector. -/
lemma unit_ker (a b : Fin 3 → ℝ) : ∃ u : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0 ∧ b 0 * u 0 + b 1 * u 1 + b 2 * u 2 = 0 := by
  obtain ⟨v, v0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := !![a 0, a 1, a 2; b 0, b 1, b 2; 0, 0, 0])).2 (by simp [Matrix.det_fin_three])
  have v1 := congrFun hv 0
  have v2 := congrFun hv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at v1 v2
  have vn : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra k
    have a : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have a' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have a'' : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact v0 (by ext i; fin_cases i; exacts [a, a', a''])
  obtain ⟨w, w2, w0⟩ : ∃ w : ℝ, w ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ∧ 0 < w := ⟨√(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2), Real.sq_sqrt vn.le, Real.sqrt_pos.2 vn⟩
  refine ⟨fun i => v i / w, by field_simp; linarith, ?_, ?_⟩ <;> field_simp <;> linarith

lemma kak_adS (h : Isom .adS M) (b0 : 0 < boo .adS M) : ∃ k, Isom .adS k ∧ kᵀ * k = 1 ∧ sq5 (M *ᵥ (k *ᵥ nul .adS)) ≤ 1 / boo .adS M ∧ sq5 (M *ᵥ (k *ᵥ Pi.single 1 1)) = 1 := by
  obtain ⟨b, hb⟩ : ∃ b, b = boo .adS M := ⟨_, rfl⟩
  rw [← hb] at b0 ⊢
  obtain ⟨p, hp⟩ : ∃ p, p = M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = M 4 1 ^ 2 + M 4 2 ^ 2 + M 4 3 ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = M 0 1 * M 4 1 + M 0 2 * M 4 2 + M 0 3 * M 4 3 := ⟨_, rfl⟩
  have e : b = p + r := by rw [hb, hp, hr]; rfl
  -- the largest eigenvalue `l` of `B Bᵀ`, where `B` is the part of `M` that maps space to time
  obtain ⟨l, y0, y4, l0, lb, yn, y1, y2⟩ := top_eig p q r (by rw [← e]; exact b0)
  rw [← e] at lb
  -- a unit vector in the kernel of `B`
  obtain ⟨v, vn, v1, v2⟩ := unit_ker ![M 0 1, M 0 2, M 0 3] ![M 4 1, M 4 2, M 4 3]
  simp at v1 v2
  have s0 : 0 < √l := Real.sqrt_pos.2 l0
  have s2 : √l ^ 2 = l := Real.sq_sqrt l0.le
  have g0 : 0 < √(1 + l) := Real.sqrt_pos.2 (by linarith)
  have g2 : √(1 + l) ^ 2 = 1 + l := Real.sq_sqrt (by linarith)
  have R00 := congrFun (congrFun (isom_rows h.1) 0) 0
  have R04 := congrFun (congrFun (isom_rows h.1) 0) 4
  have R44 := congrFun (congrFun (isom_rows h.1) 4) 4
  simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn, Matrix.diagonal] at R00 R04 R44
  have A00 : M 0 0 ^ 2 + M 0 4 ^ 2 = 1 + p := by rw [hp]; linarith
  have A44 : M 4 0 ^ 2 + M 4 4 ^ 2 = 1 + r := by rw [hr]; linarith
  have A04 : M 0 0 * M 4 0 + M 0 4 * M 4 4 = q := by rw [hq]; linarith
  have bb : (M 0 1 * y0 + M 4 1 * y4) ^ 2 + (M 0 2 * y0 + M 4 2 * y4) ^ 2 + (M 0 3 * y0 + M 4 3 * y4) ^ 2 = l := by
    have : (M 0 1 * y0 + M 4 1 * y4) ^ 2 + (M 0 2 * y0 + M 4 2 * y4) ^ 2 + (M 0 3 * y0 + M 4 3 * y4) ^ 2 = y0 * (p * y0 + q * y4) + y4 * (q * y0 + r * y4) := by rw [hp, hq, hr]; ring
    rw [this, y1, y2]; linear_combination l * yn
  have aa : (M 0 0 * y0 + M 4 0 * y4) ^ 2 + (M 0 4 * y0 + M 4 4 * y4) ^ 2 = 1 + l := by
    have : (M 0 0 * y0 + M 4 0 * y4) ^ 2 + (M 0 4 * y0 + M 4 4 * y4) ^ 2 = y0 * (p * y0 + q * y4) + y4 * (q * y0 + r * y4) + (y0 ^ 2 + y4 ^ 2) := by
      linear_combination y0 ^ 2 * A00 + y4 ^ 2 * A44 + 2 * y0 * y4 * A04
    rw [this, y1, y2]; linear_combination (l + 1) * yn
  obtain ⟨x, hx, hx2⟩ := ext_basis (n := 3) ![v, 0, ![(M 0 1 * y0 + M 4 1 * y4) / √l, (M 0 2 * y0 + M 4 2 * y4) / √l, (M 0 3 * y0 + M 4 3 * y4) / √l]] {0, 2} fun i hi j hj => by
    have a1 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by linarith
    have a2 : (M 0 1 * y0 + M 4 1 * y4) / √l * ((M 0 1 * y0 + M 4 1 * y4) / √l) + (M 0 2 * y0 + M 4 2 * y4) / √l * ((M 0 2 * y0 + M 4 2 * y4) / √l) + (M 0 3 * y0 + M 4 3 * y4) / √l * ((M 0 3 * y0 + M 4 3 * y4) / √l) = 1 := by
      field_simp; rw [s2]; linarith
    have a3 : v 0 * ((M 0 1 * y0 + M 4 1 * y4) / √l) + v 1 * ((M 0 2 * y0 + M 4 2 * y4) / √l) + v 2 * ((M 0 3 * y0 + M 4 3 * y4) / √l) = 0 := by
      field_simp; linear_combination y0 * v1 + y4 * v2
    have a4 : (M 0 1 * y0 + M 4 1 * y4) / √l * (v 0) + (M 0 2 * y0 + M 4 2 * y4) / √l * (v 1) + (M 0 3 * y0 + M 4 3 * y4) / √l * (v 2) = 0 := by
      rw [← a3]; ring
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp only [Fin.sum_univ_three] <;> simpa using by assumption
  have x0 := hx2 0 (by simp)
  have x2 := hx2 2 (by simp)
  have x20 : √l * x 2 0 = M 0 1 * y0 + M 4 1 * y4 := by rw [x2]; simp; field_simp
  have x21 : √l * x 2 1 = M 0 2 * y0 + M 4 2 * y4 := by rw [x2]; simp; field_simp
  have x22 : √l * x 2 2 = M 0 3 * y0 + M 4 3 * y4 := by rw [x2]; simp; field_simp
  have x00 : x 0 0 = v 0 := by rw [x0]; rfl
  have x01 : x 0 1 = v 1 := by rw [x0]; rfl
  have x02 : x 0 2 = v 2 := by rw [x0]; rfl
  simp only [Fin.sum_univ_three] at hx
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = (M 0 0 * y0 + M 4 0 * y4) / √(1 + l) := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ t4, t4 = (M 0 4 * y0 + M 4 4 * y4) / √(1 + l) := ⟨_, rfl⟩
  have T0 : √(1 + l) * t0 = M 0 0 * y0 + M 4 0 * y4 := by rw [ht0]; field_simp
  have T4 : √(1 + l) * t4 = M 0 4 * y0 + M 4 4 * y4 := by rw [ht4]; field_simp
  have tt : t0 * t0 + t4 * t4 = 1 := by rw [ht0, ht4]; field_simp; rw [g2]; linarith
  set k : Matrix (Fin 5) (Fin 5) ℝ := !![t4, 0, 0, 0, t0; 0, x 0 0, x 1 0, x 2 0, 0; 0, x 0 1, x 1 1, x 2 1, 0; 0, x 0 2, x 1 2, x 2 2, 0; -t0, 0, 0, 0, t4] with hk
  have k1 : kᵀ * k = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hk, Matrix.mul_apply, Fin.sum_univ_five] <;>
      first
      | linarith | simpa using hx 0 0 | simpa using hx 0 1 | simpa using hx 0 2 | simpa using hx 1 0 | simpa using hx 1 1 | simpa using hx 1 2 | simpa using hx 2 0 | simpa using hx 2 1 | simpa using hx 2 2
  have k2 : gm .adS * k = k * gm .adS := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hk, gm, Space.sgn]
  have kI : Isom .adS k := ⟨by rw [mul_assoc, k2, ← mul_assoc, k1, one_mul], by simp [hk]; linarith⟩
  have u1 : k *ᵥ nul .adS = ![-t0, x 2 0, x 2 1, x 2 2, -t4] := by
    ext i; fin_cases i <;> simp [hk, nul, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have u2 : k *ᵥ Pi.single 1 1 = ![0, x 0 0, x 0 1, x 0 2, 0] := by
    ext i; fin_cases i <;> simp [hk, Matrix.mulVec, dotProduct, Pi.single_apply]
  have f1 := isom_form h.1 (k *ᵥ nul .adS)
  have f2 := isom_form h.1 (k *ᵥ Pi.single 1 1)
  have c0 : (M *ᵥ (k *ᵥ nul .adS)) 0 = (√l - √(1 + l)) * y0 := by
    rw [u1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    refine mul_left_cancel₀ (mul_pos s0 g0).ne' ?_
    have a1 : √l * (M 0 1 * x 2 0 + M 0 2 * x 2 1 + M 0 3 * x 2 2) = l * y0 := by rw [← y1, hp, hq]; linear_combination M 0 1 * x20 + M 0 2 * x21 + M 0 3 * x22
    have a2 : √(1 + l) * (M 0 0 * t0 + M 0 4 * t4) = (1 + l) * y0 := by linear_combination M 0 0 * T0 + M 0 4 * T4 + y0 * A00 + y4 * A04 + y1
    linear_combination √(1 + l) * a1 - √l * a2 - √(1 + l) * y0 * s2 + √l * y0 * g2
  have c4 : (M *ᵥ (k *ᵥ nul .adS)) 4 = (√l - √(1 + l)) * y4 := by
    rw [u1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    refine mul_left_cancel₀ (mul_pos s0 g0).ne' ?_
    have a1 : √l * (M 4 1 * x 2 0 + M 4 2 * x 2 1 + M 4 3 * x 2 2) = l * y4 := by rw [← y2, hr, hq]; linear_combination M 4 1 * x20 + M 4 2 * x21 + M 4 3 * x22
    have a2 : √(1 + l) * (M 4 0 * t0 + M 4 4 * t4) = (1 + l) * y4 := by linear_combination M 4 0 * T0 + M 4 4 * T4 + y4 * A44 + y0 * A04 + y2
    linear_combination √(1 + l) * a1 - √l * a2 - √(1 + l) * y4 * s2 + √l * y4 * g2
  have n0 : (M *ᵥ (k *ᵥ Pi.single 1 1)) 0 = 0 := by
    rw [u2]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    linear_combination M 0 1 * x00 + M 0 2 * x01 + M 0 3 * x02 + v1
  have n4 : (M *ᵥ (k *ᵥ Pi.single 1 1)) 4 = 0 := by
    rw [u2]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    linear_combination M 4 1 * x00 + M 4 2 * x01 + M 4 3 * x02 + v2
  rw [isom_form kI.1] at f1 f2
  refine ⟨k, kI, k1, ?_, ?_⟩
  · have n : form .adS (nul .adS) (nul .adS) = 0 := by simp [form, nul, Space.sgn]
    rw [n] at f1
    have nr := near_root l0
    simp only [sq5, Fin.sum_univ_five]
    simp only [form, Space.sgn] at f1
    have sm : (M *ᵥ (k *ᵥ nul .adS)) 0 ^ 2 + (M *ᵥ (k *ᵥ nul .adS)) 4 ^ 2 = (√(1 + l) - √l) ^ 2 := by rw [c0, c4]; linear_combination (√(1 + l) - √l) ^ 2 * yn
    have q1 : 2 * (1 / (4 * l)) ≤ 1 / b := by rw [show 2 * (1 / (4 * l)) = 1 / (2 * l) by field_simp; norm_num]; exact one_div_le_one_div_of_le b0 lb
    linarith
  · have n : form .adS (Pi.single 1 1) (Pi.single 1 1) = 1 := by simp [form]
    rw [n] at f2
    simp only [sq5, Fin.sum_univ_five]
    simp only [form, Space.sgn, n0, n4] at f2
    rw [n0, n4]; linarith

/-- **Large isometries contract a null direction**, after a rotation `k`. -/
theorem kak (h : Isom S M) (b0 : 0 < boo S M) : ∃ k, Isom S k ∧ kᵀ * k = 1 ∧ sq5 (M *ᵥ (k *ᵥ nul S)) ≤ 1 / boo S M ∧ sq5 (M *ᵥ (k *ᵥ Pi.single 1 1)) = 1 := by
  cases S
  · exact kak_dS h b0
  · exact kak_adS h b0

/-- `boo S M` controls all matrix elements. -/
lemma boo_le (h : Isom S M) : ∑ i, ∑ j, M i j ^ 2 = 5 + 4 * boo S M := by
  have a := fun i => congrFun (congrFun (isom_rows h.1) i) i
  have c := fun i => congrFun (congrFun h.1 i) i
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have c0 := c 0; have c4 := c 4
  cases S <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn, Matrix.diagonal] at a0 a1 a2 a3 a4 c0 c4 <;> simp only [Fin.sum_univ_five, boo] <;> linarith

end RealTime.Wick
