module

public import DSTriviality.Correlation
public import DSTriviality.SphereTree

/-!
# A lower bound for the two-point function with a lowered mass

`Flow.two_point_ge`: if `G' ≥ G v G - E` with a constant matrix `E ≥ 0`, then `G_s ≥ R_s - s r_s E r_sᵀ`, where `r_s = (1 - s G₀ v)⁻¹` and `R_s = r_s G₀`.
`low_fin`: for `φ⁴` the matrix `E` is given by the tree bound, with the propagator `R₁`.
-/

@[expose] public section

open Filter Topology Set Finset

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Flow
variable {v : Matrix ι ι ℝ} {G G' : ℝ → Matrix ι ι ℝ}

lemma res_mono {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (hsum : Summable fun n : ℕ => K ^ n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (i j : ι) :
    (1 : Matrix ι ι ℝ) i j ≤ res K s i j ∧ res K s i j ≤ res K 1 i j := by
  have one : (1 : ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have H : ∀ {t}, t ∈ Icc (0:ℝ) 1 → HasSum (fun n : ℕ => ((t • K) ^ n) i j) (res K t i j) := fun {t} ht => by
    rw [(res_eq_tsum hK hsum ht).2]
    exact Pi.hasSum.1 (Pi.hasSum.1 (summable_smul_pow hK hsum ht).hasSum i) j
  have p : ∀ {t}, t ∈ Icc (0:ℝ) 1 → ∀ n, 0 ≤ ((t • K) ^ n) i j := fun {t} ht n => by
    rw [smul_pow]; exact mul_nonneg (pow_nonneg ht.1 n) (hK.pow n i j)
  constructor
  · have := (H hs).summable.sum_le_tsum {0} fun n _ => p hs n
    rwa [(H hs).tsum_eq, Finset.sum_singleton, pow_zero] at this
  · refine hasSum_le (fun n => ?_) (H hs) (H one)
    rw [smul_pow, smul_pow, one_pow, one_smul]
    exact mul_le_of_le_one_left (hK.pow n i j) (pow_le_one₀ hs.1 hs.2)

/-- The propagator is symmetric. -/
lemma prop_symm (h : Flow v G G') (sv : v.IsSymm) (sG : (G 0).IsSymm) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (res (G 0 * v) s * G 0).transpose = res (G 0 * v) s * G 0 := by
  have u := res_isUnit h.K_nonneg h.summable hs
  have ut : IsUnit (1 - s • (v * G 0)).det := by
    have : (1 - s • (v * G 0)) = (1 - s • (G 0 * v)).transpose := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, sv.eq, sG.eq, Matrix.transpose_one]
    rw [this, Matrix.det_transpose]; exact u
  have e : (1 - s • (G 0 * v)) * G 0 = G 0 * (1 - s • (v * G 0)) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  unfold res
  rw [Matrix.transpose_mul, sG.eq, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, sv.eq, sG.eq, Matrix.transpose_one]
  calc _ = (1 - s • (G 0 * v))⁻¹ * ((1 - s • (G 0 * v)) * G 0) * (1 - s • (v * G 0))⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ u, one_mul]
    _ = _ := by rw [e, mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ ut, mul_one]

/-- The derivative of `s r E rᵀ`. -/
lemma err_deriv (h : Flow v G G') (E : Matrix ι ι ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x y : ι) :
    HasDerivAt (fun t => t * (res (G 0 * v) t * E * (res (G 0 * v) t).transpose) x y)
      ((res (G 0 * v) s * E * (res (G 0 * v) s).transpose) x y + s * ((res (G 0 * v) s * (G 0 * v) * res (G 0 * v) s) * E * (res (G 0 * v) s).transpose
        + res (G 0 * v) s * E * (res (G 0 * v) s * (G 0 * v) * res (G 0 * v) s).transpose) x y) s := by
  have d := fun i j => res_hasDerivAt h.K_nonneg h.summable hs i j
  have e : ∀ (P Q : Matrix ι ι ℝ), (P * E * Q.transpose) x y = ∑ j, ∑ i, P x i * E i j * Q y j := fun P Q => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have k : HasDerivAt (fun t => ∑ j, ∑ i, res (G 0 * v) t x i * E i j * res (G 0 * v) t y j)
      (∑ j, ∑ i, ((res (G 0 * v) s * (G 0 * v) * res (G 0 * v) s) x i * E i j * res (G 0 * v) s y j + res (G 0 * v) s x i * E i j * (res (G 0 * v) s * (G 0 * v) * res (G 0 * v) s) y j)) s :=
    HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ((d x i).mul_const (E i j)).mul (d y j)
  simp only [e, Matrix.add_apply]
  refine ((hasDerivAt_id' s).mul k).congr_deriv ?_
  simp only [Finset.sum_add_distrib, one_mul]

/-- **The lower bound.** -/
theorem two_point_ge (h : Flow v G G') (sv : v.IsSymm) (sG : (G 0).IsSymm) {E : Matrix ι ι ℝ} (E0 : EntryNonneg E)
    (ge : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, (G s * v * G s) x y - E x y ≤ G' s x y) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, (res (G 0 * v) s * G 0) x y - s * (res (G 0 * v) s * E * (res (G 0 * v) s).transpose) x y ≤ G s x y := by
  set r := res (G 0 * v) with hr
  set R : ℝ → Matrix ι ι ℝ := fun s => r s * G 0 with hR
  have dR : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, HasDerivAt (fun t => R t x y) ((R s * v * R s) x y) s := fun s hs x y => h.res_mul_hasDerivAt hs x y
  have r0 : ∀ s ∈ Icc (0:ℝ) 1, EntryNonneg (r s) := fun s hs => res_nonneg h.K_nonneg h.summable hs
  have R0 : ∀ s ∈ Icc (0:ℝ) 1, EntryNonneg (R s) := fun s hs => (r0 s hs).mul (h.G_nonneg 0 (by simp))
  have cRv : ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, ContinuousAt (fun t => (R t * v) i j) s := fun s hs i j => by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => ((dR s hs i k).continuousAt.mul_const (v k j))
  obtain ⟨C, hC, b⟩ := exists_entry_bound cRv
  set A : ℝ → Matrix ι ι ℝ := fun s => s • (r s * E * (r s).transpose) with hA
  have key := nonneg_of_deriv_ge (κ := ι × ι) (u := fun t p => G t p.1 p.2 - R t p.1 p.2 + t * (r t * E * (r t).transpose) p.1 p.2)
    (u' := fun s p => G' s p.1 p.2 - (R s * v * R s) p.1 p.2 + ((r s * E * (r s).transpose) p.1 p.2 + s * ((r s * (G 0 * v) * r s) * E * (r s).transpose + r s * E * (r s * (G 0 * v) * r s).transpose) p.1 p.2))
    (C := Fintype.card ι * C + Fintype.card ι * C)
    (fun s hs p => ((h.deriv s hs p.1 p.2).sub (dR s hs p.1 p.2)).add (h.err_deriv E hs p.1 p.2)) ?_ ?_
  · intro s hs x y
    have := key s hs (x, y)
    simp only at this
    linarith
  · intro s hs e he hu p
    have hD : ∀ a c, -e ≤ (G s - R s + A s) a c := fun a c => hu (a, c)
    have symR : (R s).transpose = R s := h.prop_symm sv sG hs
    -- the algebra
    have alg : G s * v * G s - R s * v * R s + s • ((r s * (G 0 * v) * r s) * E * (r s).transpose + r s * E * (r s * (G 0 * v) * r s).transpose)
        = (R s * v) * (G s - R s + A s) + (G s - R s + A s) * (R s * v).transpose + (G s - R s) * v * (G s - R s) := by
      have t1 : (R s * v).transpose = v * R s := by rw [Matrix.transpose_mul, symR, sv.eq]
      have t2 : (r s * (G 0 * v) * r s).transpose = (r s).transpose * (R s * v).transpose := by rw [← Matrix.transpose_mul]; simp only [hR, mul_assoc]
      have t3 : r s * (G 0 * v) * r s = R s * v * r s := by simp only [hR, mul_assoc]
      rw [t2, t3, t1]
      simp only [hA, smul_add, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have a1 : R s * v * r s * E * (r s).transpose = R s * v * (r s * E * (r s).transpose) := by simp only [mul_assoc]
      have a2 : r s * E * ((r s).transpose * (v * R s)) = r s * E * (r s).transpose * (v * R s) := by simp only [mul_assoc]
      rw [a1, a2]
      noncomm_ring
    have alg' := congrFun (congrFun alg p.1) p.2
    have pos : 0 ≤ ((G s - R s) * v * (G s - R s)) p.1 p.2 := by
      have n : EntryNonneg (R s - G s) := fun i j => sub_nonneg.2 (h.two_point_le s hs i j)
      have : (G s - R s) * v * (G s - R s) = (R s - G s) * v * (R s - G s) := by noncomm_ring
      rw [this]; exact (n.mul h.v_nonneg).mul n _ _
    have l1 := sum_lower he (fun c => ((R0 s hs).mul h.v_nonneg) p.1 c) (fun c => b s hs p.1 c) (fun c => hD c p.2)
    have l2 := sum_lower he (fun c => ((R0 s hs).mul h.v_nonneg) p.2 c) (fun c => b s hs p.2 c) (fun c => hD p.1 c)
    have e1 : ((R s * v) * (G s - R s + A s)) p.1 p.2 = ∑ c, (R s * v) p.1 c * (G s - R s + A s) c p.2 := Matrix.mul_apply
    have e2 : ((G s - R s + A s) * (R s * v).transpose) p.1 p.2 = ∑ c, (R s * v) p.2 c * (G s - R s + A s) p.1 c := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ => by rw [Matrix.transpose_apply, mul_comm]
    have big : E p.1 p.2 ≤ (r s * E * (r s).transpose) p.1 p.2 := by
      have m := fun i j => (res_mono h.K_nonneg h.summable hs i j).1
      have o : ∀ i j, 0 ≤ (1 : Matrix ι ι ℝ) i j := fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num
      calc E p.1 p.2 = ((1 : Matrix ι ι ℝ) * E * (1 : Matrix ι ι ℝ).transpose) p.1 p.2 := by simp
        _ ≤ _ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.sum_le_sum fun j _ => mul_le_mul (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (m _ _) (E0 _ _)) (m _ _) (o _ _)
            (Finset.sum_nonneg fun i _ => mul_nonneg (r0 s hs _ _) (E0 _ _))
    have g := ge s hs p.1 p.2
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at alg' e1 e2 l1 l2 g ⊢
    rw [e1, e2] at alg'
    linarith
  · intro p
    simp [hR, hr, res_zero]

end Flow

section phi
universe u
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
open PhiFour

/-- **The lower bound for `φ⁴` with a lowered mass.** -/
theorem low_fin {l : ℝ} (hl : 0 < l) {b : κ → ℝ} {J : Matrix κ κ ℝ} (hJ : EntryNonneg J) (sJ : J.IsSymm) {v : κ → ℝ} (v0 : ∀ x, 0 ≤ v x)
    (hsum : Summable fun n : ℕ => (Gmat (fun _ => 4 * l) b J * Matrix.diagonal v) ^ n) {r R : Matrix κ κ ℝ} (hr : r = (1 - Gmat (fun _ => 4 * l) b J * Matrix.diagonal v)⁻¹) (hR : R = r * Gmat (fun _ => 4 * l) b J) (x y : κ) :
    R x y - 12 * l * ∑ w, (r * R) x w * (r * R) y w * ∑ u, v u * R u w ^ 2 ≤ S2 (fun _ => 4 * l) b (J + Matrix.diagonal v) x y := by
  have l4 : ∀ _ : κ, (0:ℝ) < 4 * l := fun _ => by positivity
  set V := Matrix.diagonal v with hV
  have V0 : EntryNonneg V := fun x y => by rw [hV, Matrix.diagonal_apply]; split_ifs <;> [exact v0 x; exact le_rfl]
  have sV : V.IsSymm := Matrix.isSymm_diagonal _
  have F := flow (b := b) l4 hJ V0 sV hsum
  have z : Gmat (fun _ => 4 * l) b (J + (0 : ℝ) • V) = Gmat (fun _ => 4 * l) b J := by rw [zero_smul, add_zero]
  have e1 : res (Gmat (fun _ => 4 * l) b (J + (0 : ℝ) • V) * V) 1 = r := by rw [z, hr]; simp [res]
  set E : Matrix κ κ ℝ := Matrix.of fun x y => 12 * l * ∑ w, R x w * R y w * ∑ u, v u * R u w ^ 2 with hE
  have up : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, S2 (fun _ => 4 * l) b (J + s • V) x y ≤ R x y := fun s hs x y => by
    refine (F.two_point_le s hs x y).trans ?_
    have : R = res (Gmat (fun _ => 4 * l) b (J + (0 : ℝ) • V) * V) 1 * Gmat (fun _ => 4 * l) b (J + (0 : ℝ) • V) := by rw [e1, z, hR]
    rw [this, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (Flow.res_mono F.K_nonneg F.summable hs x k).2 (F.G_nonneg 0 (by simp) _ _)
  have R0 : EntryNonneg R := fun x y => (F.G_nonneg 1 (by simp) x y).trans (up 1 (by simp) x y)
  have E0 : EntryNonneg E := fun x y => mul_nonneg (show 0 ≤ 12 * l by positivity) (Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (R0 _ _) (R0 _ _)) (Finset.sum_nonneg fun u _ => mul_nonneg (v0 u) (sq_nonneg _)))
  have key := F.two_point_ge sV (by ext i j; exact S2_symm _ _ _ _ _) E0 (fun s hs x y => ?_) 1 (by simp) x y
  · rw [e1, z, ← hR, one_smul, one_mul] at key
    refine le_trans (le_of_eq ?_) key
    congr 1
    have : ∀ a c, (r * R) a c = ∑ i, r a i * R i c := fun a c => Matrix.mul_apply
    simp only [Matrix.mul_apply (M := r * E), Matrix.mul_apply (M := r) (N := E), Matrix.transpose_apply, this, hE, Matrix.of_apply]
    symm
    calc ∑ j, (∑ i, r x i * (12 * l * ∑ w, R i w * R j w * ∑ u, v u * R u w ^ 2)) * r y j
        = ∑ j, ∑ i, ∑ w, 12 * l * ((r x i * R i w) * (r y j * R j w) * ∑ u, v u * R u w ^ 2) := Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ j, ∑ w, ∑ i, 12 * l * ((r x i * R i w) * (r y j * R j w) * ∑ u, v u * R u w ^ 2) := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ w, ∑ j, ∑ i, 12 * l * ((r x i * R i w) * (r y j * R j w) * ∑ u, v u * R u w ^ 2) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  · have hK : EntryNonneg (J + s • V) := fun i j => add_nonneg (hJ i j) (mul_nonneg hs.1 (V0 i j))
    have sK : (J + s • V).IsSymm := sJ.add (sV.smul s)
    change _ ≤ dG (fun _ => 4 * l) b (J + s • V) V x y
    rw [dG_eq _ b _ sV]
    have d : ∑ u, ∑ u', V u u' * U4 (fun _ => 4 * l) b (J + s • V) x y u u' = ∑ u, v u * U4 (fun _ => 4 * l) b (J + s • V) x y u u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u (fun u' _ h => by rw [hV, Matrix.diagonal_apply_ne _ (Ne.symm h), zero_mul]) fun h => absurd (Finset.mem_univ u) h, hV, Matrix.diagonal_apply_eq]
    rw [d]
    have t : ∀ u, -U4 (fun _ => 4 * l) b (J + s • V) x y u u ≤ 24 * l * ∑ w, R x w * R y w * R u w ^ 2 := fun u => by
      have T := (Sphere.tree24 hl hK sK b x y u u).2
      rw [Sphere.C4_eq] at T
      refine T.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity))
      have g : ∀ a c, 0 ≤ Sphere.G2 l b (J + s • V) a c ∧ Sphere.G2 l b (J + s • V) a c ≤ R a c := fun a c => by
        have : Sphere.G2 l b (J + s • V) a c = S2 (fun _ => 4 * l) b (J + s • V) a c := Sphere.ex_eq _ _ _ _
        rw [this]; exact ⟨F.G_nonneg s hs a c, up s hs a c⟩
      calc _ = Sphere.G2 l b (J + s • V) x w * Sphere.G2 l b (J + s • V) y w * (Sphere.G2 l b (J + s • V) u w * Sphere.G2 l b (J + s • V) u w) := by ring
        _ ≤ R x w * R y w * (R u w * R u w) := mul_le_mul (mul_le_mul (g _ _).2 (g _ _).2 (g _ _).1 (R0 _ _)) (mul_le_mul (g _ _).2 (g _ _).2 (g _ _).1 (R0 _ _)) (mul_nonneg (g _ _).1 (g _ _).1) (mul_nonneg (R0 _ _) (R0 _ _))
        _ = _ := by ring
    have S : -(∑ u, v u * U4 (fun _ => 4 * l) b (J + s • V) x y u u) ≤ 2 * E x y := by
      calc _ = ∑ u, v u * -U4 (fun _ => 4 * l) b (J + s • V) x y u u := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        _ ≤ ∑ u, v u * (24 * l * ∑ w, R x w * R y w * R u w ^ 2) := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (t u) (v0 u)
        _ = _ := by
          simp only [hE, Matrix.of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring
    linarith

end phi

end DSTriviality
