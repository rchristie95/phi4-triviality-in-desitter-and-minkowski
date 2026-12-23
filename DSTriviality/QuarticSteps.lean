import DSTriviality.WalkPerturb
import DSTriviality.Propagator
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Steps (1) and (2) of Theorem 6, for lattice `φ⁴`

The lattice field is `χ = φ/Ω`, at a site with weight `m x = a⁴ Ω⁴`.  The vertex is `λ/4 ∑ m χ⁴`, and `J`, `b` describe the
critical reference model with propagator `G₀`.  The model has the extra factor `exp(A/2 ∑ m χ²)`, `A = 2 - M²`.

* `propagator_data`: (SL) and (D) in the form used in `Propagator.lean`.
* `cumulant_upper`, `cumulant_lower`: the bounds on the fourth cumulant of `∑ m χ` from the tree bound and (S).
* `steps_one_two`: along any sequence of such models with `λ → 0` and `λ ∑∑ m m G₀² → 0`, and with `s = √λ σ²` in a compact subset of
  `(0, ∞)`: `M² → 0`, `√λ G → s` in `L²`, and `6 V s⁴ - 54 V² s⁶ - o(1) ≤ 3 s² - ⟨Y⁴⟩ ≤ 6 V s⁴ + o(1)`.

No monotonicity of `U₄` is used.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

section one
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Averages are linear. -/
lemma avg_lin {κ : Type*} (t : Finset κ) {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (c : κ → ℝ)
    {p : κ → (ι → ℝ) → ℝ} (hp : ∀ i, Tame (p i)) : avg lam b K (fun φ => ∑ i ∈ t, c i * p i φ) = ∑ i ∈ t, c i * avg lam b K (p i) := by
  have e : wI lam b K (fun φ => ∑ i ∈ t, c i * p i φ) = ∑ i ∈ t, c i * wI lam b K (p i) := by
    unfold wI
    simp only [sum_mul]
    rw [integral_finsetSum _ fun i _ => by simpa only [mul_assoc] using (tame_int (b := b) hl K (hp i)).const_mul (c i)]
    refine sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]; congr 1; ext φ; ring
  rw [avg_eq, e, sum_div]
  exact sum_congr rfl fun i _ => by rw [avg_eq, mul_div_assoc]

/-- The fourth cumulant, `∑∑∑∑ m m m m |U₄|`. -/
noncomputable def W4 (lam b m : ι → ℝ) (K : Matrix ι ι ℝ) : ℝ :=
  ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * -U4 lam b K x j k l

lemma mean2 {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    avg lam b K (fun φ => (∑ x, m x * φ x) ^ 2) = tot m (S2 lam b K) := by
  have e : (fun φ : ι → ℝ => (∑ x, m x * φ x) ^ 2) = fun φ => ∑ q : ι × ι, (m q.1 * m q.2) * (φ q.2 * φ q.1) := by
    ext φ; rw [sq, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e, avg_lin _ hl K _ (p := fun (q : ι × ι) φ => φ q.2 * φ q.1) fun q => (Tame.coord q.2).mul (.coord q.1), Fintype.sum_prod_type]
  unfold tot bar
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold S2; ring

lemma mean4 {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    W4 lam b m K = 3 * avg lam b K (fun φ => (∑ x, m x * φ x) ^ 2) ^ 2 - avg lam b K (fun φ => (∑ x, m x * φ x) ^ 4) := by
  have e : (fun φ : ι → ℝ => (∑ x, m x * φ x) ^ 4)
      = fun φ => ∑ q : ι × ι × ι × ι, (m q.1 * m q.2.1 * m q.2.2.1 * m q.2.2.2) * (φ q.1 * φ q.2.1 * φ q.2.2.1 * φ q.2.2.2) := by
    ext φ
    simp only [Fintype.sum_prod_type]
    have : (∑ x, m x * φ x) ^ 4 = (∑ x, m x * φ x) * ((∑ x, m x * φ x) * ((∑ x, m x * φ x) * (∑ x, m x * φ x))) := by ring
    rw [this]
    simp only [sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  have f4 : avg lam b K (fun φ => (∑ x, m x * φ x) ^ 4)
      = ∑ x, ∑ j, ∑ k, ∑ l, m x * m j * m k * m l * S4 lam b K x j k l := by
    rw [e, avg_lin _ hl K _ (p := fun (q : ι × ι × ι × ι) φ => φ q.1 * φ q.2.1 * φ q.2.2.1 * φ q.2.2.2) fun q => (((Tame.coord q.1).mul (.coord q.2.1)).mul (.coord q.2.2.1)).mul (.coord q.2.2.2)]
    simp only [Fintype.sum_prod_type]; rfl
  have f2 : tot m (S2 lam b K) = ∑ x, ∑ j, m x * m j * S2 lam b K x j := by
    unfold tot bar; simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [S2_symm]; ring
  set T := tot m (S2 lam b K) with hT
  have p1 : ∑ x, ∑ j, ∑ k, ∑ l, m x * m j * m k * m l * (S2 lam b K x j * S2 lam b K k l) = T * T := by
    rw [f2]; simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have p2 : ∑ x, ∑ j, ∑ k, ∑ l, m x * m j * m k * m l * (S2 lam b K x k * S2 lam b K j l) = T * T := by
    rw [← p1]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have p3 : ∑ x, ∑ j, ∑ k, ∑ l, m x * m j * m k * m l * (S2 lam b K x l * S2 lam b K j k) = T * T := by
    rw [← p2]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [mean2 hl, ← hT, f4]
  have : 3 * T ^ 2 = T * T + T * T + T * T := by ring
  rw [this]
  nth_rewrite 1 [← p1]
  nth_rewrite 1 [← p2]
  rw [← p3]
  unfold W4
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold U4; ring

variable {m b ρ : ι → ℝ} {J : Matrix ι ι ℝ} {lam A e B : ℝ}

/-- (SL) and (D) with `v = A diag m`, in the form of `Propagator.Data`. -/
theorem propagator_data (hm : ∀ x, 0 < m x) (hJ : EntryNonneg J) (hs : J.IsSymm) (hl : 0 < lam) (A0 : 0 ≤ A) (A3 : A ≤ 3)
    (B0 : 0 ≤ B) (up : ∀ x, ∑ z, m z * S2 (fun x => lam * m x) b J x z ≤ 1)
    (row : ∀ x, |2 * ∑ z, m z * S2 (fun x => lam * m x) b J x z - 1| ≤ ρ x) (small : ∑ x, m x * ρ x ≤ e * ∑ x, m x)
    (three : ∀ x y, Propagator.cmp m (S2 (fun x => lam * m x) b J) (Propagator.cmp m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b J)) x y ≤ B) :
    Data m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b (J + Matrix.diagonal fun x => A * m x)) ρ lam A e B := by
  set v := Matrix.diagonal fun x => A * m x with hv
  have hl' : ∀ i, 0 < lam * m i := fun i => mul_pos hl (hm i)
  have nv : EntryNonneg v := fun i j => by
    rw [hv, Matrix.diagonal_apply]; split_ifs
    · exact mul_nonneg A0 (hm i).le
    · exact le_rfl
  have sv : v.IsSymm := Matrix.isSymm_diagonal _
  have col : ∀ F H : ι → ι → ℝ, ∀ x y, ∑ z, ∑ z', F x z * v z z' * H z' y = A * Propagator.cmp m F H x y := fun F H x y => by
    rw [Propagator.cmp, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single z (fun j _ hj => by rw [hv, Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), hv, Matrix.diagonal_apply_eq]
    ring
  refine ⟨fun x => (hm x).le, hl.le, A0, A3, B0, S2_nonneg hl' hJ, S2_nonneg hl' (nnK hl' hJ hs nv sv), S2_symm _ _ _,
    S2_symm _ _ _, up, row, small, three, fun x y => ?_, fun x y => ?_⟩
  · have := walk_SL hl' hJ hs nv sv b x y
    rwa [col] at this
  · have := walk_D hl' hJ hs nv sv b x y
    simp only [col, hw] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring

/-- Four averages of the tree sum. -/
lemma sum_tree (lam : ℝ) (m : ι → ℝ) (G : ι → ι → ℝ) :
    ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * ∑ w, 6 * (lam * m w) * (G x w * G j w * G k w * G l w)
      = 6 * lam * ∑ w, m w * bar m G w ^ 4 := by
  have p : ∀ w, bar m G w ^ 4 = ∑ x, m x * G x w * ∑ j, m j * G j w * ∑ k, m k * G k w * ∑ l, m l * G l w := fun w => by
    simp only [← sum_mul]; unfold bar; ring
  simp only [p, mul_sum]
  have c1 : ∀ F : ι → ι → ι → ι → ι → ℝ, ∑ x, ∑ j, ∑ k, ∑ l, ∑ w, F x j k l w = ∑ w, ∑ x, ∑ j, ∑ k, ∑ l, F x j k l w := fun F => by
    have h1 : ∀ x j k, ∑ l, ∑ w, F x j k l w = ∑ w, ∑ l, F x j k l w := fun _ _ _ => sum_comm
    have h2 : ∀ x j, ∑ k, ∑ w, ∑ l, F x j k l w = ∑ w, ∑ k, ∑ l, F x j k l w := fun _ _ => sum_comm
    have h3 : ∀ x, ∑ j, ∑ w, ∑ k, ∑ l, F x j k l w = ∑ w, ∑ j, ∑ k, ∑ l, F x j k l w := fun _ => sum_comm
    simp only [h1, h2, h3]; exact sum_comm
  rw [c1]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

/-- The upper bound on the fourth cumulant. -/
theorem cumulant_upper (hm : ∀ x, 0 < m x) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) (hl : 0 < lam) :
    W4 (fun x => lam * m x) b m K ≤ 6 * lam * ∑ w, m w * bar m (S2 (fun x => lam * m x) b K) w ^ 4 := by
  have hl' : ∀ i, 0 < lam * m i := fun i => mul_pos hl (hm i)
  set G := S2 (fun x => lam * m x) b K
  calc _ ≤ ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * ∑ w, 6 * (lam * m w) * (G x w * G j w * G k w * G l w) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
            (walk_tree hl' hK sK b x j k l) (hm l).le) (hm k).le) (hm j).le) (hm x).le
    _ = _ := sum_tree lam m G

/-- Four averages of a product of four one-point functions. -/
lemma four (m f1 f2 f3 f4 : ι → ℝ) : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * (f1 x * f2 j * f3 k * f4 l)
    = (∑ x, m x * f1 x) * (∑ x, m x * f2 x) * (∑ x, m x * f3 x) * (∑ x, m x * f4 x) := by
  have p : ∀ (f : ι → ℝ) (d c : ℝ), ∑ x, m x * (d * f x * c) = d * ((∑ x, m x * f x) * c) := fun f d c => by
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h1 : ∀ x j k, ∑ l, m l * (f1 x * f2 j * f3 k * f4 l) = f1 x * f2 j * f3 k * ∑ l, m l * f4 l := fun x j k => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h2 : ∀ x j, ∑ k, m k * (f1 x * f2 j * f3 k * ∑ l, m l * f4 l) = f1 x * f2 j * ((∑ k, m k * f3 k) * ∑ l, m l * f4 l) :=
    fun x j => p f3 _ _
  have h3 : ∀ x, ∑ j, m j * (f1 x * f2 j * ((∑ k, m k * f3 k) * ∑ l, m l * f4 l))
      = f1 x * ((∑ j, m j * f2 j) * ((∑ k, m k * f3 k) * ∑ l, m l * f4 l)) := fun x => p f2 _ _
  simp only [h1, h2, h3]
  have z := p f1 1 ((∑ j, m j * f2 j) * ((∑ k, m k * f3 k) * ∑ l, m l * f4 l))
  simp only [one_mul] at z
  rw [z]; ring

/-- Four averages of a one-bubble sum. -/
lemma sum_bub (lam : ℝ) (m b : ι → ℝ) (K : Matrix ι ι ℝ) :
    ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bub (fun x => lam * m x) b K x j k l
      = lam ^ 2 * ∑ w, m w * ∑ z, m z * (S2 (fun x => lam * m x) b K w z ^ 2
          * (bar m (S2 (fun x => lam * m x) b K) w ^ 2 * bar m (S2 (fun x => lam * m x) b K) z ^ 2)) := by
  set G := S2 (fun x => lam * m x) b K with hG
  have c1 : ∀ F : ι → ι → ι → ι → ι × ι → ℝ, ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * ∑ q, F x j k l q
      = ∑ q, ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * F x j k l q := fun F => by
    have h0 : ∀ (f : ι → ι × ι → ℝ), ∑ l, m l * ∑ q, f l q = ∑ q, ∑ l, m l * f l q := fun f => by
      simp only [mul_sum]; exact sum_comm
    simp only [h0]
  have e : ∀ x j k l, bub (fun x => lam * m x) b K x j k l
      = ∑ q : ι × ι, lam ^ 2 * (m q.1 * m q.2 * G q.1 q.2 ^ 2) * (G x q.1 * G j q.1 * G k q.2 * G l q.2) := fun x j k l => by
    rw [bub, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [c1, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h := four m (fun x => G x w) (fun x => G x w) (fun x => G x z) (fun x => G x z)
  have pull : ∀ c : ℝ, ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * (c * (G x w * G j w * G k z * G l z))
      = c * ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * (G x w * G j w * G k z * G l z) := fun c => by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [pull, h]
  unfold bar; ring

set_option maxHeartbeats 3000000 in
/-- The lower bound on the fourth cumulant. -/
theorem cumulant_lower (hm : ∀ x, 0 < m x) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) (hl : 0 < lam) :
    6 * lam * ∑ w, m w * bar m (S2 (fun x => lam * m x) b K) w ^ 4
      - 54 * lam ^ 2 * ∑ w, m w * ∑ z, m z * (S2 (fun x => lam * m x) b K w z ^ 2
          * (bar m (S2 (fun x => lam * m x) b K) w ^ 2 * bar m (S2 (fun x => lam * m x) b K) z ^ 2))
      ≤ W4 (fun x => lam * m x) b m K := by
  have hl' : ∀ i, 0 < lam * m i := fun i => mul_pos hl (hm i)
  have key : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l
        * (∑ w, 6 * (lam * m w) * (S2 (fun x => lam * m x) b K x w * S2 (fun x => lam * m x) b K j w
            * S2 (fun x => lam * m x) b K k w * S2 (fun x => lam * m x) b K l w) + U4 (fun x => lam * m x) b K x j k l)
      ≤ ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * (18 * (bub (fun x => lam * m x) b K x j k l
          + bub (fun x => lam * m x) b K x k j l + bub (fun x => lam * m x) b K x l j k)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (walk_S hl' hK sK b x j k l) (hm l).le) (hm k).le) (hm j).le) (hm x).le
  have sb := sum_bub lam m b K
  set G := S2 (fun x => lam * m x) b K with hG
  set bb := bub (fun x => lam * m x) b K with hbb
  have b2 : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x k j l = ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x j k l := by
    refine sum_congr rfl fun x _ => ?_
    congr 1
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have b3 : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x l j k = ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x k j l := by
    refine sum_congr rfl fun x _ => ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 1
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have R : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * (18 * (bb x j k l + bb x k j l + bb x l j k))
      = 54 * ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x j k l := by
    have : (54:ℝ) * ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x j k l
        = 18 * ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x j k l
          + 18 * ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x k j l
          + 18 * ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * bb x l j k := by rw [b3, b2]; ring
    rw [this]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have T : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l * ∑ w, 6 * (lam * m w) * (G x w * G j w * G k w * G l w)
      = 6 * lam * ∑ w, m w * bar m G w ^ 4 := sum_tree lam m G
  have L : ∑ x, m x * ∑ j, m j * ∑ k, m k * ∑ l, m l
        * (∑ w, 6 * (lam * m w) * (G x w * G j w * G k w * G l w) + U4 (fun x => lam * m x) b K x j k l)
      = 6 * lam * ∑ w, m w * bar m G w ^ 4 - W4 (fun x => lam * m x) b m K := by
    rw [← T, W4, ← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]; congr 1
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]; congr 1
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]; congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [L, R, sb] at key
  linarith

end one

/-! ### Replacing `√λ G` by the constant `s` -/

section replace
variable {ι : Type u} [Fintype ι] {m : ι → ℝ} (m0 : ∀ x, 0 ≤ m x) {a : ι → ℝ} {s M : ℝ} (s0 : 0 ≤ s) (sM : s ≤ M)
  (a0 : ∀ w, 0 ≤ a w) (aM : ∀ w, a w ≤ M)
include m0 s0 sM a0 aM

lemma quart_close : |∑ w, m w * a w ^ 4 - (∑ w, m w) * s ^ 4| ≤ 4 * M ^ 3 * ∑ w, m w * |a w - s| := by
  have M0 := s0.trans sM
  rw [sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  have e : m w * a w ^ 4 - m w * s ^ 4 = m w * ((a w ^ 3 + a w ^ 2 * s + a w * s ^ 2 + s ^ 3) * (a w - s)) := by ring
  have b0 := a0 w; have b1 := aM w
  have c : |a w ^ 3 + a w ^ 2 * s + a w * s ^ 2 + s ^ 3| ≤ 4 * M ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : a w ^ 3 ≤ M ^ 3 := by gcongr
    have h2 : a w ^ 2 * s ≤ M ^ 2 * M := by gcongr
    have h3 : a w * s ^ 2 ≤ M * M ^ 2 := by gcongr
    have h4 : s ^ 3 ≤ M ^ 3 := by gcongr
    nlinarith
  rw [e, abs_mul, abs_mul, abs_of_nonneg (m0 w)]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (abs_nonneg (a w - s))) (m0 w)
  linarith

lemma bubble_close (g : ι → ι → ℝ) : ∑ w, m w * ∑ z, m z * (g w z ^ 2 * (a w ^ 2 * a z ^ 2))
    ≤ (∑ w, m w) ^ 2 * s ^ 6 + M ^ 4 * (∑ w, m w * ∑ z, m z * (g w z - s) ^ 2 + 2 * M * ∑ w, m w * ∑ z, m z * |g w z - s|)
      + 4 * M ^ 5 * ((∑ w, m w) * ∑ w, m w * |a w - s|) := by
  have M0 := s0.trans sM
  have pt : ∀ w z, g w z ^ 2 * (a w ^ 2 * a z ^ 2) ≤ s ^ 6 + M ^ 4 * ((g w z - s) ^ 2 + 2 * M * |g w z - s|)
      + 2 * M ^ 5 * (|a w - s| + |a z - s|) := fun w z => by
    have b0 := a0 w; have b1 := aM w; have c0 := a0 z; have c1 := aM z
    set t := |g w z - s| with ht
    have t0 : 0 ≤ t := abs_nonneg _
    have g1 : g w z ^ 2 ≤ s ^ 2 + ((g w z - s) ^ 2 + 2 * M * t) := by
      have h1 : g w z - s ≤ t := le_abs_self _
      have h2 : s * (g w z - s) ≤ M * t := (mul_le_mul_of_nonneg_left h1 s0).trans (mul_le_mul_of_nonneg_right sM t0)
      nlinarith
    have p1 : a w ^ 2 * a z ^ 2 ≤ M ^ 4 := by
      calc _ ≤ M ^ 2 * M ^ 2 := by gcongr
        _ = _ := by ring
    have sqd : ∀ x, 0 ≤ x → x ≤ M → x ^ 2 ≤ s ^ 2 + 2 * M * |x - s| := fun x hx hM => by
      have h1 : x - s ≤ |x - s| := le_abs_self _
      have h2 : (x + s) * (x - s) ≤ (2 * M) * |x - s| :=
        (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      nlinarith
    have q1 := sqd _ b0 b1
    have q2 := sqd _ c0 c1
    have p2 : a w ^ 2 * a z ^ 2 ≤ s ^ 4 + 2 * M ^ 3 * (|a w - s| + |a z - s|) := by
      have u1 : a w ^ 2 * a z ^ 2 ≤ (s ^ 2 + 2 * M * |a w - s|) * a z ^ 2 := mul_le_mul_of_nonneg_right q1 (by positivity)
      have u2 : s ^ 2 * a z ^ 2 ≤ s ^ 2 * (s ^ 2 + 2 * M * |a z - s|) := mul_le_mul_of_nonneg_left q2 (by positivity)
      have u3 : 2 * M * |a w - s| * a z ^ 2 ≤ 2 * M * |a w - s| * M ^ 2 := by gcongr
      have u4 : s ^ 2 * (2 * M * |a z - s|) ≤ M ^ 2 * (2 * M * |a z - s|) := by gcongr
      nlinarith
    have r0 : 0 ≤ (g w z - s) ^ 2 + 2 * M * t := by positivity
    calc _ ≤ (s ^ 2 + ((g w z - s) ^ 2 + 2 * M * t)) * (a w ^ 2 * a z ^ 2) := mul_le_mul_of_nonneg_right g1 (by positivity)
      _ = s ^ 2 * (a w ^ 2 * a z ^ 2) + ((g w z - s) ^ 2 + 2 * M * t) * (a w ^ 2 * a z ^ 2) := by ring
      _ ≤ s ^ 2 * (s ^ 4 + 2 * M ^ 3 * (|a w - s| + |a z - s|)) + ((g w z - s) ^ 2 + 2 * M * t) * M ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_left p2 (by positivity)) (mul_le_mul_of_nonneg_left p1 r0)
      _ ≤ _ := by
          have : s ^ 2 * (2 * M ^ 3 * (|a w - s| + |a z - s|)) ≤ M ^ 2 * (2 * M ^ 3 * (|a w - s| + |a z - s|)) := by gcongr
          nlinarith
  calc _ ≤ ∑ w, m w * ∑ z, m z * (s ^ 6 + M ^ 4 * ((g w z - s) ^ 2 + 2 * M * |g w z - s|)
      + 2 * M ^ 5 * (|a w - s| + |a z - s|)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pt w z) (m0 z)) (m0 w)
    _ = _ := by
        set V := ∑ w, m w with hV
        have h : ∀ w, ∑ z, m z * (s ^ 6 + M ^ 4 * ((g w z - s) ^ 2 + 2 * M * |g w z - s|) + 2 * M ^ 5 * (|a w - s| + |a z - s|))
            = V * s ^ 6 + M ^ 4 * (∑ z, m z * (g w z - s) ^ 2) + 2 * M ^ 5 * (∑ z, m z * |g w z - s|)
              + 2 * M ^ 5 * (V * |a w - s|) + 2 * M ^ 5 * ∑ z, m z * |a z - s| := fun w => by
          simp only [hV, mul_sum, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        simp only [h]
        have k : ∀ (c1 c2 c3 : ℝ) (f1 f2 f3 : ι → ℝ), ∑ w, m w * (c1 + c2 * f1 w + c3 * f2 w + c3 * (V * f3 w) + c1 * 0)
            = V * c1 + c2 * ∑ w, m w * f1 w + c3 * ∑ w, m w * f2 w + c3 * (V * ∑ w, m w * f3 w) := fun c1 c2 c3 f1 f2 f3 => by
          rw [hV, sum_mul, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        have k2 := k (V * s ^ 6 + 2 * M ^ 5 * ∑ z, m z * |a z - s|) (M ^ 4) (2 * M ^ 5) (fun w => ∑ z, m z * (g w z - s) ^ 2)
          (fun w => ∑ z, m z * |g w z - s|) (fun w => |a w - s|)
        refine Eq.trans (sum_congr rfl fun w _ => ?_) (k2.trans ?_) <;> ring

end replace

/-! ### The limit -/

/-- One model with all hypotheses about the reference propagator. -/
structure Model (B κ V1 V2 s1 s2 : ℝ) where
  ι : Type u
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- weights of the sites -/
  m : ι → ℝ
  /-- couplings and masses of the critical reference model -/
  J : Matrix ι ι ℝ
  b : ι → ℝ
  lam : ℝ
  /-- `A = 2 - M²` -/
  A : ℝ
  e : ℝ
  hm : ∀ x, 0 < m x
  hJ : EntryNonneg J
  sJ : J.IsSymm
  hl : 0 < lam
  hl1 : lam ≤ 1
  A0 : 0 ≤ A
  A3 : A ≤ 3
  /-- the defect of the row sums, small on average -/
  ρ : ι → ℝ
  e0 : 0 ≤ e
  e1 : e ≤ 1
  up : ∀ x, ∑ z, m z * S2 (fun x => lam * m x) b J x z ≤ (1 + e) / 2
  row : ∀ x, |2 * ∑ z, m z * S2 (fun x => lam * m x) b J x z - 1| ≤ ρ x
  small : ∑ x, m x * ρ x ≤ e * ∑ x, m x
  three : ∀ x y, Propagator.cmp m (S2 (fun x => lam * m x) b J) (Propagator.cmp m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b J)) x y ≤ B
  gap : ∀ f : ι → ℝ, ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z|
    ≤ κ * (∑ x, m x * |f x - 2 * ∑ z, m z * (S2 (fun x => lam * m x) b J x z * f z)| + ∑ x, m x * (ρ x * |f x|))
  vol1 : V1 ≤ ∑ x, m x
  vol2 : ∑ x, m x ≤ V2
  s1' : s1 ≤ √lam * (tot m (S2 (fun x => lam * m x) b (J + Matrix.diagonal fun x => A * m x)) / (∑ x, m x) ^ 2)
  s2' : √lam * (tot m (S2 (fun x => lam * m x) b (J + Matrix.diagonal fun x => A * m x)) / (∑ x, m x) ^ 2) ≤ s2

attribute [instance] Model.fin Model.dec

namespace Model

variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

/-- The reference propagator. -/
noncomputable def G0 : D.ι → D.ι → ℝ := S2 (fun x => D.lam * D.m x) D.b D.J
/-- The coupling matrix of the model. -/
noncomputable def K : Matrix D.ι D.ι ℝ := D.J + Matrix.diagonal fun x => D.A * D.m x
/-- The propagator. -/
noncomputable def G : D.ι → D.ι → ℝ := S2 (fun x => D.lam * D.m x) D.b D.K
/-- The volume. -/
noncomputable def V : ℝ := ∑ x, D.m x
/-- `Y = λ^{1/4} V⁻¹ ∑ m χ`. -/
noncomputable def Y (χ : D.ι → ℝ) : ℝ := √(√D.lam) * ((∑ x, D.m x * χ x) / D.V)
/-- The expectation. -/
noncomputable def ev (p : (D.ι → ℝ) → ℝ) : ℝ := avg (fun x => D.lam * D.m x) D.b D.K p
/-- `s = ⟨Y²⟩`. -/
noncomputable def s : ℝ := D.ev fun χ => D.Y χ ^ 2
/-- `u = 3 ⟨Y²⟩² - ⟨Y⁴⟩`. -/
noncomputable def u : ℝ := 3 * D.s ^ 2 - D.ev fun χ => D.Y χ ^ 4

lemma hl' (x : D.ι) : 0 < D.lam * D.m x := mul_pos D.hl (D.hm x)

lemma ev_mul (c : ℝ) (p : (D.ι → ℝ) → ℝ) : D.ev (fun χ => c * p χ) = c * D.ev p := by
  unfold ev; rw [avg_eq, avg_eq, ← mul_div_assoc]; congr 1
  unfold wI; rw [← integral_const_mul]; congr 1; ext φ; ring

lemma r4 : √(√D.lam) ^ 2 = √D.lam := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma r2 : √D.lam ^ 2 = D.lam := Real.sq_sqrt D.hl.le

lemma s_eq : D.s = √D.lam * (tot D.m D.G / D.V ^ 2) := by
  have e : (fun χ => D.Y χ ^ 2) = fun χ => (√D.lam / D.V ^ 2) * (∑ x, D.m x * χ x) ^ 2 := by
    ext χ; unfold Y; rw [mul_pow, D.r4, div_pow]; ring
  rw [s, e, D.ev_mul, ev, mean2 D.hl', G]; ring

lemma u_eq : D.u = D.lam / D.V ^ 4 * W4 (fun x => D.lam * D.m x) D.b D.m D.K := by
  have e : (fun χ => D.Y χ ^ 4) = fun χ => (D.lam / D.V ^ 4) * (∑ x, D.m x * χ x) ^ 4 := by
    ext χ; unfold Y
    rw [mul_pow, show √(√D.lam) ^ 4 = (√(√D.lam) ^ 2) ^ 2 by ring, D.r4, D.r2, div_pow]; ring
  rw [u, e, D.ev_mul, mean4 D.hl', mean2 D.hl', D.s_eq, ev, G]
  have := D.r2
  rw [mul_pow, this, div_pow]; ring

lemma data (B0 : 0 ≤ B) : Data D.m D.G0 D.G D.ρ D.lam D.A D.e B :=
  propagator_data D.hm D.hJ D.sJ D.hl D.A0 D.A3 B0 (fun x => (D.up x).trans (by linarith [D.e1])) D.row D.small D.three

lemma nK : EntryNonneg D.K := by
  have h : EntryNonneg (Matrix.diagonal fun x => D.A * D.m x) := fun i j => by
    rw [Matrix.diagonal_apply]; split_ifs
    · exact mul_nonneg D.A0 (D.hm i).le
    · exact le_rfl
  exact fun i j => add_nonneg (D.hJ i j) (h i j)

lemma sK : D.K.IsSymm := D.sJ.add (Matrix.isSymm_diagonal _)

/-- `‖√λ G - s‖₁` and `‖√λ G - s‖₂²`. -/
noncomputable def l1 : ℝ := ∑ y, D.m y * ∑ x, D.m x * |√D.lam * D.G x y - D.s|
noncomputable def l2 : ℝ := ∑ y, D.m y * ∑ x, D.m x * (√D.lam * D.G x y - D.s) ^ 2

/-- The bound for `√λ ∑ m G(·, y)`. -/
noncomputable def cg (B V2 s2 : ℝ) : ℝ := 13 + 27 * B * (s2 * V2 ^ 2)

/-- Bound for `√λ` times the total defect, in terms of `r = √λ` and `q = λ ∑∑ m m G₀²`. -/
noncomputable def ed (B V2 s2 r q : ℝ) : ℝ :=
  3 * (r + 5 * cg B V2 s2) * (q + V2 * (12 * B * r ^ 2 + 27 * B * r * cg B V2 s2))
/-- Bound for `|M²|`. -/
noncomputable def ea (B V1 V2 s1 s2 r q e : ℝ) : ℝ :=
  (r * V2 + 2 * ed B V2 s2 r q + e * V2 * (r + 3 * cg B V2 s2)) / (s1 * V1 ^ 2)
noncomputable def e1' (B κ V1 V2 s1 s2 r q e : ℝ) : ℝ :=
  2 * (κ * (r * V2 + ed B V2 s2 r q + ea B V1 V2 s1 s2 r q e * (s2 * V2 ^ 2) + e * V2 * cg B V2 s2))
noncomputable def e2' (B κ V1 V2 s1 s2 r q e : ℝ) : ℝ :=
  2 * (27 * B * cg B V2 s2 + s2) * e1' B κ V1 V2 s1 s2 r q e + 3 * q + 270 * B * (r ^ 2 * V2)

variable (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1)
include B0 k0 hV1 hs1

lemma bounds : |2 - D.A| ≤ ea B V1 V2 s1 s2 (√D.lam) (D.lam * Qq D.m D.G0) D.e
    ∧ D.l1 ≤ e1' B κ V1 V2 s1 s2 (√D.lam) (D.lam * Qq D.m D.G0) D.e
    ∧ D.l2 ≤ e2' B κ V1 V2 s1 s2 (√D.lam) (D.lam * Qq D.m D.G0) D.e
    ∧ ∀ w, √D.lam * bar D.m D.G w ≤ cg B V2 s2 := by
  have P := D.data B0
  have vV1 : V1 ≤ D.V := D.vol1
  have vV2 : D.V ≤ V2 := D.vol2
  have V0 : 0 < D.V := hV1.trans_le vV1
  set r := √D.lam with hr
  have r0 : 0 < r := Real.sqrt_pos.2 D.hl
  have rr : r ^ 2 = D.lam := D.r2
  have r1 : r ≤ 1 := by have := D.hl1; nlinarith
  set S := tot D.m D.G with hS
  have S0 : 0 ≤ S := P.tot0
  set q := D.lam * Qq D.m D.G0 with hq
  have se : D.s = r * (S / D.V ^ 2) := D.s_eq
  have sl : s1 ≤ D.s := by rw [se]; exact D.s1'
  have sr : D.s ≤ s2 := by rw [se]; exact D.s2'
  have sn : 0 ≤ D.s := hs1.le.trans sl
  have rS : r * S = D.s * D.V ^ 2 := by rw [se]; field_simp
  have rS2 : r * S ≤ s2 * V2 ^ 2 := by rw [rS]; gcongr; exact (hs1.le.trans sl).trans sr
  have rS1 : s1 * V1 ^ 2 ≤ r * S := by rw [rS]; gcongr
  have s20 : 0 ≤ s2 := (hs1.le.trans sl).trans sr
  have V20 : 0 ≤ V2 := V0.le.trans vV2
  have gg : r * gam B S ≤ cg B V2 s2 := by
    unfold gam cg
    have := mul_le_mul_of_nonneg_left rS2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 27) B0)
    nlinarith
  have g0 : 0 ≤ gam B S := le_trans (by norm_num) P.gam0
  have cg0 : 0 ≤ cg B V2 s2 := (mul_nonneg r0.le g0).trans gg
  set d := def1 D.m D.G0 D.G D.A with hd
  have d0 : 0 ≤ d := P.def1_nonneg
  have Q0 : 0 ≤ Qq D.m D.G0 := sum_nonneg fun w _ => mul_nonneg (D.hm w).le (P.P2 w w)
  have q0 : 0 ≤ q := mul_nonneg D.hl.le Q0
  have rd : r * d ≤ ed B V2 s2 r q := by
    calc r * d ≤ r * (3 * D.lam * (1 + 5 * gam B S) * (Qq D.m D.G0 + D.V * (B * (12 + 27 * gam B S)))) :=
          mul_le_mul_of_nonneg_left P.def1_le r0.le
      _ = 3 * (r + 5 * (r * gam B S)) * (q + D.V * (12 * B * r ^ 2 + 27 * B * r * (r * gam B S))) := by
          rw [hq, ← rr]; ring
      _ ≤ _ := by unfold ed; gcongr
  have E0 : 0 ≤ ed B V2 s2 r q := (mul_nonneg r0.le d0).trans rd
  have M2 : |2 - D.A| ≤ ea B V1 V2 s1 s2 r q D.e := by
    have w := P.ward
    have w1 : |2 - D.A| * S ≤ D.V + (2 * d + D.e * D.V * (1 + 3 * gam B S)) := by
      have : |(2 - D.A) * S| ≤ |(2 - D.A) * S - D.V| + |D.V| := by simpa using abs_add_le ((2 - D.A) * S - D.V) D.V
      rw [abs_mul, abs_of_nonneg S0, abs_of_pos V0] at this
      have w' : |(2 - D.A) * S - D.V| ≤ 2 * d + D.e * D.V * (1 + 3 * gam B S) := w
      linarith
    unfold ea
    rw [le_div_iff₀ (by positivity)]
    calc |2 - D.A| * (s1 * V1 ^ 2) ≤ |2 - D.A| * (r * S) := mul_le_mul_of_nonneg_left rS1 (abs_nonneg _)
      _ = r * (|2 - D.A| * S) := by ring
      _ ≤ r * (D.V + (2 * d + D.e * D.V * (1 + 3 * gam B S))) := mul_le_mul_of_nonneg_left w1 r0.le
      _ = r * D.V + 2 * (r * d) + D.e * D.V * (r + 3 * (r * gam B S)) := by ring
      _ ≤ _ := by have := D.e0; gcongr
  have a0 : 0 ≤ ea B V1 V2 s1 s2 r q D.e := (abs_nonneg _).trans M2
  have L1 : D.l1 ≤ e1' B κ V1 V2 s1 s2 r q D.e := by
    have h := P.l1_close k0 V0 D.gap
    have e : D.l1 = r * ∑ y, D.m y * ∑ x, D.m x * |D.G x y - S / D.V ^ 2| := by
      unfold l1; simp only [mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [se, ← mul_sub, abs_mul, abs_of_pos r0]; ring
    rw [e]
    calc _ ≤ r * (2 * (κ * (D.V + d + |2 - D.A| * S + D.e * D.V * gam B S))) := mul_le_mul_of_nonneg_left h r0.le
      _ = 2 * (κ * (r * D.V + r * d + |2 - D.A| * (r * S) + D.e * D.V * (r * gam B S))) := by ring
      _ ≤ _ := by unfold e1'; have := D.e0; gcongr
  have l10 : 0 ≤ D.l1 := sum_nonneg fun y _ => mul_nonneg (D.hm y).le (sum_nonneg fun x _ => mul_nonneg (D.hm x).le (abs_nonneg _))
  refine ⟨M2, L1, ?_, fun w => (mul_le_mul_of_nonneg_left (P.bar_le w) r0.le).trans gg⟩
  have h := P.l2_close (σ := S / D.V ^ 2) (by positivity)
  have e : D.l2 = r ^ 2 * ∑ y, D.m y * ∑ x, D.m x * (D.G x y - S / D.V ^ 2) ^ 2 := by
    unfold l2; simp only [mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [se]; ring
  have e' : D.l1 = r * ∑ y, D.m y * ∑ x, D.m x * |D.G x y - S / D.V ^ 2| := by
    unfold l1; simp only [mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [se, ← mul_sub, abs_mul, abs_of_pos r0]; ring
  rw [e]
  calc _ ≤ r ^ 2 * (2 * (27 * B * gam B S + S / D.V ^ 2) * (∑ y, D.m y * ∑ x, D.m x * |D.G x y - S / D.V ^ 2|)
        + 3 * Qq D.m D.G0 + 270 * B * D.V) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * (27 * B * (r * gam B S) + D.s) * D.l1 + 3 * q + 270 * B * (r ^ 2 * D.V) := by rw [e', se, hq, ← rr]; ring
    _ ≤ _ := by unfold e2'; gcongr

/-- Error in the bounds on the cumulant. -/
noncomputable def eu (V1 M l1 l2 : ℝ) : ℝ := 24 * M ^ 3 * (l1 / V1) + 54 * (M ^ 4 * (l2 + 2 * M * l1) + 4 * M ^ 5 * l1)

lemma cumulant : D.u ≤ 6 * D.V * D.s ^ 4 + eu V1 (cg B V2 s2 / V1 + s2) D.l1 D.l2
    ∧ 6 * D.V * D.s ^ 4 - 54 * D.V ^ 2 * D.s ^ 6 - eu V1 (cg B V2 s2 / V1 + s2) D.l1 D.l2 ≤ D.u := by
  have P := D.data B0
  obtain ⟨-, -, -, bb⟩ := D.bounds B0 k0 hV1 hs1
  have vV1 : V1 ≤ D.V := D.vol1
  have V0 : 0 < D.V := hV1.trans_le vV1
  set r := √D.lam with hr
  have r0 : 0 < r := Real.sqrt_pos.2 D.hl
  have rr : r ^ 2 = D.lam := D.r2
  have se : D.s = r * (tot D.m D.G / D.V ^ 2) := D.s_eq
  have sl : s1 ≤ D.s := by rw [se]; exact D.s1'
  have sr : D.s ≤ s2 := by rw [se]; exact D.s2'
  have s0 : 0 ≤ D.s := hs1.le.trans sl
  set M := cg B V2 s2 / V1 + s2 with hM
  set a : D.ι → ℝ := fun w => r * bar D.m D.G w / D.V with ha
  have a0 : ∀ w, 0 ≤ a w := fun w => div_nonneg (mul_nonneg r0.le (P.bar0 w)) V0.le
  have m0 : ∀ x, 0 ≤ D.m x := fun x => (D.hm x).le
  obtain ⟨w0, -⟩ : ∃ w : D.ι, True := by
    by_contra h
    push Not at h
    have : D.V = 0 := sum_eq_zero fun x _ => (h x).elim
    linarith
  have cg0 : 0 ≤ cg B V2 s2 := (mul_nonneg r0.le (P.bar0 w0)).trans (bb w0)
  have aM : ∀ w, a w ≤ M := fun w => by
    have : a w ≤ cg B V2 s2 / V1 := div_le_div₀ cg0 (bb w) hV1 vV1
    linarith
  have sM : D.s ≤ M := by have : 0 ≤ cg B V2 s2 / V1 := by positivity
                          linarith
  have M0 : 0 ≤ M := s0.trans sM
  have la : ∑ w, D.m w * |a w - D.s| ≤ D.l1 / D.V := by
    unfold l1; rw [sum_div]
    refine sum_le_sum fun w _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (m0 w)
    rw [le_div_iff₀ V0, ← abs_of_pos V0, ← abs_mul]
    have : (a w - D.s) * D.V = ∑ x, D.m x * (r * D.G x w - D.s) := by
      simp only [ha, mul_sub, sum_sub_distrib, ← sum_mul]
      have e1 : ∑ x, D.m x * (r * D.G x w) = r * bar D.m D.G w := by
        unfold bar; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [e1, sub_mul, div_mul_cancel₀ _ V0.ne']; unfold V; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [abs_mul, abs_of_nonneg (m0 x)]
  have l10 : 0 ≤ D.l1 := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (abs_nonneg _))
  have l20 : 0 ≤ D.l2 := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (sq_nonneg _))
  have la1 : D.l1 / D.V ≤ D.l1 / V1 := div_le_div_of_nonneg_left l10 hV1 vV1
  have qc := quart_close m0 s0 sM a0 aM
  have qc' := qc.trans (mul_le_mul_of_nonneg_left (la.trans la1) (by positivity))
  have bc := bubble_close m0 s0 sM a0 aM (fun w z => r * D.G w z)
  have sy : ∀ F : ℝ → ℝ, ∑ w, D.m w * ∑ z, D.m z * F (r * D.G w z) = ∑ w, D.m w * ∑ z, D.m z * F (r * D.G z w) := fun F =>
    sum_congr rfl fun w _ => by simp only [P.s w]
  rw [sy fun t => (t - D.s) ^ 2, sy fun t => |t - D.s|] at bc
  change _ ≤ D.V ^ 2 * D.s ^ 6 + M ^ 4 * (D.l2 + 2 * M * D.l1) + 4 * M ^ 5 * (D.V * _) at bc
  have la2 : D.V * ∑ w, D.m w * |a w - D.s| ≤ D.l1 := by
    have := mul_le_mul_of_nonneg_left la V0.le
    rwa [mul_div_cancel₀ _ V0.ne'] at this
  have bc' := bc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left la2 (by positivity)))
  have c0 : 0 ≤ D.lam / D.V ^ 4 := div_nonneg D.hl.le (by positivity)
  have up := mul_le_mul_of_nonneg_left (cumulant_upper (b := D.b) D.hm D.nK D.sK D.hl) c0
  have lo := mul_le_mul_of_nonneg_left (cumulant_lower (b := D.b) D.hm D.nK D.sK D.hl) c0
  rw [← D.u_eq] at up lo
  change D.u ≤ D.lam / D.V ^ 4 * (6 * D.lam * ∑ w, D.m w * bar D.m D.G w ^ 4) at up
  change D.lam / D.V ^ 4 * (6 * D.lam * ∑ w, D.m w * bar D.m D.G w ^ 4 - 54 * D.lam ^ 2
    * ∑ w, D.m w * ∑ z, D.m z * (D.G w z ^ 2 * (bar D.m D.G w ^ 2 * bar D.m D.G z ^ 2))) ≤ D.u at lo
  have t1 : D.lam / D.V ^ 4 * (6 * D.lam * ∑ w, D.m w * bar D.m D.G w ^ 4) = 6 * ∑ w, D.m w * a w ^ 4 := by
    simp only [ha, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← rr, div_pow, mul_pow]; ring
  have t2 : D.lam / D.V ^ 4 * (54 * D.lam ^ 2 * ∑ w, D.m w * ∑ z, D.m z * (D.G w z ^ 2 * (bar D.m D.G w ^ 2 * bar D.m D.G z ^ 2)))
      = 54 * ∑ w, D.m w * ∑ z, D.m z * ((r * D.G w z) ^ 2 * (a w ^ 2 * a z ^ 2)) := by
    simp only [ha, mul_sum]
    refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
    rw [← rr, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
    have := V0.ne'
    field_simp
  rw [mul_sub, t2, t1] at lo
  rw [t1] at up
  obtain ⟨q1, q2⟩ := abs_le.1 qc'
  change -_ ≤ _ - D.V * _ at q1
  change _ - D.V * _ ≤ _ at q2
  have x0 : 0 ≤ 54 * (M ^ 4 * (D.l2 + 2 * M * D.l1) + 4 * M ^ 5 * D.l1) := by positivity
  unfold eu
  constructor <;> nlinarith

end Model

/-- **Steps (1) and (2) of Theorem 6.**  A sequence of models with constants that do not depend on `n`, with `λ → 0`,
`λ ∑∑ m m G₀² → 0` and `e → 0`.  Then `M² → 0`, `√λ G - s → 0` in `L²`, and the fourth cumulant of `Y` satisfies the two bounds up to
errors `ε n → 0`. -/
theorem steps_one_two {B κ V1 V2 s1 s2 : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1)
    (D : ℕ → Model.{u} B κ V1 V2 s1 s2) (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0)) (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) :
    Tendsto (fun n => 2 - (D n).A) atTop (𝓝 0) ∧ Tendsto (fun n => (D n).l2) atTop (𝓝 0) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, (D n).u ≤ 6 * (D n).V * (D n).s ^ 4 + ε n
      ∧ 6 * (D n).V * (D n).s ^ 4 - 54 * (D n).V ^ 2 * (D n).s ^ 6 - ε n ≤ (D n).u := by
  have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have hp := hr.prodMk_nhds (h2.prodMk_nhds h3)
  have lim : ∀ F : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) → F 0 0 0 = 0 →
      Tendsto (fun n => F (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e) atTop (𝓝 0) := fun F hF h0 => by
    have := (hF.tendsto (0, 0, 0)).comp hp
    simpa [h0, Function.comp_def] using this
  have ta := lim (fun r q e => Model.ea B V1 V2 s1 s2 r q e) (by unfold Model.ea Model.ed; fun_prop) (by simp [Model.ea, Model.ed])
  have t1 := lim (fun r q e => Model.e1' B κ V1 V2 s1 s2 r q e) (by unfold Model.e1' Model.ea Model.ed; fun_prop)
    (by simp [Model.e1', Model.ea, Model.ed])
  have t2 := lim (fun r q e => Model.e2' B κ V1 V2 s1 s2 r q e) (by unfold Model.e2' Model.e1' Model.ea Model.ed; fun_prop)
    (by simp [Model.e2', Model.e1', Model.ea, Model.ed])
  have bd := fun n => (D n).bounds B0 k0 hV1 hs1
  have n1 : ∀ n, 0 ≤ (D n).l1 := fun n =>
    sum_nonneg fun y _ => mul_nonneg ((D n).hm y).le (sum_nonneg fun x _ => mul_nonneg ((D n).hm x).le (abs_nonneg _))
  have n2 : ∀ n, 0 ≤ (D n).l2 := fun n =>
    sum_nonneg fun y _ => mul_nonneg ((D n).hm y).le (sum_nonneg fun x _ => mul_nonneg ((D n).hm x).le (sq_nonneg _))
  have L1 : Tendsto (fun n => (D n).l1) atTop (𝓝 0) := squeeze_zero n1 (fun n => (bd n).2.1) t1
  have L2 : Tendsto (fun n => (D n).l2) atTop (𝓝 0) := squeeze_zero n2 (fun n => (bd n).2.2.1) t2
  refine ⟨squeeze_zero_norm (fun n => (bd n).1) ta, L2,
    fun n => Model.eu V1 (Model.cg B V2 s2 / V1 + s2) (D n).l1 (D n).l2, ?_, fun n => (D n).cumulant B0 k0 hV1 hs1⟩
  have c : Continuous fun p : ℝ × ℝ => Model.eu V1 (Model.cg B V2 s2 / V1 + s2) p.1 p.2 := by unfold Model.eu; fun_prop
  have := (c.tendsto (0, 0)).comp (L1.prodMk_nhds L2)
  simpa [Function.comp_def, Model.eu] using this

end DSTriviality.PhiFour
