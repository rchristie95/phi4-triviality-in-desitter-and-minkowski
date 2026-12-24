module

public import DSTriviality.SixPoint
public import DSTriviality.DomGauss

/-!
# Lowered masses on a finite lattice

`A = G₀ v` with `v ≥ 0` diagonal.  If `F > 0` satisfies `∑_x F_x G₀(x,y) v_y ≤ θ F_y` with `θ < 1`, then for weights `0 ≤ w ≤ C F` the variance and the fourth cumulant of
`∑ w φ` in the model with the coupling `J + v` are bounded by those of `∑ F φ` in the model with the coupling `J`.  The comparison lemma is that of `Correlation.lean`; its hypothesis
`U₆ ≥ 0` is proved in `SixPoint.lean`.

* `bf_fin`: the bounds.
* `cum_split`: Lebowitz' inequality for a sum `F = F₁ + F₂`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Spin (Law G G4 ev)
open PhiFour (Gmat)
open GS (nphi nphi_law ev_avg)

section fin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l mu : ℝ}

/-- The bilinear form of the two-point function. -/
noncomputable def qd (M : ι → ι → ℝ) (f g : ι → ℝ) : ℝ := ∑ x, ∑ y, f x * g y * M x y

/-- The quartic form. -/
noncomputable def q4 (W : ι → ι → ι → ι → ℝ) (f g h k : ι → ℝ) : ℝ := ∑ x, ∑ y, ∑ z, ∑ t, f x * g y * (h z * k t) * W x y z t

omit [DecidableEq ι] in
lemma qd_mono {M : ι → ι → ℝ} (M0 : ∀ x y, 0 ≤ M x y) {f f' g g' : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (hf : ∀ x, f x ≤ f' x) (hg : ∀ x, g x ≤ g' x) : qd M f g ≤ qd M f' g' :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (mul_le_mul (hf x) (hg y) (g0 y) ((f0 x).trans (hf x))) (M0 x y)

omit [DecidableEq ι] in
lemma q4_mono {W : ι → ι → ι → ι → ℝ} (W0 : ∀ x y z t, 0 ≤ W x y z t) {f f' : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (hf : ∀ x, f x ≤ f' x) : q4 W f f f f ≤ q4 W f' f' f' f' := by
  have f1 := fun x => (f0 x).trans (hf x)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (W0 x y z t)
  exact mul_le_mul (mul_le_mul (hf x) (hf y) (f0 y) (f1 x)) (mul_le_mul (hf z) (hf t) (f0 t) (f1 z)) (mul_nonneg (f0 z) (f0 t)) (mul_nonneg (f1 x) (f1 y))

lemma G_S2 (hl : 0 < l) (A : Matrix ι ι ℝ) (x y : ι) : G (nphi l mu) A x y = PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) A x y := ev_avg hl A _

lemma U4_P (hl : 0 < l) (A : Matrix ι ι ℝ) (x y z t : ι) : U4 (nphi l mu) A x y z t = -PhiFour.U4 (fun _ => 4 * l) (fun _ => mu) A x y z t := by
  unfold U4 PhiFour.U4 PhiFour.S4
  rw [G_S2 hl, G_S2 hl, G_S2 hl, G_S2 hl, G_S2 hl, G_S2 hl, G4, ev_avg hl]
  have : (fun φ : ι → ℝ => φ x * φ y * (φ z * φ t)) = fun φ => φ x * φ y * φ z * φ t := by ext φ; ring
  rw [this]; ring

lemma U4_nonneg (hl : 0 < l) {A : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ A x y) (x y z t : ι) : 0 ≤ U4 (nphi l mu) A x y z t := by
  rw [U4_P hl]; exact neg_nonneg.2 (PhiFour.lebowitz (fun _ => by positivity) h0 x y z t)

/-- `F ≤ F (1 - A)⁻¹ ≤ F / (1 - θ)`. -/
lemma super {A : Matrix ι ι ℝ} (A0 : EntryNonneg A) {F : ι → ℝ} (F0 : ∀ x, 0 < F x) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) (h : ∀ y, ∑ x, F x * A x y ≤ θ * F y) :
    (Summable fun n : ℕ => A ^ n) ∧ EntryNonneg (1 - A)⁻¹ ∧ ∀ {g : ι → ℝ} {C : ℝ}, 0 ≤ C → (∀ x, g x ≤ C * F x) → ∀ y, Matrix.vecMul g (1 - A)⁻¹ y ≤ C / (1 - θ) * F y := by
  have pw : ∀ n y, ∑ x, F x * (A ^ n) x y ≤ θ ^ n * F y := fun n => by
    induction n with
    | zero => intro y; simp [Matrix.one_apply]
    | succ n ih =>
      intro y
      have e : ∑ x, F x * (A ^ (n + 1)) x y = ∑ z, (∑ x, F x * (A ^ n) x z) * A z y := by
        simp only [pow_succ, Matrix.mul_apply, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [e]
      calc _ ≤ ∑ z, θ ^ n * F z * A z y := sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ih z) (A0 z y)
        _ = θ ^ n * ∑ z, F z * A z y := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ θ ^ n * (θ * F y) := mul_le_mul_of_nonneg_left (h y) (pow_nonneg θ0 n)
        _ = _ := by ring
  have S : Summable fun n : ℕ => A ^ n := by
    refine Pi.summable.2 fun x => Pi.summable.2 fun y => ?_
    refine Summable.of_nonneg_of_le (fun n => A0.pow n x y) (fun n => ?_) ((summable_geometric_of_lt_one θ0 θ1).mul_right (F y / F x))
    have : F x * (A ^ n) x y ≤ θ ^ n * F y := (single_le_sum (f := fun x => F x * (A ^ n) x y) (fun x _ => mul_nonneg (F0 x).le (A0.pow n x y)) (mem_univ x)).trans (pw n y)
    rw [← mul_div_assoc, le_div_iff₀ (F0 x)]; linarith
  have R : EntryNonneg (1 - A)⁻¹ := by
    have := DSTriviality.res_nonneg A0 S (s := 1) (by simp)
    simpa [DSTriviality.res] using this
  have U : IsUnit (1 - A).det := by
    have := DSTriviality.res_isUnit A0 S (s := 1) (by simp)
    simpa using this
  refine ⟨S, R, fun {g C} C0 hg y => ?_⟩
  have c1 : 0 < 1 - θ := by linarith
  have FB : (1 - θ) * Matrix.vecMul F (1 - A)⁻¹ y ≤ F y := by
    have e : F y = ∑ z, (Matrix.vecMul F (1 - A)) z * (1 - A)⁻¹ z y := by
      change _ = Matrix.vecMul (Matrix.vecMul F (1 - A)) (1 - A)⁻¹ y
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ U, Matrix.vecMul_one]
    rw [e]
    change (1 - θ) * ∑ z, F z * (1 - A)⁻¹ z y ≤ _
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (R z y)
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply]
    have := h z
    change _ ≤ F z - ∑ x, F x * A x z
    linarith
  have gB : Matrix.vecMul g (1 - A)⁻¹ y ≤ C * Matrix.vecMul F (1 - A)⁻¹ y := by
    change ∑ z, g z * (1 - A)⁻¹ z y ≤ C * ∑ z, F z * (1 - A)⁻¹ z y
    rw [mul_sum]
    exact sum_le_sum fun z _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hg z) (R z y)
  exact gB.trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀' c1).2 FB) C0).trans_eq (by ring))

omit [DecidableEq ι] in
lemma qd_symm {M : ι → ι → ℝ} (s : ∀ x y, M x y = M y x) (f g : ι → ℝ) : qd M f g = qd M g f := by
  unfold qd; rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [s y x]; ring

omit [DecidableEq ι] in
lemma q4_wick (M : ι → ι → ℝ) (f g h k : ι → ℝ) : q4 (fun x y z t => M x z * M y t + M x t * M y z) f g h k = qd M f h * qd M g k + qd M f k * qd M g h := by
  have e1 : ∑ x, ∑ y, ∑ z, ∑ t, f x * g y * (h z * k t) * (M x z * M y t) = qd M f h * qd M g k := by
    unfold qd
    simp only [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun t _ => by ring
  have e2 : ∑ x, ∑ y, ∑ z, ∑ t, f x * g y * (h z * k t) * (M x t * M y z) = qd M f k * qd M g h := by
    unfold qd
    simp only [sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun z _ => by ring
  rw [← e1, ← e2]
  unfold q4
  simp only [mul_add, sum_add_distrib]

/-- **Lebowitz' inequality for a sum of two weights.** -/
theorem cum_split (hl : 0 < l) {A : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ A x y) {F F₁ F₂ : ι → ℝ} (f1 : ∀ x, 0 ≤ F₁ x) (f2 : ∀ x, 0 ≤ F₂ x) (e : ∀ x, F x = F₁ x + F₂ x) :
    q4 (U4 (nphi l mu) A) F F F F ≤ q4 (U4 (nphi l mu) A) F₁ F₁ F₁ F₁ + 8 * (qd (G (nphi l mu) A) F₂ F * qd (G (nphi l mu) A) F F) := by
  have L := nphi_law (mu := mu) hl
  set M : ι → ι → ℝ := G (nphi l mu) A with hM
  set U := U4 (nphi l mu) A with hU
  have f0 : ∀ x, 0 ≤ F x := fun x => by rw [e]; exact add_nonneg (f1 x) (f2 x)
  have le : ∀ x, F₁ x ≤ F x := fun x => by rw [e]; linarith [f2 x]
  have Us : ∀ x y z t, U x y z t ≤ M x z * M y t + M x t * M y z := fun x y z t => by
    have g := PhiFour.griffiths_two (lam := fun _ : ι => 4 * l) (b := fun _ => mu) (fun _ => by positivity) h0 x y z t
    rw [hU, U4_P hl, hM]
    unfold PhiFour.U4
    simp only [G_S2 hl]
    linarith
  have up : ∀ {f g h k : ι → ℝ}, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) → (∀ x, 0 ≤ k x) → q4 U f g h k ≤ qd M f h * qd M g k + qd M f k * qd M g h := fun {f g h k} hf hg hh hk => by
    rw [← q4_wick]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (Us x y z t) (mul_nonneg (mul_nonneg (hf x) (hg y)) (mul_nonneg (hh z) (hk t)))
  have s : qd M F F₂ = qd M F₂ F := qd_symm (Spin.G_symm _ _) _ _
  have tel : q4 U F F F F ≤ q4 U F₁ F₁ F₁ F₁ + (q4 U F₂ F F F + q4 U F F₂ F F + q4 U F F F₂ F + q4 U F F F F₂) := by
    unfold q4
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun t _ => ?_
    simp only [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (U4_nonneg hl h0 x y z t)
    have a1 : F x * F y * (F z * F t) = F₁ x * F₁ y * (F₁ z * F₁ t) + (F₂ x * F y * (F z * F t) + F₁ x * F₂ y * (F z * F t) + F₁ x * F₁ y * (F₂ z * F t) + F₁ x * F₁ y * (F₁ z * F₂ t)) := by
      rw [e x, e y, e z, e t]; ring
    rw [a1]
    have b1 : F₁ x * F₂ y * (F z * F t) ≤ F x * F₂ y * (F z * F t) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le x) (f2 y)) (mul_nonneg (f0 z) (f0 t))
    have b2 : F₁ x * F₁ y * (F₂ z * F t) ≤ F x * F y * (F₂ z * F t) := mul_le_mul_of_nonneg_right (mul_le_mul (le x) (le y) (f1 y) (f0 x)) (mul_nonneg (f2 z) (f0 t))
    have b3 : F₁ x * F₁ y * (F₁ z * F₂ t) ≤ F x * F y * (F z * F₂ t) := mul_le_mul (mul_le_mul (le x) (le y) (f1 y) (f0 x)) (mul_le_mul_of_nonneg_right (le z) (f2 t)) (mul_nonneg (f1 z) (f2 t)) (mul_nonneg (f0 x) (f0 y))
    linarith
  have t1 := up f2 f0 f0 f0
  have t2 := up f0 f2 f0 f0
  have t3 := up f0 f0 f2 f0
  have t4 := up f0 f0 f0 f2
  rw [s] at t3 t4
  linarith

/-- **The bounds with a lowered mass.** -/
theorem bf_fin (hl : 0 < l) {A : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ A x y) (sA : ∀ x y, A x y = A y x) {v F : ι → ℝ} (v0 : ∀ x, 0 ≤ v x) (F0 : ∀ x, 0 < F x) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (h : ∀ y, ∑ x, F x * (G (nphi l mu) A x y * v y) ≤ θ * F y) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) {C : ℝ} (C0 : 0 ≤ C) (hw : ∀ x, w x ≤ C * F x) :
    qd (G (nphi l mu) (A + Matrix.diagonal v)) w w ≤ C ^ 2 / (1 - θ) * qd (G (nphi l mu) A) F F ∧
    q4 (U4 (nphi l mu) (A + Matrix.diagonal v)) w w w w ≤ (C / (1 - θ)) ^ 4 * q4 (U4 (nphi l mu) A) F F F F := by
  have L := nphi_law (mu := mu) hl
  have c1 : 0 < 1 - θ := by linarith
  set lam : ι → ℝ := fun _ => 4 * l with hlam
  set b : ι → ℝ := fun _ => mu with hb
  have lp : ∀ i, 0 < lam i := fun _ => by simp only [hlam]; positivity
  set V := Matrix.diagonal v with hV
  have V0 : EntryNonneg V := fun x y => by
    rw [hV, Matrix.diagonal_apply]; split_ifs <;> [exact v0 x; exact le_rfl]
  have Ge : ∀ x y, Gmat lam b A x y = G (nphi l mu) A x y := fun x y => (G_S2 hl A x y).symm
  have G0 : ∀ x y, 0 ≤ G (nphi l mu) A x y := Spin.G_nonneg L h0
  have AV : ∀ x y, (Gmat lam b A * V) x y = G (nphi l mu) A x y * v y := fun x y => by rw [hV, Matrix.mul_diagonal, Ge]
  have K0 : EntryNonneg (Gmat lam b A * V) := fun x y => by rw [AV]; exact mul_nonneg (G0 x y) (v0 y)
  obtain ⟨S, R, up⟩ := super K0 F0 θ0 θ1 fun y => by simp only [AV]; exact h y
  have sV : V.IsSymm := Matrix.isSymm_diagonal _
  set B := (1 - Gmat lam b A * V)⁻¹ with hB
  set g := Matrix.vecMul w B with hg
  have g0 : ∀ x, 0 ≤ g x := fun x => sum_nonneg fun z _ => mul_nonneg (w0 z) (R z x)
  have gF : ∀ x, g x ≤ C / (1 - θ) * F x := up C0 hw
  constructor
  · have c := (PhiFour.comparison (b := b) lp h0 V0 sV S).1
    have e : qd (G (nphi l mu) (A + V)) w w ≤ qd (G (nphi l mu) A) g w := by
      have a1 : qd (G (nphi l mu) (A + V)) w w ≤ ∑ x, ∑ y, w x * w y * (B * Gmat lam b A) x y := sum_le_sum fun x _ => sum_le_sum fun y _ => by
        rw [G_S2 hl]; exact mul_le_mul_of_nonneg_left (c x y) (mul_nonneg (w0 x) (w0 y))
      refine a1.trans_eq ?_
      unfold qd
      have : ∀ x y, g x * w y * G (nphi l mu) A x y = ∑ z, w z * B z x * w y * G (nphi l mu) A x y := fun x y => by
        rw [hg]; change (∑ z, w z * B z x) * w y * _ = _; rw [sum_mul, sum_mul]
      simp only [this, Matrix.mul_apply, mul_sum, Ge]
      calc _ = ∑ x, ∑ z, ∑ y, w x * w y * (B x z * G (nphi l mu) A z y) := sum_congr rfl fun _ _ => sum_comm
        _ = ∑ z, ∑ x, ∑ y, w x * w y * (B x z * G (nphi l mu) A z y) := sum_comm
        _ = ∑ z, ∑ y, ∑ x, w x * w y * (B x z * G (nphi l mu) A z y) := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    refine e.trans ((qd_mono G0 g0 w0 gF hw).trans_eq ?_)
    unfold qd
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by field_simp
  · have hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a c d e u u', 0 ≤ PhiFour.U6 lam b (A + s • V) a c d e u u' := fun s hs a c d e u u' =>
      Six.U6_nonneg hl (fun x y => by rw [Matrix.add_apply, Matrix.smul_apply]; exact add_nonneg (h0 x y) (mul_nonneg hs.1 (V0 x y)))
        (fun x y => by rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, sA x y, sV.apply x y]) a c d e u u'
    have key := PhiFour.cumulant_bound (b := b) lp h0 V0 sV S hK w w0
    have e1 : ∀ {A' : Matrix ι ι ℝ}, (∀ x y, 0 ≤ A' x y) → ∀ x y z t, |PhiFour.U4 lam b A' x y z t| = U4 (nphi l mu) A' x y z t := fun {A'} h' x y z t => by
      rw [U4_P hl, abs_of_nonpos (PhiFour.lebowitz lp h' x y z t)]
    have AV0 : ∀ x y, 0 ≤ (A + V) x y := fun x y => add_nonneg (h0 x y) (V0 x y)
    simp only [e1 AV0, e1 h0] at key
    have i1 : q4 (U4 (nphi l mu) (A + V)) w w w w ≤ q4 (U4 (nphi l mu) A) g g g g := by
      unfold q4
      simp only [← mul_assoc]
      exact key
    refine i1.trans ((q4_mono (U4_nonneg hl h0) g0 gF).trans_eq ?_)
    unfold q4
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun t _ => by ring

end fin

end DSTriviality.Dom
