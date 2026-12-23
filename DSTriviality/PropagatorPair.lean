import DSTriviality.PropagatorIter

/-!
# Two propagators with the same critical reference

`G₁` and `G` belong to the offsets `A₁ ≤ A`, `v = A - A₁`.  The error of `G = G₁ + v G₁ G` is bounded, summed over both points
(`dtot_le`) and on the diagonal (`dtr_le`).  Used for the second half of step (3) of Theorem 6.
-/

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Propagator

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {G0 G1 G : ι → ι → ℝ} {ρ : ι → ℝ} {lam A1 A e B v : ℝ}

/-- The defect of `G = G₁ + v G₁ G`. -/
def dfk (m : ι → ℝ) (G1 G : ι → ι → ℝ) (v : ℝ) (x y : ι) : ℝ := G1 x y + v * cmp m G1 G x y - G x y
/-- Its sum over both points. -/
def dtot (m : ι → ℝ) (G1 G : ι → ι → ℝ) (v : ℝ) : ℝ := ∑ y, m y * ∑ x, m x * dfk m G1 G v x y
/-- Its sum over the diagonal. -/
def dtr (m : ι → ℝ) (G1 G : ι → ι → ℝ) (v : ℝ) : ℝ := ∑ x, m x * dfk m G1 G v x x
/-- `∑ m (G₀²(w,w))²`. -/
def Q2 (m : ι → ℝ) (G0 : ι → ι → ℝ) : ℝ := ∑ w, m w * cmp m G0 G0 w w ^ 2

/-- Bound for the part of `(G₁ G)(w,w)` that is not `G₀²(w,w)`. -/
def Mb (B g1 g : ℝ) : ℝ := B * (51 + 117 * g1 + 27 * (g * g1))
/-- Bound for `(G₁ G G₁)(w,w)`. -/
def Tb (B g1 g : ℝ) : ℝ := B * (52 + 117 * g1 + 27 * g1 ^ 2) + B * (39 + 90 * g1 + 27 * (g * g1)) * g1

variable (P1 : Data m G0 G1 ρ lam A1 e B) (P : Data m G0 G ρ lam A e B)
include P1 P

lemma cmp_comm' (w : ι) : cmp m G1 G w w = cmp m G G1 w w :=
  sum_congr rfl fun z _ => by rw [P1.s w z, P.s z w]; ring

/-- A kernel `F ≥ 0` in front of which `G` is replaced by its bound. -/
lemma G_mul {F : ι → ℝ} (F0 : ∀ z, 0 ≤ F z) (x : ι) : ∑ z, m z * (G x z * F z)
    ≤ ∑ z, m z * (G0 x z * F z) + 3 * ∑ z, m z * (cmp m G0 G0 x z * F z) + 9 * ∑ z, m z * (cmp m G0 (cmp m G0 G0) x z * F z)
      + 27 * (B * gam B (tot m G)) * ∑ z, m z * F z := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have h1 := P.G_le x z
  have h2 := mul_le_mul_of_nonneg_left (P.bar_le z) P.B0
  have h3 : G x z ≤ G0 x z + 3 * cmp m G0 G0 x z + 9 * cmp m G0 (cmp m G0 G0) x z + 27 * (B * gam B (tot m G)) := by linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (F0 z)) (P.m0 z)
  linarith

lemma three_mul {F : ι → ℝ} (F0 : ∀ z, 0 ≤ F z) (x : ι) :
    ∑ z, m z * (cmp m G0 (cmp m G0 G0) x z * F z) ≤ B * ∑ z, m z * F z := by
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (P.three x z) (F0 z)) (P.m0 z)
  linarith

/-- `G G₁` against `G₀ G₁`. -/
lemma cross0 (z w : ι) : cmp m G G1 z w ≤ cmp m G0 G1 z w
    + B * (39 + 90 * gam B (tot m G1) + 27 * (gam B (tot m G) * gam B (tot m G1))) := by
  have h := G_mul P1 P (F := fun y => G1 y w) (fun y => P1.p y w) z
  have t := P1.tri z w
  rw [cmp_assoc] at t
  have b := P1.bar_le w
  have h3 := three_mul P1 P (F := fun y => G1 y w) (fun y => P1.p y w) z
  have g0 := P.gam0; have B0 := P.B0
  change ∑ y, m y * G1 y w ≤ _ at b
  have b1 := mul_le_mul_of_nonneg_left b B0
  have b2 := mul_le_mul_of_nonneg_left b (mul_nonneg B0 (by linarith : 0 ≤ gam B (tot m G)))
  change cmp m G G1 z w ≤ cmp m G0 G1 z w + 3 * cmp m (cmp m G0 G0) G1 z w + _ + _ at h
  linarith

/-- `(G₁ G)(w,w)`. -/
lemma cross (w : ι) : cmp m G1 G w w ≤ cmp m G0 G0 w w + Mb B (gam B (tot m G1)) (gam B (tot m G)) := by
  rw [cmp_comm' P1 P]
  have h := cross0 P1 P w w
  have d := P1.diag_le w
  unfold Mb; linarith

/-- `(G₁ G G₁)(w,w)`. -/
lemma three' (w : ι) : cmp m (cmp m G1 G) G1 w w ≤ Tb B (gam B (tot m G1)) (gam B (tot m G)) := by
  rw [← cmp_assoc]
  set g1 := gam B (tot m G1) with hg1
  set g := gam B (tot m G)
  have g10 : 13 ≤ g1 := P1.gam0
  have g0 : 13 ≤ g := P.gam0
  have B0 := P.B0
  set c := B * (39 + 90 * g1 + 27 * (g * g1)) with hc
  have gg : 0 ≤ g * g1 := mul_nonneg (by linarith) (by linarith)
  have c0 : 0 ≤ c := mul_nonneg B0 (by linarith)
  set F : ι → ℝ := fun z => cmp m G0 G1 z w with hF
  have F0 : ∀ z, 0 ≤ F z := fun z => P1.pos P1.p z w
  have b : ∑ z, m z * G1 w z ≤ g1 := by rw [P1.bar_symm]; exact P1.bar_le w
  have sF : ∑ z, m z * F z ≤ g1 := by
    rw [hF, P1.sum_cmp w]
    refine le_trans (sum_le_sum fun z _ => ?_) (P1.bar_le w)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (P1.R1 z) (P1.p z w)) (P1.m0 z)
    linarith
  have s1 : cmp m G1 (cmp m G G1) w w ≤ ∑ z, m z * (G1 w z * F z) + c * g1 := by
    calc _ ≤ ∑ z, m z * (G1 w z * (F z + c)) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cross0 P1 P z w) (P1.p w z)) (P1.m0 z)
      _ = ∑ z, m z * (G1 w z * F z) + c * ∑ z, m z * G1 w z := by
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left b c0; linarith
  have h := G_mul P1 P1 F0 w
  have t := P1.tri
  have t0 : 0 ≤ B * (13 + 27 * g1) := mul_nonneg B0 (by linarith)
  have h1 : ∑ z, m z * (G0 w z * F z) ≤ B * (13 + 27 * g1) := t w w
  have h2 : ∑ z, m z * (cmp m G0 G0 w z * F z) ≤ B * (13 + 27 * g1) := by
    change cmp m (cmp m G0 G0) (cmp m G0 G1) w w ≤ _
    rw [← cmp_assoc]
    exact P1.sup t0 (fun x => t x w) w
  have h3 := three_mul P1 P1 F0 w
  have b1 := mul_le_mul_of_nonneg_left sF B0
  have b2 := mul_le_mul_of_nonneg_left sF (mul_nonneg B0 (by linarith : 0 ≤ g1))
  unfold Tb
  rw [← hc]
  nlinarith

variable (v0 : 0 ≤ v) (hd : ∀ x y, dfk m G1 G v x y
  ≤ lam * ∑ w, m w * (G1 x w * (v * cmp m G1 G w w) * (G1 w y + v * cmp m G1 G w y + 2 * G w y)))
include v0 hd

/-- **The total defect.** -/
theorem dtot_le : dtot m G1 G v ≤ lam * v * (Qq m G0 + (∑ x, m x) * Mb B (gam B (tot m G1)) (gam B (tot m G)))
    * (gam B (tot m G1) * (gam B (tot m G1) + v * (gam B (tot m G1) * gam B (tot m G)) + 2 * gam B (tot m G))) := by
  set g1 := gam B (tot m G1) with hg1
  set g := gam B (tot m G) with hg
  have g10 : 0 ≤ g1 := by have : 13 ≤ g1 := P1.gam0; linarith
  have g0 : 0 ≤ g := by have : 13 ≤ g := P.gam0; linarith
  have b1 : ∀ w, bar m G1 w ≤ g1 := P1.bar_le
  have b : ∀ w, bar m G w ≤ g := P.bar_le
  have q0 : ∀ w, 0 ≤ cmp m G1 G w w := fun w => sum_nonneg fun z _ => mul_nonneg (P1.m0 z) (mul_nonneg (P1.p w z) (P.p z w))
  have row : ∀ w, ∑ y, m y * (G1 w y + v * cmp m G1 G w y + 2 * G w y) ≤ g1 + v * (g1 * g) + 2 * g := fun w => by
    have e1 : ∑ y, m y * cmp m G1 G w y ≤ g1 * g := by
      calc _ = ∑ z, m z * (G1 w z * ∑ y, m y * G z y) := by
            simp only [cmp, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ z, m z * (G1 w z * g) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by rw [P.bar_symm]; exact b z) (P1.p w z)) (P1.m0 z)
        _ = (∑ z, m z * G1 w z) * g := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [P1.bar_symm]; exact b1 w) g0
    calc _ = ∑ y, m y * G1 w y + v * ∑ y, m y * cmp m G1 G w y + 2 * ∑ y, m y * G w y := by
          rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          rw [P1.bar_symm, P.bar_symm]
          have := mul_le_mul_of_nonneg_left e1 v0
          linarith [b1 w, b w]
  set R := g1 + v * (g1 * g) + 2 * g with hR
  have R0 : 0 ≤ R := by positivity
  calc dtot m G1 G v ≤ ∑ y, m y * ∑ x, m x * (lam * ∑ w, m w * (G1 x w * (v * cmp m G1 G w w) * (G1 w y + v * cmp m G1 G w y + 2 * G w y))) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hd x y) (P1.m0 x)) (P1.m0 y)
    _ = lam * v * ∑ w, m w * cmp m G1 G w w * (bar m G1 w * ∑ y, m y * (G1 w y + v * cmp m G1 G w y + 2 * G w y)) := by
        have e : ∀ y, ∑ x, m x * (lam * ∑ w, m w * (G1 x w * (v * cmp m G1 G w w) * (G1 w y + v * cmp m G1 G w y + 2 * G w y)))
            = ∑ w, lam * v * (m w * cmp m G1 G w w) * bar m G1 w * (G1 w y + v * cmp m G1 G w y + 2 * G w y) := fun y => by
          simp only [bar, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        simp only [e]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ lam * v * ∑ w, m w * (cmp m G0 G0 w w + Mb B g1 g) * (g1 * R) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (mul_nonneg P.lam0 v0)
        have c := cross P1 P w
        have i1 : bar m G1 w * ∑ y, m y * (G1 w y + v * cmp m G1 G w y + 2 * G w y) ≤ g1 * R :=
          (mul_le_mul_of_nonneg_left (row w) (P1.bar0 w)).trans (mul_le_mul_of_nonneg_right (b1 w) R0)
        exact (mul_le_mul_of_nonneg_left i1 (mul_nonneg (P1.m0 w) (q0 w))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (P1.m0 w)) (mul_nonneg g10 R0))
    _ = _ := by
        have : ∑ w, m w * (cmp m G0 G0 w w + Mb B g1 g) * (g1 * R) = (Qq m G0 + (∑ x, m x) * Mb B g1 g) * (g1 * R) := by
          rw [← sum_mul]; congr 1
          unfold Qq; rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [this]; ring

/-- **The trace of the defect.** -/
theorem dtr_le {M M' T : ℝ} (hM : Mb B (gam B (tot m G1)) (gam B (tot m G)) ≤ M)
    (hM' : Mb B (gam B (tot m G1)) (gam B (tot m G1)) + 2 * M ≤ M') (hT : Tb B (gam B (tot m G1)) (gam B (tot m G)) ≤ T) :
    dtr m G1 G v ≤ lam * v * (3 * Q2 m G0 + (M' + v * T + 3 * M) * Qq m G0 + (∑ x, m x) * (M * (M' + v * T))) := by
  have q0 : ∀ w, 0 ≤ cmp m G1 G w w := fun w => sum_nonneg fun z _ => mul_nonneg (P1.m0 z) (mul_nonneg (P1.p w z) (P.p z w))
  have q1 : ∀ w, 0 ≤ cmp m G1 G1 w w := fun w => sum_nonneg fun z _ => mul_nonneg (P1.m0 z) (mul_nonneg (P1.p w z) (P1.p z w))
  have q2 : ∀ w, 0 ≤ cmp m (cmp m G1 G) G1 w w := fun w => sum_nonneg fun z _ => mul_nonneg (P1.m0 z)
    (mul_nonneg (sum_nonneg fun y _ => mul_nonneg (P1.m0 y) (mul_nonneg (P1.p w y) (P.p y z))) (P1.p z w))
  calc dtr m G1 G v ≤ ∑ x, m x * (lam * ∑ w, m w * (G1 x w * (v * cmp m G1 G w w) * (G1 w x + v * cmp m G1 G w x + 2 * G w x))) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hd x x) (P1.m0 x)
    _ = lam * v * ∑ w, m w * (cmp m G1 G w w * (cmp m G1 G1 w w + v * cmp m (cmp m G1 G) G1 w w + 2 * cmp m G1 G w w)) := by
        have e : ∀ w, cmp m G1 G1 w w + v * cmp m (cmp m G1 G) G1 w w + 2 * cmp m G1 G w w
            = ∑ x, m x * (G1 x w * (G1 w x + v * cmp m G1 G w x + 2 * G w x)) := fun w => by
          rw [cmp_comm' P1 P w]
          generalize cmp m G1 G = H
          unfold cmp
          rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        simp only [e, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ lam * v * ∑ w, m w * ((cmp m G0 G0 w w + M) * (3 * cmp m G0 G0 w w + (M' + v * T))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (P1.m0 w)) (mul_nonneg P.lam0 v0)
        have c := (cross P1 P w).trans (add_le_add le_rfl hM)
        have c1 := cross P1 P1 w
        have c2 := mul_le_mul_of_nonneg_left ((three' P1 P w).trans hT) v0
        have pos : 0 ≤ cmp m G1 G1 w w + v * cmp m (cmp m G1 G) G1 w w + 2 * cmp m G1 G w w :=
          add_nonneg (add_nonneg (q1 w) (mul_nonneg v0 (q2 w))) (mul_nonneg (by norm_num) (q0 w))
        exact mul_le_mul c (by linarith) pos ((q0 w).trans c)
    _ = _ := by
        congr 1
        unfold Q2 Qq
        rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring

end DSTriviality.Propagator
