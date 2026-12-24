module

public import DSTriviality.LightStep

/-!
# The equation of the comparison function: pointwise algebra

The terms that are odd in `s` are removed with the integration by parts `I0`, `I1`.  `eq_main` is the equation `(∇² + (2α/z)∂_z) F_p = 4(p-1-α) F_{p+1} - 4b F_{p+2}` before the integration over `s`.
-/

@[expose] public section

namespace Light

/-- The integrands that integrate to zero. `P`, `P'` stand for `Q^(-q)`, `Q^(-q-1)`. -/
noncomputable def I0 (α w q s P P' : ℝ) : ℝ := s * P - w * q / (α + 1) * ((1 - s ^ 2) * P')
noncomputable def I1 (α w q s P P' : ℝ) : ℝ := s * (1 - s ^ 2) * P - w * q / (α + 2) * ((1 - s ^ 2) ^ 2 * P')

section
variable {α p z r s ρ b Q P1 P2 P3 P4 P5 A B : ℝ}

/-- The equation. -/
lemma eq_main (h1 : α + 1 ≠ 0) (h2 : α + 2 ≠ 0) (z0 : z ≠ 0) (hQ : Q = (z - r * s) ^ 2 + ρ + r ^ 2 * (1 - s ^ 2) + b) (e3 : P3 = Q * P4) (e2 : P2 = Q * P3) (e1 : P1 = Q * P2)
    (G : ℝ) (hA : A = (α + 1 / 2) * (α + 1) * G) (hB : B = p * (p + 1) * G) :
    2 * α / z * (A * (-(2 * p) * ((z - r * s) * P1)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(2 * (p + 2)) * ((z - r * s) * P3)) + 2 * z * P2) - 2 * p * A * r * I0 α (z * r) (p + 1) s P1 P2)
      - 4 * (α + 2) * (p + 2) * z * r ^ 3 * B * I1 α (z * r) (p + 3) s P3 P4
      + (A * (-(2 * p) * P1 + 4 * p * (p + 1) * ((z - r * s) ^ 2 * P2)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * ((z - r * s) ^ 2 * P4))
          + 4 * z * (-(2 * (p + 2)) * ((z - r * s) * P3)) + 2 * P2))
      + (A * (-(6 * p) * P1 + 4 * p * (p + 1) * (ρ * P2)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(6 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * (ρ * P4))))
    = 4 * (p - 1 - α) * (p * A * P1 + (p + 2) * B * ((z * r) ^ 2 * (1 - s ^ 2)) * P3) - 4 * b * (p * (p + 1) * A * P2 + (p + 2) * (p + 3) * B * ((z * r) ^ 2 * (1 - s ^ 2)) * P4) := by
  subst hA hB e1 e2 e3
  unfold I0 I1
  field_simp
  rw [hQ]; ring

/-- `j1` after the integration by parts. -/
lemma bd_j1 (hα : -1 < α) (_hp : 0 < p) (_hA : 0 ≤ A) (_hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z r s ρ b Q P1 P2 P3 : ℝ, 1 ≤ z → 0 ≤ r → s ^ 2 ≤ 1 → 0 ≤ ρ → 0 ≤ b → Q = (z - r * s) ^ 2 + ρ + r ^ 2 * (1 - s ^ 2) + b →
    0 < P3 → P2 = Q * P3 → P1 = Q * P2 →
    |A * (-(2 * p) * ((z - r * s) * P1)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(2 * (p + 2)) * ((z - r * s) * P3)) + 2 * z * P2) - 2 * p * A * r * I0 α (z * r) (p + 1) s P1 P2| ≤ C * (z * (P1 + z ^ 2 * P2)) := by
  have a1 : 0 < α + 1 := by linarith
  refine ⟨|-(2 * p * A)| + (|2 * p * A * (p + 1) / (α + 1)| + (|-(2 * (p + 2) * B)| + (|2 * B| + 0))), by positivity, fun z r s ρ b Q P1 P2 P3 hz hr hs hρ hb hQ p3 e2 e1 => ?_⟩
  · have c0 : 0 ≤ 1 - s ^ 2 := by linarith
    have c1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have z0 : 0 < z := by linarith
    set R := r ^ 2 * (1 - s ^ 2) with hR
    have R0 : 0 ≤ R := by positivity
    set T := z - r * s
    have T0 := sq_nonneg T
    have RQ : R ≤ Q := by linarith
    have TQ : T ^ 2 + R ≤ Q := by linarith
    have Q0 : 0 ≤ Q := by linarith
    have p2 : 0 ≤ P2 := by rw [e2]; positivity
    have p1 : 0 ≤ P1 := by rw [e1]; positivity
    have x1 : R * P2 ≤ P1 := by rw [e1]; gcongr
    have x2 : R * P3 ≤ P2 := by rw [e2]; gcongr
    have x3 : T ^ 2 * P3 ≤ P2 := by rw [e2]; gcongr; linarith
    set E := z * (P1 + z ^ 2 * P2) with hE
    have m1 : |z * P1| ≤ E := by rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg z) p2]) z0.le
    have m2 : |z * (R * P2)| ≤ E := by rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg z) p2]) z0.le
    have m3 : |R * (z ^ 2 * (T * P3))| ≤ E := by
      rw [abs_mul R, abs_mul (z ^ 2), abs_mul T, abs_of_nonneg R0, abs_of_nonneg (sq_nonneg z), abs_of_pos p3]
      have h1 : z * |T| ≤ z ^ 2 + T ^ 2 := by nlinarith [sq_nonneg (z - |T|), sq_abs T, abs_nonneg T]
      calc _ = z * (R * ((z * |T|) * P3)) := by ring
        _ ≤ z * (R * ((z ^ 2 + T ^ 2) * P3)) := by gcongr
        _ = z * (z ^ 2 * (R * P3) + R * (T ^ 2 * P3)) := by ring
        _ ≤ z * (z ^ 2 * P2 + R * P2) := by gcongr
        _ ≤ _ := by rw [hE]; gcongr z * ?_; linarith
    have c := comb [(-(2 * p * A), z * P1), (2 * p * A * (p + 1) / (α + 1), z * (R * P2)), (-(2 * (p + 2) * B), R * (z ^ 2 * (T * P3))), (2 * B, z * (R * P2))] (E := E)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨m1, m2, m3, m2⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c
    refine le_trans (le_of_eq ?_) c
    congr 1
    simp only [I0, T, hR]
    field_simp; ring

/-- `j2`. -/
lemma bd_j2 (_hp : 0 < p) (_hA : 0 ≤ A) (_hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z R T Q P1 P2 P3 P4 : ℝ, 1 ≤ z → 0 ≤ R → T ^ 2 + R ≤ Q → 0 < P4 → P3 = Q * P4 → P2 = Q * P3 → P1 = Q * P2 →
    |A * (-(2 * p) * P1 + 4 * p * (p + 1) * (T ^ 2 * P2)) + B * R * (z ^ 2 * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * (T ^ 2 * P4)) + 4 * z * (-(2 * (p + 2)) * (T * P3)) + 2 * P2)| ≤ C * (P1 + z ^ 2 * P2) := by
  refine ⟨|-(2 * p * A)| + (|4 * p * (p + 1) * A| + (|-(2 * (p + 2) * B)| + (|4 * (p + 2) * (p + 3) * B| + (|-(8 * (p + 2) * B)| + (|2 * B| + 0))))), by positivity, fun z R T Q P1 P2 P3 P4 hz R0 TQ p4 e3 e2 e1 => ?_⟩
  · have z0 : 0 < z := by linarith
    have T0 := sq_nonneg T
    have Q0 : 0 ≤ Q := by linarith
    have p3 : 0 ≤ P3 := by rw [e3]; positivity
    have p2 : 0 ≤ P2 := by rw [e2]; positivity
    have p1 : 0 ≤ P1 := by rw [e1]; positivity
    have x1 : R * P2 ≤ P1 := by rw [e1]; gcongr; linarith
    have x2 : R * P3 ≤ P2 := by rw [e2]; gcongr; linarith
    have x3 : T ^ 2 * P3 ≤ P2 := by rw [e2]; gcongr; linarith
    have x4 : T ^ 2 * P4 ≤ P3 := by rw [e3]; gcongr; linarith
    have x5 : T ^ 2 * P2 ≤ P1 := by rw [e1]; gcongr; linarith
    have zz : 0 ≤ z ^ 2 * P2 := by positivity
    set E := P1 + z ^ 2 * P2 with hE
    have m1 : |P1| ≤ E := by rw [abs_of_nonneg p1]; linarith
    have m2 : |T ^ 2 * P2| ≤ E := by rw [abs_of_nonneg (by positivity)]; linarith
    have m3 : |R * (z ^ 2 * P3)| ≤ E := by
      rw [abs_of_nonneg (by positivity)]
      calc _ = z ^ 2 * (R * P3) := by ring
        _ ≤ z ^ 2 * P2 := by gcongr
        _ ≤ _ := by linarith
    have m4 : |R * (z ^ 2 * (T ^ 2 * P4))| ≤ E := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ R * (z ^ 2 * P3) := by gcongr
        _ ≤ E := by rwa [abs_of_nonneg (by positivity)] at m3
    have m5 : |R * (z * (T * P3))| ≤ E := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg R0, abs_of_pos z0, abs_of_nonneg p3]
      have h1 : z * |T| ≤ z ^ 2 + T ^ 2 := by nlinarith [sq_nonneg (z - |T|), sq_abs T, abs_nonneg T]
      calc _ = R * ((z * |T|) * P3) := by ring
        _ ≤ R * ((z ^ 2 + T ^ 2) * P3) := by gcongr
        _ = z ^ 2 * (R * P3) + R * (T ^ 2 * P3) := by ring
        _ ≤ z ^ 2 * P2 + R * P2 := by gcongr
        _ ≤ _ := by linarith
    have m6 : |R * P2| ≤ E := by rw [abs_of_nonneg (by positivity)]; linarith
    have c := comb [(-(2 * p * A), P1), (4 * p * (p + 1) * A, T ^ 2 * P2), (-(2 * (p + 2) * B), R * (z ^ 2 * P3)), (4 * (p + 2) * (p + 3) * B, R * (z ^ 2 * (T ^ 2 * P4))), (-(8 * (p + 2) * B), R * (z * (T * P3))), (2 * B, R * P2)] (E := E)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨m1, m2, m3, m4, m5, m6⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c
    refine le_trans (le_of_eq ?_) c
    congr 1; ring

/-- `j3` after the integration by parts. -/
lemma bd_j3 (hα : -1 < α) (_hp : 0 < p) (_hA : 0 ≤ A) (_hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z r s ρ b Q P2 P3 P4 P5 : ℝ, 1 ≤ z → 0 ≤ r → s ^ 2 ≤ 1 → 0 ≤ ρ → 0 ≤ b → Q = (z - r * s) ^ 2 + ρ + r ^ 2 * (1 - s ^ 2) + b →
    0 < P5 → P4 = Q * P5 → P3 = Q * P4 → P2 = Q * P3 →
    |A * (12 * p * (p + 1) * ((z - r * s) * P2) - 8 * p * (p + 1) * (p + 2) * ((z - r * s) ^ 3 * P3))
        + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (12 * (p + 2) * (p + 3) * ((z - r * s) * P4) - 8 * (p + 2) * (p + 3) * (p + 4) * ((z - r * s) ^ 3 * P5))
          + 6 * z * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * ((z - r * s) ^ 2 * P4)) + 6 * (-(2 * (p + 2)) * ((z - r * s) * P3)))
      + A * p * (p + 1) * (12 - 8 * (p + 2)) * r * I0 α (z * r) (p + 2) s P2 P3 + 8 * A * p * (p + 1) * (p + 2) * r * (ρ + b) * I0 α (z * r) (p + 3) s P3 P4
      + (8 * A * p * (p + 1) * (p + 2) - 12 * (p + 2) * B) * r ^ 3 * I1 α (z * r) (p + 3) s P3 P4| ≤ C * (z * (P2 + z ^ 2 * (r ^ 2 * (1 - s ^ 2)) * P4)) := by
  have a1 : 0 < α + 1 := by linarith
  have a2 : 0 < α + 2 := by linarith
  refine ⟨|A * p * (p + 1) * (12 - 8 * (p + 2))| + (|8 * A * p * (p + 1) * (p + 2)| + (|8 * A * p * (p + 1) * (p + 2)| + (|-(A * p * (p + 1) * (12 - 8 * (p + 2)) * (p + 2) / (α + 1))| + (|-(8 * A * p * (p + 1) * (p + 2) * (p + 3) / (α + 1))| + (|-((8 * A * p * (p + 1) * (p + 2) - 12 * (p + 2) * B) * (p + 3) / (α + 2))| + (|12 * (p + 2) * (p + 3) * B| + (|-(8 * (p + 2) * (p + 3) * (p + 4) * B)| + (|-(12 * (p + 2) * B)| + (|24 * (p + 2) * (p + 3) * B| + (|-(12 * (p + 2) * B)| + 0)))))))))), by positivity, fun z r s ρ b Q P2 P3 P4 P5 hz hr hs hρ hb hQ p5 e4 e3 e2 => ?_⟩
  · have c0 : 0 ≤ 1 - s ^ 2 := by linarith
    have z0 : 0 < z := by linarith
    set R := r ^ 2 * (1 - s ^ 2) with hR
    have R0 : 0 ≤ R := by positivity
    set T := z - r * s with hT
    have T0 := sq_nonneg T
    have Q0 : 0 ≤ Q := by linarith
    have p4 : 0 ≤ P4 := by rw [e4]; positivity
    have p3 : 0 ≤ P3 := by rw [e3]; positivity
    have p2 : 0 ≤ P2 := by rw [e2]; positivity
    have x2 : R * P3 ≤ P2 := by rw [e2]; gcongr; linarith
    have x3 : R * P4 ≤ P3 := by rw [e3]; gcongr; linarith
    have x4 : T ^ 2 * P4 ≤ P3 := by rw [e3]; gcongr; linarith
    have x5 : T ^ 2 * P5 ≤ P4 := by rw [e4]; gcongr; linarith
    have x6 : (ρ + b) * P3 ≤ P2 := by rw [e2]; gcongr; linarith
    have zz : 0 ≤ z ^ 2 * R * P4 := by positivity
    set E := z * (P2 + z ^ 2 * R * P4) with hE
    have le : ∀ x, x ≤ P2 + z ^ 2 * R * P4 → z * x ≤ E := fun x hx => mul_le_mul_of_nonneg_left hx z0.le
    have m1 : |z * P2| ≤ E := by rw [abs_of_nonneg (by positivity)]; exact le _ (by linarith)
    have m2 : |z * ((ρ + b) * P3)| ≤ E := by rw [abs_of_nonneg (by positivity)]; exact le _ (by linarith)
    have m3 : |z * (R * P3)| ≤ E := by rw [abs_of_nonneg (by positivity)]; exact le _ (by linarith)
    have m4 : |z * ((ρ + b) * (R * P4))| ≤ E := by
      rw [abs_of_nonneg (by positivity)]
      exact le _ ((by gcongr : (ρ + b) * (R * P4) ≤ (ρ + b) * P3).trans (by linarith))
    have m5 : |z * (R * (R * P4))| ≤ E := by
      rw [abs_of_nonneg (by positivity)]
      exact le _ ((by gcongr : R * (R * P4) ≤ R * P3).trans (by linarith))
    have h1 : z * |T| ≤ z ^ 2 + T ^ 2 := by nlinarith [sq_nonneg (z - |T|), sq_abs T, abs_nonneg T]
    have m6' : R * (z ^ 2 * (|T| * P4)) ≤ E := by
      calc _ = z * (R * ((z * |T|) * P4)) := by ring
        _ ≤ z * (R * ((z ^ 2 + T ^ 2) * P4)) := by gcongr
        _ = z * (z ^ 2 * R * P4 + R * (T ^ 2 * P4)) := by ring
        _ ≤ z * (z ^ 2 * R * P4 + R * P3) := by gcongr
        _ ≤ E := le _ (by linarith)
    have m6 : |R * (z ^ 2 * (T * P4))| ≤ E := by
      rw [abs_mul R, abs_mul (z ^ 2), abs_mul T, abs_of_nonneg R0, abs_of_nonneg (sq_nonneg z), abs_of_nonneg p4]; exact m6'
    have m7 : |R * (z ^ 2 * (T * (T ^ 2 * P5)))| ≤ E := by
      rw [abs_mul R, abs_mul (z ^ 2), abs_mul T, abs_of_nonneg R0, abs_of_nonneg (sq_nonneg z), abs_of_nonneg (by positivity : 0 ≤ T ^ 2 * P5)]
      exact le_trans (by gcongr) m6'
    have m8 : |z * (R * (T ^ 2 * P4))| ≤ E := by
      rw [abs_of_nonneg (by positivity)]
      exact le _ ((by gcongr : R * (T ^ 2 * P4) ≤ R * P3).trans (by linarith))
    have c := comb [(A * p * (p + 1) * (12 - 8 * (p + 2)), z * P2), (8 * A * p * (p + 1) * (p + 2), z * ((ρ + b) * P3)), (8 * A * p * (p + 1) * (p + 2), z * (R * P3)),
        (-(A * p * (p + 1) * (12 - 8 * (p + 2)) * (p + 2) / (α + 1)), z * (R * P3)), (-(8 * A * p * (p + 1) * (p + 2) * (p + 3) / (α + 1)), z * ((ρ + b) * (R * P4))),
        (-((8 * A * p * (p + 1) * (p + 2) - 12 * (p + 2) * B) * (p + 3) / (α + 2)), z * (R * (R * P4))), (12 * (p + 2) * (p + 3) * B, R * (z ^ 2 * (T * P4))), (-(8 * (p + 2) * (p + 3) * (p + 4) * B), R * (z ^ 2 * (T * (T ^ 2 * P5)))),
        (-(12 * (p + 2) * B), z * (R * P3)), (24 * (p + 2) * (p + 3) * B, z * (R * (T ^ 2 * P4))), (-(12 * (p + 2) * B), z * (R * P3))] (E := E)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨m1, m2, m3, m3, m4, m5, m6, m7, m3, m8, m3⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c
    refine le_trans (le_of_eq ?_) c
    congr 1
    have t3 : T ^ 3 * P3 = T * (P2 - (ρ + b + R) * P3) := by rw [e2, hQ]; ring
    rw [t3, show T ^ 3 * P5 = T * (T ^ 2 * P5) by ring]
    simp only [I0, I1]
    rw [show ∀ x, B * R * (x + 6 * (-(2 * (p + 2)) * (T * P3))) = B * R * x - 12 * (p + 2) * B * R * (z * P3) + 12 * (p + 2) * B * r ^ 3 * (s * (1 - s ^ 2) * P3) from fun x => by rw [hT, hR]; ring]
    have t1 : ∀ X, T * X = z * X - r * s * X := fun X => by rw [hT]; ring
    rw [t1 P2, t1 (P2 - _)]
    have r1 : ∀ X, z * r * X * r = z * (r ^ 2 * X) := fun X => by ring
    field_simp
    rw [hR]
    ring

end

end Light
