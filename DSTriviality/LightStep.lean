module

public import DSTriviality.LightInt

/-!
# The comparison function of the free model in the half-space, for every `α > -1/2`

`FL α p S w` is the integral over `s` of `A (S-2ws)^(-p) + B w²(1-s²) (S-2ws)^(-p-2)`.  With `p = 1 + α`, `S = |x-y|² + 2 x₃ y₃ + b`, `w = x₃ y₃` it is, up to a constant, the Green function of `-∇² - (2α/z)∂_z` smeared with `b`.
The pointwise algebra and the pointwise bounds are here.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Light

lemma comb (L : List (ℝ × ℝ)) {E : ℝ} (h : ∀ p ∈ L, |p.2| ≤ E) : |(L.map fun p => p.1 * p.2).sum| ≤ (L.map fun p => |p.1|).sum * E := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun p hp => h p (List.mem_cons_of_mem _ hp)))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h a List.mem_cons_self) (abs_nonneg _)

lemma p3_bd {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (t : ℝ) : |p3 n q t| ≤ cq q * (|t| * pw n (q + 2) t) := by
  have h := pw_t2 hn (q + 2) t
  rw [show q + 2 + 1 = q + 3 by ring] at h
  have p := pw_pos hn (q + 2) t
  have p' := pw_pos hn (q + 3) t
  have c := (cq_ge hq).2.2.1
  have e : t ^ 3 * pw n (q + 3) t = t * (t ^ 2 * pw n (q + 3) t) := by ring
  unfold p3
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul _ (t * (t ^ 2 * _)), abs_mul t, abs_mul t, abs_of_pos p, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 * pw n (q + 3) t), abs_of_pos (by positivity : 0 < 12 * q * (q + 1)), abs_of_pos (by positivity : 0 < 8 * q * (q + 1) * (q + 2))]
  calc _ ≤ 12 * q * (q + 1) * (|t| * pw n (q + 2) t) + 8 * q * (q + 1) * (q + 2) * (|t| * pw n (q + 2) t) := by gcongr
    _ = (12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2)) * (|t| * pw n (q + 2) t) := by ring
    _ ≤ _ := by gcongr

/-- The first three derivatives of `A (T² + n)^(-p) + B R z² (T² + n)^(-p-2)` in `z`, with `T = z - rs`. -/
noncomputable def j0 (A B p n R z T : ℝ) : ℝ := A * pw n p T + B * R * (z ^ 2 * pw n (p + 2) T)
noncomputable def j1 (A B p n R z T : ℝ) : ℝ := A * p1 n p T + B * R * (z ^ 2 * p1 n (p + 2) T + 2 * z * pw n (p + 2) T)
noncomputable def j2 (A B p n R z T : ℝ) : ℝ := A * p2 n p T + B * R * (z ^ 2 * p2 n (p + 2) T + 4 * z * p1 n (p + 2) T + 2 * pw n (p + 2) T)
noncomputable def j3 (A B p n R z T : ℝ) : ℝ := A * p3 n p T + B * R * (z ^ 2 * p3 n (p + 2) T + 6 * z * p2 n (p + 2) T + 6 * p1 n (p + 2) T)

/-- The size of the error. -/
noncomputable def er (p n R z T : ℝ) : ℝ := pw n (p + 2) T + R * (z ^ 2 * pw n (p + 4) T)

/-- One step in the direction `z`. -/
lemma z_step {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n R z T σ : ℝ, 2 ≤ n → 0 ≤ R → R ≤ n → 1 ≤ z → σ ^ 2 = 1 →
    |j0 A B p n R (z + σ) (T + σ) - (j0 A B p n R z T + σ * j1 A B p n R z T + j2 A B p n R z T / 2 + σ * j3 A B p n R z T / 6)| ≤ C * er p n R z T := by
  set c1 := cq p * 2 ^ (p + 2)
  set c2 := cq (p + 2) * 2 ^ (p + 4)
  set c3 := cq (p + 2)
  have c10 : 0 ≤ c1 := by have := cq_pos hp; positivity
  have c30 : 0 < c3 := cq_pos (by linarith)
  have c20 : 0 ≤ c2 := by positivity
  refine ⟨A * c1 + B * (4 * c2 + 3 * c3), by positivity, fun n R z T σ hn R0 Rn hz hσ => ?_⟩
  have n0 : 0 < n := by linarith
  have sa : |σ| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, hσ, one_pow]
  have t1 := pw_step hn hp T sa.le
  have t2 := pw_step hn (by linarith : 0 < p + 2) T sa.le
  have b2 := p2_bd n0 (by linarith : 0 < p + 2) T
  have b3 := p3_bd n0 (by linarith : 0 < p + 2) T
  have σ3 : σ ^ 3 = σ := by rw [pow_succ, hσ, one_mul]
  rw [hσ, σ3] at t1 t2
  rw [show p + 2 + 1 = p + 3 by ring] at b2
  rw [show p + 2 + 2 = p + 4 by ring] at b3 t2
  have m3 := pw_mul n0 (p + 2) T
  have m4 := pw_mul n0 (p + 3) T
  rw [show p + 2 + 1 = p + 3 by ring] at m3
  rw [show p + 3 + 1 = p + 4 by ring] at m4
  set Y := pw n (p + 2) (T + σ)
  set X := pw n p (T + σ)
  set f0 := pw n (p + 2) T
  set f1 := p1 n (p + 2) T
  set f2 := p2 n (p + 2) T
  set f3 := p3 n (p + 2) T
  set P3 := pw n (p + 3) T
  set P4 := pw n (p + 4) T
  have P30 : 0 < P3 := pw_pos n0 _ _
  have P40 : 0 < P4 := pw_pos n0 _ _
  have P00 : 0 < f0 := pw_pos n0 _ _
  have T2 := sq_nonneg T
  have RP3 : R * P3 ≤ f0 := by rw [← m3]; nlinarith
  have ta : |T| ^ 2 = T ^ 2 := sq_abs T
  have ta0 := abs_nonneg T
  have k1 : R * (z * (|T| * P4)) ≤ f0 + R * (z ^ 2 * P4) := by
    have h1 : z * |T| ≤ z ^ 2 + T ^ 2 := by nlinarith [sq_nonneg (z - |T|)]
    have h2 : R * (z * |T| * P4) ≤ R * ((z ^ 2 + T ^ 2) * P4) := by gcongr
    have h3 : R * (T ^ 2 * P4) ≤ R * P3 := by rw [← m4]; gcongr; nlinarith
    calc _ = R * (z * |T| * P4) := by ring
      _ ≤ R * (z ^ 2 * P4) + R * (T ^ 2 * P4) := h2.trans (le_of_eq (by ring))
      _ ≤ _ := by linarith
  have k2 : R * (|T| * P4) ≤ f0 + R * (z ^ 2 * P4) := le_trans (by
    have : |T| * P4 ≤ z * (|T| * P4) := le_mul_of_one_le_left (by positivity) hz
    gcongr) k1
  have zs : (z + σ) ^ 2 ≤ 4 * z ^ 2 := by
    have := abs_le.1 sa.le
    nlinarith
  have id : j0 A B p n R (z + σ) (T + σ) - (j0 A B p n R z T + σ * j1 A B p n R z T + j2 A B p n R z T / 2 + σ * j3 A B p n R z T / 6)
      = A * (X - (pw n p T + σ * p1 n p T + 1 / 2 * p2 n p T + σ / 6 * p3 n p T))
        + B * (R * ((z + σ) ^ 2 * (Y - (f0 + σ * f1 + 1 / 2 * f2 + σ / 6 * f3))) + (R * (z * f3) / 3 + R * f2 / 2 + σ * (R * f3) / 6)) := by
    unfold j0 j1 j2 j3
    linear_combination (B * R * (2 * z * f1 + σ * f1 + f2 / 2 + z * f3 / 3 + σ * f3 / 6 + f0)) * hσ
  rw [id]
  unfold er
  have e0 : 0 ≤ f0 + R * (z ^ 2 * P4) := by positivity
  have u1 : |A * (X - (pw n p T + σ * p1 n p T + 1 / 2 * p2 n p T + σ / 6 * p3 n p T))| ≤ A * c1 * (f0 + R * (z ^ 2 * P4)) := by
    rw [abs_mul, abs_of_nonneg hA, mul_assoc]
    refine mul_le_mul_of_nonneg_left (t1.trans ?_) hA
    exact mul_le_mul_of_nonneg_left (by have : 0 ≤ R * (z ^ 2 * P4) := by positivity
                                        linarith) c10
  have v1 : |R * ((z + σ) ^ 2 * (Y - (f0 + σ * f1 + 1 / 2 * f2 + σ / 6 * f3)))| ≤ 4 * c2 * (f0 + R * (z ^ 2 * P4)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg R0, abs_of_nonneg (sq_nonneg (z + σ))]
    calc _ ≤ R * (4 * z ^ 2 * (c2 * P4)) := by gcongr
      _ = 4 * c2 * (R * (z ^ 2 * P4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by have := pw_pos n0 (p + 2) T; linarith) (by positivity)
  have v2 : |R * (z * f3)| ≤ c3 * (f0 + R * (z ^ 2 * P4)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg R0, abs_of_pos (by linarith : 0 < z)]
    calc _ ≤ R * (z * (c3 * (|T| * P4))) := by gcongr
      _ = c3 * (R * (z * (|T| * P4))) := by ring
      _ ≤ _ := by gcongr
  have v3 : |R * f2| ≤ c3 * (f0 + R * (z ^ 2 * P4)) := by
    rw [abs_mul, abs_of_nonneg R0]
    calc _ ≤ R * (c3 * P3) := by gcongr
      _ = c3 * (R * P3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by have : 0 ≤ R * (z ^ 2 * P4) := by positivity
                                             linarith) c30.le
  have v4 : |σ * (R * f3)| ≤ c3 * (f0 + R * (z ^ 2 * P4)) := by
    rw [abs_mul, sa, one_mul, abs_mul, abs_of_nonneg R0]
    calc _ ≤ R * (c3 * (|T| * P4)) := by gcongr
      _ = c3 * (R * (|T| * P4)) := by ring
      _ ≤ _ := by gcongr
  have v : |R * ((z + σ) ^ 2 * (Y - (f0 + σ * f1 + 1 / 2 * f2 + σ / 6 * f3))) + (R * (z * f3) / 3 + R * f2 / 2 + σ * (R * f3) / 6)| ≤ (4 * c2 + 3 * c3) * (f0 + R * (z ^ 2 * P4)) := by
    have q : 0 ≤ c3 * (f0 + R * (z ^ 2 * P4)) := by positivity
    rw [abs_le] at *
    constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2, v4.1, v4.2]
  refine (abs_add_le _ _).trans ((add_le_add u1 (le_of_eq (abs_mul _ _))).trans ?_)
  rw [abs_of_nonneg hB]
  calc _ ≤ A * c1 * (f0 + R * (z ^ 2 * P4)) + B * ((4 * c2 + 3 * c3) * (f0 + R * (z ^ 2 * P4))) := by gcongr
    _ = _ := by ring

/-- Two steps in another direction. -/
lemma i_step {q : ℝ} (hq : 0 < q) {n : ℝ} (hn : 2 ≤ n) (t : ℝ) : |pw n q (t + 1) + pw n q (t - 1) - 2 * pw n q t - p2 n q t| ≤ 2 * (cq q * 2 ^ (q + 2)) * pw n (q + 2) t := by
  have h1 := pw_step hn hq t (s := 1) (by simp)
  have h2 := pw_step hn hq t (s := -1) (by simp)
  rw [← sub_eq_add_neg] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Light
