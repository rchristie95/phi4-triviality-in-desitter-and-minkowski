module

public import DSTriviality.LightAlg

/-!
# The equation of the comparison function on the lattice

`FL_op`: the lattice operator applied to `FL α p` is `4(p-1-α) FL α (p+1) - 4b FL α (p+2)` up to an error that is small for large `b`, except near the wall, where it has the size `z^(-2)`.
-/

@[expose] public section

open Filter Topology MeasureTheory

set_option maxHeartbeats 2000000

namespace Light

noncomputable def Ap (α p : ℝ) : ℝ := (α + 1 / 2) * (α + 1) * Real.Gamma p
noncomputable def Bp (p : ℝ) : ℝ := Real.Gamma (p + 2)

lemma Ap_nn {α p : ℝ} (hα : -(1 / 2) < α) (hp : 0 < p) : 0 < Ap α p := by
  have := Real.Gamma_pos_of_pos hp
  unfold Ap; exact mul_pos (mul_pos (by linarith) (by linarith)) this

lemma Bp_nn {p : ℝ} (hp : 0 < p) : 0 < Bp p := Real.Gamma_pos_of_pos (by linarith)

lemma Ap_one (α : ℝ) {p : ℝ} (hp : 0 < p) : Ap α (p + 1) = p * Ap α p := by unfold Ap; rw [Real.Gamma_add_one hp.ne']; ring
lemma Bp_eq {p : ℝ} (hp : 0 < p) : Bp p = p * (p + 1) * Real.Gamma p := by
  unfold Bp; rw [show p + 2 = p + 1 + 1 by ring, Real.Gamma_add_one (by linarith), Real.Gamma_add_one hp.ne']; ring
lemma Bp_one {p : ℝ} (hp : 0 < p) : Bp (p + 1) = (p + 2) * Bp p := by
  unfold Bp; rw [show p + 1 + 2 = p + 2 + 1 by ring, Real.Gamma_add_one (by linarith)]

/-- The integrand. -/
noncomputable def jd (α p S w s : ℝ) : ℝ := Ap α p * qp S w p s + Bp p * (w ^ 2 * (1 - s ^ 2) * qp S w (p + 2) s)

/-- **The comparison function.** -/
noncomputable def FL (α p S w : ℝ) : ℝ := avs α (jd α p S w)

/-- `S` in terms of `ρ = |x' - y'|²` and the heights. -/
def Sz (ρ z r b : ℝ) : ℝ := ρ + z ^ 2 + r ^ 2 + b

lemma Sz_eq (ρ z r b s : ℝ) : Sz ρ z r b - 2 * (z * r) * s = (z - r * s) ^ 2 + (ρ + r ^ 2 * (1 - s ^ 2) + b) := by unfold Sz; ring

lemma Sz_pos {ρ z r b s : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < b) (hs : s ∈ Set.Icc (-1:ℝ) 1) : 0 < Sz ρ z r b - 2 * (z * r) * s := by
  rw [Sz_eq]
  have : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  positivity

lemma qp_eq (ρ z r b q s : ℝ) : qp (Sz ρ z r b) (z * r) q s = pw (ρ + r ^ 2 * (1 - s ^ 2) + b) q (z - r * s) := by unfold qp pw; rw [Sz_eq]

lemma jd_eq (α p ρ z r b s : ℝ) : jd α p (Sz ρ z r b) (z * r) s = j0 (Ap α p) (Bp p) p (ρ + r ^ 2 * (1 - s ^ 2) + b) (r ^ 2 * (1 - s ^ 2)) z (z - r * s) := by
  unfold jd j0; rw [qp_eq, qp_eq]; ring

lemma jd_cont {α p S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) : ContinuousOn (jd α p S w) (Set.Icc (-1) 1) :=
  (continuousOn_const.mul (qp_cont h p)).add (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun s : ℝ => w ^ 2 * (1 - s ^ 2)) _).mul (qp_cont h (p + 2))))

/-- The operator, applied to a function of `(S, w)`. -/
noncomputable def dop (g : ℝ → ℝ → ℝ) (rp rm b : ℝ) (a : Fin 3 → ℝ) (z r : ℝ) : ℝ :=
  rp * (g (Sz (∑ i, a i ^ 2) (z + 1) r b) ((z + 1) * r) - g (Sz (∑ i, a i ^ 2) z r b) (z * r)) + rm * (g (Sz (∑ i, a i ^ 2) (z - 1) r b) ((z - 1) * r) - g (Sz (∑ i, a i ^ 2) z r b) (z * r))
    + ∑ i, (g (Sz (∑ i, a i ^ 2 + 2 * a i + 1) z r b) (z * r) + g (Sz (∑ i, a i ^ 2 - 2 * a i + 1) z r b) (z * r) - 2 * g (Sz (∑ i, a i ^ 2) z r b) (z * r))

lemma rho_nn (a : Fin 3 → ℝ) (i : Fin 3) : a i ^ 2 ≤ ∑ i, a i ^ 2 := Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The coefficients of the ratios of the heights. -/
structure Rat (α κ rp rm z : ℝ) : Prop where
  up : |rp| ≤ κ
  dn : |rm| ≤ κ
  df : |rp - rm| ≤ κ / z
  d1 : |rp - rm - 2 * α / z| ≤ κ / z ^ 3
  d2 : |rp + rm - 2| ≤ κ / z ^ 2

/-- What is added before the integration. -/
noncomputable def uu (α p rp rm b ρ z r S w s : ℝ) : ℝ :=
  -(2 * p * Ap α p * r * (rp - rm)) * I0 α w (p + 1) s (qp S w (p + 1) s) (qp S w (p + 2) s)
  + (rp - rm) / 6 * (Ap α p * p * (p + 1) * (12 - 8 * (p + 2)) * r) * I0 α w (p + 2) s (qp S w (p + 2) s) (qp S w (p + 3) s)
  + (rp - rm) / 6 * (8 * Ap α p * p * (p + 1) * (p + 2) * r * (ρ + b)) * I0 α w (p + 3) s (qp S w (p + 3) s) (qp S w (p + 4) s)
  + (-(4 * (α + 2) * (p + 2) * z * r ^ 3 * Bp p) + (rp - rm) / 6 * ((8 * Ap α p * p * (p + 1) * (p + 2) - 12 * (p + 2) * Bp p) * r ^ 3)) * I1 α w (p + 3) s (qp S w (p + 3) s) (qp S w (p + 4) s)

/-- The equation before the integration. -/
lemma op_pt {α p κ : ℝ} (hα : -(1 / 2) < α) (hp : 0 < p) (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℝ) (a : Fin 3 → ℝ) (z r rp rm s : ℝ), 2 ≤ b → 1 ≤ z → 0 ≤ r → Rat α κ rp rm z → s ∈ Set.Icc (-1:ℝ) 1 →
    |dop (fun S w => jd α p S w s) rp rm b a z r + uu α p rp rm b (∑ i, a i ^ 2) z r (Sz (∑ i, a i ^ 2) z r b) (z * r) s
      - (4 * (p - 1 - α) * jd α (p + 1) (Sz (∑ i, a i ^ 2) z r b) (z * r) s - 4 * b * jd α (p + 2) (Sz (∑ i, a i ^ 2) z r b) (z * r) s)|
      ≤ C * (qp (Sz (∑ i, a i ^ 2) z r b) (z * r) (p + 2) s + (z * r) ^ 2 * (1 - s ^ 2) * qp (Sz (∑ i, a i ^ 2) z r b) (z * r) (p + 4) s + (z ^ 2)⁻¹ * qp (Sz (∑ i, a i ^ 2) z r b) (z * r) (p + 1) s) := by
  have A0 := (Ap_nn hα hp).le
  have B0 := (Bp_nn hp).le
  have α1 : -1 < α := by linarith
  obtain ⟨C0, c0, h0⟩ := z_step A0 B0 hp
  obtain ⟨C1, c1, h1⟩ := bd_j1 α1 hp A0 B0
  obtain ⟨C2, c2, h2⟩ := bd_j2 hp A0 B0
  obtain ⟨C3, c3, h3⟩ := bd_j3 α1 hp A0 B0
  set k1 := 2 * (cq p * 2 ^ (p + 2))
  set k2 := 2 * (cq (p + 2) * 2 ^ (p + 2 + 2))
  have k10 : 0 ≤ k1 := by have := cq_pos hp; positivity
  have k20 : 0 ≤ k2 := by have := cq_pos (by linarith : 0 < p + 2); positivity
  refine ⟨2 * κ * C0 + 3 * (Ap α p * k1 + Bp p * k2) + κ * C1 + κ * C2 + κ * C3, by positivity, fun b a z r rp rm s hb hz hr hR hs => ?_⟩
  set ρ := ∑ i, a i ^ 2 with hρ
  have ρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have z0 : 0 < z := by linarith
  set R := r ^ 2 * (1 - s ^ 2) with hRr
  have R0 : 0 ≤ R := by positivity
  set n := ρ + R + b with hn
  have n2 : 2 ≤ n := by linarith
  have n0 : 0 < n := by linarith
  set T := z - r * s with hT
  set A := Ap α p
  set B := Bp p
  have qe : ∀ q, qp (Sz ρ z r b) (z * r) q s = pw n q T := fun q => qp_eq ρ z r b q s
  set P1 := pw n (p + 1) T with hP1
  set P2 := pw n (p + 2) T with hP2
  set P3 := pw n (p + 3) T with hP3
  set P4 := pw n (p + 4) T with hP4
  set P5 := pw n (p + 5) T with hP5
  set Q := T ^ 2 + n with hQ
  have e1 : P1 = Q * P2 := by have := pw_mul n0 (p + 1) T; rw [show p + 1 + 1 = p + 2 by ring] at this; exact this.symm
  have e2 : P2 = Q * P3 := by have := pw_mul n0 (p + 2) T; rw [show p + 2 + 1 = p + 3 by ring] at this; exact this.symm
  have e3 : P3 = Q * P4 := by have := pw_mul n0 (p + 3) T; rw [show p + 3 + 1 = p + 4 by ring] at this; exact this.symm
  have e4 : P4 = Q * P5 := by have := pw_mul n0 (p + 4) T; rw [show p + 4 + 1 = p + 5 by ring] at this; exact this.symm
  have P10 : 0 < P1 := pw_pos n0 _ _
  have P20 : 0 < P2 := pw_pos n0 _ _
  have P30 : 0 < P3 := pw_pos n0 _ _
  have P40 : 0 < P4 := pw_pos n0 _ _
  have P50 : 0 < P5 := pw_pos n0 _ _
  have hQ' : Q = (z - r * s) ^ 2 + ρ + r ^ 2 * (1 - s ^ 2) + b := by rw [hQ, hn, hRr]; ring
  have b0 : 0 ≤ b := by linarith
  -- the step in the direction `z`
  have Zp := h0 n R z T 1 n2 R0 (by linarith) hz (by norm_num)
  have Zm := h0 n R z T (-1) n2 R0 (by linarith) hz (by norm_num)
  have J1 := h1 z r s ρ b Q P1 P2 P3 hz hr (by linarith) ρ0 b0 hQ' P30 e2 e1
  have J2 := h2 z R T Q P1 P2 P3 P4 hz R0 (by linarith) P40 e3 e2 e1
  have J3 := h3 z r s ρ b Q P2 P3 P4 P5 hz hr (by linarith) ρ0 b0 hQ' P50 e4 e3 e2
  have M := eq_main (α := α) (p := p) (z := z) (r := r) (s := s) (ρ := ρ) (b := b) (Q := Q) (P1 := P1) (P2 := P2) (P3 := P3) (P4 := P4) (A := A) (B := B) (by linarith) (by linarith) z0.ne' hQ' e3 e2 e1 (Real.Gamma p) rfl (Bp_eq hp)
  -- the other directions
  set si : Fin 3 → ℝ := fun i => A * (-(2 * p) * P1 + 4 * p * (p + 1) * (a i ^ 2 * P2)) + B * R * (z ^ 2 * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * (a i ^ 2 * P4))) with hsi
  set E := P2 + R * (z ^ 2 * P4) + (z ^ 2)⁻¹ * P1 with hE
  have zi : 0 < (z ^ 2)⁻¹ := by positivity
  have zP : 0 ≤ (z ^ 2)⁻¹ * P1 := by positivity
  have RP : 0 ≤ R * (z ^ 2 * P4) := by positivity
  have E0 : 0 ≤ E := by positivity
  have side : ∀ i, |(jd α p (Sz (ρ + 2 * a i + 1) z r b) (z * r) s + jd α p (Sz (ρ - 2 * a i + 1) z r b) (z * r) s - 2 * jd α p (Sz ρ z r b) (z * r) s) - si i| ≤ (A * k1 + B * k2) * E := fun i => by
    set m := Q - a i ^ 2 with hm
    have m2 : 2 ≤ m := by have := rho_nn a i; have := sq_nonneg T; rw [hm, hQ, hn]; linarith
    have g : ∀ q, qp (Sz ρ z r b) (z * r) q s = pw m q (a i) := fun q => by rw [qe]; unfold pw; rw [hm, hQ]; congr 1; ring
    have g1 : ∀ q, qp (Sz (ρ + 2 * a i + 1) z r b) (z * r) q s = pw m q (a i + 1) := fun q => by unfold qp pw; rw [Sz_eq, hm, hQ, hn]; congr 1; ring
    have g2 : ∀ q, qp (Sz (ρ - 2 * a i + 1) z r b) (z * r) q s = pw m q (a i - 1) := fun q => by unfold qp pw; rw [Sz_eq, hm, hQ, hn]; congr 1; ring
    have g' : ∀ q, pw m q (a i) = pw n q T := fun q => by rw [← g, qe]
    have i1 := i_step hp m2 (a i)
    have i2 := i_step (by linarith : 0 < p + 2) m2 (a i)
    unfold p2 at i1 i2
    rw [show p + 2 + 1 = p + 3 by ring, show p + 2 + 2 = p + 4 by ring] at i2
    rw [g', g', g'] at i1 i2
    have id : (jd α p (Sz (ρ + 2 * a i + 1) z r b) (z * r) s + jd α p (Sz (ρ - 2 * a i + 1) z r b) (z * r) s - 2 * jd α p (Sz ρ z r b) (z * r) s) - si i
        = A * (pw m p (a i + 1) + pw m p (a i - 1) - 2 * pw n p T - (-(2 * p) * P1 + 4 * p * (p + 1) * (a i ^ 2 * P2)))
          + B * (R * z ^ 2 * (pw m (p + 2) (a i + 1) + pw m (p + 2) (a i - 1) - 2 * P2 - (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * (a i ^ 2 * P4)))) := by
      unfold jd; rw [g1, g1, g2, g2, qe, qe, hsi, hRr]; ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul A, abs_mul B, abs_mul (R * z ^ 2), abs_of_nonneg A0, abs_of_nonneg B0, abs_of_nonneg (by positivity : 0 ≤ R * z ^ 2)]
    calc _ ≤ A * (k1 * P2) + B * (R * z ^ 2 * (k2 * P4)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left i1 A0) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) B0)
          rw [show k2 = 2 * (cq (p + 2) * 2 ^ (p + 4)) by simp only [k2]; rw [show p + 2 + 2 = p + 4 by ring]]; exact i2
      _ = A * k1 * P2 + B * k2 * (R * (z ^ 2 * P4)) := by ring
      _ ≤ A * k1 * E + B * k2 * E := by gcongr <;> linarith
      _ = _ := by ring
  have sum_si : ∑ i, si i = A * (-(6 * p) * P1 + 4 * p * (p + 1) * (ρ * P2)) + B * R * (z ^ 2 * (-(6 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * (ρ * P4))) := by
    rw [hρ]; simp only [hsi, Fin.sum_univ_three]; ring
  -- everything together
  set D1 := j1 A B p n R z T
  set D2 := j2 A B p n R z T
  set D3 := j3 A B p n R z T
  have E1 : |rp * (j0 A B p n R (z + 1) (T + 1) - (j0 A B p n R z T + 1 * D1 + D2 / 2 + 1 * D3 / 6))| ≤ κ * C0 * E := by
    rw [abs_mul, mul_assoc]; refine mul_le_mul hR.up (Zp.trans (mul_le_mul_of_nonneg_left ?_ c0)) (abs_nonneg _) hκ
    unfold er; linarith
  have E2 : |rm * (j0 A B p n R (z + -1) (T + -1) - (j0 A B p n R z T + -1 * D1 + D2 / 2 + -1 * D3 / 6))| ≤ κ * C0 * E := by
    rw [abs_mul, mul_assoc]; refine mul_le_mul hR.dn (Zm.trans (mul_le_mul_of_nonneg_left ?_ c0)) (abs_nonneg _) hκ
    unfold er; linarith
  have E3 : |∑ i, ((jd α p (Sz (ρ + 2 * a i + 1) z r b) (z * r) s + jd α p (Sz (ρ - 2 * a i + 1) z r b) (z * r) s - 2 * jd α p (Sz ρ z r b) (z * r) s) - si i)| ≤ 3 * (A * k1 + B * k2) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => side i).trans (le_of_eq ?_))
    simp; ring
  have E4 : |(rp - rm - 2 * α / z) * (D1 - 2 * p * A * r * I0 α (z * r) (p + 1) s P1 P2)| ≤ κ * C1 * E := by
    rw [abs_mul]
    have hD : D1 = A * (-(2 * p) * ((z - r * s) * P1)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(2 * (p + 2)) * ((z - r * s) * P3)) + 2 * z * P2) := by
      simp only [D1, j1, p1]; rw [show p + 2 + 1 = p + 3 by ring]
    rw [hD]
    refine (mul_le_mul hR.d1 J1 (abs_nonneg _) (by positivity)).trans ?_
    calc _ = κ * C1 * ((z ^ 2)⁻¹ * P1 + P2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have E5 : |(rp + rm - 2) * (D2 / 2)| ≤ κ * C2 * E := by
    rw [abs_mul, abs_div, abs_two]
    have hD : D2 = A * (-(2 * p) * P1 + 4 * p * (p + 1) * (T ^ 2 * P2)) + B * R * (z ^ 2 * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * (T ^ 2 * P4)) + 4 * z * (-(2 * (p + 2)) * (T * P3)) + 2 * P2) := by
      simp only [D2, j2, p1, p2]; rw [show p + 2 + 1 = p + 3 by ring, show p + 2 + 2 = p + 4 by ring]
    rw [hD]
    refine (mul_le_mul hR.d2 (div_le_div_of_nonneg_right J2 two_pos.le) (by positivity) (by positivity)).trans ?_
    calc _ = κ * C2 * ((z ^ 2)⁻¹ * P1 + P2) / 2 := by field_simp
      _ ≤ κ * C2 * E / 2 := by gcongr; linarith
      _ ≤ _ := by have : 0 ≤ κ * C2 * E := by positivity
                  linarith
  have E6 : |(rp - rm) / 6 * (D3 + A * p * (p + 1) * (12 - 8 * (p + 2)) * r * I0 α (z * r) (p + 2) s P2 P3 + 8 * A * p * (p + 1) * (p + 2) * r * (ρ + b) * I0 α (z * r) (p + 3) s P3 P4
      + (8 * A * p * (p + 1) * (p + 2) - 12 * (p + 2) * B) * r ^ 3 * I1 α (z * r) (p + 3) s P3 P4)| ≤ κ * C3 * E := by
    rw [abs_mul, abs_div]
    have hD : D3 = A * (12 * p * (p + 1) * ((z - r * s) * P2) - 8 * p * (p + 1) * (p + 2) * ((z - r * s) ^ 3 * P3))
        + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (12 * (p + 2) * (p + 3) * ((z - r * s) * P4) - 8 * (p + 2) * (p + 3) * (p + 4) * ((z - r * s) ^ 3 * P5))
          + 6 * z * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * ((z - r * s) ^ 2 * P4)) + 6 * (-(2 * (p + 2)) * ((z - r * s) * P3))) := by
      simp only [D3, j3, p1, p2, p3]
      rw [show p + 2 + 1 = p + 3 by ring, show p + 2 + 2 = p + 4 by ring, show p + 2 + 3 = p + 5 by ring]
    rw [hD]
    refine (mul_le_mul (div_le_div_of_nonneg_right hR.df (abs_nonneg _)) J3 (abs_nonneg _) (by positivity)).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
    calc _ = κ * C3 * (P2 + z ^ 2 * R * P4) / 6 := by rw [hRr]; field_simp
      _ ≤ κ * C3 * E / 6 := by gcongr; linarith
      _ ≤ _ := by have : 0 ≤ κ * C3 * E := by positivity
                  linarith
  have tot : dop (fun S w => jd α p S w s) rp rm b a z r + uu α p rp rm b ρ z r (Sz ρ z r b) (z * r) s
      - (4 * (p - 1 - α) * jd α (p + 1) (Sz ρ z r b) (z * r) s - 4 * b * jd α (p + 2) (Sz ρ z r b) (z * r) s)
      = rp * (j0 A B p n R (z + 1) (T + 1) - (j0 A B p n R z T + 1 * D1 + D2 / 2 + 1 * D3 / 6))
        + rm * (j0 A B p n R (z + -1) (T + -1) - (j0 A B p n R z T + -1 * D1 + D2 / 2 + -1 * D3 / 6))
        + ∑ i, ((jd α p (Sz (ρ + 2 * a i + 1) z r b) (z * r) s + jd α p (Sz (ρ - 2 * a i + 1) z r b) (z * r) s - 2 * jd α p (Sz ρ z r b) (z * r) s) - si i)
        + (rp - rm - 2 * α / z) * (D1 - 2 * p * A * r * I0 α (z * r) (p + 1) s P1 P2) + (rp + rm - 2) * (D2 / 2)
        + (rp - rm) / 6 * (D3 + A * p * (p + 1) * (12 - 8 * (p + 2)) * r * I0 α (z * r) (p + 2) s P2 P3 + 8 * A * p * (p + 1) * (p + 2) * r * (ρ + b) * I0 α (z * r) (p + 3) s P3 P4
          + (8 * A * p * (p + 1) * (p + 2) - 12 * (p + 2) * B) * r ^ 3 * I1 α (z * r) (p + 3) s P3 P4) := by
    have hm : 4 * (p - 1 - α) * jd α (p + 1) (Sz ρ z r b) (z * r) s - 4 * b * jd α (p + 2) (Sz ρ z r b) (z * r) s
        = 4 * (p - 1 - α) * (p * A * P1 + (p + 2) * B * ((z * r) ^ 2 * (1 - s ^ 2)) * P3) - 4 * b * (p * (p + 1) * A * P2 + (p + 2) * (p + 3) * B * ((z * r) ^ 2 * (1 - s ^ 2)) * P4) := by
      unfold jd
      rw [show p + 2 = p + 1 + 1 by ring, Ap_one α (by linarith : 0 < p + 1), Bp_one (by linarith : 0 < p + 1), Ap_one α hp, Bp_one hp, qe, qe, qe, qe]
      rw [show p + 1 + 1 + 2 = p + 4 by ring, show p + 1 + 2 = p + 3 by ring, show p + 1 + 1 = p + 2 by ring]
      ring
    have hz1 : jd α p (Sz ρ (z + 1) r b) ((z + 1) * r) s = j0 A B p n R (z + 1) (T + 1) := by rw [jd_eq]; congr 1; rw [hT]; ring
    have hz2 : jd α p (Sz ρ (z - 1) r b) ((z - 1) * r) s = j0 A B p n R (z + -1) (T + -1) := by rw [jd_eq, sub_eq_add_neg z 1]; congr 1; rw [hT]; ring
    have hz0 : jd α p (Sz ρ z r b) (z * r) s = j0 A B p n R z T := jd_eq _ _ _ _ _ _ _
    rw [hm, ← M, Finset.sum_sub_distrib, sum_si]
    have hD1 : D1 = A * (-(2 * p) * ((z - r * s) * P1)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(2 * (p + 2)) * ((z - r * s) * P3)) + 2 * z * P2) := by
      simp only [D1, j1, p1]; rw [show p + 2 + 1 = p + 3 by ring]
    have hD2 : D2 = A * (-(2 * p) * P1 + 4 * p * (p + 1) * ((z - r * s) ^ 2 * P2)) + B * (r ^ 2 * (1 - s ^ 2)) * (z ^ 2 * (-(2 * (p + 2)) * P3 + 4 * (p + 2) * (p + 3) * ((z - r * s) ^ 2 * P4)) + 4 * z * (-(2 * (p + 2)) * ((z - r * s) * P3)) + 2 * P2) := by
      simp only [D2, j2, p1, p2]; rw [show p + 2 + 1 = p + 3 by ring, show p + 2 + 2 = p + 4 by ring]
    rw [← hD1, ← hD2]
    unfold dop uu
    rw [← hρ, qe, qe, qe, qe]
    dsimp only
    rw [hz1, hz2, hz0]
    ring
  rw [tot, qe, qe, qe]
  have hE' : P2 + (z * r) ^ 2 * (1 - s ^ 2) * P4 + (z ^ 2)⁻¹ * P1 = E := by rw [hE, hRr]; ring
  rw [hE']
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add E1 E2)) E3)) E4)) E5)) E6).trans (le_of_eq ?_))
  ring

end Light
