module

public import DSTriviality.LightRat

/-!
# The barrier

`barrier`: a function `UU` between `0` and a small multiple of the comparison function, to which minus the lattice operator gives something larger than all the errors.
-/

@[expose] public section

open Filter Topology MeasureTheory

set_option maxHeartbeats 1000000

namespace Light

/-- The lattice operator on functions of `ρ` and the height. -/
noncomputable def opr (α : ℝ) (g : ℝ → ℤ → ℝ) (a : Fin 3 → ℝ) (k : ℤ) : ℝ :=
  rup α k * (g (∑ i, a i ^ 2) (k + 1) - g (∑ i, a i ^ 2) k) + rdn α k * (g (∑ i, a i ^ 2) (k - 1) - g (∑ i, a i ^ 2) k)
    + ∑ i, (g (∑ i, a i ^ 2 + 2 * a i + 1) k + g (∑ i, a i ^ 2 - 2 * a i + 1) k - 2 * g (∑ i, a i ^ 2) k)

lemma opr_dop (α : ℝ) (g : ℝ → ℝ → ℝ) (r b : ℝ) (a : Fin 3 → ℝ) (k : ℤ) : opr α (fun ρ k => g (Sz ρ k r b) (k * r)) a k = dop g (rup α k) (rdn α k) b a k r := by
  unfold opr dop; push_cast; rfl

lemma opr_lin (α c d e : ℝ) (g h l : ℝ → ℤ → ℝ) (a : Fin 3 → ℝ) (k : ℤ) : opr α (fun ρ k => c * g ρ k + d * h ρ k + e * l ρ k) a k = c * opr α g a k + d * opr α h a k + e * opr α l a k := by
  unfold opr
  simp only [Fin.sum_univ_three]; ring

/-- First differences. -/
lemma pw_diff {n q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) {t s : ℝ} (ht : 1 ≤ |t|) (hs : |s| ≤ 1) : |pw n q (t + s) - pw n q t| ≤ cq q * (4 + 2 ^ (q + 2)) * (|t| * pw n (q + 1) t) := by
  have n0 : 0 < n := by linarith
  have h := pw_step hn hq t hs
  have c0 := cq_pos hq
  have P := pw_pos n0 (q + 1) t
  have P' := pw_pos n0 (q + 2) t
  have m := pw_mul n0 (q + 1) t
  rw [show q + 1 + 1 = q + 2 by ring] at m
  have t0 : 0 < |t| := by linarith
  have le2 : pw n (q + 2) t ≤ pw n (q + 1) t := by rw [← m]; nlinarith [sq_nonneg t]
  have b1 : |p1 n q t| ≤ cq q * (|t| * pw n (q + 1) t) := by
    unfold p1; rw [abs_mul, abs_neg, abs_mul t, abs_of_pos P, abs_of_pos (by linarith : 0 < 2 * q)]; gcongr; exact (cq_ge hq).1
  have b2 : |p2 n q t| ≤ cq q * (|t| * pw n (q + 1) t) := (p2_bd n0 hq t).trans (by gcongr; exact le_mul_of_one_le_left P.le ht)
  have b3 : |p3 n q t| ≤ cq q * (|t| * pw n (q + 1) t) := (p3_bd n0 hq t).trans (by gcongr)
  have b4 : cq q * 2 ^ (q + 2) * pw n (q + 2) t ≤ cq q * 2 ^ (q + 2) * (|t| * pw n (q + 1) t) := by
    gcongr; exact le2.trans (le_mul_of_one_le_left P.le ht)
  set X := cq q * (|t| * pw n (q + 1) t) with hX
  have X0 : 0 < X := by positivity
  have s1 : |s * p1 n q t| ≤ X := by rw [abs_mul]; nlinarith [abs_nonneg (p1 n q t)]
  have s2 : |s ^ 2 / 2 * p2 n q t| ≤ X := by
    rw [abs_mul]
    have : |s ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; have := abs_le.1 hs; nlinarith
    nlinarith [abs_nonneg (p2 n q t), abs_nonneg (s ^ 2 / 2)]
  have s3 : |s ^ 3 / 6 * p3 n q t| ≤ X := by
    rw [abs_mul]
    have : |s ^ 3 / 6| ≤ 1 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]; have := pow_le_one₀ (n := 3) (abs_nonneg s) hs; linarith
    nlinarith [abs_nonneg (p3 n q t), abs_nonneg (s ^ 3 / 6)]
  have e : cq q * (4 + 2 ^ (q + 2)) * (|t| * pw n (q + 1) t) = 4 * X + cq q * 2 ^ (q + 2) * (|t| * pw n (q + 1) t) := by rw [hX]; ring
  rw [e]
  rw [abs_le] at h s1 s2 s3 ⊢
  constructor <;> linarith [h.1, h.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

/-- Second differences. -/
lemma pw_diff2 {n q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) (t : ℝ) : |pw n q (t + 1) + pw n q (t - 1) - 2 * pw n q t| ≤ cq q * (4 + 2 * 2 ^ (q + 2)) * pw n (q + 1) t := by
  have n0 : 0 < n := by linarith
  have h := i_step hq hn t
  have c0 := cq_pos hq
  have P := pw_pos n0 (q + 1) t
  have P' := pw_pos n0 (q + 2) t
  have m := pw_mul n0 (q + 1) t
  rw [show q + 1 + 1 = q + 2 by ring] at m
  have le2 : pw n (q + 2) t ≤ pw n (q + 1) t := by rw [← m]; nlinarith [sq_nonneg t]
  have b2 := p2_bd n0 hq t
  have b4 : 2 * (cq q * 2 ^ (q + 2)) * pw n (q + 2) t ≤ 2 * (cq q * 2 ^ (q + 2)) * pw n (q + 1) t := by gcongr
  have X0 : 0 < cq q * pw n (q + 1) t := by positivity
  rw [abs_le] at h b2 ⊢
  constructor <;> nlinarith [h.1, h.2, b2.1, b2.2]

/-- The correction term. -/
noncomputable def VV (α β r b ρ : ℝ) (k : ℤ) : ℝ := om α β k * Sz ρ k r b ^ (-(2 + α))

lemma Sz_ge {ρ z r b : ℝ} (hρ : 0 ≤ ρ) : b ≤ Sz ρ z r b ∧ z ^ 2 ≤ Sz ρ z r b - b := by unfold Sz; constructor <;> nlinarith [sq_nonneg z, sq_nonneg r]

/-- The lattice operator on the correction term. -/
lemma VV_op {α β τ : ℝ} (hα : -(1 / 2) < α) (hβ : 0 < β) (hγ : 0 ≤ β - 2 * α) (hτ : β - 2 * α + 1 = 2 - 2 * τ) (_hτ1 : τ ≤ 1) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (b : ℝ) (a : Fin 3 → ℝ) (k : ℤ) (r : ℝ), 2 ≤ b → 1 ≤ k →
    c * (((k : ℝ) ^ 2)⁻¹ * Sz (∑ i, a i ^ 2) k r b ^ (-(2 + α))) - C * Sz (∑ i, a i ^ 2) k r b ^ (-(2 + α + τ)) ≤ -opr α (VV α β r b) a k := by
  obtain ⟨κ, κ1, hκ⟩ := rat_ok α
  obtain ⟨C, C0, hC⟩ := om_bd hβ hγ
  have q0 : 0 < 2 + α := by linarith
  set c1 := cq (2 + α) * (4 + 2 ^ (2 + α + 2))
  set c2 := cq (2 + α) * (4 + 2 * 2 ^ (2 + α + 2))
  have cq0 := cq_pos q0
  have c10 : 0 < c1 := by positivity
  have c20 : 0 < c2 := by positivity
  refine ⟨min 1 β, C * (4 * c2 + 4 * κ * c1), lt_min one_pos hβ, by positivity, fun b a k r hb hk => ?_⟩
  obtain ⟨o1, o2, o3, o4⟩ := hC k hk
  have R := hκ k hk
  set ρ := ∑ i, a i ^ 2 with hρ
  have ρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  set z : ℝ := (k : ℝ) with hz
  set S := Sz ρ z r b with hS
  obtain ⟨S1, S2⟩ := Sz_ge (z := z) (r := r) (b := b) ρ0
  rw [← hS] at S1 S2
  have S0 : 0 < S := by linarith
  set q := 2 + α with hq
  set G : ℝ := S ^ (-q) with hG
  set H : ℝ := S ^ (-(q + 1)) with hH
  have H0 : 0 < H := Real.rpow_pos_of_pos S0 _
  have G0 : 0 < G := Real.rpow_pos_of_pos S0 _
  -- the direction z
  set n := S - z ^ 2 with hn
  have n2 : 2 ≤ n := by linarith
  have gz : ∀ s : ℝ, Sz ρ (z + s) r b ^ (-q) = pw n q (z + s) := fun s => by unfold pw; congr 1; rw [hn, hS]; unfold Sz; ring
  have g0 : G = pw n q z := by unfold pw; rw [hG, hn]; congr 1; ring
  have h0 : H = pw n (q + 1) z := by unfold pw; rw [hH, hn]; congr 1; ring
  have az : |z| = z := abs_of_pos k0
  set Gp := Sz ρ (z + 1) r b ^ (-q) with hGp
  set Gm := Sz ρ (z - 1) r b ^ (-q) with hGm
  have d1 : |Gp - G| ≤ c1 * (z * H) := by
    have := pw_diff n2 q0 (t := z) (s := 1) (by rw [az]; exact k1) (by simp)
    rwa [← gz, ← g0, ← h0, az] at this
  have d2 : |Gm - G| ≤ c1 * (z * H) := by
    have := pw_diff n2 q0 (t := z) (s := -1) (by rw [az]; exact k1) (by simp)
    rwa [← gz, ← g0, ← h0, az, ← sub_eq_add_neg] at this
  have d3 : |Gp + Gm - 2 * G| ≤ c2 * H := by
    have := pw_diff2 n2 q0 z
    have e1 := gz (-1)
    rw [← sub_eq_add_neg] at e1
    rwa [← gz, ← e1, ← g0, ← h0] at this
  have d4 : ∀ i, |Sz (ρ + 2 * a i + 1) z r b ^ (-q) + Sz (ρ - 2 * a i + 1) z r b ^ (-q) - 2 * G| ≤ c2 * H := fun i => by
    set m := S - a i ^ 2 with hm
    have m2 : 2 ≤ m := by have := rho_nn a i; rw [hm, hS]; unfold Sz; nlinarith [sq_nonneg z, sq_nonneg r]
    have := pw_diff2 m2 q0 (a i)
    have e1 : pw m q (a i + 1) = Sz (ρ + 2 * a i + 1) z r b ^ (-q) := by unfold pw; congr 1; rw [hm, hS]; unfold Sz; ring
    have e2 : pw m q (a i - 1) = Sz (ρ - 2 * a i + 1) z r b ^ (-q) := by unfold pw; congr 1; rw [hm, hS]; unfold Sz; ring
    have e3 : pw m q (a i) = G := by unfold pw; rw [hG, hm]; congr 1; ring
    have e4 : pw m (q + 1) (a i) = H := by unfold pw; rw [hH, hm]; congr 1; ring
    rwa [e1, e2, e3, e4] at this
  set o := om α β k
  set rp := rup α k
  set rm := rdn α k
  set γ := β - 2 * α
  have zγ : z ^ (γ + 1) = z ^ γ * z := by rw [Real.rpow_add k0, Real.rpow_one]
  have zp : 0 < z ^ γ := Real.rpow_pos_of_pos k0 _
  -- the target
  set X := z ^ (γ + 1) * H with hX
  have X0 : 0 < X := by positivity
  have Xle : X ≤ S ^ (-(q + τ)) := by
    have : z ^ (γ + 1) ≤ S ^ (1 - τ) := by
      calc z ^ (γ + 1) = (z ^ (2:ℝ)) ^ (1 - τ) := by rw [← Real.rpow_mul k0.le, hτ]; congr 1; ring
        _ ≤ _ := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          rw [Real.rpow_two]; linarith
    calc X ≤ S ^ (1 - τ) * H := mul_le_mul_of_nonneg_right this H0.le
      _ = _ := by rw [hH, ← Real.rpow_add S0]; congr 1; ring
  have r1 : |rp - 1| ≤ κ / z := by
    have a1 := R.df; have a2 := R.d2
    have : κ / z ^ 2 ≤ κ / z := by gcongr; nlinarith
    rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have r2 : |rm - 1| ≤ κ / z := by
    have a1 := R.df; have a2 := R.d2
    have : κ / z ^ 2 ≤ κ / z := by gcongr; nlinarith
    rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have cr : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have t1 : |o * (Gp + Gm - 2 * G)| ≤ C * c2 * X := (cr o1 d3).trans (le_of_eq (by rw [hX]; ring))
  have t2 : |o * ((rp - 1) * (Gp - G))| ≤ C * κ * c1 * X := (cr o1 (cr r1 d1)).trans (le_of_eq (by rw [hX]; field_simp))
  have t3 : |o * ((rm - 1) * (Gm - G))| ≤ C * κ * c1 * X := (cr o1 (cr r2 d2)).trans (le_of_eq (by rw [hX]; field_simp))
  have t4 : |rp * ((om α β (k + 1) - o) * (Gp - G))| ≤ C * κ * c1 * X := (cr R.up (cr o2 d1)).trans (le_of_eq (by rw [hX, zγ]; ring))
  have t5 : |rm * ((om α β (k - 1) - o) * (Gm - G))| ≤ C * κ * c1 * X := by
    by_cases kn : k = 1
    · have : rm = 0 := by simp only [rm, rdn, kn, ite_true]
      rw [this, zero_mul, abs_zero]; positivity
    · exact (cr R.dn (cr (o3 kn) d2)).trans (le_of_eq (by rw [hX, zγ]; ring))
  have t6 : ∀ i, |o * (Sz (ρ + 2 * a i + 1) z r b ^ (-q) + Sz (ρ - 2 * a i + 1) z r b ^ (-q) - 2 * G)| ≤ C * c2 * X := fun i => (cr o1 (d4 i)).trans (le_of_eq (by rw [hX]; ring))
  have e : opr α (VV α β r b) a k = G * (rp * (om α β (k + 1) - o) + rm * (om α β (k - 1) - o))
      + (o * (Gp + Gm - 2 * G) + o * ((rp - 1) * (Gp - G)) + o * ((rm - 1) * (Gm - G)) + rp * ((om α β (k + 1) - o) * (Gp - G)) + rm * ((om α β (k - 1) - o) * (Gm - G))
        + (o * (Sz (ρ + 2 * a 0 + 1) z r b ^ (-q) + Sz (ρ - 2 * a 0 + 1) z r b ^ (-q) - 2 * G) + o * (Sz (ρ + 2 * a 1 + 1) z r b ^ (-q) + Sz (ρ - 2 * a 1 + 1) z r b ^ (-q) - 2 * G)
          + o * (Sz (ρ + 2 * a 2 + 1) z r b ^ (-q) + Sz (ρ - 2 * a 2 + 1) z r b ^ (-q) - 2 * G))) := by
    unfold opr VV
    rw [← hρ, Fin.sum_univ_three]
    push_cast
    rw [← hz]
    simp only [rp, rm, o, hGp, hGm, hG, hS]
    ring
  rw [e]
  have main : min 1 β * ((z ^ 2)⁻¹ * G) ≤ -(G * (rp * (om α β (k + 1) - o) + rm * (om α β (k - 1) - o))) := by nlinarith
  have CX : C * (4 * c2 + 4 * κ * c1) * X ≤ C * (4 * c2 + 4 * κ * c1) * S ^ (-(q + τ)) := by gcongr
  have b0 := t6 0; have b1 := t6 1; have b2 := t6 2
  rw [abs_le] at t1 t2 t3 t4 t5 b0 b1 b2
  linarith [t1.2, t2.2, t3.2, t4.2, t5.2, b0.2, b1.2, b2.2]

/-! ### Comparison of the integrals -/

section
variable {α ρ z r b : ℝ}

lemma pos_all (hρ : 0 ≤ ρ) (hb : 2 ≤ b) : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < Sz ρ z r b - 2 * (z * r) * s := fun s hs => Sz_pos hρ (by linarith) hs

lemma EL_cont (hρ : 0 ≤ ρ) (hb : 2 ≤ b) (q : ℝ) : ContinuousOn (fun s => qp (Sz ρ z r b) (z * r) q s + (z * r) ^ 2 * (1 - s ^ 2) * qp (Sz ρ z r b) (z * r) (q + 2) s) (Set.Icc (-1) 1) :=
  (qp_cont (pos_all hρ hb) q).add ((by fun_prop : ContinuousOn (fun s : ℝ => (z * r) ^ 2 * (1 - s ^ 2)) _).mul (qp_cont (pos_all hρ hb) (q + 2)))

lemma qp_pos' (hρ : 0 ≤ ρ) (hb : 2 ≤ b) (q : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1:ℝ) 1) : 0 < qp (Sz ρ z r b) (z * r) q s := Real.rpow_pos_of_pos (pos_all hρ hb s hs) _

lemma one_sub_nn {s : ℝ} (hs : s ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]

lemma FL_EL (hα : -(1 / 2) < α) (hρ : 0 ≤ ρ) (hb : 2 ≤ b) {p : ℝ} (hp : 0 < p) :
    min (Ap α p) (Bp p) * EL α p (Sz ρ z r b) (z * r) ≤ FL α p (Sz ρ z r b) (z * r) ∧ FL α p (Sz ρ z r b) (z * r) ≤ (Ap α p + Bp p) * EL α p (Sz ρ z r b) (z * r) := by
  have A0 := Ap_nn hα hp
  have B0 := Bp_nn hp
  have α1 : -1 < α := by linarith
  have c1 := EL_cont (z := z) (r := r) hρ hb p
  have c2 : ContinuousOn (jd α p (Sz ρ z r b) (z * r)) _ := jd_cont (pos_all hρ hb)
  unfold FL EL
  rw [← avs_mul, ← avs_mul]
  constructor
  · refine avs_mono α1 (continuousOn_const.mul c1) c2 fun s hs => ?_
    have p1 := qp_pos' (z := z) (r := r) hρ hb p hs
    have p2 : 0 ≤ (z * r) ^ 2 * (1 - s ^ 2) * qp (Sz ρ z r b) (z * r) (p + 2) s := mul_nonneg (mul_nonneg (sq_nonneg _) (one_sub_nn hs)) (qp_pos' hρ hb _ hs).le
    unfold jd; rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) p1.le) (mul_le_mul_of_nonneg_right (min_le_right _ _) p2)
  · refine avs_mono α1 c2 (continuousOn_const.mul c1) fun s hs => ?_
    have p1 := qp_pos' (z := z) (r := r) hρ hb p hs
    have p2 : 0 ≤ (z * r) ^ 2 * (1 - s ^ 2) * qp (Sz ρ z r b) (z * r) (p + 2) s := mul_nonneg (mul_nonneg (sq_nonneg _) (one_sub_nn hs)) (qp_pos' hρ hb _ hs).le
    unfold jd; rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) p1.le) (mul_le_mul_of_nonneg_right (by linarith) p2)

lemma EL_nn (hα : -1 < α) (hρ : 0 ≤ ρ) (hb : 2 ≤ b) (q : ℝ) : 0 ≤ EL α q (Sz ρ z r b) (z * r) := by
  have := avs_mono hα (g := fun _ => (0:ℝ)) continuousOn_const (EL_cont (z := z) (r := r) hρ hb q) fun _s hs =>
    add_nonneg (qp_pos' hρ hb _ hs).le (mul_nonneg (mul_nonneg (sq_nonneg _) (one_sub_nn hs)) (qp_pos' hρ hb _ hs).le)
  rwa [avs_const, zero_mul] at this

lemma Q_ge (hρ : 0 ≤ ρ) {s : ℝ} (hs : s ∈ Set.Icc (-1:ℝ) 1) : b ≤ Sz ρ z r b - 2 * (z * r) * s := by
  rw [Sz_eq]; have := one_sub_nn hs; nlinarith [sq_nonneg (z - r * s), mul_nonneg (sq_nonneg r) this]

lemma qp_tau (hρ : 0 ≤ ρ) (hb : 2 ≤ b) {τ : ℝ} (hτ : 0 ≤ τ) (q : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1:ℝ) 1) : qp (Sz ρ z r b) (z * r) (q + τ) s ≤ b ^ (-τ) * qp (Sz ρ z r b) (z * r) q s := by
  have p := pos_all (z := z) (r := r) hρ hb s hs
  unfold qp
  rw [show -(q + τ) = -τ + -q by ring, Real.rpow_add p]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) (Q_ge hρ hs) (by linarith)) (Real.rpow_nonneg p.le _)

lemma EL_tau (hα : -1 < α) (hρ : 0 ≤ ρ) (hb : 2 ≤ b) {τ : ℝ} (hτ : 0 ≤ τ) (q : ℝ) : EL α (q + τ) (Sz ρ z r b) (z * r) ≤ b ^ (-τ) * EL α q (Sz ρ z r b) (z * r) := by
  unfold EL
  rw [← avs_mul]
  refine avs_mono hα (EL_cont hρ hb _) (continuousOn_const.mul (EL_cont hρ hb q)) fun s hs => ?_
  have a := qp_tau (z := z) (r := r) hρ hb hτ q hs
  have c := qp_tau (z := z) (r := r) hρ hb hτ (q + 2) hs
  rw [show q + 2 + τ = q + τ + 2 by ring] at c
  have k : 0 ≤ (z * r) ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg _) (one_sub_nn hs)
  nlinarith [mul_le_mul_of_nonneg_left c k]

lemma PL_EL (hα : -1 < α) (hρ : 0 ≤ ρ) (hb : 2 ≤ b) (q : ℝ) : PL α q (Sz ρ z r b) (z * r) ≤ EL α q (Sz ρ z r b) (z * r) :=
  avs_mono hα (qp_cont (pos_all hρ hb) q) (EL_cont hρ hb q) fun s hs => le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg _) (one_sub_nn hs)) (qp_pos' hρ hb _ hs).le)

lemma PL_low (hα : -1 < α) (hρ : 0 ≤ ρ) (hb : 2 ≤ b) {q : ℝ} (hq : 0 < q) : tw α * 2 ^ (-q) * Sz ρ z r b ^ (-q) ≤ PL α q (Sz ρ z r b) (z * r) := by
  have S0 : 0 < Sz ρ z r b := by have := (Sz_ge (z := z) (r := r) (b := b) hρ).1; linarith
  have := avs_mono hα (g := fun _ => (2 * Sz ρ z r b) ^ (-q)) continuousOn_const (qp_cont (pos_all (z := z) (r := r) hρ hb) q) fun s hs => by
    refine Real.rpow_le_rpow_of_nonpos (pos_all hρ hb s hs) ?_ (by linarith)
    unfold Sz
    nlinarith [sq_nonneg (z + r * s), mul_nonneg (sq_nonneg r) (one_sub_nn hs), sq_nonneg z]
  rw [avs_const, Real.mul_rpow two_pos.le S0.le] at this
  unfold PL; linarith

/-- Near the wall. -/
lemma PL_wall (hα : -1 < α) (hρ : 0 ≤ ρ) (hb : 2 ≤ b) (hz : 1 ≤ z) {q : ℝ} (hq : 0 < q) :
    (z ^ 2)⁻¹ * PL α q (Sz ρ z r b) (z * r) ≤ tw α * 3 ^ q * ((z ^ 2)⁻¹ * Sz ρ z r b ^ (-q)) + 4 * PL α (q + 1) (Sz ρ z r b) (z * r) := by
  have S0 : 0 < Sz ρ z r b := by have := (Sz_ge (z := z) (r := r) (b := b) hρ).1; linarith
  have c1 := qp_cont (pos_all (z := z) (r := r) hρ hb) q
  have c2 := qp_cont (pos_all (z := z) (r := r) hρ hb) (q + 1)
  have zi : 0 < (z ^ 2)⁻¹ := by positivity
  have Sq : 0 < Sz ρ z r b ^ (-q) := Real.rpow_pos_of_pos S0 _
  have key := avs_mono hα (g := fun s => (z ^ 2)⁻¹ * qp (Sz ρ z r b) (z * r) q s) (h := fun s => 3 ^ q * ((z ^ 2)⁻¹ * Sz ρ z r b ^ (-q)) + 4 * qp (Sz ρ z r b) (z * r) (q + 1) s)
    (continuousOn_const.mul c1) (continuousOn_const.add (continuousOn_const.mul c2)) fun s hs => by
      have p := pos_all (z := z) (r := r) hρ hb s hs
      have P1 := qp_pos' (z := z) (r := r) hρ hb (q + 1) hs
      set Q := Sz ρ z r b - 2 * (z * r) * s with hQ
      have m : qp (Sz ρ z r b) (z * r) q s = Q * qp (Sz ρ z r b) (z * r) (q + 1) s := by
        unfold qp; rw [← hQ, show -q = 1 + -(q + 1) by ring, Real.rpow_add p, Real.rpow_one]
      rcases le_total Q (4 * z ^ 2) with h | h
      · have : (z ^ 2)⁻¹ * qp (Sz ρ z r b) (z * r) q s ≤ 4 * qp (Sz ρ z r b) (z * r) (q + 1) s := by
          rw [m, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ P1.le
          rw [inv_mul_le_iff₀ (by positivity)]; linarith
        have : 0 ≤ 3 ^ q * ((z ^ 2)⁻¹ * Sz ρ z r b ^ (-q)) := by positivity
        linarith
      · have h3 : Sz ρ z r b / 3 ≤ Q := by
          have e := Sz_eq ρ z r b s
          rw [← hQ] at e
          have R0 := mul_nonneg (sq_nonneg r) (one_sub_nn hs)
          have : Sz ρ z r b = ρ + z ^ 2 + r ^ 2 * (1 - s ^ 2) + (r * s) ^ 2 + b := by unfold Sz; ring
          nlinarith [sq_nonneg (z + (z - r * s)), sq_nonneg (z - r * s)]
        have : qp (Sz ρ z r b) (z * r) q s ≤ 3 ^ q * Sz ρ z r b ^ (-q) := by
          calc _ ≤ (Sz ρ z r b / 3) ^ (-q) := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
            _ = _ := by rw [Real.div_rpow S0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
        have := mul_le_mul_of_nonneg_left this zi.le
        nlinarith
  rw [avs_mul] at key
  have e := avs_add hα (g := fun _ => 3 ^ q * ((z ^ 2)⁻¹ * Sz ρ z r b ^ (-q))) (h := fun s => 4 * qp (Sz ρ z r b) (z * r) (q + 1) s) continuousOn_const (continuousOn_const.mul c2)
  rw [e, avs_const, avs_mul] at key
  unfold PL; linarith

end

/-- The barrier. -/
noncomputable def UU (α β τ K A b r ρ : ℝ) (k : ℤ) : ℝ := K * b ^ (-τ) * FL α (1 + α) (Sz ρ k r b) (k * r) + -A * FL α (1 + α + τ) (Sz ρ k r b) (k * r) + 1 * VV α β r b ρ k

set_option maxHeartbeats 8000000 in
/-- **The barrier.**  The comparison function `FL α (1 + α)` solves the equation with the source `4 b FL α (3 + α)`, up to an error which `UU` dominates. -/
theorem barrier {α : ℝ} (hα : -(1 / 2) < α) : ∃ β τ K A b0 C c : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ 0 < K ∧ 2 ≤ b0 ∧ 0 ≤ C ∧ 0 < c ∧ ∀ (b : ℝ) (a : Fin 3 → ℝ) (k : ℤ) (r : ℝ), b0 ≤ b → 1 ≤ k → 0 ≤ r →
    |opr α (fun ρ k => FL α (1 + α) (Sz ρ k r b) (k * r)) a k + 4 * b * FL α (3 + α) (Sz (∑ i, a i ^ 2) k r b) (k * r)| ≤ C * (EL α (3 + α) (Sz (∑ i, a i ^ 2) k r b) (k * r) + ((k : ℝ) ^ 2)⁻¹ * Sz (∑ i, a i ^ 2) k r b ^ (-(2 + α))) ∧
    c * (b ^ (1 - τ) * EL α (3 + α) (Sz (∑ i, a i ^ 2) k r b) (k * r) + ((k : ℝ) ^ 2)⁻¹ * Sz (∑ i, a i ^ 2) k r b ^ (-(2 + α)) + Sz (∑ i, a i ^ 2) k r b ^ (-(2 + α + τ))) ≤ -opr α (UU α β τ K A b r) a k ∧
    0 ≤ UU α β τ K A b r (∑ i, a i ^ 2) k ∧ UU α β τ K A b r (∑ i, a i ^ 2) k ≤ K * b ^ (-τ) * FL α (1 + α) (Sz (∑ i, a i ^ 2) k r b) (k * r) := by
  have α1 : -1 < α := by linarith
  set ν := α + 1 / 2 with hν
  have ν0 : 0 < ν := by linarith
  set τ := min 1 ν / 2 with hτ
  have τ0 : 0 < τ := by have : 0 < min 1 ν := lt_min one_pos ν0; positivity
  have τ1 : τ ≤ 1 / 2 := by have := min_le_left 1 ν; linarith
  have τν : τ ≤ ν / 2 := by have := min_le_right 1 ν; linarith
  set β := 2 * α + 1 - 2 * τ with hβ
  have β0 : 0 < β := by linarith
  have γ0 : 0 ≤ β - 2 * α := by linarith
  obtain ⟨κ, κ1, hκ⟩ := rat_ok α
  obtain ⟨C1, C10, h1⟩ := FL_op (p := 1 + α) (κ := κ) hα (by linarith) (by linarith)
  obtain ⟨C2, C20, h2⟩ := FL_op (p := 1 + α + τ) (κ := κ) hα (by linarith) (by linarith)
  obtain ⟨c3, C3, c30, C30, h3⟩ := VV_op hα β0 γ0 (by linarith : β - 2 * α + 1 = 2 - 2 * τ) (by linarith)
  obtain ⟨D, D0, hD⟩ := om_bd β0 γ0
  have t0 := tw_pos α1
  set m1 := min (Ap α (3 + α)) (Bp (3 + α)) with hm1
  have m10 : 0 < m1 := lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  set m2 := min (Ap α (2 + α + τ)) (Bp (2 + α + τ)) * (tw α * 2 ^ (-(2 + α + τ))) with hm2
  have m20 : 0 < m2 := by have := lt_min (Ap_nn hα (by linarith : 0 < 2 + α + τ)) (Bp_nn (by linarith : 0 < 2 + α + τ)); positivity
  set M3 := Ap α (3 + α + τ) + Bp (3 + α + τ)
  have M30 : 0 < M3 := add_pos (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  set M5 := Ap α (1 + α + τ) + Bp (1 + α + τ)
  have M50 : 0 < M5 := add_pos (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  set m5 := min (Ap α (1 + α)) (Bp (1 + α)) with hm5
  have m50 : 0 < m5 := lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  set W1 := tw α * 3 ^ (2 + α)
  set W2 := tw α * 3 ^ (2 + α + τ)
  have W10 : 0 < W1 := by positivity
  have W20 : 0 < W2 := by positivity
  set C1' := C1 * (5 + W1) with hC1'
  have C1p : 0 ≤ C1' := by positivity
  set C5 := 4 * M3 + 5 * C2 + C2 * W2 with hC5
  have C50 : 0 < C5 := by positivity
  set A := (C3 + 1) / (4 * τ * m2) with hA
  have A0 : 0 < A := by positivity
  set D' := D * (2 ^ (1 + α) / tw α) with hD'
  have D'0 : 0 ≤ D' := by positivity
  set K := (A * C5 + 1) / (2 * m1) + (A * M5 + D') / m5 with hK
  have K0 : 0 < K := by positivity
  have K1 : A * C5 + 1 ≤ 2 * m1 * K := by
    have : 0 ≤ (A * M5 + D') / m5 := by positivity
    have e : 2 * m1 * ((A * C5 + 1) / (2 * m1)) = A * C5 + 1 := by field_simp
    have h : 2 * m1 * K = 2 * m1 * ((A * C5 + 1) / (2 * m1)) + 2 * m1 * ((A * M5 + D') / m5) := by rw [hK]; ring
    rw [h, e]; exact le_add_of_nonneg_right (by positivity)
  have K2 : A * M5 + D' ≤ K * m5 := by
    have : 0 ≤ (A * C5 + 1) / (2 * m1) := by positivity
    have e : (A * M5 + D') / m5 * m5 = A * M5 + D' := by field_simp
    have h : K * m5 = (A * C5 + 1) / (2 * m1) * m5 + (A * M5 + D') / m5 * m5 := by rw [hK]; ring
    rw [h, e]; exact le_add_of_nonneg_left (by positivity)
  set X := 2 * (K * C1' + A * C5) / c3 with hX
  have X0 : 0 < X := by positivity
  refine ⟨β, τ, K, A, max 2 (max (C1' / (2 * m1)) (X ^ (1 / τ))), C1', min 1 (c3 / 2), τ0, τ1, K0, le_max_left _ _, C1p, lt_min one_pos (by positivity), fun b a k r hb hk hr => ?_⟩
  have b2 : 2 ≤ b := (le_max_left _ _).trans hb
  have b0 : 0 < b := by linarith
  have b3 : C1' ≤ 2 * m1 * b := by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hb; rwa [div_le_iff₀' (by positivity)] at this
  have b4 : X ≤ b ^ τ := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have := Real.rpow_le_rpow (by positivity) this τ0.le
    rwa [← Real.rpow_mul X0.le, one_div_mul_cancel τ0.ne', Real.rpow_one] at this
  set B := b ^ (-τ) with hB
  have B0 : 0 < B := Real.rpow_pos_of_pos b0 _
  have BX : B * (K * C1' + A * C5) ≤ c3 / 2 := by
    have : B * b ^ τ = 1 := by rw [hB, ← Real.rpow_add b0]; simp
    have h := mul_le_mul_of_nonneg_left b4 B0.le
    rw [this, hX] at h
    have e : B * (2 * (K * C1' + A * C5) / c3) = 2 * (B * (K * C1' + A * C5)) / c3 := by ring
    rw [e, div_le_one c30] at h; linarith
  have Bb : b ^ (1 - τ) = b * B := by rw [hB, sub_eq_add_neg, Real.rpow_add b0, Real.rpow_one]
  have R := hκ k hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have o1 := opr_dop α (FL α (1 + α)) r b a k
  have o2 := opr_dop α (FL α (1 + α + τ)) r b a k
  have g1 := h1 b a k r _ _ b2 k1 hr R
  have g2 := h2 b a k r _ _ b2 k1 hr R
  have g3 := h3 b a k r b2 hk
  rw [← o1] at g1
  rw [← o2] at g2
  set ρ := ∑ i, a i ^ 2 with hρ
  have ρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set S := Sz ρ k r b with hS
  obtain ⟨S1, S2⟩ := Sz_ge (z := (k : ℝ)) (r := r) (b := b) ρ0
  rw [← hS] at S1 S2
  have S0 : 0 < S := by linarith
  set w := (k : ℝ) * r with hw
  set e := EL α (3 + α) S w with he
  have e0 : 0 ≤ e := EL_nn α1 ρ0 b2 _
  set g := ((k : ℝ) ^ 2)⁻¹ * S ^ (-(2 + α)) with hg
  have g0 : 0 < g := by have := Real.rpow_pos_of_pos S0 (-(2 + α)); positivity
  set t := S ^ (-(2 + α + τ)) with ht
  have t00 : 0 < t := Real.rpow_pos_of_pos S0 _
  have Sτ : ∀ q, S ^ (-(q + τ)) ≤ B * S ^ (-q) := fun q => by
    rw [show -(q + τ) = -τ + -q by ring, Real.rpow_add S0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos b0 S1 (by linarith)) (Real.rpow_nonneg S0.le _)
  -- the first equation
  have w1 := PL_wall (r := r) α1 ρ0 b2 k1 (by linarith : 0 < 2 + α)
  have w1' := PL_EL (z := (k : ℝ)) (r := r) α1 ρ0 b2 (3 + α)
  rw [← hS, ← hw, show 2 + α + 1 = 3 + α by ring] at w1
  rw [← hS, ← hw] at w1'
  rw [show 1 + α + 2 = 3 + α by ring, show 1 + α + 1 = 2 + α by ring, show 4 * (1 + α - 1 - α) * FL α (2 + α) S w - 4 * b * FL α (3 + α) S w = -(4 * b * FL α (3 + α) S w) by ring, sub_neg_eq_add] at g1
  have G1 : |opr α (fun ρ k => FL α (1 + α) (Sz ρ k r b) (k * r)) a k + 4 * b * FL α (3 + α) S w| ≤ C1' * (e + g) := by
    refine g1.trans ?_
    calc _ ≤ C1 * (e + (W1 * g + 4 * e)) := mul_le_mul_of_nonneg_left (by linarith) C10
      _ ≤ _ := by rw [hC1']; nlinarith [mul_nonneg C10 e0, mul_nonneg C10 g0.le, mul_nonneg (mul_nonneg C10 e0) W10.le]
  -- the second
  have w2 := PL_wall (r := r) α1 ρ0 b2 k1 (by linarith : 0 < 2 + α + τ)
  have w2' := PL_EL (z := (k : ℝ)) (r := r) α1 ρ0 b2 (3 + α + τ)
  have w3 := EL_tau (z := (k : ℝ)) (r := r) α1 ρ0 b2 τ0.le (3 + α)
  have w4 := (FL_EL (z := (k : ℝ)) (r := r) hα ρ0 b2 (by linarith : 0 < 3 + α + τ)).2
  have w5 := (FL_EL (z := (k : ℝ)) (r := r) hα ρ0 b2 (by linarith : 0 < 2 + α + τ)).1
  have w6 := PL_EL (z := (k : ℝ)) (r := r) α1 ρ0 b2 (2 + α + τ)
  have w7 := PL_low (z := (k : ℝ)) (r := r) α1 ρ0 b2 (by linarith : 0 < 2 + α + τ)
  rw [← hS, ← hw, show 2 + α + τ + 1 = 3 + α + τ by ring] at w2
  rw [← hS, ← hw] at w2' w3 w4 w5 w6
  rw [← hS, ← hw] at w7
  rw [show 1 + α + τ + 2 = 3 + α + τ by ring, show 1 + α + τ + 1 = 2 + α + τ by ring, show 1 + α + τ - 1 - α = τ by ring] at g2
  have F2 : m2 * t ≤ FL α (2 + α + τ) S w := by
    refine le_trans ?_ w5
    rw [hm2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w7.trans w6) (lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))).le
  have F3 : FL α (3 + α + τ) S w ≤ M3 * (B * e) := w4.trans (mul_le_mul_of_nonneg_left w3 M30.le)
  have gτ : ((k : ℝ) ^ 2)⁻¹ * S ^ (-(2 + α + τ)) ≤ B * g := by
    have := mul_le_mul_of_nonneg_left (Sτ (2 + α)) (by positivity : 0 ≤ ((k : ℝ) ^ 2)⁻¹)
    rw [hg]; linarith
  have Be : 0 ≤ B * e := by positivity
  have Bg : 0 ≤ B * g := by positivity
  have G2 : 4 * τ * m2 * t - C5 * (B * (b * e + g)) ≤ opr α (fun ρ k => FL α (1 + α + τ) (Sz ρ k r b) (k * r)) a k := by
    have h := (abs_le.1 g2).1
    have i1 : EL α (3 + α + τ) S w + ((k : ℝ) ^ 2)⁻¹ * PL α (2 + α + τ) S w ≤ 5 * (B * e) + W2 * (B * g) := by
      have := mul_le_mul_of_nonneg_left gτ W20.le
      linarith
    have i2 := mul_le_mul_of_nonneg_left i1 C20
    have i3 := mul_le_mul_of_nonneg_left F3 (by positivity : 0 ≤ 4 * b)
    have i4 := mul_le_mul_of_nonneg_left F2 (by positivity : 0 ≤ 4 * τ)
    have i5 : B * e ≤ B * (b * e) := mul_le_mul_of_nonneg_left (by nlinarith) B0.le
    have i6 := mul_le_mul_of_nonneg_left i5 C20
    have i7 : 0 ≤ C2 * W2 * (B * (b * e)) := by positivity
    have i8 : 0 ≤ (4 * M3 + 5 * C2) * (B * g) := by positivity
    rw [hC5]; linarith
  refine ⟨G1, ?_, ?_⟩
  · have F1 := (FL_EL (z := (k : ℝ)) (r := r) hα ρ0 b2 (by linarith : 0 < 3 + α)).1
    rw [← hS, ← hw, ← he] at F1
    have l := opr_lin α (K * B) (-A) 1 (fun ρ k => FL α (1 + α) (Sz ρ k r b) (k * r)) (fun ρ k => FL α (1 + α + τ) (Sz ρ k r b) (k * r)) (VV α β r b) a k
    have l' : opr α (UU α β τ K A b r) a k = _ := l
    rw [l', Bb]
    have h := (abs_le.1 G1).2
    have j1 : 2 * m1 * (b * e) - C1' * g ≤ -opr α (fun ρ k => FL α (1 + α) (Sz ρ k r b) (k * r)) a k := by
      have := mul_le_mul_of_nonneg_left F1 (by positivity : 0 ≤ 4 * b)
      have := mul_le_mul_of_nonneg_right b3 e0
      nlinarith
    have j2 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ K * B)
    have j3 := mul_le_mul_of_nonneg_left G2 A0.le
    have At : A * (4 * τ * m2) = C3 + 1 := by rw [hA]; field_simp
    have j4 : A * (4 * τ * m2 * t) = (C3 + 1) * t := by rw [← At]; ring
    have j5 := mul_le_mul_of_nonneg_right BX g0.le
    have Bbe : 0 ≤ B * (b * e) := by positivity
    have j6 := mul_le_mul_of_nonneg_right K1 Bbe
    have c1 := mul_le_mul_of_nonneg_right (min_le_left 1 (c3 / 2)) Bbe
    have c2 := mul_le_mul_of_nonneg_right (min_le_right 1 (c3 / 2)) g0.le
    have c4 := mul_le_mul_of_nonneg_right (min_le_left 1 (c3 / 2)) t00.le
    linarith only [j2, j3, j4, j5, j6, c1, c2, c4, g3]
  · have f0 := FL_EL (z := (k : ℝ)) (r := r) hα ρ0 b2 (by linarith : 0 < 1 + α)
    have f1 := FL_EL (z := (k : ℝ)) (r := r) hα ρ0 b2 (by linarith : 0 < 1 + α + τ)
    have f2 := EL_tau (z := (k : ℝ)) (r := r) α1 ρ0 b2 τ0.le (1 + α)
    have f3 := PL_low (z := (k : ℝ)) (r := r) α1 ρ0 b2 (by linarith : 0 < 1 + α)
    have f4 := PL_EL (z := (k : ℝ)) (r := r) α1 ρ0 b2 (1 + α)
    have f5 := EL_nn (z := (k : ℝ)) (r := r) α1 ρ0 b2 (1 + α)
    have f6 := EL_nn (z := (k : ℝ)) (r := r) α1 ρ0 b2 (1 + α + τ)
    rw [← hS, ← hw] at f0 f1 f2 f4 f5 f6
    rw [← hS, ← hw] at f3
    set E := EL α (1 + α) S w
    have v1 : |VV α β r b ρ k| ≤ D' * (B * E) := by
      unfold VV
      rw [abs_mul, ← hS, abs_of_pos (Real.rpow_pos_of_pos S0 _)]
      have z1 : (k : ℝ) ^ (β - 2 * α + 1) ≤ S ^ (1 - τ) := by
        calc (k : ℝ) ^ (β - 2 * α + 1) = ((k : ℝ) ^ (2:ℝ)) ^ (1 - τ) := by rw [← Real.rpow_mul k0.le]; congr 1; rw [hβ]; ring
          _ ≤ _ := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
            rw [Real.rpow_two]; linarith
      have s0 := Real.rpow_pos_of_pos S0 (-(2 + α))
      have z2 : S ^ (-(1 + α)) ≤ 2 ^ (1 + α) / tw α * E := by
        have : tw α * 2 ^ (-(1 + α)) * S ^ (-(1 + α)) ≤ E := f3.trans f4
        have p2 := Real.rpow_pos_of_pos two_pos (1 + α)
        rw [Real.rpow_neg two_pos.le] at this
        calc _ = 2 ^ (1 + α) / tw α * (tw α * (2 ^ (1 + α))⁻¹ * S ^ (-(1 + α))) := by field_simp
          _ ≤ _ := by gcongr
      calc _ ≤ D * (k : ℝ) ^ (β - 2 * α + 1) * S ^ (-(2 + α)) := mul_le_mul_of_nonneg_right (hD k hk).1 s0.le
        _ ≤ D * S ^ (1 - τ) * S ^ (-(2 + α)) := by gcongr
        _ = D * S ^ (-(1 + α + τ)) := by rw [mul_assoc, ← Real.rpow_add S0]; congr 2; ring
        _ ≤ D * (B * S ^ (-(1 + α))) := mul_le_mul_of_nonneg_left (Sτ (1 + α)) D0
        _ ≤ D * (B * (2 ^ (1 + α) / tw α * E)) := by gcongr
        _ = _ := by rw [hD']; ring
    have v2 : A * FL α (1 + α + τ) S w ≤ A * M5 * (B * E) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (f1.2.trans (mul_le_mul_of_nonneg_left f2 M50.le)) A0.le
    have v3 : 0 ≤ FL α (1 + α + τ) S w := le_trans (mul_nonneg (lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))).le f6) f1.1
    have v4 : VV α β r b ρ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (om_np _ _ _) (Real.rpow_nonneg S0.le _)
    have v5 := mul_le_mul_of_nonneg_left f0.1 (by positivity : 0 ≤ K * B)
    have BE : 0 ≤ B * E := by positivity
    have v6 := mul_le_mul_of_nonneg_right K2 BE
    unfold UU
    rw [← hS, ← hw, ← hB]
    constructor
    · have v7 := (abs_le.1 v1).1
      linarith only [v7, v2, v5, v6]
    · have v8 := mul_nonneg A0.le v3
      linarith only [v8, v4]

end Light
