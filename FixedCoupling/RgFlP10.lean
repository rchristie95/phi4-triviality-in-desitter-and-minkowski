import FixedCoupling.RgFlP9
/-! # Package PROD, part 10: `Re 2 d_j ≍ (g_j/g_0)^(1/3)` for the recursion of the numbers -/
open Finset
namespace Rg
set_option maxHeartbeats 1000000 in
theorem flP_seq {L C0 : ℝ} (hL : 4 ≤ L) (hC : 1 ≤ C0) (n0 : ℕ) : ∃ gs : ℝ, 0 < gs ∧ ∀ {J : ℕ} {g a4 a2 S1 τ dS R n : ℕ → ℝ} {d e : ℕ → ℂ},
    flP_Seq L C0 n0 J g a4 a2 S1 τ dS R n d e → g 0 ≤ gs → ∀ j ≤ J,
    1 / 8 * (g j / g 0) ^ (1 / 3 : ℝ) ≤ (2 * d j).re ∧ (2 * d j).re ≤ 4 * (g j / g 0) ^ (1 / 3 : ℝ) := by
  obtain ⟨K, hK, hst⟩ := flP_step hL hC
  obtain ⟨gl, hgl, hlog⟩ := flP_glog C0 (1 / 4) (by norm_num)
  have c0 : 0 < C0 := by linarith
  have k0 : 0 < K := by linarith
  set W := 28 * C0 * K + 16 * (K + 100 * C0 ^ 3) with hW
  set Z := 48 * C0 ^ 2 + 8 * C0 + 2 * C0 * K + 4 * (C0 * (3 + 2 * C0)) + 4 * W * (C0 + n0) + 1 with hZ
  have w0 : 0 < W := by positivity
  have y1 : 0 ≤ 48 * C0 ^ 2 := by positivity
  have y2 : 0 ≤ 8 * C0 := by positivity
  have y3 : 0 ≤ 2 * C0 * K := by positivity
  have y4 : 0 ≤ 4 * (C0 * (3 + 2 * C0)) := by positivity
  have y5 : 0 ≤ 4 * W * (C0 + n0) := by positivity
  have z0 : 0 < Z := by linarith
  refine ⟨min gl (1 / Z), lt_min hgl (by positivity), fun {J g a4 a2 S1 τ dS R n d e} H hgs => ?_⟩
  have G0 := H.g0 0 (Nat.zero_le _)
  have hZg : Z * g 0 ≤ 1 := by have := hgs.trans (min_le_right _ _); rwa [le_div_iff₀ z0, mul_comm] at this
  have cut : ∀ X, X ≤ Z → ∀ j ≤ J, 0 ≤ X → X * g j ≤ 1 := fun X hX j hj h0 =>
    (mul_le_mul hX (H.anti j hj) (H.g0 j hj).le z0.le).trans hZg
  have hG : ∀ j ≤ J, |4 * a4 j - g j| ≤ g j / 4 := fun j hj => by
    have p := H.g0 j hj
    have := mul_le_mul_of_nonneg_left (hlog (g j) p ((H.anti j hj).trans (hgs.trans (min_le_left _ _)))) p.le
    refine (H.hG j hj).trans (le_trans (le_of_eq (by ring)) (this.trans (by linarith)))
  have hgr : C0 * (3 + 2 * C0) * g 0 ≤ 1 / 4 := by
    have := cut (4 * (C0 * (3 + 2 * C0))) (by linarith) 0 (Nat.zero_le _) y4; linarith
  have rough := flP_rough hL hC H hgr
  have st := fun j hj => hst H hgr hG j hj
  -- the background
  have a_hi : ∀ j ≤ J, |a4 j| ≤ 5 / 16 * g j := fun j hj => by
    have := abs_le.1 (hG j hj); have p := H.g0 j hj; rw [abs_le]; constructor <;> linarith
  have a_lo : ∀ j ≤ J, 3 / 16 * g j ≤ a4 j := fun j hj => by have := abs_le.1 (hG j hj); linarith
  have hm : ∀ j ≤ J, |a2 j * S1 j| ≤ C0 ^ 2 * g j := fun j hj => by
    rw [abs_mul]
    calc _ ≤ |a2 j| * (C0 * (L ^ 2) ^ j) := by gcongr; exact H.hS j hj
      _ = C0 * (|a2 j| * (L ^ 2) ^ j) := by ring
      _ ≤ C0 * (C0 * g j) := mul_le_mul_of_nonneg_left (H.h2 j hj) c0.le
      _ = _ := by ring
  have hm48 : ∀ j ≤ J, |a2 j * S1 j| ≤ 1 / 48 := fun j hj => by have := cut (48 * C0 ^ 2) (by linarith) j hj y1; linarith [hm j hj]
  have hm8 : ∀ j ≤ J, |8 * (a2 j * S1 j)| ≤ 1 / 4 := fun j hj => by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]; linarith [hm48 j hj]
  set h : ℕ → ℝ := fun j => a4 j * (1 + 8 * (a2 j * S1 j)) with hh
  have h_lo : ∀ j ≤ J, g j / 8 ≤ h j := fun j hj => by
    have := abs_le.1 (hm8 j hj); have p := H.g0 j hj; have q := a_lo j hj
    simp only [hh]; nlinarith
  have h_hi : ∀ j ≤ J, h j ≤ g j / 2 := fun j hj => by
    have := abs_le.1 (hm8 j hj); have p := H.g0 j hj; have q := a_lo j hj; have q' := (abs_le.1 (a_hi j hj)).2
    simp only [hh]; nlinarith
  have h_st : ∀ j < J, |h (j + 1) - h j + 36 * a4 j ^ 2 * dS j| ≤ K * g j ^ 3 := fun j hj => by
    have := (st j hj).2.2
    simp only [hh]; rwa [← mul_assoc, ← mul_assoc]
  have g1 : ∀ j ≤ J, g j ≤ 1 := fun j hj => by have := cut 1 (by linarith) j hj zero_le_one; linarith
  have sum : ∀ j ≤ J, ∑ l ∈ range j, g l ^ 2 ≤ (C0 + n0) * g 0 := by
    refine flP_sum hC H.g0 H.anti (g1 0 (Nat.zero_le _)) (fun j hj => by linarith [h_lo j hj, H.g0 j hj]) (h_hi 0 (Nat.zero_le _)) fun j hj => ?_
    have hj' : j < J := by omega
    have p := H.g0 j hj'.le
    have a := abs_le.1 (h_st j hj')
    have b := H.hb j hj
    have c := a_lo j hj'.le
    have c2 : (3 / 16 * g j) ^ 2 ≤ a4 j ^ 2 := pow_le_pow_left₀ (by positivity) c 2
    have b' : 1 ≤ C0 * dS j := by have := mul_le_mul_of_nonneg_left b c0.le; rwa [mul_inv_cancel₀ c0.ne'] at this
    have e1 : g j ^ 2 ≤ C0 * (36 * a4 j ^ 2 * dS j) := by
      calc g j ^ 2 ≤ 36 * (3 / 16 * g j) ^ 2 * 1 := by nlinarith [sq_nonneg (g j)]
        _ ≤ 36 * a4 j ^ 2 * (C0 * dS j) := by gcongr
        _ = _ := by ring
    have e2 : C0 * (K * g j ^ 3) ≤ g j ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right (cut (2 * C0 * K) (by linarith) j hj'.le y3) (sq_nonneg (g j))
      calc _ = 2 * C0 * K * g j * g j ^ 2 / 2 := by ring
        _ ≤ _ := by linarith
    have e3 := mul_le_mul_of_nonneg_left (show 36 * a4 j ^ 2 * dS j - K * g j ^ 3 ≤ h j - h (j + 1) by linarith [a.2]) c0.le
    linarith
  -- the lump
  have ub : ∀ j ≤ J, ‖e j + 8 * a4 j * S1 j * d j‖ ≤ K * (g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have : e 0 = 0 := norm_le_zero_iff.1 ((H.eR 0 hj).trans H.R0.le)
      rw [this, H.S0]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, norm_zero]; positivity
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have s := (st j hj).1
      obtain ⟨⟨-, -, r3⟩, r4⟩ := rough j (by omega)
      have r5 := r4 hj
      have p := H.g0 j (by omega)
      have t := norm_le_norm_add_norm_sub' (e (j + 1) + 8 * a4 (j + 1) * S1 (j + 1) * d (j + 1)) (e j + 8 * a4 j * S1 j * d j)
      have q : (g j / 2) ^ 2 * (12 * ((L ^ 2) ^ j * ‖d j‖)) ≤ g (j + 1) ^ 2 * ((L ^ 2) ^ (j + 1) * ‖d (j + 1)‖) := by gcongr; exact (H.gr j hj).1
      have q' := mul_le_mul_of_nonneg_left q k0.le
      have p2 : 0 ≤ K * (g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖)) := by positivity
      linarith
  set q : ℕ → ℂ := fun j => d j * (1 + 4 * a2 j * S1 j) with hq
  have qd : ∀ j ≤ J, ‖q j - d j‖ ≤ 1 / 12 * ‖d j‖ := fun j hj => by
    have e1 : q j - d j = ((4 * (a2 j * S1 j) : ℝ) : ℂ) * d j := by simp only [hq]; push_cast; ring
    rw [e1, norm_mul, flP_nr, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_right (by linarith [hm48 j hj]) (norm_nonneg _)
  have dq : ∀ j ≤ J, ‖d j‖ ≤ 2 * ‖q j‖ := fun j hj => by
    have := norm_le_norm_add_norm_sub (q j) (d j); linarith [qd j hj, norm_nonneg (d j)]
  have q_st : ∀ j < J, ‖q (j + 1) - q j * (1 - 12 * a4 j * dS j)‖ ≤ 14 * C0 * K * g j ^ 2 * ‖q j‖ := fun j hj => by
    have s := (st j hj).2.1
    have hΛ : 0 < (L ^ 2) ^ j := by positivity
    have u : ‖(6 * τ j * (e j + 8 * a4 j * S1 j * d j) : ℂ)‖ ≤ 6 * C0 * K * (g j ^ 2 * ‖d j‖) := by
      rw [norm_mul, norm_mul, flP_nr, show ‖(6:ℂ)‖ = 6 by norm_num]
      calc _ ≤ 6 * |τ j| * (K * (g j ^ 2 * ((L ^ 2) ^ j * ‖d j‖))) := by gcongr; exact ub j hj.le
        _ = 6 * (|τ j| * (L ^ 2) ^ j) * (K * (g j ^ 2 * ‖d j‖)) := by ring
        _ ≤ 6 * C0 * (K * (g j ^ 2 * ‖d j‖)) := by gcongr; exact H.hτ j hj
        _ = _ := by ring
    have t := norm_le_norm_add_norm_sub' (q (j + 1) - q j * (1 - 12 * a4 j * dS j)) (6 * τ j * (e j + 8 * a4 j * S1 j * d j))
    have p : 0 ≤ K * (g j ^ 2 * ‖d j‖) := by positivity
    have p' : K * (g j ^ 2 * ‖d j‖) ≤ C0 * (K * (g j ^ 2 * ‖d j‖)) := le_mul_of_one_le_left p hC
    calc _ ≤ 6 * C0 * K * (g j ^ 2 * ‖d j‖) + K * (g j ^ 2 * ‖d j‖) := t.trans (add_le_add u s)
      _ ≤ 7 * C0 * K * (g j ^ 2 * ‖d j‖) := by linarith
      _ ≤ 7 * C0 * K * (g j ^ 2 * (2 * ‖q j‖)) := by gcongr; exact dq j hj.le
      _ = _ := by ring
  -- the product
  have fac : ∀ j < J, 1 / 2 ≤ 1 - 12 * a4 j * dS j := fun j hj => by
    have a : |12 * a4 j * dS j| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12)]
      have := cut (8 * C0) (by linarith) j hj.le y2
      have p := H.g0 j hj.le
      calc _ ≤ 12 * (5 / 16 * g j) * C0 := by gcongr; exacts [a_hi j hj.le, H.hd j hj]
        _ ≤ _ := by linarith
    linarith [(abs_le.1 a).2]
  set P : ℕ → ℝ := fun j => ∏ l ∈ range j, (1 - 12 * a4 l * dS l) with hP
  have Pp : ∀ j ≤ J, 0 < P j := fun j hj => prod_pos fun l hl => by linarith [fac l (by have := mem_range.1 hl; omega)]
  have Ps : ∀ j, P (j + 1) = P j * (1 - 12 * a4 j * dS j) := fun j => prod_range_succ _ _
  have small : ∀ X, 0 ≤ X → X ≤ W → ∀ j ≤ J, ∑ l ∈ range j, X * g l ^ 2 ≤ 1 / 4 := fun X h0 hX j hj => by
    rw [← mul_sum]
    have := cut (4 * W * (C0 + n0)) (by linarith) 0 (Nat.zero_le _) y5
    calc _ ≤ W * ((C0 + n0) * g 0) := mul_le_mul hX (sum j hj) (sum_nonneg fun _ _ => sq_nonneg _) w0.le
      _ ≤ _ := by linarith
  have K1 : 0 ≤ 28 * C0 * K := by positivity
  have K2 : 0 ≤ 16 * (K + 100 * C0 ^ 3) := by positivity
  have X1 := flP_pert (J := J) (x := fun j => q j / (P j : ℂ)) (b := fun j => 28 * C0 * K * g j ^ 2) (fun j hj => by positivity) (fun j hj => by
    have p := Pp j hj.le
    have f := fac j hj
    have pC : (P j : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have fC : ((1 - 12 * a4 j * dS j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - 12 * a4 j * dS j : ℝ) ≠ 0)
    have e1 : q (j + 1) / (P (j + 1) : ℂ) - q j / (P j : ℂ) = (q (j + 1) - q j * (1 - 12 * a4 j * dS j)) / ((P j : ℂ) * ((1 - 12 * a4 j * dS j : ℝ) : ℂ)) := by
      rw [Ps, Complex.ofReal_mul]; field_simp; push_cast; ring
    rw [e1, norm_div, norm_mul, norm_div, flP_nr, flP_nr, abs_of_pos p, abs_of_pos (by linarith : 0 < 1 - 12 * a4 j * dS j), div_le_iff₀ (by positivity)]
    refine (q_st j hj).trans ?_
    have w : 0 ≤ 28 * C0 * K * g j ^ 2 * ‖q j‖ := by positivity
    calc _ = 28 * C0 * K * g j ^ 2 * ‖q j‖ * (1 / 2) := by ring
      _ ≤ 28 * C0 * K * g j ^ 2 * ‖q j‖ * (1 - 12 * a4 j * dS j) := by gcongr
      _ = _ := by field_simp) (small _ K1 (by linarith))
  have X2 := flP_pert (J := J) (x := fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) (b := fun j => 16 * (K + 100 * C0 ^ 3) * g j ^ 2) (fun j hj => by positivity) (fun j hj => by
    have p := Pp j hj.le
    have gp := H.g0 j hj.le
    have h1 := h_lo j hj.le
    have h2 := h_lo (j + 1) hj
    have gr := (H.gr j hj).1
    have hp : 0 < h j := by linarith
    have hp' : 0 < h (j + 1) := by linarith
    have cb := flP_cub hC gp (g1 j hj.le) (a_hi j hj.le) (hm j hj.le) (hm8 j hj.le) (H.hd j hj) (h_st j hj)
    rw [← Complex.ofReal_sub, flP_nr, flP_nr]
    have e1 : P (j + 1) ^ 3 / h (j + 1) - P j ^ 3 / h j = P j ^ 3 / h j * (((1 - 12 * a4 j * dS j) ^ 3 * h j - h (j + 1)) / h (j + 1)) := by
      rw [Ps]; field_simp
    rw [e1, abs_mul, mul_comm, abs_div, abs_of_pos hp']
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ hp']
    refine cb.trans ?_
    calc _ = 16 * (K + 100 * C0 ^ 3) * g j ^ 2 * (g j / 16) := by ring
      _ ≤ _ := by gcongr; linarith) (small _ K2 (by linarith))
  intro j hj
  have p := Pp j hj
  have gp := H.g0 j hj
  have P0 : P 0 = 1 := prod_range_zero _
  have q0 : q 0 = 1 / 2 := by simp only [hq]; rw [H.d0, H.S0]; simp
  have h0 := h_lo 0 (Nat.zero_le _)
  have h0' := h_hi 0 (Nat.zero_le _)
  have hj0 := h_lo j hj
  have hj1 := h_hi j hj
  have x1 := X1 j hj
  have x2 := X2 j hj
  simp only [P0, q0, Complex.ofReal_one, div_one] at x1
  simp only [P0, one_pow] at x2
  rw [← Complex.ofReal_sub, flP_nr, flP_nr, abs_of_pos (one_div_pos.2 (by linarith) : 0 < 1 / h 0)] at x2
  have x3 := abs_le.1 x2
  have hp : 0 < h j := by linarith
  have hp0 : 0 < h 0 := by linarith
  have r1 : 1 / 2 * (h j / h 0) ≤ P j ^ 3 := by
    have : 1 / 2 * (1 / h 0) ≤ P j ^ 3 / h j := by linarith [x3.1]
    rw [le_div_iff₀ hp] at this
    exact le_trans (le_of_eq (by ring)) this
  have r2 : P j ^ 3 ≤ 3 / 2 * (h j / h 0) := by
    have : P j ^ 3 / h j ≤ 3 / 2 * (1 / h 0) := by linarith [x3.2]
    rw [div_le_iff₀ hp] at this
    exact this.trans (le_of_eq (by ring))
  have r3 : 1 / 4 * (g j / g 0) ≤ h j / h 0 := by
    rw [le_div_iff₀ hp0]
    calc _ ≤ 1 / 4 * (g j / g 0) * (g 0 / 2) := by gcongr
      _ = g j / 8 := by field_simp; norm_num
      _ ≤ _ := hj0
  have r4 : h j / h 0 ≤ 4 * (g j / g 0) := by
    rw [div_le_iff₀ hp0]
    calc _ ≤ g j / 2 := hj1
      _ = 4 * (g j / g 0) * (g 0 / 8) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have rp : 0 < g j / g 0 := by positivity
  obtain ⟨t1, t2⟩ := flP_rpow rp p (by linarith) (by linarith)
  have pC : (P j : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  obtain ⟨s1, s2⟩ := flP_re (R := P j) (ε := 1 / 12) (d := d j) (q := q j) (x := q j / P j) p (by field_simp) (x1.trans (by norm_num)) (qd j hj) le_rfl
  constructor <;> linarith
end Rg
