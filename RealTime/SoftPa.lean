import FixedCoupling.RgFlP10
import FixedCoupling.RgFlP14
/-!
# The product of the `m_l` converges

`flP_tail`: along a background `p_j / (g_j/g_0)^{1/3}` changes after the scale `i` only by `O(g_i (1 + |log g_i|))`.
-/
open Finset
namespace RealTime.Soft.P
open Rg

/-- `g (1 + |log g|)`. -/
noncomputable def eta (g : ℝ) : ℝ := g * (1 + |Real.log g|)
lemma eta_ge {g : ℝ} (h : 0 < g) : g ≤ eta g := by unfold eta; nlinarith [abs_nonneg (Real.log g)]
lemma eta_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (y1 : y ≤ 1) : eta x ≤ eta y := by
  have y0 := hx.trans_le h
  unfold eta
  rw [abs_of_nonpos (Real.log_nonpos hx.le (h.trans y1)), abs_of_nonpos (Real.log_nonpos y0.le y1)]
  have a : Real.log y - Real.log x ≤ y / x - 1 := by rw [← Real.log_div y0.ne' hx.ne']; exact Real.log_le_sub_one_of_pos (div_pos y0 hx)
  have b : x * (Real.log y - Real.log x) ≤ y - x := by
    calc _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left a hx.le
      _ = _ := by field_simp
  have c := Real.log_nonpos y0.le y1
  nlinarith

lemma pert2 {J : ℕ} {x : ℕ → ℂ} {b : ℕ → ℝ} {s : ℝ} (hb : ∀ j < J, 0 ≤ b j) (h : ∀ j < J, ‖x (j + 1) - x j‖ ≤ b j * ‖x j‖)
    (hs : ∀ j ≤ J, ∑ l ∈ range j, b l ≤ s) (s1 : s ≤ 1 / 4) : ∀ j ≤ J, ‖x j - x 0‖ ≤ 2 * s * ‖x 0‖ := by
  have key : ∀ j ≤ J, ‖x j - x 0‖ ≤ 2 * (∑ l ∈ range j, b l) * ‖x 0‖ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have s := (hs j (by omega)).trans s1
      have n0 := norm_nonneg (x 0)
      have a : ‖x j‖ ≤ 2 * ‖x 0‖ := by
        have := norm_le_norm_add_norm_sub' (x j) (x 0)
        nlinarith
      have c := h j (by omega)
      have d : ‖x (j + 1) - x 0‖ ≤ ‖x (j + 1) - x j‖ + ‖x j - x 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have e := mul_le_mul_of_nonneg_left a (hb j (by omega))
      rw [sum_range_succ]; nlinarith
  intro j hj
  exact (key j hj).trans (by gcongr; exact hs j hj)

/-- The factor of the coupling. -/
lemma fac_alg {m b : ℝ} (hm : |m| ≤ 1 / 12) (hb : |b - 1| ≤ 1 / 4) : 1 / 3 ≤ b * (1 + 2 * m) / (1 + m) ^ 3 ∧ b * (1 + 2 * m) / (1 + m) ^ 3 ≤ 2 ∧ |b * (1 + 2 * m) / (1 + m) ^ 3 - 1| ≤ 2 * |b - 1| + 3 * |m| := by
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have d1 : 3 / 4 ≤ (1 + m) ^ 3 := by nlinarith [sq_nonneg m, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11 / 12) (show 11 / 12 ≤ 1 + m by linarith) 3]
  have d2 : (1 + m) ^ 3 ≤ 13 / 10 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 + m) (show 1 + m ≤ 13 / 12 by linarith) 3]
  have d0 : 0 < (1 + m) ^ 3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ d0]; nlinarith
  · rw [div_le_iff₀ d0]; nlinarith
  · rw [div_sub_one d0.ne', abs_div, abs_of_pos d0, div_le_iff₀ d0]
    have e : b * (1 + 2 * m) - (1 + m) ^ 3 = (b - 1) * (1 + 2 * m) - m * (1 + 3 * m + m ^ 2) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have f1 : |1 + 2 * m| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith
    have f2 : |1 + 3 * m + m ^ 2| ≤ 9 / 4 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg m]
    have := mul_le_mul_of_nonneg_left f1 (abs_nonneg (b - 1))
    have := mul_le_mul_of_nonneg_left f2 (abs_nonneg m)
    have := mul_le_mul_of_nonneg_left d1 (show 0 ≤ 2 * |b - 1| + 3 * |m| by positivity)
    linarith

set_option maxHeartbeats 1000000 in
lemma tail_alg {c U : ℝ} {X Z m b g ρ : ℕ → ℝ} {i j : ℕ} (c0 : 0 ≤ c) (U0 : 0 ≤ U) (gi : 0 < g i) (gj : 0 < g j) (gg : g j ≤ g i) (g1 : g i ≤ 1)
    (H : ∀ k, k = i ∨ k = j → (1 / 4 ≤ X k ∧ X k ≤ 3 / 4) ∧ (1 ≤ Z k ∧ Z k ≤ 12) ∧ |m k| ≤ 1 / 12 ∧ |m k| ≤ 4 * (c ^ 2 * g k) ∧ |b k - 1| ≤ 1 / 4 ∧ |b k - 1| ≤ c * eta (g k) ∧
      ρ k ^ 3 = 2 * X k ^ 3 * Z k * (b k * (1 + 2 * m k) / (1 + m k) ^ 3))
    (hX : |X j - X i| ≤ 2 * (U * g i)) (hZ : |Z j - Z i| ≤ 24 * (U * g i)) : |ρ j - ρ i| ≤ 25 * (288 * U + 48 * (2 * c + 12 * c ^ 2)) * eta (g i) ∧ 1 / 5 ≤ ρ j ∧ ρ j ≤ 3 := by
  obtain ⟨⟨x1, x2⟩, ⟨z1, z2⟩, m1, m2, b1, b2, r⟩ := H i (Or.inl rfl)
  obtain ⟨⟨x1', x2'⟩, ⟨z1', z2'⟩, m1', m2', b1', b2', r'⟩ := H j (Or.inr rfl)
  obtain ⟨f1, f2, f3⟩ := fac_alg m1 b1
  obtain ⟨f1', f2', f3'⟩ := fac_alg m1' b1'
  have ei := eta_ge gi
  have ej := eta_ge gj
  have eij := eta_mono gj gg g1
  generalize b i * (1 + 2 * m i) / (1 + m i) ^ 3 = f at *
  generalize b j * (1 + 2 * m j) / (1 + m j) ^ 3 = f' at *
  clear H
  generalize eta (g i) = Ei at *
  generalize eta (g j) = Ej at *
  generalize X i = Xi at *
  generalize X j = Xj at *
  generalize Z i = Zi at *
  generalize Z j = Zj at *
  generalize ρ i = ρi at *
  generalize ρ j = ρj at *
  have c2 : 0 ≤ c ^ 2 := sq_nonneg c
  have F : |f - 1| ≤ (2 * c + 12 * c ^ 2) * Ei := by nlinarith [mul_le_mul_of_nonneg_left ei c2]
  have F' : |f' - 1| ≤ (2 * c + 12 * c ^ 2) * Ei := by nlinarith [mul_le_mul_of_nonneg_left (ej.trans eij) c2, mul_le_mul_of_nonneg_left eij c0]
  have FF : |f' - f| ≤ 2 * ((2 * c + 12 * c ^ 2) * Ei) := by
    have : f' - f = (f' - 1) - (f - 1) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have lo : ∀ {x z f r : ℝ}, 1 / 4 ≤ x → 1 ≤ z → 1 / 3 ≤ f → r ^ 3 = 2 * x ^ 3 * z * f → 1 / 5 ≤ r := fun {x z f r} h1 h2 h3 e => by
    by_contra k
    have k := not_le.1 k
    have p : (1 / 4 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    have q : 2 * (1 / 4 : ℝ) ^ 3 * 1 * (1 / 3) ≤ 2 * x ^ 3 * z * f := by gcongr
    rw [← e] at q
    rcases le_or_gt 0 r with h | h
    · have := pow_le_pow_left₀ h k.le 3; norm_num at q this; linarith
    · have : r ^ 3 < 0 := by have := pow_pos (neg_pos.2 h) 3; nlinarith
      norm_num at q; linarith
  have hr := lo x1 z1 f1 r
  have hr' := lo x1' z1' f1' r'
  refine ⟨?_, hr', ?_⟩
  · have dX : |Xj ^ 3 - Xi ^ 3| ≤ 2 * (2 * (U * g i)) := by
      have : Xj ^ 3 - Xi ^ 3 = (Xj - Xi) * (Xj ^ 2 + Xj * Xi + Xi ^ 2) := by ring
      rw [this, abs_mul, mul_comm]
      have : |Xj ^ 2 + Xj * Xi + Xi ^ 2| ≤ 2 := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
      exact mul_le_mul this hX (abs_nonneg _) (by norm_num)
    have e : ρj ^ 3 - ρi ^ 3 = 2 * ((Xj ^ 3 - Xi ^ 3) * (Zj * f') + (Xi ^ 3 * f') * (Zj - Zi) + (Xi ^ 3 * Zi) * (f' - f)) := by rw [r, r']; ring
    have xc : Xi ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have xp : 0 < Xi ^ 3 := by positivity
    have t1 : |(Xj ^ 3 - Xi ^ 3) * (Zj * f')| ≤ 2 * (2 * (U * g i)) * 24 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ Zj * f' by positivity)]
      exact mul_le_mul dX (by nlinarith) (by positivity) (by positivity)
    have t2 : |(Xi ^ 3 * f') * (Zj - Zi)| ≤ 2 * (24 * (U * g i)) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ Xi ^ 3 * f' by positivity)]
      exact mul_le_mul (by nlinarith) hZ (abs_nonneg _) (by norm_num)
    have t3 : |(Xi ^ 3 * Zi) * (f' - f)| ≤ 12 * (2 * ((2 * c + 12 * c ^ 2) * Ei)) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ Xi ^ 3 * Zi by positivity)]
      exact mul_le_mul (by nlinarith) FF (abs_nonneg _) (by norm_num)
    have big : |ρj ^ 3 - ρi ^ 3| ≤ (288 * U + 48 * (2 * c + 12 * c ^ 2)) * Ei := by
      rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have s := (abs_add_le _ _).trans (add_le_add_left (abs_add_le ((Xj ^ 3 - Xi ^ 3) * (Zj * f')) ((Xi ^ 3 * f') * (Zj - Zi))) |(Xi ^ 3 * Zi) * (f' - f)|)
      have := mul_le_mul_of_nonneg_left ei U0
      linarith
    have e2 : ρj ^ 3 - ρi ^ 3 = (ρj - ρi) * (ρj ^ 2 + ρj * ρi + ρi ^ 2) := by ring
    rw [e2, abs_mul, abs_of_nonneg (show 0 ≤ ρj ^ 2 + ρj * ρi + ρi ^ 2 by positivity)] at big
    have q : 1 / 25 ≤ ρj ^ 2 + ρj * ρi + ρi ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left q (abs_nonneg (ρj - ρi))
    linarith
  · by_contra k
    have k := not_le.1 k
    have := pow_lt_pow_left₀ k (by norm_num) (n := 3) (by norm_num)
    rw [r'] at this
    have xc : Xj ^ 3 ≤ (3 / 4) ^ 3 := pow_le_pow_left₀ (by linarith) x2' 3
    have : 2 * Xj ^ 3 * Zj * f' ≤ 2 * (3 / 4) ^ 3 * 12 * 2 := by gcongr
    norm_num at *; linarith

/-- The constant of `flP_tail`. -/
noncomputable def CF (W C0 : ℝ) (n0 : ℕ) : ℝ := 25 * (288 * (W * (C0 + n0)) + 48 * (2 * C0 + 12 * C0 ^ 2))

set_option maxHeartbeats 2000000 in
theorem flP_tail {L C0 : ℝ} (hL : 4 ≤ L) (hC : 1 ≤ C0) (n0 : ℕ) : ∃ gs C1 : ℝ, 0 < gs ∧ ∀ {J : ℕ} {g a4 a2 S1 τ dS R n : ℕ → ℝ} {d e : ℕ → ℂ},
    flP_Seq L C0 n0 J g a4 a2 S1 τ dS R n d e → g 0 ≤ gs → ∀ i j, i ≤ j → j ≤ J →
    |(2 * d j).re / (g j / g 0) ^ (1 / 3 : ℝ) - (2 * d i).re / (g i / g 0) ^ (1 / 3 : ℝ)| ≤ C1 * eta (g i) ∧ 1 / 5 ≤ (2 * d j).re / (g j / g 0) ^ (1 / 3 : ℝ) ∧ (2 * d j).re / (g j / g 0) ^ (1 / 3 : ℝ) ≤ 3 := by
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
  refine ⟨min gl (1 / Z), CF W C0 n0, lt_min hgl (by positivity), fun {J g a4 a2 S1 τ dS R n d e} H hgs => ?_⟩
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
  have mon : ∀ i j, i ≤ j → j ≤ J → g j ≤ g i := fun i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (H.gr j hj).2.trans (ih (by omega))
  have sum : ∀ i k, i + k ≤ J → ∑ l ∈ range k, g (i + l) ^ 2 ≤ (C0 + n0) * g i := fun i k hk => by
    refine flP_sum (J := J - i) (g := fun l => g (i + l)) (h := fun l => h (i + l)) hC (fun l hl => H.g0 _ (by omega)) (fun l hl => mon _ _ (by omega) (by omega)) (g1 _ (by omega))
      (fun l hl => by linarith [h_lo (i + l) (by omega), H.g0 (i + l) (by omega)]) (h_hi _ (by omega)) (fun l hl => ?_) k (by omega)
    have hj : i + l + n0 < J := by omega
    have hj' : i + l < J := by omega
    rw [← add_assoc]
    set j := i + l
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
  have small : ∀ X, 0 ≤ X → X ≤ W → ∀ i k, i + k ≤ J → ∑ l ∈ range k, X * g (i + l) ^ 2 ≤ W * (C0 + n0) * g i := fun X h0 hX i k hk => by
    rw [← mul_sum]
    calc _ ≤ W * ((C0 + n0) * g i) := mul_le_mul hX (sum i k hk) (sum_nonneg fun _ _ => sq_nonneg _) w0.le
      _ = _ := by ring
  have K1 : 0 ≤ 28 * C0 * K := by positivity
  have K2 : 0 ≤ 16 * (K + 100 * C0 ^ 3) := by positivity
  have X1s : ∀ j < J, ‖(fun j => q j / (P j : ℂ)) (j + 1) - (fun j => q j / (P j : ℂ)) j‖ ≤ (28 * C0 * K) * g j ^ 2 * ‖(fun j => q j / (P j : ℂ)) j‖ := fun j hj => by
    beta_reduce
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
      _ = _ := by field_simp
  have X1 : ∀ i j, i ≤ j → j ≤ J → ‖(fun j => q j / (P j : ℂ)) j - (fun j => q j / (P j : ℂ)) i‖ ≤ 2 * (W * (C0 + n0) * g i) * ‖(fun j => q j / (P j : ℂ)) i‖ := fun i j hij hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have sm : ∀ k ≤ J - i, ∑ l ∈ range k, (28 * C0 * K) * g (i + l) ^ 2 ≤ W * (C0 + n0) * g i := fun k hk => small _ K1 (by linarith) i k (by omega)
    refine pert2 (J := J - i) (x := fun l => (fun j => q j / (P j : ℂ)) (i + l)) (b := fun l => (28 * C0 * K) * g (i + l) ^ 2) (fun l hl => by positivity) (fun l hl => X1s (i + l) (by omega)) sm ?_ k (by omega)
    have := cut (4 * W * (C0 + n0)) (by linarith) i (by omega) y5
    linarith
  have X2s : ∀ j < J, ‖(fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) (j + 1) - (fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) j‖ ≤ (16 * (K + 100 * C0 ^ 3)) * g j ^ 2 * ‖(fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) j‖ := fun j hj => by
    beta_reduce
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
      _ ≤ _ := by gcongr; linarith
  have X2 : ∀ i j, i ≤ j → j ≤ J → ‖(fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) j - (fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) i‖ ≤ 2 * (W * (C0 + n0) * g i) * ‖(fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) i‖ := fun i j hij hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have sm : ∀ k ≤ J - i, ∑ l ∈ range k, (16 * (K + 100 * C0 ^ 3)) * g (i + l) ^ 2 ≤ W * (C0 + n0) * g i := fun k hk => small _ K2 (by linarith) i k (by omega)
    refine pert2 (J := J - i) (x := fun l => (fun j => ((P j ^ 3 / h j : ℝ) : ℂ)) (i + l)) (b := fun l => (16 * (K + 100 * C0 ^ 3)) * g (i + l) ^ 2) (fun l hl => by positivity) (fun l hl => X2s (i + l) (by omega)) sm ?_ k (by omega)
    have := cut (4 * W * (C0 + n0)) (by linarith) i (by omega) y5
    linarith
  have P0 : P 0 = 1 := prod_range_zero _
  have q0 : q 0 = 1 / 2 := by simp only [hq]; rw [H.d0, H.S0]; simp
  have h0 := h_lo 0 (Nat.zero_le _)
  have h0' := h_hi 0 (Nat.zero_le _)
  have hp : ∀ j ≤ J, 0 < h j := fun j hj => by linarith [h_lo j hj, H.g0 j hj]
  have U4 : W * (C0 + n0) * g 0 ≤ 1 / 4 := by have := cut (4 * W * (C0 + n0)) (by linarith) 0 (Nat.zero_le _) y5; linarith
  have x1 : ∀ j ≤ J, ‖q j / (P j : ℂ) - 1 / 2‖ ≤ 1 / 4 := fun j hj => by
    have := X1 0 j (Nat.zero_le _) hj
    simp only [P0, q0, Complex.ofReal_one, div_one] at this
    refine this.trans ?_
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have x2 : ∀ j ≤ J, |g 0 * (P j ^ 3 / h j) - g 0 * (1 / h 0)| ≤ 1 / 2 * (g 0 * (1 / h 0)) := fun j hj => by
    have := X2 0 j (Nat.zero_le _) hj
    simp only [P0, one_pow] at this
    rw [← Complex.ofReal_sub, flP_nr, flP_nr, abs_of_pos (one_div_pos.2 (hp 0 (Nat.zero_le _)))] at this
    rw [← mul_sub, abs_mul, abs_of_pos G0]
    calc _ ≤ g 0 * (2 * (W * (C0 + n0) * g 0) * (1 / h 0)) := mul_le_mul_of_nonneg_left this G0.le
      _ ≤ g 0 * (2 * (1 / 4) * (1 / h 0)) := by have := one_div_pos.2 (hp 0 (Nat.zero_le _)); gcongr
      _ = _ := by ring
  have z0 : 2 ≤ g 0 * (1 / h 0) ∧ g 0 * (1 / h 0) ≤ 8 := by
    have := hp 0 (Nat.zero_le _)
    rw [mul_one_div, le_div_iff₀ this, div_le_iff₀ this]; constructor <;> linarith
  intro i j hij hj
  have hi : i ≤ J := hij.trans hj
  refine tail_alg (c := C0) (U := W * (C0 + n0)) (X := fun j => (q j / (P j : ℂ)).re) (Z := fun j => g 0 * (P j ^ 3 / h j)) (m := fun j => 4 * (a2 j * S1 j)) (b := fun j => 4 * a4 j / g j) (g := g) (ρ := fun j => (2 * d j).re / (g j / g 0) ^ (1 / 3 : ℝ))
    c0.le (by positivity) (H.g0 i hi) (H.g0 j hj) (mon i j hij hj) (g1 i hi) (fun k hk => ?_) ?_ ?_
  · have hk : k ≤ J := by rcases hk with rfl | rfl <;> assumption
    have gk := H.g0 k hk
    have pk := Pp k hk
    have hk0 := hp k hk
    have rx := abs_le.1 ((Complex.abs_re_le_norm _).trans (x1 k hk))
    have e2 : (q k / (P k : ℂ) - 1 / 2).re = (q k / (P k : ℂ)).re - 1 / 2 := by simp
    rw [e2] at rx
    have rz := abs_le.1 (x2 k hk)
    have mk := hm48 k hk
    have Gk := hG k hk
    have Gk' := H.hG k hk
    refine ⟨⟨by linarith [rx.1], by linarith [rx.2]⟩, ⟨by linarith [rz.1, z0.1], by linarith [rz.2, z0.2]⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
    · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [hm k hk]
    · rw [div_sub_one gk.ne', abs_div, abs_of_pos gk, div_le_iff₀ gk]; linarith
    · rw [div_sub_one gk.ne', abs_div, abs_of_pos gk, div_le_iff₀ gk]; unfold eta; exact Gk'.trans (le_of_eq (by ring))
    · have r0 : 0 < g k / g 0 := by positivity
      have r3 : ((g k / g 0) ^ (1 / 3 : ℝ)) ^ 3 = g k / g 0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul r0.le]; norm_num
      have m0 : (1 + 4 * (a2 k * S1 k)) ≠ 0 := by have := abs_le.1 mk; exact ne_of_gt (by linarith [this.1])
      have ed : (2 * d k).re = 2 * (q k / (P k : ℂ)).re * P k / (1 + 4 * (a2 k * S1 k)) := by
        have e : d k = (((1 + 4 * (a2 k * S1 k))⁻¹ * P k : ℝ) : ℂ) * (q k / (P k : ℂ)) := by
          have pC : (P k : ℂ) ≠ 0 := by exact_mod_cast pk.ne'
          have mC : (1 + 4 * ((a2 k : ℂ) * S1 k)) ≠ 0 := by exact_mod_cast m0
          simp only [hq]; push_cast; field_simp
          rw [eq_div_iff (by rw [mul_assoc]; exact mC)]
        have e' : (2 * d k).re = 2 * (d k).re := by simp
        rw [e', e, Complex.re_ofReal_mul]; field_simp
      have hh' : h k = a4 k * (1 + 8 * (a2 k * S1 k)) := rfl
      have g00 := G0.ne'
      have a0 : a4 k ≠ 0 := fun a => by rw [hh', a, zero_mul] at hk0; exact lt_irrefl _ hk0
      have b0 : 1 + 8 * (a2 k * S1 k) ≠ 0 := fun a => by rw [hh', a, mul_zero] at hk0; exact lt_irrefl _ hk0
      rw [div_pow, r3, ed, hh']
      generalize a2 k * S1 k = t at *
      rw [show 1 + 2 * (4 * t) = 1 + 8 * t by ring]
      generalize 1 + 8 * t = t8 at *
      generalize 1 + 4 * t = t4 at *
      field_simp
      ring
  · have := X1 i j hij hj
    have nx : ‖q i / (P i : ℂ)‖ ≤ 1 := by
      have := norm_le_norm_add_norm_sub' (q i / (P i : ℂ)) (1 / 2)
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
      linarith [x1 i hi]
    have u0 : 0 ≤ 2 * (W * (C0 + n0) * g i) := by have := H.g0 i hi; positivity
    have e : (q j / (P j : ℂ)).re - (q i / (P i : ℂ)).re = (q j / (P j : ℂ) - q i / (P i : ℂ)).re := by simp
    dsimp only at this ⊢
    rw [e]
    refine (Complex.abs_re_le_norm _).trans (this.trans ?_)
    exact mul_le_of_le_one_right u0 nx
  · have := X2 i j hij hj
    have yi : 0 < P i ^ 3 / h i := div_pos (pow_pos (Pp i hi) 3) (hp i hi)
    dsimp only at this ⊢
    rw [← Complex.ofReal_sub, flP_nr, flP_nr, abs_of_pos yi] at this
    rw [← mul_sub, abs_mul, abs_of_pos G0]
    have rz := (abs_le.1 (x2 i hi)).2
    have u0 : 0 ≤ 2 * (W * (C0 + n0) * g i) := by have := H.g0 i hi; positivity
    calc _ ≤ g 0 * (2 * (W * (C0 + n0) * g i) * (P i ^ 3 / h i)) := mul_le_mul_of_nonneg_left this G0.le
      _ = 2 * (W * (C0 + n0) * g i) * (g 0 * (P i ^ 3 / h i)) := by ring
      _ ≤ 2 * (W * (C0 + n0) * g i) * 12 := mul_le_mul_of_nonneg_left (by linarith [z0.2]) u0
      _ = _ := by ring
end RealTime.Soft.P
