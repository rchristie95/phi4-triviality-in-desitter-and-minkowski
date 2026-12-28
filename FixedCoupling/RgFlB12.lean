import FixedCoupling.RgFlB10
import FixedCoupling.RgStG2
/-!
# Package F5c, part 3: `e^{-V(b)}` at large fields

The assumptions on `V` are bounds of coefficients (`flB_VB`), not the domain: `|4 V(four) - G| ≤ C₁ g²`, the other weighted coefficients `≤ C₁ g`.
* `flB_val`: `|e^{-V(b)}| ≤ e^{-𝒱₀(b)} exp(C₁ g² s/4 + 26 C₁ g (1+ξ)²)`;
* `flB_T`: `‖e^{-V(b)}‖_ℓ ≤ e^{-𝒱₀(b)} exp(K₀ - g s/128 + 150 C₁ g (1+ξ)²)`, `s = ∑_b φ⁴`;
* `flB_sob`: `ξ ≤ C₅ (Λ + D)`, `Λ⁴ ≤ s`, for blocks with side `≥ 2`.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The bounds of the coefficients. -/
structure flB_VB {L N : ℕ} [NeZero L] (q : st_Prm) (j : ℕ) (g G C₁ : ℝ) (V : st_Pot L N) : Prop where
  g4 : ∀ x, ‖4 * V x four - (G : ℂ)‖ ≤ C₁ * g ^ 2
  rest : ∀ x S, S ≠ four → st_w L j (mom_l q.l₀ L j) S * ‖V x S‖ ≤ C₁ * g

theorem flB_x4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

theorem flB_q_split {M : ℝ} (hM : 0 < M) (x : ℝ) : conv_q M x ≤ x ^ 4 / 128 + 614656 * M ^ 4 := by
  have x4 : 0 ≤ x ^ 4 := by positivity
  rcases le_total (28 * M) |x| with h | h
  · have a := conv_q_ratio_far (u := M) (M := 28 * M) hM.le (by linarith) h
    have b := conv_q_le_pow (M := 28 * M) (by linarith) x
    have c : conv_q M x * (784 * M ^ 2) ≤ 6 * M ^ 2 * x ^ 4 := by
      have : 6 * M ^ 2 * conv_q (28 * M) x ≤ 6 * M ^ 2 * x ^ 4 := by gcongr
      nlinarith
    have d : conv_q M x * 784 ≤ 6 * x ^ 4 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < M ^ 2); nlinarith
    have : 0 ≤ M ^ 4 := by positivity
    linarith
  · have a := conv_q_le_pow hM.le x
    have : x ^ 4 ≤ (28 * M) ^ 4 := by rw [← flB_x4]; gcongr
    have e : (28 * M) ^ 4 = 614656 * M ^ 4 := by ring
    linarith

variable {L N j : ℕ} [NeZero L] {q : st_Prm} {g G δ C₁ : ℝ} {V : st_Pot L N}

theorem flB_sob (P : ℕ) : ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∀ (L N j : ℕ) [NeZero L] (q : st_Prm), q.P = P → 1 ≤ q.l₀ → 34 ≤ L → 1 ≤ j → j + 1 < N → ∀ (b : st_Blk L N j) (φ : st_Fld L N),
    ∃ Λ : ℝ, 0 ≤ Λ ∧ Λ ^ 4 ≤ ∑ x ∈ st_bl b, φ x ^ 4 ∧
      flB_ξ q b φ ≤ C₅ * (Λ + norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ) := by
  obtain ⟨C, hC, H⟩ := sob_lemma5 4 P 16
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro L N j _ q hP hl hL hj hN b φ
  have hR : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast (by omega : 0 < L)) j
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne (by positivity) (NeZero.ne L) j
  have hS : 0 ≤ ∑ x ∈ st_bl b, φ x ^ 4 := sum_nonneg fun _ _ => by positivity
  have h2 : 2 ≤ L ^ j := (by omega : 2 ≤ L).trans (Nat.le_self_pow (by omega) L)
  have h3 : (2 * 16 + 2) * L ^ j ≤ L ^ N := by
    calc (2 * 16 + 2) * L ^ j ≤ L * L ^ j := by gcongr
      _ = L ^ (j + 1) := by ring
      _ ≤ L ^ N := Nat.pow_le_pow_right (by omega) hN.le
  have h := H (L ^ N) (L ^ j) h2 h3 (st_co b) (mom_l q.l₀ L j) hl0 4 (by norm_num) φ
  subst hP
  set Λ := sob_Lq (sob_bl (st_co b) (L ^ j)) (mom_l q.l₀ L j) 4 φ with hΛ
  have L0 : 0 ≤ Λ := by unfold sob_Lq at hΛ; rw [hΛ]; positivity
  refine ⟨Λ, L0, ?_, ?_⟩
  · have hav : 0 ≤ (∑ x ∈ st_bl b, |φ x / mom_l q.l₀ L j| ^ (4 : ℝ)) / (st_bl b).card := by positivity
    have e1 : Λ ^ 4 = (∑ x ∈ st_bl b, |φ x / mom_l q.l₀ L j| ^ (4 : ℝ)) / (st_bl b).card := by
      rw [hΛ, sob_Lq]
      show _ = (∑ x ∈ sob_bl (st_co b) (L ^ j), |φ x / mom_l q.l₀ L j| ^ (4 : ℝ)) / (sob_bl (st_co b) (L ^ j)).card
      rw [← Real.rpow_natCast]; exact (Real.rpow_mul hav _ _).symm.trans (by norm_num; rfl)
    have e2 : ∀ x, |φ x / mom_l q.l₀ L j| ^ (4 : ℝ) = φ x ^ 4 * (((L : ℝ) ^ j) ^ 4 / (q.l₀ : ℝ) ^ 4) := fun x => by
      have : (0 : ℝ) < q.l₀ := by positivity
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, flB_x4, flB_l_eq]; field_simp
    have hl4 : (1 : ℝ) ≤ (q.l₀ : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hl)
    rw [e1, sum_congr rfl fun x _ => e2 x, ← sum_mul, stD_card (by omega)]
    push_cast
    rw [show (∑ x ∈ st_bl b, φ x ^ 4) * (((L : ℝ) ^ j) ^ 4 / (q.l₀ : ℝ) ^ 4) / ((L : ℝ) ^ j) ^ 4 = (∑ x ∈ st_bl b, φ x ^ 4) / (q.l₀ : ℝ) ^ 4 by field_simp]
    exact div_le_self hS hl4
  · refine h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg L0 (apply_nonneg _ _)))

/-- The size of the field on the block. -/
theorem flB_fld (hl : 0 < q.l₀) (b : st_Blk L N j) (φ : st_Fld L N) {x} (hx : x ∈ st_bl b) : |φ x| ≤ mom_l q.l₀ L j * flB_ξ q b φ :=
  norm_abs_le_PhiY (mom_l_ne hl.ne' (NeZero.ne L) j) q.P φ (stD_bl_nb b (k := 16) (by norm_num) hx)
theorem flB_s4 (hj : j ≤ N) (hl : 0 < q.l₀) (b : st_Blk L N j) (φ : st_Fld L N) : ∑ x ∈ st_bl b, φ x ^ 4 ≤ (q.l₀ : ℝ) ^ 4 * flB_ξ q b φ ^ 4 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  calc _ ≤ (st_bl b).card • ((mom_l q.l₀ L j : ℝ) * flB_ξ q b φ) ^ 4 := sum_le_card_nsmul _ _ _ fun x hx => by
        rw [← flB_x4]; gcongr; exact flB_fld hl b φ hx
    _ = _ := by rw [stD_card hj, nsmul_eq_mul, flB_l_eq]; push_cast; field_simp
theorem flB_s2 (hj : j ≤ N) (hl : 0 < q.l₀) (b : st_Blk L N j) (φ : st_Fld L N) :
    (((L : ℝ) ^ j) ^ 4 * (mom_l q.l₀ L j : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_bl b, φ x ^ 2 ≤ flB_ξ q b φ ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl' : (0 : ℝ) < q.l₀ := hl
  have h : ∑ x ∈ st_bl b, φ x ^ 2 ≤ (st_bl b).card • ((mom_l q.l₀ L j : ℝ) * flB_ξ q b φ) ^ 2 := sum_le_card_nsmul _ _ _ fun x hx => by
    rw [← sq_abs]; gcongr; exact flB_fld hl b φ hx
  rw [stD_card hj, nsmul_eq_mul] at h
  rw [inv_mul_le_iff₀ (by rw [flB_l_eq]; positivity)]
  refine h.trans (le_of_eq ?_); push_cast; ring

/-- The bounds in the form of `stD_Co`. -/
theorem flB_co (hj : j ≤ N) (hP : 2 ≤ q.P) (hl : 1 ≤ q.l₀) (hC : 1 ≤ C₁) (hg : 0 < g) (hgs : C₁ * g ≤ 1 / 44) (hG : g / 4 ≤ G) (hG' : G ≤ 4 * g)
    (H : flB_VB q j g G C₁ V) (b : st_Blk L N j) :
    stD_Co (st_bl b) (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (((L : ℝ) ^ j) ^ 4) (g / 8) (5 * g) (C₁ * g) (24 * (C₁ * g))
      (fun x => V x one) (fun x => 4 * V x four) (fun x => 2 * V x two) (stD_Gr V (st_bl b)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne (by positivity) (NeZero.ne L) j
  have hN : NeZero (L ^ N) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hε : C₁ * g ^ 2 ≤ g / 44 := by nlinarith
  have hd : ∀ x, |(4 * V x four).re - G| ≤ C₁ * g ^ 2 := fun x => by
    have := (Complex.abs_re_le_norm (4 * V x four - (G : ℂ))).trans (H.g4 x); simpa using this
  have hn : ∀ x, ‖4 * V x four‖ ≤ G + C₁ * g ^ 2 := fun x => by
    have := norm_add_le (4 * V x four - (G : ℂ)) (G : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ G)] at this
    linarith [H.g4 x]
  have G2 := stD_T_Gr (R := ((L ^ j : ℕ) : ℝ≥0)) hl0 (by exact_mod_cast pow_ne_zero j (NeZero.ne L)) hP (Y := st_nb 16 b) (s := st_bl b)
    (fun x hx => stD_near_nb hx (by norm_num)) (A := V) (n := ((L : ℝ) ^ j) ^ 4) (m := C₁ * g) (by positivity) (by rw [stD_card hj]; push_cast; exact le_rfl)
    (by positivity) fun x _ S h1 h2 h4 => by
      have h := H.rest x S h4
      have f : st_fac S = 1 := by cases S <;> simp_all [st_fac]
      have p : sY_deg S = 2 := by cases S <;> simp_all [sY_deg]
      rw [st_w, f, p] at h
      refine le_trans (le_of_eq ?_) h
      push_cast; ring
  refine ⟨fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, G2.1, G2.2⟩
  · have := (abs_le.1 (hd x)).1; linarith
  · have := (abs_le.1 (hd x)).1; have := hn x; linarith
  · have := hn x; linarith
  · have h := H.rest x one (by decide)
    simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, mul_one, div_one] at h
    calc _ = (L : ℝ) ^ (4 * j) * ‖V x one‖ := by ring
      _ ≤ _ := h.trans (hgs.trans (by norm_num))
  · have h := H.rest x two (by decide)
    simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one] at h
    refine le_trans (le_of_eq ?_) h
    rw [norm_mul]; norm_num; ring

theorem flB_T (hj : j ≤ N) (hP : 2 ≤ q.P) (hl : 1 ≤ q.l₀) (hC : 1 ≤ C₁) (hg : 0 < g) (hgs : C₁ * g ≤ 1 / 44) (hG : g / 4 ≤ G) (hG' : G ≤ 4 * g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (H : flB_VB q j g G C₁ V) (b : st_Blk L N j) (φ : st_Fld L N) :
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (fun ψ => Complex.exp (-st_Vb V b ψ)) φ ≤ ENNReal.ofReal (Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) *
      Real.exp ((614660 + 6250 * (q.l₀ : ℝ) ^ 4) - g * ∑ x ∈ st_bl b, φ x ^ 4 / 128 + 150 * C₁ * g * (1 + flB_ξ q b φ) ^ 2)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne (by positivity) (NeZero.ne L) j
  have hl' : (0 : ℝ) < q.l₀ := by positivity
  have g1 : g ≤ 1 := by nlinarith
  have co := flB_co hj hP hl hC hg hgs hG hG' H b
  have R := stD_raw (stD_bl_nb b (by norm_num)) hl0 (by positivity) (by rw [stD_card hj]; push_cast; exact le_rfl) (by positivity : 0 ≤ C₁ * g) (by linarith)
    (by positivity : 0 ≤ 24 * (C₁ * g)) (by positivity) (by positivity) co co φ 0 (t := 0) le_rfl zero_le_one
  have e : (fun ψ : st_Fld L N => Complex.exp (-st_Vb V b ψ)) = fun ψ => Complex.exp (-(((1 - 0 : ℝ) : ℂ) * lat_U (st_bl b) (fun x => V x one) (fun x => 4 * V x four) (fun x => 2 * V x two)
      (stD_Gr V (st_bl b)) ψ + ((0 : ℝ) : ℂ) * lat_U (st_bl b) (fun x => V x one) (fun x => 4 * V x four) (fun x => 2 * V x two) (stD_Gr V (st_bl b)) (ψ + 0))) := by
    funext ψ; rw [st_Vb, stD_VX_eq]; simp
  rw [e]
  refine R.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  simp only [zero_smul, add_zero, map_zero]
  set s := ∑ x ∈ st_bl b, φ x ^ 4 with hs
  have s0 : 0 ≤ s := sum_nonneg fun _ _ => by positivity
  have s2 := flB_s2 hj (by positivity : 0 < q.l₀) b φ
  set ξ := flB_ξ q b φ with hξ
  have ξ0 : 0 ≤ ξ := apply_nonneg _ _
  have a1 : ((L : ℝ) ^ j) ^ 4 * (mom_l q.l₀ L j : ℝ) ^ 4 = (q.l₀ : ℝ) ^ 4 := by rw [flB_l_eq]; field_simp
  have a2 : 1250 * (5 * g) * ((L : ℝ) ^ j) ^ 4 * (mom_l q.l₀ L j : ℝ) ^ 4 ≤ 6250 * (q.l₀ : ℝ) ^ 4 := by
    rw [mul_assoc, a1]; have : (0 : ℝ) ≤ (q.l₀ : ℝ) ^ 4 := by positivity
    nlinarith
  have a3 : flB_Q G (flB_M0 δ g L j) b φ ≤ g * s / 128 + 614656 := by
    have hM : 0 < flB_M0 δ g L j := by unfold flB_M0; positivity
    have k1 : ∑ x ∈ st_bl b, conv_q (flB_M0 δ g L j) (φ x) ≤ s / 128 + 614656 * (δ ^ 4 * g⁻¹) := by
      calc _ ≤ ∑ x ∈ st_bl b, (φ x ^ 4 / 128 + 614656 * flB_M0 δ g L j ^ 4) := sum_le_sum fun x _ => flB_q_split hM _
        _ = _ := by
          rw [sum_add_distrib, ← sum_div, sum_const, stD_card hj, nsmul_eq_mul, flB_M0, mul_pow, mul_pow, flB_g4 hg]; push_cast; field_simp; rw [hs]; ring
    have gi : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
    calc flB_Q G (flB_M0 δ g L j) b φ ≤ (4 * g) / 4 * (s / 128 + 614656 * (δ ^ 4 * g⁻¹)) := by
          unfold flB_Q
          exact mul_le_mul (by linarith) k1 (sum_nonneg fun x _ => conv_q_nonneg _ _) (by positivity)
      _ = g * s / 128 + 614656 * δ ^ 4 := by linear_combination 614656 * δ ^ 4 * gi
      _ ≤ _ := by have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
                  linarith
  have a4 : 2 * (C₁ * g) * ((((L : ℝ) ^ j) ^ 4 * (mom_l q.l₀ L j : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_bl b, φ x ^ 2) ≤ 2 * (C₁ * g) * (1 + ξ) ^ 2 := by
    gcongr; exact s2.trans (by nlinarith)
  have a5 : norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ = ξ := rfl
  have a6 : 0 ≤ C₁ * g * (1 + ξ) ^ 2 := by positivity
  have a7 : g * ∑ x ∈ st_bl b, φ x ^ 4 / 128 = g * s / 128 := by rw [← sum_div, mul_div_assoc]
  rw [a5, a7]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem flB_val (hj : j ≤ N) (hP : 2 ≤ q.P) (hl : 1 ≤ q.l₀) (hC : 1 ≤ C₁) (hg : 0 < g) (hgs : C₁ * g ≤ 1 / 44) (hG : g / 4 ≤ G) (hG' : G ≤ 4 * g)
    (hδ : 0 < δ) (H : flB_VB q j g G C₁ V) (b : st_Blk L N j) (φ : st_Fld L N) :
    ‖Complex.exp (-st_Vb V b φ)‖ ≤ Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) *
      Real.exp (C₁ * g ^ 2 / 4 * ∑ x ∈ st_bl b, φ x ^ 4 + 26 * C₁ * g * (1 + flB_ξ q b φ) ^ 2) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl' : (0 : ℝ) < q.l₀ := by positivity
  have co := flB_co hj hP hl hC hg hgs hG hG' H b
  have hξ : 0 ≤ flB_ξ q b φ := apply_nonneg _ _
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hM : 0 ≤ flB_M0 δ g L j := by unfold flB_M0; positivity
  set s := ∑ x ∈ st_bl b, φ x ^ 4 with hs
  set ξ := flB_ξ q b φ with hξd
  have b1 : ‖stD_Gr V (st_bl b) φ‖ ≤ 24 * (C₁ * g) * (1 + ξ) ^ 2 := by
    have h2 := co.grad φ
    have h3 := norm_enorm_le_T (norm_Phi (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P) (stD_Gr V (st_bl b)) φ
    have h1 := le_trans h3 h2
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have b2 : ∀ x ∈ st_bl b, G / 4 * conv_q (flB_M0 δ g L j) (φ x) - C₁ * g ^ 2 / 4 * φ x ^ 4 - C₁ * g * (1 + ξ) ^ 2 * (2 * (((L : ℝ) ^ j) ^ 4)⁻¹) ≤
      (V x one + 4 * V x four / 4 * (φ x : ℂ) ^ 4 + 2 * V x two / 2 * (φ x : ℂ) ^ 2).re := fun x hx => by
    have x4 : 0 ≤ φ x ^ 4 := by positivity
    have e : (V x one + 4 * V x four / 4 * (φ x : ℂ) ^ 4 + 2 * V x two / 2 * (φ x : ℂ) ^ 2).re = (V x one).re + (4 * V x four).re / 4 * φ x ^ 4 + (2 * V x two).re / 2 * φ x ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
      norm_num [Complex.div_re]
    rw [e]
    have hd := (abs_le.1 ((Complex.abs_re_le_norm (4 * V x four - (G : ℂ))).trans (H.g4 x))).1
    rw [Complex.sub_re, Complex.ofReal_re] at hd
    have c1 : -(C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹) ≤ (V x one).re := by
      have h := H.rest x one (by decide)
      simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, mul_one, div_one] at h
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (V x one))).1
      have h3 : ‖V x one‖ ≤ C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_mul, mul_comm j 4, mul_comm]; exact h
      linarith
    have c2 : -(C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹ * ξ ^ 2) ≤ (2 * V x two).re / 2 * φ x ^ 2 := by
      have h := co.mass x hx
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (2 * V x two))).1
      have hf : φ x ^ 2 ≤ ((mom_l q.l₀ L j : ℝ) * ξ) ^ 2 := by rw [← sq_abs]; gcongr; exact flB_fld (by positivity) b φ hx
      have m0 : 0 < (mom_l q.l₀ L j : ℝ) := by rw [flB_l_eq]; positivity
      have h3 : ‖2 * V x two‖ * φ x ^ 2 ≤ C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹ * ξ ^ 2 := by
        calc _ ≤ ‖2 * V x two‖ * ((mom_l q.l₀ L j : ℝ) * ξ) ^ 2 := by gcongr
          _ = ‖2 * V x two‖ * (((L : ℝ) ^ j) ^ 4 * (mom_l q.l₀ L j : ℝ) ^ 2) * ((((L : ℝ) ^ j) ^ 4)⁻¹ * ξ ^ 2) := by field_simp
          _ ≤ C₁ * g * ((((L : ℝ) ^ j) ^ 4)⁻¹ * ξ ^ 2) := by gcongr
          _ = _ := by ring
      have h4 : -(‖2 * V x two‖ * φ x ^ 2) ≤ (2 * V x two).re * φ x ^ 2 := by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have h5 : 0 ≤ ‖2 * V x two‖ * φ x ^ 2 := by positivity
      linarith
    have c3 := conv_q_le_pow hM (φ x)
    have c4 : (G - C₁ * g ^ 2) / 4 * φ x ^ 4 ≤ (4 * V x four).re / 4 * φ x ^ 4 := by gcongr; linarith
    have c5 : G / 4 * conv_q (flB_M0 δ g L j) (φ x) ≤ G / 4 * φ x ^ 4 := mul_le_mul_of_nonneg_left c3 (by linarith)
    have c6 : 0 ≤ C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹ := by positivity
    have c7 : C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹ * (1 + ξ ^ 2) ≤ C₁ * g * (((L : ℝ) ^ j) ^ 4)⁻¹ * (2 * (1 + ξ) ^ 2) := by gcongr; nlinarith
    linarith
  have b3 := sum_le_sum b2
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, stD_card hj, nsmul_eq_mul, ← hs] at b3
  have b4 : (((L ^ j) ^ 4 : ℕ) : ℝ) * (C₁ * g * (1 + ξ) ^ 2 * (2 * (((L : ℝ) ^ j) ^ 4)⁻¹)) = 2 * (C₁ * g * (1 + ξ) ^ 2) := by push_cast; field_simp
  rw [b4] at b3
  have b5 : (st_Vb V b φ).re = ∑ x ∈ st_bl b, (V x one + 4 * V x four / 4 * (φ x : ℂ) ^ 4 + 2 * V x two / 2 * (φ x : ℂ) ^ 2).re + (stD_Gr V (st_bl b) φ).re := by
    rw [st_Vb, stD_VX_eq, lat_U, Complex.add_re, Complex.re_sum]
  have b6 := (abs_le.1 (Complex.abs_re_le_norm (stD_Gr V (st_bl b) φ))).1
  rw [Complex.neg_re, b5]
  unfold flB_Q
  linarith
end Rg
