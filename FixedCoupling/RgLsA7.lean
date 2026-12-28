import FixedCoupling.RgLnA7
/-!
Package S4b (first half), part 7: **Lemma 4** for `P ≥ 4` (the version `ln_lemma4` of package S4a needs `P ≥ 6`, but `sh_LastThm` has only `P ≥ 4`).
Repair: a term where the field `χ` carries one or two differences needs no summation by parts, absolute values suffice:
`g ∑_x |D^aχ(x)| |D^bζ(x)|`, `|a| ≥ 1`, is of the size `g h S³ r⁻²`.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
section
variable {n : ℕ} [NeZero n] {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {C r : ℝ} {S : ℕ} {h : ℝ≥0} {P : ℕ} {q : ℝ}

/-- The fluctuation at one site. -/
lemma lsA_site (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 0 < r) (hD : ln_Dec Γ C r 4) (b : List (Fin 4 × Bool)) (hb : b.length ≤ 2) (hq : 2 ≤ q) (x : norm_Site 4 n) :
    eLpNorm (fun z : norm_Site 4 n → ℝ => mom_D b z x - ∫ w, mom_D b w x ∂(mom_ga Γ)) (ENNReal.ofReal q) (mom_ga Γ) ≤
      ENNReal.ofReal ((ln_Dn q 1).toReal * (√C * (r ^ (b.length + 1))⁻¹)) := by
  classical
  have H := ln_prod_ga Γ (fun (_ : Fin 1) y => ln_ev b y) (Pi.single x 1) univ hq
  simp only [ln_ev_apply, univ_unique, prod_singleton, card_singleton] at H
  have e1 : (fun z : norm_Site 4 n → ℝ => ∑ y, (Pi.single x (1:ℝ) : norm_Site 4 n → ℝ) y * (mom_D b z y - ∫ w, mom_D b w y ∂(mom_ga Γ))) =
      fun z => mom_D b z x - ∫ w, mom_D b w x ∂(mom_ga Γ) := by
    funext z; rw [sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_mul]) (by simp), Pi.single_eq_same, one_mul]
  rw [e1] at H
  refine H.trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ln_Dn_ne q 1)]
  refine mul_le_mul_right ?_ _
  have e2 : ({default} : Finset (Fin 1)).powerset.erase ∅ = {{default}} := by decide
  rw [e2, sum_singleton]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [sdiff_self, bot_eq_empty, prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one, prod_singleton, one_mul]
  rw [sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy]) (by simp), sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy]) (by simp)]
  rw [Pi.single_eq_same, one_mul, one_mul, ln_ev_cov hΓ]
  have h1 := (le_abs_self _).trans (hD b b (by omega) x x)
  have h0 : (cov_len (x - x) : ℝ) = 0 := by simp [cov_len]
  rw [h0, add_zero] at h1
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by linarith), show r ^ (b.length + b.length + 2) = (r ^ (b.length + 1)) ^ 2 by ring, ← inv_pow, Real.sqrt_sq (by positivity)]

/-- A linear term with absolute values. -/
lemma lsA_OK_abs (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 0 < r) (hD : ln_Dec Γ C r 4) (z : norm_Site 4 n) (hh : h ≠ 0) (hS : 1 ≤ S) (hq : 2 ≤ q)
    {a b : List (Fin 4 × Bool)} (ha : a.length ≤ P) (hb : b.length ≤ 2) {v : norm_Site 4 n → ℝ} {G : ℝ} (hG : 0 ≤ G) (hv : ∀ x, |v x| ≤ G) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b))
      (h * (S:ℝ)⁻¹ ^ a.length * (S ^ 4 * (G * ((ln_Dn q 1).toReal * (√C * (r ^ (b.length + 1))⁻¹))))) := by
  classical
  set Nn : norm_Site 4 n → (norm_Site 4 n → ℝ) → ℝ := fun x ζ => mom_D b ζ x - ∫ w, mom_D b w x ∂(mom_ga Γ) with hNn
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  have hSn : (S : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
  have hD0 : 0 ≤ (ln_Dn q 1).toReal := ENNReal.toReal_nonneg
  have hcN : ∀ x, Continuous (Nn x) := fun x => ((ln_ev b x).continuous.congr fun ζ => ln_ev_apply b x ζ).sub continuous_const
  have e : ∀ ζ, ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ζ = fun χ => ln_Mz z S (fun _ : Fin 1 => a) (fun x => v x * Nn x ζ) fun _ => χ := fun ζ => by
    funext χ; rw [ln_Mz_apply, ln_Fz]; exact sum_congr rfl fun x _ => by simp [hNn]; ring
  refine ⟨by positivity, fun ζ => ?_, fun ζ => h * (S:ℝ)⁻¹ ^ a.length * ∑ x ∈ ln_box z S, |v x| * |Nn x ζ|, ?_, fun ζ => by positivity, fun ζ χ => ?_, ?_⟩
  · rw [e]
    exact (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi' fun _ => contDiff_id)
  · exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul (hcN x).abs)
  · rw [e]
    refine (ln_diag _ _ (B := h * (S:ℝ)⁻¹ ^ a.length * ∑ x ∈ ln_box z S, |v x| * |Nn x ζ|) (fun u hu => ?_) χ).trans (mul_le_mul_right (pow_le_pow_right₀ le_self_add (by norm_num)) _)
    rw [ln_Mz_apply, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [Fin.prod_univ_one, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := (norm_Phi_le_iff (R := (S:ℝ≥0)) (P := P) hh (u 0) zero_le_one).1 (hu 0) a.length ha (fun i => a.get i) x
    rw [one_mul] at h1
    have e3 : norm_diffs (fun i => a.get i) (u 0) x = mom_D a (u 0) x := by rw [mom_diffs_eq, List.ofFn_get]
    rw [e3] at h1
    push_cast at h1
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    first | exact h1 | (rw [mul_comm]; exact h1)
  · have hc0 : 0 ≤ h * (S:ℝ)⁻¹ ^ a.length := by positivity
    have e2 : (fun ζ => h * (S:ℝ)⁻¹ ^ a.length * ∑ x ∈ ln_box z S, |v x| * |Nn x ζ|) = (h * (S:ℝ)⁻¹ ^ a.length) • ∑ x ∈ ln_box z S, |v x| • fun ζ => |Nn x ζ| := by
      funext ζ; simp [Finset.sum_apply]
    have hq1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [e2, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc0, ENNReal.ofReal_mul hc0]
    refine mul_le_mul_right ((eLpNorm_sum_le hq1).trans ?_) _
    have h2 : ∀ x ∈ ln_box z S, eLpNorm (|v x| • fun ζ => |Nn x ζ|) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (G * ((ln_Dn q 1).toReal * (√C * (r ^ (b.length + 1))⁻¹))) := by
      intro x _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_abs, ENNReal.ofReal_mul hG]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hv x)) ((eLpNorm_mono (hcN x).abs.aestronglyMeasurable fun ζ => ?_).trans (lsA_site hΓ hC hr hD b hb hq x))
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (S:ℝ) ^ 4)]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ln_box_card z S)

/-- **A quadratic term** with `|a| + |b| ≤ 2` differences and `|v| ≤ G r^{|a|+|b|-2}`. -/
theorem lsA_OK_Qd (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 4 ≤ P) (hq : 2 ≤ q) {a b : List (Fin 4 × Bool)} (hab : a.length + b.length ≤ 2) {v : norm_Site 4 n → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hv : ∀ x, |v x| ≤ G * (r ^ (a.length + b.length) * (r ^ 2)⁻¹)) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Qd Γ z S v a b) (2 ^ 20 * ln_Kq q C * G * ln_Eps S r h) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have hS : 1 ≤ S := by exact_mod_cast hS0
  have hq1 : 1 ≤ q := by linarith
  have hl := ln_Cp_nonneg q C
  have T := fun c hc hc0 => ln_Set_box (c := c) hΓ hC hr hrS hD z hc hc0
  obtain ⟨hs1, hs2⟩ := ln_lam_facts hr0 hrS
  have hKn := ln_Kq_nonneg q C
  have hh0 : (0:ℝ) ≤ h := h.2
  -- the two terms linear in `ζ`
  have lin : ∀ a b : List (Fin 4 × Bool), a.length + b.length ≤ 2 → (∀ x, |v x| ≤ G * (r ^ (a.length + b.length) * (r ^ 2)⁻¹)) →
      ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) (1024 * ln_Kq q C * G * (h * S ^ 3 * (r ^ 2)⁻¹)) := by
    intro a b hab hv
    by_cases ha0 : a.length = 0
    swap
    · refine (lsA_OK_abs hΓ hC hr0 hD z hh hS hq (a := a) (b := b) (by omega) (by omega) (G := G * (r ^ (a.length + b.length) * (r ^ 2)⁻¹)) (by positivity) hv).mono ?_
      have c1 := ln_Cp_le q C (m := 1) (by norm_num)
      have c2 : (ln_Dn q 1).toReal * √C ≤ ln_Cp q C 1 := by
        have hs : 1 ≤ ∑ k ∈ range (1 + 1), ln_M k :=
          (ln_M_one 0).trans (single_le_sum (f := ln_M) (fun k _ => zero_le_one.trans (ln_M_one k)) (mem_range.2 (by norm_num)))
        have hD0 : 0 ≤ (ln_Dn q 1).toReal := ENNReal.toReal_nonneg
        rw [ln_Cp, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hD0
        have : √C ≤ √(1000 * (∑ k ∈ range (1 + 1), ln_M k) ^ 2 * C ^ 1) := by
          refine Real.sqrt_le_sqrt ?_
          have h1 : (1:ℝ) ≤ 1000 * (∑ k ∈ range (1 + 1), ln_M k) ^ 2 := by nlinarith
          rw [pow_one]; nlinarith
        linarith [Real.sqrt_nonneg (1000 * (∑ k ∈ range (1 + 1), ln_M k) ^ 2 * C ^ 1)]
      have c3 := c2.trans c1
      have c4 : (S:ℝ)⁻¹ ^ a.length * (S ^ 4 * (r ^ (a.length + b.length) * (r ^ 2)⁻¹ * (r ^ (b.length + 1))⁻¹)) ≤ S ^ 3 * (r ^ 2)⁻¹ := by
        obtain h | h : a.length = 1 ∨ a.length = 2 := by omega
        · rw [h]; refine le_of_eq ?_; rw [show r ^ (1 + b.length) = r ^ (b.length + 1) by ring]; field_simp
        · rw [h]
          calc _ = (S:ℝ) ^ 2 * r * (r ^ 2)⁻¹ := by rw [show r ^ (2 + b.length) = r ^ (b.length + 1) * r by ring]; field_simp
            _ ≤ S ^ 2 * S * (r ^ 2)⁻¹ := by gcongr
            _ = _ := by ring
      have c5 : 0 ≤ (S:ℝ)⁻¹ ^ a.length * (S ^ 4 * (r ^ (a.length + b.length) * (r ^ 2)⁻¹ * (r ^ (b.length + 1))⁻¹)) := by positivity
      calc _ = h * G * (((ln_Dn q 1).toReal * √C) * ((S:ℝ)⁻¹ ^ a.length * (S ^ 4 * (r ^ (a.length + b.length) * (r ^ 2)⁻¹ * (r ^ (b.length + 1))⁻¹)))) := by ring
        _ ≤ h * G * (ln_Kq q C * (S ^ 3 * (r ^ 2)⁻¹)) := by gcongr
        _ ≤ 1024 * (h * G * (ln_Kq q C * (S ^ 3 * (r ^ 2)⁻¹))) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    have hX : 0 ≤ (if b.length = 0 then 4 * (S:ℝ) else if b.length = 1 then √(ln_lam r (4 * S)) else r⁻¹) := by split_ifs <;> positivity
    refine (ln_OK_Fz (by norm_num) z hS hSn hv (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) hh (fun _ => by omega) hq1
      (K := ln_Cp q C 1 * ((S:ℝ) ^ 2 * if b.length = 0 then 4 * (S:ℝ) else if b.length = 1 then √(ln_lam r (4 * S)) else r⁻¹)) (by have := hl 1; positivity)
      fun c hc hc0 => ln_z1 (T c hc hc0) b (by omega) hq).mono ?_
    have h1 := ln_lin_le hr0 hrS (by linarith) hs2 (a := a.length) (b := b.length) (by omega)
    set X := (if b.length = 0 then 4 * (S:ℝ) else if b.length = 1 then √(ln_lam r (4 * S)) else r⁻¹)
    have c1 := ln_Cp_le q C (m := 1) (by norm_num)
    have := hl 1
    simp only [pow_one, univ_unique, sum_const, card_singleton, one_smul]
    calc _ = 256 * h * G * (r ^ 2)⁻¹ * ln_Cp q C 1 * S ^ 2 * ((S:ℝ)⁻¹ ^ a.length * r ^ (a.length + b.length) * X) := by ring
      _ ≤ 256 * h * G * (r ^ 2)⁻¹ * ln_Kq q C * S ^ 2 * (4 * S) := by gcongr
      _ = _ := by ring
  have t1 := lin a b hab hv
  have t2 := lin b a (by omega) (by simpa [add_comm] using hv)
  have t3 : ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Fz Γ z S v (fun _ : Fin 0 => []) ![a, b]) (16 * ln_Kq q C * G * (S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S)))) := by
    refine (ln_OK_Fz (by norm_num) z hS hSn hv (fun _ : Fin 0 => []) ![a, b] hh (by simp) hq1
      (K := ln_Cp q C 2 * ((S:ℝ) ^ 2 * ((r ^ (a.length + b.length))⁻¹ * √(ln_lam r (4 * S))))) (by have := hl 2; positivity) fun c hc hc0 => ?_).mono ?_
    · by_cases h0 : a.length + b.length = 0
      · have ha : a = [] := List.length_eq_zero_iff.1 (by omega)
        have hb : b = [] := List.length_eq_zero_iff.1 (by omega)
        subst ha; subst hb
        have e : (![[], []] : Fin 2 → List (Fin 4 × Bool)) = fun _ => [] := by funext i; fin_cases i <;> rfl
        rw [e]; simpa using ln_z2 (T c hc hc0) hq
      · refine (ln_zz (T c hc hc0) a b (by omega) hab hq).trans (ENNReal.ofReal_le_ofReal ?_)
        have := hl 2
        gcongr
        exact le_mul_of_one_le_right (by positivity) hs1
    · have c2 := ln_Cp_le q C (m := 2) (by norm_num)
      simp only [pow_zero, univ_eq_empty, sum_empty, one_mul]
      have hrk : r ^ (a.length + b.length) ≠ 0 := by positivity
      have hs0 : 0 ≤ √(ln_lam r (4 * S)) := Real.sqrt_nonneg _
      calc _ = 16 * G * (r ^ 2)⁻¹ * ln_Cp q C 2 * S ^ 2 * √(ln_lam r (4 * S)) := by field_simp
        _ ≤ 16 * G * (r ^ 2)⁻¹ * ln_Kq q C * S ^ 2 * √(ln_lam r (4 * S)) := by gcongr
        _ = _ := by ring
  have e : ln_Qd Γ z S v a b = fun ζ χ => (ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ζ χ + ln_Fz Γ z S v (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) ζ χ) +
      ln_Fz Γ z S v (fun _ : Fin 0 => []) ![a, b] ζ χ := by funext ζ χ; exact ln_Qd_eq Γ z S v a b ζ χ
  rw [e]
  refine ((t1.add hq1 t2).add hq1 t3).mono ?_
  have hs0 : 0 ≤ √(ln_lam r (4 * S)) := Real.sqrt_nonneg _
  calc _ = ln_Kq q C * G * (2048 * (h * S ^ 3 * (r ^ 2)⁻¹) + 16 * (S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S)))) := by ring
    _ ≤ ln_Kq q C * G * (1048576 * (h * S ^ 3 * (r ^ 2)⁻¹) + 1048576 * (S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S))) +
        (1048576 * (h ^ 2 * S ^ 2 * √(ln_lam r (4 * S))) + 1048576 * (h ^ 3 * S ^ 3))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 1048576 * ((h:ℝ) ^ 2 * S ^ 2 * √(ln_lam r (4 * S))) + 1048576 * (h ^ 3 * S ^ 3) := by positivity
        refine (add_le_add ?_ ?_).trans (le_add_of_nonneg_right this) <;> gcongr <;> norm_num
    _ = _ := by rw [ln_Eps]; ring

/-- One monomial. -/
lemma lsA_OK_mon (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 4 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) (s : sY_Idx 4) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (fun ζ χ => ∑ x ∈ ln_box z S, V x s * (st_mon s (χ + ζ) x - ∫ w, st_mon s (χ + w) x ∂(mom_ga Γ)))
      (4 * (2 ^ 20 * ln_Kq q C * G * ln_Eps S r h)) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hE : 0 ≤ 2 ^ 20 * ln_Kq q C * G * ln_Eps S r h := by
    have := ln_Kq_nonneg q C; have : (0:ℝ) ≤ h := h.2
    unfold ln_Eps; positivity
  by_cases h1 : s = one
  · subst h1
    have e : (fun ζ χ : norm_Site 4 n → ℝ => ∑ x ∈ ln_box z S, V x one * (st_mon one (χ + ζ) x - ∫ w, st_mon one (χ + w) x ∂(mom_ga Γ))) = fun _ _ => 0 := by
      funext ζ χ; exact sum_eq_zero fun x _ => by simp [st_mon]
    rw [e]; exact ln_OK_zero.mono (by linarith)
  by_cases h4 : s = four
  · subst h4
    exact (ln_OK_Qt hΓ hC hr hrS hD hSn z hh (by omega) hq hV.c4).mono (by linarith)
  obtain ⟨c, a, b, hc, hab, hf⟩ := ln_mon_list (n := n) s h1 h4
  have e : (fun ζ χ : norm_Site 4 n → ℝ => ∑ x ∈ ln_box z S, V x s * (st_mon s (χ + ζ) x - ∫ w, st_mon s (χ + w) x ∂(mom_ga Γ))) =
      fun ζ χ => ∑ i, ln_Qd Γ z S (fun x => V x s * c i) (a i) (b i) ζ χ := by
    funext ζ χ
    simp only [ln_Qd]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [hf]
    have hi : ∀ i, Integrable (fun w : norm_Site 4 n → ℝ => mom_D (a i) (χ + w) x * mom_D (b i) (χ + w) x) (mom_ga Γ) := fun i => by
      have ia : Integrable (fun w : norm_Site 4 n → ℝ => mom_D (a i) w x) (mom_ga Γ) := by simpa using ln_int_D Γ (fun _ : Fin 1 => a i) x
      have ib : Integrable (fun w : norm_Site 4 n → ℝ => mom_D (b i) w x) (mom_ga Γ) := by simpa using ln_int_D Γ (fun _ : Fin 1 => b i) x
      have iab : Integrable (fun w : norm_Site 4 n → ℝ => mom_D (a i) w x * mom_D (b i) w x) (mom_ga Γ) := by
        simpa [Fin.prod_univ_two] using ln_int_D Γ ![a i, b i] x
      refine ((((integrable_const (mom_D (a i) χ x * mom_D (b i) χ x)).add (ib.const_mul (mom_D (a i) χ x))).add (ia.const_mul (mom_D (b i) χ x))).add iab).congr
        (ae_of_all _ fun w => ?_)
      simp only [map_add, Pi.add_apply]; ring
    rw [integral_finsetSum _ fun i _ => (hi i).const_mul (c i), ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; ring
  rw [e]
  refine (ln_OK_sum hq1 univ fun i _ => lsA_OK_Qd hΓ hC hr hrS hD hSn z hh hP hq (a := a i) (b := b i) (by rw [hab]; exact ln_dif_le s) hG fun x => ?_).mono (by simp)
  rw [hab, abs_mul]
  calc |V x s| * |c i| ≤ G * (r ^ sY_dif s * (r ^ 2)⁻¹) * 1 := mul_le_mul (hV.c2 x s h1 h4) (hc i) (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- **Lemma 4**, for every radius `h`: `‖A_□‖_{T_h(χ)} ≤ X(ζ) (1 + ‖χ‖_h)⁴`, `‖X‖_q ≤ C' G Eps(h)`. -/
theorem lsA_lemma4 (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 4 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_AV Γ z S V) (2 ^ 27 * ln_Kq q C * G * ln_Eps S r h) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have hE : 0 ≤ ln_Kq q C * G * ln_Eps S r h := by
    have := ln_Kq_nonneg q C; have : (0:ℝ) ≤ h := h.2
    unfold ln_Eps; positivity
  have e : ln_AV Γ z S V = fun ζ χ => ∑ s, ∑ x ∈ ln_box z S, V x s * (st_mon s (χ + ζ) x - ∫ w, st_mon s (χ + w) x ∂(mom_ga Γ)) := by
    funext ζ χ; exact sum_comm
  rw [e]
  refine (ln_OK_sum (by linarith) univ fun s _ => lsA_OK_mon hΓ hC hr hrS hD hSn z hh hP hq hG hV s).mono ?_
  have hc : Fintype.card (sY_Idx 4) = 27 := by decide
  rw [sum_const, card_univ, hc, nsmul_eq_mul]
  push_cast
  nlinarith

/-- **Lemma 4** at `h₂ = 1/r`: `ε₂ = C' G q^{3/2}`, `q^{1/2} = S/r`. -/
theorem lsA_lemma4_h2 (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : (h : ℝ) = r⁻¹) (hP : 4 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_AV Γ z S V) (2 ^ 31 * ln_Kq q C * G * (S / r) ^ 3) := by
  have hr0 : 0 < r := by linarith
  have h0 : h ≠ 0 := fun e => by rw [e] at hh; exact (inv_pos.2 hr0).ne hh
  refine (lsA_lemma4 hΓ hC hr hrS hD hSn z h0 hP hq hG hV).mono ?_
  have h1 := ln_Eps_h2 hr0 hrS
  have := ln_Kq_nonneg q C
  have hq3 : 0 ≤ ((S:ℝ) / r) ^ 3 := by positivity
  rw [hh]
  calc _ ≤ 2 ^ 27 * ln_Kq q C * G * (10 * (S / r) ^ 3) := by gcongr
    _ = 2 ^ 27 * 10 * (ln_Kq q C * G * (S / r) ^ 3) := by ring
    _ ≤ 2 ^ 31 * (ln_Kq q C * G * (S / r) ^ 3) := by gcongr; norm_num
    _ = _ := by ring

/-- **Lemma 4** at `h₁ = u/S`: `ε₁ = C' G q u`. -/
theorem lsA_lemma4_h1 (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    {u K : ℝ} (hh : (h : ℝ) = u / S) (hu : 1 ≤ u) (huq : u ≤ S / r) (hK : 0 ≤ K) (hl : √(ln_lam r (4 * S)) ≤ K * u)
    (hP : 4 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_AV Γ z S V) (2 ^ 28 * (1 + K) * ln_Kq q C * G * ((S / r) ^ 2 * u)) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have h0 : h ≠ 0 := fun e => by rw [e] at hh; exact (div_pos (by linarith) hS0 : 0 < u / S).ne hh
  refine (lsA_lemma4 hΓ hC hr hrS hD hSn z h0 hP hq hG hV).mono ?_
  have h1 := ln_Eps_h1 hr0 hrS hu huq hK hl
  have := ln_Kq_nonneg q C
  rw [hh]
  calc _ ≤ 2 ^ 27 * ln_Kq q C * G * (2 * (1 + K) * ((S / r) ^ 2 * u)) := by gcongr
    _ = _ := by ring
end
end Rg
