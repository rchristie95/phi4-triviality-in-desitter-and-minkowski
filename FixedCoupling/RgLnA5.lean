import FixedCoupling.RgLnA4
/-!
Package S4a, **Lemma 4** of `laststep.md`, part 2: one quartic and one quadratic term. With `λ = 1 + log(4S/r)` and the radius `h`,
`Eps = S² r⁻² √λ + h S³ r⁻² + h² S² √λ + h³ S³`.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {n : ℕ} [NeZero n]

lemma ln_int_D (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) {m : ℕ} (l : Fin m → List (Fin 4 × Bool)) (x : norm_Site 4 n) :
    Integrable (fun w : norm_Site 4 n → ℝ => ∏ i, mom_D (l i) w x) (mom_ga Γ) := by
  have h := MemLp.fun_prod (s := (univ : Finset (Fin m))) (f := fun i w => ln_ev (l i) x w) (μ := mom_ga Γ) (p := fun _ => ((m + 1 : ℕ) : ℝ≥0∞))
    (fun i _ => IsGaussian.memLp_dual (mom_ga Γ) (ln_ev (l i) x) _ (ENNReal.natCast_ne_top _))
  refine h.integrable ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.one_le_inv]
  refine (mul_le_mul_left (b := (m : ℝ≥0∞)) (c := ((m + 1 : ℕ) : ℝ≥0∞)) (by exact_mod_cast Nat.le_succ _) _).trans (ENNReal.mul_inv_le_one _)

lemma ln_i3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g k : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ)
    (c : ℝ) : ∫ w, (c + f w + g w + k w) ∂μ = c + ∫ w, f w ∂μ + ∫ w, g w ∂μ + ∫ w, k w ∂μ := by
  have h1 : Integrable (fun w => c + f w) μ := (integrable_const c).add hf
  have h2 : Integrable (fun w => c + f w + g w) μ := h1.add hg
  rw [integral_add h2 hk, integral_add h1 hg, integral_add (integrable_const c) hf]; simp

lemma ln_int_pow (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (m : ℕ) (x : norm_Site 4 n) : Integrable (fun w : norm_Site 4 n → ℝ => w x ^ m) (mom_ga Γ) := by
  simpa using ln_int_D Γ (fun _ : Fin m => []) x

/-- A quadratic term `∑_{x ∈ □} v(x) (D^a φ D^b φ - E)`, `φ = χ + ζ`. -/
noncomputable def ln_Qd (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ) (a b : List (Fin 4 × Bool))
    (ζ χ : norm_Site 4 n → ℝ) : ℝ :=
  ∑ x ∈ ln_box z S, v x * (mom_D a (χ + ζ) x * mom_D b (χ + ζ) x - ∫ w, mom_D a (χ + w) x * mom_D b (χ + w) x ∂(mom_ga Γ))

/-- The quartic term. -/
noncomputable def ln_Qt (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ) (ζ χ : norm_Site 4 n → ℝ) : ℝ :=
  ∑ x ∈ ln_box z S, v x * ((χ + ζ) x ^ 4 - ∫ w, (χ + w) x ^ 4 ∂(mom_ga Γ))

variable (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ)

lemma ln_Qd_eq (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ) (a b : List (Fin 4 × Bool)) (ζ χ : norm_Site 4 n → ℝ) :
    ln_Qd Γ z S v a b ζ χ = (ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ζ χ + ln_Fz Γ z S v (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) ζ χ) +
      ln_Fz Γ z S v (fun _ : Fin 0 => []) ![a, b] ζ χ := by
  simp only [ln_Qd, ln_Fz, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have ia : Integrable (fun w : norm_Site 4 n → ℝ => mom_D a w x) (mom_ga Γ) := by simpa using ln_int_D Γ (fun _ : Fin 1 => a) x
  have ib : Integrable (fun w : norm_Site 4 n → ℝ => mom_D b w x) (mom_ga Γ) := by simpa using ln_int_D Γ (fun _ : Fin 1 => b) x
  have iab : Integrable (fun w : norm_Site 4 n → ℝ => mom_D a w x * mom_D b w x) (mom_ga Γ) := by simpa [Fin.prod_univ_two] using ln_int_D Γ ![a, b] x
  have e : ∀ w, mom_D a (χ + w) x * mom_D b (χ + w) x = mom_D a χ x * mom_D b χ x + mom_D a χ x * mom_D b w x + mom_D b χ x * mom_D a w x + mom_D a w x * mom_D b w x := fun w => by
    simp only [map_add, Pi.add_apply]; ring
  simp only [e]
  rw [ln_i3 (ib.const_mul _) (ia.const_mul _) iab, integral_const_mul, integral_const_mul]
  simp [Fin.prod_univ_two]
  ring

lemma ln_Qt_eq (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ) (ζ χ : norm_Site 4 n → ℝ) :
    ln_Qt Γ z S v ζ χ = ((4 * ln_Fz Γ z S v (fun _ : Fin 3 => []) (fun _ : Fin 1 => []) ζ χ + 6 * ln_Fz Γ z S v (fun _ : Fin 2 => []) (fun _ : Fin 2 => []) ζ χ) +
      4 * ln_Fz Γ z S v (fun _ : Fin 1 => []) (fun _ : Fin 3 => []) ζ χ) + ln_Fz Γ z S v (fun _ : Fin 0 => []) (fun _ : Fin 4 => []) ζ χ := by
  simp only [ln_Qt, ln_Fz, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have i := fun m => ln_int_pow Γ m x
  have i1 : Integrable (fun w : norm_Site 4 n → ℝ => w x) (mom_ga Γ) := by simpa using i 1
  have e : ∀ w : norm_Site 4 n → ℝ, (χ + w) x ^ 4 = χ x ^ 4 + 4 * χ x ^ 3 * w x + 6 * χ x ^ 2 * w x ^ 2 + 4 * χ x * w x ^ 3 + w x ^ 4 := fun w => by
    rw [Pi.add_apply]; ring
  simp only [e]
  have j3 : Integrable (fun w : norm_Site 4 n → ℝ => χ x ^ 4 + 4 * χ x ^ 3 * w x + 6 * χ x ^ 2 * w x ^ 2 + 4 * χ x * w x ^ 3) (mom_ga Γ) :=
    (((integrable_const _).add (i1.const_mul _)).add ((i 2).const_mul _)).add ((i 3).const_mul _)
  rw [integral_add j3 (i 4), ln_i3 (i1.const_mul _) ((i 2).const_mul _) ((i 3).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  simp
  ring

/-- `∑_{m ≤ 4} C_{q,m}`. -/
noncomputable def ln_Kq (q C : ℝ) : ℝ := ∑ m ∈ range 5, ln_Cp q C m
lemma ln_Cp_nonneg (q C : ℝ) (m : ℕ) : 0 ≤ ln_Cp q C m := by unfold ln_Cp; positivity
lemma ln_Cp_le (q C : ℝ) {m : ℕ} (hm : m ≤ 4) : ln_Cp q C m ≤ ln_Kq q C :=
  single_le_sum (f := fun m => ln_Cp q C m) (fun m _ => ln_Cp_nonneg q C m) (mem_range.2 (by omega))
lemma ln_Kq_nonneg (q C : ℝ) : 0 ≤ ln_Kq q C := sum_nonneg fun m _ => ln_Cp_nonneg q C m

/-- `S² r⁻² √λ + h S³ r⁻² + h² S² √λ + h³ S³`. -/
noncomputable def ln_Eps (S r h : ℝ) : ℝ :=
  S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S)) + h * S ^ 3 * (r ^ 2)⁻¹ + h ^ 2 * S ^ 2 * √(ln_lam r (4 * S)) + h ^ 3 * S ^ 3

lemma ln_lam_facts {S r : ℝ} (hr : 0 < r) (hrS : r ≤ S) : 1 ≤ √(ln_lam r (4 * S)) ∧ r * √(ln_lam r (4 * S)) ≤ 4 * S := by
  have h1 : 1 ≤ 4 * S / r := by rw [le_div_iff₀ hr]; linarith
  have h2 : 1 ≤ ln_lam r (4 * S) := by unfold ln_lam; linarith [Real.log_nonneg h1]
  have h3 : ln_lam r (4 * S) ≤ 4 * S / r := by unfold ln_lam; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 4 * S / r)]
  refine ⟨Real.one_le_sqrt.2 h2, ?_⟩
  have h4 : √(ln_lam r (4 * S)) ≤ 4 * S / r := (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : √(ln_lam r (4 * S)) ≤ ln_lam r (4 * S)).trans h3
  calc r * √(ln_lam r (4 * S)) ≤ r * (4 * S / r) := by gcongr
    _ = 4 * S := by field_simp

variable {Γ}
variable {C r : ℝ} {S : ℕ} {h : ℝ≥0} {P : ℕ} {q : ℝ}

/-- **The quartic term.** -/
theorem ln_OK_Qt (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 4 ≤ P) (hq : 2 ≤ q) {v : norm_Site 4 n → ℝ} {G : ℝ} (hv : ∀ x, |v x| ≤ G) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Qt Γ z S v) (2 ^ 20 * ln_Kq q C * G * ln_Eps S r h) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have hS : 1 ≤ S := by exact_mod_cast hS0
  have hq1 : 1 ≤ q := by linarith
  have hG : 0 ≤ G := (abs_nonneg _).trans (hv z)
  have hl := ln_Cp_nonneg q C
  have T := fun c hc hc0 => ln_Set_box (c := c) hΓ hC hr hrS hD z hc hc0
  have t1 := ln_OK_Fz (q := q) (Γ := Γ) (h := h) (P := P) (by norm_num) z hS hSn hv (fun _ : Fin 3 => []) (fun _ : Fin 1 => []) hh (by simpa using hP) hq1
    (K := ln_Cp q C 1 * ((S:ℝ) ^ 2 * (4 * S))) (by have := hl 1; positivity) fun c hc hc0 => by simpa using ln_z1 (T c hc hc0) [] (by simp) hq
  have t2 := ln_OK_Fz (q := q) (Γ := Γ) (h := h) (P := P) (by norm_num) z hS hSn hv (fun _ : Fin 2 => []) (fun _ : Fin 2 => []) hh (by simpa using hP) hq1
    (K := ln_Cp q C 2 * ((S:ℝ) ^ 2 * √(ln_lam r (4 * S)))) (by have := hl 2; positivity) fun c hc hc0 => ln_z2 (T c hc hc0) hq
  have t3 := ln_OK_Fz (q := q) (Γ := Γ) (h := h) (P := P) (by norm_num) z hS hSn hv (fun _ : Fin 1 => []) (fun _ : Fin 3 => []) hh (by simpa using hP) hq1
    (K := ln_Cp q C 3 * ((S:ℝ) ^ 2 * (4 * S * (r ^ 2)⁻¹))) (by have := hl 3; positivity) fun c hc hc0 => ln_z3 (T c hc hc0) hq
  have t4 := ln_OK_Fz (q := q) (Γ := Γ) (h := h) (P := P) (by norm_num) z hS hSn hv (fun _ : Fin 0 => []) (fun _ : Fin 4 => []) hh (by simp) hq1
    (K := ln_Cp q C 4 * ((S:ℝ) ^ 2 * ((r ^ 2)⁻¹ * √(ln_lam r (4 * S))))) (by have := hl 4; positivity) fun c hc hc0 => ln_z4 (T c hc hc0) hq
  have key := (((t1.const_mul 4).add hq1 (t2.const_mul 6)).add hq1 (t3.const_mul 4)).add hq1 t4
  have e : ln_Qt Γ z S v = fun ζ χ => ((4 * ln_Fz Γ z S v (fun _ : Fin 3 => []) (fun _ : Fin 1 => []) ζ χ + 6 * ln_Fz Γ z S v (fun _ : Fin 2 => []) (fun _ : Fin 2 => []) ζ χ) +
      4 * ln_Fz Γ z S v (fun _ : Fin 1 => []) (fun _ : Fin 3 => []) ζ χ) + ln_Fz Γ z S v (fun _ : Fin 0 => []) (fun _ : Fin 4 => []) ζ χ := by
    funext ζ χ; exact ln_Qt_eq Γ z S v ζ χ
  rw [e]
  refine key.mono ?_
  have c1 := ln_Cp_le q C (m := 1) (by norm_num)
  have c2 := ln_Cp_le q C (m := 2) (by norm_num)
  have c3 := ln_Cp_le q C (m := 3) (by norm_num)
  have c4 := ln_Cp_le q C (m := 4) (by norm_num)
  have hK := ln_Kq_nonneg q C
  set K := ln_Kq q C
  set s := √(ln_lam r (4 * S)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hh0 : (0:ℝ) ≤ h := h.2
  simp only [List.length_nil, sum_const_zero, pow_zero, mul_one, one_mul]
  norm_num
  calc _ ≤ 4 * (4096 * (h:ℝ) ^ 3 * (16 * (G * (K * ((S:ℝ) ^ 2 * (4 * S)))))) + 6 * (256 * (h:ℝ) ^ 2 * (16 * (G * (K * ((S:ℝ) ^ 2 * s))))) +
        4 * (16 * (h:ℝ) * (16 * (G * (K * ((S:ℝ) ^ 2 * (4 * S * (r ^ 2)⁻¹)))))) + 16 * (G * (K * ((S:ℝ) ^ 2 * ((r ^ 2)⁻¹ * s)))) := by gcongr
    _ = K * G * (1048576 * (h ^ 3 * S ^ 3) + 24576 * (h ^ 2 * S ^ 2 * s) + 4096 * (h * S ^ 3 * (r ^ 2)⁻¹) + 16 * (S ^ 2 * (r ^ 2)⁻¹ * s)) := by ring
    _ ≤ K * G * (1048576 * (h ^ 3 * S ^ 3) + 1048576 * (h ^ 2 * S ^ 2 * s) + 1048576 * (h * S ^ 3 * (r ^ 2)⁻¹) + 1048576 * (S ^ 2 * (r ^ 2)⁻¹ * s)) := by
        gcongr <;> norm_num
    _ = _ := by rw [ln_Eps]; ring
end
end Rg
