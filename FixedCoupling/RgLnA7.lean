import FixedCoupling.RgLnA6
/-!
Package S4a, **Lemma 4** of `laststep.md`: `A_□ = V(□; χ+ζ) - E_ζ V(□; χ+ζ)` for a potential with the 27 monomials of the repository.
`q = (S/r)²` in the text; radii `h₂ = 1/r`, `h₁ = u/S`.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
section
variable {n : ℕ} [NeZero n]

/-- `V(□; χ+ζ) - E_ζ V(□; χ+ζ)`. -/
noncomputable def ln_AV (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) (S : ℕ) (V : norm_Site 4 n → sY_Idx 4 → ℝ)
    (ζ χ : norm_Site 4 n → ℝ) : ℝ := ∑ x ∈ ln_box z S, ∑ s, V x s * (st_mon s (χ + ζ) x - ∫ w, st_mon s (χ + w) x ∂(mom_ga Γ))

/-- The coefficients in units of the block `r`: `|V_x(s)| ≤ G r^{dif(s) - 2}` for the quadratic monomials, `|V_x(four)| ≤ G`. The constant is arbitrary. -/
structure ln_Cof (V : norm_Site 4 n → sY_Idx 4 → ℝ) (G r : ℝ) : Prop where
  c4 : ∀ x, |V x four| ≤ G
  c2 : ∀ x s, s ≠ one → s ≠ four → |V x s| ≤ G * (r ^ sY_dif s * (r ^ 2)⁻¹)

variable {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {C r : ℝ} {S : ℕ} {h : ℝ≥0} {P : ℕ} {q : ℝ}

omit [NeZero n] in
lemma ln_dif_le (s : sY_Idx 4) : sY_dif s ≤ 2 := by cases s <;> simp [sY_dif]

/-- One monomial. -/
lemma ln_OK_mon (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 6 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) (s : sY_Idx 4) :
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
  refine (ln_OK_sum hq1 univ fun i _ => ln_OK_Qd hΓ hC hr hrS hD hSn z hh hP hq (a := a i) (b := b i) (by rw [hab]; exact ln_dif_le s) hG fun x => ?_).mono (by simp)
  rw [hab, abs_mul]
  calc |V x s| * |c i| ≤ G * (r ^ sY_dif s * (r ^ 2)⁻¹) * 1 := mul_le_mul (hV.c2 x s h1 h4) (hc i) (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- **Lemma 4**, for every radius `h`: `‖A_□‖_{T_h(χ)} ≤ X(ζ) (1 + ‖χ‖_h)⁴`, `‖X‖_q ≤ C' G Eps(h)`. -/
theorem ln_lemma4 (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 6 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_AV Γ z S V) (2 ^ 27 * ln_Kq q C * G * ln_Eps S r h) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have hE : 0 ≤ ln_Kq q C * G * ln_Eps S r h := by
    have := ln_Kq_nonneg q C; have : (0:ℝ) ≤ h := h.2
    unfold ln_Eps; positivity
  have e : ln_AV Γ z S V = fun ζ χ => ∑ s, ∑ x ∈ ln_box z S, V x s * (st_mon s (χ + ζ) x - ∫ w, st_mon s (χ + w) x ∂(mom_ga Γ)) := by
    funext ζ χ; exact sum_comm
  rw [e]
  refine (ln_OK_sum (by linarith) univ fun s _ => ln_OK_mon hΓ hC hr hrS hD hSn z hh hP hq hG hV s).mono ?_
  have hc : Fintype.card (sY_Idx 4) = 27 := by decide
  rw [sum_const, card_univ, hc, nsmul_eq_mul]
  push_cast
  nlinarith

/-- `Eps(1/r) ≤ 10 (S/r)³ = 10 q^{3/2}`. -/
lemma ln_Eps_h2 {S r : ℝ} (hr : 0 < r) (hrS : r ≤ S) : ln_Eps S r r⁻¹ ≤ 10 * (S / r) ^ 3 := by
  obtain ⟨-, h2⟩ := ln_lam_facts hr hrS
  have h3 : √(ln_lam r (4 * S)) ≤ 4 * (S / r) := by rw [← mul_div_assoc, le_div_iff₀ hr, mul_comm]; exact h2
  have h4 : 0 < S / r := div_pos (by linarith) hr
  calc ln_Eps S r r⁻¹ = 2 * ((S / r) ^ 2 * √(ln_lam r (4 * S))) + 2 * (S / r) ^ 3 := by rw [ln_Eps]; field_simp; ring
    _ ≤ 2 * ((S / r) ^ 2 * (4 * (S / r))) + 2 * (S / r) ^ 3 := by gcongr
    _ = _ := by ring

/-- `Eps(u/S) ≤ 2 (1 + K) (S/r)² u`, if `1 ≤ u ≤ S/r` and `√λ ≤ K u`. The text has `u²`. -/
lemma ln_Eps_h1 {S r u K : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hu : 1 ≤ u) (huq : u ≤ S / r) (hK : 0 ≤ K) (hl : √(ln_lam r (4 * S)) ≤ K * u) :
    ln_Eps S r (u / S) ≤ 2 * (1 + K) * ((S / r) ^ 2 * u) := by
  have hS : 0 < S := by linarith
  have h4 : 0 < S / r := div_pos hS hr
  have h5 : u ^ 2 ≤ (S / r) ^ 2 := pow_le_pow_left₀ (by linarith) huq 2
  calc ln_Eps S r (u / S) = (S / r) ^ 2 * √(ln_lam r (4 * S)) + (S / r) ^ 2 * u + u ^ 2 * √(ln_lam r (4 * S)) + u ^ 2 * u := by rw [ln_Eps]; field_simp
    _ ≤ (S / r) ^ 2 * (K * u) + (S / r) ^ 2 * u + (S / r) ^ 2 * (K * u) + (S / r) ^ 2 * u := by gcongr
    _ = _ := by ring

/-- **Lemma 4** at `h₂ = 1/r`: `ε₂ = C' G q^{3/2}`, `q^{1/2} = S/r`. -/
theorem ln_lemma4_h2 (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : (h : ℝ) = r⁻¹) (hP : 6 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_AV Γ z S V) (2 ^ 31 * ln_Kq q C * G * (S / r) ^ 3) := by
  have hr0 : 0 < r := by linarith
  have h0 : h ≠ 0 := fun e => by rw [e] at hh; exact (inv_pos.2 hr0).ne hh
  refine (ln_lemma4 hΓ hC hr hrS hD hSn z h0 hP hq hG hV).mono ?_
  have h1 := ln_Eps_h2 hr0 hrS
  have := ln_Kq_nonneg q C
  have hq3 : 0 ≤ ((S:ℝ) / r) ^ 3 := by positivity
  rw [hh]
  calc _ ≤ 2 ^ 27 * ln_Kq q C * G * (10 * (S / r) ^ 3) := by gcongr
    _ = 2 ^ 27 * 10 * (ln_Kq q C * G * (S / r) ^ 3) := by ring
    _ ≤ 2 ^ 31 * (ln_Kq q C * G * (S / r) ^ 3) := by gcongr; norm_num
    _ = _ := by ring

/-- **Lemma 4** at `h₁ = u/S`: `ε₁ = C' G q u`. -/
theorem ln_lemma4_h1 (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    {u K : ℝ} (hh : (h : ℝ) = u / S) (hu : 1 ≤ u) (huq : u ≤ S / r) (hK : 0 ≤ K) (hl : √(ln_lam r (4 * S)) ≤ K * u)
    (hP : 6 ≤ P) (hq : 2 ≤ q) {V : norm_Site 4 n → sY_Idx 4 → ℝ} {G : ℝ} (hG : 0 ≤ G) (hV : ln_Cof V G r) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_AV Γ z S V) (2 ^ 28 * (1 + K) * ln_Kq q C * G * ((S / r) ^ 2 * u)) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have h0 : h ≠ 0 := fun e => by rw [e] at hh; exact (div_pos (by linarith) hS0 : 0 < u / S).ne hh
  refine (ln_lemma4 hΓ hC hr hrS hD hSn z h0 hP hq hG hV).mono ?_
  have h1 := ln_Eps_h1 hr0 hrS hu huq hK hl
  have := ln_Kq_nonneg q C
  rw [hh]
  calc _ ≤ 2 ^ 27 * ln_Kq q C * G * (2 * (1 + K) * ((S / r) ^ 2 * u)) := by gcongr
    _ = _ := by ring
end
end Rg
