import FixedCoupling.RgShDef3
import FixedCoupling.RgStA4
/-!
Package S4b (second half), part 14: part (e), the coefficients of `V₁` (`lsB_coef`), from `sh_Out` and three facts on the covariances:
`Γ` is positive, `Γ(x,x) = γ`, `|γ| ≤ A r⁻²`, `|c₁| ≤ A S⁻²`.
-/
open Finset MeasureTheory
open scoped NNReal
namespace Rg
open sY_Idx

/-- A permutation of the axes. -/
def lsB_perm (σ : Equiv.Perm (Fin 4)) : sY_Sym 4 := ⟨σ, fun _ => 1, fun _ => Or.inl rfl, 0⟩
lemma lsB_perm_pres (L N j : ℕ) [NeZero L] (σ : Equiv.Perm (Fin 4)) : st_pres L N j (lsB_perm σ) := fun x y h => by
  funext i
  have := congrFun h (σ.symm i)
  simpa [st_bk, sd_blk, st_act, lsB_perm] using this
lemma lsB_perm_dd {i j : sY_Pr 4} (hi : i.1.1 = i.1.2) (hj : j.1.1 = j.1.2) : (lsB_perm (Equiv.swap i.1.1 j.1.1)).lab (dd i) = dd j ∧ (lsB_perm (Equiv.swap i.1.1 j.1.1)).sg (dd i) = 1 := by
  constructor
  · simp only [sY_Sym.lab, lsB_perm, ← hi, Equiv.swap_apply_left]
    have := sY_sP_self j
    rw [← hj] at this; rw [this]
  · simp [sY_Sym.sg, sY_Sym.s, lsB_perm]

variable {E : fl_Par} {m : ℕ}
lemma lsB_w_val (hl : 1 ≤ E.q.l₀) (S : sY_Idx 4) (h1 : S ≠ one) (h2 : S ≠ two) : 1 ≤ st_w E.L E.J (E.ℓ E.J) S ∧
    (∀ i, S = d1 i → (E.L : ℝ) ^ E.J ≤ st_w E.L E.J (E.ℓ E.J) S) := by
  have L0 : (0 : ℝ) < (E.L : ℝ) ^ E.J := by have := NeZero.pos E.L; positivity
  have L1 : (1 : ℝ) ≤ (E.L : ℝ) ^ E.J := one_le_pow₀ (by exact_mod_cast NeZero.pos E.L)
  have hl' : (1 : ℝ) ≤ E.q.l₀ := by exact_mod_cast hl
  have e : (E.ℓ E.J : ℝ) = E.q.l₀ / (E.L : ℝ) ^ E.J := by simp [fl_Par.ℓ, mom_l]
  set r := (E.L : ℝ) ^ E.J with hr
  have e4 : (E.L : ℝ) ^ (4 * E.J) = r ^ 4 := by rw [hr]; ring
  have l2 : 1 ≤ (E.q.l₀ : ℝ) ^ 2 := one_le_pow₀ hl'
  have l4 : 1 ≤ (E.q.l₀ : ℝ) ^ 4 := one_le_pow₀ hl'
  have a2 : r ^ 4 * 1 * (E.q.l₀ / r : ℝ) ^ 2 / r ^ 2 = (E.q.l₀ : ℝ) ^ 2 := by field_simp
  have a1 : r ^ 4 * 1 * (E.q.l₀ / r : ℝ) ^ 2 / r ^ 1 = r * (E.q.l₀ : ℝ) ^ 2 := by field_simp
  have a4 : r ^ 4 * 4 * (E.q.l₀ / r : ℝ) ^ 4 / r ^ 0 = 4 * (E.q.l₀ : ℝ) ^ 4 := by field_simp
  cases S with
  | one => exact absurd rfl h1
  | two => exact absurd rfl h2
  | four => refine ⟨?_, fun i h => by cases h⟩; simp only [st_w, st_fac, sY_deg, sY_dif, e, e4]; rw [a4]; linarith
  | d1 i =>
    have : r ≤ st_w E.L E.J (E.ℓ E.J) (d1 i) := by
      simp only [st_w, st_fac, sY_deg, sY_dif, e, e4]; rw [a1]; exact le_mul_of_one_le_right L0.le l2
    exact ⟨L1.trans this, fun _ _ => this⟩
  | dd i => refine ⟨?_, fun i h => by cases h⟩; simp only [st_w, st_fac, sY_deg, sY_dif, e, e4]; rw [a2]; exact l2
  | gg i => refine ⟨?_, fun i h => by cases h⟩; simp only [st_w, st_fac, sY_deg, sY_dif, e, e4]; rw [a2]; exact l2

lemma lsB_U_other (hM : 3 ≤ E.L ^ E.N) (hΓ : (sh_Γ E m).PosSemidef) (V : E.Pot) (x) (S : sY_Idx 4) (h1 : S ≠ one) (h2 : S ≠ two) : sh_U E m V x S = V x S := by
  rw [sh_U, st_drop, ite_eq_right h1, stA_EV_eq x hM hΓ, stA_hV_other _ _ _ _ _ h1 h2]
lemma lsB_U_two (hM : 3 ≤ E.L ^ E.N) (hΓ : (sh_Γ E m).PosSemidef) (V : E.Pot) (x) : sh_U E m V x two = V x two + 6 * (sh_Γ E m x x : ℂ) * V x four := by
  rw [sh_U, st_drop, ite_eq_right (by simp), stA_EV_eq x hM hΓ, stA_hV_two]; push_cast; ring

theorem lsB_coef {s C B B' δ g G p : ℝ} {t ω : E.Site → ℝ} {Vb0 Vb V : E.Pot} {Kb K : E.Act E.J} (O : sh_Out E s C B B' δ g G p t ω Vb0 Vb V Kb K)
    (C0 : 0 ≤ C) (hM : 3 ≤ E.L ^ E.N) (hl : 1 ≤ E.q.l₀) (hω : ∀ x, 0 ≤ ω x) (hs : 0 ≤ s) (hΓ : (sh_Γ E m).PosSemidef) {A γ : ℝ} (hγ : ∀ x, sh_Γ E m x x = γ)
    (hγb : |γ| ≤ A / (E.L : ℝ) ^ (2 * E.J)) (hc : |sh_c1 E m| ≤ A / sh_S E m ^ 2) {C' : ℝ} (hC' : 2 * C + A + 12 * C * A ≤ C') :
    ∃ ϖ zb, sh_Coef E m s C' g G p t ω V ϖ zb := by
  have L0 : (0 : ℝ) < (E.L : ℝ) ^ E.J := by have := NeZero.pos E.L; positivity
  have L2 : (0 : ℝ) < (E.L : ℝ) ^ (2 * E.J) := by have := NeZero.pos E.L; positivity
  have S0 : 0 < sh_S E m := by have := NeZero.pos E.L; unfold sh_S; positivity
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans hγb
    by_contra h; push Not at h
    have : A / (E.L : ℝ) ^ (2 * E.J) < 0 := div_neg_of_neg_of_pos h L2
    linarith
  have CA : 0 ≤ C * A := mul_nonneg C0 A0
  have g0 := O.g0
  have p0 := O.p0
  have hU := lsB_U_other (m := m) hM hΓ V
  have e0 : ∀ x, 0 ≤ g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) := fun x => by have := hω x; positivity
  have hrest : ∀ x S, S ≠ one → S ≠ two → ‖V x S - Vb x S‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) := fun x S h1 h2 =>
    (le_mul_of_one_le_left (norm_nonneg _) (lsB_w_val hl S h1 h2).1).trans (O.rest x S h1 h2)
  have up : ∀ {c : ℝ} x, c ≤ C' → c * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) ≤ C' * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) := fun x h => by
    have := mul_le_mul_of_nonneg_right h (e0 x); linarith
  have hCC : C ≤ C' := by linarith
  let i0 : sY_Pr 4 := ⟨(0, 0), le_rfl⟩
  have hdiag : ∀ x (i : sY_Pr 4), i.1.1 = i.1.2 → Vb x (dd i) = Vb 0 (dd i0) := fun x i hi => by
    have h := O.symV _ (lsB_perm_pres E.L E.N E.J (Equiv.swap i0.1.1 i.1.1)) 0 (dd i0)
    obtain ⟨a, b⟩ := lsB_perm_dd (i := i0) (j := i) rfl hi
    rw [a, b] at h
    rw [O.hom x (st_act (lsB_perm (Equiv.swap i0.1.1 i.1.1)) 0), h]; simp
  have hre : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z h => Complex.ext rfl (by simp [h])
  have rV := O.sys.dom.real
  have rb := O.bg.dom.real
  set zb : ℝ := -2 * (Vb 0 (dd i0)).re with hzb
  have ezb : ((-zb / 2 : ℝ) : ℂ) = Vb 0 (dd i0) := by
    rw [hre _ (rb 0 (dd i0)), hzb]; congr 1; simp
  let ϖ : E.Site → ℝ := fun x => (2 * sh_U E m V x two).re - p * t x + 3 * G * sh_c1 E m
  have ew : sh_Γ E m 0 0 = E.w (E.J + m) 0 0 - E.w E.J 0 0 := by rw [sh_w_add]; simp [Matrix.add_apply]
  refine ⟨ϖ, zb, ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, fun x i hi => ?_, fun x i hi => ?_, fun x i => ?_, fun x i => ?_⟩
  · exact hc.trans (by gcongr; linarith)
  · rw [hU x four (by simp) (by simp), ← O.G_eq x, ← mul_sub, norm_mul]
    have h1 := O.rest x four (by simp) (by simp)
    have h2 : 4 * ‖V x four - Vb x four‖ ≤ st_w E.L E.J (E.ℓ E.J) four * ‖V x four - Vb x four‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hl' : (1 : ℝ) ≤ E.q.l₀ := by exact_mod_cast hl
      have e : (E.ℓ E.J : ℝ) = E.q.l₀ / (E.L : ℝ) ^ E.J := by simp [fl_Par.ℓ, mom_l]
      have l4 : 1 ≤ (E.q.l₀ : ℝ) ^ 4 := one_le_pow₀ hl'
      simp only [st_w, st_fac, sY_deg, sY_dif, e]
      have : (E.L : ℝ) ^ (4 * E.J) * 4 * (E.q.l₀ / (E.L : ℝ) ^ E.J : ℝ) ^ 4 / ((E.L : ℝ) ^ E.J) ^ 0 = 4 * (E.q.l₀ : ℝ) ^ 4 := by
        rw [show (E.L : ℝ) ^ (4 * E.J) = ((E.L : ℝ) ^ E.J) ^ 4 by ring]; field_simp
      rw [this]; linarith
    rw [show ‖(4 : ℂ)‖ = 4 by simp]
    exact (h2.trans h1).trans (up x hCC)
  · have h1 : (2 * sh_U E m V x two).im = 0 := by
      rw [lsB_U_two hM hΓ]; simp [Complex.mul_im, rV]
    rw [hre _ h1]; congr 1; simp only [ϖ]; ring
  · -- the bound of ϖ
    set d2 : ℝ := (2 * (V x two - Vb x two)).re - p * t x with hd2
    set d4 : ℝ := (V x four - Vb x four).re with hd4
    have h1 : |d2| ≤ C * (s * (E.L : ℝ) ^ E.J + g) * (p * ω x) := by
      refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans (O.mass x))
      rw [hd2]; simp
    have h2 : |d4| ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) := (Complex.abs_re_le_norm _).trans (hrest x four (by simp) (by simp))
    have h3 := O.ctr
    have hG : 4 * (Vb x four).re = G := by have := congrArg Complex.re (O.G_eq x); simpa using this
    have hb2 : Vb x two = Vb 0 two := by rw [O.hom x 0]
    have e : ϖ x = ((2 * Vb 0 two).re + 3 * G * (cov_C (E.L ^ E.N) E.aD E.a 0 0 - E.w E.J 0 0)) + d2 + 12 * γ * d4 := by
      simp only [ϖ, hd2, hd4]
      rw [lsB_U_two hM hΓ, hγ x]
      have h5 : γ = E.w (E.J + m) 0 0 - E.w E.J 0 0 := by rw [← hγ 0, ew]
      have h6 : sh_c1 E m = cov_C (E.L ^ E.N) E.aD E.a 0 0 - E.w E.J 0 0 - γ := by rw [h5, sh_c1]; ring
      rw [h6, ← hG, ← hb2]
      simp [Complex.mul_re, Complex.mul_im]; ring
    have h7 : |12 * γ * d4| ≤ 12 * C * A * (g * (p * ω x)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12)]
      calc _ ≤ 12 * (A / (E.L : ℝ) ^ (2 * E.J)) * (C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hγb (by norm_num)) h2 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    have hw := hω x
    have f1 : 0 ≤ g ^ 2 / (E.L : ℝ) ^ (2 * E.J) := by positivity
    have f2 : 0 ≤ s * (E.L : ℝ) ^ E.J * (p * ω x) := by positivity
    have f3 : 0 ≤ g * (p * ω x) := by positivity
    have h8 := abs_add_three ((2 * Vb 0 two).re + 3 * G * (cov_C (E.L ^ E.N) E.aD E.a 0 0 - E.w E.J 0 0)) d2 (12 * γ * d4)
    rw [← e] at h8
    rw [mul_div_assoc] at h3 ⊢
    calc |ϖ x| ≤ C * (g ^ 2 / (E.L : ℝ) ^ (2 * E.J)) + C * (s * (E.L : ℝ) ^ E.J + g) * (p * ω x) + 12 * C * A * (g * (p * ω x)) := by linarith
      _ = C * (g ^ 2 / (E.L : ℝ) ^ (2 * E.J)) + C * (s * (E.L : ℝ) ^ E.J * (p * ω x)) + (C + 12 * C * A) * (g * (p * ω x)) := by ring
      _ ≤ C' * (g ^ 2 / (E.L : ℝ) ^ (2 * E.J)) + C' * (s * (E.L : ℝ) ^ E.J * (p * ω x)) + C' * (g * (p * ω x)) := by gcongr; linarith
      _ = _ := by ring
  · have h := O.grad 0 (dd i0) (by simp) (by simp) (by simp)
    have h' := (le_mul_of_one_le_left (norm_nonneg _) (lsB_w_val hl (dd i0) (by simp) (by simp)).1).trans h
    have h2 := (Complex.abs_re_le_norm _).trans h'
    rw [hzb, abs_mul]; norm_num
    nlinarith
  · rw [hU x _ (by simp) (by simp), ezb, ← hdiag x i hi]; exact (hrest x _ (by simp) (by simp)).trans (up x hCC)
  · rw [hU x _ (by simp) (by simp)]
    have h := hrest x (dd i) (by simp) (by simp)
    rw [O.shape x (dd i) (by simp) (by simp) (fun q hq h => hi (by cases h; exact hq)), sub_zero] at h
    exact h.trans (up x hCC)
  · rw [hU x _ (by simp) (by simp)]
    have h := hrest x (gg i) (by simp) (by simp)
    rw [O.shape x (gg i) (by simp) (by simp) (fun q hq h => by cases h), sub_zero] at h
    exact h.trans (up x hCC)
  · rw [hU x _ (by simp) (by simp)]
    have h := O.rest x (d1 i) (by simp) (by simp)
    rw [O.shape x (d1 i) (by simp) (by simp) (fun q hq h => by cases h), sub_zero] at h
    rw [le_div_iff₀ L0, mul_comm]
    exact ((mul_le_mul_of_nonneg_right ((lsB_w_val hl (d1 i) (by simp) (by simp)).2 i rfl) (norm_nonneg _)).trans h).trans (up x hCC)
end Rg
