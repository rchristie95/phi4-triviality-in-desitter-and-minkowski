import FixedCoupling.RgSmcB18
/-!
# The other modes, part C47: powers of linear forms: Young, the norms `‖X^n‖_p`, `⟨|M³ Xⁿ|⟩`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_pw (x : ℝ) {n m : ℕ} (h : n ≤ 2 * m) : |x| ^ n ≤ 1 + x ^ (2 * m) := by
  have e : x ^ (2 * m) = |x| ^ (2 * m) := (Even.pow_abs ⟨m, two_mul m⟩ x).symm
  rw [e]
  have x0 := abs_nonneg x
  rcases le_total |x| 1 with h1 | h1
  · have := pow_le_one₀ (n := n) x0 h1; have := pow_nonneg x0 (2 * m); linarith
  · have := pow_le_pow_right₀ h1 h; linarith

lemma smc_yo {u x : ℝ} (u0 : 0 ≤ u) (x0 : 0 ≤ x) (i : ℕ) : u * x ^ (2 * i + 1) ≤ u ^ (2 * (i + 1)) + x ^ (2 * (i + 1)) := by
  rcases le_total u x with h | h
  · have : u * x ^ (2 * i + 1) ≤ x * x ^ (2 * i + 1) := mul_le_mul_of_nonneg_right h (by positivity)
    have e : x * x ^ (2 * i + 1) = x ^ (2 * (i + 1)) := by ring
    have := pow_nonneg u0 (2 * (i + 1)); linarith
  · have : u * x ^ (2 * i + 1) ≤ u * u ^ (2 * i + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 h _) u0
    have e : u * u ^ (2 * i + 1) = u ^ (2 * (i + 1)) := by ring
    have := pow_nonneg x0 (2 * (i + 1)); linarith

lemma smc_M3 {m x v : ℝ} (v0 : 0 < v) {n i : ℕ} (hn : n ≤ 2 * i + 1) : |m ^ 3 * x ^ n| ≤ v ^ 3 * (1 + 2 * (m / v) ^ (2 * (3 * (i + 1))) + x ^ (2 * (i + 1))) := by
  have w0 := abs_nonneg (m / v)
  have x0 := abs_nonneg x
  have e1 : |m ^ 3 * x ^ n| = v ^ 3 * (|m / v| ^ 3 * |x| ^ n) := by
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_of_pos v0]; field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ew : (m / v) ^ (2 * (3 * (i + 1))) = |m / v| ^ (2 * (3 * (i + 1))) := (Even.pow_abs ⟨3 * (i + 1), two_mul _⟩ _).symm
  have ex : x ^ (2 * (i + 1)) = |x| ^ (2 * (i + 1)) := (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
  have h1 : |m / v| ^ 3 ≤ 1 + (m / v) ^ (2 * (3 * (i + 1))) := smc_pw _ (by omega)
  have h2 := smc_yo (pow_nonneg w0 3) x0 i
  rw [← pow_mul, show 3 * (2 * (i + 1)) = 2 * (3 * (i + 1)) by ring, ← ew, ← ex] at h2
  have h3 : |x| ^ n ≤ 1 + |x| ^ (2 * i + 1) := by
    rcases le_total |x| 1 with h | h
    · have := pow_le_one₀ (n := n) x0 h; have := pow_nonneg x0 (2 * i + 1); linarith
    · have := pow_le_pow_right₀ h hn; linarith
  calc _ ≤ |m / v| ^ 3 * (1 + |x| ^ (2 * i + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = |m / v| ^ 3 + |m / v| ^ 3 * |x| ^ (2 * i + 1) := by ring
    _ ≤ _ := by linarith

lemma smc_momV (B : sm_Base F) (A : smb_At F a t k) {β : F.Site a → ℝ} {V : ℝ} (h : F.GGk a t β β ≤ V) (p : ℕ) : ∫ χ, (∑ x, β x * χ x) ^ (2 * p) ∂F.law a t ≤ ((2 * p - 1)‼ : ℝ) * V ^ p :=
  (A.nm β p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smb_GGk_nn B (by linarith [A.O.r1]) β β) h p) (by positivity))

/-- `1 + ⟨X^{2i+2}⟩`. -/
noncomputable def smc_E (F : sm_Fam) (a t : ℝ) (i : ℕ) (β : F.Site a → ℝ) : ℝ := 1 + ∫ χ, (∑ x, β x * χ x) ^ (2 * (i + 1)) ∂F.law a t
lemma smc_E1 (i : ℕ) (β : F.Site a → ℝ) : 1 ≤ smc_E F a t i β := le_add_of_nonneg_right (integral_nonneg fun χ => Even.pow_nonneg ⟨i + 1, two_mul _⟩ _)

lemma smc_Xn (A : smb_At F a t k) (β : F.Site a → ℝ) {n i : ℕ} (hn : n ≤ 2 * (i + 1)) : ∫ χ, |(∑ x, β x * χ x) ^ n| ∂F.law a t ≤ smc_E F a t i β := by
  have := A.pr
  have pX := smc_Po.lin β
  refine (integral_mono ((pX.pow n).abs.int A) (((smc_Po.const 1).add (pX.pow (2 * (i + 1)))).int A) fun χ => ?_).trans (le_of_eq ?_)
  · dsimp only; rw [abs_pow]; exact smc_pw _ hn
  · rw [integral_add (integrable_const _) ((pX.pow _).int A)]; simp [smc_E]

lemma smc_M3i (B : sm_Base F) (A : smb_At F a t k) {m β : F.Site a → ℝ} {v : ℝ} (v0 : 0 < v) (h : F.GGk a t m m ≤ v ^ 2) {n i : ℕ} (hn : n ≤ 2 * i + 1) :
    ∫ χ, |(∑ x, m x * χ x) ^ 3 * (∑ x, β x * χ x) ^ n| ∂F.law a t ≤ v ^ 3 * ((1 + 2 * ((2 * (3 * (i + 1)) - 1)‼ : ℝ)) * smc_E F a t i β) := by
  have := A.pr
  have pX := smc_Po.lin β
  have pM := smc_Po.lin m
  have pR : smc_Po fun χ : F.Fld a => v ^ 3 * (1 + 2 * ((∑ x, m x * χ x) / v) ^ (2 * (3 * (i + 1))) + (∑ x, β x * χ x) ^ (2 * (i + 1))) := by
    have p1 : smc_Po fun χ : F.Fld a => ((∑ x, m x * χ x) / v) ^ (2 * (3 * (i + 1))) := by
      have := (pM.cmul v⁻¹).pow (2 * (3 * (i + 1)))
      simpa only [div_eq_inv_mul] using this
    exact (((smc_Po.const 1).add (p1.cmul 2)).add (pX.pow _)).cmul (v ^ 3)
  refine (integral_mono (((pM.pow 3).mul (pX.pow n)).abs.int A) (pR.int A) fun χ => smc_M3 v0 hn).trans ?_
  have i1 : Integrable (fun χ : F.Fld a => ((∑ x, m x * χ x) / v) ^ (2 * (3 * (i + 1)))) (F.law a t) := by
    have := ((pM.cmul v⁻¹).pow (2 * (3 * (i + 1)))).int A
    simpa only [div_eq_inv_mul] using this
  have i3 : Integrable (fun χ : F.Fld a => 1 + 2 * ((∑ x, m x * χ x) / v) ^ (2 * (3 * (i + 1)))) (F.law a t) := (integrable_const _).add (i1.const_mul 2)
  rw [integral_const_mul, integral_add i3 ((pX.pow _).int A), integral_add (integrable_const _) (i1.const_mul 2), integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∫ χ, ((∑ x, m x * χ x) / v) ^ (2 * (3 * (i + 1))) ∂F.law a t ≤ ((2 * (3 * (i + 1)) - 1)‼ : ℝ) := by
    simp only [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine (smc_momV B A h (3 * (i + 1))).trans (le_of_eq ?_)
    rw [← pow_mul]
  have E1 := smc_E1 (F := F) (a := a) (t := t) i β
  have d0 : (0 : ℝ) ≤ ((2 * (3 * (i + 1)) - 1)‼ : ℝ) := by positivity
  have e : ∫ χ, (∑ x, β x * χ x) ^ (2 * (i + 1)) ∂F.law a t = smc_E F a t i β - 1 := by unfold smc_E; ring
  rw [e]; simp only [integral_const, probReal_univ, one_smul]
  nlinarith

/-- The norm with `p = (2i+2)/(2i+1)`. -/
lemma smc_nrmn (A : smb_At F a t k) (β : F.Site a → ℝ) (c : ℝ) {n i : ℕ} (hn : n ≤ 2 * i + 1) :
    F.nrm a t ((2 * i + 2 : ℝ) / (2 * i + 1)) (fun χ => c * (∑ x, β x * χ x) ^ n) ≤ |c| * smc_E F a t i β := by
  have := A.pr
  have pX := smc_Po.lin β
  set p : ℝ := (2 * i + 2 : ℝ) / (2 * i + 1) with hp
  have i0 : (0 : ℝ) < 2 * i + 1 := by positivity
  have p1 : 1 ≤ p := by rw [hp, le_div_iff₀ i0]; linarith
  have p0 : 0 < p := by linarith
  have E1 := smc_E1 (F := F) (a := a) (t := t) i β
  have E0 : 0 ≤ smc_E F a t i β := by linarith
  unfold sm_Fam.nrm
  have h : ∫ χ, |c * (∑ x, β x * χ x) ^ n| ^ p ∂F.law a t ≤ |c| ^ p * smc_E F a t i β := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun χ => by positivity) (((smc_Po.const 1).add (pX.pow (2 * (i + 1)))).cmul (|c| ^ p) |>.int A) (ae_of_all _ fun χ => ?_)).trans (le_of_eq ?_)
    · dsimp only
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set x := ∑ x, β x * χ x
      have x0 := abs_nonneg x
      have ex : x ^ (2 * (i + 1)) = |x| ^ (2 * (i + 1)) := (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
      rw [abs_pow, ex]
      have y0 := pow_nonneg x0 (2 * (i + 1))
      rcases le_total |x| 1 with h | h
      · have := Real.rpow_le_one (pow_nonneg x0 n) (pow_le_one₀ x0 h) p0.le; linarith
      · have h1 : (|x| ^ n) ^ p ≤ (|x| ^ (2 * i + 1)) ^ p := Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ h hn) p0.le
        have h2 : (|x| ^ (2 * i + 1)) ^ p = |x| ^ (2 * (i + 1)) := by
          rw [← Real.rpow_natCast |x| (2 * i + 1), ← Real.rpow_mul x0, ← Real.rpow_natCast]; congr 1; rw [hp]; push_cast; field_simp
        linarith
    · rw [integral_const_mul, integral_add (integrable_const _) ((pX.pow _).int A)]; simp [smc_E]
  calc _ ≤ (|c| ^ p * smc_E F a t i β) ^ (1 / p) := Real.rpow_le_rpow (integral_nonneg fun χ => by positivity) h (by positivity)
    _ = |c| * smc_E F a t i β ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) E0, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel p0.ne', Real.rpow_one]
    _ ≤ |c| * smc_E F a t i β ^ (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le E1 ?_) (abs_nonneg _)
        rw [div_le_one p0]; exact p1
    _ = _ := by rw [Real.rpow_one]

noncomputable def smc_Xc (k : ℕ) : ℝ := 4 * (81 * (k : ℝ) ^ 5 * 2049 ^ 3) ^ 2 + 81 * k ^ 5 * 8 * 40000
lemma smc_Xc0 (k : ℕ) : 0 ≤ smc_Xc k := by unfold smc_Xc; positivity

/-- `|f| ≤ c Ω³`. -/
lemma smc_GG3 (B : sm_Base F) (A : smb_At F a t k) (h8 : 4 * k * (a * smb_s F a) ≤ 1) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * F.O3 a y) :
    F.GGk a t (fun x => a ^ 3 * f x) (fun x => a ^ 3 * f x) ≤ c ^ 2 * smc_Xc k * (1 + F.S a t) := by
  have a0 := A.O.a0
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have S0 := sm_S_nn (F := F) a t
  have p0 : 0 ≤ a * smb_s F a := by positivity
  have O3p : ∀ x : F.Site a, 0 < F.O3 a x := fun x => pow_pos (smb_Om_pos x) 3
  have h1 : ∀ u, smc_sm F a f u ≤ c * (81 * k ^ 5 * 2049 ^ 3) * F.O3 a u := fun u => by
    refine (smc_near A.K u f (c := c * (2049 ^ 3 * F.O3 a u)) fun x hx => ?_).trans (le_of_eq (by ring))
    refine (hf x).trans (mul_le_mul_of_nonneg_left ?_ c0)
    unfold sm_Fam.O3
    rw [← mul_pow]
    exact pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om_slow a0 (by push_cast; have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [mul_nonneg k0 p0]) hx) 3
  have h2 := smc_GGk A.K B A.O (t := t) h1 (m := c * 8) fun x => (hf x).trans (mul_le_mul_of_nonneg_left (by
    unfold sm_Fam.O3
    calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (smb_Om_pos x).le (smc_O_le x) 3
      _ = 8 := by norm_num) c0)
  rw [smc_GG_smul] at h2
  have h3 := smb_S_GG (t := t) B A.O
  have G0 := sma_cGG_nn (F := F) (a := a) (t := t) B A.O (F.O3 a) (F.O3 a)
  have h4 : F.GG a t (F.O3 a) (F.O3 a) ≤ 4 * F.S a t := by rw [h3]; nlinarith [A.O.r1]
  have h5 : a ^ 4 * ∑ x : F.Site a, |f x| ≤ c * 40000 := by
    have := smb_O3_sum (F := F) a0 A.a1
    rw [le_div_iff₀ (by positivity)] at this
    calc _ ≤ a ^ 4 * ∑ x : F.Site a, c * F.O3 a x := by gcongr with x _; exact hf x
      _ = c * ((∑ x : F.Site a, F.O3 a x) * a ^ 4) := by rw [← mul_sum]; ring
      _ ≤ _ := by gcongr
  have h6 : (a * smb_s F a) ^ 2 ≤ 1 := pow_le_one₀ p0 (by have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
                                                          nlinarith)
  have t2 : 81 * (k : ℝ) ^ 5 * (a * smb_s F a) ^ 2 * (c * 8) * (a ^ 4 * ∑ x, |f x|) ≤ 81 * k ^ 5 * 1 * (c * 8) * (c * 40000) := by gcongr
  have t1 : (c * (81 * (k : ℝ) ^ 5 * 2049 ^ 3)) ^ 2 * F.GG a t (F.O3 a) (F.O3 a) ≤ (c * (81 * k ^ 5 * 2049 ^ 3)) ^ 2 * (4 * F.S a t) := by gcongr
  have w1 : 0 ≤ (c * (81 * (k : ℝ) ^ 5 * 2049 ^ 3)) ^ 2 := by positivity
  have w2 : 0 ≤ 81 * (k : ℝ) ^ 5 * (c * 8) * (c * 40000) * F.S a t := by positivity
  calc _ ≤ _ := h2.trans (add_le_add t1 t2)
    _ ≤ _ := by unfold smc_Xc; nlinarith
end Rg
