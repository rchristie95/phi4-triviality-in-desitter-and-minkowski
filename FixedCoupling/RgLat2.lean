import FixedCoupling.RgNorm5

/-!
# Lemma `lem:segment` (stability along the segment) of `small_coupling_revised.tex`

`Rg.lat_segment`: with `A_t = (1-t) U(φ) + t V̂(φ+ζ)`, `φ_t = φ + tζ`,
`p(b,φ_t)^k ‖e^(-A_t(b))‖_(𝔥,T(φ)) ≤ C_k 𝒢(b,φ_t) exp(η₁ ‖ζ‖²_(ℓ,Φ(b^□))) exp(6 γ P_B²)`.

`‖·‖_(𝔥,T(φ))` is the Taylor norm `norm_T` over the lattice norm `norm_Phi`, `𝒢 = norm_cG` with
power one, as in `RgNorm5`. (T5) is used as proved in `RgNorm2` (`norm_T_exp_neg`), the bound for
polynomials of (T4) as proved in `RgNorm4`. The potentials are complex, with coefficients that depend
on the site: `u(x) + g(x) φ_x⁴/4 + ν(x) φ_x²/2` and a part `G` with the gradient terms.

What is a hypothesis, and how the statement differs from the text:
* Sizes: `g n 𝔥⁴ = k₄` (`n` the number of sites of `b`; in the text `k₄ = k₀⁴`),
  `Re g(x) ≥ c₀ g`, `|g(x)| ≤ C_D g`, `|g(x)| ≤ (6/5) Re g(x)` (this is "`c'` small" in the text),
  `|u(x)| n ≤ 1`, `|ν(x)| n 𝔥² ≤ m ≤ 1`. In the text `m = C_L (1+B) g^(1/2)`.
* The gradient part of `U` and of `V̂` is any smooth function that is a polynomial of degree at most 2,
  depends on the field in `b^□` only, and has norm at most `γ` at zero field; in the text
  `γ = C_L g^(1/2)`. The special form of the monomials is not used.
* `P_B` is any number that is at least `1 + ‖φ‖_(𝔥,Φ(b^□))`.
* The constant `C_k` depends on `k`, `κ₀`, `c₀`, `k₄`, `C_D` only. `η₁ = (2m+6γ)(ℓ/𝔥)²`, which is
  smaller than the `η₁` of the text by the factor `(ℓ/𝔥)²`.
* No difference between `j ≥ 1` and `j = 0` is needed. `t` is in `[0,1]`.
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg

/-! ### Elementary inequalities -/

theorem lat_pow_four (a h : ℝ) : (a + h) ^ 4 ≤ 5 / 4 * a ^ 4 + 5000 * h ^ 4 := by
  have h1 : 4 * a ^ 3 * h ≤ 1 / 8 * a ^ 4 + 32 * (a * h) ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 - 16 * (a * h))]
  have h2 : 4 * a * h ^ 3 ≤ 2 * (a * h) ^ 2 + 2 * h ^ 4 := by nlinarith [sq_nonneg (a * h - h ^ 2)]
  have h3 : 40 * (a * h) ^ 2 ≤ 1 / 8 * a ^ 4 + 3200 * h ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - 160 * h ^ 2)]
  have h4 : 0 ≤ h ^ 4 := by positivity
  nlinarith

theorem lat_pow_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ k ≤ k.factorial * Real.exp (1 + x) := by
  have := Real.pow_div_factorial_le_exp (1 + x) (by linarith) k
  rwa [div_le_iff₀ (by positivity), mul_comm] at this

/-- `-c u⁴ + B u² + k log(1+u)` is bounded. -/
theorem lat_bdd (k : ℕ) {c B : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ k * Real.exp (-c * u ^ 4 + B * u ^ 2) ≤
      k.factorial * Real.exp (2 + (B + 1) ^ 2 / (4 * c)) := by
  calc _ ≤ k.factorial * Real.exp (1 + u) * Real.exp (-c * u ^ 4 + B * u ^ 2) :=
        mul_le_mul_of_nonneg_right (lat_pow_exp k hu) (Real.exp_pos _).le
    _ = k.factorial * Real.exp (1 + u + (-c * u ^ 4 + B * u ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : (B + 1) * u ^ 2 ≤ c * u ^ 4 + (B + 1) ^ 2 / (4 * c) := by
          have h2 : c * u ^ 4 + (B + 1) ^ 2 / (4 * c) - (B + 1) * u ^ 2
              = (2 * c * u ^ 2 - (B + 1)) ^ 2 / (4 * c) := by field_simp; ring
          have h3 : 0 ≤ (2 * c * u ^ 2 - (B + 1)) ^ 2 / (4 * c) := by positivity
          linarith
        nlinarith [sq_nonneg (u - 1)]

/-! ### The terms at one site -/

variable {d M : ℕ} [NeZero M]

/-- `‖φ_x + a‖ ≤ |φ_x + a| + h` in the Taylor norm. -/
theorem lat_T_coord {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) (x : norm_Site d M) (a : ℝ)
    (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi h R P) (fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ)) φ
      ≤ ENNReal.ofReal (|φ x + a| + h) := by
  let ev : (norm_Site d M → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
  have hF : (fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ)) = fun ψ => ev ψ + (a : ℂ) := by
    funext ψ; simp [ev]
  have hd : fderiv ℝ (fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ)) = fun _ => ev := by
    rw [hF]; funext ψ
    rw [fderiv_add_const]; exact ev.fderiv
  rw [norm_T_eq_add, tsum_eq_single 0]
  · rw [ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg h)]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_A]
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
      refine norm_D_le fun f hf => ?_
      rw [iteratedFDeriv_one_apply, hd]
      have h1 := norm_abs_le_Phi (R := R) hh P (f 0) x
      have h2 : ‖ev (f 0)‖ ≤ h := by
        simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
        refine h1.trans ?_
        exact mul_le_of_le_one_right (NNReal.coe_nonneg h) (hf 0)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h2
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [norm_A]
    have : norm_D (norm_Phi h R P) (fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ))
        (n.succ + 1) φ = 0 := by
      refine le_antisymm (norm_D_le fun f _ => ?_) zero_le
      rw [iteratedFDeriv_succ_apply_right, hd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
    rw [this, mul_zero]

/-- `u + g φ⁴/4 + ν φ²/2` at the site `x`, at the field `φ + a`. -/
noncomputable def lat_V (u g ν : ℂ) (x : norm_Site d M) (a : ℝ) (ψ : norm_Site d M → ℝ) : ℂ :=
  u + g / 4 * ((ψ x + a : ℝ) : ℂ) ^ 4 + ν / 2 * ((ψ x + a : ℝ) : ℂ) ^ 2

theorem lat_coord_smooth (x : norm_Site d M) (a : ℝ) :
    ContDiff ℝ ∞ fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : norm_Site d M => ℝ) x)).contDiff
    (n := ∞)
  have h2 := h.add (contDiff_const (c := (a : ℂ)))
  convert h2 using 2; simp

theorem lat_V_smooth (u g ν : ℂ) (x : norm_Site d M) (a : ℝ) : ContDiff ℝ ∞ (lat_V u g ν x a) := by
  have h1 : ContDiff ℝ ∞ fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ) :=
    lat_coord_smooth x a
  unfold lat_V
  exact (contDiff_const.add (contDiff_const.mul (h1.pow 4))).add (contDiff_const.mul (h1.pow 2))

/-- The Taylor norm of the terms at one site. -/
theorem lat_V_norm {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) (u g ν : ℂ) (x : norm_Site d M) (a : ℝ)
    (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi h R P) (lat_V u g ν x a) φ ≤ ENNReal.ofReal
      (‖u‖ + ‖g‖ / 4 * (|φ x + a| + h) ^ 4 + ‖ν‖ / 2 * (|φ x + a| + h) ^ 2) := by
  have h1 : ContDiff ℝ ∞ fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ) :=
    lat_coord_smooth x a
  have hp : ∀ n : ℕ, norm_T (norm_Phi h R P)
      (fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ) ^ n) φ
        ≤ ENNReal.ofReal ((|φ x + a| + h) ^ n) := by
    intro n
    have h2 := norm_T_prod_le (norm_Phi h R P) (Finset.range n)
      (F := fun _ => fun ψ : norm_Site d M → ℝ => ((ψ x + a : ℝ) : ℂ)) (fun _ _ => h1) φ
    simp only [prod_const, card_range] at h2
    refine h2.trans ?_
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left₀ zero_le (lat_T_coord hh P x a φ) n
  have hm : ∀ (c : ℂ) (n : ℕ), norm_T (norm_Phi h R P)
      (fun ψ : norm_Site d M → ℝ => c * ((ψ x + a : ℝ) : ℂ) ^ n) φ
        ≤ ENNReal.ofReal (‖c‖ * (|φ x + a| + h) ^ n) := by
    intro c n
    refine (norm_T_mul_le _ contDiff_const (h1.pow n) φ).trans ?_
    rw [norm_T_const, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_right (hp n) _
  have s1 := norm_T_add_le (norm_Phi h R P) (F₁ := fun _ => u)
    (F₂ := fun ψ : norm_Site d M → ℝ => g / 4 * ((ψ x + a : ℝ) : ℂ) ^ 4) contDiff_const
    (contDiff_const.mul (h1.pow 4)) φ
  have s2 := norm_T_add_le (norm_Phi h R P)
    (F₁ := fun ψ : norm_Site d M → ℝ => u + g / 4 * ((ψ x + a : ℝ) : ℂ) ^ 4)
    (F₂ := fun ψ : norm_Site d M → ℝ => ν / 2 * ((ψ x + a : ℝ) : ℂ) ^ 2)
    (contDiff_const.add (contDiff_const.mul (h1.pow 4))) (contDiff_const.mul (h1.pow 2)) φ
  have e4 : ‖g / 4‖ = ‖g‖ / 4 := by rw [norm_div]; norm_num
  have e2 : ‖ν / 2‖ = ‖ν‖ / 2 := by rw [norm_div]; norm_num
  have m4 := hm (g / 4) 4
  have m2 := hm (ν / 2) 2
  rw [e4] at m4
  rw [e2] at m2
  rw [norm_T_const] at s1
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_norm]
  exact s2.trans (add_le_add (s1.trans (add_le_add le_rfl m4)) m2)

omit [NeZero M] in
/-- The exponent of (T5) for the terms at one site. -/
theorem lat_V_exponent (u g ν : ℂ) (hg : ‖g‖ ≤ 6 / 5 * g.re) (x : norm_Site d M) (a : ℝ) {h : ℝ}
    (φ : norm_Site d M → ℝ) :
    -2 * (lat_V u g ν x a φ).re +
        (‖u‖ + ‖g‖ / 4 * (|φ x + a| + h) ^ 4 + ‖ν‖ / 2 * (|φ x + a| + h) ^ 2)
      ≤ 3 * ‖u‖ - 1 / 8 * g.re * (φ x + a) ^ 4 + 1250 * ‖g‖ * h ^ 4
        + ‖ν‖ * (2 * (φ x + a) ^ 2 + h ^ 2) := by
  set s := φ x + a with hs
  have e : (lat_V u g ν x a φ).re = u.re + g.re / 4 * s ^ 4 + ν.re / 2 * s ^ 2 := by
    rw [lat_V, ← hs]
    have h4 : ((s : ℝ) : ℂ) ^ 4 = ((s ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    have h2 : ((s : ℝ) : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, h2, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
    norm_num
  rw [e]
  have h4 := lat_pow_four |s| h
  have a4 : |s| ^ 4 = s ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have a2 : |s| ^ 2 = s ^ 2 := sq_abs s
  rw [a4] at h4
  have h2 : (|s| + h) ^ 2 ≤ 2 * s ^ 2 + 2 * h ^ 2 := by nlinarith [sq_nonneg (|s| - h)]
  have u1 := Complex.abs_re_le_norm u
  have u2 := Complex.abs_re_le_norm ν
  have u1' := (abs_le.1 u1).1
  have u2' := (abs_le.1 u2).1
  have g0 := norm_nonneg g
  have n0 := norm_nonneg ν
  have m1 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ‖g‖ / 4)
  have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖ν‖ / 2)
  have m3 := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 5 / 16 * s ^ 4)
  have m4 := mul_le_mul_of_nonneg_right u2' (by positivity : 0 ≤ s ^ 2)
  nlinarith

/-! ### Exponents add up -/

/-- `F` is smooth and `-2 Re F(φ) + ‖F‖_(T(φ)) ≤ e`. -/
def lat_Ex (p : Seminorm ℝ (norm_Site d M → ℝ)) (φ : norm_Site d M → ℝ)
    (F : (norm_Site d M → ℝ) → ℂ) (e : ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∃ N : ℝ, 0 ≤ N ∧ norm_T p F φ ≤ ENNReal.ofReal N ∧ -2 * (F φ).re + N ≤ e

variable {p : Seminorm ℝ (norm_Site d M → ℝ)} {φ : norm_Site d M → ℝ}

theorem lat_Ex.mono {F : (norm_Site d M → ℝ) → ℂ} {e e' : ℝ} (h : lat_Ex p φ F e) (he : e ≤ e') :
    lat_Ex p φ F e' := by
  obtain ⟨hF, N, h0, h1, h2⟩ := h
  exact ⟨hF, N, h0, h1, h2.trans he⟩

theorem lat_Ex.add {F G : (norm_Site d M → ℝ) → ℂ} {e e' : ℝ} (h : lat_Ex p φ F e)
    (h' : lat_Ex p φ G e') : lat_Ex p φ (fun ψ => F ψ + G ψ) (e + e') := by
  obtain ⟨hF, N, h0, h1, h2⟩ := h
  obtain ⟨hG, N', h0', h1', h2'⟩ := h'
  refine ⟨hF.add hG, N + N', by positivity, ?_, ?_⟩
  · rw [ENNReal.ofReal_add h0 h0']
    exact (norm_T_add_le p hF hG φ).trans (add_le_add h1 h1')
  · rw [Complex.add_re]; linarith

theorem lat_Ex.smul {F : (norm_Site d M → ℝ) → ℂ} {e r : ℝ} (h : lat_Ex p φ F e) (hr : 0 ≤ r) :
    lat_Ex p φ (fun ψ => (r : ℂ) * F ψ) (r * e) := by
  obtain ⟨hF, N, h0, h1, h2⟩ := h
  refine ⟨contDiff_const.mul hF, r * N, by positivity, ?_, ?_⟩
  · refine (norm_T_mul_le p contDiff_const hF φ).trans ?_
    rw [norm_T_const, ENNReal.ofReal_mul hr, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr]
    exact mul_le_mul_right h1 _
  · rw [Complex.re_ofReal_mul]
    nlinarith

theorem lat_Ex.sum {ι : Type*} (s : Finset ι) {F : ι → (norm_Site d M → ℝ) → ℂ} {e : ι → ℝ}
    (h : ∀ i ∈ s, lat_Ex p φ (F i) (e i)) : lat_Ex p φ (fun ψ => ∑ i ∈ s, F i ψ) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiff_const, 0, le_rfl, ?_, by simp⟩
    simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- (T5). -/
theorem lat_Ex.exp {F : (norm_Site d M → ℝ) → ℂ} {e : ℝ} (h : lat_Ex p φ F e) :
    norm_T p (fun ψ => Complex.exp (-F ψ)) φ ≤ ENNReal.ofReal (Real.exp e) := by
  obtain ⟨hF, N, h0, h1, h2⟩ := h
  have ht : norm_T p F φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  refine (norm_T_exp_neg p hF φ ht).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have := ENNReal.toReal_le_of_le_ofReal h0 h1
  linarith

/-- The exponent of a function of norm at most `N`. -/
theorem lat_Ex_of_norm {F : (norm_Site d M → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) {N : ℝ} (h0 : 0 ≤ N)
    (h1 : norm_T p F φ ≤ ENNReal.ofReal N) : lat_Ex p φ F (3 * N) := by
  refine ⟨hF, N, h0, h1, ?_⟩
  have h2 := (norm_enorm_le_T p F φ).trans h1
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff h0] at h2
  have := (abs_le.1 (Complex.abs_re_le_norm (F φ))).1
  linarith

/-! ### The lemma -/

/-- A potential on the block `b`: constants, quartic and mass terms, and the rest `G`. -/
noncomputable def lat_U (b : Finset (norm_Site d M)) (u g ν : norm_Site d M → ℂ)
    (G : (norm_Site d M → ℝ) → ℂ) (ψ : norm_Site d M → ℝ) : ℂ :=
  (∑ x ∈ b, (u x + g x / 4 * (ψ x : ℂ) ^ 4 + ν x / 2 * (ψ x : ℂ) ^ 2)) + G ψ

/-- Block average of `|φ/h|⁴`. -/
noncomputable def lat_avg4 (S : Finset (norm_Site d M)) (h : ℝ≥0) (φ : norm_Site d M → ℝ) : ℝ :=
  (∑ x ∈ S, (φ x / h) ^ 4) / S.card

/-- `p(b,φ) = 1 + ‖φ/h‖_(L⁴(b)) + ‖φ‖_(h,Φ~(b^□))`. -/
noncomputable def lat_p (S : Finset (norm_Site d M)) (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site d M))
    (c : norm_Site d M → Fin d → ℝ) (φ : norm_Site d M → ℝ) : ℝ :=
  1 + lat_avg4 S h φ ^ (1 / 4 : ℝ) + norm_PhiA h R P Y c φ

/-- The conditions on the coefficients of a potential on `b`. -/
structure lat_Coef (b : Finset (norm_Site d M)) (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site d M))
    (c₀ CD g₀ m γ : ℝ) (u g ν : norm_Site d M → ℂ) (G : (norm_Site d M → ℝ) → ℂ) : Prop where
  re : ∀ x ∈ b, c₀ * g₀ ≤ (g x).re
  im : ∀ x ∈ b, ‖g x‖ ≤ 6 / 5 * (g x).re
  up : ∀ x ∈ b, ‖g x‖ ≤ CD * g₀
  const : ∀ x ∈ b, ‖u x‖ * b.card ≤ 1
  mass : ∀ x ∈ b, ‖ν x‖ * (b.card * (h : ℝ) ^ 2) ≤ m
  smooth : ContDiff ℝ ∞ G
  deg : ∀ ψ, iteratedFDeriv ℝ 3 G ψ = 0
  dep : norm_Dep G Y
  grad : norm_T (norm_Phi h R P) G 0 ≤ ENNReal.ofReal γ

omit [NeZero M] in
theorem lat_avg_sq (S : Finset (norm_Site d M)) (h : ℝ≥0) (φ : norm_Site d M → ℝ) :
    norm_avg S h φ ≤ (lat_avg4 S h φ ^ (1 / 4 : ℝ)) ^ 2 := by
  have h4 : 0 ≤ lat_avg4 S h φ := by unfold lat_avg4; positivity
  have h2 : 0 ≤ norm_avg S h φ := by unfold norm_avg; positivity
  have e : (lat_avg4 S h φ ^ (1 / 4 : ℝ)) ^ 2 = √(lat_avg4 S h φ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4, Real.sqrt_eq_rpow]; norm_num
  rw [e]
  refine Real.le_sqrt_of_sq_le ?_
  unfold norm_avg lat_avg4
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => (φ x / h) ^ 2)
  have e4 : ∀ x, ((φ x / h) ^ 2) ^ 2 = (φ x / h) ^ 4 := fun x => by ring
  simp only [e4] at this
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Lemma `lem:segment`.** -/
theorem lat_segment (k : ℕ) {κ c₀ k₄ CD : ℝ} (hc₀ : 0 < c₀) (hk₄ : 0 < k₄) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Finset (norm_Site d M)) (_ : b.Nonempty) (h l R : ℝ≥0) (P : ℕ)
      (Y : Set (norm_Site d M)) (cc : norm_Site d M → Fin d → ℝ) (g₀ m γ : ℝ)
      (_ : (b : Set (norm_Site d M)) ⊆ Y) (_ : h ≠ 0) (_ : l ≠ 0) (_ : l ≤ h)
      (_ : 0 < g₀) (_ : g₀ * b.card * (h : ℝ) ^ 4 = k₄) (_ : m ≤ 1) (_ : 0 ≤ γ)
      (u g ν u' g' ν' : norm_Site d M → ℂ) (G G' : (norm_Site d M → ℝ) → ℂ)
      (_ : lat_Coef b h R P Y c₀ CD g₀ m γ u g ν G)
      (_ : lat_Coef b h R P Y c₀ CD g₀ m γ u' g' ν' G')
      (φ ζ : norm_Site d M → ℝ) (t PB : ℝ) (_ : 0 ≤ t) (_ : t ≤ 1)
      (_ : 1 + norm_PhiY h R P Y φ ≤ PB),
      ENNReal.ofReal (lat_p b h R P Y cc (φ + t • ζ) ^ k) *
        norm_T (norm_Phi h R P) (fun ψ => Complex.exp (-((1 - t : ℝ) * lat_U b u g ν G ψ
          + (t : ℝ) * lat_U b u' g' ν' G' (ψ + ζ)))) φ
      ≤ ENNReal.ofReal (C * norm_cG κ h l R P (fun _ : Unit => b) (fun _ => Y) (fun _ => cc) 1 univ
          (fun _ => φ + t • ζ)
        * Real.exp ((2 * m + 6 * γ) * ((l : ℝ) / h) ^ 2 * norm_PhiY l R P Y ζ ^ 2)
        * Real.exp (6 * γ * PB ^ 2)) := by
  refine ⟨Real.exp (4 + 1250 * CD * k₄) * (k.factorial * Real.exp (2 + (2 + κ + 1) ^ 2 / (4 * (c₀ * k₄ / 8)))) *
    (k.factorial * Real.exp (3 / 2)), by positivity, ?_⟩
  intro b hb h l R P Y cc g₀ m γ hbY hh hl hlh hg₀ hk hm hγ u g ν u' g' ν' G G' hU hU' φ ζ t PB ht0 ht1 hPB
  have hh' : (0 : ℝ) < h := by positivity
  have hl' : (0 : ℝ) < l := by positivity
  have hn : (0 : ℝ) < b.card := by exact_mod_cast hb.card_pos
  have hm0 : 0 ≤ m := by
    obtain ⟨x, hx⟩ := hb
    exact le_trans (by positivity) (hU.mass x hx)
  set Z := norm_PhiY h R P Y ζ with hZ
  have hZ0 : 0 ≤ Z := apply_nonneg _ _
  have hPB0 : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  set y : norm_Site d M → ℝ := φ + t • ζ with hy
  have hyx : ∀ x, y x = φ x + t * ζ x := fun x => by simp [hy]
  -- the terms at the sites
  have hsite : ∀ x ∈ b, lat_Ex (norm_Phi h R P) φ
      (fun ψ => ((1 - t : ℝ) : ℂ) * lat_V (u x) (g x) (ν x) x 0 ψ
        + (t : ℂ) * lat_V (u' x) (g' x) (ν' x) x (ζ x) ψ)
      (3 / b.card - c₀ * g₀ / 8 * y x ^ 4 + 1250 * (CD * g₀) * (h : ℝ) ^ 4
        + m / (b.card * (h : ℝ) ^ 2) * (2 * y x ^ 2) + m / b.card * (2 * Z ^ 2 + 1)) := by
    intro x hx
    have E1 : lat_Ex (norm_Phi h R P) φ (lat_V (u x) (g x) (ν x) x 0) _ :=
      ⟨lat_V_smooth _ _ _ _ _, _, by positivity, lat_V_norm hh P _ _ _ x 0 φ,
        lat_V_exponent _ _ _ (hU.im x hx) x 0 φ⟩
    have E2 : lat_Ex (norm_Phi h R P) φ (lat_V (u' x) (g' x) (ν' x) x (ζ x)) _ :=
      ⟨lat_V_smooth _ _ _ _ _, _, by positivity, lat_V_norm hh P _ _ _ x (ζ x) φ,
        lat_V_exponent _ _ _ (hU'.im x hx) x (ζ x) φ⟩
    refine ((E1.smul (by linarith : 0 ≤ 1 - t)).add (E2.smul ht0)).mono ?_
    rw [add_zero]
    have hζ : ζ x ^ 2 ≤ (h : ℝ) ^ 2 * Z ^ 2 := by
      have h1 := norm_abs_le_PhiY (R := R) hh P ζ (hbY hx)
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have q2 : (1 - t) * φ x ^ 2 + t * (φ x + ζ x) ^ 2 ≤ y x ^ 2 + (h : ℝ) ^ 2 * Z ^ 2 := by
      have e : (1 - t) * φ x ^ 2 + t * (φ x + ζ x) ^ 2 = y x ^ 2 + t * (1 - t) * ζ x ^ 2 := by
        rw [hyx]; ring
      have : t * (1 - t) ≤ 1 := by nlinarith
      rw [e]
      nlinarith [sq_nonneg (ζ x)]
    have q4 : y x ^ 4 ≤ (1 - t) * φ x ^ 4 + t * (φ x + ζ x) ^ 4 := by
      have := (even_two_mul 2).convexOn_pow (𝕜 := ℝ)
      have h1 := this.2 (Set.mem_univ (φ x)) (Set.mem_univ (φ x + ζ x))
        (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      simp only [smul_eq_mul] at h1
      rw [hyx]
      norm_num at h1
      convert h1 using 2
      ring
    have key : ∀ (u g ν : norm_Site d M → ℂ) (G : (norm_Site d M → ℝ) → ℂ) (s : ℝ),
        lat_Coef b h R P Y c₀ CD g₀ m γ u g ν G →
        3 * ‖u x‖ - 1 / 8 * (g x).re * s ^ 4 + 1250 * ‖g x‖ * (h : ℝ) ^ 4
          + ‖ν x‖ * (2 * s ^ 2 + (h : ℝ) ^ 2) ≤
        3 / b.card - c₀ * g₀ / 8 * s ^ 4 + 1250 * (CD * g₀) * (h : ℝ) ^ 4
          + m / (b.card * (h : ℝ) ^ 2) * (2 * s ^ 2 + (h : ℝ) ^ 2) := by
      intro u g ν G s H
      have a1 : ‖u x‖ ≤ 1 / b.card := by rw [le_div_iff₀ hn]; exact H.const x hx
      have a2 : ‖ν x‖ ≤ m / (b.card * (h : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; exact H.mass x hx
      have a3 := mul_le_mul_of_nonneg_right (H.re x hx) (by positivity : 0 ≤ s ^ 4)
      have a4 := mul_le_mul_of_nonneg_right (H.up x hx) (by positivity : 0 ≤ (h : ℝ) ^ 4)
      have a5 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ 2 * s ^ 2 + (h : ℝ) ^ 2)
      have a6 : (3 : ℝ) / b.card = 3 * (1 / b.card) := by ring
      rw [a6]
      linarith
    have k1 := mul_le_mul_of_nonneg_left (key u g ν G (φ x) hU) (by linarith : 0 ≤ 1 - t)
    have k2 := mul_le_mul_of_nonneg_left (key u' g' ν' G' (φ x + ζ x) hU') ht0
    have w0 : 0 ≤ m / (b.card * (h : ℝ) ^ 2) := by positivity
    have w1 := mul_le_mul_of_nonneg_left q2 w0
    have w2 := mul_le_mul_of_nonneg_left q4 (by positivity : 0 ≤ c₀ * g₀ / 8)
    have w3 : m / b.card = m / (b.card * (h : ℝ) ^ 2) * (h : ℝ) ^ 2 := by field_simp
    rw [w3]
    refine (add_le_add k1 k2).trans ?_
    nlinarith
  -- the gradient terms
  have hgrad : lat_Ex (norm_Phi h R P) φ
      (fun ψ => ((1 - t : ℝ) : ℂ) * G ψ + (t : ℂ) * G' (ψ + ζ)) (6 * γ * PB ^ 2 + 6 * γ * Z ^ 2) := by
    have hdeg : ∀ (u g ν : norm_Site d M → ℂ) (G : (norm_Site d M → ℝ) → ℂ) (χ : norm_Site d M → ℝ),
        lat_Coef b h R P Y c₀ CD g₀ m γ u g ν G → norm_T (norm_Phi h R P) G χ
          ≤ ENNReal.ofReal (γ * (1 + norm_PhiY h R P Y χ) ^ 2) := by
      intro u g ν G χ H
      have h0 : 0 ≤ norm_PhiY h R P Y χ := apply_nonneg _ _
      refine (norm_poly_Y h R P H.smooth H.deg H.dep χ).trans ?_
      rw [ENNReal.ofReal_mul hγ, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one h0,
        ENNReal.ofReal_one]
      exact mul_le_mul_left H.grad _
    have E1 := lat_Ex_of_norm hU.smooth (by positivity) (hdeg _ _ _ _ φ hU)
    have hsh : norm_T (norm_Phi h R P) (fun ψ => G' (ψ + ζ)) φ = norm_T (norm_Phi h R P) G' (φ + ζ) :=
      tsum_congr fun n => by simp only [norm_A, norm_D, iteratedFDeriv_comp_add_right]
    have E2 := lat_Ex_of_norm (F := fun ψ => G' (ψ + ζ)) (by have := hU'.smooth; fun_prop)
      (by have : 0 ≤ norm_PhiY h R P Y (φ + ζ) := apply_nonneg _ _
          positivity) (hsh ▸ hdeg _ _ _ _ (φ + ζ) hU')
    refine ((E1.smul (by linarith : 0 ≤ 1 - t)).add (E2.smul ht0)).mono ?_
    have h1 : norm_PhiY h R P Y (φ + ζ) ≤ norm_PhiY h R P Y φ + Z := map_add_le_add _ _ _
    have h2 : 0 ≤ norm_PhiY h R P Y (φ + ζ) := apply_nonneg _ _
    have h3 : (1 + norm_PhiY h R P Y (φ + ζ)) ^ 2 ≤ 2 * PB ^ 2 + 2 * Z ^ 2 := by
      have : (1 + norm_PhiY h R P Y (φ + ζ)) ^ 2 ≤ (PB + Z) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (PB - Z)]
    have h4 : (1 + norm_PhiY h R P Y φ) ^ 2 ≤ 2 * PB ^ 2 + 2 * Z ^ 2 := by
      have : (1 + norm_PhiY h R P Y φ) ^ 2 ≤ PB ^ 2 := pow_le_pow_left₀ (by positivity) hPB 2
      nlinarith [sq_nonneg PB, sq_nonneg Z]
    have h5 := mul_le_mul_of_nonneg_left h3 hγ
    have h6 := mul_le_mul_of_nonneg_left h4 hγ
    have h7 := mul_le_mul_of_nonneg_left h5 ht0
    have h8 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 1 - t)
    nlinarith
  -- the sum
  have hall := ((lat_Ex.sum b hsite).add hgrad).exp
  have hF : (fun ψ : norm_Site d M → ℝ => Complex.exp (-((1 - t : ℝ) * lat_U b u g ν G ψ
      + (t : ℝ) * lat_U b u' g' ν' G' (ψ + ζ)))) = fun ψ => Complex.exp (-(∑ x ∈ b,
        (((1 - t : ℝ) : ℂ) * lat_V (u x) (g x) (ν x) x 0 ψ
        + (t : ℂ) * lat_V (u' x) (g' x) (ν' x) x (ζ x) ψ)
        + (((1 - t : ℝ) : ℂ) * G ψ + (t : ℂ) * G' (ψ + ζ)))) := by
    funext ψ
    congr 2
    simp only [lat_U, lat_V, sum_add_distrib, ← mul_sum, add_zero, Pi.add_apply]
    ring
  rw [hF]
  set w := lat_avg4 b h y ^ (1 / 4 : ℝ) with hw
  set v := norm_PhiA h R P Y cc y with hv
  have hA4 : 0 ≤ lat_avg4 b h y := by unfold lat_avg4; positivity
  have hw0 : 0 ≤ w := Real.rpow_nonneg hA4 _
  have hv0 : 0 ≤ v := apply_nonneg _ _
  have hw4 : lat_avg4 b h y = w ^ 4 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hA4]; norm_num
  have hA2 := lat_avg_sq b h y
  rw [← hw] at hA2
  have hA20 : 0 ≤ norm_avg b h y := by unfold norm_avg; positivity
  have hsum : ∑ x ∈ b, (3 / b.card - c₀ * g₀ / 8 * y x ^ 4 + 1250 * (CD * g₀) * (h : ℝ) ^ 4
        + m / (b.card * (h : ℝ) ^ 2) * (2 * y x ^ 2) + m / b.card * (2 * Z ^ 2 + 1))
      = 3 - c₀ * k₄ / 8 * w ^ 4 + 1250 * CD * k₄ + 2 * m * norm_avg b h y + m * (2 * Z ^ 2 + 1) := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [← hw4, ← hk]
    simp only [lat_avg4, norm_avg, div_pow, ← sum_div]
    field_simp
  rw [hsum] at hall
  have hZl : Z ≤ (l : ℝ) / h * norm_PhiY l R P Y ζ := by
    have := norm_PhiY_le hh hl (le_refl R) P Y ζ
    simpa [NNReal.smul_def] using this
  have hvl : v ≤ norm_PhiA l R P Y cc y := by
    have h1 : norm_PhiA h R P Y cc ≤ (l / h) • norm_PhiA l R P Y cc :=
      norm_inf_mono (norm_Phi_le hh hl (le_refl R) P) _
    have h2 := h1 y
    have h3 : 0 ≤ norm_PhiA l R P Y cc y := apply_nonneg _ _
    have h4 : (l : ℝ) / h ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hlh) hh'.le
    simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_div] at h2
    exact h2.trans (mul_le_of_le_one_left h3 h4)
  have hv'0 : 0 ≤ norm_PhiA l R P Y cc y := apply_nonneg _ _
  have hcG : norm_cG κ h l R P (fun _ : Unit => b) (fun _ => Y) (fun _ => cc) 1 univ (fun _ => y)
      = Real.exp (-κ * norm_avg b h y) * Real.exp (1 / 2 * norm_PhiA l R P Y cc y ^ 2) := by
    simp [norm_cG, norm_H, norm_Gt]
  have hZ2 : Z ^ 2 ≤ ((l : ℝ) / h) ^ 2 * norm_PhiY l R P Y ζ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hZ0 hZl 2
  refine (mul_le_mul_right hall _).trans ?_
  have hp0 : lat_p b h R P Y cc y = 1 + w + v := rfl
  rw [hp0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r1 : (1 + w + v) ^ k ≤ (1 + w) ^ k * (1 + v) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have r2 : (1 + v) ^ k ≤ k.factorial * Real.exp (3 / 2) * Real.exp (1 / 2 * norm_PhiA l R P Y cc y ^ 2) := by
    refine (lat_pow_exp k hv0).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : v ^ 2 ≤ norm_PhiA l R P Y cc y ^ 2 := pow_le_pow_left₀ hv0 hvl 2
    nlinarith [sq_nonneg (v - 1)]
  have r3 := lat_bdd k (B := 2 + κ) (by positivity : 0 < c₀ * k₄ / 8) hw0
  have r4 : 3 - c₀ * k₄ / 8 * w ^ 4 + 1250 * CD * k₄ + 2 * m * norm_avg b h y + m * (2 * Z ^ 2 + 1)
      + (6 * γ * PB ^ 2 + 6 * γ * Z ^ 2) ≤ (4 + 1250 * CD * k₄) + (-(c₀ * k₄ / 8) * w ^ 4 + (2 + κ) * w ^ 2)
        + (-κ * norm_avg b h y) + ((2 * m + 6 * γ) * ((l : ℝ) / h) ^ 2 * norm_PhiY l R P Y ζ ^ 2)
        + 6 * γ * PB ^ 2 := by
    have s1 := mul_le_mul_of_nonneg_left hA2 hκ
    have s2 : m * norm_avg b h y ≤ w ^ 2 := (mul_le_of_le_one_left hA20 hm).trans hA2
    have s3 := mul_le_mul_of_nonneg_left hZ2 (by positivity : 0 ≤ 2 * m + 6 * γ)
    linarith
  calc (1 + w + v) ^ k * Real.exp _ ≤ ((1 + w) ^ k * (k.factorial * Real.exp (3 / 2)
        * Real.exp (1 / 2 * norm_PhiA l R P Y cc y ^ 2))) * Real.exp _ :=
        mul_le_mul (r1.trans (mul_le_mul_of_nonneg_left r2 (by positivity))) (Real.exp_le_exp.2 r4)
          (Real.exp_pos _).le (by positivity)
    _ = Real.exp (4 + 1250 * CD * k₄) * ((1 + w) ^ k * Real.exp (-(c₀ * k₄ / 8) * w ^ 4 + (2 + κ) * w ^ 2))
        * (k.factorial * Real.exp (3 / 2)) * (Real.exp (-κ * norm_avg b h y)
          * Real.exp (1 / 2 * norm_PhiA l R P Y cc y ^ 2))
        * Real.exp ((2 * m + 6 * γ) * ((l : ℝ) / h) ^ 2 * norm_PhiY l R P Y ζ ^ 2)
        * Real.exp (6 * γ * PB ^ 2) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := by
        rw [hcG]
        gcongr

end Rg
