import FixedCoupling.RgSmbB13
import FixedCoupling.RgSmbB14
import FixedCoupling.RgSmbB4
/-!
# P5, part 16: the terms of the reduction that need the pairing with `X`: `smb_Cx.P1`, `P3`, `P5`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg

structure smb_Cx (F : sm_Fam) (a t : ℝ) (k : ℕ) (c C β : ℝ) (J u : F.Site a → F.Site a → ℝ) (T : Set (F.Fld a)) (Θ : F.Fld a → ℝ) : Prop where
  B : sm_Base F
  A : smb_At F a t k
  hD : (F.DD a).PosSemidef
  H : smb_New F a t
  c1 : 1 ≤ c
  C1 : 1 ≤ C
  β1 : 1 ≤ β
  hb : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ c / (smb_s F a : ℝ) ^ 2
  hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ β ^ 2
  J0 : ∀ x y, 0 ≤ J x y
  J1 : ∀ x, ∑ y, J x y ≤ 2
  uu : ∀ x, |u x x| ≤ C / (smb_s F a : ℝ) ^ 2
  cc : |F.C1 a 0 0| ≤ C / (smb_s F a : ℝ) ^ 2
  hT : MeasurableSet T
  cΘ : Continuous Θ
  Θ0 : ∀ χ, 0 ≤ Θ χ
  Θ1 : ∀ χ, Θ χ ≤ 1
  ΘT : ∀ χ ∉ T, Θ χ = 1

variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {c C β : ℝ} {J u : F.Site a → F.Site a → ℝ} {T : Set (F.Fld a)} {Θ : F.Fld a → ℝ}

/-- The size of a letter. -/
noncomputable def smb_α (F : sm_Fam) (a c : ℝ) : ℝ := 2 * √c / smb_s F a
/-- `K(δ_z, X)`. -/
noncomputable def smb_κ (F : sm_Fam) (a t : ℝ) (z : F.Site a) : ℝ := F.GGk a t (smb_dl z) (smb_hX F a)
noncomputable def smb_Kt (F : sm_Fam) (a t : ℝ) (J : F.Site a → F.Site a → ℝ) (x y : F.Site a) : ℝ := smb_κ F a t x + ∑ z, J x z * smb_κ F a t z + smb_κ F a t y
/-- The bound of all pairings. -/
noncomputable def smb_Bd (F : sm_Fam) (a t c β : ℝ) (J : F.Site a → F.Site a → ℝ) (T : Set (F.Fld a)) (D : ℕ) (x y : F.Site a) : ℝ := smb_c9 D * ((smb_α F a c * β)⁻¹ * smb_Kt F a t J x y + √((F.law a t).real T))
/-- The normalised letters. -/
noncomputable def smb_el (F : sm_Fam) (a c : ℝ) (J : F.Site a → F.Site a → ℝ) (x y : F.Site a) (i : Fin 3) (z : F.Site a) : ℝ := (smb_α F a c)⁻¹ * (![smb_dl x, J x, smb_dl y] i) z
noncomputable def smb_Lt (F : sm_Fam) (a c : ℝ) (J : F.Site a → F.Site a → ℝ) (x y : F.Site a) (i : Fin 3) (χ : F.Fld a) : ℝ := ∑ z, smb_el F a c J x y i z * χ z
noncomputable def smb_Xh (F : sm_Fam) (a β : ℝ) (χ : F.Fld a) : ℝ := ∑ z, β⁻¹ * smb_hX F a z * χ z
/-- Integrable against `X̂^D Θ`, with a bound. -/
def smb_bd (F : sm_Fam) (a t β : ℝ) (Θ : F.Fld a → ℝ) (D : ℕ) (f : F.Fld a → ℝ) (b : ℝ) : Prop :=
  Integrable (fun χ => f χ * smb_Xh F a β χ ^ D * Θ χ) (F.law a t) ∧ |∫ χ, f χ * smb_Xh F a β χ ^ D * Θ χ ∂F.law a t| ≤ b
lemma smb_bd.add {D : ℕ} {f g : F.Fld a → ℝ} {b b' : ℝ} (h : smb_bd F a t β Θ D f b) (h' : smb_bd F a t β Θ D g b') : smb_bd F a t β Θ D (fun χ => f χ + g χ) (b + b') := by
  have e : ∀ χ, (f χ + g χ) * smb_Xh F a β χ ^ D * Θ χ = f χ * smb_Xh F a β χ ^ D * Θ χ + g χ * smb_Xh F a β χ ^ D * Θ χ := fun χ => by ring
  unfold smb_bd; simp only [e]
  exact ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1]; exact (abs_add_le _ _).trans (add_le_add h.2 h'.2)⟩
lemma smb_bd.smul {D : ℕ} {f : F.Fld a → ℝ} {b r e : ℝ} (h : smb_bd F a t β Θ D f b) (hr : |r| ≤ e) : smb_bd F a t β Θ D (fun χ => r * f χ) (e * b) := by
  have e1 : ∀ χ, r * f χ * smb_Xh F a β χ ^ D * Θ χ = r * (f χ * smb_Xh F a β χ ^ D * Θ χ) := fun χ => by ring
  unfold smb_bd; simp only [e1]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, abs_mul]; exact mul_le_mul hr h.2 (abs_nonneg _) ((abs_nonneg _).trans hr)⟩

namespace smb_Cx
variable (W : smb_Cx F a t k c C β J u T Θ)
include W
lemma s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast W.A.K.s1
lemma r0 : 0 ≤ F.ra a := by linarith [W.A.O.r1]
lemma α0 : 0 < smb_α F a c := by
  have := W.s0; have := W.c1; unfold smb_α; positivity
lemma α2 : smb_α F a c ^ 2 = 4 * c / (smb_s F a : ℝ) ^ 2 := by
  have := W.c1; unfold smb_α; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
lemma κ0 (z : F.Site a) : 0 ≤ smb_κ F a t z := smb_GGk_nn W.B W.r0 _ _
lemma Kt0 (x y : F.Site a) : 0 ≤ smb_Kt F a t J x y := add_nonneg (add_nonneg (W.κ0 x) (sum_nonneg fun z _ => mul_nonneg (W.J0 x z) (W.κ0 z))) (W.κ0 y)
lemma Bd0 (D : ℕ) (x y : F.Site a) : 0 ≤ smb_Bd F a t c β J T D x y := by
  have := W.α0; have := W.β1; have := W.Kt0 x y; have := smb_c9_1 D
  unfold smb_Bd; positivity

lemma el1 (x y : F.Site a) (i : Fin 3) : F.GGk a t (smb_el F a c J x y i) (smb_el F a c J x y i) ≤ 1 := by
  have α0 := W.α0; have s0 := W.s0; have c1 := W.c1
  have h : F.GGk a t (![smb_dl x, J x, smb_dl y] i) (![smb_dl x, J x, smb_dl y] i) ≤ smb_α F a c ^ 2 := by
    have h1 : ∀ z : F.Site a, F.GGk a t (smb_dl z) (smb_dl z) ≤ smb_α F a c ^ 2 := fun z => (W.hb z).trans (by rw [W.α2]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
    fin_cases i
    · exact h1 x
    · refine (smb_GGk_av W.B W.r0 W.hD W.hb (J x)).trans ?_
      have : ∑ y, |J x y| = ∑ y, J x y := sum_congr rfl fun y _ => abs_of_nonneg (W.J0 x y)
      rw [this, W.α2]
      have j0 : 0 ≤ ∑ y, J x y := sum_nonneg fun y _ => W.J0 x y
      calc _ ≤ 2 ^ 2 * (c / (smb_s F a : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ j0 (W.J1 x) 2) (by positivity)
        _ = _ := by ring
    · exact h1 y
  have e : F.GGk a t (smb_el F a c J x y i) (smb_el F a c J x y i) = (smb_α F a c)⁻¹ ^ 2 * F.GGk a t (![smb_dl x, J x, smb_dl y] i) (![smb_dl x, J x, smb_dl y] i) := by
    unfold smb_el
    rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (inv_pos.2 α0)]; ring
  rw [e]
  calc _ ≤ (smb_α F a c)⁻¹ ^ 2 * smb_α F a c ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

lemma X1 : F.GGk a t (fun z => β⁻¹ * smb_hX F a z) (fun z => β⁻¹ * smb_hX F a z) ≤ 1 := by
  have β0 : 0 < β := by linarith [W.β1]
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (inv_pos.2 β0)]
  calc _ = β⁻¹ ^ 2 * F.GGk a t (smb_hX F a) (smb_hX F a) := by ring
    _ ≤ β⁻¹ ^ 2 * β ^ 2 := mul_le_mul_of_nonneg_left W.hX (by positivity)
    _ = 1 := by field_simp

lemma elX (x y : F.Site a) (i : Fin 3) : F.GGk a t (smb_el F a c J x y i) (fun z => β⁻¹ * smb_hX F a z) ≤ (smb_α F a c * β)⁻¹ * smb_Kt F a t J x y := by
  have α0 := W.α0; have β0 : 0 < β := by linarith [W.β1]
  have κx := W.κ0 x; have κy := W.κ0 y
  have κJ : 0 ≤ ∑ z, J x z * smb_κ F a t z := sum_nonneg fun z _ => mul_nonneg (W.J0 x z) (W.κ0 z)
  have h : F.GGk a t (![smb_dl x, J x, smb_dl y] i) (smb_hX F a) ≤ smb_Kt F a t J x y := by
    unfold smb_Kt
    fin_cases i
    · change smb_κ F a t x ≤ _; linarith
    · have := smb_GGk_sup (t := t) W.B W.r0 (J x) smb_dl (smb_hX F a)
      rw [smb_dl_sup] at this
      refine this.trans ?_
      have e : ∑ z, |J x z| * F.GGk a t (smb_dl z) (smb_hX F a) = ∑ z, J x z * smb_κ F a t z := sum_congr rfl fun z _ => by rw [abs_of_nonneg (W.J0 x z)]; rfl
      rw [e]; linarith
    · change smb_κ F a t y ≤ _; linarith
  unfold smb_el
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (inv_pos.2 α0), abs_of_pos (inv_pos.2 β0), smb_GGk_symm W.hD]
  calc _ = (smb_α F a c * β)⁻¹ * F.GGk a t (![smb_dl x, J x, smb_dl y] i) (smb_hX F a) := by rw [mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- All monomials of odd degree at most 5. -/
lemma mon {D : ℕ} (oD : Odd D) (x y : F.Site a) {n : ℕ} (hn : n < 6) (on : Odd n) (σ : Fin n → Fin 3) : smb_bd F a t β Θ D (fun χ => ∏ i, smb_Lt F a c J x y (σ i) χ) (smb_Bd F a t c β J T D x y) := by
  have α0 := W.α0; have β0 : 0 < β := by linarith [W.β1]
  have K0 := W.Kt0 x y
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, smb_Lt F a c J x y (σ i) χ) * smb_Xh F a β χ ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  refine ⟨?_, ?_⟩
  · refine (pf.int W.A).mono (pf.1.mul W.cΘ).aestronglyMeasurable (ae_of_all _ fun χ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_nonneg (W.Θ0 χ)]; exact W.Θ1 χ)
  · exact smb_pr W.B W.A W.hD W.H hn on oD (h := fun i => smb_el F a c J x y (σ i)) (hX := fun z => β⁻¹ * smb_hX F a z) (fun i => W.el1 x y _) W.X1 (by positivity) (fun i => W.elX x y _) W.hT W.cΘ W.Θ0 W.Θ1 W.ΘT
lemma m1 {D : ℕ} (oD : Odd D) (x y : F.Site a) (i : Fin 3) : smb_bd F a t β Θ D (fun χ => smb_Lt F a c J x y i χ) (smb_Bd F a t c β J T D x y) := by
  have := W.mon oD x y (n := 1) (by norm_num) (by decide) ![i]
  simpa using this
lemma m3 {D : ℕ} (oD : Odd D) (x y : F.Site a) (i j l : Fin 3) : smb_bd F a t β Θ D (fun χ => smb_Lt F a c J x y i χ * smb_Lt F a c J x y j χ * smb_Lt F a c J x y l χ) (smb_Bd F a t c β J T D x y) := by
  have := W.mon oD x y (n := 3) (by norm_num) (by decide) ![i, j, l]
  simpa [Fin.prod_univ_three] using this
lemma m5 {D : ℕ} (oD : Odd D) (x y : F.Site a) (i j l : Fin 3) : smb_bd F a t β Θ D (fun χ => smb_Lt F a c J x y i χ * smb_Lt F a c J x y j χ * smb_Lt F a c J x y l χ * smb_Lt F a c J x y l χ * smb_Lt F a c J x y l χ) (smb_Bd F a t c β J T D x y) := by
  have := W.mon oD x y (n := 5) (by norm_num) (by decide) ![i, j, l, l, l]
  simpa [Fin.prod_univ_five] using this

lemma Lx (x y : F.Site a) (χ : F.Fld a) : χ x = smb_α F a c * smb_Lt F a c J x y 0 χ ∧ ∑ z, J x z * χ z = smb_α F a c * smb_Lt F a c J x y 1 χ ∧ χ y = smb_α F a c * smb_Lt F a c J x y 2 χ := by
  have α0 := W.α0
  have key : ∀ h : F.Site a → ℝ, ∑ z, h z * χ z = smb_α F a c * ∑ z, (smb_α F a c)⁻¹ * h z * χ z := fun h => by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by field_simp
  refine ⟨?_, key _, ?_⟩
  · rw [← smb_dl_ap x χ]; exact key _
  · rw [← smb_dl_ap y χ]; exact key _
lemma XX (χ : F.Fld a) : F.lin a (F.O3 a) χ = β * smb_Xh F a β χ := by
  have β0 : 0 < β := by linarith [W.β1]
  rw [smb_hX_lin]; unfold smb_Xh; rw [mul_sum]; exact sum_congr rfl fun z _ => by field_simp

/-- From the normalised letters to the letters. -/
lemma back {D : ℕ} {f g : F.Fld a → ℝ} {b r : ℝ} (r0 : 0 ≤ r) (h : smb_bd F a t β Θ D f b) (e : ∀ χ, g χ = r * f χ) :
    Integrable (fun χ => g χ * (F.lin a (F.O3 a) χ ^ D * Θ χ)) (F.law a t) ∧ |∫ χ, g χ * (F.lin a (F.O3 a) χ ^ D * Θ χ) ∂F.law a t| ≤ β ^ D * (r * b) := by
  have β0 : 0 < β := by linarith [W.β1]
  have e1 : ∀ χ, g χ * (F.lin a (F.O3 a) χ ^ D * Θ χ) = β ^ D * r * (f χ * smb_Xh F a β χ ^ D * Θ χ) := fun χ => by rw [e, W.XX, mul_pow]; ring
  simp only [e1]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ D * r), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 r0) (by positivity)

lemma hat {z : ℝ} (h : |z| ≤ C / (smb_s F a : ℝ) ^ 2) : |z / smb_α F a c ^ 2| ≤ C := by
  have α0 := W.α0; have s0 := W.s0; have c1 := W.c1; have C1 := W.C1
  rw [abs_div, abs_of_pos (by positivity : 0 < smb_α F a c ^ 2), div_le_iff₀ (by positivity), W.α2]
  refine h.trans ?_
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem P1 {D : ℕ} (oD : Odd D) (x : F.Site a) (p q : ℝ) :
    |∫ χ, (p * χ x + q * ∑ z, J x z * χ z) * (F.lin a (F.O3 a) χ ^ D * Θ χ) ∂F.law a t| ≤ β ^ D * (smb_α F a c * ((|p| + |q|) * smb_Bd F a t c β J T D x x)) := by
  have h := ((W.m1 oD x x 0).smul (le_refl |p|)).add ((W.m1 oD x x 1).smul (le_refl |q|))
  have := (W.back W.α0.le h (g := fun χ => p * χ x + q * ∑ z, J x z * χ z) fun χ => by
    obtain ⟨e1, e2, _⟩ := W.Lx x x χ
    rw [e2]
    generalize smb_Lt F a c J x x 0 χ = p at *
    generalize smb_Lt F a c J x x 1 χ = q at *
    rw [e1]; ring).2
  rwa [← add_mul] at this

theorem P3 {D : ℕ} (oD : Odd D) (x y : F.Site a) :
    Integrable (fun χ => smb_qq (J x) x (u x x) χ * χ y * (F.lin a (F.O3 a) χ ^ D * Θ χ)) (F.law a t) ∧
    |∫ χ, smb_qq (J x) x (u x x) χ * χ y * (F.lin a (F.O3 a) χ ^ D * Θ χ) ∂F.law a t| ≤ β ^ D * (smb_α F a c ^ 3 * (4 * C * smb_Bd F a t c β J T D x y)) := by
  have α0 := W.α0
  have b0 := W.Bd0 D x y
  have C1 := W.C1
  have hu : |-(u x x / smb_α F a c ^ 2)| ≤ C := by rw [abs_neg]; exact W.hat (W.uu x)
  have h := (((W.m3 oD x y 0 0 2).add (W.m3 oD x y 0 1 2)).add (W.m3 oD x y 1 1 2)).add ((W.m1 oD x y 2).smul hu)
  obtain ⟨h1, h2⟩ := W.back (by positivity : 0 ≤ smb_α F a c ^ 3) h (g := fun χ => smb_qq (J x) x (u x x) χ * χ y) fun χ => by
    obtain ⟨e1, e2, e3⟩ := W.Lx x y χ
    unfold smb_qq
    rw [e2]
    generalize smb_Lt F a c J x y 0 χ = p at *
    generalize smb_Lt F a c J x y 1 χ = q at *
    generalize smb_Lt F a c J x y 2 χ = r at *
    rw [e1, e3]; field_simp; ring
  refine ⟨h1, h2.trans ?_⟩
  have β0 : 0 < β := by linarith [W.β1]
  gcongr
  nlinarith

theorem P5 {D : ℕ} (oD : Odd D) (x y : F.Site a) :
    Integrable (fun χ => smb_qq (J x) x (u x x) χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * (F.lin a (F.O3 a) χ ^ D * Θ χ)) (F.law a t) ∧
    |∫ χ, smb_qq (J x) x (u x x) χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * (F.lin a (F.O3 a) χ ^ D * Θ χ) ∂F.law a t| ≤ β ^ D * (smb_α F a c ^ 5 * (16 * C ^ 2 * smb_Bd F a t c β J T D x y)) := by
  have α0 := W.α0
  have b0 := W.Bd0 D x y
  have C1 := W.C1
  have hu : |-(u x x / smb_α F a c ^ 2)| ≤ C := by rw [abs_neg]; exact W.hat (W.uu x)
  have hc : |-3 * (F.C1 a 0 0 / smb_α F a c ^ 2)| ≤ 3 * C := by rw [abs_mul]; norm_num; exact W.hat W.cc
  have hg := (((W.m3 oD x y 0 0 2).add (W.m3 oD x y 0 1 2)).add (W.m3 oD x y 1 1 2)).add ((W.m1 oD x y 2).smul hu)
  have h5 := (((W.m5 oD x y 0 0 2).add (W.m5 oD x y 0 1 2)).add (W.m5 oD x y 1 1 2)).add ((W.m3 oD x y 2 2 2).smul hu)
  have h := h5.add (hg.smul hc)
  obtain ⟨h1, h2⟩ := W.back (by positivity : 0 ≤ smb_α F a c ^ 5) h (g := fun χ => smb_qq (J x) x (u x x) χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y)) fun χ => by
    obtain ⟨e1, e2, e3⟩ := W.Lx x y χ
    unfold smb_qq
    rw [e2]
    generalize smb_Lt F a c J x y 0 χ = p at *
    generalize smb_Lt F a c J x y 1 χ = q at *
    generalize smb_Lt F a c J x y 2 χ = r at *
    rw [e1, e3]; field_simp; ring
  refine ⟨h1, h2.trans ?_⟩
  have β0 : 0 < β := by linarith [W.β1]
  gcongr
  nlinarith [mul_nonneg b0 (by linarith : 0 ≤ C - 1), mul_nonneg b0 (mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ C - 1))]
end smb_Cx
end Rg
