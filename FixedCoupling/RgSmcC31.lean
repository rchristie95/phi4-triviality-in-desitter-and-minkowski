import FixedCoupling.RgSmcC30
/-!
# Prop. A, part C31: the moment equations of the average of the coarse field
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg

/-- The constant in the bound of `ϖ`. -/
noncomputable def smc_cc (F : sm_Fam) (C : ℝ) : ℝ := C * (18 * F.L ^ 2 + 24 * F.Ct)
/-- `E X^(2j)`. -/
noncomputable def smc_EX (F : sm_Fam) (a t : ℝ) (n : ℕ) : ℝ := ∫ χ, smc_X F a χ ^ n ∂F.law a t

set_option maxHeartbeats 1000000 in
theorem smc_coarse (F : sm_Fam) (K0 M C CΘ Cs Cd cψ Cx : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ → 0 ≤ smc_cc F C →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
    ∀ {J u : F.Site a → F.Site a → ℝ}, smb_St F a t k (c' + 9) Cs M (sm_Rb a / a) J u Θ (fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x)) zb → (∀ x z, J x z ≠ 0 → F.dst a x z ≤ 1) → smc_Ψ F a t cψ J →
    |F.I a fun x => smc_U F a g x / (a * Cd) * (F.G a * ∫ χ, sm_q3 J x χ * F.lin a (F.O3 a) χ ^ (2 * m + 1) ∂F.law a t)| ≤ Cx * bx_LL a ^ (-2 * sh_e) * (1 + F.S a t) ^ m →
      |(2 * (1 - F.tau a t) + smc_cϖ F a (smc_cc F C) ϖ g J) * smc_EX F a t (2 * m + 2) + F.G a / bx_vv ^ 2 * smc_EX F a t (2 * m + 4) - (2 * m + 1) * bx_vv * smc_EX F a t (2 * m)| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨C1, C10, h1⟩ := smc_main F K0 M C CΘ Cd k c' m
  obtain ⟨C2, C20, h2⟩ := smc_lin F K0 M C Cd k c' m
  obtain ⟨C3, C30, h3⟩ := smc_row F K0 M C CΘ Cs (smc_cc F C) Cd cψ k c' m
  obtain ⟨C4, C40, h4⟩ := smc_cubic F K0 Cd cψ Cx k m
  obtain ⟨C5, C50, h5⟩ := smc_hU F K0 Cd
  have cM0 : 0 ≤ smc_cM (2 * m) := by linarith [smc_cM1 (2 * m)]
  refine ⟨C1 + C2 + C3 + C4 + (2 * m + 1) * C5 * smc_cM (2 * m) * |K0| ^ m, by positivity, ?_⟩
  intro a t Pl QW Q3 EY ωQ Ker ϖ zb Θ X cc0 g R g3 J u W hJ P hq
  have Y := X.Y
  have y1 := Y.y1; have K1 := Y.K1; have S0 := Y.S0
  rw [abs_of_nonneg (by linarith : 0 ≤ K0)]
  have e1 := h1 X R g3
  have e2 := h2 X R g3
  have e3 := h3 X cc0 R W P
  have e4 := h4 Y W.G0.le R W.H hJ P hq
  have e5 := h5 Y R
  change |_ - 2 * (1 - F.tau a t) * smc_EX F a t (2 * m + 2) - ∫ χ, (∑ x, smc_ϖ2 F a (smc_cc F C) ϖ x * smc_U F a g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ _ at e2
  change |_ - _ * smc_EX F a t (2 * m + 2)| ≤ _ at e3
  change |_ - _ * smc_EX F a t (2 * m + 4)| ≤ _ at e4
  change |_ - _ * smc_EX F a t (2 * m)| ≤ _ at e1
  have pX := (smc_X_Po (F := F) (a := a)).pow (2 * m + 1)
  have pcu : smc_Po (smc_cu F a g) := by
    have h : ∀ x, smc_Po fun χ : F.Fld a => χ x ^ 3 * smc_U F a g x + χ x * (-(3 * F.C1 a 0 0 * smc_U F a g x)) := fun x => (((smc_Po.coord x).pow 3).mul (smc_Po.const _)).add ((smc_Po.coord x).mul (smc_Po.const _))
    have hs : ∀ s : Finset (F.Site a), smc_Po fun χ : F.Fld a => ∑ x ∈ s, (χ x ^ 3 * smc_U F a g x + χ x * (-(3 * F.C1 a 0 0 * smc_U F a g x))) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (smc_Po.const (0 : ℝ) : smc_Po fun _ : F.Fld a => (0 : ℝ))
      | insert x s hx ih => simp only [sum_insert hx]; exact (h x).add ih
    have := (smc_Po.const (F.G a)).mul (hs univ)
    refine (congrArg smc_Po (funext fun χ => ?_)).mp this
    unfold smc_cu; congr 1; exact sum_congr rfl fun x _ => by ring
  have i1 := ((smc_Po.lin (smc_lc F a t ϖ zb g)).mul pX).int Y.A
  have i2 := (pcu.mul pX).int Y.A
  have sp : ∫ χ, ((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t = ∫ χ, (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t + ∫ χ, smc_cu F a g χ * smc_X F a χ ^ (2 * m + 1) ∂F.law a t := by
    rw [← integral_add i1 i2]; exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
  rw [sp] at e1
  set s := (1 + F.S a t) ^ m with hs
  have s0 : 0 ≤ s := by positivity
  have yi : 0 ≤ (smb_y a)⁻¹ := by have : 0 < smb_y a := by linarith
                                  positivity
  have E0 : |smc_EX F a t (2 * m)| ≤ smc_cM (2 * m) * (K0 ^ m * s) := by
    rw [hs, ← Y.βp m]; exact abs_integral_le_integral_abs.trans (smc_XE1 Y.mm (2 * m))
  have e6 : |(2 * m + 1) * ((∑ y, smb_hX F a y * smc_U F a g y) - bx_vv) * smc_EX F a t (2 * m)| ≤ (2 * m + 1) * C5 * smc_cM (2 * m) * K0 ^ m * (smb_y a)⁻¹ * s := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 1)]
    calc _ ≤ (2 * m + 1) * (C5 * (smb_y a)⁻¹) * (smc_cM (2 * m) * (K0 ^ m * s)) := by gcongr
      _ = _ := by ring
  set I1 := ∫ χ, (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t
  set I2 := ∫ χ, smc_cu F a g χ * smc_X F a χ ^ (2 * m + 1) ∂F.law a t
  set I3 := ∫ χ, (∑ x, smc_ϖ2 F a (smc_cc F C) ϖ x * smc_U F a g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t
  rw [abs_le] at e1 e2 e3 e4 e6 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e6.1, e6.2]
end Rg
