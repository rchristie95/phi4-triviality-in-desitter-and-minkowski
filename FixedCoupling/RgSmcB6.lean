import FixedCoupling.RgSmcB5
/-!
# Prop. S, part B6: the cubic term at one place: `|⟨M³ψ⟩|` for `M = ψ_y + δ`, two factors `ψ` in `L²`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

noncomputable def smc_Dn (n : ℕ) : ℝ := √3 * √((4 * n + 3)‼ : ℝ)

/-- Truncation of `M²` at `λV`. -/
lemma smc_trunc (B : sm_Base F) (A : smb_At F a t k) {p q m : F.Site a → ℝ} {V G l : ℝ} (V0 : 0 < V) (l0 : 0 < l) (hV : F.GGk a t m m ≤ V) (hp : F.GGk a t p p ≤ G) (hq : F.GGk a t q q ≤ G) (n : ℕ) :
    ∫ χ, |(∑ x, p x * χ x) * ∑ x, q x * χ x| * (∑ x, m x * χ x) ^ 2 ∂F.law a t ≤ l * V * (smb_N F a t p * smb_N F a t q) + (l ^ n)⁻¹ * V * smc_Dn n * G := by
  have := A.pr
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 : 0 ≤ G := (smb_GGk_nn B r0 p p).trans hp
  set P : F.Fld a → ℝ := fun χ => (∑ x, p x * χ x) * ∑ x, q x * χ x with hP
  set M : F.Fld a → ℝ := fun χ => ∑ x, m x * χ x with hM
  have pP : smc_Po P := (smc_Po.lin p).mul (smc_Po.lin q)
  have pM : smc_Po M := smc_Po.lin m
  have pt : ∀ χ, |P χ| * M χ ^ 2 ≤ l * V * |P χ| + ((l * V) ^ n)⁻¹ * |P χ * M χ ^ (2 * n + 2)| := fun χ => by
    have h0 := abs_nonneg (P χ)
    have e : |P χ * M χ ^ (2 * n + 2)| = |P χ| * (M χ ^ 2) ^ (n + 1) := by rw [abs_mul]; congr 1; rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring, abs_of_nonneg]; exact Even.pow_nonneg ⟨n + 1, by ring⟩ _
    rw [e]
    have lV : 0 < l * V := by positivity
    have s := sq_nonneg (M χ)
    rcases le_total (M χ ^ 2) (l * V) with h | h
    · have : 0 ≤ ((l * V) ^ n)⁻¹ * (|P χ| * (M χ ^ 2) ^ (n + 1)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h h0]
    · have h2 : (l * V) ^ n ≤ (M χ ^ 2) ^ n := pow_le_pow_left₀ lV.le h n
      have h3 : M χ ^ 2 ≤ ((l * V) ^ n)⁻¹ * (M χ ^ 2) ^ (n + 1) := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity), pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right h2 s
      have : 0 ≤ l * V * |P χ| := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 h0]
  have i1 : Integrable (fun χ => |P χ|) (F.law a t) := pP.abs.int A
  have i2 : Integrable (fun χ => |P χ * M χ ^ (2 * n + 2)|) (F.law a t) := (pP.mul (pM.pow _)).abs.int A
  have i0 : Integrable (fun χ => |P χ| * M χ ^ 2) (F.law a t) := (pP.abs.mul (pM.pow 2)).int A
  have h1 : ∫ χ, |P χ| * M χ ^ 2 ∂F.law a t ≤ l * V * ∫ χ, |P χ| ∂F.law a t + ((l * V) ^ n)⁻¹ * ∫ χ, |P χ * M χ ^ (2 * n + 2)| ∂F.law a t := by
    refine (integral_mono i0 ((i1.const_mul _).add (i2.const_mul _)) pt).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (A.cs p q) (by positivity)) ?_)
  have cs := smb_cs (μ := F.law a t) pP.1.aestronglyMeasurable (pM.pow (2 * n + 2)).1.aestronglyMeasurable ((pP.pow 2).int A) (((pM.pow (2 * n + 2)).pow 2).int A)
  have m1 : ∫ χ, P χ ^ 2 ∂F.law a t ≤ 3 * G ^ 2 := by
    have a1 := A.nm p 2
    have a2 := A.nm q 2
    norm_num [Nat.doubleFactorial] at a1 a2
    have b1 : F.GGk a t p p ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (smb_GGk_nn B r0 p p) hp 2
    have b2 : F.GGk a t q q ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (smb_GGk_nn B r0 q q) hq 2
    have j1 := ((smc_Po.lin p).pow 4).int A
    have j2 := ((smc_Po.lin q).pow 4).int A
    have : ∫ χ, P χ ^ 2 ∂F.law a t ≤ ∫ χ, ((1 / 2) * (∑ x, p x * χ x) ^ 4 + (1 / 2) * (∑ x, q x * χ x) ^ 4) ∂F.law a t :=
      integral_mono ((pP.pow 2).int A) ((j1.const_mul _).add (j2.const_mul _)) fun χ => by
        simp only [hP]
        nlinarith [sq_nonneg ((∑ x, p x * χ x) ^ 2 - (∑ x, q x * χ x) ^ 2)]
    rw [integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul] at this
    linarith
  have m2 : ∫ χ, (M χ ^ (2 * n + 2)) ^ 2 ∂F.law a t ≤ ((4 * n + 3)‼ : ℝ) * (V ^ (n + 1)) ^ 2 := by
    have a1 := A.nm m (2 * n + 2)
    have e : 2 * (2 * n + 2) - 1 = 4 * n + 3 := by omega
    rw [e] at a1
    have e2 : ∀ χ, (M χ ^ (2 * n + 2)) ^ 2 = M χ ^ (2 * (2 * n + 2)) := fun χ => by rw [← pow_mul]; congr 1; ring
    simp only [e2]
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
    exact pow_le_pow_left₀ (smb_GGk_nn B r0 m m) hV _
  have s1 : √(∫ χ, P χ ^ 2 ∂F.law a t) ≤ √3 * G := by
    rw [← Real.sqrt_sq G0, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt m1
  have s2 : √(∫ χ, (M χ ^ (2 * n + 2)) ^ 2 ∂F.law a t) ≤ √((4 * n + 3)‼ : ℝ) * V ^ (n + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ V ^ (n + 1)), ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt m2
  calc _ ≤ ((l * V) ^ n)⁻¹ * (√3 * G * (√((4 * n + 3)‼ : ℝ) * V ^ (n + 1))) := mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity))) (by positivity)
    _ = _ := by unfold smc_Dn; rw [mul_pow, pow_succ]; field_simp

/-- **The cubic term.** -/
theorem smc_cub (B : sm_Base F) (A : smb_At F a t k) {β w δ : F.Site a → ℝ} {V Vd G l : ℝ} (V0 : 0 < V) (l0 : 0 < l) (hm : F.GGk a t (fun x => w x + δ x) (fun x => w x + δ x) ≤ V) (hd : F.GGk a t δ δ ≤ V)
    (hd' : F.GGk a t δ δ ≤ Vd) (hβ : F.GGk a t β β ≤ G) (hw : F.GGk a t w w ≤ G) (n : ℕ) :
    |∫ χ, (∑ x, (w x + δ x) * χ x) ^ 3 * ∑ x, β x * χ x ∂F.law a t| ≤ 4 * √(Vd ^ 3) * smb_N F a t β + 3 * (l * V * (smb_N F a t w * smb_N F a t β) + (l ^ n)⁻¹ * V * smc_Dn n * G) := by
  have := A.pr
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  set X : F.Fld a → ℝ := fun χ => ∑ x, β x * χ x with hX
  set W : F.Fld a → ℝ := fun χ => ∑ x, w x * χ x with hW
  set Y : F.Fld a → ℝ := fun χ => ∑ x, δ x * χ x with hY
  set M : F.Fld a → ℝ := fun χ => ∑ x, (w x + δ x) * χ x with hM
  have eM : ∀ χ, M χ = W χ + Y χ := fun χ => by simp only [hM, hW, hY, add_mul, sum_add_distrib]
  have pX : smc_Po X := smc_Po.lin β
  have pW : smc_Po W := smc_Po.lin w
  have pY : smc_Po Y := smc_Po.lin δ
  have pM : smc_Po M := smc_Po.lin _
  have t1 := smc_trunc B A V0 l0 hm hw hβ n
  have t2 := smc_trunc B A V0 l0 hd hw hβ n
  have i1 : Integrable (fun χ => |Y χ ^ 3 * X χ|) (F.law a t) := ((pY.pow 3).mul pX).abs.int A
  have i2 : Integrable (fun χ => |W χ * X χ| * M χ ^ 2) (F.law a t) := ((pW.mul pX).abs.mul (pM.pow 2)).int A
  have i3 : Integrable (fun χ => |W χ * X χ| * Y χ ^ 2) (F.law a t) := ((pW.mul pX).abs.mul (pY.pow 2)).int A
  have pt : ∀ χ, |M χ ^ 3 * X χ| ≤ |Y χ ^ 3 * X χ| + (3 / 2) * (|W χ * X χ| * M χ ^ 2 + |W χ * X χ| * Y χ ^ 2) := fun χ => by
    have e : M χ ^ 3 * X χ = Y χ ^ 3 * X χ + W χ * X χ * (M χ ^ 2 + M χ * Y χ + Y χ ^ 2) := by rw [eM]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul (W χ * X χ)]
    have : |M χ ^ 2 + M χ * Y χ + Y χ ^ 2| ≤ 3 / 2 * (M χ ^ 2 + Y χ ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (M χ + Y χ), sq_nonneg (M χ - Y χ), sq_nonneg (M χ), sq_nonneg (Y χ)]
    calc _ ≤ |W χ * X χ| * (3 / 2 * (M χ ^ 2 + Y χ ^ 2)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have h := smb_absint (i1.add ((i2.add i3).const_mul (3 / 2))) pt
  have e : ∫ χ, ((fun χ => |Y χ ^ 3 * X χ|) + fun χ => 3 / 2 * ((fun χ => |W χ * X χ| * M χ ^ 2) + fun χ => |W χ * X χ| * Y χ ^ 2) χ) χ ∂F.law a t =
      ∫ χ, |Y χ ^ 3 * X χ| ∂F.law a t + 3 / 2 * (∫ χ, |W χ * X χ| * M χ ^ 2 ∂F.law a t + ∫ χ, |W χ * X χ| * Y χ ^ 2 ∂F.law a t) := by
    rw [integral_add' i1 ((i2.add i3).const_mul (3 / 2)), integral_const_mul, integral_add' i2 i3]
  have h := h.trans (le_of_eq e)
  have c := smb_cs (μ := F.law a t) (pY.pow 3).1.aestronglyMeasurable pX.1.aestronglyMeasurable (((pY.pow 3).pow 2).int A) ((pX.pow 2).int A)
  have c1 : √(∫ χ, (Y χ ^ 3) ^ 2 ∂F.law a t) ≤ 4 * √(Vd ^ 3) := by
    have a1 := A.nm δ 3
    norm_num [Nat.doubleFactorial] at a1
    have e2 : ∀ χ, (Y χ ^ 3) ^ 2 = Y χ ^ 6 := fun χ => by ring
    simp only [e2]
    have g0 := smb_GGk_nn (t := t) B r0 δ δ
    have b1 : F.GGk a t δ δ ^ 3 ≤ Vd ^ 3 := pow_le_pow_left₀ g0 hd' 3
    have g1 : 0 ≤ Vd ^ 3 := pow_nonneg (g0.trans hd') 3
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt g1]
    exact a1.trans (by linarith)
  have c2 : √(∫ χ, X χ ^ 2 ∂F.law a t) = smb_N F a t β := rfl
  rw [c2] at c
  have c3 := c.trans (mul_le_mul_of_nonneg_right c1 (smb_N_nn β))
  change |∫ χ, M χ ^ 3 * X χ ∂F.law a t| ≤ _
  linarith
end Rg
