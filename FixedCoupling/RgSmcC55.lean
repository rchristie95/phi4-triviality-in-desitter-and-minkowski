import FixedCoupling.RgSmcC52
import FixedCoupling.RgSmcC54
/-!
# The other modes, part C55: the equation of motion in continuum form : `smc_mas`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The hypotheses on the path. -/
def smc_HK (F : sm_Fam) (K : ℝ) : Prop := sm_D F K ∧ sm_Ty F K ∧ sm_51 F K ∧ sm_52 F K ∧ sm_53 F K ∧ sm_dec F K ∧ sm_L F K ∧ sm_Sψ F K ∧ sm_Av F K

/-- A small linear form against a power. -/
lemma smc_R1 (B : sm_Base F) (A : smb_At F a t k) {m β : F.Site a → ℝ} {v : ℝ} (v0 : 0 < v) (h : F.GGk a t m m ≤ v ^ 2) {n i : ℕ} (hn : n ≤ 2 * i + 1) :
    ∫ χ, |(∑ x, β x * χ x) ^ n * ∑ x, m x * χ x| ∂F.law a t ≤ v * ((1 + 2 * ((2 * (i + 1) - 1)‼ : ℝ)) * smc_E F a t i β) := by
  have := A.pr
  have pX := smc_Po.lin β
  have pM := smc_Po.lin m
  have p1 : smc_Po fun χ : F.Fld a => ((∑ x, m x * χ x) / v) ^ (2 * (i + 1)) := by
    have := (pM.cmul v⁻¹).pow (2 * (i + 1))
    simpa only [div_eq_inv_mul] using this
  have pR : smc_Po fun χ : F.Fld a => v * (1 + 2 * ((∑ x, m x * χ x) / v) ^ (2 * (i + 1)) + (∑ x, β x * χ x) ^ (2 * (i + 1))) :=
    (((smc_Po.const 1).add (p1.cmul 2)).add (pX.pow _)).cmul v
  refine (integral_mono (((pX.pow n).mul pM).abs.int A) (pR.int A) fun χ => ?_).trans ?_
  · dsimp only
    set x := ∑ x, β x * χ x
    set m' := ∑ x, m x * χ x
    have w0 := abs_nonneg (m' / v)
    have x0 := abs_nonneg x
    have e1 : |x ^ n * m'| = v * (|m' / v| * |x| ^ n) := by
      rw [abs_mul, abs_pow, abs_div, abs_of_pos v0]; field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ v0.le
    have ew : (m' / v) ^ (2 * (i + 1)) = |m' / v| ^ (2 * (i + 1)) := (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
    have ex : x ^ (2 * (i + 1)) = |x| ^ (2 * (i + 1)) := (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
    have h1 : |m' / v| ^ 1 ≤ 1 + (m' / v) ^ (2 * (i + 1)) := smc_pw _ (by omega)
    rw [pow_one] at h1
    have h2 := smc_yo w0 x0 i
    rw [← ew, ← ex] at h2
    have h3 : |x| ^ n ≤ 1 + |x| ^ (2 * i + 1) := by
      rcases le_total |x| 1 with h | h
      · have := pow_le_one₀ (n := n) x0 h; have := pow_nonneg x0 (2 * i + 1); linarith
      · have := pow_le_pow_right₀ h hn; linarith
    calc _ ≤ |m' / v| * (1 + |x| ^ (2 * i + 1)) := mul_le_mul_of_nonneg_left h3 w0
      _ = |m' / v| + |m' / v| * |x| ^ (2 * i + 1) := by ring
      _ ≤ _ := by linarith
  have i1 := p1.int A
  have i3 : Integrable (fun χ : F.Fld a => 1 + 2 * ((∑ x, m x * χ x) / v) ^ (2 * (i + 1))) (F.law a t) := (integrable_const _).add (i1.const_mul 2)
  rw [integral_const_mul, integral_add i3 ((pX.pow _).int A), integral_add (integrable_const _) (i1.const_mul 2), integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ v0.le
  have h2 : ∫ χ, ((∑ x, m x * χ x) / v) ^ (2 * (i + 1)) ∂F.law a t ≤ ((2 * (i + 1) - 1)‼ : ℝ) := by
    simp only [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine (smc_momV B A h (i + 1)).trans (le_of_eq ?_)
    rw [← pow_mul]
  have E1 := smc_E1 (F := F) (a := a) (t := t) i β
  have d0 : (0 : ℝ) ≤ ((2 * (i + 1) - 1)‼ : ℝ) := by positivity
  have e : ∫ χ, (∑ x, β x * χ x) ^ (2 * (i + 1)) ∂F.law a t = smc_E F a t i β - 1 := by unfold smc_E; ring
  rw [e]; simp only [integral_const, probReal_univ, one_smul]
  nlinarith

lemma smc_linE (f : F.Site a → ℝ) (χ : F.Fld a) : F.lin a f χ = ∑ z, a ^ 3 * f z * χ z := by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem smc_mas (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (H : smc_HK F K) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0)
    {Cf : ℝ} (Cf0 : 0 ≤ Cf) (i n : ℕ) (hn : n ≤ 2 * i + 1) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ f : F.Site a → ℝ, (∀ y, |f y| ≤ Cf * F.O3 a y) →
      |∫ χ, F.lin a f χ ^ n * F.lin a (smc_w3 F h0 a) χ ∂F.law a t - n * (F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y)))) * ∫ χ, F.lin a f χ ^ (n - 1) ∂F.law a t
        - (2 * F.tau a t - κ) * ∫ χ, F.lin a f χ ^ n * F.lin a (smc_w3 F G a) χ ∂F.law a t| ≤ ε * smc_E F a t i (fun z => a ^ 3 * f z) := by
  obtain ⟨HD, HT, _, h52, h53, _, HL, HS, _⟩ := H
  obtain ⟨Cκ, Cκ1, hdq⟩ := smc_dq B D hG e hh
  obtain ⟨⟨Cv, Cv0, hv⟩, hR⟩ := smc_Rem B D K0 h53 hG e hh
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨cR, hcR⟩ : ∃ z : ℝ, z = 1 + 2 * ((2 * (i + 1) - 1)‼ : ℝ) := ⟨_, rfl⟩
  have cR0 : 0 < cR := by rw [hcR]; positivity
  have v0 : 0 < ε / (3 * cR) := by positivity
  have n0 : (0 : ℝ) < n + 1 := by positivity
  filter_upwards [hdq, hv, hR ((ε / (3 * cR)) ^ 2) (by positivity), hA, smc_cen B D HLP K0 HD HT h52 HL HS Cκ1 Cf0 Cv0 i n hn (show 0 < ε / 3 by positivity), smc_Ig B hG.continuous Cf0 (show 0 < ε / (3 * (n + 1)) by positivity)]
    with a hdq hv hR hA hcen hIg t ht f hf
  have A := hA t ht.1
  have := A.pr
  have c1 := hcen t ht f _ _ hf (hv t ht.1) (hdq t ht.1)
  have c2 := smc_R1 B A (β := fun z => a ^ 3 * f z) v0 (hR t ht) hn
  have c3 := hIg f hf
  have x2 := smc_Xn A (fun z => a ^ 3 * f z) (n := n - 1) (i := i) (by omega)
  rw [← hcR] at c2
  simp only [← smc_linE] at c2 x2
  set E := smc_E F a t i (fun z => a ^ 3 * f z) with hE
  have pf : smc_Po (F.lin a f) := by have := smc_Po.lin fun z : F.Site a => a ^ 3 * f z; simpa only [← smc_linE] using this
  have pl : ∀ g : F.Site a → ℝ, smc_Po (F.lin a g) := fun g => by have := smc_Po.lin fun z : F.Site a => a ^ 3 * g z; simpa only [← smc_linE] using this
  have e1 : ∀ χ : F.Fld a, F.lin a f χ ^ n * F.lin a (smc_w3 F h0 a) χ = F.lin a f χ ^ n * F.lin a (smc_vG F G a t) χ + (2 * F.tau a t - κ) * (F.lin a f χ ^ n * F.lin a (smc_w3 F G a) χ) + F.lin a f χ ^ n * F.lin a (smc_RR F G h0 κ a t) χ := fun χ => by
    have : F.lin a (smc_w3 F h0 a) χ = F.lin a (smc_vG F G a t) χ + (2 * F.tau a t - κ) * F.lin a (smc_w3 F G a) χ + F.lin a (smc_RR F G h0 κ a t) χ := by
      unfold sm_Fam.lin
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by unfold smc_RR; ring
    rw [this]; ring
  have i1 := ((pf.pow n).mul (pl (smc_vG F G a t))).int A
  have i2 := (((pf.pow n).mul (pl (smc_w3 F G a))).cmul (2 * F.tau a t - κ)).int A
  have i3 := ((pf.pow n).mul (pl (smc_RR F G h0 κ a t))).int A
  have i12 : Integrable (fun χ => F.lin a f χ ^ n * F.lin a (smc_vG F G a t) χ + (2 * F.tau a t - κ) * (F.lin a f χ ^ n * F.lin a (smc_w3 F G a) χ)) (F.law a t) := i1.add i2
  simp only [e1]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  have d2 : |∫ χ, F.lin a f χ ^ n * F.lin a (smc_RR F G h0 κ a t) χ ∂F.law a t| ≤ ε / 3 * E := by
    refine abs_integral_le_integral_abs.trans (c2.trans (le_of_eq ?_)); field_simp
  set I1 := F.I a fun y => f y * smc_gG F G a y
  set I2 := F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y)))
  set M := ∫ χ, F.lin a f χ ^ (n - 1) ∂F.law a t
  have E1 : 1 ≤ E := smc_E1 _ _
  have d3 : |n * I1 * M - n * I2 * M| ≤ ε / 3 * E := by
    rw [show n * I1 * M - n * I2 * M = n * (I1 - I2) * M by ring, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    refine mul_le_mul ?_ (abs_integral_le_integral_abs.trans x2) (abs_nonneg _) (by positivity)
    calc _ ≤ (n : ℝ) * (ε / (3 * (n + 1))) := mul_le_mul_of_nonneg_left c3 (Nat.cast_nonneg n)
      _ = ε / 3 * (n / (n + 1)) := by field_simp
      _ ≤ ε / 3 * 1 := by gcongr; rw [div_le_one n0]; linarith
      _ = _ := mul_one _
  have e3 : ε * E = ε / 3 * E + ε / 3 * E + ε / 3 * E := by ring
  rw [e3]
  rw [abs_le] at c1 d2 d3 ⊢
  constructor <;> linarith [c1.1, c1.2, d2.1, d2.2, d3.1, d3.2]
end Rg
