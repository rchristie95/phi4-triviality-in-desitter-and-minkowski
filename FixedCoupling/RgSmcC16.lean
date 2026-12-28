import FixedCoupling.RgSmcC15
import FixedCoupling.RgSmcB13
/-!
# Prop. A, part C16: `L²` norms of the force: `y^554 β^D`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_L2sum (A : smb_At F a t k) {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → F.Fld a → ℝ} (hf : ∀ i, smc_Po (f i)) {B : ℝ} (hB : ∀ i, ∫ χ, f i χ ^ 2 ∂F.law a t ≤ B ^ 2) :
    ∫ χ, (∑ i, c i * f i χ) ^ 2 ∂F.law a t ≤ ((∑ i, |c i|) * B) ^ 2 := by
  set S := ∑ i, |c i| with hS
  have S0 : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  have pt : ∀ χ, (∑ i, c i * f i χ) ^ 2 ≤ S * ∑ i, |c i| * f i χ ^ 2 := fun χ => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √|c i|) fun i => √|c i| * |f i χ|
    have e1 : ∀ i, √|c i| ^ 2 = |c i| := fun i => Real.sq_sqrt (abs_nonneg _)
    simp only [mul_pow, e1, sq_abs] at h
    refine le_trans ?_ h
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))) 2
    rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have i1 : ∀ i, Integrable (fun χ => |c i| * f i χ ^ 2) (F.law a t) := fun i => (((hf i).pow 2).int A).const_mul _
  calc _ ≤ ∫ χ, S * ∑ i, |c i| * f i χ ^ 2 ∂F.law a t :=
        integral_mono (((smc_Po.sum univ fun i _ => (hf i).cmul (c i)).pow 2).int A) ((integrable_finsetSum _ fun i _ => i1 i).const_mul _) pt
    _ = S * ∑ i, |c i| * ∫ χ, f i χ ^ 2 ∂F.law a t := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => i1 i]; simp only [integral_const_mul]
    _ ≤ S * ∑ i, |c i| * B ^ 2 := by gcongr with i _; exact hB i
    _ = _ := by rw [← sum_mul, mul_pow, sq S]; ring

/-- One field and its cube against `X^D`. -/
lemma smc_Yy.pt (Y : smc_Yy F K0 k Pl a t) (p D : ℕ) (x : F.Site a) :
    ∫ χ, (χ x ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ (√((p + D + (p + D) - 1)‼ : ℝ) * ((√K0 / smb_s F a) ^ p * smc_β F K0 a t ^ D)) ^ 2 := by
  have s0 : (0 : ℝ) < smb_s F a := by linarith [Y.s1]
  have h := smc_mom Y.mm (smb_dl x) (v := √K0 / smb_s F a) (by positivity) (by rw [div_pow, Real.sq_sqrt (by linarith [Y.K1])]; exact Y.al x) p D
  have e : ∀ χ : F.Fld a, ∑ z, smb_dl x z * χ z = χ x := fun χ => smb_dl_ap x χ
  simp only [e] at h
  rw [mul_pow (√_), Real.sq_sqrt (by positivity)]; exact h

lemma smc_Yy.w1 (Y : smc_Yy F K0 k Pl a t) (hy : 10 ^ 4 ≤ smb_y a) : 4 * √(bx_LL a) + 1 ≤ bx_LL a := by
  have l1 := Y.Z.l1
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith

variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}

/-- The whole linear part. -/
noncomputable def smc_lc (F : sm_Fam) (a t : ℝ) (ϖ : F.Site a → ℝ) (zb : ℝ) (g : F.Site a → ℝ) (x : F.Site a) : ℝ :=
  a * smc_H g x + (F.p a * F.tl a t x + ϖ x) * smc_U F a g x - zb * ∑ μ, st_L μ (smc_U F a g) x

lemma smc_Yy.tl' (Y : smc_Yy F K0 k Pl a t) (x : F.Site a) (hx : F.nr a x ≤ bx_LL a) : |F.p a * F.tl a t x| ≤ a ^ 2 * (12 + K0) := by
  have l1 := Y.Z.l1; have K1 := Y.K1
  obtain ⟨τ0, τ1⟩ := Y.tau
  have h := Y.tl x hx
  have o := smb_Om_pos x; have o2 := smb_Om2 x
  have h2 : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1 := by
    have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) Y.sd
    rw [div_le_one (by have : 0 < bx_LL a ^ 2 := by positivity
                       have : 0 < F.side a := by linarith
                       positivity)]
    calc _ ≤ (bx_LL a ^ 2) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := by gcongr
  have h3 : a ^ 2 * (2 * F.tau a t * F.Om a x ^ 2) ≤ a ^ 2 * 12 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have : 2 * F.tau a t * F.Om a x ^ 2 ≤ 3 * 2 ^ 2 := by gcongr
    linarith
  have h4 : 0 ≤ a ^ 2 * (2 * F.tau a t * F.Om a x ^ 2) := by positivity
  have h5 : a ^ 2 * (K0 * (bx_LL a ^ 3 / F.side a ^ 2)) ≤ a ^ 2 * K0 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) h2) (sq_nonneg a)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
lemma smc_lcb (F : sm_Fam) (K0 M C Cd : ℝ) (k c' : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → ∀ x, |smc_lc F a t ϖ zb g x - 3 * F.G a * F.C1 a 0 0 * smc_U F a g x| ≤ Cr * a ^ 3 * smb_y a ^ 102 * (if F.nr a x ≤ bx_LL a then F.Om a x else 0) ∧
      |smc_U F a g x| ≤ Cr * a * (if F.nr a x ≤ bx_LL a then F.Om a x else 0) := by
  refine ⟨|Cd| * (2 + (12 + |K0|) + 5 * (|C| * (18 * F.L ^ 2 + 24 * |F.Ct|)) + 9 * |C| + 27 * |K0| ^ 3), by positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R x
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have C0 := X.C0; have Ct0 := Y.B.Ct.le; have g0 := Y.Z.g0
  rw [abs_of_nonneg (by linarith [R.C1] : 0 ≤ Cd), abs_of_nonneg C0, abs_of_nonneg Ct0, abs_of_nonneg (by linarith : 0 ≤ K0)]
  have Cd1 := R.C1
  have w1 := Y.w1 X.y4
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have o := smb_Om_pos x; have o2 := smb_Om2 x
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Y.Z.G1]
  have y2 : 1 ≤ smb_y a ^ 102 := one_le_pow₀ y1
  have G9 : F.G a ≤ 9 := i3.trans (div_le_self (by norm_num) (one_le_pow₀ y1))
  have g9 : F.g a ≤ 9 := i4.trans (div_le_self (by norm_num) (one_le_pow₀ y1))
  have bU : F.nr a x ≤ bx_LL a ∨ smc_U F a g x = 0 := by
    by_cases h : smc_U F a g x = 0
    · exact Or.inr h
    · exact Or.inl ((R.Us x h).trans (by linarith))
  set A : ℝ := 2 + (12 + K0) + 5 * (C * (18 * F.L ^ 2 + 24 * F.Ct)) + 9 * C + 27 * K0 ^ 3 with hA
  have A1 : 1 ≤ A := by
    have : 0 ≤ C * (18 * F.L ^ 2 + 24 * F.Ct) := by positivity
    have : 0 ≤ K0 ^ 3 := by positivity
    linarith
  by_cases hx : F.nr a x ≤ bx_LL a
  · rw [ite_eq_left hx]
    have b := R.Ub x
    constructor
    · have t1 : |a * smc_H g x| ≤ a ^ 3 * (Cd * F.Om a x) * 1 := by
        rw [abs_mul, abs_of_pos a0]
        calc _ ≤ a * (Cd * a ^ 2 * F.Om a x) := mul_le_mul_of_nonneg_left (R.Hb x) a0.le
          _ = _ := by ring
      have t2 : |F.p a * F.tl a t x * smc_U F a g x| ≤ a ^ 3 * (Cd * F.Om a x) * (12 + K0) := by
        rw [abs_mul]
        calc _ ≤ (a ^ 2 * (12 + K0)) * (a * (Cd * F.Om a x)) := mul_le_mul (Y.tl' x hx) b (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t3 : |ϖ x * smc_U F a g x| ≤ a ^ 3 * (Cd * F.Om a x) * (5 * (C * (18 * F.L ^ 2 + 24 * F.Ct))) := by
        have h1 : |ϖ x| ≤ C * (18 * F.L ^ 2 + 24 * F.Ct) * a ^ 2 * 5 := by
          refine (X.ϖs x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have e1 : 1 / smb_y a ^ 200 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ y1
          have e2 : F.Om a x ^ 2 / smb_y a ^ 100 ≤ F.Om a x ^ 2 := div_le_self (by positivity) (one_le_pow₀ y1)
          nlinarith
        rw [abs_mul]
        calc _ ≤ (C * (18 * F.L ^ 2 + 24 * F.Ct) * a ^ 2 * 5) * (a * (Cd * F.Om a x)) := mul_le_mul h1 b (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t4 : |zb * ∑ μ, st_L μ (smc_U F a g) x| ≤ a ^ 3 * (Cd * F.Om a x) * (9 * C) := by
        have h1 : |zb| ≤ C * 9 := X.Co.zbb.trans (mul_le_mul_of_nonneg_left g9 C0)
        rw [abs_mul]
        calc _ ≤ (C * 9) * (a ^ 3 * (Cd * F.Om a x)) := mul_le_mul h1 (R.Lb x) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t5 : |3 * F.G a * F.C1 a 0 0 * smc_U F a g x| ≤ a ^ 3 * (Cd * F.Om a x) * (27 * K0 ^ 3 * smb_y a ^ 102) := by
        have h1 : |F.C1 a 0 0| ≤ K0 ^ 3 * a ^ 2 * smb_y a ^ 102 := by
          calc _ ≤ K0 / (smb_s F a : ℝ) ^ 2 := Y.c1
            _ = K0 * a ^ 2 * (a * smb_s F a)⁻¹ ^ 2 := by field_simp
            _ ≤ K0 * a ^ 2 * (K0 * smb_y a ^ 51) ^ 2 := by gcongr; exact Y.li
            _ = _ := by rw [mul_pow, ← pow_mul]; ring
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * F.G a)]
        calc _ ≤ (3 * 9) * (K0 ^ 3 * a ^ 2 * smb_y a ^ 102) * (a * (Cd * F.Om a x)) := by gcongr
          _ = _ := by ring
      have tri : ∀ p1 p2 p3 p4 p5 : ℝ, |p1 + (p2 + p3) - p4 - p5| ≤ |p1| + |p2| + |p3| + |p4| + |p5| := fun p1 p2 p3 p4 p5 => by
        rw [abs_le]; constructor <;> linarith [neg_abs_le p1, neg_abs_le p2, neg_abs_le p3, neg_abs_le p4, neg_abs_le p5, le_abs_self p1, le_abs_self p2, le_abs_self p3, le_abs_self p4, le_abs_self p5]
      unfold smc_lc
      rw [add_mul]
      refine (tri _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans ?_)
      have w0 : 0 ≤ a ^ 3 * (Cd * F.Om a x) := by positivity
      calc _ = a ^ 3 * (Cd * F.Om a x) * ((1 + (12 + K0) + 5 * (C * (18 * F.L ^ 2 + 24 * F.Ct)) + 9 * C) * 1 + 27 * K0 ^ 3 * smb_y a ^ 102) := by ring
        _ ≤ a ^ 3 * (Cd * F.Om a x) * ((2 + (12 + K0) + 5 * (C * (18 * F.L ^ 2 + 24 * F.Ct)) + 9 * C) * smb_y a ^ 102 + 27 * K0 ^ 3 * smb_y a ^ 102) := by gcongr; norm_num
        _ = _ := by rw [hA]; ring
    · calc _ ≤ a * (Cd * F.Om a x) := b
        _ ≤ a * (Cd * F.Om a x) * A := le_mul_of_one_le_right (by positivity) A1
        _ = _ := by ring
  · rw [ite_eq_right hx, mul_zero, mul_zero]
    have hU := bU.resolve_left hx
    push Not at hx
    have h1 : smc_H g x = 0 := R.Hs x (by linarith)
    have h2 : ∑ μ, st_L μ (smc_U F a g) x = 0 := by by_contra h; have := R.Ls x h; linarith
    unfold smc_lc
    rw [hU, h1, h2]; simp
end Rg
