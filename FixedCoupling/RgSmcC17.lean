import FixedCoupling.RgSmcC16
/-!
# Prop. A, part C17: the equation of `X^{2m+1}` with the linear and the cubic part explicit: `smc_main`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}

/-- The cubic part. -/
noncomputable def smc_cu (F : sm_Fam) (a : ℝ) (g : F.Site a → ℝ) (χ : F.Fld a) : ℝ := F.G a * ∑ x, (χ x ^ 3 - 3 * F.C1 a 0 0 * χ x) * smc_U F a g x

lemma smc_L2add0 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f1 f3 : α → ℝ} {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (j1 : Integrable (fun χ => f1 χ ^ 2) μ) (j3 : Integrable (fun χ => f3 χ ^ 2) μ) (j : Integrable (fun χ => (f1 χ + f3 χ) ^ 2) μ)
    (h1 : ∫ χ, f1 χ ^ 2 ∂μ ≤ u ^ 2) (h3 : ∫ χ, f3 χ ^ 2 ∂μ ≤ v ^ 2) : √(∫ χ, (f1 χ + f3 χ) ^ 2 ∂μ) ≤ 2 * (u + v) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ ∫ χ, (2 * f1 χ ^ 2 + 2 * f3 χ ^ 2) ∂μ := integral_mono j ((j1.const_mul 2).add (j3.const_mul 2)) fun χ => by
        change (f1 χ + f3 χ) ^ 2 ≤ 2 * f1 χ ^ 2 + 2 * f3 χ ^ 2
        nlinarith [sq_nonneg (f1 χ - f3 χ)]
    _ = 2 * ∫ χ, f1 χ ^ 2 ∂μ + 2 * ∫ χ, f3 χ ^ 2 ∂μ := by rw [integral_add (j1.const_mul 2) (j3.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * u ^ 2 + 2 * v ^ 2 := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg u0 v0]
lemma smc_L2add (A : smb_At F a t k) {f1 f3 : F.Fld a → ℝ} (p1 : smc_Po f1) (p3 : smc_Po f3) {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h1 : ∫ χ, f1 χ ^ 2 ∂F.law a t ≤ u ^ 2) (h3 : ∫ χ, f3 χ ^ 2 ∂F.law a t ≤ v ^ 2) :
    √(∫ χ, (f1 χ + f3 χ) ^ 2 ∂F.law a t) ≤ 2 * (u + v) := smc_L2add0 u0 v0 ((p1.pow 2).int A) ((p3.pow 2).int A) (((p1.add p3).pow 2).int A) h1 h3
lemma smc_ar1 {Cl K0 r d s a B p q : ℝ} (a0 : 0 < a) (s0 : 0 < s) : (Cl * a ^ 3 * p * (K0 * q / a ^ 4)) * (d * ((r / s) ^ 1 * B)) = Cl * K0 * r * d * (p * q) * B * (a * s)⁻¹ := by field_simp
lemma smc_ar3 {Cl K0 r d s a B q : ℝ} (a0 : 0 < a) (s0 : 0 < s) : (9 * (Cl * a * (K0 * q / a ^ 4))) * (d * ((r / s) ^ 3 * B)) = 9 * Cl * K0 * r ^ 3 * d * q * B * (a * s)⁻¹ ^ 3 := by field_simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The force in `L²`. -/
lemma smc_f2 (F : sm_Fam) (K0 M C Cd : ℝ) (k c' D : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g →
      √(∫ χ, (((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ D) ^ 2 ∂F.law a t) ≤ Cr * smb_y a ^ 554 * smc_β F K0 a t ^ D ∧ |∑ y, smb_hX F a y * smc_U F a g y| ≤ Cr := by
  obtain ⟨Cl, Cl0, hl⟩ := smc_lcb F K0 M C Cd k c'
  set d1 := √((1 + D + (1 + D) - 1)‼ : ℝ) with hd1
  set d3 := √((3 + D + (3 + D) - 1)‼ : ℝ) with hd3
  have d10 : 0 ≤ d1 := Real.sqrt_nonneg _
  have d30 : 0 ≤ d3 := Real.sqrt_nonneg _
  refine ⟨2 * (Cl * |K0| * |K0| * √K0 * d1 + 9 * Cl * |K0| * |K0| ^ 3 * √K0 ^ 3 * d3) + 80000 * Cl, by positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R
  have Y := X.Y
  have hl := hl X R
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1
  rw [abs_of_nonneg (by linarith : 0 ≤ K0)]
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  have b0 : 0 ≤ smc_β F K0 a t := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Y.Z.G1]
  have G9 : F.G a ≤ 9 := i3.trans (div_le_self (by norm_num) (one_le_pow₀ y1))
  have A := Y.A
  set w : F.Site a → ℝ := fun x => if F.nr a x ≤ bx_LL a then F.Om a x else 0 with hw
  have w0 : ∀ x, 0 ≤ w x := fun x => by simp only [hw]; split_ifs; exacts [(smb_Om_pos x).le, le_rfl]
  have sw : ∑ x, w x ≤ K0 * smb_y a ^ 401 / a ^ 4 := by rw [le_div_iff₀ (by positivity), mul_comm]; exact Y.O1
  have sw0 : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => w0 x
  have as : (a * smb_s F a : ℝ)⁻¹ ≤ K0 * smb_y a ^ 51 := Y.li
  have as0 : 0 ≤ (a * smb_s F a : ℝ)⁻¹ := by positivity
  constructor
  · set c1 : F.Site a → ℝ := fun x => smc_lc F a t ϖ zb g x - 3 * F.G a * F.C1 a 0 0 * smc_U F a g x with hc1
    set c3 : F.Site a → ℝ := fun x => F.G a * smc_U F a g x with hc3
    have po : ∀ (p : ℕ) (x : F.Site a), smc_Po fun χ : F.Fld a => χ x ^ p * smc_X F a χ ^ D := fun p x => ((smc_Po.coord x).pow p).mul (smc_X_Po.pow D)
    have h1 := smc_L2sum A c1 (po 1) fun x => Y.pt 1 D x
    have h3 := smc_L2sum A c3 (po 3) fun x => Y.pt 3 D x
    set f1 : F.Fld a → ℝ := fun χ => ∑ x, c1 x * (χ x ^ 1 * smc_X F a χ ^ D) with hf1
    set f3 : F.Fld a → ℝ := fun χ => ∑ x, c3 x * (χ x ^ 3 * smc_X F a χ ^ D) with hf3
    have p1 : smc_Po f1 := smc_Po.sum univ fun x _ => (po 1 x).cmul _
    have p3 : smc_Po f3 := smc_Po.sum univ fun x _ => (po 3 x).cmul _
    have e : ∀ χ : F.Fld a, ((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ D = f1 χ + f3 χ := fun χ => by
      simp only [hf1, hf3, hc1, hc3, smc_cu, mul_sum, ← sum_add_distrib, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    rw [show (fun χ => (((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ D) ^ 2) = fun χ => (f1 χ + f3 χ) ^ 2 from funext fun χ => by rw [e χ]]
    set u := (∑ x, |c1 x|) * (d1 * ((√K0 / smb_s F a) ^ 1 * smc_β F K0 a t ^ D)) with hu
    set v := (∑ x, |c3 x|) * (d3 * ((√K0 / smb_s F a) ^ 3 * smc_β F K0 a t ^ D)) with hv
    have u0 : 0 ≤ u := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have v0 : 0 ≤ v := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have s1' : ∑ x, |c1 x| ≤ Cl * a ^ 3 * smb_y a ^ 102 * (K0 * smb_y a ^ 401 / a ^ 4) := by
      refine (sum_le_sum fun x _ => (hl x).1).trans ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left sw (by positivity)
    have s3' : ∑ x, |c3 x| ≤ 9 * (Cl * a * (K0 * smb_y a ^ 401 / a ^ 4)) := by
      have : ∑ x, |smc_U F a g x| ≤ Cl * a * (K0 * smb_y a ^ 401 / a ^ 4) := by
        refine (sum_le_sum fun x _ => (hl x).2).trans ?_
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left sw (by positivity)
      simp only [hc3, abs_mul, abs_of_nonneg G0]
      rw [← mul_sum]
      exact mul_le_mul G9 this (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    have bd1 : 0 ≤ smc_β F K0 a t ^ D := pow_nonneg b0 _
    have hu1 : u ≤ Cl * K0 * K0 * √K0 * d1 * smb_y a ^ 554 * smc_β F K0 a t ^ D := by
      calc _ ≤ (Cl * a ^ 3 * smb_y a ^ 102 * (K0 * smb_y a ^ 401 / a ^ 4)) * (d1 * ((√K0 / smb_s F a) ^ 1 * smc_β F K0 a t ^ D)) := mul_le_mul_of_nonneg_right s1' (by positivity)
        _ = Cl * K0 * √K0 * d1 * (smb_y a ^ 102 * smb_y a ^ 401) * smc_β F K0 a t ^ D * (a * smb_s F a : ℝ)⁻¹ := smc_ar1 a0 s0
        _ ≤ Cl * K0 * √K0 * d1 * (smb_y a ^ 102 * smb_y a ^ 401) * smc_β F K0 a t ^ D * (K0 * smb_y a ^ 51) := mul_le_mul_of_nonneg_left as (by positivity)
        _ = _ := by rw [show 554 = 102 + 401 + 51 by norm_num, pow_add, pow_add]; ring
    have hv1 : v ≤ 9 * Cl * K0 * K0 ^ 3 * √K0 ^ 3 * d3 * smb_y a ^ 554 * smc_β F K0 a t ^ D := by
      calc _ ≤ (9 * (Cl * a * (K0 * smb_y a ^ 401 / a ^ 4))) * (d3 * ((√K0 / smb_s F a) ^ 3 * smc_β F K0 a t ^ D)) := mul_le_mul_of_nonneg_right s3' (by positivity)
        _ = 9 * Cl * K0 * √K0 ^ 3 * d3 * smb_y a ^ 401 * smc_β F K0 a t ^ D * (a * smb_s F a : ℝ)⁻¹ ^ 3 := smc_ar3 a0 s0
        _ ≤ 9 * Cl * K0 * √K0 ^ 3 * d3 * smb_y a ^ 401 * smc_β F K0 a t ^ D * (K0 * smb_y a ^ 51) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ as0 as 3) (by positivity)
        _ = _ := by rw [show 554 = 401 + 51 * 3 by norm_num, pow_add, pow_mul]; ring
    refine (smc_L2add A p1 p3 u0 v0 h1 h3).trans ?_
    have pz : 0 ≤ 80000 * Cl * (smb_y a ^ 554 * smc_β F K0 a t ^ D) := by positivity
    linarith
  · have sO3 : a ^ 4 * ∑ x : F.Site a, F.O3 a x ≤ 40000 := by
      have h2 := smb_O3_sum (F := F) a0 (by linarith [Y.a4])
      rw [le_div_iff₀ (by positivity)] at h2; linarith
    calc _ ≤ ∑ y, 2 * Cl * (a ^ 4 * F.O3 a y) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          have o3 := (smb_O3_pos (F := F) y).le
          have : w y ≤ 2 := by simp only [hw]; split_ifs; exacts [smb_Om2 y, by norm_num]
          have hh : smb_hX F a y = a ^ 3 * F.O3 a y := rfl
          rw [abs_mul, hh, abs_of_nonneg (by positivity)]
          calc _ ≤ a ^ 3 * F.O3 a y * (Cl * a * 2) := mul_le_mul_of_nonneg_left ((hl y).2.trans (mul_le_mul_of_nonneg_left this (by positivity))) (by positivity)
            _ = _ := by ring
      _ = 2 * Cl * (a ^ 4 * ∑ x : F.Site a, F.O3 a x) := by rw [← mul_sum, ← mul_sum]
      _ ≤ 2 * Cl * 40000 := mul_le_mul_of_nonneg_left sO3 (by positivity)
      _ ≤ _ := by
          have : 0 ≤ 2 * (Cl * K0 * K0 * √K0 * d1 + 9 * Cl * K0 * K0 ^ 3 * √K0 ^ 3 * d3) := by positivity
          linarith

/-- The dual norm of the direction. -/
lemma smc_Ph (F : sm_Fam) (K0 M C Cd : ℝ) (k c' : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
      sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) ≤ Cr * smb_y a ^ 554 := by
  refine ⟨(max k ⌈K0⌉₊ : ℕ) * |K0| * |K0| ^ 3, by positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1
  rw [abs_of_nonneg (by linarith : 0 ≤ K0)]
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  have u1 : 1 ≤ sh_u M (F.g a) := smb_u1 Y.Z X.M1
  have hk : K0 ≤ ((max k ⌈K0⌉₊ : ℕ) : ℝ) := (Nat.le_ceil K0).trans (by exact_mod_cast le_max_right _ _)
  have Kd : smb_Kd F a (max k ⌈K0⌉₊) := fun n hn w x => ⟨fun u => ((Y.kd n (by omega) 0 (Nat.zero_le _) w Fin.elim0 x u).1).trans (by gcongr), ((Y.kd n (by omega) n (by omega) w w x x).2).trans (by gcongr)⟩
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  rw [es]
  have h := smc_U_ph (smc_Kn_mono (le_max_left _ _) Y.A.K) Kd a0 g (v := sh_u M (F.g a)) (by linarith)
  have sg : ∑ z, |g z| ≤ K0 * smb_y a ^ 401 / a ^ 4 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)) Y.O1
    by_cases hz : g z = 0
    · rw [hz, abs_zero]; split_ifs; exacts [(smb_Om_pos z).le, le_rfl]
    · have := g3 z hz; have := Y.w1 X.y4; have := Real.sqrt_nonneg (bx_LL a)
      rw [ite_eq_left (by linarith), abs_of_nonneg (R.g0 z).1]; exact (R.g0 z).2
  have as : (a * smb_s F a : ℝ)⁻¹ ≤ K0 * smb_y a ^ 51 := Y.li
  set k' : ℝ := ((max k ⌈K0⌉₊ : ℕ) : ℝ)
  have k0 : 0 ≤ k' := by linarith
  calc _ ≤ k' * a / (1 * (smb_s F a : ℝ) ^ 3) * (K0 * smb_y a ^ 401 / a ^ 4) := by refine h.trans ?_; gcongr
    _ = k' * K0 * smb_y a ^ 401 * (a * smb_s F a : ℝ)⁻¹ ^ 3 := by field_simp
    _ ≤ k' * K0 * smb_y a ^ 401 * (K0 * smb_y a ^ 51) ^ 3 := by gcongr
    _ = _ := by rw [show 554 = 401 + 51 * 3 by norm_num, pow_add, pow_mul]; ring
end Rg
