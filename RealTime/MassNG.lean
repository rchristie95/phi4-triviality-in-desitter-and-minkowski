import FixedCoupling.RgSmcC17
import FixedCoupling.RgSmcC18
import RealTime.MassNE
/-!
# Negative `t` (added bare mass): the moment equation

Copies of the statements of `FixedCoupling/RgSmcC17, RgSmcC18` for `-3/2 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Mass.N
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}
lemma smc_L2add (A : smb_At F a t k) {f1 f3 : F.Fld a → ℝ} (p1 : smc_Po f1) (p3 : smc_Po f3) {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h1 : ∫ χ, f1 χ ^ 2 ∂F.law a t ≤ u ^ 2) (h3 : ∫ χ, f3 χ ^ 2 ∂F.law a t ≤ v ^ 2) :
    √(∫ χ, (f1 χ + f3 χ) ^ 2 ∂F.law a t) ≤ 2 * (u + v) := smc_L2add0 u0 v0 ((p1.pow 2).intN A) ((p3.pow 2).intN A) (((p1.add p3).pow 2).intN A) h1 h3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The force in `L²`. -/
lemma smc_f2 (F : sm_Fam) (K0 M C Cd : ℝ) (k c' D : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g →
      √(∫ χ, (((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ D) ^ 2 ∂F.law a t) ≤ Cr * smb_y a ^ 554 * smc_β F K0 a 0 ^ D ∧ |∑ y, smb_hX F a y * smc_U F a g y| ≤ Cr := by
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
  have b0 : 0 ≤ smc_β F K0 a 0 := by linarith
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
    set u := (∑ x, |c1 x|) * (d1 * ((√K0 / smb_s F a) ^ 1 * smc_β F K0 a 0 ^ D)) with hu
    set v := (∑ x, |c3 x|) * (d3 * ((√K0 / smb_s F a) ^ 3 * smc_β F K0 a 0 ^ D)) with hv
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
    have bd1 : 0 ≤ smc_β F K0 a 0 ^ D := pow_nonneg b0 _
    have hu1 : u ≤ Cl * K0 * K0 * √K0 * d1 * smb_y a ^ 554 * smc_β F K0 a 0 ^ D := by
      calc _ ≤ (Cl * a ^ 3 * smb_y a ^ 102 * (K0 * smb_y a ^ 401 / a ^ 4)) * (d1 * ((√K0 / smb_s F a) ^ 1 * smc_β F K0 a 0 ^ D)) := mul_le_mul_of_nonneg_right s1' (by positivity)
        _ = Cl * K0 * √K0 * d1 * (smb_y a ^ 102 * smb_y a ^ 401) * smc_β F K0 a 0 ^ D * (a * smb_s F a : ℝ)⁻¹ := smc_ar1 a0 s0
        _ ≤ Cl * K0 * √K0 * d1 * (smb_y a ^ 102 * smb_y a ^ 401) * smc_β F K0 a 0 ^ D * (K0 * smb_y a ^ 51) := mul_le_mul_of_nonneg_left as (by positivity)
        _ = _ := by rw [show 554 = 102 + 401 + 51 by norm_num, pow_add, pow_add]; ring
    have hv1 : v ≤ 9 * Cl * K0 * K0 ^ 3 * √K0 ^ 3 * d3 * smb_y a ^ 554 * smc_β F K0 a 0 ^ D := by
      calc _ ≤ (9 * (Cl * a * (K0 * smb_y a ^ 401 / a ^ 4))) * (d3 * ((√K0 / smb_s F a) ^ 3 * smc_β F K0 a 0 ^ D)) := mul_le_mul_of_nonneg_right s3' (by positivity)
        _ = 9 * Cl * K0 * √K0 ^ 3 * d3 * smb_y a ^ 401 * smc_β F K0 a 0 ^ D * (a * smb_s F a : ℝ)⁻¹ ^ 3 := smc_ar3 a0 s0
        _ ≤ 9 * Cl * K0 * √K0 ^ 3 * d3 * smb_y a ^ 401 * smc_β F K0 a 0 ^ D * (K0 * smb_y a ^ 51) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ as0 as 3) (by positivity)
        _ = _ := by rw [show 554 = 401 + 51 * 3 by norm_num, pow_add, pow_mul]; ring
    refine (smc_L2add A p1 p3 u0 v0 h1 h3).trans ?_
    have pz : 0 ≤ 80000 * Cl * (smb_y a ^ 554 * smc_β F K0 a 0 ^ D) := by positivity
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

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_main (F : sm_Fam) (K0 M C CΘ Cd : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
      |∫ χ, ((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - (2 * m + 1) * (∑ y, smb_hX F a y * smc_U F a g y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a 0) ^ m := by
  obtain ⟨CQ, hQ⟩ := smc_rowQ F K0 M C k c' m
  obtain ⟨C0r, C0r0, hr⟩ := smc_r0 F K0 M C k c'
  obtain ⟨Cf, Cf0, hF⟩ := smc_f2 F K0 M C Cd k c' (2 * m + 1)
  obtain ⟨Cp, Cp0, hp⟩ := smc_Ph F K0 M C Cd k c'
  set cM := smc_cM (2 * m + 1) with hcM
  set cN := smc_cM (2 * m) with hcN
  have cM0 : 0 ≤ cM := by linarith [smc_cM1 (2 * m + 1)]
  have cN0 : 0 ≤ cN := by linarith [smc_cM1 (2 * m)]
  refine ⟨|K0| ^ m * |K0| * (C0r * cM + (|CΘ| * Cp * cM + Cf + (2 * m + 1) * Cf * cN)) + |CQ|, by positivity, ?_⟩
  intro a t Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have b1 := Y.β1
  rw [abs_of_nonneg (by linarith : 0 ≤ K0), abs_of_nonneg X.T0]
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  have b0 : 0 ≤ smc_β F K0 a 0 := by linarith
  have gb : ∀ y, |g y| ≤ F.Om a y := fun y => by rw [abs_of_nonneg (R.g0 y).1]; exact (R.g0 y).2
  have hQ := hQ X g gb g3
  have hr := hr X
  obtain ⟨hF, hx⟩ := hF X R
  have hp := hp X R g3
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have hU := smc_U_sm Y X.y4 gb g3
  have pc : smc_Po (smc_cu F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  set P : F.Fld a → ℝ := fun χ => (∑ x, ((F.p a * F.tl a t x + ϖ x) * smc_U F a g x - zb * ∑ μ, st_L μ (smc_U F a g) x) * χ x) + smc_cu F a g χ with hP
  have pP : smc_Po P := (smc_Po.lin _).add pc
  have mR : Measurable fun χ : F.Fld a => fderiv ℝ (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) χ (smc_U F a g) := measurable_fderiv_apply_const ℝ _ _
  have sc := smc_sc Y.mm X.hK X.L X.T0 X.cΘ X.oΘ X.sΘ (h := fun y => a * smc_H g y) (U := smc_U F a g) (smc_Uinv Y.B Y.ok g) (r0 := C0r / smb_y a ^ 60) (by positivity) pP mR (fun χ hχ => by
    have h := smc_force3 (show 2 ≤ F.q.P by have := Y.B.P8; omega) X.L X.T X.Co X.C0 Y.Z.g0.le a0.le (w := 5 * F.Ct * a ^ 2) (fun x => ⟨(Y.pw x).1, (Y.pw x).2.2⟩) (by linarith [smb_u1 Y.Z (M := 4 * M) (by linarith [X.M1])]) (by rw [es]; exact s1) hχ hU
    rw [es] at h
    refine le_trans (le_of_eq ?_) (h.trans hr)
    congr 1
    have e : P χ = (∑ x, (F.p a * F.tl a t x + ϖ x) * χ x * smc_U F a g x) - zb * (∑ x, χ x * ∑ μ, st_L μ (smc_U F a g) x) + F.G a * ∑ x, (χ x ^ 3 - 3 * F.C1 a 0 0 * χ x) * smc_U F a g x := by
      simp only [hP, smc_cu]; congr 1
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    have ec : sh_c1 (F.par a) (F.m a) = F.C1 a 0 0 := rfl
    rw [e, ec]
    change _ + (_ - _ + _) - _ = _ + _ + _ - _ - _
    ring) m
  have e2 : ∀ χ : F.Fld a, (∑ x, (a * smc_H g x) * χ x) + P χ = (∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ := fun χ => by
    simp only [hP]; rw [← add_assoc, ← sum_add_distrib]; congr 1
    exact sum_congr rfl fun x _ => by unfold smc_lc; ring
  simp only [e2] at sc
  refine sc.trans ?_
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have βp := Y.βp m
  set b := smc_β F K0 a 0 with hb
  have bD : b ^ (2 * m + 1) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 50) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left Y.βy (by positivity)
  have B0 : 0 ≤ b ^ (2 * m) := by positivity
  have t1 : C0r / smb_y a ^ 60 * (cM * b ^ (2 * m + 1)) ≤ b ^ (2 * m) * (K0 * (C0r * cM)) * (smb_y a)⁻¹ := by
    calc _ ≤ C0r / smb_y a ^ 60 * (cM * (b ^ (2 * m) * (K0 * smb_y a ^ 50))) := by gcongr
      _ = b ^ (2 * m) * (K0 * (C0r * cM)) * (1 / smb_y a ^ 10) := by rw [show 60 = 50 + 10 by norm_num, pow_add]; field_simp
      _ ≤ _ := by
          rw [one_div]; gcongr; exact le_self_pow₀ y1 (by norm_num)
  have t2 : (CΘ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) * (cM * b ^ (2 * m + 1)) + √(∫ χ, (((∑ x, smc_lc F a t ϖ zb g x * χ x) + smc_cu F a g χ) * smc_X F a χ ^ (2 * m + 1)) ^ 2 ∂F.law a t)
      + (2 * m + 1) * |∑ y, smb_hX F a y * smc_U F a g y| * (cN * b ^ (2 * m))) * q ≤ b ^ (2 * m) * (K0 * (CΘ * Cp * cM + Cf + (2 * m + 1) * Cf * cN)) * (smb_y a)⁻¹ := by
    have hy604 : smb_y a ^ 604 * q ≤ (smb_y a)⁻¹ := by
      have := X.yq (n := 605) (by norm_num)
      rw [pow_succ] at this
      rw [← one_div, le_div_iff₀ y0]
      calc _ = smb_y a ^ 604 * smb_y a * q := by ring
        _ ≤ 1 := this
    have T0 := X.T0
    have yy : 1 ≤ K0 * smb_y a ^ 604 := one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ y1)
    have h1 : CΘ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) * (cM * b ^ (2 * m + 1)) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 604) * (CΘ * Cp * cM) := by
      calc _ ≤ CΘ * (Cp * smb_y a ^ 554) * (cM * (b ^ (2 * m) * (K0 * smb_y a ^ 50))) := by gcongr
        _ = _ := by rw [show 604 = 554 + 50 by norm_num, pow_add]; ring
    have h2 : Cf * smb_y a ^ 554 * b ^ (2 * m + 1) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 604) * Cf := by
      calc _ ≤ Cf * smb_y a ^ 554 * (b ^ (2 * m) * (K0 * smb_y a ^ 50)) := by gcongr
        _ = _ := by rw [show 604 = 554 + 50 by norm_num, pow_add]; ring
    have h3 : (2 * m + 1) * |∑ y, smb_hX F a y * smc_U F a g y| * (cN * b ^ (2 * m)) ≤ b ^ (2 * m) * (K0 * smb_y a ^ 604) * ((2 * m + 1) * Cf * cN) := by
      calc _ ≤ (2 * m + 1) * Cf * (cN * b ^ (2 * m)) := by gcongr
        _ = b ^ (2 * m) * 1 * ((2 * m + 1) * Cf * cN) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (b ^ (2 * m) * (K0 * smb_y a ^ 604) * (CΘ * Cp * cM) + b ^ (2 * m) * (K0 * smb_y a ^ 604) * Cf + b ^ (2 * m) * (K0 * smb_y a ^ 604) * ((2 * m + 1) * Cf * cN)) * q := mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 (hF.trans h2)) h3) q0
      _ = b ^ (2 * m) * (K0 * (CΘ * Cp * cM + Cf + (2 * m + 1) * Cf * cN)) * (smb_y a ^ 604 * q) := by ring
      _ ≤ _ := by gcongr
  have t0 : CQ * (smb_y a)⁻¹ * (1 + F.S a 0) ^ m ≤ |CQ| * (smb_y a)⁻¹ * (1 + F.S a 0) ^ m := by have := Y.S0; gcongr; exact le_abs_self _
  refine (add_le_add (add_le_add (hQ.trans t0) t1) t2).trans (le_of_eq ?_)
  rw [βp]; ring

end
end RealTime.Mass.N
