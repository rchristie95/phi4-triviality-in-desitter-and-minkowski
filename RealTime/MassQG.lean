import RealTime.MassQE
import RealTime.MassInputs
import FixedCoupling.RgSmcC64
import FixedCoupling.RgSmcC65
/-!
# The full field for `t ≤ 0`, part 7: the second moments of the spins on the tori

`tor_two`: for `-3/2 < τ ≤ 0` and `H = -ΔG + (2 - 2τ) G` the second moment of `φ(H)` on the tori tends to `r ∫ G H`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace RealTime.Mass.N
open Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma JV_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (c h : F.Site a → ℝ) : smc_JV F a t c h ≤ smc_JV F a 0 c h := by
  unfold smc_JV
  exact add_le_add (mul_le_mul_of_nonneg_left (form_le (G2_le B r0 t0) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) (by positivity)) le_rfl

/-- **The coarse field and the spins**, `t ≤ 0`. -/
theorem smc_t1 (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (BN : sm_BaseN F) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (i : ℕ) {c : ℝ} (c0 : 0 ≤ c) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.PathN K a t → ∀ g, smc_slo F a c g → ∀ n ≤ 2 * i + 2,
    |∫ χ, F.lin a g χ ^ n ∂F.law a t - ∫ ω, smc_ys F a g ω ^ n ∂F.mu a t| ≤ ε * smc_E F a t i fun z => a ^ 3 * g z := by
  obtain ⟨K0, k, _, hY⟩ := Rg.smc_Yy_ev B D HD Hd
  obtain ⟨Cz, Cz0, hz⟩ := smc_ZVf F K0 k
  set dd := ((2 * (i + 1) - 1)‼ : ℝ) with hdd
  have dd0 : 0 ≤ dd := by positivity
  have cn0 : 0 < smc_cn i := by unfold smc_cn; positivity
  obtain ⟨v, hv⟩ : ∃ v, v = min 1 (ε / (smc_cn i * (1 + dd))) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv]; exact min_le_left _ _
  have v2 : v * (smc_cn i * (1 + dd)) ≤ ε := by rw [← le_div_iff₀ (by positivity), hv]; exact min_le_right _ _
  filter_upwards [hY 1 le_rfl, sm_lawN B BN, sm_ev B, smc_Yv F B (c ^ 2 * Cz) (show 0 < v ^ 2 by positivity)] with a hY hl ev hy t ht g hg n hn
  have Y := hY 0 (path0 ev.2.2.2.2.1.le ht)
  have Lw : smb_Law F a t := (hl t ht.1).2
  have r0 : 0 < F.ra a := by linarith [Y.A.O.r1]
  have := smc_jP_prob (F := F) (a := a) (t := t) B
  rw [smc_yj B, smc_xj Lw]
  have eE : smc_E F a t i (fun z => a ^ 3 * g z) = 1 + ∫ o, smc_jl F a (F.kf a (fun x => a ^ 3 * g x)) (fun x => a ^ 3 * g x) o ^ (2 * (i + 1)) ∂smc_jP F a t := by
    rw [← smc_xj Lw]; unfold smc_E; simp only [← smc_linE]
  rw [eE]
  set x := smc_jl F a (F.kf a (fun x => a ^ 3 * g x)) (fun x => a ^ 3 * g x) with hx
  set y := smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) with hyd
  set d := smc_jl F a (fun u => F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) (fun x => a ^ 3 * g x) with hd
  have eq : ∀ o, y o = x o - v * (d o / v) := fun o => by
    rw [mul_div_cancel₀ _ v0.ne', hd, ← smc_jl_sub]; ring
  have dm : ∫ o, (d o / v) ^ (2 * (i + 1)) ∂smc_jP F a t ≤ dd := by
    simp only [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    have jv0 : 0 ≤ smc_JV F a t (fun u => F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) (fun x => a ^ 3 * g x) := by
      unfold smc_JV
      exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn B r0.le x y)) (abs_nonneg _))) (abs_nonneg _)
    refine (smc_jm B r0 Y.a0 Y.hD _ _ (i + 1)).trans ?_
    rw [pow_mul v]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ jv0 ((((JV_le B r0.le ht.1.1 _ _).trans (hz Y c c0 g hg)).trans (le_of_eq (mul_div_assoc _ _ _).symm)).trans hy) _) dd0
  have ix : ∀ n : ℕ, Integrable (fun o => x o ^ n) (smc_jP F a t) := fun n => smc_jint B _ _ n
  have iy : ∀ n : ℕ, Integrable (fun o => y o ^ n) (smc_jP F a t) := fun n => smc_jint B _ _ n
  have id : Integrable (fun o => (d o / v) ^ (2 * (i + 1))) (smc_jP F a t) := by simp only [div_pow]; exact (smc_jint B _ _ _).div_const _
  have i1 : Integrable (fun o => 1 + (d o / v) ^ (2 * (i + 1))) (smc_jP F a t) := (integrable_const _).add id
  have i2 : Integrable (fun o => 1 + (d o / v) ^ (2 * (i + 1)) + x o ^ (2 * (i + 1))) (smc_jP F a t) := i1.add (ix _)
  have X0 : 0 ≤ ∫ o, x o ^ (2 * (i + 1)) ∂smc_jP F a t := integral_nonneg fun o => Even.pow_nonneg ⟨i + 1, two_mul _⟩ _
  rw [← integral_sub (ix n) (iy n)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((ix n).sub (iy n)).abs (i2.const_mul (v * smc_cn i)) fun o => ?_).trans ?_)
  · change |x o ^ n - y o ^ n| ≤ _
    rw [eq o]; exact smc_xy v0.le v1 i n hn
  · rw [integral_const_mul, integral_add i1 (ix _), integral_add (integrable_const _) id]
    simp only [integral_const, probReal_univ, one_smul]
    calc _ ≤ v * smc_cn i * ((1 + dd) * (1 + ∫ o, x o ^ (2 * (i + 1)) ∂smc_jP F a t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); exact smc_al1 dm X0 dd0
      _ = v * (smc_cn i * (1 + dd)) * (1 + ∫ o, x o ^ (2 * (i + 1)) ∂smc_jP F a t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right v2 (by linarith)

set_option maxHeartbeats 1000000 in
/-- The second moment of a smooth test function on the tori, in the limit of every sequence `t_n ≤ 0` with `τ_n → τ > -3/2`. -/
theorem tor_two (B : sm_Base F) (BN : sm_BaseN F) {G H : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH : ContDiff ℝ (⊤ : ℕ∞) H) {τ : ℝ} (e : ∀ p : S4, H p = -sphLap G p + (2 - 2 * τ) * G p)
    {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (τ0 : -(3 / 2) < τ) (hτ : Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ)) :
    Tendsto (fun n => ∫ ω, F.lin (a n) (smc_w3 F H (a n)) ω ^ 2 ∂F.mu (a n) (t n)) atTop (𝓝 (F.r * ∫ p : S4, H p * G p ∂area)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have D := sma_dict B
  obtain ⟨K', hS⟩ := smb_S0 B
  have HD := smb_propD B D (sma_LPex B) one_pos
  have Hd := sma_cdec B 1
  obtain ⟨CH, CH0, hCH⟩ := smc_w3b (F := F) hH.continuous
  obtain ⟨CG, CG0, hCG⟩ := smc_w3b (F := F) hG.continuous
  obtain ⟨k, hA0⟩ := Rg.smb_at_ev B D
  have hA := smb_at_ev B D BN hA0
  obtain ⟨K0, ky, -, hY⟩ := Rg.smc_Yy_ev B D HD Hd
  obtain ⟨cs, cs0, hsl⟩ := smc_slH hH F K0 ky
  obtain ⟨CX, hCX⟩ : ∃ z : ℝ, z = (CH ^ 2 + CG ^ 2) * smc_Xc k * (1 + |K'|) := ⟨_, rfl⟩
  have CX0 : 0 ≤ CX := by rw [hCX]; have := smc_Xc0 k; positivity
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ 1 * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop one_pos).eventually_ge_atTop _
  have IL := smc_Ilim B hH.continuous hG.continuous a0 ha
  have rl : Tendsto (fun n => F.ra (a n)) atTop (𝓝 F.r) := B.ra.comp ha'
  -- the moment of `smc_ys`
  have key : Tendsto (fun n => ∫ ω, smc_ys F (a n) (smc_w3 F H (a n)) ω ^ 2 ∂F.mu (a n) (t n)) atTop (𝓝 (∫ p : S4, H p * G p ∂area)) := by
    refine Metric.tendsto_nhds.2 fun ε e0 => ?_
    have δ0 : 0 < ε / (4 * (1 + CX)) := by positivity
    have small : Tendsto (fun n => |2 * F.tau (a n) (t n) - 2 * τ| * CX) atTop (𝓝 0) := by
      have := (((hτ.const_mul 2).sub_const (2 * τ)).abs).mul_const CX
      simpa using this
    filter_upwards [ha'.eventually (smc_mas1 B D BN one_pos HD Hd (sma_c53 B 1) hS hG e hH.continuous CH0 (show 0 < ε / 4 by positivity)), ha'.eventually (smc_t1 B D BN HD Hd 0 cs0 δ0), ha'.eventually (sm_ev B), ha'.eventually hA, ha'.eventually hA0,
      ha'.eventually (hY 1 le_rfl), ha'.eventually hS, ha'.eventually big, ha'.eventually (smc_len_ev B (4 * k)), hτ.eventually (lt_mem_nhds τ0), small.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
      IL.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with n hm h1 ev hA hA0 hY hS big l1k hτn hs hI
    have z0 := ev.2.2.2.2.1
    have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
    have rg : F.RngN (a n) (t n) := ⟨t0 n, by
      unfold sm_Fam.tau at hτn
      rw [lt_div_iff₀ (by linarith)] at hτn; linarith⟩
    have P : F.PathN 1 (a n) (t n) := ⟨rg, (hS.trans (le_abs_self _)).trans big⟩
    have p0 := path0 z0.le P
    have A := hA _ rg
    have A0 := hA0 0 p0.1
    have Y := hY 0 p0
    have m := hm _ rg (smc_w3 F H (a n)) fun y => (hCH _ y).1
    have s := h1 _ P (smc_w3 F H (a n)) (hsl Y) 2 (by norm_num)
    have h8 : 4 * k * (a n * smb_s F (a n)) ≤ 1 := l1k.2.1.trans (by
      have h1 := l1k.2.2.1
      have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
      exact cen_ar2 this l1k.1.le h1)
    have X0 := smc_Xc0 k
    have d1 : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by norm_num
    have mom : ∀ {f : F.Site (a n) → ℝ} {c : ℝ}, 0 ≤ c → (∀ y, |f y| ≤ c * F.O3 (a n) y) → ∫ χ, F.lin (a n) f χ ^ 2 ∂F.law (a n) (t n) ≤ c ^ 2 * (smc_Xc k * (1 + |K'|)) := fun {f c} c0 hf => by
      have m := A.nm (fun z => a n ^ 3 * f z) 1
      rw [pow_one, d1, one_mul, mul_one] at m
      simp only [← smc_linE] at m
      refine m.trans ((GGk_le B r0.le rg.1 _ _).trans ((smc_GG3 B A0 h8 c0 hf).trans ?_))
      rw [mul_assoc]; gcongr; exact hS.trans (le_abs_self _)
    have mH := mom CH0 fun y => (hCH _ y).1
    have mG := mom CG0 fun y => (hCG _ y).1
    have XE : smc_E F (a n) (t n) 0 (fun z => a n ^ 3 * smc_w3 F H (a n) z) ≤ 1 + CX := by
      unfold smc_E; simp only [← smc_linE]
      have : CH ^ 2 * (smc_Xc k * (1 + |K'|)) ≤ CX := by rw [hCX]; nlinarith [mul_nonneg (sq_nonneg CG) (mul_nonneg X0 (by positivity : 0 ≤ 1 + |K'|))]
      norm_num; exact mH.trans this
    have pl : ∀ g : F.Site (a n) → ℝ, smc_Po (F.lin (a n) g) := fun g => smc_PoL g
    have cross : |∫ χ, F.lin (a n) (smc_w3 F H (a n)) χ * F.lin (a n) (smc_w3 F G (a n)) χ ∂F.law (a n) (t n)| ≤ CX := by
      refine abs_integral_le_integral_abs.trans ((integral_mono (((pl _).mul (pl _)).abs.intN A) ((((pl (smc_w3 F H (a n))).pow 2).add ((pl (smc_w3 F G (a n))).pow 2)).intN A) fun χ => ?_).trans ?_)
      · dsimp only; rw [abs_mul]
        nlinarith [sq_abs (F.lin (a n) (smc_w3 F H (a n)) χ), sq_abs (F.lin (a n) (smc_w3 F G (a n)) χ), sq_nonneg (|F.lin (a n) (smc_w3 F H (a n)) χ| - |F.lin (a n) (smc_w3 F G (a n)) χ|), sq_nonneg (F.lin (a n) (smc_w3 F H (a n)) χ), sq_nonneg (F.lin (a n) (smc_w3 F G (a n)) χ)]
      · rw [integral_add (((pl _).pow 2).intN A) (((pl _).pow 2).intN A)]
        refine (add_le_add mH mG).trans (le_of_eq (by rw [hCX]; ring))
    have s' := s.trans (mul_le_mul_of_nonneg_left XE δ0.le)
    have eδ : ε / (4 * (1 + CX)) * (1 + CX) = ε / 4 := by field_simp
    rw [eδ] at s'
    have c' : |(2 * F.tau (a n) (t n) - 2 * τ) * ∫ χ, F.lin (a n) (smc_w3 F H (a n)) χ * F.lin (a n) (smc_w3 F G (a n)) χ ∂F.law (a n) (t n)| < ε / 4 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left cross (abs_nonneg _)).trans_lt hs
    have hI : |_ - _| < ε / 4 := hI
    simp only [← pow_two] at m
    rw [Real.dist_eq]
    rw [abs_le] at m s'
    rw [abs_lt] at c' hI ⊢
    constructor <;> linarith [m.1, m.2, s'.1, s'.2, c'.1, c'.2, hI.1, hI.2]
  refine (rl.mul key).congr' ?_
  filter_upwards [ha'.eventually (sm_ev B)] with n ev
  have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  unfold smc_ys
  rw [mul_pow, inv_pow, Real.sq_sqrt r0.le, mul_inv_cancel_left₀ r0.ne']
end RealTime.Mass.N
