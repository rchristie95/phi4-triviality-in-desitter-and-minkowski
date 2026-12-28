import FixedCoupling.RgSmGl1

/-!
# Glue, part 2: Props A, M0, M1 give `sh_Geo` and `sh_SDFacts` for the family
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} (B : sm_Base F)
include B

/-- `cg = 8π²/(9 r²)`. -/
noncomputable def sm_cg (r : ℝ) : ℝ := 8 * Real.pi ^ 2 / 9 / r ^ 2

/-- `S/r_a ≥ 1` on the path. -/
lemma sm_low {K : ℝ} (hK : 0 < K) (A : sm_Av F K) : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → 1 ≤ F.S a t / F.ra a := by
  obtain ⟨ε, e0, hε⟩ := sm_key B hK A
  have v : (4 : ℝ) < bx_vv := by unfold bx_vv; nlinarith [Real.pi_gt_three]
  filter_upwards [sm_ev B, hε, e0.eventually (gt_mem_nhds one_pos)] with a ⟨a0, l1, r1, r2, z0, G0⟩ ⟨ε0, h⟩ he t ht
  have r0 : 0 < F.ra a := by linarith
  have X0 : 0 ≤ F.S a t / F.ra a := div_nonneg (sm_S_nn _ _) r0.le
  have τ : 0 ≤ F.tau a t := by unfold sm_Fam.tau; have := ht.1.1; positivity
  have k := (abs_le.1 (h t ht)).1
  have : F.tau a t * (F.S a t / F.ra a) ≥ 0 := mul_nonneg τ X0
  by_contra hn
  push Not at hn
  nlinarith

theorem sm_geo {t1 : ℝ → ℝ} (p : ∀ᶠ a in 𝓝[>] 0, 0 < t1 a) (τ : Tendsto (fun a => F.tau a (t1 a)) (𝓝[>] 0) (𝓝 1)) : sh_Geo (F.T t1) F.pw where
  side := ⟨F.L, by
    filter_upwards [B.side] with a h
    have e : a * ((F.T t1).n a : ℝ) = F.side a := by show a * ((F.L ^ F.N a : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact h⟩
  zs := B.zs
  u := Eventually.of_forall fun a x => ⟨zero_le_one, le_rfl, fun _ => rfl⟩
  w := ⟨1, 1, one_pos, by
    filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩ x
    have l0 : 0 < bx_LL a := by linarith
    have q : 0 < F.zs a * (bx_LL a ^ (2 * F.pw))⁻¹ := by positivity
    show 0 ≤ F.w a x ∧ F.w a x ≤ 1 * F.zs a * _ ∧ (F.nr a x ≤ _ → F.w a x = 0) ∧ (_ ≤ F.nr a x → 1 * F.zs a * _ ≤ F.w a x)
    unfold sm_Fam.w
    rw [one_mul]
    have n0 : 0 ≤ min 1 (max 0 (2 * F.nr a x / bx_LL a ^ F.pw - 2)) := le_min zero_le_one (le_max_left _ _)
    refine ⟨mul_nonneg q.le n0, mul_le_of_le_one_right q.le (min_le_left _ _), fun h => ?_, fun h => ?_⟩
    · have : 2 * F.nr a x / bx_LL a ^ F.pw - 2 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ (by positivity)]; linarith
      rw [max_eq_left this, min_eq_right zero_le_one, mul_zero]
    · have : 1 ≤ 2 * F.nr a x / bx_LL a ^ F.pw - 2 := by rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
      rw [min_eq_left (this.trans (le_max_right _ _)), mul_one]⟩
  t1 := p
  tau := τ
  two := by have := B.pw; omega

omit B in
/-- `⟨Y^{2m}⟩ = λ^m ⟨X'^{2m}⟩`. -/
lemma sm_Ym {cg a t : ℝ} (r0 : 0 < F.ra a) (m : ℕ) : let s := (F.T 0).sys F.l F.νc a t
    ∫ o, sh_yS cg a s o ^ (2 * m) ∂s.P = (((cg / bx_LL a) ^ (1 / 4 : ℝ) / bx_vv) ^ 2 * F.ra a) ^ m * F.Mo a t m := by
  intro s
  unfold sm_Fam.Mo sh_yS
  simp only [mul_pow _ _ (2 * m)]
  rw [integral_const_mul, mul_pow, ← pow_mul]
  field_simp
  rfl

omit B in
/-- The algebra of `avg`. -/
lemma sm_alg {v L G c ra cg lam M0 M1 M2 X e1 e2 N C1 C2 K : ℝ} (n : ℕ) (v0 : 0 < v) (l0 : 0 < L) (lam0 : 0 < lam) (e : lam ^ 2 = cg / L * ra ^ 2 / v ^ 4) (hX : 1 ≤ X)
    (e1p : 0 ≤ e1) (C10 : 0 ≤ C1) (h : |c * M1 + G / v ^ 2 * M2 - N * v * M0| ≤ C1 * e1 * (5 * X) ^ n) (M20 : 0 ≤ M2) (h2 : M2 ≤ C2 * X ^ (n + 2)) (hK : X ^ 2 ≤ K * L) (C20 : 0 ≤ C2) (he : |cg * ra ^ 2 - G * L| ≤ e2) :
    |lam ^ (n + 2) * M2 + c / (v ^ 2 * lam) * (lam ^ (n + 1) * M1) - N / v * (lam ^ n * M0)| ≤ (C1 * 5 ^ n / v ^ 2 + C2 * K / v ^ 4) * (e1 + e2) * (lam * X) ^ n := by
  have e20 := (abs_nonneg _).trans he
  have K0 : 0 ≤ K := by by_contra hn; push Not at hn; nlinarith [sq_nonneg X, mul_neg_of_neg_of_pos hn l0]
  have E : lam ^ (n + 2) * M2 + c / (v ^ 2 * lam) * (lam ^ (n + 1) * M1) - N / v * (lam ^ n * M0) =
      lam ^ n * ((c * M1 + G / v ^ 2 * M2 - N * v * M0) / v ^ 2 + (cg * ra ^ 2 - G * L) / (L * v ^ 4) * M2) := by
    have : lam ^ (n + 2) = lam ^ n * (cg / L * ra ^ 2 / v ^ 4) := by rw [pow_add, e]
    rw [this, pow_succ]; field_simp; ring
  have ln : 0 < lam ^ n := by positivity
  rw [E, abs_mul, abs_of_pos ln]
  have a1 : |(c * M1 + G / v ^ 2 * M2 - N * v * M0) / v ^ 2| ≤ C1 * 5 ^ n / v ^ 2 * e1 * X ^ n := by
    rw [abs_div, abs_of_pos (by positivity : 0 < v ^ 2), div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_); rw [mul_pow]; field_simp
  have a2 : |(cg * ra ^ 2 - G * L) / (L * v ^ 4) * M2| ≤ C2 * K / v ^ 4 * e2 * X ^ n := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < L * v ^ 4), abs_of_nonneg M20]
    have : M2 ≤ C2 * (X ^ n * (K * L)) := h2.trans (by rw [pow_add]; gcongr)
    calc _ ≤ e2 / (L * v ^ 4) * (C2 * (X ^ n * (K * L))) := by gcongr
      _ = _ := by field_simp
  have k1 : 0 ≤ C1 * 5 ^ n / v ^ 2 * e2 * X ^ n := by positivity
  have k2 : 0 ≤ C2 * K / v ^ 4 * e1 * X ^ n := by positivity
  calc _ ≤ lam ^ n * (C1 * 5 ^ n / v ^ 2 * e1 * X ^ n + C2 * K / v ^ 4 * e2 * X ^ n) := by gcongr; exact (abs_add_le _ _).trans (add_le_add a1 a2)
    _ ≤ lam ^ n * ((C1 * 5 ^ n / v ^ 2 + C2 * K / v ^ 4) * (e1 + e2) * X ^ n) := by gcongr; linarith
    _ = _ := by rw [mul_pow]; ring

theorem sm_facts {K : ℝ} (hK : 0 < K) (H0 : sm_S0 F) (A : sm_Av F K) (M0 : sm_M0 F K) (M1 : sm_M1 F) :
    ∃ T : bx_Fam, sh_Geo T F.pw ∧ sh_SDFacts T F.l F.νc F.r (sm_cg F.r) K := by
  obtain ⟨t1, ht1, hτ⟩ := sm_hit B hK H0 A
  have rp : 0 < F.r := by linarith [B.r0.1]
  have cgp : 0 < sm_cg F.r := by unfold sm_cg; positivity
  have v := bx_vv_pos
  refine ⟨F.T t1, sm_geo B (ht1.mono fun a h => h.1) hτ, ?_⟩
  refine ⟨B.ra, ht1.mono fun a h t ht => (h.2.2 t ht).2, ht1.mono fun a h => h.2.1, Eventually.of_forall fun a t => bx_torP_prob B.l0 _, ?_, ?_, ?_⟩
  · obtain ⟨c, -, hc⟩ := id A
    refine ⟨fun a => bx_LL a ^ (-(1 / 200) : ℝ) + |sm_cg F.r * F.ra a ^ 2 - F.G a * bx_LL a|,
      fun a t => c a t / (bx_vv ^ 2 * (((sm_cg F.r / bx_LL a) ^ (1 / 4 : ℝ) / bx_vv) ^ 2 * F.ra a)), ?_, fun m => ?_⟩
    · have := (sm_LLp (c := 1 / 200) (by norm_num)).add (((B.ra.pow 2).const_mul (sm_cg F.r)).sub B.G).abs
      have e : sm_cg F.r * F.r ^ 2 - 8 * Real.pi ^ 2 / 9 = 0 := by unfold sm_cg; field_simp; ring
      rw [e, abs_zero, add_zero] at this
      exact this
    obtain ⟨C, hC⟩ := hc m
    refine ⟨|C| * 5 ^ m / bx_vv ^ 2 + (4 * (2 * (m + 2)).factorial) * (16 * K ^ 2) / bx_vv ^ 4, ?_⟩
    filter_upwards [sm_ev B, ht1, hC, sm_low B hK A] with a ⟨a0, l1, r1, r2, z0, G0⟩ h hC hl t ht
    have r0 : 0 < F.ra a := by linarith
    have l0 : 0 < bx_LL a := by linarith
    have P := h.2.2 t ht
    have hl := hl t P
    set X := F.S a t / F.ra a with hX
    have S1 : 1 + F.S a t ≤ 5 * X := by
      have : F.S a t = X * F.ra a := by rw [hX]; field_simp
      rw [this]; nlinarith
    have S0 := sm_S_nn (F := F) a t
    have Sp : 0 < F.S a t := by
      by_contra hn
      have : F.S a t = 0 := le_antisymm (not_lt.1 hn) S0
      rw [hX, this, zero_div] at hl; linarith
    have Y := fun k => sm_Ym (F := F) (cg := sm_cg F.r) (t := t) r0 k
    set lam := ((sm_cg F.r / bx_LL a) ^ (1 / 4 : ℝ) / bx_vv) ^ 2 * F.ra a with hlam
    have q0 : 0 < sm_cg F.r / bx_LL a := by positivity
    have lam0 : 0 < lam := by positivity
    have elam : lam ^ 2 = sm_cg F.r / bx_LL a * F.ra a ^ 2 / bx_vv ^ 4 := by
      have : ((sm_cg F.r / bx_LL a) ^ (1 / 4 : ℝ)) ^ 4 = sm_cg F.r / bx_LL a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; norm_num
      rw [hlam, mul_pow, ← pow_mul, div_pow, this]; ring
    have X2 : X ^ 2 ≤ 16 * K ^ 2 * bx_LL a := by
      have : X ≤ 4 * (K * √(bx_LL a)) := by
        rw [hX, div_le_iff₀ r0]
        have := P.2
        have w : 0 ≤ K * √(bx_LL a) := by positivity
        nlinarith
      calc X ^ 2 ≤ (4 * (K * √(bx_LL a))) ^ 2 := by gcongr
        _ = 16 * K ^ 2 * √(bx_LL a) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt l0.le]
    have R := sm_alg (e1 := bx_LL a ^ (-(1 / 200) : ℝ)) (C1 := |C|) (e2 := |sm_cg F.r * F.ra a ^ 2 - F.G a * bx_LL a|) (N := 2 * m + 1) m v l0 lam0 elam hl
      (by positivity) (abs_nonneg _) ((hC t P).trans (by gcongr; exact le_abs_self _)) (sm_Mo_nn r0.le (m + 2)) (sm_mom B a0 r0 le_rfl Sp (m + 2)) X2 (by positivity) le_rfl
    have e1 := Y 1
    rw [pow_one, sm_Mo1, ← hX] at e1
    rw [← e1, ← Y m, ← Y (m + 1), ← Y (m + 2)] at R
    exact R
  · intro h₀ s0 i0 i k h hh a t a0 ha ht hS
    refine M0 h₀ s0 i0 i k h hh a t a0 ha ?_ hS
    have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
    filter_upwards [ha'.eventually ht1] with n h
    exact h.2.2 _ (ht n)
  · intro τ h1 h₀ s0 k h hh a t a0 ha t0 hτ'
    refine M1 τ h1 h₀ s0 k h hh a t a0 ha t0 hτ' ?_
    have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
    obtain ⟨ε, e0, hε⟩ := sm_key B hK A
    have hτ' : Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ) := hτ'
    set δ := (1 - τ) / 2 with hδ
    have δ0 : 0 < δ := by linarith
    have big := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 50 by norm_num)).comp sm_LL).comp ha'
    filter_upwards [ha'.eventually (sm_ev B), ha'.eventually ht1, ha'.eventually hε, (e0.comp ha').eventually (gt_mem_nhds (lt_min δ0 one_pos)),
      hτ'.eventually (gt_mem_nhds (show τ < 1 - δ by linarith)), (hτ.comp ha').eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)), big.eventually_ge_atTop (4 * ((bx_vv + 1) / δ))]
      with n ⟨_, l1, r1, r2, z0, G0⟩ h ⟨ε0, k⟩ he x1 x2 b
    have r0 : 0 < F.ra (a n) := by linarith
    have he : ε (a n) < min δ 1 := he
    have x2 : 1 - δ < F.tau (a n) (t1 (a n)) := x2
    have b : 4 * ((bx_vv + 1) / δ) ≤ bx_LL (a n) ^ (1 / 50 : ℝ) := b
    have le : t n ≤ t1 (a n) := by
      by_contra hn
      push Not at hn
      have : F.tau (a n) (t1 (a n)) ≤ F.tau (a n) (t n) := by unfold sm_Fam.tau; gcongr
      linarith
    have k := (abs_le.1 (k _ (h.2.2 _ ⟨t0 n, le⟩))).2
    set X := F.S (a n) (t n) / F.ra (a n) with hX
    have X0 : 0 ≤ X := div_nonneg (sm_S_nn _ _) r0.le
    have e1 := lt_of_lt_of_le he (min_le_left _ _)
    have e2 := lt_of_lt_of_le he (min_le_right _ _)
    have X1 : X ≤ (bx_vv + 1) / δ := by
      rw [le_div_iff₀ δ0]
      have y1 : 0 ≤ (1 - δ - F.tau (a n) (t n)) * X := mul_nonneg (by linarith) X0
      have y2 : ε (a n) * X ≤ δ * X := by gcongr
      nlinarith
    have : F.S (a n) (t n) = X * F.ra (a n) := by rw [hX]; field_simp
    refine le_trans ?_ b
    rw [this]; nlinarith
end Rg
