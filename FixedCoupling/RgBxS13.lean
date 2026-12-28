import FixedCoupling.RgBxS12
import FixedCoupling.RgSh17
/-!
# Package B-b, part 13: comparison along sequences, and the three cases on the infinite lattice

`bxS_seq` : all mixed moments of the states and of the torus have the same limits.  `bxS_t1` : `t₁ ≤ (8/r) z_*`.  `bxS_below` : if `S ≤ C 𝖫^{1/2}` on the lattice, `t ≤ t₁`.
`bxS_lat1`, `bxS_lat2`, `bxS_lat3` : Cases 1, 2, 3 from the size of `S`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

/-- The moments of a system. -/
noncomputable def bxS_mm (s : bx_Sys) {m : ℕ} (h : Fin m → C(S4, ℝ)) : ℝ := ∫ o, (∏ i, s.fld (h i) o) ∂s.P

lemma bxS_mm_smul {s : bx_Sys} (lin : ∀ (c : ℝ) (h : C(S4, ℝ)) o, s.fld (c • h) o = c * s.fld h o) {m : ℕ} (c : ℝ) (h : Fin m → C(S4, ℝ)) : bxS_mm s (fun i => c • h i) = c ^ m * bxS_mm s h := by
  unfold bxS_mm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  simp only [lin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma bxS_lin_lat (a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) (c : ℝ) (h : C(S4, ℝ)) (φ : Site → ℝ) : (bx_latSys a σ).fld (c • h) φ = c * (bx_latSys a σ).fld h φ := by
  change a ^ 3 * sphField a (c • h) φ = c * (a ^ 3 * sphField a h φ)
  have : sphField a (c • h) φ = c * sphField a h φ := by
    unfold sphField
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by rw [smul_apply, smul_eq_mul]; ring
  rw [this]; ring

lemma bxS_lin_tor (T : bx_Fam) (g νc a t c : ℝ) (h : C(S4, ℝ)) (φ : (T.sys g νc a t).Ω) : (T.sys g νc a t).fld (c • h) φ = c * (T.sys g νc a t).fld h φ := by
  change bx_tfld a (c • h) φ = c * bx_tfld a h φ
  unfold bx_tfld
  rw [mul_left_comm c, Finset.mul_sum _ _ c]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [smul_apply, smul_eq_mul]; ring

lemma bxS_mm_S (s : bx_Sys) : s.S = bxS_mm s fun _ : Fin 2 => (1 : C(S4, ℝ)) := by
  unfold bx_Sys.S bxS_mm
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma bxS_mm_e (s : bx_Sys) {k m : ℕ} (e : ℕ) (d : ℝ) (h : Fin k → C(S4, ℝ)) (p : Fin m → Fin k) :
    ∫ o, (d * s.fld 1 o) ^ e * ∏ q, s.fld (h (p q)) o ∂s.P = d ^ e * bxS_mm s (Fin.append (fun _ : Fin e => (1 : C(S4, ℝ))) fun q => h (p q)) := by
  unfold bxS_mm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

section
variable {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1)
include hl hl4 hb

/-- **All moments up to the order `M` agree in the limit.** -/
theorem bxS_seq (M : ℕ) (Cz : ℝ) : ∃ q₁ : ℕ, ∀ q, q₁ ≤ q → ∀ T : bx_Fam, sh_Geo T q → ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
    (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → (∀ᶠ n in atTop, t n ≤ Cz * T.zs (a n)) →
    (∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ bx_LL (a n) ∨ (T.sys l (2 * b - 8) (a n) (t n)).S ≤ bx_LL (a n)) → ∀ m ≤ M, ∀ h : Fin m → C(S4, ℝ),
      Tendsto (fun n => bxS_mm (bx_latSys (a n) (σ n)) h - bxS_mm (T.sys l (2 * b - 8) (a n) (t n)) h) atTop (𝓝 0) := by
  obtain ⟨q₁, H⟩ := bxS_boxProp hl hl4 hb 1 1 M Cz
  refine ⟨q₁, fun q hq T G a t σ a0 ha t0 hσ ht hS m hm h => ?_⟩
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have hL := sh1_LL a0 ha
  obtain ⟨c, c1, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, ‖h i‖ ≤ c := ⟨1 + ∑ i, ‖h i‖, by positivity, fun i => by
    have := Finset.single_le_sum (f := fun i => ‖h i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i); linarith⟩
  have e : h = fun i => c • (c⁻¹ • h i) := funext fun i => by rw [smul_smul, mul_inv_cancel₀ c1.ne', one_smul]
  have h1 : ∀ i x, |(c⁻¹ • h i) x| ≤ 1 := fun i x => by
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 c1), inv_mul_le_iff₀ c1, mul_one]
    exact ((h i).norm_coe_le_norm x).trans (hc i)
  have z : Tendsto (fun n => c ^ m * (bx_LL (a n) ^ 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hL).const_mul (c ^ m)
    rw [mul_zero] at this
    exact this.congr fun n => by simp
  refine squeeze_zero_norm' ?_ z
  filter_upwards [ha'.eventually (H q hq T G), ht, hS] with n h2 h3 h4
  have k := h2 (t n) (σ n) (t0 n) h3 (hσ n) (by simpa only [pow_one] using h4) m hm (fun i => c⁻¹ • h i) h1
  rw [Real.norm_eq_abs, e, bxS_mm_smul (bxS_lin_lat _ _), bxS_mm_smul (bxS_lin_tor _ _ _ _ _), ← mul_sub, abs_mul, abs_of_pos (pow_pos c1 m)]
  exact mul_le_mul_of_nonneg_left k (pow_pos c1 m).le

omit hl hl4 hb in
/-- `t₁ ≤ (8/r) z_*`. -/
lemma bxS_t1 {T : bx_Fam} {q : ℕ} {g νc r cg K : ℝ} (r0 : 0 < r) (G : sh_Geo T q) (F : sh_SDFacts T g νc r cg K) :
    ∀ᶠ a in 𝓝[>] 0, 0 < T.zs a ∧ r / 2 < T.ra a ∧ T.t1 a ≤ 8 / r * T.zs a := by
  obtain ⟨c, C, c0, hz⟩ := G.zs
  filter_upwards [hz, bxS_LL.eventually_gt_atTop 0, F.ra.eventually (lt_mem_nhds (show r / 2 < r by linarith)), G.tau.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), G.t1] with a h1 h2 h3 h4 h5
  have z0 : 0 < T.zs a := lt_of_lt_of_le (by positivity) h1.1
  refine ⟨z0, h3, ?_⟩
  unfold bx_Fam.tau at h4
  rw [div_lt_iff₀ (by positivity)] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ r0]
  nlinarith

/-- **If `S ≤ C 𝖫^{1/2}` on the lattice, then `t ≤ t₁`** for a torus with `K > C`. -/
theorem bxS_below {r cg K C : ℝ} (r0 : 0 < r) (hK : C + 1 ≤ K) (K0 : 0 < K) {q : ℕ} {T : bx_Fam} (G : sh_Geo T q) (F : sh_SDFacts T l (2 * b - 8) r cg K)
    (B : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
      (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → (∀ᶠ n in atTop, t n ≤ 8 / r * T.zs (a n)) →
      (∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ bx_LL (a n) ∨ (T.sys l (2 * b - 8) (a n) (t n)).S ≤ bx_LL (a n)) →
      Tendsto (fun n => (bx_latSys (a n) (σ n)).S - (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 0))
    {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 ≤ t n) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (hS : ∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ C * √(bx_LL (a n))) : ∀ᶠ n in atTop, t n ≤ T.t1 (a n) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have hL := sh1_LL a0 ha
  have hl4' : 0 < l / 4 := by positivity
  -- states at `t₁`
  have ex : ∀ n, ∃ σ', bx_IsSt l b (a n) (max 0 (T.t1 (a n))) σ' := fun n => by
    obtain ⟨σ', h⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := (0, max 0 (T.t1 (a n)))) (a := a n) hl4' ⟨le_rfl, le_max_left _ _⟩
    exact ⟨σ', (phi_stateK hl4' fun x y => by have := siteK_cp 1 (max 0 (T.t1 (a n))) (a n) x y; simpa using this).2 h⟩
  choose σ' hσ' using ex
  have t1 := ha'.eventually (bxS_t1 r0 G F)
  have t1p := ha'.eventually G.t1
  have t1e := ha'.eventually F.t1e
  have big : ∀ᶠ n in atTop, K * √(bx_LL (a n)) ≤ bx_LL (a n) := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop K, hL.eventually_ge_atTop 0] with n h1 h2
    calc _ ≤ √(bx_LL (a n)) * √(bx_LL (a n)) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt h2
  have key := B a (fun n => max 0 (T.t1 (a n))) σ' a0 ha (fun n => le_max_left _ _) hσ' (by
    filter_upwards [t1, t1p] with n h1 h2
    rw [max_eq_right h2.le]; exact h1.2.2) (by
    filter_upwards [t1p, t1e, big] with n h1 h2 h3
    right
    rw [max_eq_right h1.le, h2]; exact h3)
  filter_upwards [key.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)), t1p, t1e, hS, ha.eventually (ge_mem_nhds one_pos), (Real.tendsto_sqrt_atTop.comp hL).eventually_gt_atTop 1] with n h1 h2 h3 h4 h5 h6
  by_contra k
  push Not at k
  have mo := bxS_S_mono hl (a0 n) h5 (le_max_left _ _) (by rw [max_eq_right h2.le]; exact k.le) (hσ' n) (hσ n)
  rw [max_eq_right h2.le, h3] at h1
  have h6 : 1 < √(bx_LL (a n)) := h6
  nlinarith
end
end Rg
