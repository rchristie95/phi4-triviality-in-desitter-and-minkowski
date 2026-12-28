import FixedCoupling.RgSmcC58
import FixedCoupling.RgSmcC59
/-!
# The other modes, part C60: products of forms of the spins against the coarse field
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- The form of the spins. -/
noncomputable def smc_ys (F : sm_Fam) (a : ℝ) (f : F.Site a → ℝ) (ω : F.Fld a) : ℝ := (√(F.ra a))⁻¹ * F.lin a f ω

lemma smc_xj (Lw : smb_Law F a t) (g : F.Site a → ℝ) (n : ℕ) : ∫ χ, F.lin a g χ ^ n ∂F.law a t = ∫ o, smc_jl F a (F.kf a (fun x => a ^ 3 * g x)) (fun x => a ^ 3 * g x) o ^ n ∂smc_jP F a t := by
  have mg : Measurable fun o : F.Fld a × EuclideanSpace ℝ (F.Site a) => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 := by unfold Matrix.mulVec dotProduct; fun_prop
  have co : Continuous fun χ : F.Fld a => F.lin a g χ ^ n := ((smc_PoL g).pow n).1
  rw [Lw, integral_map mg.aemeasurable co.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  congr 1
  rw [smc_linE]
  unfold smc_jl sm_Fam.kf
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring

lemma smc_yj (B : sm_Base F) (g : F.Site a → ℝ) (n : ℕ) : ∫ ω, smc_ys F a g ω ^ n ∂F.mu a t = ∫ o, smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) o ^ n ∂smc_jP F a t := by
  have p1 := (sm_mu_new B a t).prob
  have p2 : IsProbabilityMeasure (st_P (F.DD a)) := (nw_wick_gauss (F.DD a)).prob
  have e : ∀ o : F.Fld a × EuclideanSpace ℝ (F.Site a), smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) o ^ n = smc_ys F a g o.1 ^ n * (1 : ℝ) := fun o => by
    rw [mul_one]; congr 1
    unfold smc_jl smc_ys; simp only [zero_mul, sum_const_zero, add_zero]
    rw [smc_linE, mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [e]
  unfold smc_jP
  have h := integral_prod_mul (μ := F.mu a t) (ν := st_P (F.DD a)) (fun f : F.Fld a => smc_ys F a g f ^ n) (fun _ => (1 : ℝ))
  rw [h, integral_const, probReal_univ, one_smul, mul_one]

/-- The constant. -/
noncomputable def smc_cn (i : ℕ) : ℝ := (2 * i + 2) * 2 ^ (2 * i + 1)
lemma smc_xy {v x w : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) (i n : ℕ) (hn : n ≤ 2 * i + 2) : |x ^ n - (x - v * w) ^ n| ≤ v * smc_cn i * (1 + w ^ (2 * (i + 1)) + x ^ (2 * (i + 1))) := by
  have ew : w ^ (2 * (i + 1)) = |w| ^ (2 * (i + 1)) := (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
  have ex : x ^ (2 * (i + 1)) = |x| ^ (2 * (i + 1)) := (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
  rw [ew, ex]
  have w0 := abs_nonneg w; have x0 := abs_nonneg x
  have c0 : 0 ≤ smc_cn i := by unfold smc_cn; positivity
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp; positivity
  set m := |x| + |w| with hm
  have m0 : 0 ≤ m := by positivity
  have h := abs_pow_sub_pow_le x (x - v * w) n
  have e1 : |x - (x - v * w)| = v * |w| := by rw [sub_sub_cancel, abs_mul, abs_of_nonneg v0]
  have mx : max |x| |x - v * w| ≤ m := max_le (by linarith) ((abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg v0]; nlinarith))
  have nn : (n : ℝ) ≤ 2 * i + 2 := by exact_mod_cast hn
  have mp : m ^ n ≤ 1 + m ^ (2 * i + 2) := by
    rcases le_total m 1 with q | q
    · have := pow_le_one₀ (n := n) m0 q; have := pow_nonneg m0 (2 * i + 2); linarith
    · have := pow_le_pow_right₀ q hn; linarith
  have h2 : m ^ (2 * i + 2) ≤ 2 ^ (2 * i + 1) * (|x| ^ (2 * i + 2) + |w| ^ (2 * i + 2)) := add_pow_le x0 w0 _
  have p1 : (1 : ℝ) ≤ 2 ^ (2 * i + 1) := one_le_pow₀ (by norm_num)
  rw [e1] at h
  calc _ ≤ v * |w| * n * max |x| |x - v * w| ^ (n - 1) := h
    _ ≤ v * m * n * m ^ (n - 1) := by gcongr; linarith
    _ = v * n * m ^ n := by obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩; rw [Nat.add_sub_cancel, pow_succ]; ring
    _ ≤ v * (2 * i + 2) * (2 ^ (2 * i + 1) * (1 + |w| ^ (2 * i + 2) + |x| ^ (2 * i + 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left nn v0) (by linarith) (by positivity) (by positivity)
    _ = _ := by unfold smc_cn; rw [show 2 * (i + 1) = 2 * i + 2 by ring]; ring

lemma smc_Yv (F : sm_Fam) (B : sm_Base F) (Cz : ℝ) {v : ℝ} (v0 : 0 < v) : ∀ᶠ a : ℝ in 𝓝[>] 0, Cz / smb_y a ^ 102 ≤ v := by
  filter_upwards [smb_y_top.eventually_ge_atTop (|Cz| / v + 1)] with a h
  have q : 0 ≤ |Cz| / v := by positivity
  have y1 : 1 ≤ smb_y a := by linarith
  have : smb_y a ≤ smb_y a ^ 102 := le_self_pow₀ y1 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h2 : |Cz| / v ≤ smb_y a ^ 102 := by linarith
  rw [div_le_iff₀ v0] at h2
  linarith [le_abs_self Cz]

lemma smc_al1 {I X d : ℝ} (h : I ≤ d) (X0 : 0 ≤ X) (d0 : 0 ≤ d) : 1 + I + X ≤ (1 + d) * (1 + X) := by nlinarith [mul_nonneg d0 X0]

theorem smc_t1 (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (Hd : sm_dec F K) (i : ℕ) {c : ℝ} (c0 : 0 ≤ c) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ g, smc_slo F a c g → ∀ n ≤ 2 * i + 2,
    |∫ χ, F.lin a g χ ^ n ∂F.law a t - ∫ ω, smc_ys F a g ω ^ n ∂F.mu a t| ≤ ε * smc_E F a t i fun z => a ^ 3 * g z := by
  obtain ⟨K0, k, _, hY⟩ := smc_Yy_ev B D HD Hd
  obtain ⟨Cz, Cz0, hz⟩ := smc_ZVf F K0 k
  set dd := ((2 * (i + 1) - 1)‼ : ℝ) with hdd
  have dd0 : 0 ≤ dd := by positivity
  have cn0 : 0 < smc_cn i := by unfold smc_cn; positivity
  obtain ⟨v, hv⟩ : ∃ v, v = min 1 (ε / (smc_cn i * (1 + dd))) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv]; exact min_le_left _ _
  have v2 : v * (smc_cn i * (1 + dd)) ≤ ε := by rw [← le_div_iff₀ (by positivity), hv]; exact min_le_right _ _
  filter_upwards [hY 1 le_rfl, D.law, smc_Yv F B (c ^ 2 * Cz) (show 0 < v ^ 2 by positivity)] with a hY hl hy t ht g hg n hn
  have Y := hY t ht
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
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ jv0 (((hz Y c c0 g hg).trans (le_of_eq (mul_div_assoc _ _ _).symm)).trans hy) _) dd0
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

lemma smc_ysi (B : sm_Base F) (g : F.Site a → ℝ) (n : ℕ) : Integrable (fun ω => smc_ys F a g ω ^ n) (F.mu a t) := by
  have p1 := (sm_mu_new B a t).prob
  have p2 : IsProbabilityMeasure (st_P (F.DD a)) := (nw_wick_gauss (F.DD a)).prob
  have h := smc_jint (t := t) B (fun x => a ^ 3 * g x) (fun _ => 0) n
  have e : (fun o : F.Fld a × EuclideanSpace ℝ (F.Site a) => smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) o ^ n) = fun o => smc_ys F a g o.1 ^ n := funext fun o => by
    congr 1
    unfold smc_jl smc_ys; simp only [zero_mul, sum_const_zero, add_zero]
    rw [smc_linE, mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e] at h
  exact h.of_comp_fst (NeZero.ne _)

/-- All `f j` at once. -/
theorem smc_tP {ι : Type*} [Fintype ι] [DecidableEq ι] (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (Hd : sm_dec F K) (i : ℕ) (hn : Fintype.card ι ≤ 2 * i + 2) {c : ℝ} (c0 : 0 ≤ c) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ f : ι → F.Site a → ℝ, (∀ j, smc_slo F a c (f j)) →
    |∫ χ, ∏ j, F.lin a (f j) χ ∂F.law a t - ∫ ω, ∏ j, smc_ys F a (f j) ω ∂F.mu a t| ≤ ε * smc_BB F a t i f := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  set n := Fintype.card ι with hnd
  set De := ((n + 1 : ℕ) : ℝ) ^ (2 * i + 1) with hDe
  have De0 : 0 < De := by positivity
  filter_upwards [hA, smc_t1 B D HD Hd i (c := n * c) (by positivity) (show 0 < ε / (2 ^ n * De) by positivity), self_mem_nhdsWithin] with a hA hm a0 t ht f hf
  have a0 : 0 < a := a0
  have A := hA t ht.1
  have := A.pr
  have h := fun s : Finset ι => hm t ht (fun y => ∑ j ∈ s, f j y) (smc_sl_mono (smc_sl_sum s fun j _ => hf j) (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) c0) a0) n hn
  have ly : ∀ (s : Finset ι) (ω : F.Fld a), smc_ys F a (fun y => ∑ j ∈ s, f j y) ω = ∑ j ∈ s, smc_ys F a (f j) ω := fun s ω => by unfold smc_ys; rw [smc_lin_sum, mul_sum]
  have iy := fun s : Finset ι => smc_ysi (t := t) B (fun y => ∑ j ∈ s, f j y) n
  simp only [smc_lin_sum, ly] at h iy
  have pS := fun s : Finset ι => smc_Po.sum s fun j _ => smc_PoL (F := F) (f j)
  have e1 := smc_polI (P := F.law a t) (fun j => F.lin a (f j)) (fun _ => 1) fun s => by simp only [mul_one]; exact ((pS s).pow _).int A
  have e2 := smc_polI (P := F.mu a t) (fun j => smc_ys F a (f j)) (fun _ => 1) fun s => by simp only [mul_one]; exact iy s
  simp only [mul_one] at e1 e2
  have key := smc_polA (k := n) (N := n) (M := ε / 2 ^ n * smc_BB F a t i f) _ (∫ χ, ∏ j, F.lin a (f j) χ ∂F.law a t - ∫ ω, ∏ j, smc_ys F a (f j) ω ∂F.mu a t) (by
    rw [mul_sub, ← e1, ← e2, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => mul_sub _ _ _) fun s => (h s).trans (by
      calc _ ≤ ε / (2 ^ n * De) * (De * smc_BB F a t i f) := mul_le_mul_of_nonneg_left (smc_Esum A i f s) (by positivity)
        _ = _ := by field_simp)
  refine key.trans (le_of_eq ?_)
  rw [← hnd]; field_simp
end Rg
