import RealTime.GapConf
import RealTime.GapSeqB

/-!
# From the spacings `1/L` to real spacings

`real_scale`: if the smeared fields at the scales `L_n = ⌊1/a_n⌋` are nearly Gaussian, the same holds for the spacings `a_n`, for any models whose second moments are bounded by a kernel `S_n(x - y)`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

theorem real_scale {J : ℕ → ℝ} (Jp : ∀ n, 0 < J n) {S : ℕ → Z4 → ℝ} (S0 : ∀ n x, 0 ≤ S n x) {ζ : ℕ → ℝ} (zp : ∀ᶠ n in atTop, 0 < ζ n) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
    {N : ℕ → ℝ} (Np : ∀ n, 0 < N n) {r2 : ℝ} (sl : Tendsto (fun n => J n * a n ^ 6 * N n / ζ n) atTop (𝓝 r2)) {σ : ℕ → ProbabilityMeasure (Site → ℝ)}
    (I : ∀ n (s : Finset Z4) (w : Z4 → ℝ), MemLp (lin s w) 2 (σ n : Measure Cfg))
    (dom : ∀ n (s : Finset Z4) (w v : Z4 → ℝ), (∀ x, |w x| ≤ v x) → ∫ φ, lin s w φ ^ 2 ∂(σ n : Measure Cfg) ≤ 4 * ∑ x ∈ s, ∑ y ∈ s, v x * v y * S n (x - y))
    (D : ∀ R : ℝ, ∃ I0 : ℝ, Tendsto (fun n => J n * a n ^ 6 * nur (S n) (a n) (cub R) (cub R) / ζ n) atTop (𝓝 I0))
    {F : Test} {C : ℝ} (hC : ∀ᶠ n in atTop, ∫ φ, TT (N n) ⌊1 / a n⌋₊ F φ ^ 2 ∂(σ n : Measure Cfg) ≤ C)
    (b : ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TT (N n) ⌊1 / a n⌋₊ F φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TT (N n) ⌊1 / a n⌋₊ F φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0)) :
    (∃ C, ∀ᶠ n in atTop, ∫ φ, (chi (J n) (a n) F φ / √(ζ n)) ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * (chi (J n) (a n) F φ / √(ζ n)) : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, (chi (J n) (a n) F φ / √(ζ n)) ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  classical
  set L : ℕ → ℕ := fun n => ⌊1 / a n⌋₊ with hL
  have ia : Tendsto (fun n => 1 / a n) atTop atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  have Lt : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp ia
  have L1 : ∀ᶠ n in atTop, 1 ≤ L n := Lt.eventually_ge_atTop 1
  have aL : Tendsto (fun n => a n * L n) atTop (𝓝 1) := by
    have low : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by simpa using a0.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (1 / a n)) (ap n)
      rw [mul_one_div_cancel (ap n).ne'] at this
      change 1 - a n ≤ a n * (⌊1 / a n⌋₊ : ℝ); linarith
    · have := mul_le_mul_of_nonneg_left (Nat.floor_le (by have := ap n; positivity : 0 ≤ 1 / a n)) (ap n).le
      rwa [mul_one_div_cancel (ap n).ne'] at this
  -- a cube for the supports
  obtain ⟨R, R0, f0, -⟩ := test_sup F
  have FV : ∀ n, ∃ V : Finset Z4, ∀ x ∉ V, 2 * R + 2 ≤ ‖ptr (a n) x‖ := fun n => ptr_fin (ap n) _
  choose V hV using FV
  have cz : ∀ n, ∀ x ∉ V n, cub (2 * R) (ptr (a n) x) = 0 := fun n x hx => by rw [cub_eq]; exact max_eq_left ((min_le_right _ _).trans (by linarith [hV n x hx]))
  have rel : ∀ n, 1 ≤ L n → ∀ x : Z4, Flat.pt (L n) x = (a n * L n)⁻¹ • ptr (a n) x := fun n hn x => by
    have l : (L n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ L n := by exact_mod_cast hn
                                 linarith
    have := (ap n).ne'
    ext i; simp only [Flat.pt, ptr, Pi.smul_apply, smul_eq_mul]; field_simp
  have nr : ∀ᶠ n in atTop, 1 ≤ L n ∧ 1 / 2 < a n * L n ∧ a n * L n ≤ 1 := by
    filter_upwards [L1, aL.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with n h1 h2
    refine ⟨h1, h2, ?_⟩
    have := mul_le_mul_of_nonneg_left (Nat.floor_le (by have := ap n; positivity : 0 ≤ 1 / a n)) (ap n).le
    rwa [mul_one_div_cancel (ap n).ne'] at this
  have out : ∀ n, 1 ≤ L n → 1 / 2 < a n * L n → a n * L n ≤ 1 → ∀ x, 2 * R < ‖ptr (a n) x‖ → F (ptr (a n) x) = 0 ∧ F (Flat.pt (L n) x) = 0 := fun n h1 h2 h3 x hx => by
    refine ⟨f0 _ (by linarith), f0 _ ?_⟩
    rw [rel n h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  -- the two fields in finite form
  set α : ℕ → ℝ := fun n => √(J n) * a n ^ 3 / √(ζ n) with hα
  set T : ℕ → Cfg → ℝ := fun n => TT (N n) (L n) F with hT
  have Tf : ∀ᶠ n in atTop, T n = lin (V n) fun x => (√(N n))⁻¹ * F (Flat.pt (L n) x) := by
    filter_upwards [nr] with n ⟨h1, h2, h3⟩
    ext φ
    change (∑' x : Site, F (Flat.pt (L n) x) * φ x) / √(N n) = _
    unfold lin
    rw [tsum_eq_sum (s := V n) fun x hx => by rw [(out n h1 h2 h3 x (by linarith [hV n x hx])).2, zero_mul], Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have Xf : ∀ᶠ n in atTop, ∀ φ, chi (J n) (a n) F φ / √(ζ n) = lin (V n) (fun x => α n * F (ptr (a n) x)) φ := by
    filter_upwards [nr] with n ⟨h1, h2, h3⟩ φ
    rw [chi_fin F (V := V n) fun x hx => (out n h1 h2 h3 x (by linarith [hV n x hx])).1]
    unfold lin
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by simp only [hα]; ring
  -- the ratio of the units
  have rr : Tendsto (fun n => α n * √(N n)) atTop (𝓝 √r2) := by
    refine ((Real.continuous_sqrt.tendsto _).comp sl).congr' ?_
    filter_upwards [zp] with n hz
    have an := ap n
    have := Np n
    have j := Jp n
    simp only [Function.comp_apply, hα]
    have e : J n * a n ^ 6 * N n / ζ n = (√(J n) * a n ^ 3 / √(ζ n) * √(N n)) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt j.le, Real.sq_sqrt this.le, Real.sq_sqrt hz.le]
      field_simp
    rw [e, Real.sqrt_sq (by positivity)]
  -- the dominating covariance
  obtain ⟨I0, D⟩ := D (2 * R)
  have Dd : ∀ᶠ n in atTop, α n ^ 2 * ∑ x ∈ V n, ∑ y ∈ V n, cub (2 * R) (ptr (a n) x) * cub (2 * R) (ptr (a n) y) * S n (x - y) ≤ I0 + 1 := by
    filter_upwards [D.eventually_lt_const (lt_add_one I0), zp] with n hn hz
    refine le_of_eq_of_le ?_ hn.le
    rw [nur_sum (cz n) (cz n)]
    simp only [hα]
    rw [div_pow, mul_pow, Real.sq_sqrt (Jp n).le, Real.sq_sqrt hz.le]
    field_simp
  have I00 : 0 ≤ I0 := ge_of_tendsto D (by
    filter_upwards [zp] with n hz
    have := ap n
    have := Jp n
    exact div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg (mul_nonneg (cub_nonneg _ _) (cub_nonneg _ _)) (S0 _ _))) hz.le)
  -- the first difference
  have Q1 : Tendsto (fun n => ∫ φ, lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ ^ 2 ∂(σ n : Measure Cfg)) atTop (𝓝 0) := by
    have uc : UniformContinuous F := F.hasCompactSupport.uniformContinuous_of_continuous F.continuous
    refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
    set e := min 1 (ε / (8 * (I0 + 1))) with he
    have e0 : 0 < e := lt_min one_pos (by positivity)
    have e1 : 4 * (e ^ 2 * (I0 + 1)) < ε := by
      have h1 : e ≤ 1 := min_le_left _ _
      have h2 : e ≤ ε / (8 * (I0 + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : e ^ 2 * (I0 + 1) ≤ e * (I0 + 1) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      linarith
    obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.1 uc e e0
    have ev : ∀ᶠ n in atTop, |(a n * L n)⁻¹ - 1| * (2 * R) < δ := by
      have := ((aL.inv₀ one_ne_zero).sub_const 1).abs.mul_const (2 * R)
      rw [inv_one, sub_self, abs_zero, zero_mul] at this
      exact this.eventually_lt_const δ0
    obtain ⟨N₀, hN⟩ := eventually_atTop.1 (nr.and (ev.and (Dd.and zp)))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hN n hn.le
    have an := ap n
    have α0 : 0 ≤ α n := by simp only [hα]; positivity
    set w : Z4 → ℝ := fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x)) with hw
    set v : Z4 → ℝ := fun x => α n * e * cub (2 * R) (ptr (a n) x) with hv
    have v0 : ∀ x, 0 ≤ v x := fun x => mul_nonneg (mul_nonneg α0 e0.le) (cub_nonneg _ _)
    have wv : ∀ x, |w x| ≤ v x := fun x => by
      by_cases k : ‖ptr (a n) x‖ ≤ 2 * R
      · simp only [hw, hv]
        rw [abs_mul, abs_of_nonneg α0, cub_one k, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ α0
        have d : dist (ptr (a n) x) (Flat.pt (L n) x) < δ := by
          have : Flat.pt (L n) x - ptr (a n) x = ((a n * L n)⁻¹ - 1) • ptr (a n) x := by rw [rel n h1, sub_smul, one_smul]
          rw [dist_comm, dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans_lt h4
        exact (hδ d).le
      · obtain ⟨z1, z2⟩ := out n h1 h2 h3 x (not_le.1 k)
        simp only [hw]
        rw [z1, z2, sub_zero, mul_zero, abs_zero]; exact v0 x
    have B := dom n (V n) w v wv
    have B2 : ∑ x ∈ V n, ∑ y ∈ V n, v x * v y * S n (x - y) ≤ e ^ 2 * (I0 + 1) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (sq_nonneg e))
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [hv]; ring
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    linarith
  -- the perturbation
  have W0 : ∀ n, 0 ≤ ∫ φ, T n φ ^ 2 ∂(σ n : Measure Cfg) := fun n => integral_nonneg fun _ => sq_nonneg _
  have mT : ∀ᶠ n in atTop, MemLp (T n) 2 (σ n : Measure Cfg) := Tf.mono fun n h => by rw [h]; exact I _ _ _
  have mX : ∀ᶠ n in atTop, MemLp (fun φ => chi (J n) (a n) F φ / √(ζ n)) 2 (σ n : Measure Cfg) := Xf.mono fun n h => by simp only [h]; exact I _ _ _
  refine near_pert (T := fun n φ => √r2 * T n φ) (C := √r2 ^ 2 * C) mX (mT.mono fun n h => h.const_mul _) ?_ (fun u => ?_) ?_
  · filter_upwards [hC] with n h
    simp only [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · refine (b (u * √r2)).congr fun n => ?_
    simp only [mul_pow, integral_const_mul, mul_assoc]
    congr 4
    simp only [hT]
    ring
  · have up : Tendsto (fun n => 2 * (∫ φ, lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ ^ 2 ∂(σ n : Measure Cfg)) + 2 * ((α n * √(N n) - √r2) ^ 2 * C)) atTop (𝓝 0) := by
      have := (Q1.const_mul 2).add (((((rr.sub_const √r2).pow 2).mul_const C)).const_mul 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ up
    filter_upwards [Xf, Tf, mT, hC] with n h1 h2 h3 h4
    have s0 : √(N n) ≠ 0 := (Real.sqrt_pos.2 (Np n)).ne'
    have e : ∀ φ, chi (J n) (a n) F φ / √(ζ n) - √r2 * T n φ = lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ + (α n * √(N n) - √r2) * T n φ := fun φ => by
      have : lin (V n) (fun x => α n * F (ptr (a n) x)) φ = lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ + α n * √(N n) * lin (V n) (fun x => (√(N n))⁻¹ * F (Flat.pt (L n) x)) φ := by
        unfold lin
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by field_simp; ring
      rw [h1, h2, this]; ring
    have i1 := (I n (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x)))).integrable_sq
    have i2 := h3.integrable_sq
    simp only [e]
    calc _ ≤ ∫ φ, (2 * lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ ^ 2 + 2 * ((α n * √(N n) - √r2) ^ 2 * T n φ ^ 2)) ∂(σ n : Measure Cfg) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((i1.const_mul 2).add ((i2.const_mul _).const_mul 2)) (ae_of_all _ fun φ => ?_)
          dsimp only
          nlinarith [sq_nonneg (lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ - (α n * √(N n) - √r2) * T n φ)]
      _ ≤ _ := by
          rw [integral_add (i1.const_mul 2) ((i2.const_mul _).const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul]
          have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (α n * √(N n) - √r2))
          linarith

/-- Second moments of a state on `ℤ⁴`. -/
lemma flat_sq {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (fin : ∀ J x, SS ρ' J x ≠ ∞) {J : ℝ} (hJ : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (s : Finset Z4) (w : Z4 → ℝ) :
    MemLp (lin s w) 2 (μ : Measure Cfg) ∧ ∫ φ, lin s w φ ^ 2 ∂(μ : Measure Cfg) = ∑ x ∈ s, ∑ y ∈ s, w x * w y * GJ ρ' J.toNNReal (x - y) := by
  obtain ⟨B, hB⟩ := g.bdd J.toNNReal
  have lμ := lim_flat g hJ hμ
  refine ⟨(memLp_two_iff_integrable_sq (lin_loc s w).1.aestronglyMeasurable).2 (lim_int g.nice (below_fl _) hB lμ ((lin_loc s w).pow 2)), ?_⟩
  rw [← flat_two2 g.nice (fin _) hB lμ]
  exact integral_congr_ae (ae_of_all _ fun φ => sq _)

lemma flat_le {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (fin : ∀ J x, SS ρ' J x ≠ ∞) {J : ℝ} (hJ : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (s : Finset Z4) (w v : Z4 → ℝ) (hw : ∀ x, |w x| ≤ v x) :
    ∫ φ, lin s w φ ^ 2 ∂(μ : Measure Cfg) ≤ 4 * ∑ x ∈ s, ∑ y ∈ s, v x * v y * GJ ρ' J.toNNReal (x - y) := by
  rw [(flat_sq g fin hJ hμ s w).2]
  have G0 : ∀ x, 0 ≤ GJ ρ' J.toNNReal x := fun _ => ENNReal.toReal_nonneg
  have v0 : ∀ x, 0 ≤ v x := fun x => (abs_nonneg _).trans (hw x)
  have h : ∑ x ∈ s, ∑ y ∈ s, w x * w y * GJ ρ' J.toNNReal (x - y) ≤ ∑ x ∈ s, ∑ y ∈ s, v x * v y * GJ ρ' J.toNNReal (x - y) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul (hw x) (hw y) (abs_nonneg _) (v0 x))) (G0 _)
  have p : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, v x * v y * GJ ρ' J.toNNReal (x - y) := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (v0 x) (v0 y)) (G0 _)
  linarith

end RealTime.Gap
