module

public import DSTriviality.NearIsing
public import DSTriviality.MassCont
public import DSTriviality.BridgeRight

/-!
# Two-point functions near criticality, for all `φ⁴` laws at once

`crit_one`: let `λ = 1` and `μ ≤ M₁`.  If the mass is lowered from `μ` to `μ'` and the coupling is raised from `J_c(μ)` to `J`, and `J ≤ (1 + ε) J_c(μ')`, then `J ⟨φ_0 φ_v⟩` grows by at most `δ`.
Here `ε` depends on `M₁`, `v` and `δ` only.  Near a finite `μ` laws are compared with `path_le`; for `μ → -∞` they are close to the Ising model (`near_ising`).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current GS
open Spin (G gV ising ising_law Law gInf)

/-- The law with `λ = 1`. -/
noncomputable abbrev N1 (m : ℝ) : Measure ℝ := nphi 1 m

lemma GJ_nonneg (ρ : Measure ℝ) (J : ℝ≥0) (v : Z4) : 0 ≤ GJ ρ J v := ENNReal.toReal_nonneg

lemma GJ_monoJ {l : ℝ} (hl : 0 < l) (m : ℝ) {J J' : ℝ≥0} (h : J ≤ J') (v : Z4) : GJ (nphi l m) J v ≤ GJ (nphi l m) J' v :=
  ENNReal.toReal_mono (fin_phi hl _ _ _) (SS_le (nphi_law hl) h v)

/-- Comparison of two laws. -/
lemma cmp {M σ : ℝ} (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * 1) {m m' : ℝ} (hm : |m| ≤ M) (hm' : |m'| ≤ M) (h1 : 2 / σ * |m' - m| ≤ 1) (J : ℝ≥0) (v : Z4) :
    GJ (N1 m) J v ≤ Real.exp (2 / σ * |m' - m|) * GJ (N1 m') ((1 + 2 / σ * |m' - m|).toNNReal * J) v := by
  have c0 : 0 ≤ 2 / σ * |m' - m| := by positivity
  have top := fin_phi one_pos m' ((1 + 2 / σ * |m' - m|).toNNReal * J) v
  have e : ∀ x : ℝ≥0∞, x ≠ ∞ → SS (N1 m) J v ≤ ENNReal.ofReal (Real.exp (2 / σ * |m' - m|)) * x → GJ (N1 m) J v ≤ Real.exp (2 / σ * |m' - m|) * x.toReal := fun x hx h => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  refine e _ top ?_
  rcases le_total m m' with g | g
  · rw [abs_of_nonneg (sub_nonneg.2 g)] at *
    have := SS_path one_pos (m := m) (t := m' - m) s0 hs (sub_nonneg.2 g) h1 hm (by rwa [add_sub_cancel]) (J := J) (J' := (1 + 2 / σ * (m' - m)).toNNReal * J)
      (by push_cast; rw [Real.coe_toNNReal _ (by linarith)]) v
    rwa [add_sub_cancel] at this
  · refine (SS_mass one_pos g J v).trans ((SS_le (J' := (1 + 2 / σ * |m' - m|).toNNReal * J) (nphi_law one_pos) ?_ v).trans ?_)
    · refine le_mul_of_one_le_left zero_le ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; push_cast; linarith
    · refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp c0)

/-- The two-point function is continuous in the coupling at the critical one. -/
lemma GJ_crit (m : ℝ) (v : Z4) : ContinuousAt (fun J => GJ (N1 m) J v) (Jc (N1 m)) := by
  have h := phi_right one_pos m v
  have e : ∀ J, Phi4.phG0 1 m J v = (SS (N1 m) J v).toReal := fun J => by unfold Phi4.phG0; rw [phG_SS]
  simp only [e] at h
  exact both_J (nphi_law one_pos) (lieb_phi one_pos m) (fin_phi one_pos m) (bdd_phi one_pos m) h

section lim
variable {α : Type*} {F : Filter α} {m : α → ℝ} {J : α → ℝ≥0}

/-- **Continuity in both parameters at the critical point.** -/
theorem near_phi {m₀ : ℝ} (hm : Tendsto m F (𝓝 m₀)) (hJ : Tendsto J F (𝓝 (Jc (N1 m₀)))) (v : Z4) : Tendsto (fun n => GJ (N1 (m n)) (J n) v) F (𝓝 (GJ (N1 m₀) (Jc (N1 m₀)) v)) := by
  obtain ⟨σ, s0, hs⟩ := sig_ex one_pos (M := |m₀| + 1) (by positivity)
  set d : α → ℝ := fun n => 2 / σ * |m₀ - m n| with hd
  have td : Tendsto d F (𝓝 0) := by
    have : Tendsto (fun n => 2 / σ * |m₀ - m n|) F (𝓝 (2 / σ * |m₀ - m₀|)) := ((hm.const_sub m₀).abs).const_mul _
    simpa using this
  have d0 : ∀ n, 0 ≤ d n := fun n => by positivity
  have te : Tendsto (fun n => Real.exp (d n)) F (𝓝 1) := by have := (Real.continuous_exp.tendsto 0).comp td; rwa [Real.exp_zero] at this
  set q : α → ℝ≥0 := fun n => (1 + d n).toNNReal with hq
  have tq : Tendsto q F (𝓝 1) := by
    have := (continuous_real_toNNReal.tendsto _).comp (td.const_add 1)
    rwa [add_zero, Real.toNNReal_one] at this
  have q1 : ∀ n, q n ≠ 0 := fun n => (Real.toNNReal_pos.2 (by have := d0 n; linarith)).ne'
  have c := GJ_crit m₀ v
  have up : Tendsto (fun n => Real.exp (d n) * GJ (N1 m₀) (q n * J n) v) F (𝓝 (GJ (N1 m₀) (Jc (N1 m₀)) v)) := by
    have : Tendsto (fun n => q n * J n) F (𝓝 (Jc (N1 m₀))) := by simpa using tq.mul hJ
    simpa using te.mul (c.tendsto.comp this)
  have lo : Tendsto (fun n => (Real.exp (d n))⁻¹ * GJ (N1 m₀) ((q n)⁻¹ * J n) v) F (𝓝 (GJ (N1 m₀) (Jc (N1 m₀)) v)) := by
    have : Tendsto (fun n => (q n)⁻¹ * J n) F (𝓝 (Jc (N1 m₀))) := by simpa using (tq.inv₀ one_ne_zero).mul hJ
    simpa using (te.inv₀ one_ne_zero).mul (c.tendsto.comp this)
  have ev : ∀ᶠ n in F, |m n| ≤ |m₀| + 1 ∧ d n ≤ 1 := by
    refine (hm.abs.eventually (ge_mem_nhds (by linarith))).and (td.eventually (ge_mem_nhds one_pos))
  have m1 : |m₀| ≤ |m₀| + 1 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [ev] with n ⟨h1, h2⟩
    have k := cmp s0 hs (m := m₀) (m' := m n) m1 h1 (by rw [abs_sub_comm]; exact h2) ((q n)⁻¹ * J n) v
    rw [abs_sub_comm (m n) m₀] at k
    change _ ≤ Real.exp (d n) * GJ (N1 (m n)) (q n * ((q n)⁻¹ * J n)) v at k
    rw [mul_inv_cancel_left₀ (q1 n)] at k
    rwa [inv_mul_le_iff₀ (Real.exp_pos _)]
  · filter_upwards [ev] with n ⟨h1, h2⟩
    exact cmp s0 hs h1 m1 h2 (J n) v

/-- Scaling to wells at `± 1`. -/
lemma to_W {m : ℝ} (hm : m < 0) (J : ℝ≥0) (v : Z4) : ∃ c : ℝ≥0, 0 < c ∧ (c : ℝ) = -m / 4 ∧ Jc (W (m ^ 2 / 16)) = c * Jc (N1 m) ∧ J * GJ (N1 m) J v = (c * J : ℝ≥0) * GJ (W (m ^ 2 / 16)) (c * J) v := by
  have p : 0 < -m / 4 := by linarith
  set k := √(-m / 4) with hk
  have k0 : 0 < k := Real.sqrt_pos.2 p
  have k2 : k ^ 2 = -m / 4 := Real.sq_sqrt p.le
  have e : nphi (k ^ 4 * 1) (k ^ 2 * m) = W (m ^ 2 / 16) := by
    have : k ^ 4 = m ^ 2 / 16 := by rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, k2]; ring
    rw [this, k2]; unfold W; congr 1 <;> ring
  refine ⟨⟨-m / 4, p.le⟩, p, rfl, ?_, ?_⟩
  · have := Jc_dil one_pos k0 m
    rw [e, k2] at this
    exact NNReal.coe_injective (by push_cast; exact this)
  · have := SS_dil one_pos k0 m (J := J) (J' := ⟨-m / 4, p.le⟩ * J) (by push_cast; rw [k2]; rfl) v
    rw [e, k2] at this
    unfold GJ
    rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.le]
    push_cast
    change (J : ℝ) * (-m / 4 * _) = -m / 4 * J * _
    ring

/-- The parameter of the wells tends to infinity. -/
lemma to_top (hm : Tendsto m F atBot) : Tendsto (fun n => m n ^ 2 / 16) F atTop := by
  have : Tendsto (fun n => (-m n) ^ 2 / 16) F atTop := ((tendsto_pow_atTop two_ne_zero).comp (tendsto_neg_atBot_atTop.comp hm)).atTop_div_const (by norm_num)
  simpa using this

/-- **The limit of deep wells**, at the critical coupling or slightly above it. -/
theorem near_inf (hm : Tendsto m F atBot) (h1 : ∀ᶠ n in F, Jc (N1 (m n)) ≤ J n) (h2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, (J n : ℝ) ≤ (1 + ε) * Jc (N1 (m n))) (v : Z4) :
    Tendsto (fun n => J n * GJ (N1 (m n)) (J n) v) F (𝓝 (Jc (ising 1) * GJ (ising 1) (Jc (ising 1)) v)) := by
  have neg : ∀ᶠ n in F, m n < 0 := hm.eventually (eventually_lt_atBot 0)
  have tB := to_top hm
  set c : α → ℝ≥0 := fun n => (-m n / 4).toNNReal with hc
  have co : ∀ {n}, m n < 0 → (c n : ℝ) = -m n / 4 := fun {n} h => Real.coe_toNNReal _ (by linarith)
  have key : ∀ {n}, m n < 0 → Jc (W (m n ^ 2 / 16)) = c n * Jc (N1 (m n)) ∧ J n * GJ (N1 (m n)) (J n) v = (c n * J n : ℝ≥0) * GJ (W (m n ^ 2 / 16)) (c n * J n) v := fun {n} h => by
    obtain ⟨c', -, a2, a3, a4⟩ := to_W h (J n) v
    have : c n = c' := NNReal.coe_injective ((co h).trans a2.symm)
    rw [this]; exact ⟨a3, a4⟩
  have tJ : Tendsto (fun n => ((Jc (W (m n ^ 2 / 16)) : ℝ≥0) : ℝ)) F (𝓝 (Jc (ising 1))) := (NNReal.continuous_coe.tendsto _).comp (Jc_deep.comp tB)
  have JI : (0 : ℝ) < Jc (ising 1) := by exact_mod_cast Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
  have lo : ∀ᶠ n in F, (Jc (W (m n ^ 2 / 16)) : ℝ) ≤ (c n * J n : ℝ≥0) := by
    filter_upwards [h1, neg] with n a b
    rw [(key b).1]; exact_mod_cast mul_le_mul_right a (c n)
  have hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ((c n * J n : ℝ≥0) : ℝ) ≤ (1 + ε) * Jc (W (m n ^ 2 / 16)) := fun ε hε => by
    filter_upwards [h2 ε hε, neg] with n a b
    rw [(key b).1]; push_cast
    calc _ ≤ (c n : ℝ) * ((1 + ε) * Jc (N1 (m n))) := mul_le_mul_of_nonneg_left a (c n).2
      _ = _ := by ring
  have t1 : Tendsto (fun n => ((c n * J n : ℝ≥0) : ℝ)) F (𝓝 (Jc (ising 1))) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [lo, tJ.eventually (lt_mem_nhds hb)] with n a b using b.trans_le a
    · set ε := (b - Jc (ising 1)) / (2 * Jc (ising 1)) with hε
      have ε0 : 0 < ε := div_pos (by linarith) (by positivity)
      have : (1 + ε) * (Jc (ising 1) : ℝ) < b := by
        have : ε * Jc (ising 1) = (b - Jc (ising 1)) / 2 := by rw [hε]; field_simp
        linarith
      filter_upwards [hi ε ε0, (tJ.const_mul (1 + ε)).eventually (gt_mem_nhds this)] with n a b using a.trans_lt b
  have t2 : Tendsto (fun n => GJ (W (m n ^ 2 / 16)) (c n * J n) v) F (𝓝 (GJ (ising 1) (Jc (ising 1)) v)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨ε, ε0, h⟩ := near_ising v (half_pos hδ)
    filter_upwards [tB.eventually h, lo, hi ε ε0] with n a b d
    rw [Real.dist_eq]
    exact (a _ (by exact_mod_cast b) d).trans_lt (half_lt_self hδ)
  refine (t1.mul t2).congr' ?_
  filter_upwards [neg] with n h using (key h).2.symm

end lim

/-! ### Compactness -/

lemma Jc_c : Continuous fun m => Jc (N1 m) := by
  rw [NNReal.isEmbedding_coe.continuous_iff]; exact Jc_cont_mass one_pos

lemma Jc0 (m : ℝ) : 0 < Jc (N1 m) := Jc_pos (nphi_law one_pos) (lieb_phi one_pos m) (fin_phi one_pos m) (bdd_phi one_pos m)

/-- Along an ultrafilter the parameter tends to `-∞` or to a point. -/
lemma alt (U : Ultrafilter ℕ) {m : ℕ → ℝ} {M : ℝ} (h : ∀ n, m n ≤ M) : Tendsto m U atBot ∨ ∃ m₀, Tendsto m U (𝓝 m₀) := by
  by_cases k : Tendsto m U atBot
  · exact .inl k
  right
  rw [tendsto_atBot] at k
  obtain ⟨K, hK⟩ := not_forall.1 k
  have hK : ∀ᶠ n in (U : Filter ℕ), ¬ m n ≤ K := Ultrafilter.eventually_not.2 hK
  obtain ⟨m₀, -, h0⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc K M) (U.map m) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact hK.mono fun n hn => ⟨(not_le.1 hn).le, h n⟩)
  exact ⟨m₀, h0⟩

/-- If the critical couplings have a positive limit, so has the mass. -/
lemma mass_conv (U : Ultrafilter ℕ) {m : ℕ → ℝ} {M m₀ : ℝ} (h : ∀ n, m n ≤ M) (hJ : Tendsto (fun n => Jc (N1 (m n))) U (𝓝 (Jc (N1 m₀)))) : Tendsto m U (𝓝 m₀) := by
  rcases alt U h with k | ⟨m₁, k⟩
  · exfalso
    obtain ⟨C, C0, hC⟩ := Jc_small
    have z : Tendsto (fun n => (Jc (N1 (m n)) : ℝ)) U (𝓝 0) := by
      have t : Tendsto (fun n => C / -m n) U (𝓝 0) := (tendsto_neg_atBot_atTop.comp k).const_div_atTop C
      refine squeeze_zero' (Eventually.of_forall fun n => NNReal.coe_nonneg _) ?_ t
      filter_upwards [k.eventually (eventually_lt_atBot 0)] with n hn
      rw [le_div_iff₀ (by linarith)]
      have := hC one_pos (m n) hn
      rwa [mul_one] at this
    have := tendsto_nhds_unique z ((NNReal.continuous_coe.tendsto _).comp hJ)
    exact (NNReal.coe_pos.2 (Jc0 m₀)).ne this
  · have e := tendsto_nhds_unique ((Jc_c.tendsto m₁).comp k) hJ
    rwa [← (Jc_strict one_pos).injective e]

lemma one_add {q : ℕ → ℝ} (q0 : ∀ n, 0 ≤ q n) {ε : ℝ} (ε0 : 0 < ε) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : ∀ᶠ n : ℕ in U, (1 + 1 / ((n : ℝ) + 1)) * q n ≤ (1 + ε) * q n := by
  have : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ε0)
  exact hU (this.mono fun n hn => mul_le_mul_of_nonneg_right (by linarith) (q0 n))

/-- Two sequences of the same order have the same limit. -/
lemma same_lim (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) {x y : ℕ → ℝ≥0} {z : ℝ≥0} (hy : Tendsto y U (𝓝 z)) (h1 : ∀ n, x n ≤ y n) (h2 : ∀ n : ℕ, (y n : ℝ) ≤ (1 + 1 / ((n : ℝ) + 1)) * x n) :
    Tendsto x U (𝓝 z) := by
  rw [← NNReal.tendsto_coe] at hy ⊢
  have t : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1))⁻¹ * (y n : ℝ)) U (𝓝 z) := by
    have : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.inv₀ (by norm_num)
      simpa using this
    simpa using (this.mono_left hU).mul hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t hy (fun n => ?_) fun n => NNReal.coe_le_coe.2 (h1 n)
  dsimp only
  rw [inv_mul_le_iff₀ (by positivity)]; exact h2 n

/-- **Uniformity**, for `λ = 1`. -/
theorem crit_one (M₁ : ℝ) (v : Z4) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (m' m : ℝ) (J : ℝ≥0), m' ≤ m → m ≤ M₁ → Jc (N1 m) ≤ J → (J : ℝ) ≤ (1 + ε) * Jc (N1 m') →
    J * GJ (N1 m') J v ≤ Jc (N1 m) * GJ (N1 m) (Jc (N1 m)) v + δ := by
  by_contra! hc
  choose m' m J h1 h2 h3 h4 h5 using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have mo : ∀ n, Jc (N1 (m' n)) ≤ Jc (N1 (m n)) := fun n => Jc_mono one_pos (h1 n)
  have h2' : ∀ n, m' n ≤ M₁ := fun n => (h1 n).trans (h2 n)
  suffices ∃ z : ℝ, Tendsto (fun n => J n * GJ (N1 (m' n)) (J n) v) U (𝓝 z) ∧ Tendsto (fun n => Jc (N1 (m n)) * GJ (N1 (m n)) (Jc (N1 (m n))) v) U (𝓝 z) by
    obtain ⟨z, a, b⟩ := this
    have := ge_of_tendsto (a.sub b) (Eventually.of_forall fun n => (lt_sub_iff_add_lt'.2 (h5 n)).le)
    rw [sub_self] at this; linarith
  rcases alt U h2 with k | ⟨m₀, k⟩
  · refine ⟨_, near_inf (tendsto_atBot_mono h1 k) (Eventually.of_forall fun n => (mo n).trans (h3 n)) (fun ε hε => ?_) v, near_inf k (Eventually.of_forall fun n => le_rfl) (fun ε hε => Eventually.of_forall fun n => ?_) v⟩
    · exact (one_add (fun n => NNReal.coe_nonneg (Jc (N1 (m' n)))) hε U hU).mono fun n hn => (h4 n).trans hn
    · exact le_mul_of_one_le_left (NNReal.coe_nonneg _) (by linarith)
  · have r := (Jc_c.tendsto m₀).comp k
    have r' : Tendsto (fun n => Jc (N1 (m' n))) U (𝓝 (Jc (N1 m₀))) := same_lim U hU r mo fun n => (NNReal.coe_le_coe.2 (h3 n)).trans (h4 n)
    have k' := mass_conv U h2' r'
    have rJ : Tendsto J U (𝓝 (Jc (N1 m₀))) := by
      rw [← NNReal.tendsto_coe] at r r' ⊢
      have t : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * (Jc (N1 (m' n)) : ℝ)) U (𝓝 (Jc (N1 m₀))) := by
        have : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        simpa using (this.mono_left hU).mul r'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le r t (fun n => NNReal.coe_le_coe.2 (h3 n)) h4
    exact ⟨_, ((NNReal.continuous_coe.tendsto _).comp rJ).mul (near_phi k' rJ v), ((NNReal.continuous_coe.tendsto _).comp r).mul (near_phi k r v)⟩

/-- Lowering the mass four times as much. -/
theorem four_one (M₁ : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ ε' : ℝ, 0 < ε' ∧ ∀ m d : ℝ, 0 ≤ d → m ≤ M₁ → (Jc (N1 m) : ℝ) ≤ (1 + ε') * Jc (N1 (m - d)) → (Jc (N1 m) : ℝ) ≤ (1 + ε) * Jc (N1 (m - 4 * d)) := by
  by_contra! hc
  choose m d h1 h2 h3 h4 using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have mo : ∀ n, Jc (N1 (m n - d n)) ≤ Jc (N1 (m n)) := fun n => Jc_mono one_pos (by linarith [h1 n])
  rcases alt U h2 with k | ⟨m₀, k⟩
  · -- `J_c(m) (-m)` has a positive limit
    have JI : (0 : ℝ) < Jc (ising 1) := by exact_mod_cast Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
    have T : ∀ {x : ℕ → ℝ}, Tendsto x U atBot → Tendsto (fun n => (Jc (N1 (x n)) : ℝ) * (-x n / 4)) U (𝓝 (Jc (ising 1))) := fun {x} hx => by
      have := (NNReal.continuous_coe.tendsto _).comp (Jc_deep.comp (to_top hx))
      refine this.congr' ?_
      filter_upwards [hx.eventually (eventually_lt_atBot 0)] with n hn
      obtain ⟨c, -, a2, a3, -⟩ := to_W hn 0 0
      simp only [Function.comp, a3]; push_cast; rw [a2]; ring
    have k1 : Tendsto (fun n => m n - d n) U atBot := tendsto_atBot_mono (fun n => by linarith [h1 n]) k
    have k4 : Tendsto (fun n => m n - 4 * d n) U atBot := tendsto_atBot_mono (fun n => by linarith [h1 n]) k
    have neg := k.eventually (eventually_lt_atBot 0)
    -- the relative change of the mass tends to zero
    have R : Tendsto (fun n => (Jc (N1 (m n)) : ℝ) * (-m n / 4) / (Jc (N1 (m n - d n)) * (-(m n - d n) / 4))) U (𝓝 1) := by
      have := (T k).div (T k1) JI.ne'
      rwa [div_self JI.ne'] at this
    have R4 : Tendsto (fun n => (Jc (N1 (m n)) : ℝ) * (-m n / 4) / (Jc (N1 (m n - 4 * d n)) * (-(m n - 4 * d n) / 4))) U (𝓝 1) := by
      have := (T k).div (T k4) JI.ne'
      rwa [div_self JI.ne'] at this
    set e := min ε 1 with he
    have e0 : 0 < e := lt_min ε0 one_pos
    have e1 : e ≤ ε := min_le_left _ _
    have e2 : e ≤ 1 := min_le_right _ _
    set η := e / 64 with hη
    have η0 : 0 < η := by positivity
    have η2 : η ≤ 1 := by linarith
    have small : ∀ᶠ n in (U : Filter ℕ), d n ≤ 4 * η * -m n := by
      have z : ∀ᶠ n : ℕ in U, 1 / ((n : ℝ) + 1) < η := hU (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds η0))
      filter_upwards [R.eventually (lt_mem_nhds (show 1 - η / 2 < 1 by linarith)), z, neg] with n a b c
      have p1 : (0 : ℝ) < Jc (N1 (m n - d n)) := NNReal.coe_pos.2 (Jc0 _)
      have p2 : 0 < -(m n - d n) / 4 := by linarith [h1 n]
      rw [lt_div_iff₀ (mul_pos p1 p2)] at a
      have e := (h3 n).trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / ((n : ℝ) + 1) ≤ 1 + η) p1.le)
      have e2 := mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ -m n / 4)
      have e3 : (Jc (N1 (m n - d n)) : ℝ) * ((1 - η / 2) * (-(m n - d n))) ≤ Jc (N1 (m n - d n)) * ((1 + η) * -m n) := by linarith
      have e4 := le_of_mul_le_mul_left e3 p1
      nlinarith [h1 n, mul_nonneg η0.le (h1 n)]
    obtain ⟨n, a, b, c⟩ := (small.and ((R4.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + e / 100 by linarith))).and neg)).exists
    have p1 : (0 : ℝ) < Jc (N1 (m n - 4 * d n)) := NNReal.coe_pos.2 (Jc0 _)
    have p2 : 0 < -(m n - 4 * d n) / 4 := by linarith [h1 n]
    rw [div_lt_iff₀ (mul_pos p1 p2)] at b
    have h := h4 n
    set A := (Jc (N1 (m n)) : ℝ)
    set B := (Jc (N1 (m n - 4 * d n)) : ℝ)
    have w : -(m n - 4 * d n) ≤ (1 + e / 4) * -m n := by rw [hη] at a; linarith
    have w1 : A * -m n < (1 + e / 100) * (B * ((1 + e / 4) * -m n)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w p1.le) (by positivity : 0 ≤ 1 + e / 100)
      linarith
    have w2 : (1 + ε) * B * -m n < A * -m n := mul_lt_mul_of_pos_right h (by linarith)
    have w3 : (1 + e / 100) * (1 + e / 4) ≤ 1 + ε := by nlinarith
    have w4 := mul_le_mul_of_nonneg_right w3 (mul_pos p1 (by linarith : 0 < -m n)).le
    nlinarith
  · have r := (Jc_c.tendsto m₀).comp k
    have k' := mass_conv U (fun n => (sub_le_self _ (h1 n)).trans (h2 n)) (same_lim U hU r mo h3)
    have k4 : Tendsto (fun n => m n - 4 * d n) U (𝓝 m₀) := by
      have := (k'.const_mul 4).sub (k.const_mul 3)
      refine (this.congr fun n => ?_).trans_eq (by congr 1; ring)
      ring
    have a := (NNReal.continuous_coe.tendsto _).comp r
    have b := ((NNReal.continuous_coe.tendsto _).comp ((Jc_c.tendsto m₀).comp k4)).const_mul (1 + ε)
    have := le_of_tendsto_of_tendsto b a (Eventually.of_forall fun n => (h4 n).le)
    have p : (0 : ℝ) < Jc (N1 m₀) := NNReal.coe_pos.2 (Jc0 _)
    nlinarith

end DSTriviality.Flat
