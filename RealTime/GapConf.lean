import RealTime.GapPert
import DSTriviality.WallLim

/-!
# The half-space model at criticality in units of `ζ(a)^(1/2)`: the smeared fields are nearly Gaussian

`chi_near`: under the criterion, for real spacings `a_n → 0`, the variance of `χ(F)/√ζ(a_n)` in the half-space model is bounded, and its characteristic function approaches that of a normal law.
The known theorem is for the spacings `1/L`; it is applied with `L = ⌊1/a⌋`, and the difference tends to zero in mean square.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

section main
variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (kl : Le K) (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)

include g g2 hK in
/-- The variance in the half-space for weights of any sign. -/
lemma lin_le {J : ℝ} (hJ : 0 ≤ J) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K J (-2)) σ) {s : Finset Z4} (hs : ∀ x ∈ s, HS x) {w v : Z4 → ℝ} (hw : ∀ x, |w x| ≤ v x) :
    ∫ φ, lin s w φ ^ 2 ∂(σ : Measure Cfg) ≤ 4 * ∑ x ∈ s, ∑ y ∈ s, v x * v y * GJ ρ' J.toNNReal (x - y) := by
  have N := g.nice
  obtain ⟨B, hB⟩ := g.bdd J.toNNReal
  have lσ := lim_half g hσ
  have H := half_below hK hJ
  have I : ∀ w : Z4 → ℝ, Integrable (fun φ : Cfg => lin s w φ * lin s w φ) (σ : Measure Cfg) := fun w => lim_int N H hB lσ ((lin_loc s w).mul (lin_loc s w))
  have G0 : ∀ x, 0 ≤ GJ ρ' J.toNNReal x := fun _ => ENNReal.toReal_nonneg
  have v0 : ∀ x, 0 ≤ v x := fun x => (abs_nonneg _).trans (hw x)
  have one : ∀ u : Z4 → ℝ, (∀ x, 0 ≤ u x) → (∀ x, u x ≤ v x) → ∫ φ, lin s u φ * lin s u φ ∂(σ : Measure Cfg) ≤ ∑ x ∈ s, ∑ y ∈ s, v x * v y * GJ ρ' J.toNNReal (x - y) := fun u u0 uv =>
    (half_two2 N (g2.fin _) hB g2.refl (fun x y hx hy => hK J x y hJ hx hy) lσ hs u0 u0).2.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul (uv x) (uv y) (u0 y) (v0 x)) (G0 _))
  set p : Z4 → ℝ := fun x => max (w x) 0
  set q : Z4 → ℝ := fun x => max (-w x) 0
  have h1 := one p (fun _ => le_max_right _ _) fun x => max_le ((le_abs_self _).trans (hw x)) (v0 x)
  have h2 := one q (fun _ => le_max_right _ _) fun x => max_le ((neg_le_abs _).trans (hw x)) (v0 x)
  have e : ∀ φ, lin s w φ = lin s p φ - lin s q φ := fun φ => by
    unfold lin
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : w x = p x - q x := by
      simp only [p, q]
      rcases le_total (w x) 0 with h | h <;> simp [h]
    rw [this]; ring
  calc ∫ φ, lin s w φ ^ 2 ∂(σ : Measure Cfg) ≤ ∫ φ, (2 * (lin s p φ * lin s p φ) + 2 * (lin s q φ * lin s q φ)) ∂(σ : Measure Cfg) := by
        refine integral_mono (by simpa only [sq] using I w) (((I p).const_mul 2).add ((I q).const_mul 2)) fun φ => ?_
        dsimp only
        rw [e]; nlinarith [sq_nonneg (lin s p φ + lin s q φ)]
    _ ≤ _ := by
        rw [integral_add ((I p).const_mul 2) ((I q).const_mul 2), integral_const_mul, integral_const_mul]
        linarith

/-- A field in finite form. -/
lemma chi_fin {J a : ℝ} (F : Test) {V : Finset Z4} (hV : ∀ x ∉ V, F (ptr a x) = 0) (φ : Cfg) : chi J a F φ = lin V (fun x => √J * a ^ 3 * F (ptr a x)) φ := by
  unfold chi lin
  rw [tsum_eq_sum (s := V) fun x hx => by change F (ptr a x) * _ = 0; rw [hV x hx, zero_mul], Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by change _ * (F (ptr a x) * _) = _; ring

include M g g2 kl hK in
theorem chi_near {J : ℝ} (hJ : Critical ρ J) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ J a) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n))
    {F : Test} (hF : In F) :
    (∃ C, ∀ᶠ n in atTop, ∫ φ, (chi J (a n) F φ / √(zeta ρ J (a n))) ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * (chi J (a n) F φ / √(zeta ρ J (a n))) : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, (chi J (a n) F φ / √(zeta ρ J (a n))) ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  classical
  obtain rfl := (M.crit J).1 hJ
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  have Jp := M.Jpos
  obtain ⟨μ, hμ⟩ := M.ex2
  have cr' := M.slow_iff.1 cr
  have sl := (crit_cov_free M.law M.lieb M.fin M.bdd gl hg ap a0 cr' 0 0).2
  set r2 := (Flat.kmu (Flat.bx 1)).toReal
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
  have zp : ∀ᶠ n in atTop, 0 < zc (critHat ρ (Jc ρ')) (a n) := (a0.eventually_lt_const Real.pi_pos).mono fun n h => M.zp (ap n) h
  have sg1 : ∀ n, Sig μ (L n) = sg (GJ ρ' (Jc ρ')) (L n) := fun n => by
    have := sig_sg g g2 hJ.1 hμ (L n)
    rwa [Real.toNNReal_coe] at this
  have sp : ∀ n, 0 < sg (GJ ρ' (Jc ρ')) (L n) := fun n => Flat.sg_pos M.T2
  -- the known theorem
  have S : Seq ρ K (fun _ => (Jc ρ' : ℝ)) (fun _ => -2) L (fun _ => μ) σ := ⟨fun _ => hJ.1, fun _ => le_rfl, Lt, fun _ => hμ, hσ⟩
  have Fd : ∀ y, F y ≠ 0 → 0 < y 3 := fun y hy => hF (subset_tsupport _ hy)
  obtain ⟨⟨C, hC⟩, b⟩ := near_core kl (seq_fixH g S) (F := F) F.continuous F.hasCompactSupport fun L hL x hx => by
    have p := Fd _ hx
    have l : (0 : ℝ) < L := by exact_mod_cast hL
    have : (0 : ℝ) < x 3 := by rwa [lt_div_iff₀ l, zero_mul] at p
    exact_mod_cast this
  have I : ∀ n (s : Finset Z4) (w : Z4 → ℝ), MemLp (lin s w) 2 (σ n : Measure Cfg) := fun n s w =>
    (memLp_two_iff_integrable_sq (lin_loc s w).1.aestronglyMeasurable).2 (by simpa only [sq] using lin_II g kl Jp.le (hσ n) s w w)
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
  set α : ℕ → ℝ := fun n => √(Jc ρ' : ℝ) * a n ^ 3 / √(zeta ρ (Jc ρ') (a n)) with hα
  set T : ℕ → Cfg → ℝ := fun n => TT (Sig μ (L n)) (L n) F with hT
  have Tf : ∀ᶠ n in atTop, T n = lin (V n) fun x => (√(Sig μ (L n)))⁻¹ * F (Flat.pt (L n) x) := by
    filter_upwards [nr] with n ⟨h1, h2, h3⟩
    ext φ
    change (∑' x : Site, F (Flat.pt (L n) x) * φ x) / √(Sig μ (L n)) = _
    unfold lin
    rw [tsum_eq_sum (s := V n) fun x hx => by rw [(out n h1 h2 h3 x (by linarith [hV n x hx])).2, zero_mul], Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have Xf : ∀ᶠ n in atTop, ∀ φ, chi (Jc ρ') (a n) F φ / √(zeta ρ (Jc ρ') (a n)) = lin (V n) (fun x => α n * F (ptr (a n) x)) φ := by
    filter_upwards [nr] with n ⟨h1, h2, h3⟩ φ
    rw [chi_fin F (V := V n) fun x hx => (out n h1 h2 h3 x (by linarith [hV n x hx])).1]
    unfold lin
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by simp only [hα]; ring
  -- the ratio of the units
  have rr : Tendsto (fun n => α n * √(Sig μ (L n))) atTop (𝓝 √r2) := by
    refine ((Real.continuous_sqrt.tendsto _).comp sl).congr' ?_
    filter_upwards [zp] with n hz
    have an := ap n
    have := sp n
    simp only [Function.comp_apply, hα]
    rw [sg1, zeta_eq]
    have e : a n ^ 6 * sg (GJ ρ' (Jc ρ')) ⌊1 / a n⌋₊ / zc (critHat ρ (Jc ρ')) (a n) = (√(Jc ρ' : ℝ) * a n ^ 3 / √(Jc ρ' * zc (critHat ρ (Jc ρ')) (a n)) * √(sg (GJ ρ' (Jc ρ')) (L n))) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt Jp.le, Real.sq_sqrt this.le, Real.sq_sqrt (by positivity)]
      have := Jp.ne'
      change _ * sg _ (L n) / _ = _
      field_simp
    rw [e, Real.sqrt_sq (by positivity)]
  -- the dominating covariance
  obtain ⟨-, -, D⟩ := critA_cov M ap a0 cr
  have D := D (cub (2 * R)) (cub (2 * R))
  set I0 := massless (cub (2 * R)) (cub (2 * R))
  have Dd : ∀ᶠ n in atTop, α n ^ 2 * ∑ x ∈ V n, ∑ y ∈ V n, cub (2 * R) (ptr (a n) x) * cub (2 * R) (ptr (a n) y) * GJ ρ' (Jc ρ') (x - y) ≤ I0 + 1 := by
    filter_upwards [D.eventually_lt_const (lt_add_one I0), zp] with n hn hz
    refine le_of_eq_of_le ?_ hn.le
    have an := (ap n).ne'
    have z' : 0 < zeta ρ (Jc ρ') (a n) := by rw [zeta_eq]; positivity
    have k : (∑' x : Site, ∑' y : Site, cub (2 * R) (fun i => a n * x i) * cub (2 * R) (fun i => a n * y i) * (Jc ρ' * twoPt ρ (Jc ρ') (x - y) / a n ^ 2))
        = nur (fun x => Jc ρ' * GJ ρ' (Jc ρ') x / a n ^ 2) (a n) (cub (2 * R)) (cub (2 * R)) := by rw [M.tpc]; rfl
    rw [k, nur_sum (cz n) (cz n)]
    simp only [hα]
    rw [div_pow, mul_pow, Real.sq_sqrt Jp.le, Real.sq_sqrt z'.le, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
  have I00 : 0 ≤ I0 := ge_of_tendsto D (by
    filter_upwards [zp] with n hz
    have := ap n
    rw [zeta_eq]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg (mul_nonneg (cub_nonneg _ _) (cub_nonneg _ _)) ?_))
    rw [M.tpc]
    exact div_nonneg (mul_nonneg Jp.le ENNReal.toReal_nonneg) (sq_nonneg _))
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
    obtain ⟨N, hN⟩ := eventually_atTop.1 (nr.and (ev.and (Dd.and zp)))
    refine ⟨N, fun n hn => ?_⟩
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
    have wH : ∀ x, w x ≠ 0 → HS x := fun x hx => by
      by_contra k
      refine hx ?_
      have l : (0 : ℝ) < L n := by exact_mod_cast h1
      have k' : ¬ (0 : ℝ) < x 3 := fun h => k (by exact_mod_cast h)
      have z1 : F (ptr (a n) x) = 0 := by_contra fun h => k' (pos_of_mul_pos_right (show 0 < a n * (x 3 : ℝ) from Fd _ h) an.le)
      have z2 : F (Flat.pt (L n) x) = 0 := by_contra fun h => k' (by
        have : (0 : ℝ) < x 3 / L n := Fd _ h
        rwa [lt_div_iff₀ l, zero_mul] at this)
      simp only [hw]; rw [z1, z2, sub_zero, mul_zero]
    have red : ∀ φ, lin (V n) w φ = lin ((V n).filter HS) w φ := fun φ => by
      unfold lin
      refine (Finset.sum_filter_of_ne fun x _ hx => wH x (left_ne_zero_of_mul hx)).symm
    have B := lin_le g g2 hK Jp.le (hσ n) (s := (V n).filter HS) (fun x hx => (Finset.mem_filter.1 hx).2) wv
    rw [Real.toNNReal_coe] at B
    have G0 : ∀ x, 0 ≤ GJ ρ' (Jc ρ') x := fun _ => ENNReal.toReal_nonneg
    have B2 : ∑ x ∈ (V n).filter HS, ∑ y ∈ (V n).filter HS, v x * v y * GJ ρ' (Jc ρ') (x - y) ≤ e ^ 2 * (I0 + 1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (sq_nonneg e))
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (v0 x) (v0 y)) (G0 _)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => mul_nonneg (mul_nonneg (v0 x) (v0 y)) (G0 _)).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [hv]; ring
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    simp only [red]
    linarith
  -- the perturbation
  have W0 : ∀ n, 0 ≤ ∫ φ, T n φ ^ 2 ∂(σ n : Measure Cfg) := fun n => integral_nonneg fun _ => sq_nonneg _
  have mT : ∀ᶠ n in atTop, MemLp (T n) 2 (σ n : Measure Cfg) := Tf.mono fun n h => by rw [h]; exact I _ _ _
  have mX : ∀ᶠ n in atTop, MemLp (fun φ => chi (Jc ρ') (a n) F φ / √(zeta ρ (Jc ρ') (a n))) 2 (σ n : Measure Cfg) := Xf.mono fun n h => by simp only [h]; exact I _ _ _
  refine near_pert (T := fun n φ => √r2 * T n φ) (C := √r2 ^ 2 * C) mX (mT.mono fun n h => h.const_mul _) ?_ (fun u => ?_) ?_
  · filter_upwards [hC] with n h
    simp only [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · refine (b (u * √r2)).congr fun n => ?_
    simp only [mul_pow, integral_const_mul, mul_assoc]
    congr 4
    simp only [hT]
    ring
  · have up : Tendsto (fun n => 2 * (∫ φ, lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ ^ 2 ∂(σ n : Measure Cfg)) + 2 * ((α n * √(Sig μ (L n)) - √r2) ^ 2 * C)) atTop (𝓝 0) := by
      have := (Q1.const_mul 2).add (((((rr.sub_const √r2).pow 2).mul_const C)).const_mul 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ up
    filter_upwards [Xf, Tf, mT, hC] with n h1 h2 h3 h4
    have s0 : √(Sig μ (L n)) ≠ 0 := (Real.sqrt_pos.2 (by rw [sg1]; exact sp n)).ne'
    have e : ∀ φ, chi (Jc ρ') (a n) F φ / √(zeta ρ (Jc ρ') (a n)) - √r2 * T n φ = lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ + (α n * √(Sig μ (L n)) - √r2) * T n φ := fun φ => by
      have : lin (V n) (fun x => α n * F (ptr (a n) x)) φ = lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ + α n * √(Sig μ (L n)) * lin (V n) (fun x => (√(Sig μ (L n)))⁻¹ * F (Flat.pt (L n) x)) φ := by
        unfold lin
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by field_simp; ring
      rw [h1, h2, this]; ring
    have i1 := (I n (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x)))).integrable_sq
    have i2 := h3.integrable_sq
    simp only [e]
    calc _ ≤ ∫ φ, (2 * lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ ^ 2 + 2 * ((α n * √(Sig μ (L n)) - √r2) ^ 2 * T n φ ^ 2)) ∂(σ n : Measure Cfg) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((i1.const_mul 2).add ((i2.const_mul _).const_mul 2)) (ae_of_all _ fun φ => ?_)
          dsimp only
          nlinarith [sq_nonneg (lin (V n) (fun x => α n * (F (ptr (a n) x) - F (Flat.pt (L n) x))) φ - (α n * √(Sig μ (L n)) - √r2) * T n φ)]
      _ ≤ _ := by
          rw [integral_add (i1.const_mul 2) ((i2.const_mul _).const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul]
          have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (α n * √(Sig μ (L n)) - √r2))
          linarith

end main
end RealTime.Gap
