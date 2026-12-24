module

public import DSTriviality.StatementAdSCov
public import DSTriviality.BridgeAdS3
public import DSTriviality.CovSmall

/-!
# Anti-de Sitter space at vanishing coupling: `AdsCov` and `CovExist` hold
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.BF DSTriviality.Exit
open Light
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.Phi4 (Cfg ext ext_in Loc loc_lin)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma covF_dens (g : ℝ → ℝ) (f h : (Fin 4 → ℝ) → ℝ) : covF g f h = ∫ z, dens g (up f) (up h) z := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold dens up
  dsimp only
  have k : ∀ x : ℝ, x ^ 3 * (x ^ 4)⁻¹ = x⁻¹ := fun x => by
    by_cases h : x = 0
    · simp [h]
    · field_simp
  rw [← k (z.1 3), ← k (z.2 3)]; ring

/-- A bilinear form of a linear combination. -/
lemma dbl_lin {ι : Type} [Fintype ι] {k : ℕ} (c : Fin k → ℝ) (w : Fin k → ι → ℝ) (K : ι → ι → ℝ) :
    ∑ x, ∑ y, (∑ i, c i * w i x) * (∑ i, c i * w i y) * K x y = ∑ i, ∑ j, c i * c j * ∑ x, ∑ y, w i x * w j y * K x y := by
  have r : ∀ i j, c i * c j * ∑ x, ∑ y, w i x * w j y * K x y = ∑ x, ∑ y, c i * w i x * (c j * w j y) * K x y := fun i j => by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [r]
  have s1 : ∀ x, ∑ y, (∑ i, c i * w i x) * (∑ i, c i * w i y) * K x y = ∑ i, ∑ j, ∑ y, c i * w i x * (c j * w j y) * K x y := fun x => by
    have : ∀ y, (∑ i, c i * w i x) * (∑ i, c i * w i y) * K x y = ∑ i, ∑ j, c i * w i x * (c j * w j y) * K x y := fun y => by
      rw [Finset.sum_mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun x _ => s1 x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The covariances as sums. -/
lemma cov_sum {l mu J : ℝ} (hl : 0 < l) (J0 : 0 < J) {L : ℕ} (L0 : 0 < L) {V : Finset Z4} {f h : (Fin 4 → ℝ) → ℝ} (hf : ∀ x : Z4, f (fun i => x i / L) ≠ 0 → x ∈ V) (hh : ∀ x : Z4, h (fun i => x i / L) ≠ 0 → x ∈ V) (k : Z4 → Z4 → ℝ) :
    ∫ σ, TT ((L : ℝ) ^ 6 / J) L f σ * TT ((L : ℝ) ^ 6 / J) L h σ ∂(law (nphi_law (mu := mu) hl) k V : Measure Cfg) = ∑ x : V, ∑ y : V, f (sP L x) * h (sP L y) * (J / (L : ℝ) ^ 6 * Spin.G (nphi l mu) (res k V) x y) := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast L0
  rw [TT_V hf, TT_V hh, law_ev _ V (F := fun σ => lin V _ σ * lin V _ σ) ((lin_loc V _).1.mul (lin_loc V _).1).measurable]
  unfold lin
  simp only [lin_ext, Finset.coe_mem, if_true]
  rw [ev_two2 (nphi_law hl)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have S0 : 0 < (L : ℝ) ^ 6 / J := by positivity
  have e : 1 / √((L : ℝ) ^ 6 / J) * (1 / √((L : ℝ) ^ 6 / J)) = J / (L : ℝ) ^ 6 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt S0.le]; field_simp
  rw [← e]; unfold sP; ring

/-- **The covariance of the limit.** -/
theorem ads_cov : AdsCov := by
  obtain ⟨C, I⟩ := ir_unif
  have C1 := (I one_pos 0).one
  have q3 : (3 / 2 : ℝ) < 8 / 5 := by norm_num
  have q1 : (1 : ℝ) < 8 / 5 := by norm_num
  have q22 : (8 / 5 : ℝ) < 2 := by norm_num
  have K0 := Kq_pos (C := C) q1 q22
  refine ⟨4 * Kq C (8 / 5) + 25 / 4, by positivity, fun α a1 a2 hK => ⟨greenA α, is_greenA (by linarith), fun c₀ l b J t L H V μ σ s sm ht => ?_⟩⟩
  have t0 : 0 ≤ α * (1 - α) := mul_nonneg (by linarith) (by linarith)
  have a4 : 4 / 5 ≤ α := by
    have : α * (1 - α) ≤ 4 / 25 := by nlinarith [mul_nonneg t0 K0.le]
    nlinarith
  have tK : α * (1 - α) * Kq C (8 / 5) ≤ 1 / 4 := by linarith
  have e : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
  have J0 := fun n => (s.crit n).1.1
  have ev : ∀ᶠ n in atTop, t n * Kq C (8 / 5) ≤ 1 / 2 := (ht.mul_const _).eventually_le_const (by linarith)
  have Q : VSeq C (8 / 5) l (fun n => 2 * b n) t L H V (α * (1 - α)) := ⟨s.quartic, s.scale, s.slab, s.grow, by simpa only [← e] using sm, s.offset, ht, ev.mono fun n h => by rwa [mul_comm]⟩
  have s' : SeqSmall (cq C (8 / 5)) l b J t L H V μ σ := { s with small := sm.eventually_le_const (cq_pos q1 q22 C1) }
  have near := fun {F : (Fin 4 → ℝ) → ℝ} => near_small I q3 q22 le_rfl s' (by norm_num : (1 / 2 : ℝ) < 1) ev (F := F)
  have form : ∀ f h, Inside f → Inside h → ∀ᶠ n in atTop, ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) f φ * TT ((L n : ℝ) ^ 6 / J n) (L n) h φ ∂(σ n : Measure Cfg)
      = ∑ x : V n, ∑ y : V n, f (sP (L n) x) * h (sP (L n) y) * (J n / (L n : ℝ) ^ 6 * Spin.G (nphi (l n) (2 * b n)) (res (phiK (J n) (-2 - t n)) (V n)) x y) := fun f h hf hh => by
    obtain ⟨r, r0, hr⟩ := box_supp hf.2.1 hf.2.2
    obtain ⟨r', r0', hr'⟩ := box_supp hh.2.1 hh.2.2
    filter_upwards [s.scale.eventually_gt_atTop 0, s.grow r r0, s.grow r' r0'] with n L0 g1 g2
    rw [small_law s, cov_sum (s.quartic n) (J0 n) L0 (fun x hx => g1 x (hr _ L0 x hx).1 (hr _ L0 x hx).2) (fun x hx => g2 x (hr' _ L0 x hx).1 (hr' _ L0 x hx).2)]
  have cov : ∀ f h, Inside f → Inside h → Tendsto (fun n => ∑ x : V n, ∑ y : V n, f (sP (L n) x) * h (sP (L n) y) * (J n / (L n : ℝ) ^ 6 * Spin.G (nphi (l n) (2 * b n)) (res (phiK (J n) (-2 - t n)) (V n)) x y)) atTop (𝓝 (covF (greenA α) f h)) := fun f h hf hh => by
    have := cov_small I a1 a2 q1 (by norm_num : (8 / 5 : ℝ) < 9 / 5) (by norm_num) (by linarith) Q q3 (up_in hf) (up_in hh)
    simp only [ww_up hf, ww_up hh, ← e] at this
    rw [covF_dens]; exact this
  refine ⟨fun f h hf hh => ?_, fun k f hf c => ?_⟩
  · simp only [fun n g => funext (chiS_one (J0 n) (L n) g)]
    exact (cov f h hf hh).congr' ((form f h hf hh).mono fun n h => h.symm)
  · -- the linear combination
    set F : (Fin 4 → ℝ) → ℝ := fun y => ∑ i, c i * f i y with hF
    have Fn : ∀ {y}, F y ≠ 0 → ∃ i, f i y ≠ 0 := fun {y} hy => by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact ⟨i, right_ne_zero_of_mul hi⟩
    have Fc : Continuous F := continuous_finsetSum _ fun i _ => (hf i).1.const_mul _
    have Fs : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun i => (hf i).2.1.isCompact) fun y hy => ?_
      obtain ⟨i, hi⟩ := Fn hy
      exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
    have Ft : tsupport F ⊆ {y | 0 < y 3} := by
      refine (closure_minimal (t := ⋃ i, tsupport (f i)) (fun y hy => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)).trans (Set.iUnion_subset fun i => (hf i).2.2)
      obtain ⟨i, hi⟩ := Fn hy
      exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
    have FI : Inside F := ⟨Fc, Fs, Ft⟩
    have v1 : Tendsto (fun n => ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg)) atTop (𝓝 (∑ i, ∑ j, c i * c j * covF (greenA α) (f i) (f j))) := by
      have lim : Tendsto (fun n => ∑ i, ∑ j, c i * c j * ∑ x : V n, ∑ y : V n, f i (sP (L n) x) * f j (sP (L n) y) * (J n / (L n : ℝ) ^ 6 * Spin.G (nphi (l n) (2 * b n)) (res (phiK (J n) (-2 - t n)) (V n)) x y)) atTop (𝓝 (∑ i, ∑ j, c i * c j * covF (greenA α) (f i) (f j))) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (cov (f i) (f j) (hf i) (hf j)).const_mul _
      refine lim.congr' ((form F F FI FI).mono fun n h => ?_)
      simp only [sq]
      rw [h]
      exact (dbl_lin c (fun i (x : V n) => f i (sP (L n) x)) _).symm
    have b1 := (near Fc Fs Ft).2 1
    have l3 : Tendsto (fun n => (Real.exp (-(∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg)) * 1 ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-(∑ i, ∑ j, c i * c j * covF (greenA α) (f i) (f j)) * 1 ^ 2 / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((v1.neg.mul_const _).div_const 2))
    have l4 := b1.add l3
    rw [zero_add, one_pow, mul_one] at l4
    refine l4.congr' ?_
    filter_upwards [s.scale.eventually_gt_atTop 0] with n Ln
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [one_mul, TT_sum (fun i => (hf i).2.1) Ln]
    simp only [chiS_one (J0 n)]

/-- **Such sequences exist.** -/
theorem cov_exist : CovExist := by
  intro L t hL ht
  set H : ℕ → ℕ := fun n => n * L n with hH
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + H n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  set l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) / X n ^ 2 with hl
  have l0 : ∀ n, 0 < l n := fun n => by have := X1 n; simp only [hl]; positivity
  have lX : ∀ n, l n / 1 ^ 2 * X n ^ 2 = 1 / ((n : ℝ) + 1) := fun n => by
    have := X1 n
    simp only [hl]; rw [one_pow, div_one]; exact div_mul_cancel₀ _ (by positivity)
  have cr : ∀ n, ∃ b, Critical (phiSpin (l n) b) 1 := fun n => by
    obtain ⟨b, hb, -⟩ := crit_mass (l0 n) one_pos
    exact ⟨b, hb⟩
  choose b hb using cr
  have fl : ∀ n, ∃ μ, State (phiSpin (l n) (b n)) 1 μ := fun n => by
    have N := nice_phi (l0 n) (2 * b n)
    obtain ⟨μ, φ, hφ, h⟩ := exists_lim N (below_fl (1 : ℝ).toNNReal) (Dom.bdd_phi (l0 n) _ _) (V := cube) fun _ _ _ => trivial
    refine ⟨μ, φ, hφ.tendsto_atTop, fun F => ?_⟩
    have := (lim_iff N (good_phi (l0 n) (b n)).same).1 h F
    simpa only [flat_K (phiSpin (l n) (b n)) zero_le_one] using this
  choose μ hμ using fl
  refine ⟨l, b, fun _ => 1, H, fun n => half (H n), μ, fun n => law (nphi_law (mu := 2 * b n) (l0 n)) (phiK 1 (-2 - t n)) (half (H n)), ⟨l0, hb, ht, hL, fun n x hx => ?_, fun r r0 => ?_, Eventually.of_forall fun n => ?_, hμ, fun n F => ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := mem_half.1 hx
    refine ⟨b, ?_⟩
    have := (le_nrm x 3).trans (mem_zb.1 a)
    omega
  · filter_upwards [hL.eventually_gt_atTop 0, eventually_ge_atTop ⌈r⌉₊] with n L0 hn x h1 h2
    have lp : (0 : ℝ) < L n := by exact_mod_cast L0
    have rn : r ≤ n := (Nat.le_ceil r).trans (by exact_mod_cast hn)
    refine mem_half.2 ⟨mem_zb.2 (Current.nrm_le.2 fun i => ?_), ?_⟩
    · have := (h1 i).trans (mul_le_mul_of_nonneg_right rn lp.le)
      have : |x i| ≤ ((n * L n : ℕ) : ℤ) := by push_cast; exact_mod_cast this
      rwa [Int.abs_eq_natAbs, Int.ofNat_le] at this
    · have : (0 : ℝ) < x 3 := pos_of_mul_pos_right (lp.trans_le h2) r0.le
      exact_mod_cast this
  · rw [lX, div_le_one (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  · change ∫ φ, F φ ∂(law _ _ _ : Measure Cfg) = _
    rw [law_ev _ _ F.continuous.measurable, gibbsK_ev, (good_phi (l0 n) (b n)).same.1]
  · refine Tendsto.congr (fun n => (lX n).symm) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat

end FlatTriviality
