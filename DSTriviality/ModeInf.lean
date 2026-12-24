module

public import DSTriviality.ModeCompare
public import DSTriviality.StatementSphereFull

/-!
# A lowest mode of the infinite lattice

The lowest modes of the cubes of size `M → ∞` are bounded by a constant, so a subsequence converges at each site.  The limit is a lowest mode of the infinite lattice (`lowInf_ex`): the volume of the sphere is finite, and this gives a dominating function.
It keeps the bounds that hold for all large cubes, so it is close to the lowest mode of the first cube (`lowInf_seq`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma cube_top : Tendsto cube atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M N h => ?_) fun x => ⟨nrm x, ?_⟩
  · exact zb_sub h
  · exact mem_zb.2 le_rfl

lemma sum_cut (S T : Finset Site) (f : Site → ℝ) : ∑ x ∈ S ∩ T, f x + ∑ x ∈ S \ T, f x = ∑ x ∈ S, f x := by
  classical
  rw [← Finset.sdiff_inter_self_left S T, add_comm]; exact Finset.sum_sdiff Finset.inter_subset_left

lemma cube_ne (N : ℕ) : (cube N).Nonempty := ⟨0, mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)⟩

section one
variable {l b J a C : ℝ} (a0 : 0 < a) (H : LkF l b J a C)
include a0 H

lemma vS_pos' (x : Site) : 0 < vS a x := by rw [vS_ms]; exact ms_pos a0 x

/-- The two-point function of the infinite lattice exists. -/
lemma lowI_lim (x y : Site) : Tendsto (fun Λ : Finset Site => lowK l b J a Λ x y) atTop (𝓝 (lowI l b J a x y)) := by
  classical
  have mx : ∀ Λ : Finset Site, x ∈ Λ ∪ {x, y} := fun Λ => by simp
  have my : ∀ Λ : Finset Site, y ∈ Λ ∪ {x, y} := fun Λ => by simp
  have mono : Monotone fun Λ : Finset Site => lowK l b J a (Λ ∪ {x, y}) x y := fun U V h => H.mono _ _ (Finset.union_subset_union_left h) x (mx U) y (my U)
  have vy := vS_pos' a0 H y
  have bd : BddAbove (Set.range fun Λ : Finset Site => lowK l b J a (Λ ∪ {x, y}) x y) := ⟨C / vS a y, by
    rintro _ ⟨Λ, rfl⟩
    rw [le_div_iff₀ vy, mul_comm]
    exact (Finset.single_le_sum (f := fun z => vS a z * lowK l b J a (Λ ∪ {x, y}) x z) (fun z hz => mul_nonneg (vS_pos' a0 H z).le (H.nn _ x (mx Λ) z hz)) (my Λ)).trans (H.row _ x (mx Λ))⟩
  have h : Tendsto (fun Λ : Finset Site => lowK l b J a Λ x y) atTop (𝓝 (⨆ Λ : Finset Site, lowK l b J a (Λ ∪ {x, y}) x y)) := by
    refine (tendsto_atTop_ciSup mono bd).congr' ?_
    filter_upwards [eventually_ge_atTop ({x, y} : Finset Site)] with Λ hΛ
    rw [Finset.union_eq_left.2 hΛ]
  exact tendsto_nhds_limUnder ⟨_, h⟩

lemma lowI_ge {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) : lowK l b J a Λ x y ≤ lowI l b J a x y :=
  ge_of_tendsto (lowI_lim a0 H x y) ((eventually_ge_atTop Λ).mono fun V h => H.mono Λ V h x hx y hy)

lemma lowI_nn (x y : Site) : 0 ≤ lowI l b J a x y := by
  classical
  exact (H.nn {x, y} x (by simp) y (by simp)).trans (lowI_ge a0 H (by simp) (by simp))

lemma lowI_row (x : Site) (S : Finset Site) : ∑ z ∈ S, vS a z * lowI l b J a x z ≤ C := by
  classical
  refine le_of_tendsto (tendsto_finsetSum S fun z _ => (lowI_lim a0 H x z).const_mul (vS a z)) ?_
  filter_upwards [eventually_ge_atTop (S ∪ {x})] with Λ h
  have hx : x ∈ Λ := h (by simp)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => h (Finset.mem_union_left _ hz)) fun z hz _ => mul_nonneg (vS_pos' a0 H z).le (H.nn Λ x hx z hz)).trans (H.row Λ x hx)

lemma lowI_sum (x : Site) : Summable fun z => vS a z * lowI l b J a x z :=
  summable_of_sum_le (fun z => mul_nonneg (vS_pos' a0 H z).le (lowI_nn a0 H x z)) (lowI_row a0 H x)

/-- **A lowest mode of the infinite lattice**, as a limit of the ones of cubes. -/
theorem lowInf_ex {N : ℕ} {U t0 t1 v2 D : ℝ} {u₀ : Site → ℝ} (U0 : 0 ≤ U) (hv : ∀ V : Finset Site, volL a V ≤ v2)
    (all : ∀ M : ℕ, N ≤ M → ∀ (w : Site → ℝ) (τ : ℝ), IsLow l b J a (cube M) w τ → (∀ x ∈ cube M, w x ≤ U) ∧ t0 ≤ τ ∧ τ ≤ t1 ∧ ∑ x ∈ cube N, vS a x * |w x - u₀ x| ≤ D) :
    ∃ (w : Site → ℝ) (τ : ℝ), IsLowInf l b J a w τ ∧ (∀ x, w x ≤ U) ∧ t0 ≤ τ ∧ τ ≤ t1 ∧ ∑ x ∈ cube N, vS a x * |w x - u₀ x| ≤ D := by
  have m0 := vS_pos' a0 H
  choose w τ low out using fun k : ℕ => isLow_ex a0 H (cube_ne (N + k))
  have A := fun k => all (N + k) (Nat.le_add_right _ _) _ _ (low k)
  have wU : ∀ k x, w k x ∈ Set.Icc 0 U := fun k x => by
    by_cases hx : x ∈ cube (N + k)
    · exact ⟨(low k).nonneg x hx, (A k).1 x hx⟩
    · rw [out k x hx]; exact ⟨le_rfl, U0⟩
  obtain ⟨p, -, φ, φm, lim⟩ := ((isCompact_univ_pi fun _ : Site => isCompact_Icc (a := (0:ℝ)) (b := U)).prod (isCompact_Icc (a := t0) (b := t1))).tendsto_subseq
    (x := fun k => (w k, τ k)) fun k => ⟨fun x _ => wU k x, (A k).2.1, (A k).2.2.1⟩
  have lw : ∀ x, Tendsto (fun k => w (φ k) x) atTop (𝓝 (p.1 x)) := fun x => ((continuous_apply x).comp continuous_fst).tendsto p |>.comp lim
  have lτ : Tendsto (fun k => τ (φ k)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp lim
  have big : Tendsto (fun k => cube (N + φ k)) atTop atTop := cube_top.comp (tendsto_atTop_mono (fun k => Nat.le_add_left _ _) φm.tendsto_atTop)
  have inn : ∀ x, ∀ᶠ k in atTop, x ∈ cube (N + φ k) := fun x => (big.eventually_ge_atTop {x}).mono fun k h => h (Finset.mem_singleton_self x)
  have pU : ∀ x, p.1 x ∈ Set.Icc 0 U := fun x => isClosed_Icc.mem_of_tendsto (lw x) (.of_forall fun k => wU _ x)
  have sv : Summable (vS a) := summable_of_sum_le (fun x => (m0 x).le) fun S => hv S
  refine ⟨p.1, p.2, ⟨lowI_lim a0 H, sv, fun x => (pU x).1, ?_, fun x => ?_, fun S f => ?_⟩, fun x => (pU x).2, ge_of_tendsto lτ (.of_forall fun k => (A _).2.1), le_of_tendsto lτ (.of_forall fun k => (A _).2.2.1), ?_⟩
  · -- the norm
    have sb : Summable fun x => vS a x * U ^ 2 := sv.mul_right _
    have t := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun k x => vS a x * w (φ k) x ^ 2) (g := fun x => vS a x * p.1 x ^ 2) sb (fun x => ((lw x).pow 2).const_mul _)
      (.of_forall fun k x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (m0 x).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wU _ x).1 (wU _ x).2 2) (m0 x).le)
    have e : ∀ k, ∑' x, vS a x * w (φ k) x ^ 2 = ∑ x ∈ cube (N + φ k), vS a x := fun k => by
      rw [tsum_eq_sum (s := cube (N + φ k)) fun x hx => by rw [out _ x hx]; ring]
      exact (low (φ k)).norm
    simp only [e] at t
    have t2 := sv.hasSum.comp big
    have sp : Summable fun x => vS a x * p.1 x ^ 2 := sb.of_nonneg_of_le (fun x => mul_nonneg (m0 x).le (sq_nonneg _)) fun x => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pU x).1 (pU x).2 2) (m0 x).le
    rw [← tendsto_nhds_unique t t2]; exact sp.hasSum
  · -- the equation
    have sb : Summable fun z => vS a z * lowI l b J a x z * U := (lowI_sum a0 H x).mul_right _
    have b1 : ∀ z, 0 ≤ vS a z * lowI l b J a x z := fun z => mul_nonneg (m0 z).le (lowI_nn a0 H x z)
    have t := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun k z => if x ∈ cube (N + φ k) ∧ z ∈ cube (N + φ k) then vS a z * (lowK l b J a (cube (N + φ k)) x z * w (φ k) z) else 0)
      (g := fun z => vS a z * (lowI l b J a x z * p.1 z)) sb (fun z => by
        have h := (((lowI_lim a0 H x z).comp big).mul (lw z)).const_mul (vS a z)
        refine h.congr' ?_
        filter_upwards [inn x, inn z] with k k1 k2
        simp only [k1, k2, and_self, ite_true, Function.comp_apply])
      (.of_forall fun k z => by
        split_ifs with h
        · have k0 := H.nn _ x h.1 z h.2
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (m0 z).le (mul_nonneg k0 (wU _ z).1)), ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (lowI_ge a0 H h.1 h.2) (m0 z).le) (wU _ z).2 (wU _ z).1 (b1 z)
        · rw [norm_zero]; exact mul_nonneg (b1 z) U0)
    have t2 : Tendsto (fun k => τ (φ k) * w (φ k) x) atTop (𝓝 (p.2 * p.1 x)) := lτ.mul (lw x)
    have e : (fun k => τ (φ k) * w (φ k) x) =ᶠ[atTop] fun k => ∑' z, if x ∈ cube (N + φ k) ∧ z ∈ cube (N + φ k) then vS a z * (lowK l b J a (cube (N + φ k)) x z * w (φ k) z) else 0 := by
      filter_upwards [inn x] with k hx
      rw [tsum_eq_sum (s := cube (N + φ k)) fun z hz => by simp [hz], ← (low (φ k)).eigen x hx]
      exact Finset.sum_congr rfl fun z hz => by simp [hx, hz]
    have sp : Summable fun z => vS a z * (lowI l b J a x z * p.1 z) := sb.of_nonneg_of_le (fun z => by rw [← mul_assoc]; exact mul_nonneg (b1 z) (pU z).1) fun z => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (pU z).2 (b1 z)
    rw [← tendsto_nhds_unique t (t2.congr' e)]; exact sp.hasSum
  · -- the largest eigenvalue
    classical
    have t1 : Tendsto (fun k => ∑ x ∈ S, vS a x * (f x * ∑ z ∈ S, vS a z * (lowK l b J a (cube (N + φ k)) x z * f z))) atTop (𝓝 (∑ x ∈ S, vS a x * (f x * ∑ z ∈ S, vS a z * (lowI l b J a x z * f z)))) :=
      tendsto_finsetSum S fun x _ => ((tendsto_finsetSum S fun z _ => ((((lowI_lim a0 H x z).comp big).mul_const (f z)).const_mul (vS a z))).const_mul (f x)).const_mul (vS a x)
    refine le_of_tendsto_of_tendsto t1 (lτ.mul_const _) ?_
    filter_upwards [big.eventually_ge_atTop S] with k hS
    have h := (low (φ k)).largest fun x => if x ∈ S then f x else 0
    have F : ∀ g : Site → ℝ, ∑ x ∈ cube (N + φ k), (if x ∈ S then g x else 0) = ∑ x ∈ S, g x := fun g => by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
    rw [← F, ← F fun x => vS a x * f x ^ 2]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h.trans (le_of_eq ?_))
    · split_ifs
      · rw [← F]; congr 2; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · ring
    · congr 1; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  · exact le_of_tendsto (tendsto_finsetSum _ fun x _ => (((lw x).sub_const _).abs).const_mul _) (.of_forall fun k => (A _).2.2.2)

/-- The largest eigenvalue increases with the region. -/
lemma tau_mono {A V : Finset Site} (sub : A ⊆ V) (vp : 0 < volL a A) {u w : Site → ℝ} {τ τ' : ℝ} (hu : IsLow l b J a A u τ) (hw : IsLow l b J a V w τ') : τ ≤ τ' := by
  classical
  have m0 := vS_pos' a0 H
  have h := hw.largest fun x => if x ∈ A then u x else 0
  have F : ∀ g : Site → ℝ, ∑ x ∈ V, (if x ∈ A then g x else 0) = ∑ x ∈ A, g x := fun g => by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 sub]
  have e1 : ∑ x ∈ V, vS a x * (if x ∈ A then u x else 0) ^ 2 = volL a A := by
    rw [← hu.norm, ← F]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have e2 : ∑ x ∈ V, vS a x * ((if x ∈ A then u x else 0) * ∑ z ∈ V, vS a z * (lowK l b J a V x z * if z ∈ A then u z else 0)) = ∑ x ∈ A, vS a x * (u x * ∑ z ∈ A, vS a z * (lowK l b J a V x z * u z)) := by
    rw [← F]; refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [← F]; congr 2; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    · ring
  have h' : ∑ x ∈ A, vS a x * (u x * ∑ z ∈ A, vS a z * (lowK l b J a V x z * u z)) ≤ τ' * volL a A := by rw [← e1, ← e2]; exact h
  have h2 : τ * volL a A ≤ ∑ x ∈ A, vS a x * (u x * ∑ z ∈ A, vS a z * (lowK l b J a V x z * u z)) := by
    rw [← hu.norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (H.mono A V sub x hx z hz) (hu.nonneg z hz)) (m0 z).le
    rw [hu.eigen x hx] at this
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (m0 x).le (hu.nonneg x hx))
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
  exact le_of_mul_le_mul_right (h2.trans h') vp

end one

/-- **Lowest modes of the infinite lattice along a sequence**, and their distance from the ones of the cubes. -/
theorem lowInf_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {u : ℕ → Site → ℝ} {τ : ℕ → ℝ} (s1 : SeqLight l b J a N fun n => cube (N n)) (B1 : BigCube l J a N) (low : LowCube l b J a N u τ) :
    ∃ (w : ℕ → Site → ℝ) (σ : ℕ → ℝ) (U : ℝ) (E : ℕ → ℝ), 0 ≤ U ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (w n) (σ n) ∧ (∀ x, |w n x| ≤ U) ∧ (∀ x, |u n x| ≤ U) ∧
        ∀ Λ : Finset Site, ∑ x ∈ Λ, vS (a n) x * |w n x - u n x| ≤ E n) ∧
      Tendsto (fun n => E n / lamL (l n) (J n)) atTop (𝓝 0) ∧ Tendsto σ atTop (𝓝 (1 / 2)) := by
  classical
  have I0 := I4_pos
  have hl := s1.quartic
  have a0 := s1.pos
  have J0 : ∀ n, 0 < J n := fun n => (s1.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have N0 : ∀ n, (0:ℝ) < N n := fun n => by exact_mod_cast B1.one n
  have τt := (low_unif _ _ _ _ _ _ s1 u τ low.low).2.2
  obtain ⟨C, a₁, a10, lk⟩ := lk_facts
  obtain ⟨K, K0, gap⟩ := gap_seq s1 low.low τt
  obtain ⟨CI, I⟩ := ir_unif
  obtain ⟨U', a₂, U0', a20, sup⟩ := low_sup I
  set U := max U' 1 with hU
  have U1 : 1 ≤ U := le_max_right _ _
  have U0 : 0 < U := by linarith
  have C0 : 0 ≤ C := by
    have := (lk (hl 0) (s1.crit 0) (lt_min (a0 0) a10) (min_le_right _ _)).C0
    exact this
  -- the error
  set e : ℕ → ℝ := fun n => 1 / (a n ^ 2 * N n) + 216 * 256 / (a n * N n) ^ 4 with he
  have e0 : ∀ n, 0 ≤ e n := fun n => by have := a0 n; have := N0 n; simp only [he]; positivity
  have et : Tendsto (fun n => e n / lamL (l n) (J n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => div_nonneg (e0 n) (L0 n).le) ?_ (by simpa using B1.big.const_mul (1 + 216 * 256))
    filter_upwards [s1.lim.eventually_le_const one_pos, low.size.eventually_ge_atTop 1] with n h1 h2
    have p := a0 n; have q := N0 n; have r := L0 n
    have k : a n ^ 2 * N n ≤ (a n * N n) ^ 4 := by
      calc a n ^ 2 * N n = a n * (a n * N n) := by ring
        _ ≤ 1 * (a n * N n) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (a n * N n) ^ 1 := by ring
        _ ≤ _ := pow_le_pow_right₀ h2 (by norm_num)
    have k2 : 216 * 256 / (a n * N n) ^ 4 ≤ 216 * 256 / (a n ^ 2 * N n) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
    calc _ ≤ (1 / (a n ^ 2 * N n) + 216 * 256 / (a n ^ 2 * N n)) / lamL (l n) (J n) := div_le_div_of_nonneg_right (add_le_add le_rfl k2) r.le
      _ = _ := by field_simp
  have lt1 : ∀ᶠ n in atTop, lamL (l n) (J n) ≤ 1 := by
    have h : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (L0 n).le) (fun n => ?_) (by simpa using s1.small.const_mul 4)
      have q0 : 0 ≤ l n / J n ^ 2 := div_nonneg (hl n).le (sq_nonneg _)
      have x1 : 1 ≤ (1 + Real.log (1 + (N n : ℝ))) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))))
      have : lamL (l n) (J n) = 4 * (l n / J n ^ 2) := by unfold lamL; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right q0 x1) (by norm_num)
    exact h.eventually_le_const one_pos
  have et0 : Tendsto e atTop (𝓝 0) := squeeze_zero' (.of_forall e0) (lt1.mono fun n h => by rw [le_div_iff₀ (L0 n)]; exact mul_le_of_le_one_right (e0 n) h) et
  set c1 := 4 * U ^ 2 * C / (I4 / 2) with hc1
  set c2 := (U * ((1 + U ^ 2) + (U + U ^ 3) * (K * (4 * (4 * U ^ 2 * C / (I4 / 2)) * U * (I4 + 1) + 8 * U * C))) / (I4 / 2) * (I4 + 1) + K * (4 * (4 * U ^ 2 * C / (I4 / 2)) * U * (I4 + 1) + 8 * U * C)) with hc2
  have ev : ∀ᶠ n in atTop, ∃ (w : Site → ℝ) (σ : ℝ), (IsLowInf (l n) (b n) (J n) (a n) w σ ∧ (∀ x, |w x| ≤ U) ∧ (∀ x, |u n x| ≤ U) ∧ ∀ Λ : Finset Site, ∑ x ∈ Λ, vS (a n) x * |w x - u n x| ≤ (c2 + U) * e n) ∧ τ n ≤ σ ∧ σ ≤ τ n + c1 * e n := by
    have sm : Tendsto (fun n => U ^ 2 * e n) atTop (𝓝 0) := by simpa using et0.const_mul (U ^ 2)
    obtain ⟨_, a₃, _, a30, _, h3⟩ := vol_ev one_pos
    filter_upwards [low.low, gap, vol_ok s1, s1.lim.eventually_le_const a10, s1.lim.eventually_le_const a20, τt.eventually_const_le (by norm_num : (1:ℝ) / 4 < 1 / 2), sm.eventually_le_const (by positivity : 0 < I4 / 2 / 2), s1.lim.eventually_le_const a30]
      with n g1 g2 g3 g4 g5 g6 g7 g8
    have an := a0 n
    have H := lk (hl n) (s1.crit n) an g4
    have m0 := vS_pos' an H
    have uU : ∀ x ∈ cube (N n), u n x ≤ U := fun x hx => (sup (hl n) (s1.crit n) an g5 g6 g1 x hx).trans (le_max_left _ _)
    have uU' : ∀ x, |u n x| ≤ U := fun x => by
      by_cases hx : x ∈ cube (N n)
      · rw [abs_of_nonneg (g1.nonneg x hx)]; exact uU x hx
      · rw [low.out n x hx, abs_zero]; exact U0.le
    have v1 := (g3 _ (Finset.Subset.refl _)).1
    have vt : ∀ V : Finset Site, volL (a n) V - volL (a n) (cube (N n)) ≤ 216 * 256 / (a n * N n) ^ 4 := fun V => by
      have ve : ∀ S : Finset Site, volL (a n) S = ∑ x ∈ S, vS (a n) x := fun S => rfl
      have h := vol_tail an (B1.one n) V
      have h2 : volL (a n) V ≤ ∑ x ∈ V \ zb (N n), ms (a n) x + volL (a n) (cube (N n)) := by
        simp only [ve, vS_ms]
        rw [← sum_cut V (zb (N n)), add_comm]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => (ms_pos an x).le)
      linarith
    have e1 : 1 / (a n ^ 2 * N n) ≤ e n := le_add_of_nonneg_right (by have := N0 n; positivity)
    have e2 : 216 * 256 / (a n * N n) ^ 4 ≤ e n := le_add_of_nonneg_left (by have := N0 n; positivity)
    have hv2 : ∀ V : Finset Site, volL (a n) V ≤ I4 + 1 := fun V => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact (h3 (a n) an g8 V).1
    obtain ⟨w, σ, h1, h2, h3, h4, h5⟩ := lowInf_ex an H (N := N n) (U := U) (t0 := τ n) (t1 := τ n + c1 * e n) (v2 := I4 + 1) (D := c2 * e n) (u₀ := u n) U0.le hv2 fun M hM w τ' hw => by
      have sub : cube (N n) ⊆ cube M := zb_sub hM
      have t1 := tau_mono an H sub (by linarith) g1 hw
      have wU : ∀ x ∈ cube M, w x ≤ U := fun x hx => (sup (hl n) (s1.crit n) an g5 (g6.trans t1) hw x hx).trans (le_max_left _ _)
      obtain ⟨-, k1, k2⟩ := close_core an H (B1.one n) sub g1 hw g2 K0 U1 uU wU g6 (by positivity : 0 < I4 / 2) v1 (hv2 _) e1 ((vt _).trans e2) g7
      exact ⟨wU, t1, by rw [hc1]; linarith, k2⟩
    refine ⟨w, σ, ⟨h1, fun x => by rw [abs_of_nonneg (h1.nonneg x)]; exact h2 x, uU', fun Λ => ?_⟩, h3, h4⟩
    rw [← sum_cut Λ (cube (N n))]
    have q1 : ∑ x ∈ Λ \ cube (N n), vS (a n) x * |w x - u n x| ≤ U * e n := by
      have h := (vol_tail an (B1.one n) Λ).trans e2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h U0.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [low.out n x (Finset.mem_sdiff.1 hx).2, sub_zero, abs_of_nonneg (h1.nonneg x), ← vS_ms, mul_comm]
      exact mul_le_mul_of_nonneg_right (h2 x) (m0 x).le
    have q2 : ∑ x ∈ Λ ∩ cube (N n), vS (a n) x * |w x - u n x| ≤ c2 * e n :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => mul_nonneg (m0 x).le (abs_nonneg _)).trans h5
    linarith
  have ev' : ∀ᶠ n in atTop, ∃ q : (Site → ℝ) × ℝ, (IsLowInf (l n) (b n) (J n) (a n) q.1 q.2 ∧ (∀ x, |q.1 x| ≤ U) ∧ (∀ x, |u n x| ≤ U) ∧ ∀ Λ : Finset Site, ∑ x ∈ Λ, vS (a n) x * |q.1 x - u n x| ≤ (c2 + U) * e n) ∧ τ n ≤ q.2 ∧ q.2 ≤ τ n + c1 * e n :=
    ev.mono fun n ⟨w, σ, h⟩ => ⟨(w, σ), h⟩
  obtain ⟨p, hp⟩ := ev'.choice
  refine ⟨fun n => (p n).1, fun n => (p n).2, U, fun n => (c2 + U) * e n, U0.le, hp.mono fun n h => h.1, ?_, ?_⟩
  · have := et.const_mul (c2 + U)
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' τt (by simpa using τt.add (et0.const_mul c1)) (hp.mono fun n h => h.2.1) (hp.mono fun n h => h.2.2)

end FlatTriviality
