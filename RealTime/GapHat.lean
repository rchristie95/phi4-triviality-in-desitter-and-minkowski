import RealTime.GapMod
import RealTime.GapUniq
import DSTriviality.CritScale

/-!
# The Fourier transform of the critical two-point function

`crit_hat`: for `p ≠ 0` in the cube `(-π, π)⁴` the Fourier transforms at the couplings `J < J_c` converge as `J ↑ J_c`.  The limit is continuous and integrable, and its
Fourier coefficients are the values of the critical two-point function.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

/-- A pointwise bounded, pointwise equicontinuous sequence has a pointwise convergent subsequence. -/
theorem subseq {D : Set (Fin 4 → ℝ)} {f : ℕ → (Fin 4 → ℝ) → ℝ} (bd : ∀ p ∈ D, ∃ B, ∀ᶠ n in atTop, |f n p| ≤ B)
    (eq : ∀ p ∈ D, ∀ ε > 0, ∃ δ > 0, ∀ q, dist q p < δ → q ∈ D ∧ ∀ᶠ n in atTop, |f n p - f n q| < ε) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : (Fin 4 → ℝ) → ℝ, ∀ p ∈ D, Tendsto (fun n => f (φ n) p) atTop (𝓝 (g p)) := by
  classical
  choose! B hB using bd
  set c : (Fin 4 → ℚ) → Fin 4 → ℝ := fun q j => q j with hc
  set G : ℕ → (Fin 4 → ℚ) → ℝ := fun n q => max (-|B (c q)|) (min (f n (c q)) |B (c q)|) with hG
  have comp : IsCompact (Set.pi Set.univ fun q : Fin 4 → ℚ => Set.Icc (-|B (c q)|) |B (c q)|) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, -, φ, mono, hφ⟩ := comp.tendsto_subseq (x := G) fun n q _ => ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (B (c q))]) (min_le_right _ _)⟩
  have rat : ∀ q : Fin 4 → ℚ, c q ∈ D → Tendsto (fun n => f (φ n) (c q)) atTop (𝓝 (g q)) := fun q q0 => by
    refine ((tendsto_pi_nhds.1 hφ) q).congr' ?_
    filter_upwards [mono.tendsto_atTop.eventually (hB _ q0)] with n hn
    have := abs_le.1 (hn.trans (le_abs_self _))
    change max _ (min _ _) = _
    rw [min_eq_left this.2, max_eq_right this.1]
  have cau : ∀ p ∈ D, ∃ y, Tendsto (fun n => f (φ n) p) atTop (𝓝 y) := fun p hp => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε ε0 => ?_)
    obtain ⟨δ, δ0, hδ⟩ := eq p hp (ε / 4) (by positivity)
    choose q hq using fun l => exists_rat_btwn (show p l < p l + δ by linarith)
    have pq : dist (c q) p < δ := (dist_pi_lt_iff δ0).2 fun l => by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(hq l).1, (hq l).2]
    obtain ⟨qD, ev⟩ := hδ _ pq
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff'.1 (rat q qD).cauchySeq (ε / 4) (by positivity)
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (mono.tendsto_atTop.eventually ev)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a1 := abs_lt.1 (hN2 n ((le_max_right _ _).trans hn))
    have a2 := abs_lt.1 (hN2 _ (le_max_right N1 N2))
    have b1 := abs_lt.1 (hN1 n ((le_max_left _ _).trans hn))
    have b2 := abs_lt.1 (hN1 _ (le_max_left N1 N2))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  choose! y hy using cau
  exact ⟨φ, mono, y, hy⟩

/-- The cube `(-π, π)⁴` without zero. -/
def D0 : Set (Fin 4 → ℝ) := {p | p ≠ 0 ∧ ∀ i, |p i| < Real.pi}

lemma D0_abs (p : Fin 4 → ℝ) : (fun i => |p i|) ∈ D0 ↔ p ∈ D0 := by
  have : (fun i => |p i|) = 0 ↔ p = 0 := by simp [funext_iff]
  simp only [D0, Set.mem_ofPred_eq, ne_eq, this, abs_abs]

section mod
variable {S : Z4 → ℝ} (h : Fld S) {A : ℝ} (hA : ∀ k, 0 ≤ k → k ≤ Real.pi → Th S k ≤ A)
include h hA

omit h in
lemma Fax_le {d : ℝ} (d0 : 0 < d) (d1 : d ≤ Real.pi) : Fh S (ax1 d) ≤ A / (2 * (1 - Real.cos d)) := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl d1 d0
  rw [Real.cos_zero] at this
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact hA d d0.le d1

omit h hA in
/-- The modulus with a uniform bound. -/
lemma Fh_modA (A : ℝ) {p : Fin 4 → ℝ} (hp : p ∈ D0) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ > 0, ∀ q, dist q p < δ → q ∈ D0 ∧ ∀ (S : Z4 → ℝ), Fld S → (∀ k, 0 ≤ k → k ≤ Real.pi → Th S k ≤ A) → |Fh S p - Fh S q| < ε := by
  obtain ⟨p0, hp⟩ := hp
  have pi0 := Real.pi_pos
  obtain ⟨j, hj⟩ : ∃ j, 0 < |p j| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 p0
    exact ⟨j, abs_pos.2 hj⟩
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun i => |p i|) univ_nonempty
  set η := (Real.pi - |p m|) / 2 with hη
  have η0 : 0 < η := by have := hp m; simp only [hη]; linarith
  have ηp : ∀ i, |p i| ≤ Real.pi - 2 * η := fun i => by have := hm i (mem_univ _); simp only [hη]; linarith
  have η1 : η ≤ Real.pi := by simp only [hη]; linarith [abs_nonneg (p m)]
  set d := |p j| / 2 with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ Real.pi := by have := hp j; simp only [hd]; linarith
  set W : ℝ → ℝ := fun e => 4 * (((1 + e / d) ^ 2 - 1) * (A / (2 * (1 - Real.cos d))) + ((1 + e / η) ^ 2 - 1) * (A / (2 * (1 - Real.cos η)))) with hW
  have Wl : Tendsto W (𝓝 0) (𝓝 0) := by
    have : Continuous W := by simp only [hW]; fun_prop
    have := this.tendsto 0
    simpa [hW] using this
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (Wl.eventually_lt_const ε0)
  refine ⟨min r (min d η), lt_min r0 (lt_min d0 η0), fun q hq => ?_⟩
  set e := dist q p with he
  have e0 : 0 ≤ e := dist_nonneg
  have er : e < r := hq.trans_le (min_le_left _ _)
  have ed : e < d := hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have eη : e < η := hq.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have pq : ∀ l, |p l - q l| ≤ e := fun l => by rw [abs_sub_comm]; exact dist_le_pi_dist q p l
  have t : ∀ l, |q l| ≤ |p l| + e ∧ |p l| ≤ |q l| + e := fun l => by
    have a := abs_sub_abs_le_abs_sub (q l) (p l)
    have b := abs_sub_abs_le_abs_sub (p l) (q l)
    rw [abs_sub_comm] at a
    constructor <;> linarith [pq l]
  refine ⟨⟨fun h => ?_, fun i => by linarith [(t i).1, ηp i]⟩, fun S h hA => ?_⟩
  · have := (t j).2
    rw [h] at this; simp at this; linarith
  · refine (Fh_mod h (d := d) (η := η) (e := e) j d0 (by linarith) pq η0 eη.le (fun l => by linarith [ηp l]) fun l => by linarith [ηp l, (t l).1]).trans_lt (lt_of_le_of_lt ?_ (hr (y := e) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg e0]; exact er)))
    unfold md
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (Fax_le hA d0 d1) (sq1_nonneg d0 e0)) (mul_le_mul_of_nonneg_left (Fax_le hA η0 η1) (sq1_nonneg η0 e0))) (by norm_num)

/-- The dominating function. -/
lemma Fh_dom (s0 : 0 < S 0) {q : Fin 4 → ℝ} (q0 : ∀ j, q j ≠ 0) (hq : ∀ j, |q j| ≤ Real.pi) : Fh S q ≤ A * (Real.pi ^ 2 / 4) * (((1 + Real.pi ^ 2) / 20) ^ 4 * pb q) := by
  have pi3 := Real.pi_gt_three
  have t1 := Th_pos h s0 one_pos (by linarith)
  have A0 : 0 < A := t1.trans_le (hA 1 zero_le_one (by linarith))
  obtain ⟨b, ⟨hb, k⟩ | ⟨j, hj⟩⟩ := ph_dom h one_pos le_rfl t1 q fun k => q0 0 (congrFun k 0)
  · simp only [one_pow, one_mul] at k
    rw [one_div, inv_mul_le_iff₀ t1] at k
    have c := dom_le q0 hb (F := fun _ => 20 / (1 + Real.pi ^ 2)) (fun _ => by positivity) fun j => by
      unfold ub
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by have := pow_le_pow_left₀ (abs_nonneg _) (hq j) 2; rw [sq_abs] at this; linarith)
    rw [prod_const, card_univ, Fintype.card_fin] at c
    have e : ((1 + Real.pi ^ 2) / 20) ^ 4 * (20 / (1 + Real.pi ^ 2)) ^ 4 = 1 := by rw [← mul_pow]; field_simp
    have c2 : 1 + 1 / b ^ 2 ≤ ((1 + Real.pi ^ 2) / 20) ^ 4 * pb q := by
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ ((1 + Real.pi ^ 2) / 20) ^ 4 by positivity)
      refine le_trans (le_of_eq ?_) this
      rw [mul_comm (1 + 1 / b ^ 2), ← mul_assoc, e, one_mul]
    have b0 : 0 ≤ 1 + 1 / b ^ 2 := by positivity
    calc Fh S q ≤ Th S 1 * (Real.pi ^ 2 / 4 * (1 + 1 / b ^ 2)) := k
      _ ≤ A * (Real.pi ^ 2 / 4 * (1 + 1 / b ^ 2)) := mul_le_mul_of_nonneg_right (hA 1 zero_le_one (by linarith)) (by positivity)
      _ ≤ A * (Real.pi ^ 2 / 4 * (((1 + Real.pi ^ 2) / 20) ^ 4 * pb q)) := by gcongr
      _ = _ := by ring
  · rw [one_mul] at hj; exact absurd (hq j) (not_le.2 hj)

end mod

lemma tor_ae : ∀ᵐ p ∂tor4, p ∈ D0 ∧ (∀ j, p j ≠ 0) ∧ ∀ i, |p i| ≤ Real.pi := by
  have e : (tor4 : Measure (Fin 4 → ℝ)) = volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by rw [volume_pi, Measure.restrict_pi_pi]
  rw [e]
  have n : ∀ᵐ p : Fin 4 → ℝ, ∀ j, p j ≠ Real.pi := ae_all_iff.2 fun j => by
    rw [ae_iff]; simp only [not_not]; exact Measure.pi_hyperplane _ j _
  filter_upwards [ae_restrict_of_ae ae_ne, ae_restrict_of_ae n, ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with p h1 h2 h3
  have k : ∀ i, |p i| < Real.pi := fun i => abs_lt.2 ⟨(h3 i trivial).1, lt_of_le_of_ne (h3 i trivial).2 (h2 i)⟩
  exact ⟨⟨fun h => h1 0 (congrFun h 0), k⟩, h1, fun i => (k i).le⟩

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

/-- What is known along a sequence of couplings that tends to the critical coupling from below. -/
lemma hat_seq {J : ℕ → ℝ≥0} (hJ : Tendsto J atTop (𝓝[<] (Jc ρ))) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : (Fin 4 → ℝ) → ℝ, (∀ p ∈ D0, Tendsto (fun n => Fh (GJ ρ (J (φ n))) p) atTop (𝓝 (g p))) ∧
    (∀ p, g (fun i => |p i|) = g p) ∧ ContinuousOn g D0 ∧ Integrable g tor4 ∧ ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x := by
  classical
  set A := 131072 * GJ ρ (Jc ρ) 0 with hA
  have A0 : 0 < A := mul_pos (by norm_num) (GJ_pos hρ hL fin bd 0)
  have lt : ∀ᶠ n in atTop, J n < Jc ρ := hJ.eventually self_mem_nhdsWithin
  have tA : ∀ {J : ℝ≥0}, J < Jc ρ → ∀ k, 0 ≤ k → k ≤ Real.pi → Th (GJ ρ J) k ≤ A := fun h k => TJ_bd hρ hL fin bd h
  have sp : ∀ᶠ n in atTop, 0 < GJ ρ (J n) 0 := ((SS_left hρ hL fin bd 0).comp hJ).eventually_const_lt (GJ_pos hρ hL fin bd 0)
  obtain ⟨φ, mono, g0, hg0⟩ := subseq (D := D0) (f := fun n => Fh (GJ ρ (J n))) (fun p hp => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hp.1
    have hj : 0 < |p j| := abs_pos.2 hj
    refine ⟨A / (2 * (1 - Real.cos |p j|)), lt.mono fun n hn => ?_⟩
    have F := fld_J hρ hL fin bd hn
    rw [abs_of_nonneg (Fh_nonneg F _)]
    exact (Fh_ax F j hj.le le_rfl (hp.2 j).le).trans (Fax_le (tA hn) hj (hp.2 j).le)) fun p hp ε ε0 => by
      obtain ⟨δ, δ0, h⟩ := Fh_modA A hp ε0
      exact ⟨δ, δ0, fun q hq => ⟨(h q hq).1, lt.mono fun n hn => (h q hq).2 _ (fld_J hρ hL fin bd hn) (tA hn)⟩⟩
  set g : (Fin 4 → ℝ) → ℝ := fun p => if p ∈ D0 then g0 p else 0 with hg
  have gl : ∀ p ∈ D0, Tendsto (fun n => Fh (GJ ρ (J (φ n))) p) atTop (𝓝 (g p)) := fun p hp => by simp only [hg, hp, ite_true]; exact hg0 p hp
  have lt' := mono.tendsto_atTop.eventually lt
  have sp' := mono.tendsto_atTop.eventually sp
  have ev : ∀ p, g (fun i => |p i|) = g p := fun p => by
    by_cases hp : p ∈ D0
    · refine tendsto_nhds_unique (gl _ ((D0_abs p).2 hp)) ((gl p hp).congr' (lt'.mono fun n hn => ?_))
      exact Fh_cos (fld_J hρ hL fin bd hn) _ _ fun i => (Real.cos_abs _).symm
    · have := mt (D0_abs p).1 hp
      simp only [hg, hp, this, ite_false]
  have cg : ContinuousOn g D0 := fun p hp => by
    refine Metric.continuousWithinAt_iff.2 fun ε ε0 => ?_
    obtain ⟨δ, δ0, h⟩ := Fh_modA A hp (half_pos ε0)
    refine ⟨δ, δ0, fun {q} _ hq => ?_⟩
    have a := le_of_tendsto ((gl p hp).sub (gl q (h q hq).1)).abs (lt'.mono fun n hn => ((h q hq).2 _ (fld_J hρ hL fin bd hn) (tA hn)).le)
    rw [dist_comm, Real.dist_eq]; linarith
  -- integrals
  set P : (Fin 4 → ℝ) → ℝ := fun q => A * (Real.pi ^ 2 / 4) * (((1 + Real.pi ^ 2) / 20) ^ 4 * pb q) with hP
  have e : (tor4 : Measure (Fin 4 → ℝ)) = volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by rw [volume_pi, Measure.restrict_pi_pi]
  have Pi : Integrable P tor4 := by rw [e]; exact ((pb_int.const_mul _).const_mul _).restrict
  have dom : ∀ᶠ n in atTop, ∀ᵐ p ∂tor4, ‖Fh (GJ ρ (J (φ n))) p‖ ≤ P p := by
    filter_upwards [lt', sp'] with n h1 h2
    filter_upwards [tor_ae] with p hp
    have F := fld_J hρ hL fin bd h1
    rw [Real.norm_eq_abs, abs_of_nonneg (Fh_nonneg F _)]
    exact Fh_dom F (tA h1) h2 hp.2.1 hp.2.2
  have gm : AEStronglyMeasurable g tor4 := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun n => if J (φ n) < Jc ρ then Fh (GJ ρ (J (φ n))) else 0) atTop (fun n => ?_) (tor_ae.mono fun p hp => (gl p hp.1).congr' (lt'.mono fun n hn => by simp only [hn, ite_true]))
    split_ifs with hn
    · exact (Fh_cont (fld_J hρ hL fin bd hn)).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have gi : Integrable g tor4 := Pi.mono' gm (by
    have : ∀ᵐ p ∂tor4, ∀ᶠ n in atTop, ‖Fh (GJ ρ (J (φ n))) p‖ ≤ P p := by
      filter_upwards [tor_ae] with p hp
      filter_upwards [lt', sp'] with n h1 h2
      have F := fld_J hρ hL fin bd h1
      rw [Real.norm_eq_abs, abs_of_nonneg (Fh_nonneg F _)]
      exact Fh_dom F (tA h1) h2 hp.2.1 hp.2.2
    filter_upwards [this, tor_ae] with p h1 h2
    exact le_of_tendsto (gl p h2.1).norm h1)
  refine ⟨φ, mono, g, gl, ev, cg, gi, fun x => ?_⟩
  have l1 : Tendsto (fun n => ∫ p, Fh (GJ ρ (J (φ n))) p * Real.cos (dt p x) ∂tor4) atTop (𝓝 (∫ p, g p * Real.cos (dt p x) ∂tor4)) := by
    refine tendsto_integral_filter_of_dominated_convergence P ?_ ?_ Pi (tor_ae.mono fun p hp => (gl p hp.1).mul_const _)
    · exact lt'.mono fun n hn => ((Fh_cont (fld_J hρ hL fin bd hn)).mul (by unfold dt; fun_prop)).aestronglyMeasurable
    · filter_upwards [dom] with n hn
      filter_upwards [hn] with p hp
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans hp
  have l2 : Tendsto (fun n => (2 * Real.pi) ^ 4 * GJ ρ (J (φ n)) x) atTop (𝓝 ((2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x)) :=
    (((SS_left hρ hL fin bd x).comp hJ).comp mono.tendsto_atTop).const_mul _
  exact tendsto_nhds_unique l1 (l2.congr' (lt'.mono fun n hn => (inversion (fld_J hρ hL fin bd hn) x).symm))

/-- **The Fourier transform at the critical coupling**, as the limit from the subcritical side. -/
theorem crit_hat : ∃ g : (Fin 4 → ℝ) → ℝ, (∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ J) p) (𝓝[<] (Jc ρ)) (𝓝 (g p))) ∧ ContinuousOn g D0 ∧ Integrable g tor4 ∧
    ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x := by
  have nb : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos hρ hL fin bd⟩
  obtain ⟨J, hJ⟩ := exists_seq_tendsto (𝓝[<] (Jc ρ))
  obtain ⟨φ, mono, g, gl, ev, cg, gi, hg⟩ := hat_seq hρ hL fin bd hJ
  refine ⟨g, fun p hp => tendsto_of_subseq_tendsto fun J' hJ' => ?_, cg, gi, hg⟩
  obtain ⟨φ', mono', g', gl', ev', cg', gi', hg'⟩ := hat_seq hρ hL fin bd hJ'
  refine ⟨φ', ?_⟩
  have op : IsOpen D0 := by
    have : D0 = {p | p ≠ 0} ∩ ⋂ i, {p : Fin 4 → ℝ | |p i| < Real.pi} := by ext p; simp [D0]
    rw [this]; exact isOpen_ne.inter (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
  have ic : ∀ {g : (Fin 4 → ℝ) → ℝ}, Integrable g tor4 → ∀ x : Z4, Integrable (fun p => g p * Real.cos (dt p x)) tor4 := fun gi x =>
    gi.mul_bdd (c := 1) (by unfold dt; exact (by fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun p => Real.abs_cos_le_one _)
  have le : ∀ {g g' : (Fin 4 → ℝ) → ℝ}, (∀ p, g (fun i => |p i|) = g p) → (∀ p, g' (fun i => |p i|) = g' p) → ContinuousOn g D0 → ContinuousOn g' D0 → Integrable g tor4 → Integrable g' tor4 →
      (∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x) → (∀ x : Z4, ∫ p, g' p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x) → g p ≤ g' p := fun {g g'} ev ev' cg cg' gi gi' hg hg' => by
    have ap := (D0_abs p).2 hp
    have := uniq (g := fun p => g p - g' p) (gi.sub gi') (fun x => by
      simp only [sub_mul]; rw [integral_sub (ic gi x) (ic gi' x), hg, hg', sub_self]) (fun q => by simp only [ev, ev']) (q := fun i => |p i|) (fun i => abs_nonneg _) (fun i => hp.2 i)
      ((cg.continuousAt (op.mem_nhds ap)).sub (cg'.continuousAt (op.mem_nhds ap)))
    simp only [ev, ev'] at this; linarith
  rw [le_antisymm (le ev ev' cg cg' gi gi' hg hg') (le ev' ev cg' cg gi' gi hg' hg)]
  exact gl' p hp

end crit
end RealTime.Gap
