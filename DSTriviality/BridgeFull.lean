module

public import DSTriviality.ModeInf

/-!
# Light fields on the infinite lattice, with its own lowest mode

`mode_move`: the characteristic functions change little if `u` is replaced by a function that is close to it in `L¹`, uniformly in the region.  So the law for the lowest modes of the cubes gives the law for the ones of the infinite lattice (`light_full`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The constant of `mode_move`. -/
noncomputable def KM (C R U D : ℝ) : ℝ := (D * U * (2 * U) + D * (2 * U * (I4 + 1)) * (2 / I4) * U + 1) * (2 * D * U) * (R * C)

/-- **The characteristic function as a function of `u`**, in one region. -/
theorem mode_move {l b J a A C R Q : ℝ} {N : ℕ} {Λ : Finset Site} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (H : Fk l b J a A N Λ C R Q) (R0 : 0 < R)
    {U : ℝ} (U0 : 0 ≤ U) {w w' : Site → ℝ} (hw : ∀ x, |w x| ≤ U) (hw' : ∀ x, |w' x| ≤ U) {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (t : ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    |cosL l b J a (2 - A) w t f Λ - cosL l b J a (2 - A) w' t f Λ| ≤ KM C R U D * ((∑ x ∈ Λ, vS a x * |w x - w' x|) / √(lamL l J)) / δ + δ := by
  have I0 := I4_pos
  have L0 : 0 < √(lamL l J) := Real.sqrt_pos.2 (lam_pos hl J0)
  have m0 : ∀ x, 0 < vS a x := fun x => by rw [vS_ms]; exact ms_pos a0 x
  set V := volL a Λ with hV
  have V0 : 0 < V := by have := H.vL; linarith
  have Ve : V = ∑ x ∈ Λ, vS a x := rfl
  set Δ := ∑ x ∈ Λ, vS a x * |w x - w' x| with hΔ
  have Δ0 : 0 ≤ Δ := Finset.sum_nonneg fun x _ => mul_nonneg (m0 x).le (abs_nonneg _)
  have dd : ∀ x, |w x - w' x| ≤ 2 * U := fun x => (abs_sub _ _).trans (by linarith [hw x, hw' x])
  have Δ1 : Δ ≤ 2 * U * (I4 + 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left H.vU (by positivity))
    change _ ≤ 2 * U * V
    rw [Ve, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (dd x) (m0 x).le
  set S : (Site → ℝ) → ℝ := fun w => ∑ z ∈ Λ, vS a z * (f (stereo fun i => a * z i) * w z) with hS
  have S1 : |S w| ≤ D * U * V := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Ve, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (m0 z), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hf _) (hw z) (abs_nonneg _) D0) (m0 z).le
  have S2' : |S w - S w'| ≤ D * Δ := by
    simp only [hS]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hΔ, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (m0 z)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf (stereo fun i => a * z i)) (abs_nonneg (w z - w' z))) (m0 z).le
    linarith
  set σ : Site → ℝ := fun x => rhoL l J a Λ w t f x - rhoL l J a Λ w' t f x with hσ
  have σe : ∀ x, |σ x| ≤ D * U * |w x - w' x| + D * Δ / V * U := fun x => by
    have e : σ x = -(S w / V * (w x - w' x)) + -((S w - S w') / V * w' x) := by simp only [hσ, hS]; unfold rhoL; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_div, abs_of_pos V0]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ V0).2 S1) (abs_nonneg _)
    · rw [abs_neg, abs_mul, abs_div, abs_of_pos V0]
      exact mul_le_mul (div_le_div_of_nonneg_right S2' V0.le) (hw' x) (abs_nonneg _) (by positivity)
  set P := D * U * (2 * U) + D * (2 * U * (I4 + 1)) * (2 / I4) * U + 1 with hP
  have P1 : 1 ≤ P := le_add_of_nonneg_left (by positivity)
  have P0 : 0 < P := by linarith
  have σP : ∀ x, |σ x / P| ≤ 1 := fun x => by
    rw [abs_div, abs_of_pos P0, div_le_one P0]
    refine (σe x).trans ?_
    have k1 := mul_le_mul_of_nonneg_left (dd x) (mul_nonneg D0 U0)
    have k2 : D * Δ / V ≤ D * (2 * U * (I4 + 1)) * (2 / I4) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul (mul_le_mul_of_nonneg_left Δ1 D0) ?_ (by positivity) (by positivity)
      rw [div_le_div_iff₀ V0 I0]; have := H.vL; linarith
    have := mul_le_mul_of_nonneg_right k2 U0
    linarith
  have σs : ∑ x ∈ Λ, vS a x * |σ x / P| ≤ 2 * D * U * Δ / P := by
    have h1 : ∑ x ∈ Λ, vS a x * |σ x| ≤ 2 * D * U * Δ := by
      calc _ ≤ ∑ x ∈ Λ, (D * U * (vS a x * |w x - w' x|) + D * Δ / V * U * vS a x) := Finset.sum_le_sum fun x _ => by
            have := mul_le_mul_of_nonneg_left (σe x) (m0 x).le; linarith
        _ = D * U * Δ + D * Δ / V * U * V := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Ve]
        _ = _ := by field_simp; ring
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h1 P0.le)
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by rw [abs_div, abs_of_pos P0]; ring
  have Qb : Q ≤ C / √(lamL l J) := by rw [le_div_iff₀ L0, mul_comm]; exact H.QC
  have E : gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a Λ σ φ ^ 2) ≤ KM C R U D * (Δ / √(lamL l J)) := by
    have e1 : ∀ φ, Lf J a Λ σ φ ^ 2 = P ^ 2 * Lf J a Λ (fun x => σ x / P) φ ^ 2 := fun φ => by
      rw [← mul_pow, ← Lf_smul]; congr 2; ext x; field_simp
    simp only [e1]
    have e2 : gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => P ^ 2 * Lf J a Λ (fun x => σ x / P) φ ^ 2) = P ^ 2 * gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ fun φ => Lf J a Λ (fun x => σ x / P) φ ^ 2 := by
      rw [to_all hl J0 a0, to_all hl J0 a0, avg_smul']
    rw [e2]
    calc _ ≤ P ^ 2 * (2 * D * U * Δ / P * (R * Q)) := mul_le_mul_of_nonneg_left ((H.l1 _ σP).trans (mul_le_mul_of_nonneg_right σs (mul_nonneg R0.le H.Q0))) (sq_nonneg _)
      _ ≤ P ^ 2 * (2 * D * U * Δ / P * (R * (C / √(lamL l J)))) := by gcongr
      _ = _ := by unfold KM; rw [← hP]; field_simp
  unfold cosL
  simp only [obs]
  exact (site_cos hl J0 a0 Λ A _ _ δ0).trans (add_le_add (div_le_div_of_nonneg_right E δ0.le) le_rfl)

/-- **The infinite lattice** at a fixed `n`, for all bounded functions `w`. -/
theorem lim_allC {l b J a m : ℕ → ℝ} {N : ℕ → ℕ} {R : ℝ} (s : CubeSeq l b J a (fun n => 2 - m n) N R) (B : BigCube l J a N) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    :
    ∀ᶠ n in atTop, ∀ {U : ℝ}, 0 ≤ U → ∀ {f : S4 → ℝ} {D : ℝ}, 0 ≤ D → (∀ p, |f p| ≤ D) → ∀ t : ℝ, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) w t f) atTop (𝓝 L) := by
  classical
  have mA : ∀ n, m n = 2 - (2 - m n) := fun n => by ring
  have L := lim_core' s B (K := K) (by simpa only [sub_sub_cancel] using hS)
  simp only [sub_sub_cancel] at L
  rw [funext mA] at hS
  obtain ⟨C, Q, C0, ev⟩ := facts_core s B hS
  have R0 := s.R0
  filter_upwards [L, ev] with n h1 ⟨_, _, C', Q', G', N', C0', _, h2⟩ U U0 f D D0 hf t w hw
  have J0 : 0 < J n := (s.crit n).1.1
  have L0 : 0 < √(lamL (l n) (J n)) := Real.sqrt_pos.2 (lam_pos (s.quartic n) J0)
  have an := s.pos n
  set KK := KM C' R U D with hKK
  have KK0 : 0 ≤ KK := by have := I4_pos; rw [hKK]; unfold KM; positivity
  -- cutting off `w`
  have cut : ∀ M : ℕ, N' ≤ M → ∀ Λ : Finset Site, cube M ⊆ Λ → ∀ δ : ℝ, 0 < δ →
      |cosL (l n) (b n) (J n) (a n) (m n) w t f Λ - cosL (l n) (b n) (J n) (a n) (m n) (fun x => if x ∈ cube M then w x else 0) t f Λ| ≤ KK * (U * (216 * 256 / (a n * M) ^ 4) / √(lamL (l n) (J n))) / δ + δ := fun M hM Λ hΛ δ δ0 => by
    have F := (h2 M hM).1 Λ hΛ
    have k := mode_move (s.quartic n) J0 an F R0 U0 hw (w' := fun x => if x ∈ cube M then w x else 0) (fun x => by split_ifs; exacts [hw x, by rw [abs_zero]; exact U0]) D0 hf t δ0
    rw [← mA] at k
    refine k.trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ L0.le) KK0) δ0.le) le_rfl)
    have ve : ∀ S : Finset Site, volL (a n) S = ∑ x ∈ S, vS (a n) x := fun S => rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left F.dt U0)
    have vd : volL (a n) Λ - volL (a n) (cube M) = ∑ x ∈ Λ \ cube M, vS (a n) x := by rw [ve, ve, ← Finset.sum_sdiff hΛ, add_sub_cancel_right]
    rw [vd, ← Finset.sum_sdiff hΛ, Finset.mul_sum, Finset.sum_eq_zero (s := cube M) fun x hx => by simp [hx], add_zero]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [ite_eq_right (Finset.mem_sdiff.1 hx).2, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw x) (by rw [vS_ms]; exact (ms_pos an x).le)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε ε0 => ?_)
  have inv : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have tm : Tendsto (fun M : ℕ => KK * (U * (216 * 256 / (a n * M) ^ 4) / √(lamL (l n) (J n))) / (ε / 8)) atTop (𝓝 0) := by
    have := (inv.pow 4).const_mul (KK * (U * (216 * 256 / a n ^ 4) / √(lamL (l n) (J n))) / (ε / 8))
    rw [zero_pow (by norm_num), mul_zero] at this
    exact this.congr fun M => by rw [one_div_pow, mul_pow]; ring
  obtain ⟨M, M1, M2⟩ := ((tm.eventually_le_const (by positivity : 0 < ε / 8)).and (eventually_ge_atTop N')).exists
  obtain ⟨X, hX⟩ := h1 U0 D0 hf t (fun x => if x ∈ cube M then w x else 0) (fun x => by split_ifs; exacts [hw x, by rw [abs_zero]; exact U0]) M fun x hx => ite_eq_right hx
  obtain ⟨Λ0, h0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hX (ε / 8) (by positivity))
  refine ⟨Λ0 ∪ cube M, fun Λ hΛ => ?_⟩
  have c1 := cut M M2 Λ (Finset.subset_union_right.trans hΛ) (ε / 8) (by positivity)
  have c2 := cut M M2 (Λ0 ∪ cube M) Finset.subset_union_right (ε / 8) (by positivity)
  have c3 := h0 Λ (Finset.subset_union_left.trans hΛ)
  have c4 := h0 (Λ0 ∪ cube M) Finset.subset_union_left
  rw [Real.dist_eq, abs_lt] at c3 c4
  rw [abs_le] at c1 c2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]

theorem lim_all' {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    :
    ∀ᶠ n in atTop, ∀ {U : ℝ}, 0 ≤ U → ∀ {f : S4 → ℝ} {D : ℝ}, 0 ≤ D → (∀ p, |f p| ≤ D) → ∀ t : ℝ, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) w t f) atTop (𝓝 L) := by
  obtain ⟨R, S⟩ := cube_seq s (A := fun n => 2 - m n) (by simpa using m0.const_sub 2)
  exact lim_allC S B hS

/-- The same for one function. -/
theorem lim_all {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    {U : ℝ} (U0 : 0 ≤ U) {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) w t f) atTop (𝓝 L) := by
  exact (lim_all' s B m0 hS).mono fun n h => h U0 D0 hf t

/-- **The lowest modes of the infinite lattice, and the law with them** for all masses for which the law of the average is known in the cubes. -/
theorem full_core {l b J a : ℕ → ℝ} (s : SeqInf l b J a) : ∃ (N : ℕ → ℕ) (w : ℕ → Site → ℝ) (σ : ℕ → ℝ) (U : ℝ) (e : ℕ → ℝ),
    Tendsto (fun n => a n * N n) atTop atTop ∧ SeqLight l b J a N (fun n => cube (N n)) ∧ BigCube l J a N ∧ 0 ≤ U ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (w n) (σ n) ∧ ∀ x, |w n x| ≤ U) ∧ Tendsto σ atTop (𝓝 (1 / 2)) ∧
    Tendsto e atTop (𝓝 0) ∧ (∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * (w n x - 1) ^ 2 ≤ e n) ∧
    ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) → InfLaw l b J a N w m κ := by
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have Lt := (inf_lam s).1
  obtain ⟨N, u, τ, low, s1, B1, core⟩ := inf_core s
  obtain ⟨w, σ, U, E, U0, ev, Et, σt⟩ := lowInf_seq s1 B1 low
  have E0 : ∀ᶠ n in atTop, 0 ≤ E n := ev.mono fun n h => by simpa using h.2.2.2 ∅
  have Et' : Tendsto (fun n => E n / √(lamL (l n) (J n))) atTop (𝓝 0) := by
    refine squeeze_zero' (E0.mono fun n h => div_nonneg h (Real.sqrt_nonneg _)) ?_ Et
    filter_upwards [E0, Lt.eventually_le_const one_pos] with n h1 h2
    exact div_le_div_of_nonneg_left h1 (L0 n) (Real.le_sqrt_of_sq_le (by nlinarith [L0 n]))
  have Et0 : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero' E0 ?_ Et
    filter_upwards [E0, Lt.eventually_le_const one_pos] with n h1 h2
    rw [le_div_iff₀ (L0 n)]; exact mul_le_of_le_one_right h1 h2
  -- the mode tends to one
  set e : ℕ → ℝ := fun n => 2 * (2 * U) * E n + 2 * (∑ x ∈ cube (N n), vS (a n) x * (u n x - 1) ^ 2 + 216 * 256 / (a n * N n) ^ 4) with he
  have et : Tendsto e atTop (𝓝 0) := by
    have h1 := Et0.const_mul (2 * (2 * U))
    have h2 : Tendsto (fun n => 216 * 256 / (a n * N n) ^ 4) atTop (𝓝 0) := ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp low.size).const_div_atTop _
    have h3 := (low.one.add h2).const_mul 2
    simpa using h1.add h3
  have one : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * (w n x - 1) ^ 2 ≤ e n := by
    classical
    filter_upwards [ev] with n ⟨_, h1, h2, h3⟩ S
    have m0 : ∀ x, 0 ≤ vS (a n) x := fun x => by rw [vS_ms]; exact (ms_pos (a0 n) x).le
    have k1 : ∑ x ∈ S, vS (a n) x * (w n x - u n x) ^ 2 ≤ 2 * U * E n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h3 S) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have : |w n x - u n x| ≤ 2 * U := (abs_sub _ _).trans (by linarith [h1 x, h2 x])
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (abs_nonneg (w n x - u n x))) (m0 x)
      rw [abs_mul_abs_self] at this
      linarith
    have k2 : ∑ x ∈ S, vS (a n) x * (u n x - 1) ^ 2 ≤ ∑ x ∈ cube (N n), vS (a n) x * (u n x - 1) ^ 2 + 216 * 256 / (a n * N n) ^ 4 := by
      rw [← sum_cut S (cube (N n))]
      refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => mul_nonneg (m0 x) (sq_nonneg _)) ?_
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_)) (vol_tail (a0 n) (B1.one n) S)
      rw [low.out n x (Finset.mem_sdiff.1 hx).2, vS_ms]; ring
    calc _ ≤ ∑ x ∈ S, (2 * (vS (a n) x * (w n x - u n x) ^ 2) + 2 * (vS (a n) x * (u n x - 1) ^ 2)) := Finset.sum_le_sum fun x _ => by
          have : (w n x - 1) ^ 2 ≤ 2 * (w n x - u n x) ^ 2 + 2 * (u n x - 1) ^ 2 := by nlinarith [sq_nonneg ((w n x - u n x) - (u n x - 1))]
          have := mul_le_mul_of_nonneg_left this (m0 x); linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp only [he]; linarith
  refine ⟨N, w, σ, U, e, low.size, s1, B1, U0, ev.mono fun n h => ⟨h.1, h.2.1⟩, σt, et, one, fun κ m m0 law => ?_⟩
  have H := core κ m m0 law
  refine ⟨H.avg, fun F hF c t => ?_⟩
  obtain ⟨D, D0, hD⟩ := gLap_bd hF
  have fD : ∀ p : S4, |(fun p : S4 => -sphLap F p + c) p| ≤ D + |c| := fun p => (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact (hD p).2.1) le_rfl)
  have D0' : 0 ≤ D + |c| := by positivity
  have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
  have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c) atTop (𝓝 L) := by
    filter_upwards [lim_all s1 B1 m0 hS U0 D0' fD t, ev] with n h k using h (w n) k.2.1
  set X := Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (t * y) with hX
  have cl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - X| < ε := fun ε ε0 => by
    have mA : ∀ n, m n = 2 - (2 - (m n)) := fun n => by ring
    have At : Tendsto (fun n => 2 - (m n)) atTop (𝓝 2) := by simpa using m0.const_sub 2
    have hS' : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - (2 - (m n)))) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ (meanL κ fun y => y ^ 2) + 1 :=
      hS.mono fun n h => by rw [← mA]; exact h
    obtain ⟨C, R, Q, C0, R0, fk⟩ := facts s1 B1 At hS'
    have K0 : 0 ≤ KM C R U (D + |c|) := by have := I4_pos; unfold KM; positivity
    have small : Tendsto (fun n => KM C R U (D + |c|) * (E n / √(lamL (l n) (J n))) / (ε / 4)) atTop (𝓝 0) := by simpa using (Et'.const_mul (KM C R U (D + |c|))).div_const (ε / 4)
    filter_upwards [((H.modes F hF c t).1 (ε / 4) (by positivity)), fk, ev, small.eventually_le_const (by positivity : 0 < ε / 4)] with n h1 ⟨_, h2, _⟩ ⟨_, k1, k2, k3⟩ h4 Λ hΛ
    have q1 := (h1 Λ hΛ).1
    have q2 := mode_move (hl n) (J0 n) (a0 n) (h2 Λ hΛ) R0 U0 k1 k2 D0' fD t (by positivity : 0 < ε / 4)
    rw [← mA] at q2
    have q3 : KM C R U (D + |c|) * ((∑ x ∈ Λ, vS (a n) x * |w n x - u n x|) / √(lamL (l n) (J n))) / (ε / 4) ≤ KM C R U (D + |c|) * (E n / √(lamL (l n) (J n))) / (ε / 4) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (k3 Λ) (Real.sqrt_nonneg _)) K0) (by positivity)
    have := abs_sub_le (cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) (cosL (l n) (b n) (J n) (a n) (m n) (u n) t (fun p => -sphLap F p + c) Λ) X
    linarith
  refine ⟨fun ε ε0 => (cl ε ε0).mono fun n h Λ hΛ => ⟨h Λ hΛ, ?_⟩, ?_⟩
  · unfold sinL
    simp only [obs]
    have := site_sin (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - (m n)) (rhoL (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c)
    rwa [sub_sub_cancel] at this
  · refine ⟨fun n => limUnder atTop (cosL (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c), r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
    filter_upwards [r2, cl (ε / 2) (half_pos ε0)] with n h1 h2
    have h := ((tendsto_nhds_limUnder h1).sub_const X).abs
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
    filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le

/-- **Light fields on the infinite lattice.** -/
theorem light_full : LightFull := by
  intro l b J a s
  have a0 := s.pos
  obtain ⟨N, w, σ, U, e, size, s1, -, -, ev, σt, et, one, core⟩ := full_core s
  have t0 : ∀ n x, 0 ≤ vS (a n) x * (w n x - 1) ^ 2 := fun n x => mul_nonneg (by rw [vS_ms]; exact (ms_pos (a0 n) x).le) (sq_nonneg _)
  have sone : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (w n x - 1) ^ 2 := one.mono fun n h => summable_of_sum_le (t0 n) h
  refine ⟨N, w, σ, size, ev.mono fun n h => h.1, σt, sone, squeeze_zero' (.of_forall fun n => tsum_nonneg (t0 n)) (by filter_upwards [one, sone] with n h1 h2 using h2.tsum_le_of_sum_le h1) et, fun κ => ?_⟩
  obtain ⟨m, mt, ex, h⟩ := exact_seq s s1 core κ
  refine ⟨m, mt, ex, fun θ => ?_⟩
  obtain ⟨mθ, law⟩ := h θ
  have H := core (κ + θ) _ mθ law
  exact ⟨H.avg, H.modes⟩

end FlatTriviality
