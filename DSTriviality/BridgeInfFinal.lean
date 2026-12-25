module

public import DSTriviality.BridgeInfMain
public import DSTriviality.BridgeLog

/-!
# Light fields in all regions that contain a large cube, and in the infinite lattice

Proof of `LightInf`.  The masses are compared with the ones for a first, smaller cube; there the exponential moments are controlled uniformly in the region, and this fixes the size of the second cube.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos)
open GS (nphi nphi_law)

set_option maxHeartbeats 2000000

namespace FlatTriviality

lemma avgL_c (l J a : ℝ) (V : Finset Site) (r : ℝ) (φ : Site → ℝ) : Lf J a V (fun _ => r * (√√(lamL l J) / volL a V)) φ = r * avgL l J a V φ := by
  rw [avgL_Lf, ← mul_assoc, ← Lf_smul]; simp only [mul_one]

lemma avgL_1 (l J a : ℝ) (V : Finset Site) (φ : Site → ℝ) : Lf J a V (fun _ => √√(lamL l J) / volL a V) φ = avgL l J a V φ := by
  have := avgL_c l J a V 1 φ
  simpa only [one_mul] using this

/-- The volumes of all regions that contain the cube. -/
lemma vol_ok {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) : ∀ᶠ n in atTop, ∀ V : Finset Site, cube (N n) ⊆ V → I4 / 2 ≤ volL (a n) V ∧ volL (a n) V ≤ I4 + 1 := by
  have I0 := I4_pos
  obtain ⟨r1, a1, r10, a10, -, h1⟩ := vol_ev (half_pos I0)
  obtain ⟨r2, a2, r20, a20, -, h2⟩ := vol_ev one_pos
  filter_upwards [s.grow r1, s.lim.eventually_le_const a10, s.lim.eventually_le_const a20] with n g1 g2 g3 V hV
  have a0 := s.pos n
  have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
  have k2 := (h1 (a n) a0 g2 V).2 fun x hx => hV (g1 x fun i => by
    rw [abs_mul, abs_of_pos a0]
    have : |(x i : ℝ)| ≤ nrm x := by
      have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    exact (mul_le_mul_of_nonneg_left this a0.le).trans hx)
  rw [ve]
  exact ⟨by linarith, (h2 (a n) a0 g3 V).1⟩

lemma sphLap_zero (p : S4) : sphLap (fun _ => (0:ℝ)) p = 0 := by
  unfold sphLap; simp

/-- The laws in all regions that contain the cubes, for the masses `m`. -/
structure InfLaw (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) (κ : ℝ) : Prop where
  avg : ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
    |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) Λ (fun φ => f (avgL (l n) (J n) (a n) Λ φ)) - meanL κ f| < ε
  modes : ∀ F : R5 → ℝ, ContDiff ℝ 3 F → ∀ c s : ℝ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |cosL (l n) (b n) (J n) (a n) (m n) (u n) s (fun p => -sphLap F p + c) Λ - Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (s * y)| < ε ∧
      sinL (l n) (b n) (J n) (a n) (m n) (u n) s (fun p => -sphLap F p + c) Λ = 0) ∧
    ∃ L : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) (u n) s fun p => -sphLap F p + c) atTop (𝓝 (L n))) ∧
      Tendsto L atTop (𝓝 (Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (s * y)))

lemma sq_growth : ∃ C c : ℝ, ∀ y : ℝ, |y ^ 2| ≤ C * Real.exp (c * |y|) := ⟨2, 1, fun y => by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
  rw [abs_of_nonneg (sq_nonneg y), one_mul, ← sq_abs]; nlinarith [abs_nonneg y]⟩

/-- **From the law of the average in the cubes to all regions**, for all masses. -/
theorem inf_core {l b J a : ℕ → ℝ} (s : SeqInf l b J a) : ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), LowCube l b J a N u τ ∧ SeqLight l b J a N (fun n => cube (N n)) ∧ BigCube l J a N ∧
    ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) → InfLaw l b J a N u m κ := by
  have I0 := I4_pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have hl := s.quartic
  have a0 := s.pos
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have Lt := (inf_lam s).1
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp Lt; rw [Real.sqrt_zero] at h; exact h
  -- the first cube
  obtain ⟨s0, B0, -⟩ := cube_ok s (g := fun _ => 1) (fun _ => le_rfl) (by simp)
  obtain ⟨M0, M0t, -, law0⟩ := light_mean.2 _ _ _ _ _ _ s0 0
  have mt : ∀ {M : ℕ → ℝ}, Tendsto M atTop (𝓝 0) → ∀ θ : ℝ, Tendsto (fun n => M n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun h θ => by simpa using h.add (rt.const_mul θ)
  have mean0 := fun (θ : ℝ) (Λ : ℕ → Finset Site) (sub : ∀ n, cube (szN (l n) (J n) (a n) 1) ⊆ Λ n) (f : ℝ → ℝ) (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) =>
    mean_seq s0 B0 (mt M0t θ) (law0 θ) sub cf hf
  -- exponential moments
  obtain ⟨k, kt, hk⟩ := diagN (P := fun n k => ∀ Λ : Finset Site, cube (szN (l n) (J n) (a n) 1) ⊆ Λ →
      gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M0 n + -(k:ℝ) * √(lamL (l n) (J n)))) Λ (fun φ => Real.exp (Lf (J n) (a n) Λ (fun _ => (k:ℝ) + 1) φ)) ≤ Real.exp (1 / (((k:ℝ) + 1) * √(lamL (l n) (J n))))) fun k => by
    have k0 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    set δ : ℝ := 1 / (((k:ℝ) + 1) ^ 3 * (I4 + 1) ^ 2) with hδ
    have δ0 : 0 < δ := by positivity
    obtain ⟨t, t1, ht⟩ := quart_grow (0 + -(k:ℝ)) δ0
    have t0 : 0 < t := by linarith
    have u := unif (N := fun n => szN (l n) (J n) (a n) 1) (F := fun n Λ => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M0 n + -(k:ℝ) * √(lamL (l n) (J n)))) Λ fun φ => Real.exp (t * avgL (l n) (J n) (a n) Λ φ))
      (fun Λ sub => mean0 (-(k:ℝ)) Λ sub (fun y => Real.exp (t * y)) (by fun_prop) ⟨1, t, fun y => by
        rw [abs_of_pos (Real.exp_pos _), one_mul]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self y) t0.le)⟩) one_pos
    have rr : Tendsto (fun n => √√(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp rt; rw [Real.sqrt_zero] at h; exact h
    filter_upwards [u, vol_ok s0, (mt M0t (-(k:ℝ))).eventually_le_const two_pos, rr.eventually_le_const (by positivity : 0 < I4 / 2 / t)] with n h1 h2 h3 h4 Λ hΛ
    obtain ⟨v1, v2⟩ := h2 Λ hΛ
    have v0 : 0 < volL (a n) Λ := by linarith
    have q0 : 0 < √√(lamL (l n) (J n)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (L0 n))
    have r0 : 0 < √(lamL (l n) (J n)) := Real.sqrt_pos.2 (L0 n)
    set m := M0 n + -(k:ℝ) * √(lamL (l n) (J n)) with hm
    have e1 : gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - (2 - m))) Λ (fun φ => Real.exp (Lf (J n) (a n) Λ (fun _ => t * (√√(lamL (l n) (J n)) / volL (a n) Λ)) φ)) ≤ Real.exp (δ * t ^ 2) := by
      simp only [avgL_c, sub_sub_cancel]
      have := (abs_lt.1 (h1 Λ hΛ)).2
      linarith
    set T := ((k:ℝ) + 1) * volL (a n) Λ / (t * √√(lamL (l n) (J n))) with hT
    have T1 : 1 ≤ T := by
      rw [hT, one_le_div (by positivity)]
      have := (le_div_iff₀ t0).1 h4
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) v0.le]
    have g := site_grow (b := b n) (hl n) (J0 n) (a0 n) Λ (A := 2 - m) (by linarith) (fun _ => by positivity) T1 e1
    have e2 : ∀ φ, T * Lf (J n) (a n) Λ (fun _ => t * (√√(lamL (l n) (J n)) / volL (a n) Λ)) φ = Lf (J n) (a n) Λ (fun _ => (k:ℝ) + 1) φ := fun φ => by
      rw [← Lf_smul]; congr 1; ext x; rw [hT]; field_simp
    simp only [e2, sub_sub_cancel] at g
    refine g.trans (Real.exp_le_exp.2 ?_)
    have e3 : T ^ 2 * (δ * t ^ 2) = volL (a n) Λ ^ 2 / (I4 + 1) ^ 2 * (1 / (((k:ℝ) + 1) * √(lamL (l n) (J n)))) := by
      rw [hT, hδ, div_pow, mul_pow t, Real.sq_sqrt r0.le]; field_simp
    rw [e3]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ v0.le v2 2
  -- the second cube
  set g : ℕ → ℝ := fun n => Real.exp (1 / (((k n : ℝ) + 1) * √(lamL (l n) (J n)))) with hg
  have g1 : ∀ n, 1 ≤ g n := fun n => Real.one_le_exp (by positivity)
  have kt' : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp kt
  have gt : Tendsto (fun n => √(lamL (l n) (J n)) * Real.log (g n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => 1 / ((k n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp kt
    refine h.congr fun n => ?_
    have := Real.sqrt_pos.2 (L0 n)
    simp only [hg]; rw [Real.log_exp]; field_simp
  obtain ⟨N, hN, s1, B1, big⟩ : ∃ N : ℕ → ℕ, (∀ n, N n = szN (l n) (J n) (a n) (g n)) ∧ SeqLight l b J a N (fun n => cube (N n)) ∧ BigCube l J a N ∧ Tendsto (fun n => a n * N n) atTop atTop :=
    ⟨fun n => szN (l n) (J n) (a n) (g n), fun _ => rfl, cube_ok s g1 gt⟩
  have sub01 : ∀ n, cube (szN (l n) (J n) (a n) 1) ⊆ cube (N n) := fun n => by rw [hN]; exact szN_mono (hl n) (J0 n) (a0 n) (g1 n)
  obtain ⟨u', τ, low, one, modes⟩ := modes_of_mean s1
  have τt := (low_unif _ _ _ _ _ _ s1 u' τ low).2.2
  classical
  set u : ℕ → Site → ℝ := fun n x => if x ∈ cube (N n) then u' n x else 0 with hu
  have ue : ∀ n, ∀ x ∈ cube (N n), u n x = u' n x := fun n x hx => ite_eq_left hx
  have out : ∀ n, ∀ x ∉ cube (N n), u n x = 0 := fun n x hx => ite_eq_right hx
  have low' : ∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (cube (N n)) (u n) (τ n) := low.mono fun n h => by
    refine ⟨fun x hx => by rw [ue n x hx]; exact h.nonneg x hx, ?_, fun x hx => ?_, h.largest⟩
    · rw [← h.norm]; exact Finset.sum_congr rfl fun x hx => by rw [ue n x hx]
    · rw [ue n x hx, ← h.eigen x hx]; exact Finset.sum_congr rfl fun z hz => by rw [ue n z hz]
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨U, aU, U0, aU0, hU⟩ := low_sup I
  have ub : ∀ᶠ n in atTop, ∀ x, |u n x| ≤ U := by
    filter_upwards [low', τt.eventually_const_le (by norm_num : (1:ℝ) / 4 < 1 / 2), s.lim.eventually_le_const aU0] with n h1 h2 h3 x
    by_cases hx : x ∈ cube (N n)
    · rw [abs_of_nonneg (h1.nonneg x hx)]; exact hU (hl n) (s.crit n) (a0 n) h3 h2 h1 x hx
    · rw [out n x hx, abs_zero]; exact U0.le
  refine ⟨N, u, τ, ⟨big, low', out, one.congr fun n => Finset.sum_congr rfl fun x hx => by rw [ue n x hx]⟩, s1, B1, fun κ m mθ law => ?_⟩
  -- the masses
  have ge' : ∀ᶠ n in atTop, M0 n + (κ - 1) * √(lamL (l n) (J n)) ≤ m n := by
    have h := mean0 (κ - 1) (fun n => cube (N n)) sub01 (fun y => y ^ 2) (by fun_prop) sq_growth
    have h' := law (fun y => y ^ 2) (by fun_prop) sq_growth
    have lt : meanL κ (fun y => y ^ 2) < meanL (0 + (κ - 1)) fun y => y ^ 2 := by
      rw [meanL_eq, meanL_eq]; exact qav_anti I0 (mul_lt_mul_of_pos_right (by linarith) I0)
    obtain ⟨z, z1, z2⟩ := exists_between lt
    filter_upwards [h.eventually_const_lt z2, h'.eventually_lt_const z1, (mt M0t (κ - 1)).eventually_le_const two_pos, vol_ok s1] with n h1 h2 h3 h4
    by_contra hc
    have v0 : 0 < volL (a n) (cube (N n)) := by linarith [(h4 _ (Finset.Subset.refl _)).1]
    have k := (site_mass (b := b n) (hl n) (J0 n) (a0 n) (cube (N n)) (A := 2 - (M0 n + (κ - 1) * √(lamL (l n) (J n)))) (A' := 2 - m n) (by linarith) (by linarith [not_le.1 hc]) (ρ := fun _ => √√(lamL (l n) (J n)) / volL (a n) (cube (N n))) fun _ => by positivity).1
    simp only [avgL_1, sub_sub_cancel] at k
    exact absurd (h1.trans_le k) (not_lt.2 h2.le)
  -- second moments
  have hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ meanL (0 + (κ - 1)) (fun y => y ^ 2) + 1 := by
    have h := mean0 (κ - 1) (fun n => cube (N n)) sub01 (fun y => y ^ 2) (by fun_prop) ⟨2, 1, fun y => by
      have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
      rw [abs_of_nonneg (sq_nonneg y), one_mul, ← sq_abs]; nlinarith [abs_nonneg y]⟩
    filter_upwards [h.eventually_le_const (lt_add_one _), ge', mθ.eventually_le_const two_pos, vol_ok s1] with n h1 h2 h3 h4
    have v0 : 0 < volL (a n) (cube (N n)) := by linarith [(h4 _ (Finset.Subset.refl _)).1]
    have k := (site_mass (b := b n) (hl n) (J0 n) (a0 n) (cube (N n)) (A := 2 - (m n)) (A' := 2 - (M0 n + (κ - 1) * √(lamL (l n) (J n)))) (by linarith) (by linarith) (ρ := fun _ => √√(lamL (l n) (J n)) / volL (a n) (cube (N n))) fun _ => by positivity).1
    simp only [avgL_1, sub_sub_cancel] at k
    exact k.trans h1
  -- exponential moments
  have hG : ∀ q : ℝ, 0 ≤ q → ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => Real.exp (q * Lf (J n) (a n) (cube (N n)) (fun _ => 1) φ)) ≤ 2 * g n := fun q q0 => by
    filter_upwards [hk, ge', mθ.eventually_le_const two_pos, kt'.eventually_ge_atTop (max q (1 - κ))] with n h1 h2 h3 h4
    have r0 := Real.sqrt_nonneg (lamL (l n) (J n))
    have k1 : q ≤ (k n : ℝ) + 1 := by linarith [le_max_left q (1 - κ)]
    have k2 : -(k n : ℝ) ≤ κ - 1 := by linarith [le_max_right q (1 - κ)]
    have e1 := site_le (b := b n) (hl n) (J0 n) (a0 n) (cube (N n)) (2 - (m n)) (fun _ => 1) q0 k1
    have e2 := (site_mass (b := b n) (hl n) (J0 n) (a0 n) (cube (N n)) (A := 2 - (m n)) (A' := 2 - (M0 n + -(k n : ℝ) * √(lamL (l n) (J n)))) (by linarith)
      (by have := mul_le_mul_of_nonneg_right k2 r0; linarith) (ρ := fun _ => (k n : ℝ) + 1) fun _ => by positivity).2
    have e3 : ∀ φ, Lf (J n) (a n) (cube (N n)) (fun _ => (k n : ℝ) + 1) φ = ((k n : ℝ) + 1) * Lf (J n) (a n) (cube (N n)) (fun _ => 1) φ := fun φ => by rw [← Lf_smul]; simp only [mul_one]
    have e4 := h1 (cube (N n)) (sub01 n)
    simp only [e3, sub_sub_cancel] at e1 e2 e4
    have := g1 n
    have e5 := e2.trans e4
    change _ ≤ g n at e5
    linarith
  have ev : ∀ᶠ n in atTop, a n ≤ 1 ∧ lamL (l n) (J n) ≤ 1 := (s.lim.eventually_le_const one_pos).and (Lt.eventually_le_const one_pos)
  have N0 : ∀ n, (0:ℝ) < N n := fun n => by exact_mod_cast B1.one n
  have Gt : Tendsto (fun n => 1 / (lamL (l n) (J n) * (a n ^ 2 * N n)) * (2 * g n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by have := L0 n; have := a0 n; have := g1 n; have := N0 n; positivity) (ev.mono fun n h => ?_) (by simpa using s.lim.const_mul 2)
    have p := a0 n; have q := L0 n; have w := N0 n
    have c : g n / (a n * lamL (l n) (J n)) ≤ lamL (l n) (J n) * (a n ^ 2 * N n) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_le_of_eq (szN_ge (l := l n) (J := J n) (a := a n) (g := g n)) (by rw [hN])) (by positivity)) q.le)
      field_simp
    have c2 : g n ≤ a n * lamL (l n) (J n) * (lamL (l n) (J n) * (a n ^ 2 * N n)) := by rw [div_le_iff₀ (by positivity)] at c; linarith
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have : a n * lamL (l n) (J n) ≤ a n := mul_le_of_le_one_right p.le h.2
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ lamL (l n) (J n) * (a n ^ 2 * N n))
    linarith
  have tail : Tendsto (fun n => 1 / (√(lamL (l n) (J n)) * (a n * N n) ^ 4)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by have := L0 n; have := a0 n; positivity) ?_ B1.big
    filter_upwards [ev, big.eventually_ge_atTop 1] with n h h1
    have p := a0 n; have q := L0 n; have w := N0 n
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul ?_ ?_ (by positivity) (Real.sqrt_nonneg _))
    · exact Real.le_sqrt_of_sq_le (by nlinarith [h.2])
    · calc a n ^ 2 * N n = a n * (a n * N n) := by ring
        _ ≤ 1 * (a n * N n) := mul_le_mul_of_nonneg_right h.1 (by positivity)
        _ = (a n * N n) ^ 1 := by ring
        _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  have psi : ∀ n (f : S4 → ℝ) φ, psiL (J n) (a n) (cube (N n)) (u n) f φ = psiL (J n) (a n) (cube (N n)) (u' n) f φ := fun n f φ => by
    have e : ampL (J n) (a n) (cube (N n)) (u n) φ = ampL (J n) (a n) (cube (N n)) (u' n) φ := by unfold ampL; congr 1; exact Finset.sum_congr rfl fun x hx => by rw [ue n x hx]
    unfold psiL; rw [e]; exact Finset.sum_congr rfl fun x hx => by rw [ue n x hx]
  refine ⟨fun f cf hf ε ε0 => ?_, fun F hF c t => ?_⟩
  · refine unif (N := N) (F := fun n Λ => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) Λ fun φ => f (avgL (l n) (J n) (a n) Λ φ)) (fun Λ sub => ?_) ε0
    exact mean_seq s1 B1 mθ law sub cf hf
  · obtain ⟨D, D0, hD⟩ := gLap_bd hF
    have r1 := modes_seq s1 B1 mθ hS tail hG Gt U0.le ub out (f := fun p => -sphLap F p + c) (D := D + |c|) (by positivity)
      (fun p => (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact (hD p).2.1) le_rfl)) t
    have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) (u n) t fun p => -sphLap F p + c) atTop (𝓝 L) := by
      filter_upwards [lim_seq s1 B1 mθ hS U0.le (f := fun p => -sphLap F p + c) (D := D + |c|) (by positivity)
        (fun p => (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact (hD p).2.1) le_rfl)) t, ub] with n h k using h (u n) k (N n) (out n)
    set X := Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL (κ) fun y => Real.cos (t * y) with hX
    have cl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosL (l n) (b n) (J n) (a n) (m n) (u n) t (fun p => -sphLap F p + c) Λ - X| < ε := fun ε ε0 => by
      have h := (modes κ m mθ law F hF c t).1
      filter_upwards [r1 (ε / 2) (half_pos ε0), Metric.tendsto_nhds.1 h (ε / 2) (half_pos ε0)] with n h1 h2 Λ hΛ
      have k1 := h1 Λ hΛ
      rw [Real.dist_eq] at h2
      simp only [← psi] at h2
      have := abs_sub_le (cosL (l n) (b n) (J n) (a n) (m n) (u n) t (fun p => -sphLap F p + c) Λ) (cosL (l n) (b n) (J n) (a n) (m n) (u n) t (fun p => -sphLap F p + c) (cube (N n))) X
      change |cosL (l n) (b n) (J n) (a n) (m n) (u n) t (fun p => -sphLap F p + c) (cube (N n)) - X| < _ at h2
      linarith
    refine ⟨fun ε ε0 => (cl ε ε0).mono fun n h Λ hΛ => ⟨h Λ hΛ, ?_⟩, ?_⟩
    · unfold sinL
      simp only [obs]
      have := site_sin (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - (m n)) (rhoL (l n) (J n) (a n) Λ (u n) t fun p => -sphLap F p + c)
      rwa [sub_sub_cancel] at this
    · refine ⟨fun n => limUnder atTop (cosL (l n) (b n) (J n) (a n) (m n) (u n) t fun p => -sphLap F p + c), r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
      filter_upwards [r2, cl (ε / 2) (half_pos ε0)] with n h1 h2
      have h := ((tendsto_nhds_limUnder h1).sub_const X).abs
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
      filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le

/-- **Light fields in all regions that contain a large cube, and in the infinite lattice.** -/
theorem light_inf : LightInf := by
  intro l b J a s
  obtain ⟨N, u, τ, low, s1, -, core⟩ := inf_core s
  refine ⟨N, u, τ, low, fun κ => ?_⟩
  obtain ⟨M2, M2t, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 κ
  refine ⟨M2, M2t, fun θ => ?_⟩
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp (inf_lam s).1; rw [Real.sqrt_zero] at h; exact h
  have H := core (κ + θ) _ (by simpa using M2t.add (rt.const_mul θ)) (law θ)
  exact ⟨H.avg, H.modes⟩

theorem inf_exist : InfExist := by
  intro a a0 at0
  have N1 : ∀ n, 1 / a n ^ 2 ≤ (⌈1 / a n ^ 2⌉₊ : ℝ) := fun n => Nat.le_ceil _
  have h : Tendsto (fun n => (a n)⁻¹) atTop atTop := (tendsto_nhdsWithin_iff.2 ⟨at0, Eventually.of_forall a0⟩).inv_tendsto_nhdsGT_zero
  obtain ⟨l, b, J, s⟩ := light_exist a (fun n => ⌈1 / a n ^ 2⌉₊) a0 at0 (tendsto_atTop_mono (fun n => by
    have p := a0 n
    calc (a n)⁻¹ = a n * (1 / a n ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (N1 n) p.le) h)
  refine ⟨l, b, J, s.quartic, s.crit, a0, at0, squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (div_nonneg (s.quartic n).le (sq_nonneg _)) (Real.rpow_nonneg (zero_le_one.trans (one_lg (by have := a0 n; positivity))) _)) ?_ s.small⟩
  filter_upwards [at0.eventually_le_const one_pos] with n hn
  have p := a0 n
  have k : 1 / a n ≤ (⌈1 / a n ^ 2⌉₊ : ℝ) := (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans (N1 n)
  have l0 : 0 ≤ Real.log (1 + 1 / a n) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))) (by norm_num)) (div_nonneg (s.quartic n).le (sq_nonneg _))

end FlatTriviality
