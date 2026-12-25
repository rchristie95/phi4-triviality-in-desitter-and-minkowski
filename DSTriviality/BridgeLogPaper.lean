module

public import DSTriviality.BridgeLogInf
public import DSTriviality.BridgePaper
public import DSTriviality.ModeLog
public import DSTriviality.StatementSphereLogPaper

/-!
# Light fields with one logarithm and the lowest mode in the average: the statement of `StatementSphereLogPaper.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 2000000

namespace FlatTriviality

/-- What the proof uses of `log_core`: one sequence of masses `M`, for all offsets `θ√λ` and all regions that contain the cube. -/
theorem log_base {l b J a : ℕ → ℝ} (s : SeqLog l b J a) : ∃ (N : ℕ → ℕ) (M : ℕ → ℝ) (R : ℝ), BigCube l J a N ∧ Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ cube (N n)) ∧
    (∀ θ : ℝ, ∀ᶠ n in atTop, M n + θ * √(lamL (l n) (J n)) ≤ 2) ∧
    (∀ θ : ℝ, ∀ᶠ n in atTop, ∃ R A₂ : ℝ, 0 ≤ R ∧ 2 - (M n + θ * √(lamL (l n) (J n))) ≤ A₂ ∧ ∀ {A A' : ℝ} (V : Finset Site), 0 ≤ A → A ≤ A' → A' ≤ A₂ →
      1 / (1 + SV (l n) (b n) (J n) (a n) A V) - R * (A' - A) ≤ 1 / (1 + SV (l n) (b n) (J n) (a n) A' V)) ∧
    (∀ (m : ℕ → ℝ) (K : ℝ), (∀ᶠ n in atTop, |m n - M n| ≤ K * √(lamL (l n) (J n))) → CubeSeq l b J a (fun n => 2 - m n) N R) ∧
    ∀ (θ : ℝ) (Λ : ℕ → Finset Site), (∀ n, cube (N n) ⊆ Λ n) → ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL θ f)) := by
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 := lg_L0 s
  have B := lgN_big s
  have grow0 := lgN_grow s
  obtain ⟨D, S, z, D1, S0, hz, core⟩ := log_core s (Λ := fun n => cube (lgN l J a n)) B.one (fun n => Finset.Subset.refl _) grow0 (lgN_log s)
  obtain ⟨R, a₀, R0, a00, -, H⟩ := regionZ S0 D1
  obtain ⟨R', a₁, R0', a10, lip⟩ := mass_lipZ S0 D1
  obtain ⟨M, -, bd, law⟩ := core 0
  set N := lgN l J a
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (L0 n)
  have grow : ∀ t : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ t) → x ∈ cube (N n) := fun t => (grow0 t).mono fun n h x hx => h x (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i).natAbs
    change nrm x = _ at hi
    have h := hx i
    rw [abs_mul, abs_of_pos (a0 n)] at h
    rw [hi, Nat.cast_natAbs, Int.cast_abs]; exact h)
  have seq : ∀ A : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ A n ∧ z n * A n ≤ 3) → CubeSeq l b J a A N R := fun A hA =>
    ⟨hl, s.crit, a0, s.lim, lg_lam s, grow, R0, by
      filter_upwards [hA, hz, s.lim.eventually_le_const a00] with n h1 h2 h3
      exact ⟨h1.1, H (hl n) (s.crit n) (a0 n) h3 h1.1 h2.1 h2.2.1 h1.2 h2.2.2⟩⟩
  refine ⟨N, M, R, B, lgN_size s, grow0, fun θ => (bd θ).mono fun n h => by linarith [h.1], fun θ => ?_, fun m K hm => seq _ ?_, fun θ Λ sub f cf hf => ?_⟩
  · filter_upwards [bd θ, hz, s.lim.eventually_le_const a10] with n h1 h2 h3
    exact ⟨R', 3 / z n, R0', by rw [le_div_iff₀' h2.1]; exact h1.2, fun V A0 h h' => lip V (hl n) (s.crit n) (a0 n) h3 h2.1 h2.2.1 h2.2.2 A0 h h'⟩
  · filter_upwards [hm, bd K, bd (-K), hz] with n h1 h2 h3 h4
    have k := abs_le.1 h1
    exact ⟨by linarith [h2.1, k.2], le_trans (mul_le_mul_of_nonneg_left (by linarith [k.1]) h4.1.le) h3.2⟩
  · have h := mean_core (seq (fun n => 2 - (M n + θ * √(lamL (l n) (J n)))) (bd θ)) B (κ := θ) (by simpa only [sub_sub_cancel, zero_add] using law θ) sub cf hf
    simpa only [sub_sub_cancel] using h

/-- The second moments with the plain average and with the mode are close. -/
lemma sqU_near {ς ε : ℝ} (ς0 : 0 < ς) (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∀ {l b J a m : ℝ} {w : Site → ℝ} {Λ : Finset Site}, 0 < l → 0 < J → 0 < a → |sqL l b J a m Λ - ς| < min 1 (ε / 4) →
    √(lamL l J) / volL a Λ ^ 2 * QM l b J a (fun x => w x - 1) (2 - m) Λ ≤ d → |sqU l b J a m w Λ - ς| < ε := by
  set η := min 1 (ε / (16 * (ς + 1))) with hη
  have η0 : 0 < η := lt_min one_pos (by positivity)
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : η * (ς + 1) ≤ ε / 16 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (le_of_eq ?_)
    field_simp
  set d := min 1 (ε / 16) / (1 + 1 / η) with hd
  have i0 : 0 < 1 + 1 / η := by positivity
  have d0 : 0 < d := div_pos (lt_min one_pos (by positivity)) i0
  have dd : (1 + 1 / η) * d = min 1 (ε / 16) := by rw [hd]; field_simp
  refine ⟨d, d0, fun {l b J a m w Λ} hl J0 a0 k1 k2 => ?_⟩
  have g0 : 0 ≤ √(lamL l J) / volL a Λ ^ 2 := by positivity
  have e1 := sqL_SV l b J a (2 - m) hl J0 a0 Λ
  have e2 := sqU_QM (b := b) (A := 2 - m) hl J0 a0 w Λ
  rw [sub_sub_cancel] at e1 e2
  have p1 := mul_le_mul_of_nonneg_left (site_twoE (b := b) hl J0 a0 Λ (2 - m) (fun _ => 1) (fun x => w x - 1) η0) g0
  have p2 := mul_le_mul_of_nonneg_left (site_twoE (b := b) hl J0 a0 Λ (2 - m) w (fun x => -1 * (w x - 1)) η0) g0
  have f1 : (fun x => (1:ℝ) + (w x - 1)) = w := by ext x; ring
  have f2 : (fun x => w x + -1 * (w x - 1)) = fun _ => 1 := by ext x; ring
  rw [f1] at p1
  rw [f2, QM_smul hl J0 a0] at p2
  change _ ≤ _ * ((1 + η) * SV l b J a (2 - m) Λ + _) at p1
  change _ * SV l b J a (2 - m) Λ ≤ _ at p2
  set g := √(lamL l J) / volL a Λ ^ 2
  set S := SV l b J a (2 - m) Λ
  set Q := QM l b J a w (2 - m) Λ
  set q := QM l b J a (fun x => w x - 1) (2 - m) Λ
  have k3 : (1 + 1 / η) * (g * q) ≤ min 1 (ε / 16) := dd ▸ mul_le_mul_of_nonneg_left k2 i0.le
  have j1 := min_le_left 1 (ε / 16); have j2 := min_le_right 1 (ε / 16)
  have j3 := min_le_left 1 (ε / 4); have j4 := min_le_right 1 (ε / 4)
  rw [e1] at k1
  rw [e2]
  have k4 := abs_lt.1 k1
  have p1' : g * Q ≤ g * S + η * (g * S) + (1 + 1 / η) * (g * q) := by linarith
  have p2' : g * S ≤ g * Q + η * (g * Q) + (1 + 1 / η) * (g * q) := by linarith
  have S1 : g * S ≤ ς + 1 := by linarith
  have S2 := mul_le_mul_of_nonneg_left S1 η0.le
  have Q1 : g * Q ≤ 3 * (ς + 1) := by
    have := mul_le_mul_of_nonneg_right η1 (by linarith : 0 ≤ ς + 1)
    linarith
  have Q2 := mul_le_mul_of_nonneg_left Q1 η0.le
  rw [abs_lt]
  constructor <;> linarith

lemma cosY_U (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (Λ : Finset Site) : cosY l b J a m u s Λ = cosU l b J a m u s (fun _ => 0) Λ := by
  unfold cosY cosU psiL
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

lemma sinY_U (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (Λ : Finset Site) : sinY l b J a m u s Λ = sinU l b J a m u s (fun _ => 0) Λ := by
  unfold sinY sinU psiL
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Theorem `thm:lightlog`**, with the lowest mode in the average. -/
theorem light_log_paper : LightLogPaper := by
  intro l b J a s
  have I0 := I4_pos
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (lg_L0 s n)
  obtain ⟨N, M, R, B, size, grow0, le2, lip, seq, mean⟩ := log_base s
  obtain ⟨w, σ, U, δ, U0, dt, ev⟩ := mode_log s B.one grow0 size
  have m0 : ∀ n x, 0 ≤ vS (a n) x := fun n x => by rw [vS_ms]; exact (ms_pos (a0 n) x).le
  have t0 : ∀ n x, 0 ≤ vS (a n) x * (w n x - 1) ^ 2 := fun n x => mul_nonneg (m0 n x) (sq_nonneg _)
  have wU : ∀ᶠ n in atTop, ∀ x, |w n x| ≤ U := ev.mono fun n h => h.2.1
  have one1 : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n := ev.mono fun n h => h.2.2
  -- in `L²`
  have one : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * (w n x - 1) ^ 2 ≤ (U + 1) * δ n := by
    filter_upwards [ev] with n ⟨_, h1, h2⟩ S
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 S) (by linarith))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have : |w n x - 1| ≤ U + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [h1 x])
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (abs_nonneg (w n x - 1))) (m0 n x)
    rw [abs_mul_abs_self] at this; linarith
  have sone : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (w n x - 1) ^ 2 := one.mono fun n h => summable_of_sum_le (t0 n) h
  have vI : ∀ᶠ n in atTop, ∀ V : Finset Site, volL (a n) V ≤ I4 + 1 := by
    obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
    filter_upwards [s.lim.eventually_le_const a20] with n h V
    have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
    rw [ve]; exact (hv (a n) (a0 n) h V).1
  have vp : ∀ n (V : Finset Site), cube (N n) ⊆ V → 0 < volL (a n) V := fun n V hV => by
    have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
    rw [ve]; exact Finset.sum_pos (fun x _ => ms_pos (a0 n) x) ((cube_ne _).mono hV)
  have mean' : ∀ (κ θ : ℝ) (Λ : ℕ → Finset Site), (∀ n, cube (N n) ⊆ Λ n) → ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f)) := fun κ θ Λ sub f cf hf => by
    refine (mean (κ + θ) Λ sub f cf hf).congr fun n => ?_
    rw [add_mul, ← add_assoc]
  have le2' : ∀ κ θ : ℝ, ∀ᶠ n in atTop, M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n)) ≤ 2 := fun κ θ => (le2 (κ + θ)).mono fun n h => by linarith
  -- the laws
  have lawY : ∀ (κ : ℝ) (m : ℕ → ℝ), (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |m n - (M n + κ * √(lamL (l n) (J n)))| ≤ ε * √(lamL (l n) (J n))) → LawY l b J a N w m κ := fun κ m near t => by
    have SQ : CubeSeq l b J a (fun n => 2 - m n) N R := seq m (|κ| + 1) (by
      filter_upwards [near 1 one_pos] with n h
      have h1 := abs_sub_le (m n) (M n + κ * √(lamL (l n) (J n))) (M n)
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (r0 n)] at h1
      linarith)
    have avg : ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
        |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) Λ (fun φ => f (avgL (l n) (J n) (a n) Λ φ)) - meanL κ f| < ε := fun f cf hf ε ε0 =>
      unif (N := N) (F := fun n Λ => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) Λ fun φ => f (avgL (l n) (J n) (a n) Λ φ))
        (fun Λ sub => law_near hl J0 a0 (Eventually.of_forall fun n => vp n _ (sub n)) (le2' κ) (fun θ f cf hf => mean' κ θ Λ sub f cf hf) near cf hf) ε0
    have sq := avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos
    have hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ (meanL κ fun y => y ^ 2) + 1 :=
      sq.mono fun n h => by linarith [(abs_lt.1 (h _ (Finset.Subset.refl _))).2]
    have m2 : ∀ᶠ n in atTop, m n ≤ 2 := by
      filter_upwards [near 1 one_pos, le2' κ 1] with n h1 h2
      linarith [(abs_le.1 h1).2]
    set X := meanL κ fun y => Real.cos (t * y) with hX
    have cl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosY (l n) (b n) (J n) (a n) (m n) (w n) t Λ - X| < ε := fun ε ε0 => by
      filter_upwards [avg (fun y => Real.cos (t * y)) (by fun_prop) ⟨1, 0, fun y => by simpa using Real.abs_cos_le_one _⟩ (ε / 2) (half_pos ε0), closeC SQ B U0 wU dt one1 hS (d := (ε / 4) ^ 2 / (t ^ 2 + 1)) (by positivity)] with n h1 h2 Λ hΛ
      have q1 := h1 Λ hΛ
      have q2 := site_cos (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * w n x) (fun _ => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * 1) (by positivity : 0 < ε / 4)
      have e1 : (fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * w n x - t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * 1) = fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1) := by
        ext x; ring
      rw [e1] at q2
      change _ ≤ QM (l n) (b n) (J n) (a n) (fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1)) (2 - m n) Λ / (ε / 4) + ε / 4 at q2
      rw [QM_smul (hl n) (J0 n) (a0 n), sub_sub_cancel] at q2
      simp only [Lf_smul] at q2
      have e2 : (t * (√√(lamL (l n) (J n)) / volL (a n) Λ)) ^ 2 = t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2) := by rw [mul_pow, div_pow, Real.sq_sqrt (r0 n).le]
      rw [e2, mul_assoc] at q2
      have q3 : t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ) / (ε / 4) ≤ ε / 4 := by
        rw [div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left (h2 Λ hΛ) (sq_nonneg t)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ε / 4)]
      have q4 : |cosY (l n) (b n) (J n) (a n) (m n) (w n) t Λ - gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) Λ fun φ => Real.cos (t * avgL (l n) (J n) (a n) Λ φ)| ≤ ε / 4 + ε / 4 := by
        unfold cosY
        simp only [ampY_Lf, avgL_Lf, ← mul_assoc]
        have q5 := q2.trans (add_le_add q3 le_rfl)
        exact q5
      have := abs_sub_le (cosY (l n) (b n) (J n) (a n) (m n) (w n) t Λ) (gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) Λ fun φ => Real.cos (t * avgL (l n) (J n) (a n) Λ φ)) X
      linarith
    have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (cosY (l n) (b n) (J n) (a n) (m n) (w n) t) atTop (𝓝 L) := by
      filter_upwards [lim_allC SQ B hS, ev, m2, sq, vI] with n h1 h2 h3 h4 h5
      have h := limU (V0 := cube (N n)) (K := ((meanL κ fun y => y ^ 2) + 1) * (I4 + 1) ^ 2 / √(lamL (l n) (J n))) (f := fun _ => 0) (D := 0) (hl n) (J0 n) (a0 n) h3 h2.1 h2.2.1 (fun V hV => ?_)
        (fun D0 hf t => h1 U0 D0 hf t (w n) h2.2.1) le_rfl (fun _ => by simp) t
      · obtain ⟨L, hL⟩ := h
        exact ⟨L, hL.congr fun Λ => (cosY_U _ _ _ _ _ _ _ _).symm⟩
      have v0 := vp n V hV
      have k := (abs_lt.1 (h4 V hV)).2
      change sqL (l n) (b n) (J n) (a n) (m n) V - _ < _ at k
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) V
      rw [sub_sub_cancel] at k1
      have k2 : SV (l n) (b n) (J n) (a n) (2 - m n) V = sqL (l n) (b n) (J n) (a n) (m n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := by
        have := r0 n
        rw [k1]; field_simp
      rw [k2]
      have kp : 0 < (meanL κ fun y => y ^ 2) + 1 := by rw [meanL_eq]; have := qav_pos I0 (κ * I4); linarith
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ v0.le (h5 V) 2) (sq_nonneg _) kp.le) (r0 n).le
    refine ⟨fun ε ε0 => (cl ε ε0).mono fun n h Λ hΛ => ⟨h Λ hΛ, ?_⟩, ?_⟩
    · rw [sinY_U]
      unfold sinU
      simp only [obsU]
      have := site_sin (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun _ => 0)
      rwa [sub_sub_cancel] at this
    · refine ⟨fun n => limUnder atTop (cosY (l n) (b n) (J n) (a n) (m n) (w n) t), r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
      filter_upwards [r2, cl (ε / 2) (half_pos ε0)] with n h1 h2
      have h := ((tendsto_nhds_limUnder h1).sub_const X).abs
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
      filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le
  refine ⟨N, w, σ, size, ev.mono fun n h => h.1, sone, squeeze_zero' (.of_forall fun n => tsum_nonneg (t0 n)) (by filter_upwards [one, sone] with n h1 h2 using h2.tsum_le_of_sum_le h1) (by simpa using dt.const_mul (U + 1)),
    fun κ => ?_, M, fun κ => lawY κ _ fun ε ε0 => .of_forall fun n => by rw [sub_self, abs_zero]; exact mul_nonneg ε0.le (r0 n).le⟩
  -- the masses with the exact second moment
  have sm : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqL (l n) (b n) (J n) (a n) (M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n))) Λ - meanL (κ + θ) fun y => y ^ 2| < ε := fun θ ε ε0 =>
    unif (N := N) (F := fun n Λ => sqL (l n) (b n) (J n) (a n) (M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n))) Λ) (fun Λ sub => mean' κ θ Λ sub (fun y => y ^ 2) (by fun_prop) sq_growth) ε0
  have smW : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqU (l n) (b n) (J n) (a n) (M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n))) (w n) Λ - meanL (κ + θ) fun y => y ^ 2| < ε := fun θ ε ε0 => by
    have ς0 : 0 < meanL (κ + θ) fun y => y ^ 2 := by rw [meanL_eq]; exact qav_pos I0 _
    obtain ⟨d, d0, hd⟩ := sqU_near ς0 ε0
    have SQ := seq (fun n => M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n))) |κ + θ| (.of_forall fun n => by
      rw [show M n + κ * √(lamL (l n) (J n)) + θ * √(lamL (l n) (J n)) - M n = (κ + θ) * √(lamL (l n) (J n)) by ring, abs_mul, abs_of_pos (r0 n)])
    have hS := (mean' κ θ (fun n => cube (N n)) (fun n => Finset.Subset.refl _) (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    filter_upwards [sm θ (min 1 (ε / 4)) (lt_min one_pos (by positivity)), closeC SQ B U0 wU dt one1 hS d0] with n h1 h2 Λ hΛ
    exact hd (hl n) (J0 n) (a0 n) (h1 Λ hΛ) (h2 Λ hΛ)
  obtain ⟨m, ex, near⟩ := exact_coreW (b := b) (N := N) hl J0 a0 s.lim (le2' κ) ((lip (κ + -1)).mono fun n ⟨R, A₂, h1, h2, h3⟩ => ⟨R, A₂, h1, by linarith, h3⟩) sm
    (ev.mono fun n h x => ⟨h.1.nonneg x, (le_abs_self _).trans (h.2.1 x)⟩) smW
  exact ⟨m, ex, lawY κ m near⟩

end FlatTriviality
