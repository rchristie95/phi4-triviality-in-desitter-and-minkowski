import RealTime.AdsMGc
import RealTime.AdsMLc
/-!
# The half-space from below, at a fixed distance `ε`

`low_eps`: if `U` is a subsolution, up to an error `e`, for the potential `M/(ε² + y₃²)` after a shift by `ε`, then `⟨φ(f)φ(h)⟩ ≥ r ∫ U h - r ∬ e h_ε/(4π²|x-y|²) - o(1)` in the half-space model with the bare mass `-2 + m_n`.
The steps: the spins with `x₃ ≤ ε/a` are removed (Griffiths), the potential is raised to `m_n/(ε² + y₃²)`, and the reflection inequality compares with the model on `ℤ⁴`, for which the local equation `loc_eq` holds.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4)

/-- What is used of the family of tori. -/
structure Ctx (F : sm_Fam) (b : ℝ) : Prop where
  hb : Critical (phiSpin (F.l / 4) b) 1
  eν : F.νc = 2 * b - 8
  hq : 12 ≤ F.pw
  fam : Fam F
  l0 : 0 < F.l / 4
  r0 : 0 < F.r
  flat : FlatLimit F.l b F.r

/-- The scale of the mass on the torus. -/
noncomputable def scl (F : sm_Fam) (a : ℝ) : ℝ := F.zs a / F.ra a

lemma up3_smooth {f : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun y => f (up3 s y) := sf.comp (contDiff_id.add contDiff_const)
lemma refl3_smooth {f : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) fun y => f (refl3 y) := by
  refine sf.comp ?_
  unfold refl3
  rw [contDiff_pi]
  intro i
  by_cases h : i = 3
  · subst h; simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne h]; fun_prop
lemma up33 (s : ℝ) (y : E4) : up3 s y 3 = y 3 + s := by unfold up3; simp
lemma refl33 (y : E4) : refl3 y 3 = -y 3 := by unfold refl3; simp

lemma cmul_cpt {f : E4 → ℝ} (k : HasCompactSupport f) (c : ℝ) : HasCompactSupport fun y => c * f y := k.mul_left (f := fun _ => c)

set_option maxHeartbeats 1000000 in
theorem low_eps {F : sm_Fam} {b : ℝ} (C : Ctx F b) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n) {M : ℝ} (M0 : 0 ≤ M) (hM : Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 M))
    (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n)) {f h U e : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (kf : HasCompactSupport f) (f0 : ∀ y, 0 ≤ f y) (sh : ContDiff ℝ (⊤ : ℕ∞) h) (kh : HasCompactSupport h) (h0 : ∀ y, 0 ≤ h y)
    (sU : ContDiff ℝ (⊤ : ℕ∞) U) (kU : HasCompactSupport U) (se : Continuous e) (ke : HasCompactSupport e) (e0 : ∀ y, 0 ≤ e y) {c ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) (εc : 4 * ε ≤ c)
    (of : ∀ y : E4, y 3 ≤ c → f y = 0) (oh : ∀ y : E4, y 3 ≤ c → h y = 0) (oU : ∀ y : E4, y 3 ≤ c → U y = 0) (oe : ∀ y : E4, y 3 ≤ 0 → e y = 0)
    (sup : ∀ y, -lap (fun y => U (up3 ε y)) y + M / ε ^ 2 * qe ε (y 3) * U (up3 ε y) ≤ f (up3 ε y) + e y) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, F.r * (∫ x, h x * U x) - F.r * form greenFlat e (fun y => h (up3 ε y)) - η ≤ A2 (σ n) (a n) f h := by
  have hl := C.l0
  obtain ⟨qs, qe', qn, q1, ql⟩ := qe_wave ε0
  have Q : Wave (qe ε) := ⟨qs, qe', qn, q1, ql⟩
  -- the states on `ℤ⁴`
  have mε : ∀ n, 0 ≤ m n / ε ^ 2 := fun n => div_nonneg (m0 n) (sq_nonneg _)
  choose μ hμ using fun n => pot_exist (b := b) hl (a n) (m n / ε ^ 2) (V := fun y : E4 => qe ε (y 3)) (mε n) fun y => qn _
  have hμ' := fun n => st_pot hl (hμ n)
  have hσ' := fun n => st_half hl (hσ n)
  set γ : ℕ → Z4 → ℝ := fun n x => a n ^ 2 * (m n / ε ^ 2) * qe ε (a n * x 3) with hγ
  have hμ' : ∀ n, St hl b (γ n) (fun _ => True) (μ n) := hμ'
  have g0 : ∀ n x, 0 ≤ γ n x := fun n x => mul_nonneg (mul_nonneg (sq_nonneg _) (mε n)) (qn _)
  set Ub : ℕ → ℝ := fun n => max (m n) (a n ^ 2 * (m n / ε ^ 2)) with hUb
  have gU : ∀ n x, γ n x ≤ Ub n := fun n x => (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (mε n)) (q1 _)).trans (le_max_right _ _)
  have gs : ∀ n x, γ n (flp x) = γ n x := fun n x => by
    simp only [hγ]; rw [flp3]; push_cast; rw [mul_neg, qe']
  -- the dominating bump
  obtain ⟨R1, B1, B10, H1⟩ := dom_bump sf.continuous kf
  obtain ⟨R2, B2, B20, H2⟩ := dom_bump sh.continuous kh
  set R := max R1 R2 with hR
  obtain ⟨L1, hL1⟩ := ContDiff.lipschitzWith_of_hasCompactSupport kf sf (by simp)
  obtain ⟨L2, hL2⟩ := ContDiff.lipschitzWith_of_hasCompactSupport kh sh (by simp)
  set B := B1 + B2 + 1 with hB
  have B0 : 0 ≤ B := by positivity
  obtain ⟨b1, n1⟩ := H1 R B (le_max_left _ _) (by linarith)
  obtain ⟨b2, n2⟩ := H2 R B (le_max_right _ _) (by linarith)
  set X := bump R B with hX
  have cX : Continuous X := (bump_smooth R B).continuous
  have kX : HasCompactSupport X := bump_cpt R B
  have X0 : ∀ y, 0 ≤ X y := bump_nn R B0
  have X1 : ∀ y : E4, ∑ i, y i ^ 2 ≤ R → 1 ≤ X y := fun y hy => by rw [hX, bump_eq hy]; linarith
  set K := F.r * form greenFlat X X + 1 with hK
  have bX := flat_up hl C.flat a0 ha hμ' (fun n x _ => g0 n x) (fun n x _ => gU n x) cX kX cX kX X0 X0 (fun n x hx => absurd trivial hx) one_pos
  -- the limits
  set fe : E4 → ℝ := fun y => f (up3 ε y) with hfe
  set he : E4 → ℝ := fun y => h (up3 ε y) with hhe
  set Ue : E4 → ℝ := fun y => U (up3 ε y) with hUe
  set J : E4 → ℝ := fun y => -lap Ue y + M / ε ^ 2 * qe ε (y 3) * Ue y with hJ
  have sUe : ContDiff ℝ (⊤ : ℕ∞) Ue := up3_smooth sU ε
  have kUe : HasCompactSupport Ue := up3_homeo ε kU
  have she : ContDiff ℝ (⊤ : ℕ∞) he := up3_smooth sh ε
  have khe : HasCompactSupport he := up3_homeo ε kh
  have kfe : HasCompactSupport fe := up3_homeo ε kf
  have srh : ContDiff ℝ (⊤ : ℕ∞) fun y => he (refl3 y) := refl3_smooth she
  have krh : HasCompactSupport fun y => he (refl3 y) := refl_cpt khe
  have kJ : HasCompactSupport J := (lap_cpt kUe).neg.add kUe.mul_left
  have hM' : Tendsto (fun n => m n / ε ^ 2 / (F.zs (a n) / F.ra (a n))) atTop (𝓝 (M / ε ^ 2)) := (hM.div_const (ε ^ 2)).congr fun n => by unfold scl; rw [div_right_comm]
  have T1 := loc_eq C.hb C.eν C.hq C.fam Q (div_nonneg M0 (sq_nonneg ε)) a0 ha mε hM' hμ sUe kUe she khe
  have T2 := loc_eq C.hb C.eν C.hq C.fam Q (div_nonneg M0 (sq_nonneg ε)) a0 ha mε hM' hμ sUe kUe srh krh
  have i1 : ∫ x, he x * Ue x = ∫ x, h x * U x := integral_add_right_eq_self (fun x => h x * U x) (Pi.single 3 ε : E4)
  have i2 : ∫ x, he (refl3 x) * Ue x = 0 := by
    rw [← integral_zero (E4) ℝ]
    congr 1; ext x
    by_cases k : x 3 + ε ≤ c
    · simp only [hUe]; rw [oU _ (by rw [up33]; exact k), mul_zero]
    · simp only [hhe]; rw [oh _ (by rw [up33, refl33]; linarith), zero_mul]
  rw [i1] at T1
  rw [i2, mul_zero] at T2
  have bE := flat_up hl C.flat a0 ha hμ' (fun n x _ => g0 n x) (fun n x _ => gU n x) se ke she.continuous khe e0 (fun y => h0 _) (fun n x hx => absurd trivial hx) (show 0 < η / 4 by positivity)
  -- the error of the shift
  have small : ∀ᶠ n in atTop, a n * (2 * (L1 + L2) * |K|) ≤ η / 4 := by
    have := ha.mul_const (2 * ((L1 : ℝ) + L2) * |K|)
    rw [zero_mul] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [bX, T1.eventually (lt_mem_nhds (show F.r * (∫ x, h x * U x) - η / 4 < _ by linarith)), T2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity)), bE, small, ha.eventually (gt_mem_nhds (show 0 < min ε (1 / 2) by positivity))] with n bX T1 T2 bE small an
  obtain ⟨an1, an2⟩ := lt_min_iff.1 an
  have ap := a0 n
  have T1 : _ < A2 (μ n) (a n) J he := T1
  have T2 : A2 (μ n) (a n) J (fun y => he (refl3 y)) < _ := T2
  set k : ℤ := ⌈ε / a n⌉ with hk
  have k0 : 0 ≤ k := Int.ceil_nonneg (by positivity)
  have k1 : ε ≤ a n * k := by have := Int.le_ceil (ε / a n); rw [div_le_iff₀ ap] at this; linarith
  have k2 : a n * k < ε + a n := by
    have := Int.ceil_lt_add_one (ε / a n)
    calc a n * k < a n * (ε / a n + 1) := by gcongr
      _ = _ := by field_simp
  have low := A2_low hl ap k0 (hσ' n) (hμ' n) (g0 n) (gU n) (gs n) (fun x hx => (half_bd (m0 n) hx).1) (fun x hx => (half_bd (m0 n) hx).2.trans (le_max_left _ _)) (fun x hx => by
    have x0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
    simp only [hγ]
    rw [sft3]; push_cast
    have e : a n ^ 2 * (m n / ε ^ 2) * qe ε (a n * x 3) = m n * (a n ^ 2 / (ε ^ 2 + (a n * x 3) ^ 2)) := by unfold qe; field_simp
    rw [e, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (m0 n)
    have kr : (0 : ℝ) ≤ k := by exact_mod_cast k0
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity)]
    have : ε ^ 2 ≤ (a n * k) ^ 2 := pow_le_pow_left₀ ε0.le k1 2
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (a n)) x0.le) kr]) kf kh (fun y hy => of y (by linarith)) (fun y hy => oh y (by linarith)) f0 h0
  set s : ℝ := a n * k with hs
  have s0 : 0 ≤ s := ε0.le.trans k1
  have s1 : s ≤ 1 := by linarith
  have ds : |s - ε| ≤ a n := abs_le.2 ⟨by linarith, by linarith⟩
  have dist_up : ∀ y : E4, dist (up3 s y) (up3 ε y) ≤ a n := fun y => by
    unfold up3
    rw [dist_add_left]
    refine (dist_pi_le_iff ap.le).2 fun i => ?_
    by_cases h : i = 3
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, Real.dist_eq]; exact ds
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, dist_self]; exact ap.le
  have lipX : ∀ {g : E4 → ℝ} {L : NNReal}, LipschitzWith L g → (∀ s, 0 ≤ s → s ≤ 1 → ∀ y, g (up3 s y) ≠ 0 → ∑ i, y i ^ 2 ≤ R) → ∀ y, |g (up3 s y) - g (up3 ε y)| ≤ a n * L * X y := fun {g L} hL n1 y => by
    by_cases q : ∑ i, y i ^ 2 ≤ R
    · have := (hL.dist_le_mul (up3 s y) (up3 ε y)).trans (mul_le_mul_of_nonneg_left (dist_up y) L.coe_nonneg)
      rw [Real.dist_eq] at this
      refine this.trans ?_
      rw [mul_comm]
      exact le_mul_of_one_le_right (by positivity) (X1 y q)
    · have z1 : g (up3 s y) = 0 := by by_contra k; exact q (n1 s s0 s1 y k)
      have z2 : g (up3 ε y) = 0 := by by_contra k; exact q (n1 ε ε0.le (by linarith) y k)
      rw [z1, z2, sub_zero, abs_zero]; have := X0 y; positivity
  have N0 : ∀ x : Z4, True → 0 ≤ γ n x := fun x _ => g0 n x
  have NU : ∀ x : Z4, True → γ n x ≤ Ub n := fun x _ => gU n x
  have cX' : ∀ t : ℝ, HasCompactSupport fun y => t * X y := fun t => cmul_cpt kX t
  have scal : ∀ t : ℝ, A2 (μ n) (a n) (fun y => t * X y) X = t * A2 (μ n) (a n) X X := fun t => by
    have := A2_lin hl ap (hμ' n) N0 kX kX kX t 0
    simpa only [zero_mul, add_zero] using this
  have KK : A2 (μ n) (a n) X X ≤ |K| := bX.trans (le_abs_self _)
  have kfs : HasCompactSupport fun y => f (up3 s y) := up3_homeo s kf
  -- replacing the shift by `s` with the shift by `ε`, against any bounded function `H`
  have rep : ∀ {H Hs : E4 → ℝ}, HasCompactSupport H → HasCompactSupport Hs → (∀ y, |H y| ≤ X y) → (∀ y, |Hs y - H y| ≤ a n * L2 * X y) → |A2 (μ n) (a n) (fun y => f (up3 s y)) Hs - A2 (μ n) (a n) fe H| ≤ a n * (L1 + L2) * |K| := fun {H Hs} kH kHs bH dH => by
    have q1 : A2 (μ n) (a n) (fun y => f (up3 s y)) Hs - A2 (μ n) (a n) fe H = A2 (μ n) (a n) (fun y => f (up3 s y) - fe y) H + A2 (μ n) (a n) (fun y => Hs y - H y) (fun y => f (up3 s y)) := by
      rw [A2_sub hl ap (hμ' n) N0 kfs kfe kH, A2_sub hl ap (hμ' n) N0 kHs kH kfs, A2_symm _ _ Hs, A2_symm _ _ H]; ring
    have q2 := A2_abs hl ap (hμ' n) N0 NU (f := fun y => f (up3 s y) - fe y) (h := H) (cX' (a n * L1)) kX (lipX hL1 n1) bH fun x hx => absurd trivial hx
    have q3 := A2_abs hl ap (hμ' n) N0 NU (f := fun y => Hs y - H y) (h := fun y => f (up3 s y)) (cX' (a n * L2)) kX dH (fun y => (b1 s s0 s1 y).1) fun x hx => absurd trivial hx
    rw [scal] at q2 q3
    rw [q1]
    refine (abs_add_le _ _).trans ((add_le_add q2 q3).trans ?_)
    have l1 := L1.coe_nonneg; have l2 := L2.coe_nonneg
    calc _ ≤ a n * L1 * |K| + a n * L2 * |K| := by gcongr
      _ = _ := by ring
  have r1 := rep (H := he) (Hs := fun y => h (up3 s y)) khe (up3_homeo s kh) (fun y => (b2 ε ε0.le (by linarith) y).1) (lipX hL2 n2)
  have r2 := rep (H := fun y => he (refl3 y)) (Hs := fun y => h (up3 s (refl3 y))) krh (refl_cpt (up3_homeo s kh)) (fun y => (b2 ε ε0.le (by linarith) y).2) fun y => by
    have := lipX hL2 n2 (refl3 y)
    have e : X (refl3 y) = X y := by
      simp only [hX, bump]
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold refl3; by_cases h : i = 3
      · subst h; rw [Function.update_self, neg_sq]
      · rw [Function.update_of_ne h]
    rw [e] at this; exact this
  have r1 := abs_le.1 r1
  have r2 := abs_le.1 r2
  -- positivity of the difference
  have kp : HasCompactSupport fun y => fe y + e y - J y := (kfe.add ke).sub kJ
  have P := A2_fold hl ap (hμ' n) (g0 n) (gU n) (gs n) (f := fun y => fe y + e y - J y) (h := he) kp khe (fun y hy => by
      have z : U ∘ (up3 ε) =ᶠ[𝓝 y] fun _ => 0 := by
        have : ∀ᶠ z : E4 in 𝓝 y, z 3 < c - ε := (isOpen_lt (continuous_apply 3) continuous_const).mem_nhds (by show y 3 < c - ε; linarith)
        filter_upwards [this] with z hz
        exact oU _ (by rw [up33]; linarith)
      have z1 : lap Ue y = 0 := (lap_near z).trans (lap_zero y)
      have z2 : Ue y = 0 := z.eq_of_nhds
      have z3 : fe y = 0 := of _ (by rw [up33]; linarith)
      simp only [hJ]
      rw [z1, z2, z3, oe y hy]; ring) (fun y hy => oh _ (by rw [up33]; linarith)) (fun y => by have := sup y; simp only [hJ, hfe]; linarith) fun y => h0 _
  have split : ∀ {H : E4 → ℝ}, HasCompactSupport H → A2 (μ n) (a n) (fun y => fe y + e y - J y) H = A2 (μ n) (a n) fe H + A2 (μ n) (a n) e H - A2 (μ n) (a n) J H := fun {H} kH => by
    rw [A2_sub hl ap (hμ' n) N0 (f := fun y => fe y + e y) (kfe.add ke) kJ kH]
    have := A2_lin hl ap (hμ' n) N0 kfe ke kH 1 1
    simp only [one_mul] at this
    rw [this]
  rw [split khe, split krh] at P
  have en : 0 ≤ A2 (μ n) (a n) e fun y => he (refl3 y) := A2_nn hl ap (hμ' n) N0 NU ke krh e0 (fun y => h0 _) fun x hx => absurd trivial hx
  have sm : a n * (L1 + L2) * |K| ≤ η / 8 := by linarith
  have low : A2 (μ n) (a n) (fun y => f (up3 s y)) (fun y => h (up3 s y)) - A2 (μ n) (a n) (fun y => f (up3 s y)) (fun y => h (up3 s (refl3 y))) ≤ _ := low
  linarith [r1.1, r2.2]

end RealTime.AdsM
