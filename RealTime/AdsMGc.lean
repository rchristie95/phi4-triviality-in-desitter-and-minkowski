import RealTime.AdsMGb
import RealTime.AdsMCa
import RealTime.SoftUpper
import RealTime.SoftLe
/-!
# The states of the models; the bound by the critical model without mass; a soft profile; smooth bumps
-/
open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open FlatTriviality
namespace RealTime.AdsM
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb)
open DSTriviality.Phi4 (Cfg Loc)
open RealTime.Soft

variable {l b a : ℝ} {σ μ : ProbabilityMeasure Cfg}

lemma st_half (hl : 0 < l) {m : ℝ} (h : AdsState (phiSpin l b) (phiK 1 (-2 + m)) σ) : St hl b (fun x => m / (x 3 : ℝ) ^ 2) HS σ := by
  have := Gap.lim_half (good_phi hl b) h
  rw [phiK_dK] at this
  simp only [neg_add_cancel_comm] at this
  exact this

lemma st_pot (hl : 0 < l) {m : ℝ} {V : (Fin 4 → ℝ) → ℝ} (h : StateK (phiSpin l b) (potK a m V) σ) : St hl b (fun x => a ^ 2 * m * V fun i => a * x i) (fun _ => True) σ := by
  obtain ⟨m', hm, st⟩ := h
  refine ⟨_, exh_cube hm, (lim_iff (good_phi hl b).nice (good_phi hl b).same).2 ?_⟩
  rw [← potK_dK]; exact st

lemma st_flat (hl : 0 < l) (h : State (phiSpin l b) 1 μ) : St hl b (fun _ => 0) (fun _ => True) μ := by
  have := Gap.lim_flat (good_phi hl b) zero_le_one h
  rw [Real.toNNReal_one] at this
  have e : dK (fun _ => 0) = fl 1 := by ext x y; unfold dK; simp
  unfold St; rw [e]; exact this

lemma half_bd {m : ℝ} (m0 : 0 ≤ m) {x : Z4} (hx : HS x) : 0 ≤ m / (x 3 : ℝ) ^ 2 ∧ m / (x 3 : ℝ) ^ 2 ≤ m := by
  have h : (1 : ℝ) ≤ x 3 := by exact_mod_cast hx
  exact ⟨by positivity, div_le_self m0 (one_le_pow₀ h)⟩

/-- The profile `ε²/(ε² + s²)`. -/
noncomputable def qe (ε s : ℝ) : ℝ := ε ^ 2 / (ε ^ 2 + s ^ 2)

lemma qe_wave {ε : ℝ} (e0 : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (qe ε) ∧ (∀ s, qe ε (-s) = qe ε s) ∧ (∀ s, 0 ≤ qe ε s) ∧ (∀ s, qe ε s ≤ 1) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, |qe ε s - qe ε t| ≤ C * |s - t| := by
  have p : ∀ s, 0 < ε ^ 2 + s ^ 2 := fun s => by positivity
  refine ⟨contDiff_const.div (by fun_prop) fun s => (p s).ne', fun s => by unfold qe; rw [neg_sq], fun s => by unfold qe; positivity, fun s => by unfold qe; rw [div_le_one (p s)]; nlinarith [sq_nonneg s], 1 / ε, by positivity, fun s t => ?_⟩
  have h1 : ∀ s, ε * |s| ≤ (ε ^ 2 + s ^ 2) / 2 := fun s => by rw [← sq_abs s]; nlinarith [sq_nonneg (ε - |s|)]
  have h2 : ∀ s, ε ^ 2 ≤ ε ^ 2 + s ^ 2 := fun s => by nlinarith [sq_nonneg s]
  have e : qe ε s - qe ε t = ε ^ 2 * ((t + s) * (t - s)) / ((ε ^ 2 + s ^ 2) * (ε ^ 2 + t ^ 2)) := by
    unfold qe; rw [div_sub_div _ _ (p s).ne' (p t).ne']; congr 1; ring
  rw [e, abs_div, abs_of_pos (mul_pos (p s) (p t)), div_le_iff₀ (mul_pos (p s) (p t)), abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2), abs_sub_comm t s]
  have k : ε * (ε ^ 2 * |t + s|) ≤ (ε ^ 2 + s ^ 2) * (ε ^ 2 + t ^ 2) := by
    have a1 := abs_add_le t s
    have b1 := mul_le_mul (h2 s) (h1 t) (by positivity) (p s).le
    have b2 := mul_le_mul (h2 t) (h1 s) (by positivity) (p t).le
    calc _ ≤ ε * (ε ^ 2 * (|t| + |s|)) := by gcongr
      _ = ε ^ 2 * (ε * |t|) + ε ^ 2 * (ε * |s|) := by ring
      _ ≤ _ := by linarith
  calc ε ^ 2 * (|t + s| * |s - t|) = 1 / ε * |s - t| * (ε * (ε ^ 2 * |t + s|)) := by field_simp
    _ ≤ _ := by gcongr

/-- A smooth function that is `B` for `|y|² ≤ R` and `0` for `|y|² ≥ R + 1`. -/
noncomputable def bump (R B : ℝ) (y : Fin 4 → ℝ) : ℝ := B * Real.smoothTransition (R + 1 - ∑ i, y i ^ 2)

lemma bump_smooth (R B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump R B) := contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma bump_cpt (R B : ℝ) : HasCompactSupport (bump R B) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) (|R| + 1)) fun y hy => ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  have : R + 1 ≤ ∑ i, y i ^ 2 := by
    by_contra k
    push Not at k
    have : ‖y‖ ≤ |R| + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have h1 : y i ^ 2 ≤ ∑ i, y i ^ 2 := single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith [le_abs_self R, abs_nonneg R]
    linarith
  unfold bump; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma bump_nn (R : ℝ) {B : ℝ} (B0 : 0 ≤ B) (y : Fin 4 → ℝ) : 0 ≤ bump R B y := mul_nonneg B0 (Real.smoothTransition.nonneg _)

lemma bump_eq {R B : ℝ} {y : Fin 4 → ℝ} (h : ∑ i, y i ^ 2 ≤ R) : bump R B y = B := by
  unfold bump; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A bound for a function with compact support and all its small shifts. -/
lemma dom_bump {f : (Fin 4 → ℝ) → ℝ} (cf : Continuous f) (kf : HasCompactSupport f) : ∃ R B : ℝ, 0 ≤ B ∧ ∀ R' B', R ≤ R' → B ≤ B' → (∀ s, 0 ≤ s → s ≤ 1 → ∀ y, |f (up3 s y)| ≤ bump R' B' y ∧ |f (up3 s (refl3 y))| ≤ bump R' B' y) ∧
    ∀ s, 0 ≤ s → s ≤ 1 → ∀ y, f (up3 s y) ≠ 0 → ∑ i, y i ^ 2 ≤ R' := by
  obtain ⟨R0, hR0⟩ := kf.isCompact.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := kf.exists_bound_of_continuous cf
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have s1 : ∀ s, 0 ≤ s → s ≤ 1 → ∀ y, f (up3 s y) ≠ 0 → ∑ i, y i ^ 2 ≤ 4 * (|R0| + 1) ^ 2 := fun s s0 s1 y hy => by
    have h1 : ‖up3 s y‖ ≤ |R0| := (hR0 _ (subset_tsupport _ hy)).trans (le_abs_self _)
    have h2 : ∀ i, |y i| ≤ |R0| + 1 := fun i => by
      have h3 := (norm_le_pi_norm (up3 s y) i).trans h1
      rw [Real.norm_eq_abs] at h3
      unfold up3 at h3
      by_cases h : i = 3
      · subst h
        rw [Pi.add_apply, Pi.single_eq_same] at h3
        have := abs_le.1 h3
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero] at h3; linarith
    calc _ ≤ ∑ _i : Fin 4, (|R0| + 1) ^ 2 := sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 i) 2
      _ = _ := by simp
  refine ⟨4 * (|R0| + 1) ^ 2, B, B0, fun R' B' hR hB' => ⟨fun s s0 s1' y => ?_, fun s s0 s1' y hy => (s1 s s0 s1' y hy).trans hR⟩⟩
  have B0' := B0.trans hB'
  constructor
  · by_cases h : f (up3 s y) = 0
    · rw [h, abs_zero]; exact bump_nn _ B0' _
    · rw [bump_eq ((s1 s s0 s1' y h).trans hR)]; exact (hB _).trans hB'
  · by_cases h : f (up3 s (refl3 y)) = 0
    · rw [h, abs_zero]; exact bump_nn _ B0' _
    · have e : ∑ i, refl3 y i ^ 2 = ∑ i, y i ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        unfold refl3; by_cases h : i = 3
        · subst h; rw [Function.update_self, neg_sq]
        · rw [Function.update_of_ne h]
      have := s1 s s0 s1' _ h
      rw [e] at this
      rw [bump_eq (this.trans hR)]; exact (hB _).trans hB'

/-- **The bound by the critical model**: for states with any site term `γ_n ≥ 0`, `limsup ⟨φ(f)φ(h)⟩ ≤ r ∬ f h/(4π²|x-y|²)` for `f, h ≥ 0`. -/
theorem flat_up {g r : ℝ} (hl : 0 < g / 4) (FL : FlatLimit g b r) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {D : ℕ → Z4 → Prop} {γ : ℕ → Z4 → ℝ} {U : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure Cfg} (hσ : ∀ n, St hl b (γ n) (D n) (σ n))
    (g0 : ∀ n x, D n x → 0 ≤ γ n x) (gU : ∀ n x, D n x → γ n x ≤ U n) {f h : (Fin 4 → ℝ) → ℝ} (cf : Continuous f) (kf : HasCompactSupport f) (ch : Continuous h) (kh : HasCompactSupport h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y)
    (out : ∀ n, ∀ x : Z4, ¬ D n x → f (fun i => a n * x i) = 0 ∧ h (fun i => a n * x i) = 0) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ n in atTop, A2 (σ n) (a n) f h ≤ r * form greenFlat f h + ε := by
  have g' := good_phi hl b
  obtain ⟨M, hM⟩ := g'.bdd (1 : ℝ).toNNReal
  obtain ⟨μ, φ, hφ, h'⟩ := Dom.exists_lim g'.nice (below_fl (1 : ℝ).toNNReal) hM (V := cube) fun _ _ _ => trivial
  have hμ : State (phiSpin (g / 4) b) 1 μ := ⟨φ, hφ.tendsto_atTop, fun F => by
    have := (lim_iff g'.nice g'.same).1 h' F
    simpa only [flat_K _ zero_le_one] using this⟩
  have T := FL a (fun _ => μ) a0 ha (fun _ => hμ) f h cf kf ch kh
  filter_upwards [T.eventually (gt_mem_nhds (show r * form greenFlat f h < r * form greenFlat f h + ε by linarith))] with n hn
  refine le_trans ?_ hn.le
  by_cases ne : ∃ x, D n x
  · obtain ⟨x, hx⟩ := ne
    have U0 : 0 ≤ U n := (g0 n x hx).trans (gU n x hx)
    exact A2_le hl (a0 n) (hσ n) (st_flat hl hμ) (g0 n) (fun _ _ => le_rfl) kf kh f0 h0 (out n) fun x y hx hy =>
      cmp_two hl (hσ n) (st_flat hl hμ) (fun _ _ => trivial) (g0 n) (gU n) (fun _ _ => le_rfl) (fun _ _ => U0) (g0 n) hx hy
  · push Not at ne
    refine le_trans (le_of_eq ?_) (A2_nn hl (a0 n) (st_flat hl hμ) (fun _ _ => le_rfl) (U := 0) (fun _ _ => le_rfl) kf kh f0 h0 fun x hx => absurd trivial hx)
    unfold A2
    rw [aver_sum (s := ∅) fun x _ => (out n x (ne x)).1]
    simp [lin]

end RealTime.AdsM
