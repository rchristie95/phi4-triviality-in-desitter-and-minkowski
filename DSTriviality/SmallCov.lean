module

public import DSTriviality.SmallFlat
public import DSTriviality.SphSeqOff
public import DSTriviality.BridgeCrit
public import DSTriviality.StatementSmallCoupling

/-!
# The covariances with the constant `Z`

`qa_Z`: if the block averages of `S n`, divided by `L⁶`, converge to `Z` times those of the massless propagator, then the averages on the sphere have the covariance `Z ∬ h h green`.
`qa_crit`, `qa_shift`: this holds for the critical two-point function, and for the models with mass shift `K a²`.
`cov_Z`: the same for one test function on flat space.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.S4

open _root_.FlatTriviality Flat
open Current hiding IK
open GS (nphi nphi_law lieb_phi)

lemma fl_mul {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) : Tendsto (fun n => (⌊1 / a n⌋₊ : ℝ) * a n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => 1 - a n) (h := fun _ => 1) (by simpa using ha.const_sub 1) tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have := Nat.lt_floor_add_one (1 / a n)
    rw [div_lt_iff₀ (a0 n)] at this
    change 1 - a n ≤ _
    linarith
  · have := Nat.floor_le (show 0 ≤ 1 / a n from (one_div_pos.2 (a0 n)).le)
    rwa [le_div_iff₀ (a0 n)] at this

/-- **Covariances from block averages**, with the constant. -/
lemma sg_Z {S : ℕ → Z4 → ℝ} (S0 : ∀ n x, 0 ≤ S n x) {Z : ℝ} (Z0 : 0 < Z) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))) :
    Tendsto (fun n => sg (S n) (L n) / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (kmu (bx 1)).toReal)) ∧ ∀ f g : Test, Tendsto (fun n => cov (S n) (L n) f g) atTop (𝓝 (free f g)) := by
  set N : ℕ → ℝ := fun n => Z * ((max 1 (L n) : ℕ) : ℝ) ^ 6 with hN
  have N0 : ∀ n, 0 < N n := fun n => by
    have : (0 : ℝ) < ((max 1 (L n) : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [hN]; positivity
  have LN : ∀ᶠ n in atTop, N n = Z * (L n : ℝ) ^ 6 := (hL.eventually_ge_atTop 1).mono fun n h => by simp only [hN]; rw [max_eq_right h]
  have hb' : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := fun m hm k => by
    have := (hb m hm k).const_mul Z⁻¹
    rw [inv_mul_cancel_left₀ Z0.ne'] at this
    refine this.congr' (LN.mono fun n h => ?_)
    dsimp only
    rw [h, inv_mul_eq_div, div_div, mul_comm Z]
  refine ⟨?_, cov_free S0 hL N0 hb'⟩
  refine ((sg_lim S0 hL N0 hb').const_mul Z).congr' (LN.mono fun n h => ?_)
  dsimp only
  rw [h, mul_div_assoc', mul_div_mul_left _ _ Z0.ne']

/-- **The averages on the sphere**, with the constant. -/
theorem qa_Z {S : ℕ → Z4 → ℝ} (T : ∀ n, Two (S n)) (C3 : ∀ n, Mono4 (S n)) {Z : ℝ} (Z0 : 0 < Z) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (⌊1 / a n⌋₊ / m) k / (⌊1 / a n⌋₊ : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))) (h : C(S4, ℝ)) :
    Tendsto (fun n => a n ^ 6 * qa (S n) (a n) (fun x => h (sp (pa (a n) x)))) atTop (𝓝 (Z * _root_.FlatTriviality.greenCov h h)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have hL := fl_top ha a0
  obtain ⟨s, c⟩ := sg_Z (fun n x => ((T n).pos x).le) Z0 hL hb
  have q := qa_limS T C3 (fun n => mono_top (C3 n)) ha a0 c (h := fun y => h (sp y)) (h.continuous.comp sp_cont) (M := M) fun y => hM _ (Set.mem_univ _)
  have e : 1 ^ 6 * (Z * (kmu (bx 1)).toReal * KK fun y => h (sp y)) = Z * _root_.FlatTriviality.greenCov h h := by
    unfold KK _root_.FlatTriviality.greenCov
    rw [chart_cov, one_pow, one_mul, mul_assoc, mul_div_cancel₀ _ bx_pos.ne']
  rw [← e]
  refine (((fl_mul ha a0).pow 6).mul (s.mul q)).congr' ?_
  filter_upwards [hL.eventually_ge_atTop 1] with n h1
  have : (0 : ℝ) < ⌊1 / a n⌋₊ := by exact_mod_cast h1
  have := sg_pos (T n) (L := ⌊1 / a n⌋₊)
  field_simp

/-- One test function on flat space, with the constant. -/
theorem cov_Z {S : ℕ → Z4 → ℝ} (T : ∀ n, Two (S n)) {Z : ℝ} (Z0 : 0 < Z) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (⌊1 / a n⌋₊ / m) k / (⌊1 / a n⌋₊ : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))) (f : Test) :
    Tendsto (fun n => a n ^ 6 * na (S n) (a n) f) atTop (𝓝 (Z * _root_.FlatTriviality.masslessCov f f)) := by
  have hL := fl_top ha a0
  obtain ⟨s, c⟩ := sg_Z (fun n x => ((T n).pos x).le) Z0 hL hb
  have q := na_limS T ha a0 c f
  have e : 1 ^ 6 * (Z * (kmu (bx 1)).toReal * free f f) = Z * _root_.FlatTriviality.masslessCov f f := by
    unfold free _root_.FlatTriviality.masslessCov
    rw [one_pow, one_mul, mul_assoc, mul_div_cancel₀ _ bx_pos.ne', kmu_int, ← integral_const_mul]
    congr 2; ext z; ring
  rw [← e]
  refine (((fl_mul ha a0).pow 6).mul (s.mul q)).congr' ?_
  filter_upwards [hL.eventually_ge_atTop 1] with n h1
  have : (0 : ℝ) < ⌊1 / a n⌋₊ := by exact_mod_cast h1
  have := sg_pos (T n) (L := ⌊1 / a n⌋₊)
  field_simp

section
variable {l mc Z : ℝ} (R : RGFlat l mc Z)
include R

lemma two_mass {m : ℝ} (h : mc ≤ m) : Two (GJ (nphi l m) 1) := by
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l) (mu := m) (J := 1) (t := 0) (a := 1) R.l_pos le_rfl
  exact phi_two R.l_pos one_pos (R.crit.symm.le.trans (Jc_mono R.l_pos h)) hμ

lemma mono4_mass (m : ℝ) : Mono4 (GJ (nphi l m) 1) := by
  have := mono4_phi R.l_pos m 1
  unfold Phi4.phG0 at this
  simp only [phG_SS] at this
  exact this

/-- The critical model. -/
theorem qa_crit {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (h : C(S4, ℝ)) :
    Tendsto (fun n => a n ^ 6 * qa (GJ (nphi l mc) 1) (a n) (fun x => h (sp (pa (a n) x)))) atTop (𝓝 (Z * _root_.FlatTriviality.greenCov h h)) :=
  qa_Z (S := fun _ => GJ (nphi l mc) 1) (fun _ => two_mass R le_rfl) (fun _ => mono4_mass R mc) R.Z_pos ha a0 (fun _ hm k => crit_all R (fl_top ha a0) hm k) h

/-- The models with mass shift `K a²`. -/
theorem qa_shift {K : ℝ} (K0 : 0 < K) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (h : C(S4, ℝ)) :
    Tendsto (fun n => a n ^ 6 * qa (Sm l mc K (a n)) (a n) (fun x => h (sp (pa (a n) x)))) atTop (𝓝 (Z * _root_.FlatTriviality.greenCov h h)) :=
  qa_Z (fun n => two_mass R (le_add_of_nonneg_right (by positivity))) (fun n => mono4_mass R _) R.Z_pos ha a0 (fun _ hm k => shift_blocks R K0 a0 ha (fl_top ha a0) (fl_mul ha a0) hm k) h

theorem na_crit {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (f : Test) :
    Tendsto (fun n => a n ^ 6 * na (GJ (nphi l mc) 1) (a n) f) atTop (𝓝 (Z * _root_.FlatTriviality.masslessCov f f)) :=
  cov_Z (S := fun _ => GJ (nphi l mc) 1) (fun _ => two_mass R le_rfl) R.Z_pos ha a0 (fun _ hm k => crit_all R (fl_top ha a0) hm k) f

end

end DSTriviality.S4
