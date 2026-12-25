module

public import DSTriviality.BridgeExact

/-!
# The second moment of the field against a non-negative function, as a function of the mass

`∑∑ w w' G` increases with the region and with the mass term, and its increments are at most `U²` times the ones for `w = 1`, if `0 ≤ w ≤ U`.  So it is continuous in the mass on the infinite lattice, and takes all values (`exact_massW`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- `⟨(∫ w χ)²⟩`. -/
noncomputable def QM (l b J a : ℝ) (w : Site → ℝ) (A : ℝ) (V : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => Lf J a V w φ ^ 2

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x)
include hl J0 a0

/-- A sharp form of `site_two`. -/
lemma site_twoE (V : Finset Z4) (A : ℝ) (ρ ρ' : Site → ℝ) {η : ℝ} (η0 : 0 < η) : QM l b J a (fun x => ρ x + ρ' x) A V ≤ (1 + η) * QM l b J a ρ A V + (1 + 1 / η) * QM l b J a ρ' A V := by
  unfold QM
  simp only [Lf_add]
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have P := lin_sm hl J0 a0 V
  have t : ∀ (c : ℝ) (h : V → ℝ), Tame fun φ => c * Src.lin h φ ^ 2 := fun c h => (Tame.const _).mul (tame_npow P (tame_ln h) 2)
  rw [← avg_smul', ← avg_smul', ← avg_add' P _ (t _ _) (t _ _)]
  refine avg_mono' P _ (tame_npow P ((tame_ln _).add (tame_ln _)) 2) ((t _ _).add (t _ _)) fun φ => ?_
  set p := Src.lin (fun x : V => ms a x.1 * ρ x.1) φ
  set q := Src.lin (fun x : V => ms a x.1 * ρ' x.1) φ
  have e : (1 + η) * p ^ 2 + (1 + 1 / η) * q ^ 2 - (p + q) ^ 2 = (η * p - q) ^ 2 / η := by field_simp; ring
  have : 0 ≤ (η * p - q) ^ 2 / η := by positivity
  linarith

/-- For a function with `|ρ| ≤ η` the moment is at most `η²` times the one for `1`. -/
lemma QM_abs {ρ : Site → ℝ} {η : ℝ} (hρ : ∀ x, |ρ x| ≤ η) {A : ℝ} (A0 : 0 ≤ A) (V : Finset Site) : QM l b J a ρ A V ≤ η ^ 2 * SV l b J a A V := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans (hρ 0)
  have P := lin_sm hl J0 a0 V
  have kk := all_nn hl J0 a0 V A0
  unfold QM
  rw [SV_lin hl J0 a0]
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  rw [sq_sum P, sq_sum P, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold mf
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have d := S2_nonneg (b := bS (2 * b) J.toNNReal a V) P kk x y
  have mx := (ms_pos a0 x.1).le; have my := (ms_pos a0 y.1).le
  have ww : ρ x.1 * ρ y.1 ≤ η ^ 2 := by rw [sq]; exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hρ _) (hρ _) (abs_nonneg _) η0)
  have := mul_le_mul_of_nonneg_left ww (mul_nonneg (mul_nonneg mx my) d)
  linarith

lemma QM_nn (A : ℝ) (V : Finset Site) : 0 ≤ QM l b J a w A V := site_sq hl J0 a0 V A _

include w0

lemma QM_mass {A A' : ℝ} (A0 : 0 ≤ A) (h : A ≤ A') (V : Finset Site) : QM l b J a w A V ≤ QM l b J a w A' V := (site_mass hl J0 a0 V A0 h w0).1

lemma QM_sub {A : ℝ} (A0 : 0 ≤ A) {U V : Finset Site} (h : U ⊆ V) : QM l b J a w A U ≤ QM l b J a w A V := by
  classical
  unfold QM
  rw [to_part hl J0 a0 h, to_all hl J0 a0 V]
  simp only [Lf_part hl J0 a0 h, Lf_lin hl J0 a0]
  have P := lin_sm hl J0 a0 V
  have nn := all_nn hl J0 a0 V A0
  have k0 : EntryNonneg (Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) A) := fun x y => by
    unfold Rg.K0; rw [Matrix.of_apply]; split_ifs; exacts [nn x y, le_rfl]
  have le : ∀ x y, Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) A x y ≤ (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) x y := fun x y => by
    unfold Rg.K0; rw [Matrix.of_apply]; split_ifs; exacts [le_rfl, nn x y]
  have mw : ∀ x : V, 0 ≤ ms a x.1 * w x.1 := fun x => mul_nonneg (ms_pos a0 _).le (w0 _)
  have g0 : ∀ x : V, 0 ≤ if x.1 ∈ U then ms a x.1 * w x.1 else 0 := fun x => by split_ifs; exacts [mw x, le_rfl]
  have g1 : ∀ x : V, (if x.1 ∈ U then ms a x.1 * w x.1 else 0) ≤ ms a x.1 * w x.1 := fun x => by split_ifs; exacts [le_rfl, mw x]
  rw [sq_sum P, sq_sum P]
  exact Finset.sum_le_sum fun x _ => mul_le_mul (g1 x) (mf_mono P k0 le g0 g1 x) (mf_nn P k0 g0 x) (mw x)

/-- The increments are at most `U²` times the ones of the plain sum. -/
lemma QM_diff {U : ℝ} (hU : ∀ x, w x ≤ U) {A A' : ℝ} (A0 : 0 ≤ A) (h : A ≤ A') (V : Finset Site) : QM l b J a w A' V - QM l b J a w A V ≤ U ^ 2 * (SV l b J a A' V - SV l b J a A V) := by
  have U0 : 0 ≤ U := (w0 0).trans (hU 0)
  have P := lin_sm hl J0 a0 V
  have K0 := all_nn hl J0 a0 V A0
  have le : ∀ x y : V, (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) x y ≤ (JS J.toNNReal a V + Matrix.diagonal fun x : V => A' * ms a x.1) x y := fun x y => by
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    refine add_le_add le_rfl ?_
    split_ifs; exacts [mul_le_mul_of_nonneg_right h (ms_pos a0 x.1).le, le_rfl]
  unfold QM
  rw [SV_lin hl J0 a0, SV_lin hl J0 a0]
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  rw [sq_sum P, sq_sum P, sq_sum P, sq_sum P, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold mf
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have d := sub_nonneg.2 (S2_mono (b := bS (2 * b) J.toNNReal a V) P K0 le x y)
  have mx := (ms_pos a0 x.1).le; have my := (ms_pos a0 y.1).le
  have ww : w x.1 * w y.1 ≤ U ^ 2 := by rw [sq]; exact mul_le_mul (hU _) (hU _) (w0 _) U0
  have := mul_le_mul_of_nonneg_left ww (mul_nonneg (mul_nonneg mx my) d)
  linarith

/-- **All values are taken** by the second moment against `w` on the infinite lattice. -/
theorem exact_massW {U R A1 A2 A₂ X K : ℝ} (hU : ∀ x, w x ≤ U) (R0 : 0 ≤ R)
    (lip : ∀ {A A' : ℝ} (V : Finset Site), 0 ≤ A → A ≤ A' → A' ≤ A₂ → 1 / (1 + SV l b J a A V) - R * (A' - A) ≤ 1 / (1 + SV l b J a A' V))
    (h0 : 0 ≤ A1) (h12 : A1 ≤ A2) (h3 : A2 ≤ A₂) (hK : ∀ V, SV l b J a A2 V ≤ K) (h1 : ∀ V, QM l b J a w A1 V ≤ X) (h2 : ∃ V, X ≤ QM l b J a w A2 V) :
    ∃ A, A1 ≤ A ∧ A ≤ A2 ∧ Tendsto (QM l b J a w A) atTop (𝓝 X) := by
  have K0 : 0 ≤ K := (SV_nn (b := b) hl J0 a0 A2 ∅).trans (hK ∅)
  have sK : ∀ {A}, 0 ≤ A → A ≤ A2 → ∀ V, SV l b J a A V ≤ K := fun A0 h V => (SV_mass hl J0 a0 A0 h V).trans (hK V)
  -- a bound for all regions
  have bdA : ∀ {A}, 0 ≤ A → A ≤ A2 → ∀ V, QM l b J a w A V ≤ U ^ 2 * K := fun {A} A0 h V => by
    refine le_trans (QM_abs hl J0 a0 (fun x => by rw [abs_of_nonneg (w0 x)]; exact hU x) A0 V) (mul_le_mul_of_nonneg_left (sK A0 h V) (sq_nonneg U))
  have bdd : ∀ {A}, 0 ≤ A → A ≤ A2 → BddAbove (Set.range (QM l b J a w A)) := fun A0 h => ⟨U ^ 2 * K, by rintro _ ⟨V, rfl⟩; exact bdA A0 h V⟩
  set G : ℝ → ℝ := fun A => ⨆ V, QM l b J a w A V with hG
  have lim : ∀ {A}, 0 ≤ A → A ≤ A2 → Tendsto (QM l b J a w A) atTop (𝓝 (G A)) := fun A0 h => tendsto_atTop_ciSup (fun _ _ h' => QM_sub hl J0 a0 w0 A0 h') (bdd A0 h)
  set c := U ^ 2 * (R * (1 + K) ^ 2) with hc
  have c0 : 0 ≤ c := by positivity
  have d1 : ∀ {A A'}, 0 ≤ A → A ≤ A' → A' ≤ A2 → G A ≤ G A' := fun A0 h h' => le_of_tendsto_of_tendsto' (lim A0 (h.trans h')) (lim (A0.trans h) h') fun V => QM_mass hl J0 a0 w0 A0 h V
  have d2 : ∀ {A A'}, 0 ≤ A → A ≤ A' → A' ≤ A2 → G A' - G A ≤ c * (A' - A) := fun {A A'} A0 h h' => by
    refine le_of_tendsto' ((lim (A0.trans h) h').sub (lim A0 (h.trans h'))) fun V => (QM_diff hl J0 a0 w0 hU A0 h V).trans ?_
    rw [hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg U)
    have p := SV_nn (b := b) hl J0 a0 A V; have p' := SV_nn (b := b) hl J0 a0 A' V
    have q := sK A0 (h.trans h') V; have q' := sK (A0.trans h) h' V
    have k := lip V A0 h (h'.trans h3)
    set x := SV l b J a A V; set y := SV l b J a A' V
    have k2 : 1 / (1 + x) - 1 / (1 + y) ≤ R * (A' - A) := by linarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)] at k2
    have k3 : (1 + x) * (1 + y) ≤ (1 + K) ^ 2 := by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have k4 := mul_le_mul_of_nonneg_left k3 (mul_nonneg R0 (sub_nonneg.2 h))
    linarith
  have cont : ContinuousOn G (Set.Icc A1 A2) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := c.toNNReal) fun x hx y hy => ?_).continuousOn
    rw [Real.coe_toNNReal _ c0, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · have k1 := d1 (h0.trans hx.1) h hy.2; have k2 := d2 (h0.trans hx.1) h hy.2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have k1 := d1 (h0.trans hy.1) h hx.2; have k2 := d2 (h0.trans hy.1) h hx.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have y1 : G A1 ≤ X := ciSup_le h1
  have y2 : X ≤ G A2 := by
    obtain ⟨V, hV⟩ := h2
    exact hV.trans (le_ciSup (bdd (h0.trans h12) le_rfl) V)
  obtain ⟨A, hA, e⟩ := intermediate_value_Icc h12 cont ⟨y1, y2⟩
  exact ⟨A, hA.1, hA.2, e ▸ lim (h0.trans hA.1) hA.2⟩

end one

end FlatTriviality
