import FixedCoupling.RgBxS6
import DSTriviality.PhiField
import DSTriviality.SphOffset
/-!
# Package B-b, part 7: the limit of infinite volume

`bxS_inf` : if the errors are small in all cubes `zb N`, `N ≥ N₀`, the mixed moments of a state are close to those of the torus.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)
open DSTriviality.Phi4 (Loc loc_lin)

lemma bxS_loc_prod {α : Type*} (s : Finset Z4) (u : Finset α) (g : α → Z4 → ℝ) : Loc s fun σ => ∏ i ∈ u, ∑ x ∈ s, g i x * σ x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (loc_lin s fun _ => 0).pow 0
  | insert i u hi ih => simp only [Finset.prod_insert hi]; exact (loc_lin s (g i)).mul ih

lemma bxS_ext {R N : ℕ} (h : R ≤ N) (f : Z4 → ℝ) (φ : zb N → ℝ) : ∑ x ∈ zb R, f x * Phi4.ext (zb N) φ x = lin (fun x : zb N => bxS_tr R f x) φ := by
  unfold lin
  have e : ∀ x : zb N, bxS_tr R f x * φ x = (fun y : Z4 => bxS_tr R f y * Phi4.ext (zb N) φ y) x := fun x => by dsimp only; rw [Phi4.ext_in]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_coe_sort (zb N) fun y : Z4 => bxS_tr R f y * Phi4.ext (zb N) φ y]
  refine Finset.sum_subset_zero_on_sdiff (fun x hx => mem_zb.2 ((mem_zb.1 hx).trans h)) (fun x hx => ?_) fun x hx => ?_
  · have : R < nrm x := by have := (Finset.mem_sdiff.1 hx).2; rw [mem_zb] at this; omega
    unfold bxS_tr; rw [ite_eq_left this, zero_mul]
  · unfold bxS_tr; rw [ite_eq_right (not_lt.2 (mem_zb.1 hx))]

section
variable {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)}

lemma bxS_isSt (hl : 0 < l) (h : bx_IsSt l b a t σ) : Phi4.IsState (l / 4) (2 * b) 1 (0, t) a σ :=
  (phi_stateK (by positivity) fun x y => by have := siteK_cp 1 t a x y; simpa using this).1 h

/-- Local functions. -/
lemma bxS_loc_lim (hl : 0 < l) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ (k : ℕ) (g : Fin k → Z4 → ℝ) (R : ℕ),
    Integrable (fun φ : Site → ℝ => ∏ i, ∑ x ∈ zb R, g i x * φ x) (σ : Measure (Site → ℝ)) ∧
    Tendsto (fun j => avg (fun _ => l) (fun _ => 2 * b) (bx_KL a t (zb (m j))) fun φ => ∏ i, lin (fun x : zb (m j) => bxS_tr R (g i) x) φ) atTop
      (𝓝 (∫ φ : Site → ℝ, ∏ i, ∑ x ∈ zb R, g i x * φ x ∂(σ : Measure (Site → ℝ)))) := by
  obtain ⟨hl4, m, hm, L⟩ := Phi4.state_lim (bxS_isSt hl h) (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩)
  refine ⟨m, hm, fun k g R => ?_⟩
  have loc := bxS_loc_prod (zb R) Finset.univ g
  refine ⟨(L loc).1, (L loc).2.congr' ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop R)] with j hj
  rw [Phi4.law_ev hl4 (zb (m j)) (f := fun φ => ∏ i, lin (fun x : zb (m j) => bxS_tr R (g i) x) φ) loc.1.measurable fun φ => Finset.prod_congr rfl fun i _ => bxS_ext hj (g i) φ]
  have q := GS.ev_avg (mu := 2 * b) hl4 (Matrix.of fun x y : zb (m j) => GS.cp 1 (0, t) a x y) fun φ => ∏ i, lin (fun x : zb (m j) => bxS_tr R (g i) x) φ
  rw [show 4 * (l / 4) = l by ring] at q
  refine q.trans ?_
  congr 1
  ext x y
  rw [bx_KL_apply, Matrix.of_apply]
  have := siteK_cp 1 t a x y
  simpa using this.symm

/-- The sums over larger and larger cubes. -/
lemma bxS_R_lim (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) {k : ℕ} {g : Fin k → Z4 → ℝ} (hg : ∀ i x, |g i x| ≤ bxS_w a x) :
    Tendsto (fun R => ∫ φ : Site → ℝ, ∏ i, ∑ x ∈ zb R, g i x * φ x ∂(σ : Measure (Site → ℝ))) atTop (𝓝 (∫ φ : Site → ℝ, ∏ i, ∑' x, g i x * φ x ∂(σ : Measure (Site → ℝ)))) := by
  have t0' : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
  have st := bxS_isSt hl h
  have G := Phi4.good_ae a0 a1 t0' st
  have w : ∀ x : Z4, bxS_w a x = a ^ 3 * Spin.Om a x ^ 3 := fun x => by unfold bxS_w; rw [cf_Om]
  have key := (Phi4.NN_exp a0 a1 t0' st 1).const_mul (k.factorial : ℝ)
  have a3 : a ^ 3 ≤ 1 := pow_le_one₀ a0.le a1
  have tz : Tendsto zb atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun m n h x hx => mem_zb.2 ((mem_zb.1 hx).trans h)) fun x => ⟨nrm x, mem_zb.2 le_rfl⟩
  have bd : ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), ∀ i, Summable (fun x => |g i x * φ x|) ∧ ∑' x, |g i x * φ x| ≤ Phi4.NN a φ := by
    filter_upwards [G] with φ hφ i
    have hs : Summable fun x : Z4 => Spin.Om a x ^ 3 * |φ x| := hφ
    have le : ∀ x, |g i x * φ x| ≤ Spin.Om a x ^ 3 * |φ x| := fun x => by
      have o := pow_pos (Spin.Om_pos a x) 3
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((hg i x).trans ?_) (abs_nonneg _)
      rw [w]; exact mul_le_of_le_one_left o.le a3
    have s1 := Summable.of_nonneg_of_le (fun x => abs_nonneg _) le hs
    exact ⟨s1, s1.tsum_le_tsum le hs⟩
  refine tendsto_integral_of_dominated_convergence _ (fun R => ?_) key (fun R => ?_) ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [bd] with φ hφ
    have N0 : 0 ≤ Phi4.NN a φ := by
      unfold Phi4.NN
      exact tsum_nonneg fun x => mul_nonneg (pow_pos (Spin.Om_pos a x) 3).le (abs_nonneg _)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    have p : ∏ i, |∑ x ∈ zb R, g i x * φ x| ≤ ∏ _i : Fin k, Phi4.NN a φ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (((hφ i).1.sum_le_tsum _ fun _ _ => abs_nonneg _).trans (hφ i).2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at p
    have := Real.pow_div_factorial_le_exp _ N0 k
    rw [div_le_iff₀ (by positivity)] at this
    rw [one_mul]
    linarith
  · filter_upwards [bd] with φ hφ
    exact tendsto_finsetProd _ fun i _ => (hφ i).1.of_abs.hasSum.comp tz

/-- The averages of a state as sums. -/
lemma bxS_fld (a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) (h : C(S4, ℝ)) (φ : Site → ℝ) :
    (bx_latSys a σ).fld h φ = ∑' x : Z4, bxS_w a x * h (stereo fun i => a * x i) * φ x := by
  change a ^ 3 * sphField a h φ = _
  unfold sphField
  rw [← tsum_mul_left]
  exact tsum_congr fun x => by unfold bxS_w cf; ring

/-- **From the finite systems to a state of the infinite lattice.** -/
theorem bxS_inf (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) {n : ℕ} [NeZero n] {bT : Tor n → ℝ} {β : Z4 → ℝ} {R : ℕ} {η : ℝ} {N₀ : ℕ}
    (H : ∀ N, N₀ ≤ N → bxS_Set l b a t n (zb N) bT β ∧ bxS_Err l b a t n (zb N) bT β R η) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (η1 : 512 * Λ * η ^ 2 ≤ 1)
    (hS : (bx_latSys a σ).S ≤ Λ ∨ avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_w a (bxS_c x)) φ ^ 2) ≤ Λ)
    {m : ℕ} {g : Fin m → Z4 → ℝ} (hg : ∀ i x, |g i x| ≤ bxS_w a x) :
    |∫ φ : Site → ℝ, ∏ i, ∑' x, g i x * φ x ∂(σ : Measure (Site → ℝ)) - avg (fun _ => l) bT (bx_tK n) (fun φ => ∏ i, lin (fun x : Tor n => g i (bxS_c x)) φ)|
      ≤ 20 * ((2 * m).factorial * 8 ^ m) * √(138 * Λ) ^ m * (√(138 * Λ) * η) := by
  obtain ⟨M, hM, L⟩ := bxS_loc_lim hl t0 h
  have aw : ∀ x, |bxS_w a x| ≤ bxS_w a x := fun x => (abs_of_nonneg (bxS_w_nn a0 x)).le
  have two : ∀ (V : Finset Z4) (R : ℕ) φ, ∏ _i : Fin 2, lin (fun x : V => bxS_tr R (bxS_w a) x) φ = lin (fun x : V => bxS_tr R (bxS_w a) x) φ ^ 2 := fun V R φ => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have near : ∀ᶠ j in atTop, avg (fun _ => l) (fun _ : zb (M j) => 2 * b) (bx_KL a t (zb (M j))) (fun φ => lin (fun x : zb (M j) => bxS_wn a R x) φ ^ 2) ≤ 2 * Λ ∨
      avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ 2 * Λ := by
    rcases hS with hS | hS
    · have l1 := fun R => (L 2 (fun _ => bxS_w a) R).2
      have mono : ∀ R', R ≤ R' → ∫ φ : Site → ℝ, ∏ _i : Fin 2, ∑ x ∈ zb R, bxS_w a x * φ x ∂(σ : Measure (Site → ℝ)) ≤ ∫ φ : Site → ℝ, ∏ _i : Fin 2, ∑ x ∈ zb R', bxS_w a x * φ x ∂(σ : Measure (Site → ℝ)) := fun R' hR =>
        le_of_tendsto_of_tendsto' (l1 R) (l1 R') fun j => by
          simp only [two]
          refine bxS_sq_mono (fun _ => hl) (bxS_KL_nn t0) (fun x => bxS_wn_nn a0 R x) fun x => ?_
          unfold bxS_tr; split_ifs
          · exact le_rfl
          · exact bxS_w_nn a0 x
          · omega
          · exact le_rfl
      have l2 := bxS_R_lim hl a0 a1 t0 h (g := fun _ : Fin 2 => bxS_w a) fun _ => aw
      have l3 : ∫ φ : Site → ℝ, ∏ _i : Fin 2, ∑ x ∈ zb R, bxS_w a x * φ x ∂(σ : Measure (Site → ℝ)) ≤ (bx_latSys a σ).S := by
        refine (ge_of_tendsto l2 (eventually_atTop.2 ⟨R, mono⟩)).trans (le_of_eq ?_)
        refine integral_congr_ae (ae_of_all _ fun φ => ?_)
        dsimp only
        rw [bxS_fld, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        exact tsum_congr fun x => by simp
      have l4 := (l1 R).eventually_lt_const (show _ < 2 * Λ by linarith)
      filter_upwards [l4] with j hj
      left
      simp only [two] at hj
      exact hj.le
    · refine Eventually.of_forall fun j => Or.inr ?_
      have := bxS_sq_mono (lam := fun _ : Tor n => l) (b := bT) (fun _ => hl) bx_tK_nn (h := fun x => bxS_wn a R (bxS_c x)) (h' := fun x => bxS_w a (bxS_c x)) (fun x => bxS_wn_nn a0 R _) fun x => bxS_wn_le a0 R _
      linarith
  have fin : ∀ R', R ≤ R' → |∫ φ : Site → ℝ, ∏ i, ∑ x ∈ zb R', g i x * φ x ∂(σ : Measure (Site → ℝ)) - avg (fun _ => l) bT (bx_tK n) (fun φ => ∏ i, lin (fun x : Tor n => g i (bxS_c x)) φ)|
      ≤ 20 * ((2 * m).factorial * 8 ^ m) * √(138 * Λ) ^ m * (√(138 * Λ) * η) := fun R' hR => by
    refine le_of_tendsto (((L m g R').2.sub_const _).abs) ?_
    filter_upwards [near, hM.eventually (eventually_ge_atTop N₀)] with j h1 h2
    have := bxS_fin (H _ h2).1 (H _ h2).2 (Λ := 2 * Λ) (by linarith) (by linarith) h1 hg hR
    rwa [show 69 * (2 * Λ) = 138 * Λ by ring] at this
  exact le_of_tendsto (((bxS_R_lim hl a0 a1 t0 h hg).sub_const _).abs) (eventually_atTop.2 ⟨R, fin⟩)
end
end Rg
