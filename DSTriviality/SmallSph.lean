module

public import DSTriviality.SmallVol
public import DSTriviality.BridgeSphere2
public import DSTriviality.BridgeSphereR2

/-!
# The two-point functions of the states on the sphere, for bounded offsets of either sign

`two_main`: for `|t| ≤ T` and small `a` the two-point function `c` of a state satisfies (R), and `a⁶ ∑∑ Ω³ Ω³ |c - G|` is small, where `G` is the critical two-point function.
For `t ≥ 0` this follows from `vol_main`; for `t ≤ 0` the two-point function lies between that of the mass shift `4 T a²` and the critical one.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Small

open Flat S4
open Current hiding W
open Spin (Om Om_pos gV)
open GS (nphi nphi_law lieb_phi cp)
open _root_.FlatTriviality (Site StateK phiSpin siteK siteK_cp phi_stateK le_site good_phi)

variable {l b Z : ℝ}

/-- The two-point function of a state. -/
noncomputable def c2 (σ : ProbabilityMeasure (Site → ℝ)) (x y : Z4) : ℝ := ∫ φ, φ x * φ y ∂(σ : Measure (Site → ℝ))

/-- What is needed of a state. -/
structure TwoPt (l mc Sig ε a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) : Prop where
  int : ∀ x y : Z4, Integrable (fun φ : Site → ℝ => φ x * φ y) (σ : Measure (Site → ℝ))
  nn : ∀ x y, 0 ≤ c2 σ x y
  bd : ∃ B, ∀ x y, c2 σ x y ≤ B
  row : ∀ x (s : Finset Z4), a ^ 2 * ∑ y ∈ s, c2 σ x y * Om a y ^ 3 ≤ Sig * Om a x
  near : ∀ N, a ^ 6 * ∑ x ∈ zb N, ∑ y ∈ zb N, Om a x ^ 3 * Om a y ^ 3 * |c2 σ x y - GJ (nphi l mc) 1 (x - y)| ≤ ε

lemma gV_t0 (hl : 0 < l) (m a : ℝ) {t : ℝ} (t0 : 0 ≤ t) (V : Finset Z4) (x y : Z4) : gV (nphi l m) (fl 1) V x y ≤ gV (nphi l m) (cp 1 (0, t) a) V x y := by
  classical
  by_cases h : x ∈ V ∧ y ∈ V
  · rw [← fl_gV hl m a V ⟨x, h.1⟩ ⟨y, h.2⟩, ← At_gV hl m t a V ⟨x, h.1⟩ ⟨y, h.2⟩]
    exact At_mono (fun _ => by positivity) (JV_nn V) (JV_symm V) _ (fun x => by positivity) t0 _ _
  · unfold gV; rw [dite_eq_right h, dite_eq_right h]

lemma gV_t1 (hl : 0 < l) (m a : ℝ) {t : ℝ} (t0 : t ≤ 0) (V : Finset Z4) (x y : Z4) : gV (nphi l m) (cp 1 (0, t) a) V x y ≤ gV (nphi l m) (fl 1) V x y := by
  classical
  by_cases h : x ∈ V ∧ y ∈ V
  · rw [← fl_gV hl m a V ⟨x, h.1⟩ ⟨y, h.2⟩, ← At_gV hl m t a V ⟨x, h.1⟩ ⟨y, h.2⟩]
    exact At_mono (fun _ => by positivity) (JV_nn V) (JV_symm V) _ (fun x => by positivity) t0 _ _
  · unfold gV; rw [dite_eq_right h, dite_eq_right h]

/-- With an offset `t ≥ -K` the two-point function is at least that of the mass shift `4 K a²`. -/
lemma gV_t2 (hl : 0 < l) (m a : ℝ) {K t : ℝ} (K0 : 0 ≤ K) (ht : -K ≤ t) (V : Finset Z4) (x y : Z4) :
    gV (nphi l (m + 4 * K * a ^ 2)) (fl 1) V x y ≤ gV (nphi l m) (cp 1 (0, t) a) V x y := by
  classical
  by_cases h : x ∈ V ∧ y ∈ V
  · rw [← fl_gV hl _ a V ⟨x, h.1⟩ ⟨y, h.2⟩, ← At_gV hl m t a V ⟨x, h.1⟩ ⟨y, h.2⟩]
    have h := At_mono (lam := fun _ : V => 4 * l) (fun _ => by positivity) (JV_nn V) (JV_symm V) (fun _ => m + 4 * K * a ^ 2) (w := fun x : V => 4 * K * a ^ 2 + t * (a ^ 2 * Om a (x : Z4) ^ 2)) (fun x => by
      have a1 := Om_two a (x : Z4); have a2 := Om_pos a (x : Z4)
      have q : Om a (x : Z4) ^ 2 ≤ 4 := by nlinarith
      have q0 : 0 ≤ a ^ 2 * Om a (x : Z4) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right ht q0
      have h2 : K * (a ^ 2 * Om a (x : Z4) ^ 2) ≤ K * (a ^ 2 * 4) := by gcongr
      linarith) (zero_le_one) ⟨x, h.1⟩ ⟨y, h.2⟩
    unfold At at h ⊢
    convert h using 2
    · ext i; ring
    · ext i; ring
  · unfold gV; rw [dite_eq_right h, dite_eq_right h]

/-- The two-point function as a limit, `t ≥ 0`. -/
lemma c2_pos (hl : 0 < l) {t a : ℝ} (t0 : 0 ≤ t) {σ : ProbabilityMeasure (Site → ℝ)} (h : StateK (phiSpin l b) (siteK 1 a (2 - t)) σ) (x y : Z4) :
    Integrable (fun φ : Site → ℝ => φ x * φ y) (σ : Measure (Site → ℝ)) ∧ Tendsto (fun k => gV (nphi l (2 * b)) (cp 1 (0, t) a) (zb k) x y) atTop (𝓝 (c2 σ x y)) := by
  have d0 : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
  have s : Phi4.IsState l (2 * b) 1 (0, t) a σ := (phi_stateK hl fun x y => by simpa using siteK_cp 1 t a x y).1 h
  obtain ⟨_, _, _, L⟩ := Phi4.state_lim s d0
  refine ⟨(L (((Phi4.loc_coord x).mono (u := {x, y}) (by simp)).mul ((Phi4.loc_coord y).mono (by simp)))).1, ?_⟩
  unfold c2
  rw [Phi4.state_two d0 s x y]
  refine ((ENNReal.tendsto_toReal (Phi4.phG_top hl d0 x y)).comp (Phi4.phG_lim hl d0 x y)).congr fun k => ?_
  exact ENNReal.toReal_ofReal (Spin.gV_nonneg (nphi_law hl) (GS.cp_nonneg d0) _ _ _)

/-- The two-point function as a limit, `t ≤ 0`. -/
lemma c2_neg (hl : 0 < l) {t a : ℝ} (t0 : t ≤ 0) {σ : ProbabilityMeasure (Site → ℝ)} (h : StateK (phiSpin l b) (siteK 1 a (2 - t)) σ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ x y : Z4, Integrable (fun φ : Site → ℝ => φ x * φ y) (σ : Measure (Site → ℝ)) ∧
      Tendsto (fun k => gV (nphi l (2 * b)) (cp 1 (0, t) a) (zb (m k)) x y) atTop (𝓝 (c2 σ x y)) := by
  classical
  have g := good_phi hl b
  obtain ⟨m, hm, st⟩ := h
  obtain ⟨M, hM⟩ := g.bdd (1 : ℝ).toNNReal
  have B := le_site 1 a (2 - t) zero_le_one (by linarith)
  refine ⟨m, hm, fun x y => ?_⟩
  have lc : Phi4.Loc {x, y} fun φ : Phi4.Cfg => φ x * φ y := ((Phi4.loc_coord x).mono (by simp)).mul ((Phi4.loc_coord y).mono (by simp))
  obtain ⟨i, L⟩ := Dom.lim_loc g.nice B hM (_root_.FlatTriviality.exh_cube hm) ((_root_.FlatTriviality.lim_iff g.nice g.same).2 st) lc
  refine ⟨i, L.congr' ?_⟩
  filter_upwards [hm.eventually_ge_atTop (nrm x), hm.eventually_ge_atTop (nrm y)] with k h1 h2
  have vx : x ∈ zb (m k) := mem_zb.2 h1
  have vy : y ∈ zb (m k) := mem_zb.2 h2
  rw [Dom.law_ev g.nice.law _ lc.1.measurable]
  have e : siteK 1 a (2 - t) = cp 1 (0, t) a := by ext u v; simpa using siteK_cp 1 t a u v
  rw [e]
  unfold gV
  rw [dite_eq_left ⟨vx, vy⟩]
  unfold Spin.G
  congr 1
  ext φ
  exact congrArg₂ (· * ·) (Phi4.ext_in φ ⟨x, vx⟩) (Phi4.ext_in φ ⟨y, vy⟩)

/-- **The two-point functions for bounded offsets of either sign.** -/
theorem two_main (R : RGFlat l (2 * b) Z) {T : ℝ} (T0 : 0 ≤ T) : ∃ Sig : ℝ, 0 ≤ Sig ∧ ∀ ε : ℝ, 0 < ε → ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ 1 ∧ ∀ a t : ℝ, 0 < a → a ≤ a₁ → |t| ≤ T →
    ∀ σ, StateK (phiSpin l b) (siteK 1 a (2 - t)) σ → TwoPt l (2 * b) Sig ε a σ := by
  have hl := R.l_pos
  have N : Spin.Law (nphi l (2 * b)) := nphi_law hl
  have F := fin_phi hl (2 * b) 1
  obtain ⟨S1, S10, h1⟩ := vol_main R T0
  obtain ⟨β, β0, hβ⟩ := flat_beta R
  have K0 : (0 : ℝ) < 4 * (T + 1) := by positivity
  refine ⟨max S1 β, le_max_of_le_left S10, fun ε e0 => ?_⟩
  obtain ⟨a₁, p1, q1, H⟩ := h1 ε e0
  obtain ⟨c, c0, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 ((Qa_lim R K0).eventually_lt_const e0) : ∃ u ∈ Set.Ioi (0 : ℝ), Set.Ioo 0 u ⊆ _)
  have c0 : 0 < c := c0
  refine ⟨min a₁ (c / 2), by positivity, (min_le_left _ _).trans q1, fun a t a0 ha ht σ h => ?_⟩
  have a1 : a ≤ 1 := ha.trans ((min_le_left _ _).trans q1)
  have G0 : ∀ v, 0 ≤ GJ (nphi l (2 * b)) 1 v := fun v => ENNReal.toReal_nonneg
  have o3 : ∀ x : Z4, 0 ≤ Om a x ^ 3 := fun x => pow_nonneg (Om_pos a x).le 3
  have L0 : ∀ x y, Tendsto (fun k => gV (nphi l (2 * b)) (fl 1) (zb k) x y) atTop (𝓝 (GJ (nphi l (2 * b)) 1 (x - y))) := fun x y => gV_lim N F (V := fun k => zb k) (fun _ => subset_rfl) x y
  rcases le_total 0 t with t0 | t0
  · have tT : t ≤ T := (le_abs_self t).trans ht
    have L := fun x y => (c2_pos hl t0 h x y).2
    have V := (H a a0 (ha.trans (min_le_left _ _))).mono fun k hk => hk t t0 tT
    have g0 : ∀ k x y, 0 ≤ gV (nphi l (2 * b)) (cp 1 (0, t) a) (zb k) x y := fun k x y => (Spin.gV_nonneg N (fl_nonneg (J := 1)) (zb k) x y).trans (gV_t0 hl _ a t0 _ x y)
    refine ⟨fun x y => (c2_pos hl t0 h x y).1, fun x y => ge_of_tendsto' (L x y) fun k => g0 k x y, ⟨GS.MB l (2 * b) 1 (0, t) a, fun x y => le_of_tendsto' (L x y) fun k => ?_⟩, fun x s => ?_, fun M => ?_⟩
    · have d0 : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
      exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans (GS.MB_pos hl d0))).1 (GS.gV_bound hl d0 _ x y)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left S1 β) (Om_pos a x).le)
      refine le_of_tendsto ((tendsto_finsetSum s fun y _ => (L x y).mul_const (Om a y ^ 3)).const_mul (a ^ 2)) ?_
      filter_upwards [V, zb_top.eventually (eventually_ge_atTop s)] with k hk sk
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)) (hk.1 x)
      exact sum_le_sum_of_subset_of_nonneg sk fun y _ _ => mul_nonneg (g0 _ _ _) (o3 y)
    · refine le_of_tendsto ((tendsto_finsetSum (zb M) fun x _ => tendsto_finsetSum (zb M) fun y _ => ((L x y).sub (L0 x y)).abs.const_mul (Om a x ^ 3 * Om a y ^ 3)).const_mul (a ^ 6)) ?_
      filter_upwards [V, eventually_ge_atTop M] with k hk Mk
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk.2
      have p : ∀ x y, 0 ≤ Om a x ^ 3 * Om a y ^ 3 * (gV (nphi l (2 * b)) (cp 1 (0, t) a) (zb k) x y - gV (nphi l (2 * b)) (fl 1) (zb k) x y) := fun x y =>
        mul_nonneg (mul_nonneg (o3 x) (o3 y)) (sub_nonneg.2 (gV_t0 hl _ a t0 _ x y))
      calc _ = ∑ x ∈ zb M, ∑ y ∈ zb M, Om a x ^ 3 * Om a y ^ 3 * (gV (nphi l (2 * b)) (cp 1 (0, t) a) (zb k) x y - gV (nphi l (2 * b)) (fl 1) (zb k) x y) :=
            sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [abs_of_nonneg (sub_nonneg.2 (gV_t0 hl _ a t0 _ x y))]
        _ ≤ ∑ x ∈ zb M, ∑ y ∈ zb k, Om a x ^ 3 * Om a y ^ 3 * (gV (nphi l (2 * b)) (cp 1 (0, t) a) (zb k) x y - gV (nphi l (2 * b)) (fl 1) (zb k) x y) :=
            sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (zb_mono Mk) fun y _ _ => p x y
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (zb_mono Mk) fun x _ _ => sum_nonneg fun y _ => p x y
  · have tT : -(T + 1) ≤ t := by linarith [neg_abs_le t]
    obtain ⟨m, hm, L⟩ := c2_neg hl t0 h
    have N' : Spin.Law (nphi l (2 * b + 4 * (T + 1) * a ^ 2)) := nphi_law hl
    have F' := fin_phi hl (2 * b + 4 * (T + 1) * a ^ 2) 1
    have up : ∀ x y, c2 σ x y ≤ GJ (nphi l (2 * b)) 1 (x - y) := fun x y => le_of_tendsto_of_tendsto' (L x y).2 ((L0 x y).comp hm) fun k => gV_t1 hl _ a t0 _ x y
    have lo : ∀ x y, Sm l (2 * b) (4 * (T + 1)) a (x - y) ≤ c2 σ x y := fun x y =>
      le_of_tendsto_of_tendsto' ((gV_lim N' F' (V := fun k => zb k) (fun _ => subset_rfl) x y).comp hm) (L x y).2 fun k => gV_t2 hl _ a (by linarith) tT _ x y
    have S0 : ∀ v, 0 ≤ Sm l (2 * b) (4 * (T + 1)) a v := fun v => ENNReal.toReal_nonneg
    have nn : ∀ x y, 0 ≤ c2 σ x y := fun x y => (S0 _).trans (lo x y)
    refine ⟨fun x y => (L x y).1, nn, ⟨_, fun x y => (up x y).trans (mono_top (mono4_mass R _) _)⟩, fun x s => ?_, fun M => ?_⟩
    · refine le_trans ?_ ((hβ a a0 a1 x s).trans (mul_le_mul_of_nonneg_right (le_max_right S1 β) (Om_pos a x).le))
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (up x y) (o3 y)) (sq_nonneg a)
    · have hQ : Qa l (2 * b) (4 * (T + 1)) a < ε := hc ⟨a0, by linarith [ha.trans (min_le_right _ _)]⟩
      refine le_trans ?_ hQ.le
      unfold Qa
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have q1 : ∀ G : Z4 → ℝ, qa G a 1 = ∑' q, S4.ph G a q := fun G => tsum_congr fun q => by simp
      have s1 := ph_sum a0 a1 G0 (mono_top (mono4_mass R (2 * b)))
      have s2 := ph_sum a0 a1 S0 (mono_top (mono4_mass R (2 * b + 4 * (T + 1) * a ^ 2)))
      rw [q1, q1, ← s1.tsum_sub s2, ← sum_product']
      refine le_trans (sum_le_sum fun q _ => ?_) ((s1.sub s2).sum_le_tsum (zb M ×ˢ zb M) fun q _ => ?_)
      · unfold S4.ph
        rw [← mul_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (up _ _))]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (lo _ _) _) (mul_nonneg (o3 _) (o3 _))
      · unfold S4.ph
        rw [← mul_sub]
        exact mul_nonneg (mul_nonneg (o3 _) (o3 _)) (sub_nonneg.2 ((lo _ _).trans (up _ _)))

end DSTriviality.Small
