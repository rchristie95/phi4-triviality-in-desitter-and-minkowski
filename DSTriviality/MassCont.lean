module

public import DSTriviality.MassPath
public import DSTriviality.Strict
public import DSTriviality.UnifFacts

/-!
# The critical coupling of `φ⁴` as a function of the single-site law

`Jc_path`: the critical coupling grows at most linearly if the mass is raised.  With the scaling `φ → c φ` it is a continuous function of both parameters of the law (`Jc_cont`).
It tends to zero and to infinity as the mass tends to `-∞` and `+∞` (`Jc_small`, `Jc_large`).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current GS
open PhiFour (wI avg weight site pair schwinger single_at part_pos S2 S4 U4)
open Spin (Law G gV gInf ev)

variable {l : ℝ}

lemma fl_smul {J J' : ℝ≥0} {c : ℝ} (h : (J' : ℝ) = c * J) (x y : Z4) : fl J' x y = c * fl J x y := by
  rw [fl_mul, fl_mul J, h]; ring

/-- The two-point function in infinite volume along the path of `path_le`. -/
lemma SS_path (hl : 0 < l) {m M σ t : ℝ} (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) (t0 : 0 ≤ t) (t1 : 2 / σ * t ≤ 1) (hm : |m| ≤ M) (hm' : |m + t| ≤ M) {J J' : ℝ≥0}
    (hJ : (J' : ℝ) = (1 + 2 / σ * t) * J) (x : Z4) : SS (nphi l m) J x ≤ ENNReal.ofReal (Real.exp (2 / σ * t)) * SS (nphi l (m + t)) J' x := by
  unfold SS gInf
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun V => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gV
  split_ifs with h
  · refine (path_le hl s0 hs (A := fun a b : V => fl J a b) ?_ (fun _ _ => fl_nonneg _ _) t0 t1 hm hm' _ _).trans_eq ?_
    · ext a b; exact fl_symm _ _
    · congr 2
      ext a b
      exact (fl_smul hJ a b).symm
  · simp

/-- **The critical coupling grows at most linearly.** -/
theorem Jc_path (hl : 0 < l) {m M σ t : ℝ} (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) (t0 : 0 ≤ t) (t1 : 2 / σ * t ≤ 1) (hm : |m| ≤ M) (hm' : |m + t| ≤ M) :
    (Jc (nphi l (m + t)) : ℝ) ≤ (1 + 2 / σ * t) * Jc (nphi l m) := by
  by_contra h
  have c0 : 0 ≤ 1 + 2 / σ * t := by positivity
  obtain ⟨J', hJ'⟩ : ∃ J' : ℝ≥0, (J' : ℝ) = (1 + 2 / σ * t) * Jc (nphi l m) := ⟨_, Real.coe_toNNReal _ (mul_nonneg c0 (NNReal.coe_nonneg _))⟩
  have lt : J' < Jc (nphi l (m + t)) := by rw [← NNReal.coe_lt_coe, hJ']; exact not_le.1 h
  have s : ∑' x, SS (nphi l (m + t)) J' x ≠ ∞ := lt_Jc (nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _) lt
  refine absurd (Jc_inf (nphi_law hl) (lieb_phi hl m) (fin_phi hl m) (bdd_phi hl m)) (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (2 / σ * t))) s) ?_)
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => SS_path hl s0 hs t0 t1 hm hm' hJ' x

/-- A constant for `Jc_path`. -/
lemma sig_ex (hl : 0 < l) {M : ℝ} (hM : 0 ≤ M) : ∃ σ : ℝ, 0 < σ ∧ σ * (σ + M) ≤ 2 * l := by
  refine ⟨min 1 (2 * l / (1 + M)), by positivity, ?_⟩
  have h1 := min_le_left 1 (2 * l / (1 + M))
  have h2 := min_le_right 1 (2 * l / (1 + M))
  have h0 : 0 < min 1 (2 * l / (1 + M)) := by positivity
  calc _ ≤ 2 * l / (1 + M) * (1 + M) := mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    _ = 2 * l := by field_simp

/-- **Continuity in the mass.** -/
theorem Jc_cont_mass (hl : 0 < l) : Continuous fun m => (Jc (nphi l m) : ℝ) := by
  have mono : Monotone fun m => (Jc (nphi l m) : ℝ) := fun a b h => by exact_mod_cast Jc_mono hl h
  refine continuous_iff_continuousAt.2 fun m => ?_
  obtain ⟨σ, s0, hs⟩ := sig_ex hl (M := |m| + 1) (by positivity)
  set C := 2 / σ with hC
  have C0 : 0 < C := by positivity
  set K : ℝ := (Jc (nphi l (m + 1)) : ℝ) with hK
  have K0 : 0 ≤ K := NNReal.coe_nonneg _
  -- a Lipschitz bound near `m`
  have lip : ∀ᶠ m' in 𝓝 m, |(Jc (nphi l m') : ℝ) - Jc (nphi l m)| ≤ C * K * |m' - m| := by
    have a1 : ∀ᶠ m' in 𝓝 m, |m' - m| < min 1 (1 / C) := by
      have : Tendsto (fun m' => |m' - m|) (𝓝 m) (𝓝 0) := by
        have : Continuous fun m' : ℝ => |m' - m| := by fun_prop
        simpa using this.tendsto m
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [a1] with m' h
    have h1 := h.trans_le (min_le_left _ _)
    have h2 := (h.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ C0, mul_comm] at h2
    have b1 := abs_lt.1 h1
    have b2 := abs_le.1 (le_refl |m|)
    have m1 : |m| ≤ |m| + 1 := by linarith
    have m2 : |m'| ≤ |m| + 1 := by have := abs_sub_abs_le_abs_sub m' m; linarith
    rcases le_total m m' with g | g
    · have p := Jc_path hl (m := m) (t := m' - m) s0 hs (sub_nonneg.2 g) (by rwa [abs_of_nonneg (sub_nonneg.2 g)] at h2) m1 (by rwa [add_sub_cancel])
      rw [add_sub_cancel] at p
      have q := mono g
      have r := mono (show m ≤ m + 1 by linarith)
      dsimp only at q r
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 g)]
      nlinarith [mul_le_mul_of_nonneg_left r (mul_nonneg C0.le (sub_nonneg.2 g))]
    · have p := Jc_path hl (m := m') (t := m - m') s0 hs (sub_nonneg.2 g) (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 g)] at h2) m2 (by rwa [add_sub_cancel])
      rw [add_sub_cancel] at p
      have q := mono g
      have r := mono (show m' ≤ m + 1 by linarith)
      dsimp only at q r
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 g)]
      nlinarith [mul_le_mul_of_nonneg_left r (mul_nonneg C0.le (sub_nonneg.2 g))]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) lip ?_
  have : Continuous fun m' : ℝ => C * K * |m' - m| := by fun_prop
  simpa using this.tendsto m

/-! ### Scaling -/

lemma G_dil (hl : 0 < l) {c : ℝ} (c0 : 0 < c) (m : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (x y : ι) :
    G (nphi l m) K x y = c ^ 2 * G (nphi (c ^ 4 * l) (c ^ 2 * m)) (c ^ 2 • K) x y := by
  unfold G
  rw [ev_avg hl, ev_avg (by positivity)]
  have w : ∀ ψ : ι → ℝ, weight (fun _ => 4 * l) (fun _ => m) K (c • ψ) = weight (fun _ => 4 * (c ^ 4 * l)) (fun _ => c ^ 2 * m) (c ^ 2 • K) ψ := fun ψ => by
    unfold weight site pair
    congr 2
    · congr 1; exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    · congr 1; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h1 := Measure.integral_comp_smul (volume : Measure (ι → ℝ)) (fun φ => φ x * φ y * weight (fun _ => 4 * l) (fun _ => m) K φ) c
  have h2 := Measure.integral_comp_smul (volume : Measure (ι → ℝ)) (fun φ => weight (fun _ => 4 * l) (fun _ => m) K φ) c
  simp only [w, Pi.smul_apply, smul_eq_mul] at h1 h2
  unfold avg
  set k := |(c ^ Module.finrank ℝ (ι → ℝ))⁻¹|
  have k0 : k ≠ 0 := by positivity
  rw [← mul_div_assoc, ← integral_const_mul, h2,
    show ∫ ψ : ι → ℝ, c ^ 2 * (ψ x * ψ y * weight (fun _ => 4 * (c ^ 4 * l)) (fun _ => c ^ 2 * m) (c ^ 2 • K) ψ) = _ from
      (integral_congr_ae (ae_of_all _ fun ψ => by ring)).trans h1, mul_div_mul_left _ _ k0]

lemma SS_dil (hl : 0 < l) {c : ℝ} (c0 : 0 < c) (m : ℝ) {J J' : ℝ≥0} (hJ : (J' : ℝ) = c ^ 2 * J) (x : Z4) :
    SS (nphi l m) J x = ENNReal.ofReal (c ^ 2) * SS (nphi (c ^ 4 * l) (c ^ 2 * m)) J' x := by
  unfold SS gInf
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun V => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold gV
  split_ifs with h
  · refine (G_dil hl c0 m _ _ _).trans ?_
    congr 2
    ext a b
    exact (fl_smul hJ a b).symm
  · simp

/-- **Scaling of the critical coupling.** -/
theorem Jc_dil (hl : 0 < l) {c : ℝ} (c0 : 0 < c) (m : ℝ) : (Jc (nphi (c ^ 4 * l) (c ^ 2 * m)) : ℝ) = c ^ 2 * Jc (nphi l m) := by
  have key : ∀ {l : ℝ}, 0 < l → ∀ {c : ℝ}, 0 < c → ∀ m : ℝ, c ^ 2 * (Jc (nphi l m) : ℝ) ≤ Jc (nphi (c ^ 4 * l) (c ^ 2 * m)) := fun {l} hl {c} c0 m => by
    by_contra h
    have h := not_le.1 h
    obtain ⟨J, hJ⟩ : ∃ J : ℝ≥0, (J : ℝ) = Jc (nphi (c ^ 4 * l) (c ^ 2 * m)) / c ^ 2 := ⟨_, Real.coe_toNNReal _ (by positivity)⟩
    have lt : J < Jc (nphi l m) := by rw [← NNReal.coe_lt_coe, hJ, div_lt_iff₀ (by positivity)]; linarith
    have s : ∑' x, SS (nphi l m) J x ≠ ∞ := lt_Jc (nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _) lt
    have hl' : 0 < c ^ 4 * l := by positivity
    simp only [SS_dil hl c0 m (J := J) (J' := Jc (nphi (c ^ 4 * l) (c ^ 2 * m))) (by rw [hJ]; field_simp), ENNReal.tsum_mul_left] at s
    rw [Jc_inf (nphi_law hl') (lieb_phi hl' _) (fin_phi hl' _) (bdd_phi hl' _), ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at s
    exact s rfl
  refine le_antisymm ?_ (key hl c0 m)
  have h := key (l := c ^ 4 * l) (by positivity) (inv_pos.2 c0) (c ^ 2 * m)
  rw [show c⁻¹ ^ 4 * (c ^ 4 * l) = l by field_simp, show c⁻¹ ^ 2 * (c ^ 2 * m) = m by field_simp, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  exact h

/-- **The critical coupling is a continuous function of both parameters.** -/
theorem Jc_cont : ContinuousOn (fun p : ℝ × ℝ => (Jc (nphi p.1 p.2) : ℝ)) {p | 0 < p.1} := by
  have e : ∀ p ∈ {p : ℝ × ℝ | 0 < p.1}, (Jc (nphi p.1 p.2) : ℝ) = √p.1 * Jc (nphi 1 (p.2 / √p.1)) := fun p hp => by
    have hp : 0 < p.1 := hp
    have s := Real.sqrt_pos.2 hp
    have := Jc_dil one_pos (Real.sqrt_pos.2 s) (p.2 / √p.1)
    rw [Real.sq_sqrt s.le, show √√p.1 ^ 4 = p.1 by rw [show √√p.1 ^ 4 = (√√p.1 ^ 2) ^ 2 by ring, Real.sq_sqrt s.le, Real.sq_sqrt hp.le], mul_one, mul_div_cancel₀ _ s.ne'] at this
    exact this
  refine ContinuousOn.congr ?_ e
  have sq : ContinuousOn (fun p : ℝ × ℝ => √p.1) {p | 0 < p.1} := by fun_prop
  exact sq.mul ((Jc_cont_mass one_pos).comp_continuousOn (continuousOn_snd.div sq fun p hp => (Real.sqrt_pos.2 hp).ne'))

/-! ### Large and small masses -/

lemma G_one (ρ : Measure ℝ) (J : ℝ≥0) : gV ρ (fl J) {0} 0 0 = G (ι := ({0} : Finset Z4)) ρ 0 ⟨0, mem_singleton_self _⟩ ⟨0, mem_singleton_self _⟩ := by
  unfold gV
  rw [dite_eq_left ⟨mem_singleton_self _, mem_singleton_self _⟩]
  congr 1
  ext a b
  have : (a : Z4) = b := (mem_singleton.1 a.2).trans (mem_singleton.1 b.2).symm
  simp [fl, Spin.nn, this]

/-- The second moment of a single spin: `4 l ⟨s⁴⟩ + m ⟨s²⟩ = 1`, and `⟨s⁴⟩ ≤ 3 ⟨s²⟩²`. -/
lemma one_spin (hl : 0 < l) (m : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι) :
    m * G (nphi l m) (0 : Matrix ι ι ℝ) x x ≤ 1 ∧ 1 ≤ 12 * l * G (nphi l m) (0 : Matrix ι ι ℝ) x x ^ 2 + m * G (nphi l m) (0 : Matrix ι ι ℝ) x x := by
  have h : ∀ _ : ι, 0 < 4 * l := fun _ => by positivity
  have Z := part_pos (b := fun _ : ι => m) h 0
  have s := schwinger h (J := (0 : Matrix ι ι ℝ)) (by simp [Matrix.IsSymm]) (fun _ => m) x (p := fun φ => φ x) (p' := fun _ => 1) (.coord x) (.const _) fun φ => by
    unfold HasLineDerivAt; simp only [single_at, ite_true, mul_one]
    exact (hasDerivAt_id (0 : ℝ)).const_add (φ x)
  have E : ∀ f : (ι → ℝ) → ℝ, wI (fun _ => 4 * l) (fun _ => m) 0 f = avg (fun _ => 4 * l) (fun _ => m) 0 f * ∫ φ, weight (fun _ => 4 * l) (fun _ => m) 0 φ := fun f => by
    unfold avg wI; rw [div_mul_cancel₀ _ Z.ne']
  have one : wI (fun _ : ι => 4 * l) (fun _ => m) 0 (fun _ => 1) = ∫ φ : ι → ℝ, weight (fun _ => 4 * l) (fun _ => m) 0 φ := by unfold wI; simp only [one_mul]
  simp only [Matrix.zero_apply, zero_mul, sum_const_zero, add_zero, one, E] at s
  have g : G (nphi l m) (0 : Matrix ι ι ℝ) x x = avg (fun _ => 4 * l) (fun _ => m) 0 fun φ => φ x * φ x := ev_avg hl _ _
  have g4 : avg (fun _ => 4 * l) (fun _ => m) 0 (fun φ : ι → ℝ => φ x ^ 2 * (φ x * φ x)) = S4 (fun _ => 4 * l) (fun _ => m) 0 x x x x :=
    congrArg _ (funext fun φ => by ring)
  rw [← g, g4] at s
  have s' : 4 * l * S4 (fun _ => 4 * l) (fun _ => m) 0 x x x x + m * G (nphi l m) (0 : Matrix ι ι ℝ) x x = 1 := mul_right_cancel₀ Z.ne' (by linarith)
  have le := PhiFour.lebowitz (b := fun _ : ι => m) h (J := 0) (fun _ _ => le_rfl) x x x x
  unfold PhiFour.U4 at le
  have g2 : S2 (fun _ => 4 * l) (fun _ => m) 0 x x = G (nphi l m) (0 : Matrix ι ι ℝ) x x := g.symm
  rw [g2] at le
  have n4 : 0 ≤ S4 (fun _ => 4 * l) (fun _ => m) 0 x x x x := by
    rw [← g4]
    exact div_nonneg (integral_nonneg fun φ => mul_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (Real.exp_pos _).le) Z.le
  constructor <;> nlinarith

/-- **The critical coupling is at least `m/8`.** -/
theorem Jc_large (hl : 0 < l) (m : ℝ) : m ≤ 8 * Jc (nphi l m) := by
  rcases le_or_gt m 0 with h | h
  · exact h.trans (by positivity)
  have y := one_le_Y (nphi_law hl) (lieb_phi hl m) (fin_phi hl m) (bdd_phi hl m) 0
  have z : zb 0 = ({0} : Finset Z4) := by
    ext v; rw [mem_zb, mem_singleton]
    constructor
    · intro h; ext i; have := (le_nrm v i).trans h; simpa using this
    · rintro rfl; simp [nrm]
  set g := G (ι := ({0} : Finset Z4)) (nphi l m) 0 ⟨0, mem_singleton_self _⟩ ⟨0, mem_singleton_self _⟩ with hg
  have g1 := (one_spin hl m (⟨0, mem_singleton_self _⟩ : ({0} : Finset Z4))).1
  have up : ∑ q ∈ edges 0, gV (nphi l m) (fl (Jc (nphi l m))) (zb 0) 0 q.1 ≤ #(edges 0) • g := sum_le_card_nsmul _ _ _ fun q hq => by
    have : q.1 = 0 := by
      obtain ⟨i, _, hi⟩ := mem_biUnion.1 hq
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
      ext j
      have := Fintype.mem_piFinset.1 hu j
      split_ifs at this <;> simpa using this
    rw [this, z, G_one]
  have c : (#(edges 0) : ℝ) ≤ 8 := by exact_mod_cast (edges_card 0).trans (by norm_num)
  have g0 : 0 ≤ g := Spin.G_nonneg (nphi_law hl) (fun _ _ => le_rfl) _ _
  rw [nsmul_eq_mul] at up
  have J0 : (0 : ℝ) ≤ Jc (nphi l m) := NNReal.coe_nonneg _
  unfold Yf at y
  have : 1 ≤ (Jc (nphi l m) : ℝ) * (8 * g) := y.trans (mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_right c g0)) J0)
  have := mul_le_mul_of_nonneg_left this h.le
  have := mul_le_mul_of_nonneg_left g1 (mul_nonneg J0 (by norm_num : (0 : ℝ) ≤ 8))
  linarith

/-- **The critical coupling tends to zero as the mass tends to `-∞`.** -/
theorem Jc_small : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ}, 0 < l → ∀ m : ℝ, m < 0 → Jc (nphi l m) * -m ≤ C * l := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, -, -, -, F⟩ := facts_phi_unif
  refine ⟨12 * C₁, by positivity, fun {l} hl m hm => ?_⟩
  have f := (F hl m).C1'
  set x : ({0} : Finset Z4) := ⟨0, mem_singleton_self _⟩
  set g := G (ι := ({0} : Finset Z4)) (nphi l m) 0 x x with hg
  have low := (one_spin hl m x).2
  have g0 : 0 ≤ g := Spin.G_nonneg (nphi_law hl) (fun _ _ => le_rfl) _ _
  have gp : 0 < g := by
    rcases g0.lt_or_eq with h | h
    · exact h
    · rw [← hg, ← h] at low; norm_num at low
  have gm : -m ≤ 12 * l * g := by
    refine le_of_mul_le_mul_right ?_ gp
    rw [← hg] at low
    nlinarith
  have gS : g ≤ Phi4.phG0 l m (Jc (nphi l m)) 0 := by
    unfold Phi4.phG0
    rw [phG_SS, ← ENNReal.ofReal_le_iff_le_toReal (fin_phi hl m _ _), hg, ← G_one (nphi l m) (Jc (nphi l m))]
    exact le_iSup (fun V => ENNReal.ofReal (gV (nphi l m) (fl (Jc (nphi l m))) V 0 0)) {0}
  have J0 : (0 : ℝ) ≤ Jc (nphi l m) := NNReal.coe_nonneg _
  have a1 := mul_le_mul_of_nonneg_left gm J0
  have a2 := (mul_le_mul_of_nonneg_left gS J0).trans f
  have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 12 * l)
  linarith

/-- **Every positive coupling is critical for exactly one mass.** -/
theorem mass_ex (hl : 0 < l) {J : ℝ} (hJ : 0 < J) : ∃! m : ℝ, (Jc (nphi l m) : ℝ) = J := by
  obtain ⟨C, C0, hC⟩ := Jc_small
  have h1 : (Jc (nphi l (-(C * l / J))) : ℝ) ≤ J := by
    have p : 0 < C * l / J := by positivity
    have := hC hl (-(C * l / J)) (by linarith)
    rw [neg_neg] at this
    refine le_of_mul_le_mul_right (this.trans_eq ?_) p
    field_simp
  have h2 : J ≤ Jc (nphi l (8 * J)) := by linarith [Jc_large hl (8 * J)]
  obtain ⟨m, hm⟩ := mem_range_of_exists_le_of_exists_ge (Jc_cont_mass hl) ⟨_, h1⟩ ⟨_, h2⟩
  exact ⟨m, hm, fun m' h => (Jc_strict hl).injective (NNReal.coe_injective (h.trans hm.symm))⟩

end DSTriviality.Flat
