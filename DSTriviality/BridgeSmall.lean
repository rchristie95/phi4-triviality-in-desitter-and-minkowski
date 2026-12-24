module

public import DSTriviality.StatementAdSSmall
public import DSTriviality.RowSlab
public import DSTriviality.LowSize
public import DSTriviality.BridgeRight
public import DSTriviality.BridgeMass

/-!
# Anti-de Sitter space at small coupling: the statements of `StatementAdSSmall.lean` hold

* `row_small`: the bound near the boundary, for finite sets below a height;
* `size_bd`: the size of the flat field is between two constants;
* `dom_small`, `near_small`: the bounds for the models with the lowered mass;
* `low_small`: the variances do not go to zero;
* `ads_small`, `small_exist`, `bd_small`: the theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.BF DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb zb_mono nrm chiB nrm_zero le_nrm)
open DSTriviality.Phi4 (Cfg ext ext_in Loc loc_lin)
open GS (nphi nphi_law)

namespace FlatTriviality

/-! ### One model -/

/-- The threshold for the coupling. -/
noncomputable def cq (C q : ℝ) : ℝ := min (1 / (2 ^ 50 * C ^ 4)) ((q - 1) * (2 - q) / 256 * ((q - 1) * (2 - q) / 512000) ^ 2 / (2 ^ 25 * C ^ 4))

/-- The constant of the bound near the boundary. -/
noncomputable def Kq (C q : ℝ) : ℝ := max (1024 * C / ((q - 1) * (2 - q))) (512000 / ((q - 1) * (2 - q)))

section one
variable {l mu C q : ℝ} (hl : 0 < l) (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) (q1 : 1 < q) (q2 : q < 2)

include q1 q2 in
lemma cq_pos (C1 : 1 ≤ C) : 0 < cq C q := by
  have : 0 < (q - 1) * (2 - q) := mul_pos (by linarith) (by linarith)
  exact lt_min (by positivity) (by positivity)

include q1 q2 in
lemma Kq_pos : 0 < Kq C q := by
  have : 0 < (q - 1) * (2 - q) := mul_pos (by linarith) (by linarith)
  exact lt_max_of_lt_right (by positivity)

include hl I in
lemma nn_small {H : ℕ} (small : l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ cq C q) : ∀ j : ℕ, 0 < j → j ≤ H → 1 / 1024 * (j : ℝ) ^ 2 ≤ NN l mu (Jc (nphi l mu)) j := by
  have C1 := (I hl mu).one
  refine NN_low hl (I hl mu) rfl ?_
  have := mul_le_mul_of_nonneg_left (small.trans (min_le_left _ _)) (by positivity : 0 ≤ 2 ^ 50 * C ^ 4)
  rw [mul_one_div_cancel (by positivity)] at this
  linarith

include hl I q1 q2 in
/-- **The bound near the boundary.** -/
lemma row_small {L H : ℕ} (small : l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ cq C q) (hL : Kq C q ≤ L) {V : Finset Z4} (hV : ∀ x ∈ V, 0 < x 3 ∧ x 3 ≤ H) :
    Row l mu (Jc (nphi l mu)) q (Kq C q) ((L : ℝ) ^ 6 / Jc (nphi l mu)) L V := by
  have C1 := (I hl mu).one
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  have Jp : (0 : ℝ) < J := by exact_mod_cast J0
  set g := (q - 1) * (2 - q) with hg
  have g0 : 0 < g := mul_pos (by linarith) (by linarith)
  have K0 : 0 < Kq C q := Kq_pos q1 q2
  have l0 : (0 : ℝ) < L := K0.trans_le hL
  set X := 1 + Real.log (1 + H) with hX
  have X1 : 1 ≤ X := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg H)))
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have s1 := mul_le_mul_of_nonneg_left (small.trans (min_le_left _ _)) (by positivity : 0 ≤ 2 ^ 50 * C ^ 4)
  rw [mul_one_div_cancel (by positivity)] at s1
  have s2 := mul_le_mul_of_nonneg_left (small.trans (min_le_right _ _)) (by positivity : 0 ≤ 2 ^ 25 * C ^ 4)
  rw [mul_div_cancel₀ _ (by positivity)] at s2
  have Y0 : 0 ≤ C ^ 4 * (l / (J : ℝ) ^ 2 * X ^ 2) := by positivity
  have P := ph_bound hl (I hl mu) hJ (L := H) (by linarith)
  have R := row_slab hl (I hl mu) J0 q1 q2 (θ := g / 512000) rfl (L := L) (H := H) (by
    have := (le_max_right _ _).trans hL
    rw [div_le_iff₀ g0] at this
    linarith) (V := V) (fun x hx => ⟨(hV x hx).1, (hV x hx).2⟩) fun r r0 rH => ⟨(P r r0 rH).1, (P r r0 rH).2.trans (add_le_add_right (le_trans ?_ s2) 1)⟩
  · intro y
    have h := R y y.2
    rw [← Finset.sum_coe_sort V] at h
    have e : ∑ v : V, gg l mu J V y v * Fc q (fun i => ((v : Z4) i : ℝ) / L) = J * ∑ x : V, Fc q (fun i => (x : Z4) i / L) * Spin.G (nphi l mu) (res (fl (J : ℝ).toNNReal) V) x y := by
      rw [Finset.mul_sum, Real.toNNReal_coe]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [gg_symm]; unfold gg
      rw [gV_in v.2 y.2]; ring
    rw [e] at h
    have p0 := (pc_pos (q := q) (y := fun i => ((y : Z4) i : ℝ) / L) (div_pos (by exact_mod_cast (hV y y.2).1) l0)).le
    have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ (512000 / g)) (sq_nonneg (L : ℝ))) p0)
    change _ ≤ Kq C q * (L : ℝ) ^ 2 * _ at h'
    rw [mul_comm, ← le_div_iff₀ Jp] at h'
    refine h'.trans (le_of_eq ?_)
    field_simp
  · have : 1 + Real.log (1 + r) ≤ X := by
      have : Real.log (1 + r) ≤ Real.log (1 + H) := Real.log_le_log (by positivity) (by linarith [show (r : ℝ) ≤ H by exact_mod_cast rH])
      linarith
    have k : 1 + Real.log (1 + r) ≤ X ^ 2 := this.trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left k (by positivity)).trans (le_of_eq (by ring))

end one

lemma crit_eq {l b J : ℝ} (hl : 0 < l) (h : Critical (phiSpin l b) J) : J = Jc (nphi l (2 * b)) ∧ J.toNNReal = Jc (nphi l (2 * b)) := by
  have := (crit_phi_eq hl b J).1 h
  exact ⟨this, by rw [this, Real.toNNReal_coe]⟩

/-- **The size of the flat field is between two constants.** -/
lemma size_bd {l b J C : ℝ} (hl : 0 < l) (hJ : Critical (phiSpin l b) J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State (phiSpin l b) J μ) (I : IR l (2 * b) (Jc (nphi l (2 * b))) C) {L : ℕ} (hL : 2 ≤ L)
    (low : ∀ j : ℕ, 0 < j → j ≤ L → 1 / 1024 * (j : ℝ) ^ 2 ≤ NN l (2 * b) (Jc (nphi l (2 * b))) j) : 1 / 9216 ≤ sizeS J μ L ∧ sizeS J μ L ≤ C := by
  classical
  obtain ⟨e1, e2⟩ := crit_eq hl hJ
  have J0 := hJ.1.1
  have l0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have S := SS_eq hl hJ.1 hμ (by omega : 0 < L)
  rw [e2] at S
  set Q := Jc (nphi l (2 * b)) with hQ
  have key : sizeS J μ L * (L : ℝ) ^ 2 = ∑ v ∈ (cube L).filter fun v => ∑ i, (v i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2, g0 l (2 * b) Q v := by
    unfold g0
    rw [← Finset.mul_sum]
    unfold SS' at S
    rw [div_eq_iff J0.ne'] at S
    rw [← e1]
    have : (L : ℝ) ^ 4 * (sizeS J μ L * (L : ℝ) ^ 2) = (L : ℝ) ^ 4 * (J * ∑ v ∈ (cube L).filter fun v => ∑ i, (v i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2, GJ (nphi l (2 * b)) Q v) := by linarith
    exact mul_left_cancel₀ (by positivity) this
  constructor
  · have h := low (L / 2) (by omega) (by omega)
    have a : NN l (2 * b) Q (L / 2) ≤ sizeS J μ L * (L : ℝ) ^ 2 := by
      rw [key]
      unfold NN
      refine (Finset.sum_le_sum fun v _ => (show gg l (2 * b) Q (bl (L / 2)) 0 v ≤ g0 l (2 * b) Q v from ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => g0_nn hl v)
      · have := gg_le (mu := 2 * b) (J := Q) hl (bl (L / 2)) 0 v
        rwa [zero_sub, g0_neg hl] at this
      · have n := mem_bl.1 hv
        refine Finset.mem_filter.2 ⟨mem_zb.2 (by omega), (sq_nrm v).trans ?_⟩
        have : (2 * nrm v : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * nrm v ≤ L)
        have := pow_le_pow_left₀ (by positivity) this 2
        linarith
    have c : (L : ℝ) ≤ 3 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 3 * (L / 2))
    have c' := pow_le_pow_left₀ l0.le c 2
    have : 1 / 9216 * (L : ℝ) ^ 2 ≤ sizeS J μ L * (L : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  · have h := I.sum L (by omega)
    have : sizeS J μ L * (L : ℝ) ^ 2 ≤ C * (L : ℝ) ^ 2 := by
      rw [key]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => g0_nn hl v).trans h
    exact le_of_mul_le_mul_right this (by positivity)

/-- `√J L φ` in the notation of the proofs. -/
lemma chiS_one {J : ℝ} (J0 : 0 < J) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : chiS J 1 L f φ = TT ((L : ℝ) ^ 6 / J) L f φ := by
  unfold chiS TT
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; simp
  have l0 : (0 : ℝ) < L := by exact_mod_cast h
  have e : ∑' x : Site, f (fun i => x i / L) * (√J * L * φ x) = √J * L * ∑' x : Site, f (fun i => x i / L) * φ x := by
    rw [← tsum_mul_left]; exact tsum_congr fun x => by ring
  have r : √((L : ℝ) ^ 6 / J) = (L : ℝ) ^ 3 / √J := by
    rw [Real.sqrt_div (by positivity), show (L : ℝ) ^ 6 = ((L : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have j : 0 < √J := Real.sqrt_pos.2 J0
  rw [e, r, Real.sqrt_one, div_one]
  field_simp

/-- The support of a test function in lattice units. -/
lemma box_supp {f : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport f) (ft : tsupport f ⊆ {y | 0 < y 3}) : ∃ r : ℝ, 0 < r ∧ ∀ L : ℕ, 0 < L → ∀ x : Z4, f (fun i => x i / L) ≠ 0 → (∀ i, |(x i : ℝ)| ≤ r * L) ∧ (L : ℝ) ≤ r * x 3 := by
  obtain ⟨R, hR⟩ := supp_cube hs
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ tsupport f, m ≤ y 3 := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => by rw [h] at hy; exact absurd hy (Set.notMem_empty y)⟩
    · obtain ⟨y₀, h0, h1⟩ := hs.isCompact.exists_isMinOn h (continuous_apply (3 : Fin 4)).continuousOn
      exact ⟨y₀ 3, ft h0, fun y hy => h1 hy⟩
  refine ⟨R + 1 / m, by positivity, fun L L0 x hx => ?_⟩
  have l0 : (0 : ℝ) < L := by exact_mod_cast L0
  constructor
  · intro i
    have := hR _ hx i
    rw [abs_div, abs_of_pos l0, div_le_iff₀ l0] at this
    refine this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) l0.le)
  · have h := hm _ (subset_tsupport f hx)
    rw [le_div_iff₀ l0] at h
    have x0 : (0 : ℝ) < x 3 := lt_of_lt_of_le (by positivity) h
    have a : (L : ℝ) ≤ 1 / m * x 3 := by rw [one_div_mul_eq_div, le_div_iff₀ m0]; linarith
    refine a.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg R)) x0.le)

/-! ### The sequence -/

section seq
variable {C q c₀ : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) (hq : 3 / 2 < q) (q2 : q < 2) (hc₀ : c₀ ≤ cq C q)
  {l b J t : ℕ → ℝ} {L H : ℕ → ℕ} {V : ℕ → Finset Site} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqSmall c₀ l b J t L H V μ σ)

include s

/-- The measures are the finite-volume laws. -/
lemma small_law (n : ℕ) : σ n = law (nphi_law (mu := 2 * b n) (s.quartic n)) (phiK (J n) (-2 - t n)) (V n) := by
  have b1 := (σ n).2
  have b2 := (law (nphi_law (mu := 2 * b n) (s.quartic n)) (phiK (J n) (-2 - t n)) (V n)).2
  refine Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_)
  change ∫ φ, F φ ∂(σ n : Measure Cfg) = ∫ φ, F φ ∂(law _ _ _ : Measure Cfg)
  rw [s.gibbs n F, law_ev _ (V n) F.continuous.measurable, gibbsK_ev, (good_phi (s.quartic n) (b n)).same.1]

lemma small_lim (n : ℕ) : IsLim (nice_phi (s.quartic n) (2 * b n + -(J n * t n))).law (ks (J n) (t n)) (· ∈ V n) (σ n) := by
  refine ⟨fun _ => V n, ⟨fun _ _ h => h, fun _ h => Eventually.of_forall fun _ => h⟩, ?_⟩
  have e : σ n = law (nice_phi (s.quartic n) (2 * b n + -(J n * t n))).law (ks (J n) (t n)) (V n) := by rw [small_law s, law_shift (s.quartic n)]
  rw [e]; exact tendsto_const_nhds

lemma small_ks (n : ℕ) : Below (J n).toNNReal (ks (J n) (t n)) (· ∈ V n) := by
  have h := ks_below (s.crit n).1.1 (s.offset n)
  have m : ∀ x ∈ V n, HS x := fun x hx => (s.slab n x hx).1
  exact ⟨fun x y hx hy => h.off x y (m x hx) (m y hy), fun x y hx hy => h.le x y (m x hx) (m y hy), fun x y hx hy => h.symm x y (m x hx) (m y hy)⟩

lemma small_ev : ∀ᶠ n in atTop, 2 ≤ L n ∧ L n ≤ H n ∧ l n / J n ^ 2 * (1 + Real.log (1 + H n)) ^ 2 ≤ c₀ := by
  filter_upwards [s.scale.eventually_ge_atTop 2, s.grow 1 one_pos, s.small] with n h2 g sm
  refine ⟨h2, ?_, sm⟩
  have := (s.slab n (Pi.single 3 (L n : ℤ)) (g _ (fun i => ?_) ?_)).2
  · simpa using this
  · by_cases h : i = 3
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp

include I hc₀

lemma size_ev : ∀ᶠ n in atTop, 1 / 9216 ≤ sizeS (J n) (μ n) (L n) ∧ sizeS (J n) (μ n) (L n) ≤ C := by
  filter_upwards [small_ev s] with n ⟨h2, h3, sm⟩
  obtain ⟨e1, e2⟩ := crit_eq (s.quartic n) (s.crit n)
  refine size_bd (s.quartic n) (s.crit n) (s.flat n) (I (s.quartic n) _) h2 fun j j0 jL => nn_small (s.quartic n) I (H := H n) (q := q) ?_ j j0 (jL.trans h3)
  rw [← e1]; exact sm.trans hc₀

/-- The flat models, with the field not divided by its size. -/
lemma flat_small : FlatIn μ (fun n => (L n : ℝ) ^ 6 / J n) L := by
  have C1 := (I one_pos 0).one
  have c0 := cSl_pos
  have N := fun n => nice_phi (s.quartic n) (2 * b n)
  refine flat_scale (S := fun n => Sig (μ n) (L n)) (flatIn_of N (fun n => Dom.bdd_phi (s.quartic n) _ _) (fun n => flat_lim (s.quartic n) (s.crit n).1 (s.flat n)) s.scale
    (flat_phi_seqL s.quartic (fun n => (s.crit n).1) s.scale s.flat)) (c := 81 * 36 * cSl * C) (by positivity) ?_
  filter_upwards [s.scale.eventually_ge_atTop 8, size_ev I hc₀ s] with n hn sz
  obtain ⟨a, b⟩ := sig_SS (s.quartic n) (s.crit n).1 (s.flat n) hn
  refine ⟨a, b.trans ?_⟩
  have J0 := (s.crit n).1.1
  unfold SS'
  have : sizeS (J n) (μ n) (L n) * (L n : ℝ) ^ 6 / J n ≤ C * ((L n : ℝ) ^ 6 / J n) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right sz.2 (by positivity)
  calc _ ≤ 81 * 36 * cSl * (C * ((L n : ℝ) ^ 6 / J n)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

variable {θ : ℝ} (θ1 : θ < 1) (hθ : ∀ᶠ n in atTop, t n * Kq C q ≤ θ)
include hq q2 θ1 hθ

lemma ev_small : ∀ᶠ n in atTop, 0 < L n ∧ 0 < (L n : ℝ) ^ 6 / J n ∧ t n * (Kq C q * ((L n : ℝ) ^ 6 / J n * J n / (L n : ℝ) ^ 6)) ≤ max θ 0 ∧ Row (l n) (2 * b n) (J n) q (Kq C q) ((L n : ℝ) ^ 6 / J n) (L n) (V n) := by
  have LR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp s.scale
  filter_upwards [small_ev s, hθ, LR.eventually_ge_atTop (Kq C q)] with n ⟨h2, h3, sm⟩ ht hK
  have l0 : (0 : ℝ) < L n := by exact_mod_cast (by omega : 0 < L n)
  have J0 := (s.crit n).1.1
  refine ⟨by omega, by positivity, ?_, ?_⟩
  · have : (L n : ℝ) ^ 6 / J n * J n / (L n : ℝ) ^ 6 = 1 := by field_simp
    rw [this, mul_one]; exact ht.trans (le_max_left _ _)
  · obtain ⟨e1, e2⟩ := crit_eq (s.quartic n) (s.crit n)
    rw [e1]
    exact row_small (s.quartic n) I (by linarith) q2 (H := H n) (by rw [← e1]; exact sm.trans hc₀) hK (s.slab n)

/-- **The bounds for the models with the lowered mass.** -/
theorem dom_small {f : (Fin 4 → ℝ) → ℝ} (ft : tsupport f ⊆ {y | 0 < y 3}) : DomIn f σ (fun n => (L n : ℝ) ^ 6 / J n) L := by
  intro g gc gs g0 gf
  have ev := ev_small I hq q2 hc₀ s θ1 hθ
  have K0 : 0 ≤ Kq C q := (Kq_pos (by linarith) q2).le
  have gt : tsupport g ⊆ {y | 0 < y 3} := (closure_mono fun y hy => gf y hy).trans ft
  obtain ⟨c, c0, hc⟩ := le_Fc q gc gs gt
  obtain ⟨M, M0, hM⟩ := hs_sum hq
  obtain ⟨r, r0, hr⟩ := box_supp gs gt
  have m0 : (0 : ℝ) ≤ max θ 0 := le_max_right _ _
  have m1 : max θ 0 < 1 := max_lt θ1 one_pos
  have N := fun n => nice_phi (s.quartic n) (2 * b n)
  have FI := flat_small I hc₀ s
  constructor
  · refine ⟨c ^ 2 / (1 - max θ 0) * (Kq C q * M), ?_⟩
    filter_upwards [ev, s.grow r r0] with n ⟨L0, S0, hT, R⟩ gr
    rw [TT_V (V := V n) fun x hx => gr x (hr _ L0 x hx).1 (hr _ L0 x hx).2, small_law s]
    exact fix_var (s.quartic n) (s.crit n).1.1 (s.offset n) (fun x hx => (s.slab n x hx).1) L0 S0 m0 m1 hT g0 c0 hc R K0 (hM _ L0) _
  · -- Newman's inequality
    have lo : ∀ᶠ n in atTop, 0 ≤ 3 * (∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) g φ ^ 2 ∂(σ n : Measure Cfg)) ^ 2 - ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) g φ ^ 4 ∂(σ n : Measure Cfg) := by
      filter_upwards [ev, s.grow r r0] with n ⟨L0, S0, _, _⟩ gr
      rw [TT_V (V := V n) fun x hx => gr x (hr _ L0 x hx).1 (hr _ L0 x hx).2]
      have N' := nice_phi (s.quartic n) (2 * b n + -(J n * t n))
      have B' := Dom.bdd_phi (s.quartic n) (2 * b n + -(J n * t n)) (J n).toNNReal
      obtain ⟨μ', φ, hφ, h⟩ := exists_lim N' (below_fl (J n).toNNReal) B' (V := cube) fun _ _ _ => trivial
      obtain ⟨-, -, a, d⟩ := cmp N' (small_ks s n) B' (small_lim s n) ⟨_, exh_cube hφ.tendsto_atTop, h⟩ (s := V n) (fun x hx => hx)
        (w := fun x => 1 / √((L n : ℝ) ^ 6 / J n) * g fun i => x i / L n) fun x => mul_nonneg (by positivity) (g0 _)
      unfold lin
      linarith
    refine tendsto_order.2 ⟨fun a ha => lo.mono fun n hn => ha.trans_le hn, fun δ δ0 => ?_⟩
    set K := Kq C q
    set A := (c / (1 - max θ 0)) ^ 4 with hA
    have A0 : 0 ≤ A := pow_nonneg (div_nonneg c0 (by linarith)) 4
    set ε := δ / (4 * (A * 8 * K * K * M + 1)) with hε
    have den : 0 < A * 8 * K * K * M + 1 := by positivity
    have ε0 : 0 < ε := by positivity
    obtain ⟨Q, Qc, Qs, hQ⟩ := hs_tail hq ε0
    have hc3 : IsClosed {y : Fin 4 → ℝ | y 3 ≤ 0} := isClosed_le (continuous_apply _) continuous_const
    -- a compact neighbourhood inside the half-space
    obtain ⟨P, Pc, QP, PH⟩ := exists_compact_between Qc hc3.isOpen_compl fun y hy (k : y 3 ≤ 0) => absurd (show 0 < y 3 from Qs hy) (not_lt.2 k)
    obtain ⟨χ, χQ, χ0, -, χ1⟩ := exists_continuous_one_zero_of_isCompact Qc isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 QP)
    have ts : tsupport (fun y => χ y * Fc q y) ⊆ P := closure_minimal (fun y hy => by
      by_contra k
      exact hy (by simp only; rw [χ0 fun h => k (interior_subset h)]; simp)) Pc.isClosed
    have tp : ∀ y ∈ tsupport (fun y => χ y * Fc q y), 0 < y 3 := fun y hy => not_le.1 (PH (ts hy))
    have hcon : Continuous fun y => χ y * Fc q y := continuous_of_tsupport fun y hy => χ.continuous.continuousAt.mul (Fc_cont (tp y hy))
    have hcs : HasCompactSupport fun y => χ y * Fc q y := Pc.of_isClosed_subset (isClosed_tsupport _) ts
    have h0 : ∀ y, 0 ≤ χ y * Fc q y := fun y => by
      by_cases k : y ∈ tsupport fun y => χ y * Fc q y
      · exact mul_nonneg (χ1 y).1 (Fc_pos (tp y k)).le
      · exact (image_eq_zero_of_notMem_tsupport k).ge
    obtain ⟨r', r0', hr'⟩ := box_supp hcs tp
    have small := (FI _ hcon hcs h0).2.const_mul A
    rw [mul_zero] at small
    filter_upwards [ev, small.eventually_lt_const (half_pos δ0), s.grow r r0, s.grow r' r0'] with n ⟨L0, S0, hT, R⟩ sm gr gr'
    have key : 3 * (∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) g φ ^ 2 ∂(σ n : Measure Cfg)) ^ 2 - ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) g φ ^ 4 ∂(σ n : Measure Cfg)
        ≤ A * (3 * (∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) (fun y => χ y * Fc q y) φ ^ 2 ∂(μ n : Measure Cfg)) ^ 2
          - ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) (fun y => χ y * Fc q y) φ ^ 4 ∂(μ n : Measure Cfg) + 8 * (K * ε * (K * M))) := by
      rw [TT_V (V := V n) fun x hx => gr x (hr _ L0 x hx).1 (hr _ L0 x hx).2, TT_V (V := V n) fun x hx => gr' x (hr' _ L0 x hx).1 (hr' _ L0 x hx).2, small_law s]
      refine (fix_cum (s.quartic n) (s.crit n).1.1 (s.offset n) (fun x hx => (s.slab n x hx).1) L0 S0 m0 m1 hT g0 c0 hc R K0 (hM _ L0) M0 (hQ _ L0) (fun y => (χ1 y).1) (fun y => (χ1 y).2) (fun y hy => χQ hy) _).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) A0
      exact flat_cum_le (N n) (Dom.bdd_phi (s.quartic n) _ _) (flat_lim (s.quartic n) (s.crit n).1 (s.flat n)) _ fun x => mul_nonneg (by positivity) (h0 _)
    refine key.trans_lt ?_
    have e2 : A * (8 * (K * ε * (K * M))) ≤ δ / 4 := by
      have : A * (8 * (K * ε * (K * M))) = (A * 8 * K * K * M) / (A * 8 * K * K * M + 1) * (δ / 4) := by rw [hε]; field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one den).2 (by linarith))
    rw [mul_add]
    linarith

/-- The statement for one test function. -/
theorem near_small {F : (Fin 4 → ℝ) → ℝ} (Fc : Continuous F) (Fs : HasCompactSupport F) (Ft : tsupport F ⊆ {y | 0 < y 3}) :
    (∃ B, ∀ᶠ n in atTop, ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg) ≤ B) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TT ((L n : ℝ) ^ 6 / J n) (L n) F φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  classical
  have N := fun n => nice_phi (s.quartic n) (2 * b n + -(J n * t n))
  have B := fun n => Dom.bdd_phi (s.quartic n) (2 * b n + -(J n * t n)) (J n).toNNReal
  have fm : ∀ n, ∃ μ', IsLim (N n).law (fl (J n).toNNReal) (fun _ => True) μ' := fun n => by
    obtain ⟨μ', φ, hφ, h⟩ := exists_lim (N n) (below_fl (J n).toNNReal) (B n) (V := cube) fun _ _ _ => trivial
    exact ⟨μ', _, exh_cube hφ.tendsto_atTop, h⟩
  choose μ' hμ' using fm
  obtain ⟨r, r0, hr⟩ := box_supp Fs Ft
  -- the scales for which the region contains the support
  set L' : ℕ → ℕ := fun n => if ∀ x : Site, F (fun i => x i / L n) ≠ 0 → x ∈ V n then L n else 0 with hL'
  have ee : ∀ᶠ n in atTop, L' n = L n := by
    filter_upwards [s.scale.eventually_gt_atTop 0, s.grow r r0] with n L0 gr
    exact ite_eq_left fun x hx => gr x (hr _ L0 x hx).1 (hr _ L0 x hx).2
  have D : DomIn F σ (fun n => (L n : ℝ) ^ 6 / J n) L' := fun g gc gs g0 gf => by
    obtain ⟨⟨K, a⟩, b⟩ := dom_small I hq q2 hc₀ s θ1 hθ Ft g gc gs g0 gf
    refine ⟨⟨K, ?_⟩, b.congr' ?_⟩
    · filter_upwards [a, ee] with n h e; rw [e]; exact h
    · filter_upwards [ee] with n e; rw [e]
  obtain ⟨⟨K, a⟩, h⟩ := gauss_dom N (small_ks s) B (small_lim s) hμ' (s.scale.congr' (ee.mono fun _ e => e.symm)) D Fc Fs fun n hn x hx => by
    simp only [hL'] at hn hx
    by_cases k : ∀ x : Site, F (fun i => x i / L n) ≠ 0 → x ∈ V n
    · rw [ite_eq_left k] at hx; exact k x hx
    · rw [ite_eq_right k] at hn; exact absurd hn (lt_irrefl 0)
  refine ⟨⟨K, ?_⟩, fun u => (h u).congr' ?_⟩
  · filter_upwards [a, ee] with n h e; rwa [e] at h
  · filter_upwards [ee] with n e; rw [e]

omit hθ θ1 hq q2 in
/-- **The variances do not go to zero.** -/
theorem low_small {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) (fn : ∃ y, f y ≠ 0) : ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, v ≤ ∫ φ, TT ((L n : ℝ) ^ 6 / J n) (L n) f φ ^ 2 ∂(σ n : Measure Cfg) := by
  classical
  obtain ⟨p, hp⟩ := fn
  have fp : 0 < f p := lt_of_le_of_ne (f0 p) (Ne.symm hp)
  set a := f p / 2 with ha
  have a0 : 0 < a := half_pos fp
  obtain ⟨ε', ε0', hε'⟩ := Metric.continuousAt_iff.1 hf.1.continuousAt a a0
  set ε := min ε' 1 with hε
  have ε0 : 0 < ε := lt_min ε0' one_pos
  have near : ∀ y : Fin 4 → ℝ, (∀ i, |y i - p i| < ε) → a ≤ f y := fun y hy => by
    have := hε' ((dist_pi_lt_iff ε0').2 fun i => by rw [Real.dist_eq]; exact (hy i).trans_le (min_le_left _ _))
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith
  obtain ⟨R, R0, hR⟩ := box_supp hf.2.1 hf.2.2
  have LR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp s.scale
  refine ⟨a ^ 2 * (ε / 8) ^ 6 / 1024, by positivity, ?_⟩
  filter_upwards [small_ev s, s.grow R R0, LR.eventually_ge_atTop (8 / ε)] with n ⟨h2, h3, sm⟩ gr big
  have L0 : 0 < L n := by omega
  have l0 : (0 : ℝ) < L n := by exact_mod_cast L0
  have J0 := (s.crit n).1.1
  obtain ⟨e1, e2⟩ := crit_eq (s.quartic n) (s.crit n)
  have big' : 8 ≤ ε * L n := by have := (div_le_iff₀ ε0).1 big; simp only [Function.comp_apply] at this; linarith
  -- the cube where `f` is at least `a`
  set r := ⌊ε * L n / 4⌋₊ with hr
  have r1 : (r : ℝ) ≤ ε * L n / 4 := Nat.floor_le (by positivity)
  have r2 : ε * L n / 8 ≤ r := by have := Nat.lt_floor_add_one (ε * L n / 4); rw [← hr] at this; linarith
  have r0 : 0 < r := by have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) r2
                        exact_mod_cast this
  have rL : r ≤ L n := by
    have : (r : ℝ) ≤ L n := by have := mul_le_mul_of_nonneg_right (min_le_right ε' 1) l0.le; linarith
    exact_mod_cast this
  set x₀ : Z4 := fun i => ⌊(L n : ℝ) * p i⌋ with hx₀
  have fa : ∀ x : Z4, nrm (x - x₀) < 2 * r → a ≤ f fun i => x i / L n := fun x hx => near _ fun i => by
    have h1 : |((x - x₀) i : ℝ)| ≤ 2 * r := by
      have : (((x - x₀) i).natAbs : ℝ) ≤ 2 * r := by exact_mod_cast (le_nrm (x - x₀) i).trans hx.le
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have h3 : |(x₀ i : ℝ) - L n * p i| ≤ 1 := by
      rw [abs_le]; have := Int.floor_le ((L n : ℝ) * p i); have := Int.lt_floor_add_one ((L n : ℝ) * p i); simp only [hx₀]; constructor <;> linarith
    have e : (x i : ℝ) / L n - p i = (((x - x₀) i : ℝ) + ((x₀ i : ℝ) - L n * p i)) / L n := by rw [Pi.sub_apply]; push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos l0, div_lt_iff₀ l0]
    have := abs_add_le ((x - x₀) i : ℝ) ((x₀ i : ℝ) - L n * p i)
    linarith
  have inV : ∀ x : Z4, nrm (x - x₀) < 2 * r → x ∈ V n := fun x hx => by
    have := hR _ L0 x (a0.trans_le (fa x hx)).ne'
    exact gr x this.1 this.2
  set S := (L n : ℝ) ^ 6 / J n with hS
  have S0 : 0 < S := by positivity
  set w : Z4 → ℝ := fun x => 1 / √S * f fun i => x i / L n with hw
  have w0 : ∀ x, 0 ≤ w x := fun x => mul_nonneg (by positivity) (f0 _)
  have wa : ∀ x : Z4, nrm (x - x₀) < 2 * r → 1 / √S * a ≤ w x := fun x hx => mul_le_mul_of_nonneg_left (fa x hx) (by positivity)
  rw [TT_V (V := V n) fun x hx => gr x (hR _ L0 x hx).1 (hR _ L0 x hx).2, small_law s, var_qd]
  set Q := Jc (nphi (l n) (2 * b n)) with hQ
  have cmpG : ∀ x y : V n, gg (l n) (2 * b n) Q (V n) x y / J n ≤ Spin.G (nphi (l n) (2 * b n)) (res (phiK (J n) (-2 - t n)) (V n)) x y := fun x y => by
    have : gg (l n) (2 * b n) Q (V n) x y / J n = Spin.G (nphi (l n) (2 * b n)) (res (fl (J n).toNNReal) (V n)) x y := by
      unfold gg; rw [gV_in x.2 y.2, ← e1, e2]; field_simp
    rw [this, res_below J0]
    refine Spin.griffiths2 (nphi_law (s.quartic n)) (fun _ _ => fl_nonneg _ _) (fun u v => ?_) x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    refine le_add_of_nonneg_right ?_
    split_ifs
    · have := s.offset n; positivity
    · exact le_rfl
  have g0' : ∀ x y, 0 ≤ gg (l n) (2 * b n) Q (V n) x y := gg_nn (s.quartic n) (V n)
  have step1 : ∑ x ∈ V n, ∑ y ∈ V n, w x * w y * (gg (l n) (2 * b n) Q (V n) x y / J n) ≤ qd (Spin.G (nphi (l n) (2 * b n)) (res (phiK (J n) (-2 - t n)) (V n))) (fun x : V n => w x) fun x : V n => w x := by
    unfold qd
    rw [← Finset.sum_coe_sort (V n)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_coe_sort (V n)]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (cmpG x y) (mul_nonneg (w0 _) (w0 _))
  refine le_trans ?_ step1
  have low := nn_small (s.quartic n) I (mu := 2 * b n) (H := H n) (q := q) (by rw [← e1]; exact sm.trans hc₀) r r0 (rL.trans h3)
  have inner : ∀ x ∈ cu x₀ r, (1 / √S * a) ^ 2 / J n * (1 / 1024 * (r : ℝ) ^ 2) ≤ ∑ y ∈ V n, w x * w y * (gg (l n) (2 * b n) Q (V n) x y / J n) := fun x hx => by
    have nx := mem_cu.1 hx
    have ny : ∀ y ∈ cu x r, nrm (y - x₀) < 2 * r := fun y hy => by
      have h1 := mem_cu.1 hy
      have h2 := Current.nrm_sub_le (y - x) (x₀ - x)
      rw [sub_sub_sub_cancel_right, show nrm (x₀ - x) = nrm (x - x₀) by unfold nrm; exact Finset.sup_congr rfl fun i _ => by rw [Pi.sub_apply, Pi.sub_apply]; omega] at h2
      omega
    have sub : cu x r ⊆ V n := fun y hy => inV y (ny y hy)
    have wx := wa x (by omega)
    have wp : 0 ≤ 1 / √S * a := by positivity
    calc _ ≤ (1 / √S * a) ^ 2 / J n * NN (l n) (2 * b n) Q r := mul_le_mul_of_nonneg_left low (by positivity)
      _ = ∑ y ∈ cu x r, (1 / √S * a) * (1 / √S * a) * (gg (l n) (2 * b n) Q (cu x r) x y / J n) := by
          unfold NN
          rw [Finset.mul_sum, show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, Finset.sum_map]
          refine Finset.sum_congr rfl fun v _ => ?_
          change _ = _ * (gg (l n) (2 * b n) Q (cu x r) x (v + x) / J n)
          rw [gg_cu (s.quartic n)]; ring
      _ ≤ ∑ y ∈ cu x r, w x * w y * (gg (l n) (2 * b n) Q (V n) x y / J n) := Finset.sum_le_sum fun y hy =>
          mul_le_mul (mul_le_mul wx (wa y (ny y hy)) wp (w0 _)) (div_le_div_of_nonneg_right (gg_mono (s.quartic n) sub x y) J0.le) (div_nonneg (gg_nn (s.quartic n) _ _ _) J0.le) (mul_nonneg (w0 _) (w0 _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun y _ _ => mul_nonneg (mul_nonneg (w0 _) (w0 _)) (div_nonneg (g0' _ _) J0.le)
  have card : (r : ℝ) ^ 4 ≤ ((cu x₀ r).card : ℝ) := by
    have e : (cu x₀ r).card = (bl r).card := Finset.card_map _
    have e' : bl r = zb (r - 1) := by ext v; rw [mem_bl, mem_zb]; omega
    rw [e, e', Current.zb_card]
    exact_mod_cast Nat.pow_le_pow_left (by omega) 4
  have outer : ((cu x₀ r).card : ℝ) * ((1 / √S * a) ^ 2 / J n * (1 / 1024 * (r : ℝ) ^ 2)) ≤ ∑ x ∈ V n, ∑ y ∈ V n, w x * w y * (gg (l n) (2 * b n) Q (V n) x y / J n) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ inner).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => inV x (by have := mem_cu.1 hx; omega)) fun x _ _ => ?_)
    exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (w0 _) (w0 _)) (div_nonneg (g0' _ _) J0.le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right card (by positivity)).trans outer)
  have sq : (1 / √S * a) ^ 2 / J n = a ^ 2 / (L n : ℝ) ^ 6 := by
    rw [mul_pow, div_pow, Real.sq_sqrt S0.le, hS]; field_simp
  rw [sq]
  have r6 : (ε / 8) ^ 6 * (L n : ℝ) ^ 6 ≤ (r : ℝ) ^ 6 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 6
  have e : (r : ℝ) ^ 4 * (a ^ 2 / (L n : ℝ) ^ 6 * (1 / 1024 * (r : ℝ) ^ 2)) = a ^ 2 / 1024 * ((r : ℝ) ^ 6 / (L n : ℝ) ^ 6) := by ring
  rw [e]
  have : (ε / 8) ^ 6 ≤ (r : ℝ) ^ 6 / (L n : ℝ) ^ 6 := by rw [le_div_iff₀ (by positivity)]; exact r6
  calc _ = a ^ 2 / 1024 * (ε / 8) ^ 6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

end seq

/-! ### The theorems -/

lemma chiS_one_TA {J : ℝ} (J0 : 0 < J) (L : ℕ) {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) (φ : Site → ℝ) : chiS J 1 L f φ = TA ((L : ℝ) ^ 6 / J) L (up f) φ := by
  rw [chiS_one J0, TA_TT (up_in h), ww_up h]

/-- **Anti-de Sitter space below the conformally coupled mass at small coupling, with no open hypothesis.** -/
theorem ads_small : AdsSmall := by
  obtain ⟨C, I⟩ := ir_unif
  have C1 := (I one_pos 0).one
  have hq : (3 / 2 : ℝ) < 8 / 5 := by norm_num
  have q2 : (8 / 5 : ℝ) < 2 := by norm_num
  refine ⟨cq C (8 / 5), Kq C (8 / 5), 1 / 9216, C, cq_pos (by norm_num) q2 C1, Kq_pos (by norm_num) q2, by norm_num, fun l b J t L H V μ σ s θ θ1 hθ => ⟨size_ev I le_rfl s, fun f hf => ?_, fun f hf f0 fn => ?_, fun k f hf => ⟨?_, fun ν lim c => ?_⟩⟩⟩
  all_goals have J0 := fun n => (s.crit n).1.1
  all_goals have near := fun {F : (Fin 4 → ℝ) → ℝ} => near_small I hq q2 le_rfl s θ1 hθ (F := F)
  · obtain ⟨a, h⟩ := near hf.1 hf.2.1 hf.2.2
    simp only [fun n => funext (chiS_one (J0 n) (L n) f)]
    refine ⟨a, fun u => (h u).congr fun n => ?_⟩
    have e : ∀ V : ℝ, -V * u ^ 2 / 2 = -u ^ 2 / 2 * V := fun V => by ring
    simp only [e, mul_comm Complex.I]
  · simp only [fun n => funext (chiS_one (J0 n) (L n) f)]
    exact low_small I le_rfl s hf f0 fn
  · obtain ⟨r, ν, hr, h⟩ := lim_exist s.scale (fun F a b c => near a b c) (fun n t w => lim_int (nice_phi (s.quartic n) _) (small_ks s n) (Dom.bdd_phi (s.quartic n) _ _) (small_lim s n) ((lin_loc t w).pow 2))
      (f := fun i => up (f i)) fun i => up_in (hf i)
    refine ⟨r, ν, hr, fun F => ?_⟩
    simp only [fun n i => funext (chiS_one_TA (J0 (r n)) (L (r n)) (hf i))]
    exact h F
  · refine lim_gauss s.scale (fun F a b c => near a b c) (f := fun i => up (f i)) (fun i => up_in (hf i)) (ν := ν) (fun F => ?_) c
    have := lim F
    simp only [fun n i => funext (chiS_one_TA (J0 n) (L n) (hf i))] at this
    exact this

/-- The two-point function of the statement. -/
lemma gibbs_two {l b J : ℝ} (hl : 0 < l) (J0 : 0 ≤ J) {V : Finset Z4} (x y : V) : gibbsK (phiSpin l b) (phiK J (-2)) V (fun φ => φ x * φ y) = Spin.G (nphi l (2 * b)) (res (fl J.toNNReal) V) x y := by
  rw [← (good_phi hl b).same.1, phiK_flat J0, ← gibbsK_ev]
  unfold Spin.G
  congr 1; ext φ
  rw [ext_in φ x, ext_in φ y]

/-- **The bound near the boundary, at small coupling.** -/
theorem bd_small : BDSmall := by
  obtain ⟨C, I⟩ := ir_unif
  have C1 := (I one_pos 0).one
  refine fun q q1 q2 => ⟨cq C q, Kq C q, cq_pos q1 q2 C1, Kq_pos q1 q2, fun l b J L H V hl hJ sm hL hV x hx => ?_⟩
  obtain ⟨e1, e2⟩ := crit_eq hl hJ
  have J0 := hJ.1.1
  have l0 : (0 : ℝ) < L := (Kq_pos q1 q2).trans_le hL
  have R := row_small hl I q1 q2 (mu := 2 * b) (H := H) (by rw [← e1]; exact sm) hL hV ⟨x, hx⟩
  rw [← e1] at R
  have e : (1 / (L : ℝ)) ^ 4 * ∑ y ∈ V, (J * (L : ℝ) ^ 2 * gibbsK (phiSpin l b) (phiK J (-2)) V fun φ => φ x * φ y) * ((y 3 / L : ℝ) ^ 3)⁻¹ * omg (fun i => y i / L) ^ q
      = J / (L : ℝ) ^ 2 * ∑ y : V, Fc q (fun i => (y : Z4) i / L) * Spin.G (nphi l (2 * b)) (res (fl J.toNNReal) V) y ⟨x, hx⟩ := by
    rw [← Finset.sum_coe_sort V, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [gibbs_two hl J0.le ⟨x, hx⟩ y, Spin.G_symm]
    change _ = J / (L : ℝ) ^ 2 * (((((y : Z4) 3 : ℝ) / L) ^ 3)⁻¹ * omg (fun i => (y : Z4) i / L) ^ q * _)
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left R (by positivity)).trans (le_of_eq ?_)
  change J / (L : ℝ) ^ 2 * (Kq C q * ((L : ℝ) ^ 6 / J) / (L : ℝ) ^ 4 * (((x 3 : ℝ) / L)⁻¹ * omg (fun i => x i / L) ^ q)) = _
  field_simp

/-- **Such sequences exist.** -/
theorem small_exist : SmallExist := by
  intro c₀ c0 L t hL ht
  set H : ℕ → ℕ := fun n => n * L n with hH
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + H n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  set l : ℕ → ℝ := fun n => c₀ / X n ^ 2 with hl
  have l0 : ∀ n, 0 < l n := fun n => by have := X1 n; simp only [hl]; positivity
  have cr : ∀ n, ∃ b, Critical (phiSpin (l n) b) 1 := fun n => by
    obtain ⟨b, hb, -⟩ := crit_mass (l0 n) one_pos
    exact ⟨b, hb⟩
  choose b hb using cr
  have fl : ∀ n, ∃ μ, State (phiSpin (l n) (b n)) 1 μ := fun n => by
    have N := nice_phi (l0 n) (2 * b n)
    obtain ⟨μ, φ, hφ, h⟩ := exists_lim N (below_fl (1 : ℝ).toNNReal) (Dom.bdd_phi (l0 n) _ _) (V := cube) fun _ _ _ => trivial
    refine ⟨μ, φ, hφ.tendsto_atTop, fun F => ?_⟩
    have := (lim_iff N (good_phi (l0 n) (b n)).same).1 h F
    simpa only [flat_K (phiSpin (l n) (b n)) zero_le_one] using this
  choose μ hμ using fl
  refine ⟨l, b, fun _ => 1, H, fun n => half (H n), μ, fun n => law (nphi_law (mu := 2 * b n) (l0 n)) (phiK 1 (-2 - t n)) (half (H n)), ⟨l0, hb, ht, hL, fun n x hx => ?_, fun r r0 => ?_, Eventually.of_forall fun n => ?_, hμ, fun n F => ?_⟩⟩
  · obtain ⟨a, b⟩ := mem_half.1 hx
    refine ⟨b, ?_⟩
    have := (le_nrm x 3).trans (mem_zb.1 a)
    omega
  · filter_upwards [hL.eventually_gt_atTop 0, eventually_ge_atTop ⌈r⌉₊] with n L0 hn x h1 h2
    have lp : (0 : ℝ) < L n := by exact_mod_cast L0
    have rn : r ≤ n := (Nat.le_ceil r).trans (by exact_mod_cast hn)
    refine mem_half.2 ⟨mem_zb.2 (Current.nrm_le.2 fun i => ?_), ?_⟩
    · have := (h1 i).trans (mul_le_mul_of_nonneg_right rn lp.le)
      have : |x i| ≤ ((n * L n : ℕ) : ℤ) := by push_cast; exact_mod_cast this
      rwa [Int.abs_eq_natAbs, Int.ofNat_le] at this
    · have : (0 : ℝ) < x 3 := pos_of_mul_pos_right (lp.trans_le h2) r0.le
      exact_mod_cast this
  · have := X1 n
    simp only [hl]
    rw [one_pow, div_one]
    exact (div_mul_cancel₀ c₀ (by positivity)).le
  · change ∫ φ, F φ ∂(law _ _ _ : Measure Cfg) = _
    rw [law_ev _ _ F.continuous.measurable, gibbsK_ev, (good_phi (l0 n) (b n)).same.1]

end FlatTriviality
