module

public import DSTriviality.SmallCov
public import DSTriviality.SmallFin
public import DSTriviality.SphSum
public import DSTriviality.PhiBound
public import DSTriviality.FlatResp
public import DSTriviality.AddBonds
public import DSTriviality.PhiVar
public import DSTriviality.UnifFacts

/-!
# Large boxes on the sphere: the hypotheses of `fin_main`

`At_gV`: the two-point function in a box with the site offset `t`, of either sign.  `Qa`: the difference of the second moments of the critical model and of the model with mass shift `4a²`; `Qa_lim`: it tends to zero.
`vol_main`: (R) and the second moment in large boxes, for `0 ≤ t ≤ T`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Small

open Flat S4
open Current hiding W
open Exit (ir_unif IR)
open _root_.FlatTriviality (ms Gs pow_sum)
open PhiFour (S2)
open Spin (Om Om_pos gV)
open GS (nphi nphi_law lieb_phi cp)

variable {l mc Z : ℝ}

/-- The nearest-neighbour coupling in a box. -/
noncomputable def JV (V : Finset Z4) : Matrix V V ℝ := fun x y => fl 1 x y

lemma JV_nn (V : Finset Z4) : EntryNonneg (JV V) := fun _ _ => fl_nonneg _ _
lemma JV_symm (V : Finset Z4) : (JV V).IsSymm := by ext x y; exact fl_symm _ _

/-- The offset as a coupling on the diagonal. -/
lemma cp_t (t a : ℝ) (x y : Z4) : cp 1 (0, t) a x y = fl 1 x y + if x = y then t * (a ^ 2 * Om a x ^ 2) else 0 := by
  rw [Phi4.cp_site]
  unfold fl
  congr 1
  split_ifs
  · push_cast; ring
  · rfl

/-- **The two-point function in a box**, as in `fin_main`. -/
lemma At_gV (hl : 0 < l) (m t a : ℝ) (V : Finset Z4) (x y : V) :
    At (fun _ => 4 * l) (fun _ => m) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) t x y = gV (nphi l m) (cp 1 (0, t) a) V x y := by
  classical
  unfold gV
  rw [dite_eq_left (⟨x.2, y.2⟩ : (x : Z4) ∈ V ∧ (y : Z4) ∈ V)]
  refine Eq.symm ((Dom.G_S2 hl _ x y).trans (Eq.symm ?_))
  unfold At S2
  rw [PhiFour.avg_sh _ _ _ m]
  congr 1
  ext u v
  rw [cp_t, Matrix.add_apply]
  unfold JV
  congr 1
  by_cases h : u = v
  · subst h; simp
  · rw [Matrix.diagonal_apply_ne _ h, ite_eq_right fun k => h (Subtype.ext k)]

lemma fl_gV (hl : 0 < l) (m a : ℝ) (V : Finset Z4) (x y : V) :
    At (fun _ => 4 * l) (fun _ => m) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) 0 x y = gV (nphi l m) (fl 1) V x y := by
  rw [At_gV hl]
  congr 1
  ext u v
  rw [cp_t]; simp

/-- With the offset `-1` the two-point function is at least that of the mass shift `4a²`. -/
lemma At_neg (hl : 0 < l) (m a : ℝ) (V : Finset Z4) (x y : V) :
    gV (nphi l (m + 4 * a ^ 2)) (fl 1) V x y ≤ At (fun _ => 4 * l) (fun _ => m) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) (-1) x y := by
  classical
  have h := At_mono (lam := fun _ : V => 4 * l) (fun _ => by positivity) (JV_nn V) (JV_symm V) (fun _ => m + 4 * a ^ 2) (w := fun x : V => 4 * a ^ 2 - a ^ 2 * Om a (x : Z4) ^ 2) (fun x => by
    have a1 := Om_two a (x : Z4); have a2 := Om_pos a (x : Z4)
    have : Om a (x : Z4) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg a]) (zero_le_one) x y
  rw [← fl_gV hl _ a]
  unfold At at h ⊢
  convert h using 2
  · ext i; ring
  · ext i; ring

/-- The difference of the second moments. -/
noncomputable def Qa (l mc K a : ℝ) : ℝ := a ^ 6 * qa (GJ (nphi l mc) 1) a 1 - a ^ 6 * qa (Sm l mc K a) a 1

lemma Qa_lim (R : RGFlat l mc Z) {K : ℝ} (K0 : 0 < K) : Tendsto (Qa l mc K) (𝓝[>] 0) (𝓝 0) := by
  by_contra k
  rw [Metric.tendsto_nhds] at k
  push Not at k
  obtain ⟨ε, e0, h⟩ := k
  have : ∀ n : ℕ, ∃ a, 0 < a ∧ a < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (Qa l mc K a) 0 := fun n => by
    have := (h.and_eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))).exists
    obtain ⟨a, h1, h2, h3⟩ := this
    exact ⟨a, h2, h3, h1⟩
  choose a a0 a1 ha using this
  have la : Tendsto a atTop (𝓝 0) := squeeze_zero (fun n => (a0 n).le) (fun n => (a1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have L := (qa_crit R la a0 1).sub (qa_shift R K0 la a0 1)
  rw [sub_self] at L
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 L ε e0).exists
  exact absurd (ha n) (not_le.2 hn)

/-- The second moment in infinite volume as a limit of those in boxes. -/
lemma box_qa (R : RGFlat l mc Z) (m : ℝ) {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) :
    Tendsto (fun k => ∑ x ∈ zb k, ∑ y ∈ zb k, Om a x ^ 3 * Om a y ^ 3 * gV (nphi l m) (fl 1) (zb k) x y) atTop (𝓝 (qa (GJ (nphi l m) 1) a 1)) := by
  have N : Spin.Law (nphi l m) := nphi_law R.l_pos
  have F := fin_phi R.l_pos m 1
  have G0 : ∀ v, 0 ≤ GJ (nphi l m) 1 v := fun v => ENNReal.toReal_nonneg
  have e : ∀ k, ∑ x ∈ zb k, ∑ y ∈ zb k, Om a x ^ 3 * Om a y ^ 3 * gV (nphi l m) (fl 1) (zb k) x y = ∑' q : Z4 × Z4, Om a q.1 ^ 3 * Om a q.2 ^ 3 * gV (nphi l m) (fl 1) (zb k) q.1 q.2 := fun k => by
    rw [tsum_eq_sum (s := zb k ×ˢ zb k) fun q hq => ?_, sum_product]
    rw [mem_product] at hq
    unfold gV
    rw [dite_eq_right hq, mul_zero]
  simp only [e]
  have q1 : qa (GJ (nphi l m) 1) a 1 = ∑' q, ph (GJ (nphi l m) 1) a q := tsum_congr fun q => by simp
  rw [q1]
  refine tendsto_tsum_of_dominated_convergence (ph_sum ha h1 G0 (mono_top (mono4_mass R m))) (fun q => ?_) (Eventually.of_forall fun k q => ?_)
  · exact (gV_lim N F (V := fun k => zb k) (fun _ => subset_rfl) q.1 q.2).const_mul _
  · have p1 := Om_pos a q.1; have p2 := Om_pos a q.2
    have g0 := Spin.gV_nonneg N (fl_nonneg (J := 1)) (zb k) q.1 q.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (gV_le_lim N F _ _ _) (by positivity)

/-- A sum of real numbers from a series in `ℝ≥0∞`. -/
lemma resp_box {G : Z4 → ℝ} (G0 : ∀ v, 0 ≤ G v) {g : Z4 → Z4 → ℝ} (g0 : ∀ x y, 0 ≤ g x y) (hg : ∀ x y, g x y ≤ G (x - y)) {a : ℝ} {B : ℝ} (B0 : 0 ≤ B) {x : Z4}
    (h : ENNReal.ofReal (a ^ 2 * (1 : ℝ≥0)) * HI (flat G) a x ≤ ENNReal.ofReal B) (V : Finset Z4) : a ^ 2 * ∑ y ∈ V, g x y * Om a y ^ 3 ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff B0]
  refine le_trans ?_ h
  rw [ENNReal.ofReal_mul (sq_nonneg _), NNReal.coe_one, mul_one, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (g0 _ _) (by have := Om_pos a y; positivity)]
  refine mul_le_mul_right ((sum_le_sum fun y _ => ?_).trans (ENNReal.sum_le_tsum V)) _
  rw [ENNReal.ofReal_mul (g0 _ _), omw_enn]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hg _ _)) _

/-- The flat response is bounded, with one constant for all spacings. -/
lemma flat_beta (R : RGFlat l mc Z) : ∃ β : ℝ, 0 ≤ β ∧ ∀ a, 0 < a → a ≤ 1 → ∀ x (V : Finset Z4), a ^ 2 * ∑ y ∈ V, (GJ (nphi l mc) 1 (x - y)) * Om a y ^ 3 ≤ β * Om a x := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, -, F⟩ := facts_unif
  have f := F (nphi_law (mu := mc) R.l_pos) (lieb_phi R.l_pos mc) (fin_phi R.l_pos mc) (bdd_phi R.l_pos mc)
  rw [R.crit] at f
  refine ⟨(500000000000000 * c₄).toNNReal * (2400000000 * C₁), by positivity, fun a a0 a1 x V => ?_⟩
  have o := Om_pos a x
  refine resp_box (G := GJ (nphi l mc) 1) (g := fun x y => GJ (nphi l mc) 1 (x - y)) (fun v => (f.pos h2 v).le) (fun _ _ => (f.pos h2 _).le) (fun _ _ => le_rfl) (by positivity) ?_ V
  refine (resp_flat (J := 1) a0 a1 (f.pos h2) h4.le f.C3 f.C4 x).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  gcongr
  exact S0_le a0 a1 (f.pos h2) h1.le f.C1 f.C1'

set_option maxHeartbeats 1000000 in
/-- **(R) and the second moment in large boxes**, for `0 ≤ t ≤ T`. -/
theorem vol_main (R : RGFlat l mc Z) {T : ℝ} (T0 : 0 ≤ T) : ∃ Sig : ℝ, 0 ≤ Sig ∧ ∀ ε : ℝ, 0 < ε → ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₁ → ∀ᶠ k in atTop, ∀ t, 0 ≤ t → t ≤ T →
    (∀ x, a ^ 2 * ∑ y ∈ zb k, gV (nphi l mc) (cp 1 (0, t) a) (zb k) x y * Om a y ^ 3 ≤ Sig * Om a x) ∧
    a ^ 6 * ∑ x ∈ zb k, ∑ y ∈ zb k, Om a x ^ 3 * Om a y ^ 3 * (gV (nphi l mc) (cp 1 (0, t) a) (zb k) x y - gV (nphi l mc) (fl 1) (zb k) x y) ≤ ε := by
  classical
  have hl := R.l_pos
  have N : Spin.Law (nphi l mc) := nphi_law hl
  have F := fin_phi hl mc 1
  obtain ⟨β, β0, hβ⟩ := flat_beta R
  obtain ⟨C, hC⟩ := ir_unif
  have I := hC hl mc
  rw [R.crit] at I
  obtain ⟨S', b₀, S0', b0, b1, hS'⟩ := pow_sum (C := C)
  set S := S' + 1 with hS
  have S0 : 0 < S := by linarith
  set M0 : ℝ := 80000 with hM0
  have Sig0 : 0 ≤ SgR β S M0 T := by unfold SgR; positivity
  refine ⟨SgR β S M0 T, Sig0, fun ε e0 => ?_⟩
  set E := Real.exp ((4 * β + 4) * T) with hE
  have Ep : 0 < E := Real.exp_pos _
  set δ := min 1 ((ε / M0) ^ 2) / E with hδ
  have δ0 : 0 < δ := by positivity
  have δE : δ * E = min 1 ((ε / M0) ^ 2) := by rw [hδ]; field_simp
  set M := 4 * S ^ 4 * M0 / δ + 1 with hM
  have Mp : 0 < M := by positivity
  have k1 : 2 * S ^ 4 * M0 / M < δ / 2 := by
    rw [div_lt_iff₀ Mp, hM]
    have : δ / 2 * (4 * S ^ 4 * M0 / δ + 1) = 2 * S ^ 4 * M0 + δ / 2 := by field_simp; ring
    linarith
  set q := δ / (4 * M) with hq
  have q0 : 0 < q := by positivity
  have k2 : M * (2 * q) = δ / 2 := by rw [hq]; field_simp; ring
  obtain ⟨c, c0, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 ((Qa_lim R (by norm_num : (0 : ℝ) < 4)).eventually_lt_const q0) : ∃ u ∈ Set.Ioi (0 : ℝ), Set.Ioo 0 u ⊆ _)
  have c0 : 0 < c := c0
  refine ⟨min b₀ (c / 2), by positivity, (min_le_left _ _).trans b1, fun a a0 ha => ?_⟩
  have a1 : a ≤ 1 := ha.trans ((min_le_left _ _).trans b1)
  have hQ : Qa l mc 4 a < q := hc ⟨a0, by linarith [ha.trans (min_le_right _ _)]⟩
  have lim := ((box_qa R mc a0 a1).const_mul (a ^ 6)).sub ((box_qa R (mc + 4 * a ^ 2) a0 a1).const_mul (a ^ 6))
  filter_upwards [lim.eventually_lt_const (show a ^ 6 * qa (GJ (nphi l mc) 1) a 1 - a ^ 6 * qa (GJ (nphi l (mc + 4 * a ^ 2)) 1) a 1 < 2 * q from lt_of_lt_of_le hQ (by linarith))] with k hk t t0 tT
  set V := zb k with hV
  have o := fun x : V => Om_pos a (x : Z4)
  have cs : ∀ f : Z4 → ℝ, ∑ x : V, f x = ∑ x ∈ V, f x := fun f => sum_coe_sort V f
  have M1 : ∑ x : V, a ^ 4 * Om a (x : Z4) ^ 4 ≤ M0 := by
    rw [cs fun x => a ^ 4 * Om a x ^ 4, ← mul_sum]
    have := sum_Om a0 a1 V
    calc _ ≤ a ^ 4 * ∑ x ∈ V, 2 * Om a x ^ 3 := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (Om_pows a x).1) (by positivity)
      _ = 2 * (a ^ 4 * ∑ x ∈ V, Om a x ^ 3) := by rw [← mul_sum]; ring
      _ ≤ _ := by rw [hM0]; linarith
  have main := fin_main (lam := fun _ : V => 4 * l) (fun _ => by positivity) (JV_nn V) (JV_symm V) (fun _ => mc) (p := fun x : V => Om a (x : Z4)) o a0 (β := β) (S := S) (M0 := M0) (T := T) (q := 2 * q) (M := M) (δ := δ) β0 S0 Mp
    (fun x => by
      simp only [fl_gV hl]
      rw [cs fun z => gV (nphi l mc) (fl 1) V x z * Om a z ^ 3]
      refine le_trans ?_ (hβ a a0 a1 x V)
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (gV_le_lim N F V _ _) (by have := Om_pos a y; positivity)) (sq_nonneg a))
    (fun x => by
      simp only [fl_gV hl]
      rw [cs fun z => a ^ 4 * Om a z ^ 4 * √(gV (nphi l mc) (fl 1) V x z / (a ^ 2 * (Om a (x : Z4) * Om a z))) ^ 3]
      refine le_trans (le_of_eq ?_) ((hS' hl I a0 (ha.trans (min_le_left _ _)) V x).trans (by linarith))
      refine sum_congr rfl fun z _ => ?_
      unfold ms Gs Exit.gg
      simp only [Om_W, NNReal.coe_one, one_mul]
      rfl)
    M1
    (by
      refine le_trans ?_ hk.le
      rw [← mul_sub, ← sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [← sum_sub_distrib]
      rw [← cs fun x => ∑ y ∈ V, (Om a x ^ 3 * Om a y ^ 3 * gV (nphi l mc) (fl 1) V x y - Om a x ^ 3 * Om a y ^ 3 * gV (nphi l (mc + 4 * a ^ 2)) (fl 1) V x y)]
      refine sum_le_sum fun x _ => ?_
      rw [← cs fun y => Om a (x : Z4) ^ 3 * Om a y ^ 3 * gV (nphi l mc) (fl 1) V x y - Om a (x : Z4) ^ 3 * Om a y ^ 3 * gV (nphi l (mc + 4 * a ^ 2)) (fl 1) V x y]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sub, fl_gV hl]
      have := o x; have := o y
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (At_neg hl mc a V x y) _) (by positivity))
    (by rw [k2]; linarith) (by rw [← hE, δE]; exact min_le_left _ _)
    (fun t t0 x y => by
      have t1 : ∀ u v : V, 0 ≤ if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0 := fun u v => by split_ifs <;> positivity
      have h := GS.add_phi hl mc (fun u v : V => ⟨fl 1 u v, fl_nonneg _ _⟩) (fun u v : V => ⟨if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0, t1 u v⟩)
        (fun u v => NNReal.eq (fl_symm _ _)) (fun u v => NNReal.eq (by
          change (if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0) = if (v : Z4) = u then t * (a ^ 2 * Om a (v : Z4) ^ 2) else 0
          by_cases h : (u : Z4) = v
          · rw [ite_eq_left h, ite_eq_left h.symm, h]
          · rw [ite_eq_right h, ite_eq_right fun k => h k.symm])) x y
      have e1 : ∀ u v : V, Spin.G (nphi l mc) (fun u v : V => fl 1 u v) u v = At (fun _ => 4 * l) (fun _ => mc) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) 0 u v := fun u v => by
        rw [fl_gV hl]; unfold gV; rw [dite_eq_left ⟨u.2, v.2⟩]
      have e2 : ∀ u v : V, Spin.G (nphi l mc) (fun u v : V => fl 1 u v + if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0) u v = At (fun _ => 4 * l) (fun _ => mc) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) t u v := fun u v => by
        rw [At_gV hl]; unfold gV; rw [dite_eq_left ⟨u.2, v.2⟩]; simp only [cp_t]
      have h : Spin.G (nphi l mc) (fun u v : V => fl 1 u v + if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0) x y ≤ Spin.G (nphi l mc) (fun u v : V => fl 1 u v) x y
        + ∑ u : V, ∑ v : V, Spin.G (nphi l mc) (fun u v : V => fl 1 u v) x u * (if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0) *
          Spin.G (nphi l mc) (fun u v : V => fl 1 u v + if (u : Z4) = v then t * (a ^ 2 * Om a (u : Z4) ^ 2) else 0) v y := h
      simp only [e1, e2] at h
      refine h.trans (add_le_add_right (le_of_eq (sum_congr rfl fun u _ => ?_)) _)
      rw [sum_eq_single u (fun v _ hv => by rw [ite_eq_right fun k => hv (Subtype.ext k.symm), mul_zero, zero_mul]) fun h => absurd (mem_univ _) h, ite_eq_left rfl])
    t0 tT
  obtain ⟨m1, m2⟩ := main
  constructor
  · intro x
    by_cases hx : x ∈ V
    · have := m1 ⟨x, hx⟩
      simp only [At_gV hl] at this
      rwa [cs fun z => gV (nphi l mc) (cp 1 (0, t) a) V x z * Om a z ^ 3] at this
    · rw [sum_eq_zero fun y _ => by unfold gV; rw [dite_eq_right fun h => hx h.1, zero_mul], mul_zero]
      exact mul_nonneg Sig0 (Om_pos a x).le
  · rw [← hE, δE] at m2
    have e : ∑ x ∈ V, ∑ y ∈ V, Om a x ^ 3 * Om a y ^ 3 * (gV (nphi l mc) (cp 1 (0, t) a) V x y - gV (nphi l mc) (fl 1) V x y)
        = ∑ x : V, ∑ y : V, Om a (x : Z4) ^ 3 * Om a (y : Z4) ^ 3 * (At (fun _ => 4 * l) (fun _ => mc) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) t x y - At (fun _ => 4 * l) (fun _ => mc) (fun x : V => a ^ 2 * Om a (x : Z4) ^ 2) (JV V) 0 x y) := by
      simp only [At_gV hl _ t, fl_gV hl]
      rw [← cs fun x => ∑ y ∈ V, Om a x ^ 3 * Om a y ^ 3 * (gV (nphi l mc) (cp 1 (0, t) a) V x y - gV (nphi l mc) (fl 1) V x y)]
      exact sum_congr rfl fun x _ => (cs fun y => Om a (x : Z4) ^ 3 * Om a y ^ 3 * (gV (nphi l mc) (cp 1 (0, t) a) V x y - gV (nphi l mc) (fl 1) V x y)).symm
    rw [e]
    refine abs_le_of_sq_le_sq' (m2.trans ?_) e0.le |>.2
    calc _ ≤ M0 ^ 2 * (ε / M0) ^ 2 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε ^ 2 := by rw [hM0]; field_simp

end DSTriviality.Small
