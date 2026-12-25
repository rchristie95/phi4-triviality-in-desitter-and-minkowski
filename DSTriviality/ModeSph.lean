module

public import DSTriviality.ModeFull
public import DSTriviality.CmpGap
public import DSTriviality.SphRot
public import DSTriviality.RefSph

/-!
# The other modes on the sphere: the hypotheses for the lattice model

`low_ev`: the critical flat model in the variables of the sphere satisfies `Low`.
`eq_ev`: `G₀(-Δ_S F + 2F)` is close to `F` in `L¹`, for `F` of class `C³`.
`riem_ev`: Riemann sums.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le)
open DSTriviality.S4 (W W_pos W_two W_cont W_den st sp ext ln ln_zero W_line dW_line shift_deriv d1 d2 d1_line d2_line)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-! ### Riemann sums -/

lemma riem_ev {h : E4 → ℝ} (hc : Continuous h) {D : ℝ} (hD : ∀ y, |h y| ≤ D * W y ^ 4) {η : ℝ} (η0 : 0 < η) :
    ∃ K a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ s : Finset Z4, (∀ x : Z4, a * nrm x ≤ K → x ∈ s) → |a ^ 4 * ∑ x ∈ s, h (pt a x) - ∫ y, h y| ≤ η := by
  have D0 : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hD 0)
    exact nonneg_of_mul_nonneg_left h1 (pow_pos (W_pos _) 4)
  -- two nonnegative functions
  have key : ∀ g : E4 → ℝ, Continuous g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 2 * D * W y ^ 4) → Integrable g ∧ ∃ K a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ s : Finset Z4, (∀ x : Z4, a * nrm x ≤ K → x ∈ s) → |a ^ 4 * ∑ x ∈ s, g (pt a x) - ∫ y, g y| ≤ η / 2 := fun g gc g0 g1 => by
    have dec : ∀ x, |g x| ≤ 2 * D * 4 ^ 4 * (1 + ‖x‖) ^ (-((2 * 4 : ℕ) : ℝ)) := fun x => by
      rw [abs_of_nonneg (g0 x), mul_assoc]
      exact (g1 x).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (W_dec' 4 x)) (by positivity))
    obtain ⟨a1, a10, -, h1⟩ := sum_up gc (by norm_num) dec g0 (half_pos η0)
    obtain ⟨a2, K, a20, -, -, h2⟩ := ball_riem gc (by norm_num) dec g0 (half_pos η0)
    refine ⟨g_int gc (by norm_num) dec, K, min a1 a2, lt_min a10 a20, fun a a0 ha s hs => ?_⟩
    have k1 := h1 a a0 (ha.trans (min_le_left _ _)) s
    have k2 := h2 a a0 (ha.trans (min_le_right _ _)) s hs
    rw [abs_le]; constructor <;> linarith
  have w4 : ∀ y, 0 ≤ D * W y ^ 4 := fun y => mul_nonneg D0 (pow_pos (W_pos _) 4).le
  obtain ⟨i1, K1, a1, a10, h1⟩ := key (fun y => h y + D * W y ^ 4) (hc.add ((W_cont.pow 4).const_mul D)) (fun y => by have := (abs_le.1 (hD y)).1; linarith) fun y => by have := (abs_le.1 (hD y)).2; linarith
  obtain ⟨i2, K2, a2, a20, h2⟩ := key (fun y => D * W y ^ 4) ((W_cont.pow 4).const_mul D) w4 fun y => by have := w4 y; linarith
  refine ⟨max K1 K2, min a1 a2, lt_min a10 a20, fun a a0 ha s hs => ?_⟩
  have k1 := h1 a a0 (ha.trans (min_le_left _ _)) s fun x hx => hs x (hx.trans (le_max_left _ _))
  have k2 := h2 a a0 (ha.trans (min_le_right _ _)) s fun x hx => hs x (hx.trans (le_max_right _ _))
  have e1 : ∫ y, h y = (∫ y, (h y + D * W y ^ 4)) - ∫ y, D * W y ^ 4 := by
    rw [← integral_sub i1 i2]; exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; ring)
  have e2 : ∑ x ∈ s, h (pt a x) = ∑ x ∈ s, (h (pt a x) + D * W (pt a x) ^ 4) - ∑ x ∈ s, D * W (pt a x) ^ 4 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, mul_sub]
  have := abs_le.1 k1; have := abs_le.1 k2
  rw [abs_le]; constructor <;> linarith

/-! ### The hypotheses `Low` -/

theorem low_ev {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ B κ e₀ : ℝ, 0 < e₀ ∧ ∀ η, 0 < η → η ≤ e₀ → ∃ K κ0 a₀ : ℝ, 0 < κ0 ∧ 0 < a₀ ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {N : ℕ}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 2 * N)) ^ 3 ≤ κ0 → V ⊆ zb N → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) →
        lS l (Jc (nphi l mu)) ≤ 1 ∧ ∃ (ρ : V → ℝ) (A : Finset V), Light1.Low (fun x : V => ms a x.1) (fun x y : V => Gs l mu (Jc (nphi l mu)) a V x.1 y.1) ρ A (2 * η) B κ (1 / 1024) (I4 / 2) (I4 + 1) := by
  classical
  have I0 := I4_pos
  obtain ⟨B, κ, e₀, B0, k0, e0, hok⟩ := ok_ev1 I
  refine ⟨B, κ, e₀, e0, fun η η0 hη => ?_⟩
  obtain ⟨K1, κ1, a1, κ10, a10, H⟩ := hok η η0 hη
  obtain ⟨R, a2, R0, a20, -, hvol⟩ := vol_ev η0
  obtain ⟨K3, κ3, a3, -, κ30, a30, -, hlow⟩ := low_far I R0.le
  refine ⟨max (max K1 R) K3, min κ1 κ3, min (min a1 a2) a3, by positivity, by positivity, fun {l mu a V N} hl a0 ha hκ hV reg => ?_⟩
  have ha1 := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha2 := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha3 := ha.trans (min_le_right _ _)
  obtain ⟨ρ, ρ1, O⟩ := H (mu := mu) hl a0 ha1 (hκ.trans (min_le_left _ _)) hV fun x hx => reg x (hx.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have regR : ∀ x : Z4, a * nrm x ≤ R → x ∈ V := fun x hx => reg x (hx.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have reg3 : ∀ x : Z4, a * nrm x ≤ K3 → x ∈ V := fun x hx => reg x (hx.trans (le_max_right _ _))
  refine ⟨O.l1, ρ, Finset.univ.filter fun x : V => a * nrm x.1 ≤ R, ⟨fun x => ms_pos a0 x.1, fun x y => Gs_nn hl a V _ _, fun x y => Gs_symm a V _ _, O.e0, B0, k0, by norm_num, half_pos I0, O.up, O.row, ρ1, O.small, O.three, O.gap, O.vol1, O.vol2,
    fun x hx z hz => hlow hl a0 ha3 (hκ.trans (min_le_right _ _)) hV reg3 x.1 z.1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hz).2, ?_⟩⟩
  have M1 : ∑ x : V, ms a x.1 ≤ I4 + η := (Finset.sum_coe_sort V fun x => ms a x) ▸ (hvol a a0 ha2 V).1
  have MA : I4 - η ≤ ∑ x ∈ Finset.univ.filter (fun x : V => a * nrm x.1 ≤ R), ms a x.1 := by
    have h := (hvol a a0 ha2 (V.filter fun x => a * nrm x ≤ R)).2 fun x hx => Finset.mem_filter.2 ⟨regR x hx, hx⟩
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_coe_sort V fun x => if a * nrm x ≤ R then ms a x else 0]
  have sp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun x : V => a * nrm x.1 ≤ R) fun x => ms a x.1
  have e : Finset.univ.filter (fun x : V => x ∉ Finset.univ.filter fun x : V => a * nrm x.1 ≤ R) = Finset.univ.filter fun x : V => ¬ a * nrm x.1 ≤ R := by ext x; simp
  rw [e]
  have := mul_nonneg η0.le I0.le
  linarith

/-! ### The inverse of `-Δ + 2` -/

/-- `-Δ_S F + 2F` in the chart. -/
noncomputable def gLap (F : R5 → ℝ) (y : E4) : ℝ := -sphLap F (stereo y) + 2 * F (stereo y)

lemma st_cd {n : WithTop ℕ∞} : ContDiff ℝ n st := by
  have w : ContDiff ℝ n W := S4.W_smooth.of_le le_top
  refine contDiff_euclidean.2 fun i => ?_
  unfold st
  fin_cases i <;> simp <;> fun_prop

lemma gLap_cont {F : R5 → ℝ} (hF : ContDiff ℝ 3 F) : Continuous (gLap F) := by
  have h2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have c : Continuous fun p : S4 => -sphLap F p + 2 * F p := (S4.lap_cont h2).neg.add (continuous_const.mul (h2.continuous.comp continuous_subtypeVal))
  exact c.comp S4.sp_cont

lemma gLap_bd {F : R5 → ℝ} (hF : ContDiff ℝ 3 F) : ∃ D : ℝ, 0 < D ∧ ∀ p : S4, |F p| ≤ D ∧ |sphLap F p| ≤ D ∧ |-sphLap F p + 2 * F p| ≤ D := by
  have h2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  obtain ⟨M1, h1⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun p : S4 => F p) (h2.continuous.comp continuous_subtypeVal).continuousOn
  obtain ⟨M2, h2⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun p : S4 => sphLap F p) (S4.lap_cont h2).continuousOn
  have a1 : ∀ p : S4, |F p| ≤ M1 := fun p => h1 p (Set.mem_univ p)
  have a2 : ∀ p : S4, |sphLap F p| ≤ M2 := fun p => h2 p (Set.mem_univ p)
  have M10 := (abs_nonneg _).trans (a1 S4.po)
  have M20 := (abs_nonneg _).trans (a2 S4.po)
  refine ⟨2 * M1 + M2 + 1, by linarith, fun p => ⟨by linarith [a1 p], by linarith [a2 p], ?_⟩⟩
  have := abs_le.1 (a1 p); have := abs_le.1 (a2 p)
  rw [abs_le]; constructor <;> linarith

/-- The equation in the chart, for `α F + β`. -/
lemma comb_pde {F : R5 → ℝ} (hF : ContDiff ℝ 3 F) (α β : ℝ) : ContDiff ℝ 3 (fun y => W y * (α * F (st y) + β)) ∧
    ∀ y, ∑ i, hess (fun y => W y * (α * F (st y) + β)) y (Pi.single i 1) (Pi.single i 1) = -(W y ^ 3 * (α * gLap F y + 2 * β)) := by
  have h2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have cd : ContDiff ℝ 3 (fun y => W y * (α * F (st y) + β)) := W_smooth.mul ((contDiff_const.mul (hF.comp st_cd)).add contDiff_const)
  refine ⟨cd, fun y => ?_⟩
  have h : ∀ i, hess (fun y => W y * (α * F (st y) + β)) y (Pi.single i 1) (Pi.single i 1) = α * d2 F i y + β * (2 * W y ^ 3 * y i ^ 2 - W y ^ 2) := fun i => by
    refine hess_line isOpen_univ cd.contDiffOn (Set.mem_univ y) (g := fun s => α * d1 F i (ln y i s) + β * -(W (ln y i s) ^ 2 * ln y i s i)) (Eventually.of_forall fun s => ?_) (((d2_line h2 y i).const_mul α).add ((dW_line y i).const_mul β))
    refine shift_deriv y i (f := fun y => W y * (α * F (st y) + β)) (g := fun y => α * d1 F i y + β * -(W y ^ 2 * y i)) (fun y => ?_) s
    have := ((d1_line h2 y i).const_mul α).add ((W_line y i).const_mul β)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [S4.ext_st, Pi.add_apply]; ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, S4.d2_sum h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have := W_den y
  have e : gLap F y = -sphLap F (stereo y) + 2 * F (stereo y) := rfl
  rw [e]
  simp
  linear_combination (β * 2 * W y ^ 2) * this

/-- The range is at least `1/(2a)`. -/
lemma aN_ev {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) {V : Finset Z4} {N : ℕ} (hV : V ⊆ zb N) (reg2 : ∀ x : Z4, a * nrm x ≤ 2 → x ∈ V) : 1 / a ≤ 2 * N := by
  set k := ⌊2 / a⌋₊ with hk
  set u : Z4 := fun _ => (k : ℤ) with hu
  have nu : nrm u = k := le_antisymm (nrm_le.2 fun i => by simp [hu]) (by have := le_nrm u 0; simpa [hu] using this)
  have h1 : (k : ℝ) ≤ 2 / a := Nat.floor_le (by positivity)
  have h2 := mem_zb.1 (hV (reg2 u (by rw [nu, mul_comm]; rwa [le_div_iff₀ a0] at h1)))
  rw [nu] at h2
  have h2' : (k : ℝ) ≤ N := by exact_mod_cast h2
  have h3 := Nat.lt_floor_add_one (2 / a)
  rw [← hk] at h3
  have h4 : 1 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
  have h5 : 2 / a = 2 * (1 / a) := by ring
  rw [h5] at h3
  linarith

/-- **`G₀(-Δ + 2)F` is close to `F` in `L¹`.** -/
theorem eq_ev {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {F : R5 → ℝ} (hF : ContDiff ℝ 3 F) {δ : ℝ} (δ0 : 0 < δ) : ∃ K κ0 a₀ : ℝ, 0 < κ0 ∧ 0 < a₀ ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {N : ℕ}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 2 * N)) ^ 3 ≤ κ0 → V ⊆ zb N → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) → (∀ x ∈ V, ∑ z ∈ V, ms a z * Gs l mu (Jc (nphi l mu)) a V x z ≤ 1) →
        ∑ x ∈ V, ms a x * |∑ z ∈ V, ms a z * (Gs l mu (Jc (nphi l mu)) a V x z * gLap F (pt a z)) - F (st (pt a x))| ≤ δ := by
  classical
  have I0 := I4_pos
  obtain ⟨D, D0, hD⟩ := gLap_bd hF
  have FD : ∀ y, |F (st y)| ≤ D := fun y => (hD (stereo y)).1
  have LD : ∀ y, |gLap F y| ≤ D := fun y => (hD (stereo y)).2.2
  set δ1 := δ / (6 * D * (I4 + 1)) with hδ1
  have δ10 : 0 < δ1 := by positivity
  set η2 := min 1 (δ / (8 * D)) with hη2
  have η20 : 0 < η2 := by positivity
  obtain ⟨R, a1, R0, a10, a11, hvol⟩ := vol_ev η20
  set w := 2 / (1 + 4 * R ^ 2) with hw
  have w0 : 0 < w := by positivity
  set α := 1 / (2 * D) with hα
  have α0 : 0 < α := by positivity
  obtain ⟨cd, pde⟩ := comb_pde hF α (1 / 2)
  have aF : ∀ y, |α * F (st y)| ≤ 1 / 2 := fun y => by
    rw [abs_mul, abs_of_pos α0, hα, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith [FD y]
  have aL : ∀ y, |α * gLap F y| ≤ 1 := fun y => by
    rw [abs_mul, abs_of_pos α0, hα, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith [LD y]
  obtain ⟨K1, κ1, a2, RK1, κ10, a20, -, h1⟩ := flat_gen3 (w := fun y => W y * (α * F (st y) + 1 / 2)) (k := fun y => W y ^ 3 * (α * gLap F y + 2 * (1 / 2))) cd ((W_cont.pow 3).mul (((gLap_cont hF).const_mul α).add continuous_const)) pde
    (fun y => mul_nonneg (W_pos y).le (by have := (abs_le.1 (aF y)).1; linarith))
    (fun y => mul_le_of_le_one_right (W_pos y).le (by have := (abs_le.1 (aF y)).2; linarith))
    (fun y => mul_nonneg (pow_pos (W_pos y) 3).le (by have := (abs_le.1 (aL y)).1; linarith))
    (fun y => by have := mul_le_mul_of_nonneg_left (show α * gLap F y + 2 * (1 / 2) ≤ 2 by have := (abs_le.1 (aL y)).2; linarith) (pow_pos (W_pos y) 3).le; linarith) I R0.le (mul_pos δ10 w0)
  obtain ⟨K2, κ2, a3, RK2, κ20, a30, -, h2⟩ := flat_cmp3 I R0.le (mul_pos δ10 w0)
  refine ⟨max (max K1 K2) 2, min κ1 κ2, min a1 (min a2 a3), by positivity, by positivity, fun {l mu a V N} hl a0 ha hκ hV reg up => ?_⟩
  have ha1 := ha.trans (min_le_left _ _)
  have ha2 := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha3 := (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
  have aN := aN_ev a0 (ha1.trans a11) hV fun x hx => reg x (hx.trans (le_max_right _ _))
  set J := Jc (nphi l mu) with hJ
  have hk : (l / (J : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ min κ1 κ2 := by
    refine le_trans ?_ hκ
    have : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    gcongr
  have regR : ∀ x : Z4, a * nrm x ≤ R → x ∈ V := fun x hx => reg x (hx.trans (RK1.trans ((le_max_left _ _).trans (le_max_left _ _))))
  set y : Z4 → ℝ := fun x => ∑ z ∈ V, ms a z * (Gs l mu J a V x z * gLap F (pt a z)) with hy
  -- in the ball
  have inn : ∀ x : Z4, a * nrm x ≤ R → |y x - F (st (pt a x))| ≤ 3 * D * δ1 := fun x hx => by
    have k1 := h1 (mu := mu) hl a0 ha2 (hk.trans (min_le_left _ _)) (fun x hx => reg x (hx.trans ((le_max_left _ _).trans (le_max_left _ _)))) x hx
    have k2 := h2 (mu := mu) hl a0 ha3 (hk.trans (min_le_right _ _)) (fun x hx => reg x (hx.trans ((le_max_right _ _).trans (le_max_left _ _)))) x hx
    have Wx := W_pos (pt a x)
    have e1 : Ug l mu J V (fun v => a ^ 2 * (W (pt a v) ^ 3 * (α * gLap F (pt a v) + 2 * (1 / 2)))) x = α * (W (pt a x) * y x) + 1 / 2 * Ug l mu J V (hW a) x := by
      simp only [hy]
      unfold Ug
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := W_pos (pt a z)
      unfold ms Gs hW; field_simp
    rw [e1] at k1
    have wl : w ≤ W (pt a x) := by
      rw [W_sq2, hw]
      refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg a) (sq2_nn x); linarith) ?_
      have : a ^ 2 * sq2 x ≤ 4 * R ^ 2 := by
        calc _ ≤ a ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg a)
          _ = 4 * (a * nrm x) ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
    have k3 : |α * W (pt a x) * (y x - F (st (pt a x)))| ≤ 3 / 2 * (δ1 * w) := by
      have b1 := abs_le.1 k1; have b2 := abs_le.1 k2
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < α * W (pt a x))] at k3
    have k4 : α * W (pt a x) * |y x - F (st (pt a x))| ≤ α * W (pt a x) * (3 * D * δ1) := by
      refine k3.trans ?_
      have : α * W (pt a x) * (3 * D * δ1) = 3 / 2 * (δ1 * W (pt a x)) := by rw [hα]; field_simp
      rw [this]; gcongr
    exact le_of_mul_le_mul_left k4 (by positivity)
  have yD : ∀ x ∈ V, |y x| ≤ D := fun x hx => by
    calc _ ≤ ∑ z ∈ V, ms a z * Gs l mu J a V x z * D := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
          have g0 := Gs_nn (mu := mu) (J := J) hl a V x z; have m0 := (ms_pos a0 z).le
          rw [abs_mul, abs_mul, abs_of_nonneg m0, abs_of_nonneg g0, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (LD _) g0) m0)
      _ = (∑ z ∈ V, ms a z * Gs l mu J a V x z) * D := by rw [Finset.sum_mul]
      _ ≤ 1 * D := mul_le_mul_of_nonneg_right (up x hx) D0.le
      _ = D := one_mul D
  -- the sum
  have v1 := (hvol a a0 ha1 V).1
  have v2 := (hvol a a0 ha1 (V.filter fun x => a * nrm x ≤ R)).2 fun x hx => Finset.mem_filter.2 ⟨regR x hx, hx⟩
  have sp := Finset.sum_filter_add_sum_filter_not V (fun x : Z4 => a * nrm x ≤ R) fun x => ms a x
  have t : ∀ x ∈ V, ms a x * |y x - F (st (pt a x))| ≤ 3 * D * δ1 * ms a x + 2 * D * (if ¬ a * nrm x ≤ R then ms a x else 0) := fun x hx => by
    have p := (ms_pos a0 x).le
    by_cases h : a * nrm x ≤ R
    · rw [ite_eq_right (not_not.2 h)]; have := mul_le_mul_of_nonneg_left (inn x h) p; linarith
    · rw [ite_eq_left h]
      have h3 : |y x - F (st (pt a x))| ≤ 2 * D := (abs_sub _ _).trans (by linarith [yD x hx, FD (pt a x)])
      have h4 := mul_le_mul_of_nonneg_left h3 p
      have : 0 ≤ 3 * D * δ1 * ms a x := by positivity
      linarith
  refine (Finset.sum_le_sum t).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter]
  have o : ∑ x ∈ V.filter (fun x => ¬ a * nrm x ≤ R), ms a x ≤ 2 * η2 := by linarith
  have v3 : ∑ x ∈ V, ms a x ≤ I4 + 1 := v1.trans (by linarith [min_le_left 1 (δ / (8 * D))])
  have c1 : 3 * D * δ1 * (I4 + 1) = δ / 2 := by rw [hδ1]; field_simp; norm_num
  have c2 : 2 * D * (2 * η2) ≤ δ / 2 := by
    have : η2 ≤ δ / (8 * D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have b1 := mul_le_mul_of_nonneg_left v3 (by positivity : 0 ≤ 3 * D * δ1)
  have b2 := mul_le_mul_of_nonneg_left o (by positivity : 0 ≤ 2 * D)
  linarith

end FlatTriviality
