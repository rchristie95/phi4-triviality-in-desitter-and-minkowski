module

public import DSTriviality.StatementAdSBF
public import DSTriviality.BFGauss
public import DSTriviality.BFFin
public import DSTriviality.BFSum
public import DSTriviality.BridgeAdS3

/-!
# Below the conformally coupled mass: the statement of `StatementAdSBF.lean` holds

* `row_bd`: what `BD` says in finite volume.
* `fix_var`, `fix_cum`: the bounds in a finite set, for one model.
* `law_shift`: a lowered mass is a change of the single-spin law and couplings below the flat ones.  So the limits in infinite volume exist, and Newman's inequalities hold.
* `dom_in`: the bounds for the variance and the fourth cumulant in the limit.
* `ads_below`: the theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.BF
open DSTriviality.Current (Z4 zb mem_zb zb_mono nrm chiB)
open DSTriviality.Phi4 (Cfg ext ext_in Loc loc_lin)
open GS (nphi nphi_law)

namespace FlatTriviality

/-! ### The weights -/

/-- `z⁻³ ω^q`. -/
noncomputable def Fc (q : ℝ) (y : Fin 4 → ℝ) : ℝ := (y 3 ^ 3)⁻¹ * om y ^ q

/-- `z⁻¹ ω^q`. -/
noncomputable def pc (q : ℝ) (y : Fin 4 → ℝ) : ℝ := (y 3)⁻¹ * om y ^ q

lemma Fc_pos {q : ℝ} {y : Fin 4 → ℝ} (h : 0 < y 3) : 0 < Fc q y := mul_pos (inv_pos.2 (pow_pos h 3)) (Real.rpow_pos_of_pos (om_pos h) q)

lemma pc_pos {q : ℝ} {y : Fin 4 → ℝ} (h : 0 < y 3) : 0 < pc q y := mul_pos (inv_pos.2 h) (Real.rpow_pos_of_pos (om_pos h) q)

lemma Fc_cont {q : ℝ} {y : Fin 4 → ℝ} (h : 0 < y 3) : ContinuousAt (Fc q) y := by
  have s : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : ContinuousAt (fun y : Fin 4 → ℝ => (y 3 ^ 3)⁻¹) y := ContinuousAt.inv₀ ((continuous_apply (3 : Fin 4)).pow 3).continuousAt (pow_pos h 3).ne'
  have n1 : Continuous fun y : Fin 4 → ℝ => 2 * y 3 := by fun_prop
  have n2 : Continuous fun y : Fin 4 → ℝ => 1 + ∑ i, y i ^ 2 := by fun_prop
  have n3 : 1 + ∑ i, y i ^ 2 ≠ 0 := by linarith
  have b : ContinuousAt om y := n1.continuousAt.div n2.continuousAt n3
  exact a.mul (b.rpow_const (Or.inl (om_pos h).ne'))

lemma pt3 {L : ℕ} (hL : 0 < L) {x : Z4} (h : HS x) : (0 : ℝ) < x 3 / L := div_pos (by exact_mod_cast (show 0 < x 3 from h)) (by exact_mod_cast hL)

/-- A test function is at most a multiple of the weight. -/
lemma le_Fc (q : ℝ) {g : (Fin 4 → ℝ) → ℝ} (gc : Continuous g) (gs : HasCompactSupport g) (gt : tsupport g ⊆ {y | 0 < y 3}) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y, 0 < y 3 → g y ≤ c * Fc q y := by
  have co : ContinuousOn (fun y => g y / Fc q y) (tsupport g) := fun y hy => (gc.continuousAt.div (Fc_cont (gt hy)) (Fc_pos (gt hy)).ne').continuousWithinAt
  obtain ⟨c, hc⟩ := gs.isCompact.bddAbove_image co
  refine ⟨max c 0, le_max_right _ _, fun y hy => ?_⟩
  by_cases k : y ∈ tsupport g
  · exact (div_le_iff₀ (Fc_pos hy)).1 ((hc ⟨y, k, rfl⟩).trans (le_max_left _ _))
  · rw [image_eq_zero_of_notMem_tsupport k]; exact mul_nonneg (le_max_right _ _) (Fc_pos hy).le

lemma Fpc {q : ℝ} {L : ℕ} (hL : 0 < L) {x : Z4} (h : HS x) : Fc q (fun i => x i / L) * pc q (fun i => x i / L) = (L : ℝ) ^ 4 * tm q L x := by
  have p := pt3 hL h
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  have o := om_pos (y := fun i => (x i : ℝ) / L) p
  unfold Fc pc tm
  rw [two_mul, Real.rpow_add o]
  have : (L : ℝ) ^ 4 * (1 / (L : ℝ)) ^ 4 = 1 := by rw [← mul_pow, mul_one_div_cancel l.ne', one_pow]
  rw [← mul_assoc ((L : ℝ) ^ 4), this, one_mul]
  dsimp only
  set z : ℝ := (x 3 : ℝ) / L
  rw [show (z ^ 4)⁻¹ = (z ^ 3)⁻¹ * z⁻¹ by rw [← mul_inv, ← pow_succ]]
  ring

/-! ### One model in a finite set -/

section fix
variable {l mu : ℝ} (hl : 0 < l) {J : ℝ} (J0 : 0 < J) {t : ℝ} (t0 : 0 ≤ t) {V : Finset Z4} (hV : ∀ x ∈ V, HS x)

lemma phiK_ne {M2 : ℝ} {x y : Site} (h : x ≠ y) (J0 : 0 ≤ J) : phiK J M2 x y = fl J.toNNReal x y := by
  unfold phiK fl
  rw [Real.coe_toNNReal _ J0]
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
  · rw [ite_eq_right k, ite_eq_right h, ite_eq_right fun h => k ((nbr_iff x y).2 h)]

lemma phiK_eq {M2 : ℝ} {x : Site} : phiK J M2 x x = -(J * (M2 + 2) / (x 3 : ℝ) ^ 2) := by
  unfold phiK
  rw [ite_eq_right fun h => nbr_ne h rfl, ite_eq_left rfl]

lemma fl_eq {J : ℝ≥0} {x : Site} : fl J x x = 0 := by
  unfold fl; rw [ite_eq_right fun h => nbr_ne ((nbr_iff x x).2 h) rfl]

include J0

/-- The lowered mass is a nonnegative diagonal term. -/
lemma res_below (V : Finset Z4) : res (phiK J (-2 - t)) V = res (fl J.toNNReal) V + Matrix.diagonal fun x : V => J * t / ((x : Z4) 3 : ℝ) ^ 2 := by
  ext x y
  rw [Matrix.add_apply, Matrix.diagonal_apply]
  change phiK J (-2 - t) x y = fl J.toNNReal x y + _
  by_cases k : x = y
  · subst k; rw [phiK_eq, fl_eq, ite_eq_left rfl]; ring
  · rw [phiK_ne (fun h => k (Subtype.ext h)) J0.le, ite_eq_right k, add_zero]

omit J0 in
lemma var_qd (L : Spin.Law (nphi l mu)) (k : Z4 → Z4 → ℝ) (w : Z4 → ℝ) :
    ∫ σ, lin V w σ ^ 2 ∂(law L k V : Measure Cfg) = qd (Spin.G (nphi l mu) (res k V)) (fun x : V => w x) fun x : V => w x := by
  rw [law_ev L V (F := fun σ => lin V w σ ^ 2) ((lin_loc V w).pow 2).1.measurable]
  unfold lin qd
  simp only [lin_ext, Finset.coe_mem, if_true]
  exact ev_two L _ _

omit J0 in
lemma cum_q4 (L : Spin.Law (nphi l mu)) (k : Z4 → Z4 → ℝ) (w : Z4 → ℝ) :
    3 * (∫ σ, lin V w σ ^ 2 ∂(law L k V : Measure Cfg)) ^ 2 - ∫ σ, lin V w σ ^ 4 ∂(law L k V : Measure Cfg)
      = q4 (Dom.U4 (nphi l mu) (res k V)) (fun x : V => w x) (fun x : V => w x) (fun x : V => w x) fun x : V => w x := by
  rw [law_ev L V (F := fun σ => lin V w σ ^ 2) ((lin_loc V w).pow 2).1.measurable, law_ev L V (F := fun σ => lin V w σ ^ 4) ((lin_loc V w).pow 4).1.measurable]
  unfold lin q4
  simp only [lin_ext, Finset.coe_mem, if_true]
  exact cum_sum L _ _

variable {q K S θ : ℝ} {L : ℕ} (hL : 0 < L) (S0 : 0 < S)

/-- What `BD` says in finite volume. -/
def Row (l mu J q K S : ℝ) (L : ℕ) (V : Finset Z4) : Prop := ∀ y : V, ∑ x : V, Fc q (fun i => (x : Z4) i / L) * Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y ≤ K * S / (L : ℝ) ^ 4 * pc q fun i => (y : Z4) i / L

omit J0 in
include hl hV hL S0 in
/-- The quadratic form of `F₂ = ψ F / √S` and `F / √S`. -/
lemma qd_row (R : Row l mu J q K S L V) {ψ : Z4 → ℝ} (ψ0 : ∀ x, 0 ≤ ψ x) (ψ1 : ∀ x, ψ x ≤ 1) (K0 : 0 ≤ K) :
    qd (Spin.G (nphi l mu) (res (fl J.toNNReal) V)) (fun x : V => ψ x * (1 / √S * Fc q fun i => (x : Z4) i / L)) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L)
      ≤ K * ∑ x ∈ V with ψ x ≠ 0, tm q L x := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have sS : 1 / √S * (1 / √S) = 1 / S := by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt S0.le]
  rw [Dom.qd_symm (Spin.G_symm _ _)]
  unfold qd
  rw [Finset.sum_comm]
  have e : ∀ y : V, ∑ x : V, 1 / √S * Fc q (fun i => (x : Z4) i / L) * (ψ y * (1 / √S * Fc q fun i => (y : Z4) i / L)) * Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y
      = 1 / S * (ψ y * Fc q fun i => (y : Z4) i / L) * ∑ x : V, Fc q (fun i => (x : Z4) i / L) * Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y := fun y => by
    rw [Finset.mul_sum, ← sS]; exact Finset.sum_congr rfl fun x _ => by ring
  simp only [e]
  have b : ∀ y : V, 1 / S * (ψ y * Fc q fun i => (y : Z4) i / L) * ∑ x : V, Fc q (fun i => (x : Z4) i / L) * Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y ≤ if ψ y ≠ 0 then K * tm q L y else 0 := fun y => by
    have F0 := (Fc_pos (q := q) (y := fun i => (y : Z4) i / L) (pt3 hL (hV y y.2))).le
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_left (R y) (mul_nonneg (by positivity) (mul_nonneg (ψ0 _) F0))).trans ?_
      have t := Fpc (q := q) hL (hV y y.2)
      have t1 := tm_nonneg q L (hV y y.2)
      calc _ = ψ y * K * (Fc q (fun i => (y : Z4) i / L) * pc q fun i => (y : Z4) i / L) / (L : ℝ) ^ 4 := by field_simp
        _ = ψ y * (K * tm q L y) := by rw [t]; field_simp
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg K0 t1) (ψ1 _)
    · rw [not_not] at h
      rw [h]; simp
  refine (Finset.sum_le_sum fun y _ => b y).trans (le_of_eq ?_)
  rw [Finset.sum_coe_sort V fun y => if ψ y ≠ 0 then K * tm q L y else 0, ← Finset.sum_filter, Finset.mul_sum]

variable (θ0 : 0 ≤ θ) (θ1 : θ < 1) (hθ : t * (K * (S * J / (L : ℝ) ^ 6)) ≤ θ) {g : (Fin 4 → ℝ) → ℝ} (g0 : ∀ y, 0 ≤ g y) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ y, 0 < y 3 → g y ≤ c * Fc q y)

include hl t0 hV hL S0 θ0 θ1 hθ g0 c0 hc in
lemma fix_core (R : Row l mu J q K S L V) :
    qd (Spin.G (nphi l mu) (res (phiK J (-2 - t)) V)) (fun x : V => 1 / √S * g fun i => (x : Z4) i / L) (fun x : V => 1 / √S * g fun i => (x : Z4) i / L)
      ≤ c ^ 2 / (1 - θ) * qd (Spin.G (nphi l mu) (res (fl J.toNNReal) V)) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) ∧
    q4 (Dom.U4 (nphi l mu) (res (phiK J (-2 - t)) V)) (fun x : V => 1 / √S * g fun i => (x : Z4) i / L) (fun x : V => 1 / √S * g fun i => (x : Z4) i / L) (fun x : V => 1 / √S * g fun i => (x : Z4) i / L) (fun x : V => 1 / √S * g fun i => (x : Z4) i / L)
      ≤ (c / (1 - θ)) ^ 4 * q4 (Dom.U4 (nphi l mu) (res (fl J.toNNReal) V)) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have s0 : 0 < 1 / √S := by positivity
  rw [res_below J0]
  refine bf_fin hl (A := res (fl J.toNNReal) V) (fun x y => fl_nonneg _ _) (fun x y => fl_symm _ _) (v := fun x : V => J * t / ((x : Z4) 3 : ℝ) ^ 2) (fun x => by positivity)
    (F := fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) (fun x => mul_pos s0 (Fc_pos (pt3 hL (hV x x.2)))) θ0 θ1 (fun y => ?_)
    (fun x => mul_nonneg s0.le (g0 _)) c0 fun x => ?_
  · have p := pt3 hL (hV y y.2)
    have y0 : (0 : ℝ) < (y : Z4) 3 := by exact_mod_cast (show 0 < (y : Z4) 3 from hV y y.2)
    have e : ∑ x : V, 1 / √S * Fc q (fun i => (x : Z4) i / L) * (Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y * (J * t / ((y : Z4) 3 : ℝ) ^ 2))
        = 1 / √S * (J * t / ((y : Z4) 3 : ℝ) ^ 2) * ∑ x : V, Fc q (fun i => (x : Z4) i / L) * Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (R y) (by positivity)).trans ?_
    have e2 : 1 / √S * (J * t / ((y : Z4) 3 : ℝ) ^ 2) * (K * S / (L : ℝ) ^ 4 * pc q fun i => (y : Z4) i / L) = t * (K * (S * J / (L : ℝ) ^ 6)) * (1 / √S * Fc q fun i => (y : Z4) i / L) := by
      unfold pc Fc
      dsimp only
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_right hθ (mul_nonneg s0.le (Fc_pos p).le)
  · have := mul_le_mul_of_nonneg_left (hc (fun i => (x : Z4) i / L) (pt3 hL (hV x x.2))) s0.le
    linarith

include hl t0 hV hL S0 θ0 θ1 hθ g0 c0 hc in
/-- **The variance in finite volume.** -/
theorem fix_var (R : Row l mu J q K S L V) (K0 : 0 ≤ K) {M : ℝ} (hM : ∀ V : Finset Z4, (∀ x ∈ V, 0 < x 3) → ∑ x ∈ V, tm q L x ≤ M) (Lw : Spin.Law (nphi l mu)) :
    ∫ σ, lin V (fun x => 1 / √S * g fun i => x i / L) σ ^ 2 ∂(law Lw (phiK J (-2 - t)) V : Measure Cfg) ≤ c ^ 2 / (1 - θ) * (K * M) := by
  rw [var_qd]
  refine (fix_core hl J0 t0 hV hL S0 θ0 θ1 hθ g0 c0 hc R).1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (by linarith)))
  have := qd_row hl hV hL S0 R (ψ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) K0
  simp only [one_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_left (hM _ fun x hx => hV x (Finset.mem_filter.1 hx).1) K0)

include hl t0 hV hL S0 θ0 θ1 hθ g0 c0 hc in
/-- **The fourth cumulant in finite volume**: the part of the weight in a compact set, and an error. -/
theorem fix_cum (R : Row l mu J q K S L V) (K0 : 0 ≤ K) {M ε : ℝ} (hM : ∀ V : Finset Z4, (∀ x ∈ V, 0 < x 3) → ∑ x ∈ V, tm q L x ≤ M) (M0 : 0 ≤ M) {Q : Set (Fin 4 → ℝ)}
    (hε : ∀ V : Finset Z4, (∀ x ∈ V, 0 < x 3) → (∀ x ∈ V, (fun i => (x i : ℝ) / L) ∉ Q) → ∑ x ∈ V, tm q L x ≤ ε) {χ : (Fin 4 → ℝ) → ℝ} (χ0 : ∀ y, 0 ≤ χ y) (χ1 : ∀ y, χ y ≤ 1)
    (χQ : ∀ y ∈ Q, χ y = 1) (Lw : Spin.Law (nphi l mu)) :
    3 * (∫ σ, lin V (fun x => 1 / √S * g fun i => x i / L) σ ^ 2 ∂(law Lw (phiK J (-2 - t)) V : Measure Cfg)) ^ 2 - ∫ σ, lin V (fun x => 1 / √S * g fun i => x i / L) σ ^ 4 ∂(law Lw (phiK J (-2 - t)) V : Measure Cfg)
      ≤ (c / (1 - θ)) ^ 4 * (3 * (∫ σ, lin V (fun x => 1 / √S * (χ (fun i => x i / L) * Fc q fun i => x i / L)) σ ^ 2 ∂(law Lw (fl J.toNNReal) V : Measure Cfg)) ^ 2
        - ∫ σ, lin V (fun x => 1 / √S * (χ (fun i => x i / L) * Fc q fun i => x i / L)) σ ^ 4 ∂(law Lw (fl J.toNNReal) V : Measure Cfg) + 8 * (K * ε * (K * M))) := by
  have s0 : 0 < 1 / √S := by positivity
  rw [cum_q4, cum_q4]
  have d0 : 0 ≤ c / (1 - θ) := div_nonneg c0 (by linarith)
  refine (fix_core hl J0 t0 hV hL S0 θ0 θ1 hθ g0 c0 hc R).2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg d0 4))
  have F0 : ∀ x : V, 0 ≤ Fc q (fun i => (x : Z4) i / L) := fun x => (Fc_pos (pt3 hL (hV x x.2))).le
  refine (cum_split hl (fun x y => fl_nonneg _ _) (F₁ := fun x : V => 1 / √S * (χ (fun i => (x : Z4) i / L) * Fc q fun i => (x : Z4) i / L))
    (F₂ := fun x : V => (1 - χ fun i => (x : Z4) i / L) * (1 / √S * Fc q fun i => (x : Z4) i / L)) (fun x => mul_nonneg s0.le (mul_nonneg (χ0 _) (F0 x)))
    (fun x => mul_nonneg (by linarith [χ1 fun i => ((x : Z4) i : ℝ) / L]) (mul_nonneg s0.le (F0 x))) fun x => by ring).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have a := qd_row hl hV hL S0 R (ψ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) K0
  simp only [one_mul] at a
  have a' := a.trans (mul_le_mul_of_nonneg_left (hM _ fun x hx => hV x (Finset.mem_filter.1 hx).1) K0)
  have b := qd_row hl hV hL S0 R (ψ := fun x => 1 - χ fun i => (x i : ℝ) / L) (fun x => by linarith [χ1 fun i => (x i : ℝ) / L]) (fun x => by linarith [χ0 fun i => (x i : ℝ) / L]) K0
  have b' := b.trans (mul_le_mul_of_nonneg_left (hε _ (fun x hx => hV x (Finset.mem_filter.1 hx).1) fun x hx k => (Finset.mem_filter.1 hx).2 (by rw [χQ _ k, sub_self])) K0)
  have G0 : ∀ x y, 0 ≤ Spin.G (nphi l mu) (res (fl J.toNNReal) V) x y := Spin.G_nonneg Lw fun x y => fl_nonneg _ _
  have q0 : 0 ≤ qd (Spin.G (nphi l mu) (res (fl J.toNNReal) V)) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) (fun x : V => 1 / √S * Fc q fun i => (x : Z4) i / L) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (mul_nonneg s0.le (F0 x)) (mul_nonneg s0.le (F0 y))) (G0 x y)
  have e0 : 0 ≤ K * ε := mul_nonneg K0 (by simpa using hε ∅ (by simp) (by simp))
  exact mul_le_mul b' a' q0 e0

end fix

/-! ### Infinite volume -/

/-- The couplings after the shift of the single-spin law. -/
noncomputable def ks (J t : ℝ) (x y : Site) : ℝ := phiK J (-2 - t) x y + if x = y then -(J * t) else 0

lemma ks_below {J t : ℝ} (J0 : 0 < J) (t0 : 0 ≤ t) : Below J.toNNReal (ks J t) HS := by
  have ne : ∀ {x y : Site}, x ≠ y → ks J t x y = fl J.toNNReal x y := fun {x y} h => by unfold ks; rw [ite_eq_right h, add_zero, phiK_ne h J0.le]
  refine ⟨fun x y _ _ h => by rw [ne h]; exact fl_nonneg _ _, fun x y hx _ => ?_, fun x y _ _ => ?_⟩
  · by_cases h : x = y
    · subst h
      unfold ks
      rw [ite_eq_left rfl, phiK_eq, fl_eq]
      have x1 : (1 : ℝ) ≤ x 3 := by exact_mod_cast (show 0 < x 3 from hx)
      have : J * t / (x 3 : ℝ) ^ 2 ≤ J * t := div_le_self (by positivity) (one_le_pow₀ x1)
      have e : -(J * (-2 - t + 2) / (x 3 : ℝ) ^ 2) = J * t / (x 3 : ℝ) ^ 2 := by ring
      linarith
    · exact (ne h).le
  · by_cases h : x = y
    · subst h; rfl
    · rw [ne h, ne (Ne.symm h)]; exact fl_symm _ _

/-- The two descriptions give the same laws. -/
lemma law_shift {l : ℝ} (hl : 0 < l) (mu J t : ℝ) (V : Finset Z4) :
    law (nphi_law (mu := mu) hl) (phiK J (-2 - t)) V = law (nphi_law (mu := mu + -(J * t)) hl) (ks J t) V := by
  have a := (law (nphi_law (mu := mu) hl) (phiK J (-2 - t)) V).2
  have b := (law (nphi_law (mu := mu + -(J * t)) hl) (ks J t) V).2
  refine Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_)
  change ∫ σ, F σ ∂(law _ _ V : Measure Cfg) = ∫ σ, F σ ∂(law _ _ V : Measure Cfg)
  rw [law_ev _ V F.continuous.measurable, law_ev _ V F.continuous.measurable, phi_shift hl mu (-(J * t))]
  congr 1
  ext x y
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  change phiK J (-2 - t) x y + _ = phiK J (-2 - t) x y + _
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun k => h (Subtype.ext k)]; simp

section one
variable {l b J t : ℝ} (hl : 0 < l) (J0 : 0 < J) (t0 : 0 ≤ t) {σ : ProbabilityMeasure (Site → ℝ)}

include hl in
lemma ads_law {k : Site → Site → ℝ} (h : AdsState (phiSpin l b) k σ) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun i => law (nphi_law (mu := 2 * b) hl) k (half (m i))) atTop (𝓝 σ) := by
  obtain ⟨m, hm, st⟩ := h
  exact ⟨m, hm, (lim_iff (nice_phi hl (2 * b)) (good_phi hl b).same).2 st⟩

/-- The state in terms of the shifted law. -/
lemma below_lim (h : AdsState (phiSpin l b) (phiK J (-2 - t)) σ) : IsLim (nice_phi hl (2 * b + -(J * t))).law (ks J t) HS σ := by
  obtain ⟨m, hm, st⟩ := ads_law hl h
  exact ⟨_, exh_half hm, by simpa only [law_shift hl] using st⟩

include J0 t0 in
/-- Averages of local functions are limits. -/
lemma below_loc (h : AdsState (phiSpin l b) (phiK J (-2 - t)) σ) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ {s : Finset Z4} {F : Cfg → ℝ}, Loc s F →
    Tendsto (fun i => ∫ φ, F φ ∂(law (nphi_law (mu := 2 * b) hl) (phiK J (-2 - t)) (half (m i)) : Measure Cfg)) atTop (𝓝 (∫ φ, F φ ∂(σ : Measure Cfg))) := by
  obtain ⟨m, hm, st⟩ := ads_law hl h
  refine ⟨m, hm, fun {s F} hF => ?_⟩
  simp only [law_shift hl] at st ⊢
  exact (lim_loc (nice_phi hl _) (ks_below J0 t0) (Dom.bdd_phi hl _ _) (exh_half hm) st hF).2

/-- The couplings at `M² = -2` are the flat ones. -/
lemma phiK_flat (J0 : 0 ≤ J) : phiK J (-2) = fl J.toNNReal := by
  ext x y
  by_cases h : x = y
  · subst h; rw [phiK_eq, fl_eq]; simp
  · exact phiK_ne h J0

include hl J0 in
/-- The two-point function in finite volume is at most that of the state. -/
lemma G_le_conf {τ : ProbabilityMeasure (Site → ℝ)} (h : AdsState (phiSpin l b) (phiK J (-2)) τ) {V : Finset Z4} (hV : ∀ x ∈ V, HS x) (x y : V) :
    Spin.G (nphi l (2 * b)) (res (fl J.toNNReal) V) x y ≤ ∫ φ, φ y * φ x ∂(τ : Measure Cfg) := by
  classical
  have N := nice_phi hl (2 * b)
  obtain ⟨m, hm, st⟩ := ads_law hl h
  rw [phiK_flat J0.le] at st
  have B : Below J.toNNReal (fl J.toNNReal) HS := ⟨fun x y _ _ _ => fl_nonneg x y, fun _ _ _ _ => le_rfl, fun x y _ _ => fl_symm x y⟩
  have lo : Loc V fun φ : Cfg => φ y * φ x := by
    have a := (lin_loc V (Pi.single (y : Z4) 1)).mul (lin_loc V (Pi.single (x : Z4) 1))
    refine (congrArg (Loc V) (funext fun φ => ?_)).mp a
    simp [lin, Pi.single_apply]
  refine ge_of_tendsto (lim_loc N B (Dom.bdd_phi hl _ _) (exh_half hm) st lo).2 (((exh_half hm).sub hV).mono fun i hi => ?_)
  rw [law_ev N.law _ lo.1.measurable, ← gV_in x.2 y.2]
  refine (Spin.gV_mono N.law fl_nonneg hi _ _).trans (le_of_eq ?_)
  rw [gV_in (hi x.2) (hi y.2), Spin.G_symm]
  unfold Spin.G
  congr 1; ext φ
  rw [ext_in φ ⟨y, hi y.2⟩, ext_in φ ⟨x, hi x.2⟩]

end one

/-- The smeared field as a sum over a set that contains the support. -/
lemma TT_V {f : (Fin 4 → ℝ) → ℝ} {L : ℕ} {V : Finset Z4} (h : ∀ x : Z4, f (fun i => x i / L) ≠ 0 → x ∈ V) (S : ℝ) : TT S L f = lin V fun x => 1 / √S * f fun i => x i / L := by
  ext σ
  unfold TT lin
  rw [tsum_eq_sum (s := V) fun x hx => by rw [not_not.1 fun k => hx (h x k), zero_mul], Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma half_supp {f : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport f) (ft : tsupport f ⊆ {y | 0 < y 3}) {L : ℕ} (hL : 0 < L) : ∃ n₀, ∀ n, n₀ ≤ n → ∀ x : Z4, f (fun i => x i / L) ≠ 0 → x ∈ half n := by
  obtain ⟨R, hR⟩ := supp_cube hs
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨R * L, fun n hn x hx => mem_half.2 ⟨zb_mono hn (mem_zb.2 (Current.nrm_le.2 fun i => ?_)), ?_⟩⟩
  · have := hR _ hx i
    rw [abs_div, abs_of_pos l, div_le_iff₀ l] at this
    have : |x i| ≤ ((R * L : ℕ) : ℤ) := by push_cast; exact_mod_cast this
    rw [Int.abs_eq_natAbs] at this
    omega
  · have p : (0 : ℝ) < x 3 / L := ft (subset_tsupport f hx)
    have : (0 : ℝ) < x 3 := by rwa [lt_div_iff₀ l, zero_mul] at p
    exact_mod_cast this

/-! ### The size of the flat field -/

section size
variable {l b J : ℝ} (hl : 0 < l) (hJ : AtMostCritical (phiSpin l b) J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State (phiSpin l b) J μ)

include hJ hμ in
lemma flat_lim : IsLim (nice_phi hl (2 * b)).law (fl J.toNNReal) (fun _ => True) μ := by
  obtain ⟨m, hm, st⟩ := hμ
  refine ⟨_, exh_cube hm, (lim_iff (nice_phi hl (2 * b)) (good_phi hl b).same).2 fun F => ?_⟩
  simpa only [flat_K (phiSpin l b) hJ.1.le] using st F

/-- `s L⁶ / J = L⁴ ∑ ⟨φ_0 φ_v⟩`. -/
noncomputable def SS' (J : ℝ) (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) : ℝ := sizeS J μ L * (L : ℝ) ^ 6 / J

include hl hJ hμ in
lemma SS_eq {L : ℕ} (hL : 0 < L) : SS' J μ L = (L : ℝ) ^ 4 * ∑ v ∈ (cube L).filter fun v => ∑ i, (v i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2, GJ (nphi l (2 * b)) J.toNNReal v := by
  classical
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have J0 := hJ.1
  have e : ∀ v : Site, ∫ φ, φ 0 * φ v ∂(μ : Measure (Site → ℝ)) = GJ (nphi l (2 * b)) J.toNNReal v := fun v => by
    have := flat_two2 (nice_phi hl (2 * b)) (fin_phi hl _ _) (Dom.bdd_phi hl _ _) (flat_lim hl hJ hμ) {v, 0} (Pi.single v 1) (Pi.single 0 1)
    simp only [lin, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true, mul_ite, mul_one, mul_zero, sub_zero] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun φ => mul_comm _ _)
  unfold SS' sizeS
  simp only [e]
  rw [← Finset.mul_sum]
  field_simp

include hl hJ hμ in
/-- The two normalisations. -/
lemma sig_SS {L : ℕ} (hL : 8 ≤ L) : 0 < Sig μ L ∧ Sig μ L ≤ 81 * 36 * cSl * SS' J μ L := by
  have g := good_phi hl b
  have g2 := good2_phi hl b
  have L0 : 0 < L := by omega
  have l0 : (0 : ℝ) < L := by exact_mod_cast L0
  refine ⟨g2.pos J L μ hJ hμ hL, (sig_up g g2 hJ hμ (by omega)).trans ?_⟩
  rw [SS_eq hl hJ hμ L0]
  have sl := slide_le (nphi_law hl) (GS.lieb_phi hl (2 * b)) (fin_phi hl _) (Flat.bdd_phi hl _) (crit_phi_le hl b hJ) (L / 2) (2 * L) (by omega) (by omega)
  set G := GJ (nphi l (2 * b)) J.toNNReal with hG
  have G0 : ∀ v, 0 ≤ G v := fun v => ENNReal.toReal_nonneg
  set X := ∑ v ∈ (cube L).filter fun v => ∑ i, (v i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2, G v with hX
  have h2 : 2 * ((L / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (L / 2) ≤ L)
  have h3 : (L : ℝ) ≤ 3 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 3 * (L / 2))
  have h0 : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) := by linarith
  have a : chiB G (L / 2) ≤ X := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => Finset.mem_filter.2 ⟨zb_mono (by omega) hv, ?_⟩) fun v _ _ => G0 v
    have : ∀ i, (v i : ℝ) ^ 2 ≤ ((L / 2 : ℕ) : ℝ) ^ 2 := fun i => by
      have := (Current.le_nrm v i).trans (mem_zb.1 hv)
      have k : |v i| ≤ ((L / 2 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast this
      have k' : |(v i : ℝ)| ≤ ((L / 2 : ℕ) : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 k
        rwa [Int.cast_abs, Int.cast_natCast] at this
      rw [← sq_abs (v i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) k' 2
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith
  have X0 : 0 ≤ X := Finset.sum_nonneg fun v _ => G0 v
  have c0 := cSl_pos
  rw [div_le_iff₀ (by positivity)] at sl
  have q : ((2 * L : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ) ^ 2 ≤ 36 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  have b1 : chiB G (2 * L) ≤ cSl * X * 36 := by
    refine sl.trans ?_
    calc _ = cSl * chiB G (L / 2) * (((2 * L : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ cSl * X * 36 := mul_le_mul (mul_le_mul_of_nonneg_left a c0.le) q (by positivity) (by positivity)
  calc _ ≤ 81 * (L : ℝ) ^ 4 * (cSl * X * 36) := mul_le_mul_of_nonneg_left b1 (by positivity)
    _ = _ := by ring

end size

/-- A larger normalisation is also possible. -/
lemma flat_scale {μ : ℕ → ProbabilityMeasure Cfg} {S S' : ℕ → ℝ} {L : ℕ → ℕ} (h : FlatIn μ S L) {c : ℝ} (hc : 0 < c) (hS : ∀ᶠ n in atTop, 0 < S n ∧ S n ≤ c * S' n) : FlatIn μ S' L := by
  intro g gc gs g0
  obtain ⟨⟨K, hK⟩, hz⟩ := h g gc gs g0
  have e : ∀ n, 0 < S n → 0 < S' n → ∀ σ, TT (S' n) (L n) g σ ^ 2 = S n / S' n * TT (S n) (L n) g σ ^ 2 := fun n a b σ => by
    unfold TT
    rw [div_pow, div_pow, Real.sq_sqrt a.le, Real.sq_sqrt b.le]; field_simp
  have key : ∀ᶠ n in atTop, (∫ σ, TT (S' n) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) = S n / S' n * ∫ σ, TT (S n) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ∧
      (∫ σ, TT (S' n) (L n) g σ ^ 4 ∂(μ n : Measure Cfg) = (S n / S' n) ^ 2 * ∫ σ, TT (S n) (L n) g σ ^ 4 ∂(μ n : Measure Cfg)) ∧ 0 ≤ S n / S' n ∧ S n / S' n ≤ c := by
    filter_upwards [hS] with n ⟨a, b⟩
    have b' : 0 < S' n := pos_of_mul_pos_right (a.trans_le b) hc.le
    refine ⟨?_, ?_, by positivity, (div_le_iff₀ b').2 b⟩
    · rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun σ => e n a b' σ)
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [show ∀ r : ℝ, r ^ 4 = (r ^ 2) ^ 2 from fun r => by ring, e n a b' σ]; ring
  constructor
  · refine ⟨c * K, ?_⟩
    filter_upwards [hK, key] with n a ⟨b, _, d, e⟩
    rw [b]
    exact mul_le_mul e a (integral_nonneg fun _ => sq_nonneg _) hc.le
  · have z := (hz.abs).const_mul (c ^ 2)
    rw [abs_zero, mul_zero] at z
    refine squeeze_zero_norm' ?_ z
    filter_upwards [key] with n ⟨b, d, e, f⟩
    rw [b, d, Real.norm_eq_abs]
    rw [show ∀ r A B : ℝ, 3 * (r * A) ^ 2 - r ^ 2 * B = r ^ 2 * (3 * A ^ 2 - B) from fun r A B => by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e f 2) (abs_nonneg _)

/-- The fourth cumulant grows with the volume. -/
lemma flat_cum_le {ρ : Measure ℝ} (N : Nice ρ) {J : ℝ≥0} {M : ℝ} (hM : Bdd ρ J M) {μ : ProbabilityMeasure Cfg} (hμ : IsLim N.law (fl J) (fun _ => True) μ) (V : Finset Z4) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) :
    3 * (∫ σ, lin V w σ ^ 2 ∂(law N.law (fl J) V : Measure Cfg)) ^ 2 - ∫ σ, lin V w σ ^ 4 ∂(law N.law (fl J) V : Measure Cfg)
      ≤ 3 * (∫ σ, lin V w σ ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, lin V w σ ^ 4 ∂(μ : Measure Cfg) := by
  obtain ⟨W, hW, lμ⟩ := hμ
  have b2 := (lim_loc N (below_fl J) hM hW lμ ((lin_loc V w).pow 2)).2
  have b4 := (lim_loc N (below_fl J) hM hW lμ ((lin_loc V w).pow 4)).2
  refine ge_of_tendsto (((b2.pow 2).const_mul 3).sub b4) ((hW.sub (s := V) fun _ _ => trivial).mono fun j hj => ?_)
  exact (comp_law N (below_fl J) (fun _ _ => trivial) hj Finset.Subset.rfl w0).2.1

/-! ### The theorem -/

section seq
variable {l b J t : ℕ → ℝ} {L : ℕ → ℕ} {μ τ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqBelow l b J t L μ τ σ) {K q θ : ℝ} (hq : 3 / 2 < q) (bd : BD J L μ τ K q)
  (θ1 : θ < 1) (hθ : ∀ᶠ n in atTop, t n * (K * sizeS (J n) (μ n) (L n)) ≤ θ)
include s bd hθ

/-- The hypotheses in the form used here. -/
lemma ev_row : 0 ≤ K ∧ ∀ᶠ n in atTop, 0 < L n ∧ 0 < SS' (J n) (μ n) (L n) ∧ t n * (K * (SS' (J n) (μ n) (L n) * J n / (L n : ℝ) ^ 6)) ≤ max θ 0 ∧
    ∀ V : Finset Z4, (∀ x ∈ V, HS x) → Row (l n) (2 * b n) (J n) q K (SS' (J n) (μ n) (L n)) (L n) V := by
  have c0 := cSl_pos
  have pos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < SS' (J n) (μ n) (L n) := by
    filter_upwards [s.scale.eventually_ge_atTop 8] with n hn
    obtain ⟨a, b⟩ := sig_SS (s.quartic n) (s.crit n) (s.flat n) hn
    exact ⟨by omega, pos_of_mul_pos_right (a.trans_le b) (by positivity)⟩
  have eS : ∀ n, 0 < L n → SS' (J n) (μ n) (L n) * J n / (L n : ℝ) ^ 6 = sizeS (J n) (μ n) (L n) := fun n h => by
    have l0 : (0 : ℝ) < L n := by exact_mod_cast h
    have := (s.crit n).1
    unfold SS'; field_simp
  constructor
  · obtain ⟨n, ⟨L0, S0⟩, B⟩ := (pos.and bd).exists
    have e0 : HS (Pi.single 3 1) := by unfold HS; simp
    have l0 : (0 : ℝ) < L n := by exact_mod_cast L0
    have z := B (Pi.single 3 1) e0 ∅ (by simp)
    rw [Finset.sum_empty, mul_zero, mul_assoc] at z
    have p := pc_pos (q := q) (y := fun i => ((Pi.single 3 1 : Z4) i : ℝ) / L n) (pt3 L0 e0)
    have sz : 0 < sizeS (J n) (μ n) (L n) := by rw [← eS n L0]; have := (s.crit n).1; positivity
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left z p) sz
  · filter_upwards [pos, bd, hθ] with n ⟨L0, S0⟩ B hT
    refine ⟨L0, S0, by rw [eS n L0]; exact hT.trans (le_max_left _ _), fun V hV y => ?_⟩
    have l0 : (0 : ℝ) < L n := by exact_mod_cast L0
    have J0 := (s.crit n).1
    have z := B y (hV y y.2) V hV
    have a : ∑ x : V, Fc q (fun i => (x : Z4) i / L n) * Spin.G (nphi (l n) (2 * b n)) (res (fl (J n).toNNReal) V) x y
        ≤ ∑ x : V, Fc q (fun i => (x : Z4) i / L n) * ∫ φ, φ y * φ x ∂(τ n : Measure Cfg) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (G_le_conf (s.quartic n) J0 (s.conf n) hV x y) (Fc_pos (q := q) (y := fun i => (x : Z4) i / L n) (pt3 L0 (hV x x.2))).le
    refine a.trans ?_
    rw [Finset.sum_coe_sort V fun x => Fc q (fun i => x i / L n) * ∫ φ, φ y * φ x ∂(τ n : Measure Cfg)]
    set X := ∑ x ∈ V, Fc q (fun i => x i / L n) * ∫ φ, φ y * φ x ∂(τ n : Measure Cfg) with hX
    have e : (1 / (L n : ℝ)) ^ 4 * ∑ x ∈ V, (J n * (L n : ℝ) ^ 2 * ∫ φ, φ y * φ x ∂(τ n : Measure (Site → ℝ))) * ((x 3 / L n : ℝ) ^ 3)⁻¹ * omg (fun i => x i / L n) ^ q
        = J n / (L n : ℝ) ^ 2 * X := by
      rw [hX, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = J n / (L n : ℝ) ^ 2 * (((x 3 / L n : ℝ) ^ 3)⁻¹ * omg (fun i => x i / L n) ^ q * _)
      field_simp
    rw [e, ← eS n L0] at z
    have z' : J n / (L n : ℝ) ^ 2 * X ≤ K * (SS' (J n) (μ n) (L n) * J n / (L n : ℝ) ^ 6) * pc q fun i => (y : Z4) i / L n := by
      refine z.trans (le_of_eq ?_)
      rw [mul_assoc]; rfl
    have z2 := mul_le_mul_of_nonneg_left z' (by positivity : 0 ≤ (L n : ℝ) ^ 2 / J n)
    refine le_of_eq_of_le ?_ (z2.trans (le_of_eq ?_)) <;> field_simp

include hq θ1

/-- **The bounds in the limit.** -/
theorem dom_in {f : (Fin 4 → ℝ) → ℝ} (ft : tsupport f ⊆ {y | 0 < y 3}) : DomIn f σ (fun n => SS' (J n) (μ n) (L n)) L := by
  intro g gc gs g0 gf
  obtain ⟨K0, ev⟩ := ev_row s bd hθ
  have gt : tsupport g ⊆ {y | 0 < y 3} := (closure_mono fun y hy => gf y hy).trans ft
  obtain ⟨c, c0, hc⟩ := le_Fc q gc gs gt
  obtain ⟨M, M0, hM⟩ := hs_sum hq
  have m0 : (0 : ℝ) ≤ max θ 0 := le_max_right _ _
  have m1 : max θ 0 < 1 := max_lt θ1 one_pos
  have N := fun n => nice_phi (s.quartic n) (2 * b n)
  have FI : FlatIn μ (fun n => SS' (J n) (μ n) (L n)) L := by
    have c0 := cSl_pos
    refine flat_scale (S := fun n => Sig (μ n) (L n)) (flatIn_of N (fun n => Dom.bdd_phi (s.quartic n) _ _) (fun n => flat_lim (s.quartic n) (s.crit n) (s.flat n)) s.scale
      (flat_phi_seqL s.quartic s.crit s.scale s.flat)) (c := 81 * 36 * cSl) (by positivity) ?_
    filter_upwards [s.scale.eventually_ge_atTop 8] with n hn
    exact sig_SS (s.quartic n) (s.crit n) (s.flat n) hn
  constructor
  · refine ⟨c ^ 2 / (1 - max θ 0) * (K * M), ?_⟩
    filter_upwards [ev] with n ⟨L0, S0, hT, R⟩
    obtain ⟨n₀, hn₀⟩ := half_supp gs gt L0
    obtain ⟨m, hm, lim⟩ := below_loc (s.quartic n) (s.crit n).1 (s.offset n) (s.below n)
    have T := fun i (hi : n₀ ≤ i) => TT_V (hn₀ i hi) (SS' (J n) (μ n) (L n))
    have lc : Loc (half n₀) fun φ : Cfg => TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 2 := by rw [T n₀ le_rfl]; exact (lin_loc _ _).pow 2
    refine le_of_tendsto (lim lc) ((hm.eventually_ge_atTop n₀).mono fun i hi => ?_)
    rw [T _ hi]
    have hV : ∀ x ∈ half (m i), HS x := fun x hx => (mem_half.1 hx).2
    exact fix_var (s.quartic n) (s.crit n).1 (s.offset n) hV L0 S0 m0 m1 hT g0 c0 hc (R _ hV) K0 (hM _ L0) _
  · -- Newman's inequality
    have lo : ∀ᶠ n in atTop, 0 ≤ 3 * (∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 2 ∂(σ n : Measure Cfg)) ^ 2 - ∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 4 ∂(σ n : Measure Cfg) := by
      filter_upwards [ev] with n ⟨L0, S0, _, _⟩
      obtain ⟨n₀, hn₀⟩ := half_supp gs gt L0
      rw [TT_V (hn₀ n₀ le_rfl)]
      have N' := nice_phi (s.quartic n) (2 * b n + -(J n * t n))
      have B' := Dom.bdd_phi (s.quartic n) (2 * b n + -(J n * t n)) (J n).toNNReal
      obtain ⟨μ', φ, hφ, h⟩ := exists_lim N' (below_fl (J n).toNNReal) B' (V := cube) fun _ _ _ => trivial
      obtain ⟨-, -, a, d⟩ := cmp N' (ks_below (s.crit n).1 (s.offset n)) B' (below_lim (s.quartic n) (s.below n)) ⟨_, exh_cube hφ.tendsto_atTop, h⟩ (s := half n₀) (fun x hx => (mem_half.1 hx).2)
        (w := fun x => 1 / √(SS' (J n) (μ n) (L n)) * g fun i => x i / L n) fun x => mul_nonneg (by positivity) (g0 _)
      unfold lin
      linarith
    refine tendsto_order.2 ⟨fun a ha => lo.mono fun n hn => ha.trans_le hn, fun δ δ0 => ?_⟩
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
    have small := (FI _ hcon hcs h0).2.const_mul A
    rw [mul_zero] at small
    filter_upwards [ev, small.eventually_lt_const (half_pos δ0)] with n ⟨L0, S0, hT, R⟩ sm
    obtain ⟨n₀, hn₀⟩ := half_supp gs gt L0
    obtain ⟨n₁, hn₁⟩ := half_supp hcs (fun y hy => tp y hy) L0
    obtain ⟨m, hm, lim⟩ := below_loc (s.quartic n) (s.crit n).1 (s.offset n) (s.below n)
    have T := fun i (hi : n₀ ≤ i) => TT_V (hn₀ i hi) (SS' (J n) (μ n) (L n))
    have l2 : Loc (half n₀) fun φ : Cfg => TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 2 := by rw [T n₀ le_rfl]; exact (lin_loc _ _).pow 2
    have l4 : Loc (half n₀) fun φ : Cfg => TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 4 := by rw [T n₀ le_rfl]; exact (lin_loc _ _).pow 4
    have key : 3 * (∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 2 ∂(σ n : Measure Cfg)) ^ 2 - ∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) g φ ^ 4 ∂(σ n : Measure Cfg)
        ≤ A * (3 * (∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) (fun y => χ y * Fc q y) φ ^ 2 ∂(μ n : Measure Cfg)) ^ 2
          - ∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) (fun y => χ y * Fc q y) φ ^ 4 ∂(μ n : Measure Cfg) + 8 * (K * ε * (K * M))) := by
      refine le_of_tendsto ((((lim l2).pow 2).const_mul 3).sub (lim l4)) ?_
      filter_upwards [hm.eventually_ge_atTop n₀, hm.eventually_ge_atTop n₁] with i hi hi'
      rw [T _ hi, TT_V (hn₁ _ hi')]
      have hV : ∀ x ∈ half (m i), HS x := fun x hx => (mem_half.1 hx).2
      refine (fix_cum (s.quartic n) (s.crit n).1 (s.offset n) hV L0 S0 m0 m1 hT g0 c0 hc (R _ hV) K0 (hM _ L0) M0 (hQ _ L0) (fun y => (χ1 y).1) (fun y => (χ1 y).2) (fun y hy => χQ hy) _).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) A0
      exact flat_cum_le (N n) (Dom.bdd_phi (s.quartic n) _ _) (flat_lim (s.quartic n) (s.crit n) (s.flat n)) _ fun x => mul_nonneg (by positivity) (h0 _)
    refine key.trans_lt ?_
    have e2 : A * (8 * (K * ε * (K * M))) ≤ δ / 4 := by
      have : A * (8 * (K * ε * (K * M))) = (A * 8 * K * K * M) / (A * 8 * K * K * M + 1) * (δ / 4) := by rw [hε]; field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one den).2 (by linarith))
    rw [mul_add]
    linarith

/-- The statement for one test function. -/
theorem near_bf {F : (Fin 4 → ℝ) → ℝ} (Fc : Continuous F) (Fs : HasCompactSupport F) (Ft : tsupport F ⊆ {y | 0 < y 3}) :
    (∃ C, ∀ᶠ n in atTop, ∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) F φ ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TT (SS' (J n) (μ n) (L n)) (L n) F φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TT (SS' (J n) (μ n) (L n)) (L n) F φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have N := fun n => nice_phi (s.quartic n) (2 * b n + -(J n * t n))
  have B := fun n => Dom.bdd_phi (s.quartic n) (2 * b n + -(J n * t n)) (J n).toNNReal
  have fm : ∀ n, ∃ μ', IsLim (N n).law (fl (J n).toNNReal) (fun _ => True) μ' := fun n => by
    obtain ⟨μ', φ, hφ, h⟩ := exists_lim (N n) (below_fl (J n).toNNReal) (B n) (V := cube) fun _ _ _ => trivial
    exact ⟨μ', _, exh_cube hφ.tendsto_atTop, h⟩
  choose μ' hμ' using fm
  refine gauss_dom N (fun n => ks_below (s.crit n).1 (s.offset n)) B (fun n => below_lim (s.quartic n) (s.below n)) hμ' s.scale (dom_in s hq bd θ1 hθ Ft) Fc Fs fun n hn x hx => ?_
  have p : (0 : ℝ) < x 3 / L n := Ft (subset_tsupport F hx)
  have l0 : (0 : ℝ) < L n := by exact_mod_cast hn
  have : (0 : ℝ) < x 3 := by rwa [lt_div_iff₀ l0, zero_mul] at p
  exact_mod_cast this

end seq

/-! ### The normalisation of the statement -/

lemma chiS_TT {J : ℝ} (J0 : 0 < J) (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : chiS J (sizeS J μ L) L f φ = TT (SS' J μ L) L f φ := by
  unfold chiS TT SS'
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; simp
  have l0 : (0 : ℝ) < L := by exact_mod_cast h
  have e : ∑' x : Site, f (fun i => x i / L) * (√J * L * φ x) = √J * L * ∑' x : Site, f (fun i => x i / L) * φ x := by
    rw [← tsum_mul_left]; exact tsum_congr fun x => by ring
  have r : √(sizeS J μ L * (L : ℝ) ^ 6 / J) = √(sizeS J μ L) * ((L : ℝ) ^ 3 / √J) := by
    rw [mul_div_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_div (by positivity), show (L : ℝ) ^ 6 = ((L : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have j : 0 < √J := Real.sqrt_pos.2 J0
  rw [e, r]
  field_simp

/-- `z³ f`. -/
noncomputable def up (f : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := y 3 ^ 3 * f y

lemma up_in {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) : Inside (up f) := by
  have ts : tsupport (up f) ⊆ tsupport f := closure_mono fun y hy k => hy (by simp [up, k])
  exact ⟨((continuous_apply (3 : Fin 4)).pow 3).mul h.1, h.2.1.mono' ((subset_tsupport _).trans ts), ts.trans h.2.2⟩

lemma ww_up {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) : ww (up f) = f := by
  ext y
  unfold ww up
  by_cases k : f y = 0
  · simp [k]
  · have p : 0 < y 3 := h.2.2 (subset_tsupport f k)
    field_simp

lemma chiS_TA {J : ℝ} (J0 : 0 < J) (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) (φ : Site → ℝ) : chiS J (sizeS J μ L) L f φ = TA (SS' J μ L) L (up f) φ := by
  rw [chiS_TT J0, TA_TT (up_in h), ww_up h]

/-- **Anti-de Sitter space below the conformally coupled mass**: if `BD` holds, the limits are Gaussian. -/
theorem ads_below : AdsBelow := by
  intro l b J t L μ τ σ s K q θ hq bd θ1 hθ
  have J0 := fun n => (s.crit n).1
  have near := fun {F : (Fin 4 → ℝ) → ℝ} => near_bf s hq bd θ1 hθ (F := F)
  refine ⟨fun f hf => ?_, fun k f hf => ⟨?_, fun ν lim c => ?_⟩⟩
  · obtain ⟨a, h⟩ := near hf.1 hf.2.1 hf.2.2
    simp only [fun n => funext (chiS_TT (J0 n) (μ n) (L n) f)]
    refine ⟨a, fun u => (h u).congr fun n => ?_⟩
    have e : ∀ V : ℝ, -V * u ^ 2 / 2 = -u ^ 2 / 2 * V := fun V => by ring
    simp only [e, mul_comm Complex.I]
  · obtain ⟨r, ν, hr, h⟩ := lim_exist s.scale (fun F a b c => near a b c) (fun n t w => lim_int (nice_phi (s.quartic n) _) (ks_below (J0 n) (s.offset n)) (Dom.bdd_phi (s.quartic n) _ _) (below_lim (s.quartic n) (s.below n)) ((lin_loc t w).pow 2))
      (f := fun i => up (f i)) fun i => up_in (hf i)
    refine ⟨r, ν, hr, fun F => ?_⟩
    simp only [fun n i => funext (chiS_TA (J0 (r n)) (μ (r n)) (L (r n)) (hf i))]
    exact h F
  · refine lim_gauss s.scale (fun F a b c => near a b c) (f := fun i => up (f i)) (fun i => up_in (hf i)) (ν := ν) (fun F => ?_) c
    have := lim F
    simp only [fun n i => funext (chiS_TA (J0 n) (μ n) (L n) (hf i))] at this
    exact this

/-- The states exist. -/
theorem below_exist : BelowExist := by
  intro l b J M2 hl J0
  rcases le_total (-2) M2 with h | h
  · obtain ⟨μ, φ, hφ, h⟩ := exists_lim (nice_phi hl (2 * b)) (le_phi J M2 J0.le h) (Dom.bdd_phi hl _ _) (V := half) fun n x hx => (mem_half.1 hx).2
    exact ⟨μ, φ, hφ.tendsto_atTop, (lim_iff (nice_phi hl (2 * b)) (good_phi hl b).same).1 h⟩
  · obtain ⟨t, rfl⟩ : ∃ t, M2 = -2 - t := ⟨-2 - M2, by ring⟩
    obtain ⟨μ, φ, hφ, h⟩ := exists_lim (nice_phi hl (2 * b + -(J * t))) (ks_below J0 (by linarith)) (Dom.bdd_phi hl _ _) (V := half) fun n x hx => (mem_half.1 hx).2
    refine ⟨μ, φ, hφ.tendsto_atTop, (lim_iff (nice_phi hl (2 * b)) (good_phi hl b).same).1 ?_⟩
    simpa only [law_shift hl] using h

/-! ### The sign of the six-point function -/

/-- **`U₆ ≥ 0`.** -/
theorem ursell_six : UrsellSix := by
  intro ι _ _ J h0 a b c d e f
  let i : ZMod 2 ≃ Bool := ⟨fun z => decide (z = 0), fun b => if b then 0 else 1, by decide, by decide⟩
  have se : ∀ z : ZMod 2, spin (i z) = Current.sg z := fun z => by simp [spin, Current.sg, i]
  have S : ∀ {F : (ι → ℝ) → ℝ}, Measurable F → Spin.ev (Spin.ising 1) J F = isAv J F := fun {F} hF => by
    unfold Spin.ev isAv
    rw [Current.free_ising (f := fun φ => F φ * Real.exp (PhiFour.pair J φ)) (hF.mul (PhiFour.measurable_pair _).exp), Current.free_ising (f := fun φ => Real.exp (PhiFour.pair J φ)) (PhiFour.measurable_pair _).exp]
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl ι) i), ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl ι) i) (fun s : ι → Bool => Real.exp _)]
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, se]
    rfl
  set x : Fin 6 → ι := ![a, b, c, d, e, f] with hx
  have k := Six.six_ising (S := ι) (A := J) h0 (c := fun j p => if p = x j then 1 else 0) fun j p => by split_ifs <;> norm_num
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at k
  have P : Six.pp (Spin.ev (Spin.ising 1) J) (fun j φ => φ (x j)) = Six.pp (isAv J) fun j φ => φ (x j) := by
    have m : ∀ (t : Bool) j, Measurable fun φ : ι → ℝ => if t = true then φ (x j) else 1 := fun t j => by cases t <;> simp [measurable_pi_apply]
    ext a b c d e f
    exact S (((((m a 0).mul (m b 1)).mul (m c 2)).mul (m d 3)).mul (m e 4) |>.mul (m f 5))
  rw [P] at k
  refine k.trans_eq ?_
  simp only [Six.u6, Six.pp, ursell6, hx, if_true, Bool.false_eq_true, if_false, one_mul, mul_one, Matrix.cons_val]
  ring

end FlatTriviality
