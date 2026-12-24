module

public import DSTriviality.LightLim
public import DSTriviality.BridgeSmall

/-!
# The smeared covariance `Gc α ε` as a smooth function

* `taylor3`: Taylor's formula of second order, uniformly on a compact set.
* `Gc_smooth`, `Gc_pde`: `Gc` is smooth in the half-space and `ΔG = α(α-1) z⁻² G - S`.
* `Gc_pc`, `Sc_Fc`: `G` and `S` are bounded by the weights `pc (1+α)` and `Fc (1+α)`; for `S` with a factor `ε²` away from the pole.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open DSTriviality DSTriviality.BF
open Light

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-! ### Taylor's formula -/

section taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative. -/
noncomputable def hess (F : E → ℝ) (Z : E) : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ F) Z

lemma lip_seg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {U K : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hK : IsCompact K) (KU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z D : E, (∀ s ∈ Icc (0:ℝ) 1, Z + s • D ∈ K) → ∀ s ∈ Icc (0:ℝ) 1, ‖G (Z + s • D) - G (Z + (0:ℝ) • D)‖ ≤ M * ‖D‖ := by
  have h3 : ContinuousOn (fderiv ℝ G) U := (hG.fderiv_of_isOpen (m := 0) hU (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (h3.mono KU)
  refine ⟨|M|, abs_nonneg _, fun Z D h s hs => ?_⟩
  have dl : ∀ s, HasDerivAt (fun s : ℝ => Z + s • D) D s := fun s => by simpa using ((hasDerivAt_id s).smul_const D).const_add Z
  have d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => G (Z + s • D)) (fderiv ℝ G (Z + s • D) D) s := fun s hs =>
    ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (KU (h s hs)))).hasFDerivAt.comp_hasDerivAt s (dl s)
  have B0 : 0 ≤ |M| * ‖D‖ := by positivity
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |M| * ‖D‖) (x := 0) (y := s) (fun x hx => (d x hx).hasDerivWithinAt)
    (fun x hx => ((fderiv ℝ G (Z + x • D)).le_opNorm D).trans (mul_le_mul_of_nonneg_right ((hM _ (h x hx)).trans (le_abs_self M)) (norm_nonneg _))) (by simp) hs
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at this
  exact this.trans (mul_le_of_le_one_right B0 hs.2)

lemma taylor3 {F : E → ℝ} {U K : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) (hK : IsCompact K) (KU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z D : E, (∀ s ∈ Icc (0:ℝ) 1, Z + s • D ∈ K) → |F (Z + D) - F Z - fderiv ℝ F Z D - 1 / 2 * hess F Z D D| ≤ M * ‖D‖ ^ 3 := by
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 1 (hess F) U := h1.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M, M0, hM⟩ := lip_seg hU h2 hK KU
  refine ⟨M, M0, fun Z D h => ?_⟩
  have dl : ∀ s, HasDerivAt (fun s : ℝ => Z + s • D) D s := fun s => by simpa using ((hasDerivAt_id s).smul_const D).const_add Z
  have nb : ∀ s ∈ Icc (0:ℝ) 1, U ∈ 𝓝 (Z + s • D) := fun s hs => hU.mem_nhds (KU (h s hs))
  have d0 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => F (Z + s • D)) (fderiv ℝ F (Z + s • D) D) s := fun s hs =>
    ((hF.differentiableOn (by norm_num)).differentiableAt (nb s hs)).hasFDerivAt.comp_hasDerivAt s (dl s)
  have d1 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => fderiv ℝ F (Z + s • D) D) (hess F (Z + s • D) D D) s := fun s hs =>
    (((h1.differentiableOn (by norm_num)).differentiableAt (nb s hs)).hasFDerivAt.comp_hasDerivAt s (dl s)).clm_apply (hasDerivAt_const s D) |>.congr_deriv (by simp [hess])
  -- integration
  have lip : ∀ {g g' : ℝ → ℝ} {B : ℝ}, (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g (g' s) s) → (∀ s ∈ Icc (0:ℝ) 1, |g' s| ≤ B) → ∀ s ∈ Icc (0:ℝ) 1, |g s - g 0| ≤ B := fun {g g' B} hd hb s hs => by
    have B0 : 0 ≤ B := (abs_nonneg _).trans (hb 0 (by simp))
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := B) (x := 0) (y := s) (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => hb x hx) (by simp) hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at this
    exact this.trans (mul_le_of_le_one_right B0 hs.2)
  have e2 : ∀ s ∈ Icc (0:ℝ) 1, |hess F (Z + s • D) D D - hess F (Z + (0:ℝ) • D) D D| ≤ M * ‖D‖ ^ 3 := fun s hs => by
    have t := (hess F (Z + s • D) - hess F (Z + (0:ℝ) • D)).le_opNorm D
    have t1 := ((hess F (Z + s • D) - hess F (Z + (0:ℝ) • D)) D).le_opNorm D
    have n := norm_nonneg D
    calc _ = ‖(hess F (Z + s • D) - hess F (Z + (0:ℝ) • D)) D D‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ _ := t1
      _ ≤ (M * ‖D‖ * ‖D‖) * ‖D‖ := mul_le_mul_of_nonneg_right (t.trans (mul_le_mul_of_nonneg_right (hM Z D h s hs) n)) n
      _ = _ := by ring
  have e1 := lip (g := fun s => fderiv ℝ F (Z + s • D) D - s * hess F (Z + (0:ℝ) • D) D D) (g' := fun s => hess F (Z + s • D) D D - hess F (Z + (0:ℝ) • D) D D) (fun s hs => ((d1 s hs).sub ((hasDerivAt_id' s).mul_const _)).congr_deriv (by ring)) e2
  have e0 := lip (g := fun s => F (Z + s • D) - s * fderiv ℝ F (Z + (0:ℝ) • D) D - s ^ 2 / 2 * hess F (Z + (0:ℝ) • D) D D)
    (g' := fun s => fderiv ℝ F (Z + s • D) D - s * hess F (Z + (0:ℝ) • D) D D - (fderiv ℝ F (Z + (0:ℝ) • D) D - 0 * hess F (Z + (0:ℝ) • D) D D))
    (fun s hs => (((d0 s hs).sub ((hasDerivAt_id' s).mul_const _)).sub ((((hasDerivAt_pow 2 s)).div_const 2).mul_const _)).congr_deriv (by push_cast; ring)) e1 1 (by simp)
  simp only [one_smul, zero_smul, add_zero] at e0
  refine le_trans (le_of_eq ?_) e0
  congr 1; ring

/-- The second derivative along a line. -/
lemma hess_line {F : E → ℝ} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {Z D : E} (hZ : Z ∈ U) {g : ℝ → ℝ} {c : ℝ} (h1 : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => F (Z + s • D)) (g s) s) (h2 : HasDerivAt g c 0) : hess F Z D D = c := by
  have k1 : ContDiffOn ℝ 2 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have dl : ∀ s, HasDerivAt (fun s : ℝ => Z + s • D) D s := fun s => by simpa using ((hasDerivAt_id s).smul_const D).const_add Z
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), Z + s • D ∈ U := (dl 0).continuousAt.eventually_mem (by simpa using hU.mem_nhds hZ)
  have e : g =ᶠ[𝓝 0] fun s => fderiv ℝ F (Z + s • D) D := by
    filter_upwards [h1, ev] with s a b
    exact a.unique (((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds b)).hasFDerivAt.comp_hasDerivAt s (dl s))
  have d1 : HasDerivAt (fun s : ℝ => fderiv ℝ F (Z + s • D) D) (hess F (Z + (0:ℝ) • D) D D) 0 :=
    (((k1.differentiableOn (by norm_num)).differentiableAt (by simpa using hU.mem_nhds hZ : U ∈ 𝓝 (Z + (0:ℝ) • D))).hasFDerivAt.comp_hasDerivAt 0 (dl 0)).clm_apply (hasDerivAt_const 0 D) |>.congr_deriv (by simp [hess])
  have := (h2.congr_of_eventuallyEq e.symm).unique d1
  rw [this, zero_smul, add_zero]

end taylor

/-! ### The function of one variable -/

variable {α : ℝ}

lemma FL_smooth (hα : -1 < α) (n : ℕ) : ∀ {p : ℝ}, 0 < p → ContDiffOn ℝ n (fun S => FL α p S 1) (Ioi 2) := by
  induction n with
  | zero => intro p hp; exact contDiffOn_zero.2 (FL_cont1 hα hp)
  | succ n ih =>
    intro p hp
    have d : ∀ S ∈ Ioi (2:ℝ), HasDerivAt (fun S => FL α p S 1) (-FL α (p + 1) S 1) S := fun S hS => FL_der hα hp hS
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun S hS => (d S hS).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    exact (ih (by linarith : 0 < p + 1)).neg.congr fun S hS => (d S hS).deriv

lemma FL_nn (hα : -(1 / 2) < α) {p : ℝ} (hp : 0 < p) {S : ℝ} (hS : 2 < S) : 0 ≤ FL α p S 1 := by
  have α1 : -1 < α := by linarith
  have q := Qs_pos hS
  have := avs_mono α1 (g := fun _ => (0:ℝ)) continuousOn_const (jd_cont (α := α) (p := p) q) fun s hs => by
    have a : ∀ r, 0 ≤ qp S 1 r s := fun r => Real.rpow_nonneg (q s hs).le _
    have b : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact add_nonneg (mul_nonneg (Ap_nn hα hp).le (a _)) (mul_nonneg (Bp_nn hp).le (mul_nonneg (by positivity) (a _)))
  rwa [avs_const, zero_mul] at this

/-- A power bound away from `S = 2`. -/
lemma FL_pow (hα : -(1 / 2) < α) {p : ℝ} (hp : 0 < p) {d : ℝ} (d0 : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, d ≤ δ → FL α p (2 + δ) 1 ≤ C * δ ^ (-p) := by
  have α1 : -1 < α := by linarith
  have A0 := (Ap_nn hα hp).le
  have B0 := (Bp_nn hp).le
  refine ⟨(Ap α p + Bp p * d ^ (-(2:ℝ))) * tw α, mul_nonneg (by positivity) (tw_pos α1).le, fun δ hδ => ?_⟩
  have δ0 : 0 < δ := d0.trans_le hδ
  have q := Qs_pos (S := 2 + δ) (by linarith)
  have := avs_mono α1 (h := fun _ => (Ap α p + Bp p * d ^ (-(2:ℝ))) * δ ^ (-p)) (jd_cont (α := α) (p := p) q) continuousOn_const fun s hs => by
    have b : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have b1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have low : δ ≤ 2 + δ - 2 * 1 * s := by linarith [hs.2]
    have a : ∀ r, 0 < r → qp (2 + δ) 1 r s ≤ δ ^ (-r) := fun r hr => Real.rpow_le_rpow_of_nonpos δ0 low (by linarith)
    have a2 : δ ^ (-(p + 2)) ≤ d ^ (-(2:ℝ)) * δ ^ (-p) := by
      rw [show -(p + 2) = -2 + -p by ring, Real.rpow_add δ0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos d0 hδ (by norm_num)) (Real.rpow_nonneg δ0.le _)
    unfold jd
    have c1 := mul_le_mul_of_nonneg_left (a p hp) A0
    have c2 : (1:ℝ) ^ 2 * (1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s ≤ d ^ (-(2:ℝ)) * δ ^ (-p) := by
      rw [one_pow, one_mul]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (q s hs).le _) b1).trans ((a _ (by linarith)).trans a2)
    have c3 := mul_le_mul_of_nonneg_left c2 B0
    linarith
  unfold FL
  refine this.trans (le_of_eq ?_)
  rw [avs_const]; ring

/-! ### The kernels -/

lemma Gc_one (α : ℝ) {ε : ℝ} (e0 : 0 < ε) {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) : Gc α ε X Y = (X 3 * Y 3)⁻¹ * FL α (1 + α) (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) 1 := by
  unfold Gc
  rw [Kc_eq α _ hX hY (by have := dq_nn X Y; positivity), show α - (1 + α) = -1 by ring, Real.rpow_neg_one]

lemma Sc_one (α : ℝ) {ε : ℝ} (e0 : 0 < ε) {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) : Sc α ε X Y = 4 * ε ^ 2 * (((X 3 * Y 3) ^ 3)⁻¹ * FL α (3 + α) (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) 1) := by
  unfold Sc
  rw [Kc_eq α _ hX hY (by have := dq_nn X Y; positivity), show α - (3 + α) = -((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (mul_pos hX hY).le, Real.rpow_natCast]

lemma sg_gt {ε : ℝ} (e0 : 0 < ε) {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) : 2 < 2 + (dq X Y + ε ^ 2) / (X 3 * Y 3) := by
  have := dq_nn X Y
  have : 0 < (dq X Y + ε ^ 2) / (X 3 * Y 3) := by positivity
  linarith

lemma Gc_nn (hα : -(1 / 2) < α) {ε : ℝ} (e0 : 0 < ε) {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) : 0 ≤ Gc α ε X Y := by
  rw [Gc_one α e0 hX hY]; exact mul_nonneg (by positivity) (FL_nn hα (by linarith) (sg_gt e0 hX hY))

lemma Sc_nn (hα : -(1 / 2) < α) {ε : ℝ} (e0 : 0 < ε) {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) : 0 ≤ Sc α ε X Y := by
  rw [Sc_one α e0 hX hY]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (FL_nn hα (by linarith) (sg_gt e0 hX hY)))

/-- **Smoothness.** -/
lemma Gc_smooth (hα : -(1 / 2) < α) {ε : ℝ} (e0 : 0 < ε) : ContDiffOn ℝ 3 (fun z : E4 × E4 => Gc α ε z.1 z.2) HU := by
  have c1 : ContDiff ℝ 3 fun z : E4 × E4 => z.1 3 * z.2 3 := by fun_prop
  have c2 : ContDiff ℝ 3 fun z : E4 × E4 => dq z.1 z.2 + ε ^ 2 := by unfold dq; fun_prop
  have n : ∀ z ∈ HU, z.1 3 * z.2 3 ≠ 0 := fun z hz => (mul_pos hz.1 hz.2).ne'
  have a := (contDiffOn_const (c := (2:ℝ))).add (c2.contDiffOn.div c1.contDiffOn n)
  have b := (FL_smooth (by linarith : -1 < α) 3 (by linarith : 0 < 1 + α)).comp a fun z hz => sg_gt e0 hz.1 hz.2
  exact ((c1.contDiffOn.inv n).mul b).congr fun z hz => Gc_one α e0 hz.1 hz.2

/-- The unit vectors in the first factor. -/
noncomputable def ei (i : Fin 4) : E4 × E4 := (Pi.single i 1, 0)

/-- **The equation.** -/
lemma Gc_pde (hα : -(1 / 2) < α) {ε : ℝ} (e0 : 0 < ε) {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) :
    ∑ i, hess (fun z : E4 × E4 => Gc α ε z.1 z.2) (X, Y) (ei i) (ei i) = α * (α - 1) * (X 3 ^ 2)⁻¹ * Gc α ε X Y - Sc α ε X Y := by
  have α1 : -1 < α := by linarith
  have mU : ((X, Y) : E4 × E4) ∈ HU := ⟨hX, hY⟩
  have w0 : 0 < X 3 * Y 3 := mul_pos hX hY
  set σ := 2 + (dq X Y + ε ^ 2) / (X 3 * Y 3) with hσ
  have σ2 : 2 < σ := sg_gt e0 hX hY
  set Φ := FL α (1 + α) σ 1 with hΦ
  set Φ1 := FL α (1 + α + 1) σ 1 with hΦ1
  set Φ2 := FL α (1 + α + 1 + 1) σ 1 with hΦ2
  have sg : ∀ i (s : ℝ), ((X, Y) : E4 × E4) + s • ei i = (X + s • Pi.single i 1, Y) := fun i s => by simp [ei]
  -- the horizontal directions
  have hor : ∀ i : Fin 4, i ≠ 3 → hess (fun z : E4 × E4 => Gc α ε z.1 z.2) (X, Y) (ei i) (ei i) = (X 3 * Y 3)⁻¹ * (4 * (X i - Y i) ^ 2 / (X 3 * Y 3) ^ 2 * Φ2 - 2 / (X 3 * Y 3) * Φ1) := fun i hi => by
    set a := X i - Y i with ha
    set τ : ℝ → ℝ := fun s => 2 + (dq X Y + 2 * a * s + s ^ 2 + ε ^ 2) / (X 3 * Y 3) with hτ
    have X3 : ∀ s : ℝ, (X + s • (Pi.single i 1 : E4)) 3 = X 3 := fun s => by simp [Pi.single_eq_of_ne hi.symm]
    have dqs : ∀ s : ℝ, dq (X + s • (Pi.single i 1 : E4)) Y = dq X Y + 2 * a * s + s ^ 2 := fun s => by
      unfold dq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => (X j - Y j) ^ 2) (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, ((X + s • (Pi.single i 1 : E4)) j - Y j) ^ 2 = ∑ j ∈ Finset.univ.erase i, (X j - Y j) ^ 2 := Finset.sum_congr rfl fun j hj => by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; ring
    have τ2 : ∀ s, 2 < τ s := fun s => by
      have := sg_gt e0 (X := X + s • (Pi.single i 1 : E4)) (Y := Y) (by rw [X3]; exact hX) hY
      rwa [X3, dqs] at this
    have dτ : ∀ s, HasDerivAt τ ((2 * a + 2 * s) / (X 3 * Y 3)) s := fun s => by
      have := ((((((hasDerivAt_id' s).const_mul (2 * a)).const_add (dq X Y)).add (hasDerivAt_pow 2 s)).add_const (ε ^ 2)).div_const (X 3 * Y 3)).const_add 2
      exact this.congr_deriv (by push_cast; ring)
    refine hess_line HU_open (Gc_smooth hα e0) mU (g := fun s => (X 3 * Y 3)⁻¹ * (-FL α (1 + α + 1) (τ s) 1 * ((2 * a + 2 * s) / (X 3 * Y 3)))) (Eventually.of_forall fun s => ?_) ?_
    · have e : (fun s : ℝ => (fun z : E4 × E4 => Gc α ε z.1 z.2) ((X, Y) + s • ei i)) = fun s => (X 3 * Y 3)⁻¹ * FL α (1 + α) (τ s) 1 := by
        funext s; simp only [sg]; rw [Gc_one α e0 (by rw [X3]; exact hX) hY, X3, dqs]
      rw [e]
      exact ((FL_der α1 (by linarith) (τ2 s)).comp s (dτ s)).const_mul _
    · have t0 : τ 0 = σ := by simp [hτ, hσ]
      have d1 := (FL_der α1 (by linarith : 0 < 1 + α + 1) (τ2 0)).comp (0:ℝ) (dτ 0)
      have d2 : HasDerivAt (fun s : ℝ => (2 * a + 2 * s) / (X 3 * Y 3)) (2 / (X 3 * Y 3)) 0 := by
        have := (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2 * a)).div_const (X 3 * Y 3)
        exact this.congr_deriv (by ring)
      refine ((d1.neg.mul d2).const_mul (X 3 * Y 3)⁻¹).congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply, t0]
      rw [← hΦ1, ← hΦ2]; field_simp; ring
  -- the vertical direction
  set A := (∑ i : Fin 3, (X i.castSucc - Y i.castSucc) ^ 2) + ε ^ 2 + Y 3 ^ 2 with hA
  have dqA : dq X Y + ε ^ 2 = A - Y 3 ^ 2 + (X 3 - Y 3) ^ 2 := by unfold dq; rw [Fin.sum_univ_castSucc, hA]; change _ + (X 3 - Y 3) ^ 2 + _ = _; ring
  have ver : hess (fun z : E4 × E4 => Gc α ε z.1 z.2) (X, Y) (ei 3) (ei 3) = (X 3 * Y 3)⁻¹ * (2 / X 3 ^ 2 * Φ + 2 / X 3 * (1 / Y 3 - A / (X 3 ^ 2 * Y 3)) * Φ1 + (1 / Y 3 - A / (X 3 ^ 2 * Y 3)) ^ 2 * Φ2 - 2 * A / (X 3 ^ 3 * Y 3) * Φ1) := by
    set τ : ℝ → ℝ := fun s => (X 3 + s) / Y 3 + A / Y 3 * (X 3 + s)⁻¹ with hτ
    have X3 : ∀ s : ℝ, (X + s • (Pi.single 3 1 : E4)) 3 = X 3 + s := fun s => by simp
    have ps : ∀ᶠ s in 𝓝 (0:ℝ), 0 < X 3 + s := by
      have : ContinuousAt (fun s : ℝ => X 3 + s) 0 := by fun_prop
      exact this.eventually_const_lt (by simpa using hX)
    have τe : ∀ s, 0 < X 3 + s → 2 + (dq (X + s • (Pi.single 3 1 : E4)) Y + ε ^ 2) / ((X 3 + s) * Y 3) = τ s := fun s hs => by
      have : dq (X + s • (Pi.single 3 1 : E4)) Y + ε ^ 2 = A - Y 3 ^ 2 + (X 3 + s - Y 3) ^ 2 := by
        unfold dq; rw [Fin.sum_univ_castSucc, hA]
        have : ∑ i : Fin 3, ((X + s • (Pi.single 3 1 : E4)) i.castSucc - Y i.castSucc) ^ 2 = ∑ i : Fin 3, (X i.castSucc - Y i.castSucc) ^ 2 := Finset.sum_congr rfl fun j _ => by
          have : (Pi.single 3 1 : E4) j.castSucc = 0 := Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _
          simp [this]
        rw [this]; change _ + ((X + s • (Pi.single 3 1 : E4)) 3 - Y 3) ^ 2 + _ = _; rw [X3]; ring
      rw [this]; simp only [hτ]; field_simp; ring
    have τ2 : ∀ s, 0 < X 3 + s → 2 < τ s := fun s hs => by
      have := sg_gt e0 (X := X + s • (Pi.single 3 1 : E4)) (Y := Y) (by rw [X3]; exact hs) hY
      rwa [X3, τe s hs] at this
    have di : ∀ s, 0 < X 3 + s → HasDerivAt (fun s : ℝ => (X 3 + s)⁻¹) (-((X 3 + s) ^ 2)⁻¹) s := fun s hs => by
      have := ((hasDerivAt_id' s).const_add (X 3)).inv hs.ne'
      exact this.congr_deriv (by rw [neg_div, one_div])
    have dτ : ∀ s, 0 < X 3 + s → HasDerivAt τ (1 / Y 3 - A / Y 3 * ((X 3 + s) ^ 2)⁻¹) s := fun s hs => by
      have := (((hasDerivAt_id' s).const_add (X 3)).div_const (Y 3)).add ((di s hs).const_mul (A / Y 3))
      exact this.congr_deriv (by ring)
    have dii : HasDerivAt (fun s : ℝ => ((X 3 + s) ^ 2)⁻¹) (-(2 / X 3 ^ 3)) 0 := by
      have := (((hasDerivAt_id' (0:ℝ)).const_add (X 3)).pow 2).inv (by simp [hX.ne'])
      exact this.congr_deriv (by simp; field_simp)
    refine hess_line HU_open (Gc_smooth hα e0) mU
      (g := fun s => (Y 3)⁻¹ * (-((X 3 + s) ^ 2)⁻¹ * FL α (1 + α) (τ s) 1 + (X 3 + s)⁻¹ * (-FL α (1 + α + 1) (τ s) 1 * (1 / Y 3 - A / Y 3 * ((X 3 + s) ^ 2)⁻¹)))) ?_ ?_
    · filter_upwards [ps, ps.eventually_nhds] with s hs hs'
      have e : (fun s : ℝ => (fun z : E4 × E4 => Gc α ε z.1 z.2) ((X, Y) + s • ei 3)) =ᶠ[𝓝 s] fun s => (Y 3)⁻¹ * ((X 3 + s)⁻¹ * FL α (1 + α) (τ s) 1) := by
        filter_upwards [hs'] with r hr
        simp only [sg]; rw [Gc_one α e0 (by rw [X3]; exact hr) hY, X3, τe r hr, mul_inv]; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      exact ((di s hs).mul ((FL_der α1 (by linarith) (τ2 s hs)).comp s (dτ s hs))).const_mul _
    · have p0 : 0 < X 3 + 0 := by simpa using hX
      have t0 : τ 0 = σ := by rw [← τe 0 p0]; simp [hσ]
      have d0 := (FL_der α1 (by linarith : 0 < 1 + α) (τ2 0 p0)).comp (0:ℝ) (dτ 0 p0)
      have d1 := (FL_der α1 (by linarith : 0 < 1 + α + 1) (τ2 0 p0)).comp (0:ℝ) (dτ 0 p0)
      have d2 := (dii.const_mul (A / Y 3)).const_sub (1 / Y 3)
      refine (((dii.neg.mul d0).add ((di 0 p0).mul (d1.neg.mul d2))).const_mul (Y 3)⁻¹).congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply, Pi.mul_apply, t0, add_zero]
      rw [← hΦ, ← hΦ1, ← hΦ2]; field_simp; ring
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun i _ => hor (Fin.castSucc i) (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  change _ + hess (fun z : E4 × E4 => Gc α ε z.1 z.2) (X, Y) (ei 3) (ei 3) = _
  rw [ver, Gc_one α e0 hX hY, Sc_one α e0 hX hY, ← hσ, ← hΦ]
  have ode := FL_ode hα σ2
  rw [show 1 + α + 2 = 1 + α + 1 + 1 by ring, ← hΦ, ← hΦ1, ← hΦ2] at ode
  have p3 : FL α (3 + α) σ 1 = Φ2 := by rw [hΦ2]; congr 1; ring
  rw [p3]
  have s1 : ∑ i : Fin 3, (X 3 * Y 3)⁻¹ * (4 * (X i.castSucc - Y i.castSucc) ^ 2 / (X 3 * Y 3) ^ 2 * Φ2 - 2 / (X 3 * Y 3) * Φ1)
      = (X 3 * Y 3)⁻¹ * (4 * (A - ε ^ 2 - Y 3 ^ 2) / (X 3 * Y 3) ^ 2 * Φ2 - 6 / (X 3 * Y 3) * Φ1) := by
    rw [hA, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [s1]
  have σA : σ * (X 3 * Y 3) = X 3 ^ 2 + A := by rw [hσ, dqA]; field_simp; ring
  have hAe : A = σ * (X 3 * Y 3) - X 3 ^ 2 := by linarith
  have h3 := hX.ne'; have h4 := hY.ne'
  have key : α * (α - 1) * Φ = (σ ^ 2 - 4) * Φ2 - 4 * σ * Φ1 + 2 * Φ := by linear_combination -ode
  have e1 : α * (α - 1) * (X 3 ^ 2)⁻¹ * ((X 3 * Y 3)⁻¹ * Φ) = (X 3 ^ 2)⁻¹ * (X 3 * Y 3)⁻¹ * ((σ ^ 2 - 4) * Φ2 - 4 * σ * Φ1 + 2 * Φ) := by rw [← key]; ring
  rw [e1, hAe]
  field_simp
  ring

/-! ### Bounds by the weights -/

lemma pc_one {y : E4} (h : 0 < y 3) : pc (1 + α) y = 2 ^ (1 + α) * (y 3 ^ α * (1 + ∑ i, y i ^ 2) ^ (-(1 + α))) := by
  have D : 0 < 1 + ∑ i, y i ^ 2 := by have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                                      linarith
  unfold pc BF.om
  rw [Real.div_rpow (by positivity) D.le, Real.mul_rpow zero_le_two h.le, Real.rpow_neg D.le, Real.rpow_add h, Real.rpow_one]
  field_simp

/-- The kernels are bounded by powers of the weight, when the pole is in a compact set. -/
lemma FL_wt (hα : -(1 / 2) < α) {p : ℝ} (hp : 0 < p) {c R δ : ℝ} (c0 : 0 < c) (δ0 : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (X Y : E4), 0 < ε → 0 < X 3 → δ ≤ Y 3 → Y 3 ≤ R → c * (1 + ∑ i, X i ^ 2) ≤ dq X Y + ε ^ 2 →
    FL α p (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) 1 ≤ C * (X 3 ^ p * (1 + ∑ i, X i ^ 2) ^ (-p)) := by
  by_cases Rδ : R < δ
  · exact ⟨0, le_rfl, fun ε X Y _ _ h1 h2 => absurd (h1.trans h2) (not_le.2 Rδ)⟩
  have R0 : 0 < R := δ0.trans_le (not_lt.1 Rδ)
  obtain ⟨C, C0, hC⟩ := FL_pow hα hp (div_pos c0 R0)
  refine ⟨C * (c / R) ^ (-p), by positivity, fun ε X Y e0 hX h1 h2 h => ?_⟩
  have Y0 : 0 < Y 3 := δ0.trans_le h1
  set D := 1 + ∑ i, X i ^ 2 with hD
  have D3 : X 3 ≤ D := by
    have : X 3 ^ 2 ≤ ∑ i, X i ^ 2 := Finset.single_le_sum (f := fun i => X i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)
    nlinarith [sq_nonneg (X 3 - 1)]
  have D0 : 0 < D := hX.trans_le D3
  have low : c / R * (D / X 3) ≤ (dq X Y + ε ^ 2) / (X 3 * Y 3) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc c * D * (X 3 * Y 3) ≤ (dq X Y + ε ^ 2) * (X 3 * R) := mul_le_mul h (mul_le_mul_of_nonneg_left h2 hX.le) (by positivity) (by have := dq_nn X Y; positivity)
      _ = _ := by ring
  have low1 : c / R ≤ (dq X Y + ε ^ 2) / (X 3 * Y 3) := (le_mul_of_one_le_right (by positivity) ((one_le_div hX).2 D3)).trans low
  refine (hC _ low1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by positivity) low (by linarith)).trans (le_of_eq ?_)) C0
  rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow D0.le hX.le, Real.rpow_neg hX.le p, div_inv_eq_mul, mul_comm (X 3 ^ p)]

/-- **`G` is at most a multiple of the weight.** -/
lemma Gc_pc (hα : -(1 / 2) < α) {c R δ : ℝ} (c0 : 0 < c) (δ0 : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (X Y : E4), 0 < ε → 0 < X 3 → δ ≤ Y 3 → Y 3 ≤ R → c * (1 + ∑ i, X i ^ 2) ≤ dq X Y + ε ^ 2 →
    Gc α ε X Y ≤ C * pc (1 + α) X := by
  obtain ⟨C, C0, hC⟩ := FL_wt hα (p := 1 + α) (R := R) (by linarith) c0 δ0
  refine ⟨C / δ, by positivity, fun ε X Y e0 hX h1 h2 h => ?_⟩
  have Y0 : 0 < Y 3 := δ0.trans_le h1
  have D : 0 < 1 + ∑ i, X i ^ 2 := by have : 0 ≤ ∑ i, X i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                                      linarith
  rw [Gc_one α e0 hX Y0, pc_one hX]
  have k := hC ε X Y e0 hX h1 h2 h
  have i1 : (X 3 * Y 3)⁻¹ ≤ (X 3)⁻¹ * δ⁻¹ := by rw [mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ δ0 h1) (by positivity)
  have two : (1:ℝ) ≤ 2 ^ (1 + α) := Real.one_le_rpow (by norm_num) (by linarith)
  calc _ ≤ (X 3)⁻¹ * δ⁻¹ * (C * (X 3 ^ (1 + α) * (1 + ∑ i, X i ^ 2) ^ (-(1 + α)))) := mul_le_mul i1 k (FL_nn hα (by linarith) (sg_gt e0 hX Y0)) (by positivity)
    _ = C / δ * (1 * (X 3 ^ α * (1 + ∑ i, X i ^ 2) ^ (-(1 + α)))) := by rw [Real.rpow_add hX, Real.rpow_one]; field_simp
    _ ≤ _ := by gcongr

/-- **`S` is at most a multiple of the weight**, with a factor `ε²`. -/
lemma Sc_Fc (hα : -(1 / 2) < α) {c R δ : ℝ} (c0 : 0 < c) (δ0 : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (X Y : E4), 0 < ε → 0 < X 3 → δ ≤ Y 3 → Y 3 ≤ R → c * (1 + ∑ i, X i ^ 2) ≤ dq X Y + ε ^ 2 →
    Sc α ε X Y ≤ C * ε ^ 2 * Fc (1 + α) X := by
  obtain ⟨C, C0, hC⟩ := FL_wt hα (p := 3 + α) (R := R) (by linarith) c0 δ0
  refine ⟨4 * C / δ ^ 3, by positivity, fun ε X Y e0 hX h1 h2 h => ?_⟩
  have Y0 : 0 < Y 3 := δ0.trans_le h1
  set D := 1 + ∑ i, X i ^ 2 with hD
  have D3 : X 3 ≤ D := by
    have : X 3 ^ 2 ≤ ∑ i, X i ^ 2 := Finset.single_le_sum (f := fun i => X i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)
    nlinarith [sq_nonneg (X 3 - 1)]
  have D0 : 0 < D := hX.trans_le D3
  have k := hC ε X Y e0 hX h1 h2 h
  have i1 : ((X 3 * Y 3) ^ 3)⁻¹ ≤ (X 3 ^ 3)⁻¹ * (δ ^ 3)⁻¹ := by rw [mul_pow, mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ δ0.le h1 3)) (by positivity)
  have two : (1:ℝ) ≤ 2 ^ (1 + α) := Real.one_le_rpow (by norm_num) (by linarith)
  have e2 : Fc (1 + α) X = (X 3 ^ 2)⁻¹ * pc (1 + α) X := by unfold Fc pc; rw [← mul_assoc, ← mul_inv, ← pow_succ]
  have a1 : X 3 ^ (3 + α) = X 3 ^ 3 * X 3 ^ α := by rw [Real.rpow_add hX]; norm_cast
  have a2 : D ^ (-(3 + α)) ≤ (X 3 ^ 2)⁻¹ * D ^ (-(1 + α)) := by
    rw [show -(3 + α) = -2 + -(1 + α) by ring, Real.rpow_add D0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg D0.le _)
    rw [Real.rpow_neg D0.le, Real.rpow_two]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hX.le D3 2)
  rw [Sc_one α e0 hX Y0, e2, pc_one hX]
  calc _ ≤ 4 * ε ^ 2 * ((X 3 ^ 3)⁻¹ * (δ ^ 3)⁻¹ * (C * (X 3 ^ 3 * X 3 ^ α * ((X 3 ^ 2)⁻¹ * D ^ (-(1 + α)))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul i1 (k.trans ?_) (FL_nn hα (by linarith) (sg_gt e0 hX Y0)) (by positivity)) (by positivity)
        rw [a1]; gcongr
    _ = 4 * C / δ ^ 3 * ε ^ 2 * ((X 3 ^ 2)⁻¹ * (1 * (X 3 ^ α * D ^ (-(1 + α))))) := by field_simp
    _ ≤ _ := by gcongr

end FlatTriviality
