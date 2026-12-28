import FixedCoupling.RgSmcA6
/-!
# The other modes, part C38: derivatives of `W^p · H ∘ st` in the chart
`∂_i (W^p H∘st) = W^p (T H)∘st` with `T H` smooth on `ℝ⁵`; so all derivatives are at most `C W^p`. Taylor's formula with this weight.
-/
open MeasureTheory Finset Filter Topology FlatTriviality
open DSTriviality.S4 (W W_pos W_cont W_den W_two st st_0 st_s st_cont st_norm ln ln_ln ln_zero ln_self shift_deriv W_line st_line tg ev ext ext_st d1 d2 d1_line d2_line)
set_option linter.unusedVariables false
namespace Rg

/-- The derivative in direction `i`, as an operator on functions on `ℝ⁵`. -/
noncomputable def smc_To (p : ℕ) (i : Fin 4) (H : R5 → ℝ) (x : R5) : ℝ :=
  -(p : ℝ) * x i.succ * H x + fderiv ℝ H x ((x 0 + 1) • ev i.succ - x i.succ • (x + ev 0))

lemma smc_To_s {p : ℕ} {i : Fin 4} {H : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) H) : ContDiff ℝ (⊤ : ℕ∞) (smc_To p i H) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ H) := h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have c : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) fun x : R5 => x j := fun j => by fun_prop
  have v : ContDiff ℝ (⊤ : ℕ∞) fun x : R5 => (x 0 + 1) • ev i.succ - x i.succ • (x + ev 0) :=
    (((c 0).add contDiff_const).smul contDiff_const).sub ((c i.succ).smul (contDiff_id.add contDiff_const))
  exact ((contDiff_const.mul (c i.succ)).mul h).add (h1.clm_apply v)

/-- `W^p H∘st`. -/
noncomputable def smc_u (p : ℕ) (H : R5 → ℝ) (y : Fin 4 → ℝ) : ℝ := W y ^ p * H (st y)

lemma smc_tgE (i : Fin 4) (y : Fin 4 → ℝ) : (st y 0 + 1) • ev i.succ - st y i.succ • (st y + ev 0) = tg i y := by
  rw [st_0, st_s]; unfold tg; module

lemma smc_u_d {p : ℕ} (i : Fin 4) {H : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) H) (y : Fin 4 → ℝ) (s : ℝ) : HasDerivAt (fun s => smc_u p H (ln y i s)) (smc_u p (smc_To p i H) (ln y i s)) s := by
  refine shift_deriv y i (f := smc_u p H) (g := smc_u p (smc_To p i H)) (fun y => ?_) s
  have h1 := (W_line y i).pow p
  have h2 : HasDerivAt (fun s => H (st (ln y i s))) (fderiv ℝ H (st y) (tg i y)) 0 := by
    have a : HasFDerivAt H (fderiv ℝ H (st (ln y i 0))) (st (ln y i 0)) := ((h.differentiable (by simp)) _).hasFDerivAt
    have := a.comp_hasDerivAt (0 : ℝ) (st_line y i)
    rwa [ln_zero] at this
  refine (h1.mul h2).congr_deriv ?_
  unfold smc_u smc_To
  rw [smc_tgE, st_s, ln_zero]
  simp only [Pi.pow_apply, ln_zero]
  rcases p with _ | p
  · simp
  · rw [Nat.add_sub_cancel]; push_cast; ring

lemma smc_Hb {H : R5 → ℝ} (h : Continuous H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |H (st y)| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : R5) 1).exists_bound_of_continuousOn h.continuousOn
  exact ⟨|M|, abs_nonneg _, fun y => (hM _ (by simp [st_norm])).trans (le_abs_self _)⟩

/-- `W` is slowly varying. -/
lemma smc_Wln (y : Fin 4 → ℝ) (i : Fin 4) {s : ℝ} (hs : |s| ≤ 1) : W (ln y i s) ≤ 4 * W y := by
  have h : ∑ j, ln y i s j ^ 2 = ∑ j, y j ^ 2 + 2 * s * y i + s ^ 2 := by
    have : ∀ j, ln y i s j ^ 2 = y j ^ 2 + if j = i then 2 * s * y i + s ^ 2 else 0 := fun j => by
      unfold ln
      by_cases h : j = i
      · subst h; simp; ring
      · simp [Pi.single_apply, h]
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; ring
  have hy : y i ^ 2 ≤ ∑ j, y j ^ 2 := single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have s2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
  have n0 : 0 ≤ ∑ j, ln y i s j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n1 : 0 ≤ ∑ j, y j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold W
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith), h]
  nlinarith [sq_nonneg (y i + 2 * s)]

lemma smc_mv {g g' : ℝ → ℝ} {a M : ℝ} (h : ∀ s, HasDerivAt g (g' s) s) (b : ∀ s, |s| ≤ a → |g' s| ≤ M) {s : ℝ} (hs : |s| ≤ a) : |g s - g 0| ≤ M * |s| := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans hs
  have := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := M) (fun x _ => (h x).hasDerivWithinAt) (fun x hx => b x (abs_le.2 hx)) (x := 0) (y := s) ⟨by linarith, a0⟩ (abs_le.1 hs)
  simpa using this

/-- First and second differences with the weight. -/
theorem smc_tay (p : ℕ) {H : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) H) : ∃ C : ℝ, 0 ≤ C ∧ (∀ y, |smc_u p H y| ≤ C * W y ^ p) ∧ (∀ y i, |smc_u p (smc_To p i (smc_To p i H)) y| ≤ C * W y ^ p) ∧
    ∀ (y : Fin 4 → ℝ) (i : Fin 4) (a : ℝ), 0 ≤ a → a ≤ 1 → (∀ s, |s| ≤ a → |smc_u p H (ln y i s) - smc_u p H y| ≤ C * a * W y ^ p) ∧
      |smc_u p H (ln y i a) + smc_u p H (ln y i (-a)) - 2 * smc_u p H y - a ^ 2 * smc_u p (smc_To p i (smc_To p i H)) y| ≤ C * a ^ 3 * W y ^ p := by
  obtain ⟨C0, c0, h0⟩ := smc_Hb h.continuous
  choose C1 c1 h1 using fun i => smc_Hb (smc_To_s (p := p) (i := i) h).continuous
  choose C2 c2 h2 using fun i => smc_Hb (smc_To_s (p := p) (i := i) (smc_To_s (p := p) (i := i) h)).continuous
  choose C3 c3 h3 using fun i => smc_Hb (smc_To_s (p := p) (i := i) (smc_To_s (p := p) (i := i) (smc_To_s (p := p) (i := i) h))).continuous
  set C := C0 + ∑ i, C1 i + ∑ i, C2 i + ∑ i, C3 i with hC
  have s1 : 0 ≤ ∑ i, C1 i := sum_nonneg fun i _ => c1 i
  have s2 : 0 ≤ ∑ i, C2 i := sum_nonneg fun i _ => c2 i
  have s3 : 0 ≤ ∑ i, C3 i := sum_nonneg fun i _ => c3 i
  have C0' : 0 ≤ C := by positivity
  have l1 : ∀ i, C1 i ≤ C := fun i => by have := single_le_sum (fun j _ => c1 j) (mem_univ i); linarith
  have l2 : ∀ i, C2 i ≤ C := fun i => by have := single_le_sum (fun j _ => c2 j) (mem_univ i); linarith
  have l3 : ∀ i, C3 i ≤ C := fun i => by have := single_le_sum (fun j _ => c3 j) (mem_univ i); linarith
  have Wp : ∀ y, 0 < W y ^ p := fun y => pow_pos (W_pos y) p
  have ab : ∀ {G : R5 → ℝ} {c : ℝ}, (∀ y, |G (st y)| ≤ c) → ∀ y, |smc_u p G y| ≤ c * W y ^ p := fun hG y => by
    unfold smc_u; rw [abs_mul, abs_of_pos (Wp y), mul_comm]; exact mul_le_mul_of_nonneg_right (hG y) (Wp y).le
  have ss : ∀ (y : Fin 4 → ℝ) (i : Fin 4) {s : ℝ}, |s| ≤ 1 → W (ln y i s) ^ p ≤ 4 ^ p * W y ^ p := fun y i s hs => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (W_pos _).le (smc_Wln y i hs) p
  have q1 : (1 : ℝ) ≤ 4 ^ p := one_le_pow₀ (by norm_num)
  have Cq : C ≤ 2 * 4 ^ p * C := by nlinarith
  refine ⟨2 * 4 ^ p * C, by positivity, fun y => ?_, fun y i => ?_, fun y i a a0 a1 => ⟨fun s hs => ?_, ?_⟩⟩
  · exact (ab h0 y).trans (mul_le_mul_of_nonneg_right (by linarith) (Wp y).le)
  · exact (ab (h2 i) y).trans (mul_le_mul_of_nonneg_right ((l2 i).trans Cq) (Wp y).le)
  · have := smc_mv (g := fun s => smc_u p H (ln y i s)) (M := C * (4 ^ p * W y ^ p)) (smc_u_d i h y) (fun s hs => (ab (h1 i) _).trans (mul_le_mul (l1 i) (ss y i (hs.trans a1)) (Wp _).le C0')) hs
    simp only [ln_zero] at this
    refine this.trans ?_
    have w := Wp y
    calc _ ≤ C * (4 ^ p * W y ^ p) * a := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 2 * (C * (4 ^ p * W y ^ p) * a) := by have : 0 ≤ C * (4 ^ p * W y ^ p) * a := by positivity
                                                linarith
      _ = _ := by ring
  · set M := C * (4 ^ p * W y ^ p) with hM
    have M0 : 0 ≤ M := by have := Wp y; positivity
    have g0 := smc_u_d (p := p) i h y
    have g1 := smc_u_d (p := p) i (smc_To_s (p := p) (i := i) h) y
    have g2 := smc_u_d (p := p) i (smc_To_s (p := p) (i := i) (smc_To_s (p := p) (i := i) h)) y
    set f0 := fun s => smc_u p H (ln y i s) with e0
    set f1 := fun s => smc_u p (smc_To p i H) (ln y i s) with e1
    set f2 := fun s => smc_u p (smc_To p i (smc_To p i H)) (ln y i s) with e2
    have b3 : ∀ s, |s| ≤ a → |f2 s - f2 0| ≤ M * |s| := fun s hs => smc_mv g2 (fun s hs => (ab (h3 i) _).trans (mul_le_mul (l3 i) (ss y i (hs.trans a1)) (Wp _).le C0')) hs
    have ng : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -s) (-1) s := fun s => (hasDerivAt_id s).neg
    have b2 : ∀ s, |s| ≤ a → |f1 s - f1 (-s) - 2 * s * f2 0| ≤ 2 * M * a * |s| := fun s hs => by
      have := smc_mv (g := fun s => f1 s - f1 (-s) - 2 * s * f2 0) (g' := fun s => f2 s + f2 (-s) - 2 * f2 0) (a := a) (M := 2 * M * a) (fun s => by
        have k1 := (g1 (-s)).comp s (ng s)
        have k2 := (((hasDerivAt_id s).const_mul 2).mul_const (f2 0))
        refine (((g1 s).sub k1).sub k2).congr_deriv ?_
        simp only [e2]; ring) (fun s hs => ?_) hs
      · simpa using this
      · have k1 := abs_le.1 (b3 s hs); have k2 := abs_le.1 (b3 (-s) (by rwa [abs_neg])); rw [abs_neg] at k2
        have : M * |s| ≤ M * a := mul_le_mul_of_nonneg_left hs M0
        rw [abs_le]; constructor <;> linarith
    have b1 := smc_mv (g := fun s => f0 s + f0 (-s) - 2 * f0 0 - s ^ 2 * f2 0) (g' := fun s => f1 s - f1 (-s) - 2 * s * f2 0) (a := a) (M := 2 * M * a * a) (s := a) (fun s => by
        have k1 := (g0 (-s)).comp s (ng s)
        have k2 := (((hasDerivAt_id s).pow 2).mul_const (f2 0))
        refine ((((g0 s).add k1).sub_const (2 * f0 0)).sub k2).congr_deriv ?_
        simp only [e1, id, Pi.pow_apply]; push_cast; ring) (fun s hs => (b2 s hs).trans (mul_le_mul_of_nonneg_left hs (by positivity))) (by rw [abs_of_nonneg a0])
    simp only [e0, e2, neg_zero, ln_zero, abs_of_nonneg a0] at b1
    refine le_trans (le_of_eq ?_) (b1.trans (le_of_eq (by rw [hM]; ring)))
    congr 1; ring

/-- The gradient of `W H∘st` is smaller: `C W/r`. -/
theorem smc_grad {H : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Fin 4 → ℝ) (i : Fin 4) (a : ℝ), 0 ≤ a → a ≤ 1 / 4 → 1 ≤ bx_nr y →
    ∀ s, |s| ≤ a → |smc_u 1 H (ln y i s) - smc_u 1 H y| ≤ C * a * (W y / bx_nr y) := by
  obtain ⟨C0, c0, h0⟩ := smc_Hb h.continuous
  have h1 : Continuous (fderiv ℝ H) := h.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : R5) 1).exists_bound_of_continuousOn h1.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (st 0) (by simp [st_norm]))
  have key : ∀ y : Fin 4 → ℝ, 0 < bx_nr y → ∀ i, |smc_u 1 (smc_To 1 i H) y| ≤ (6 * M + 2 * C0) * (W y / bx_nr y) + 2 * M * (W y * W y) := fun y r0 i => by
    have w := W_pos y
    have r2 : bx_nr y ^ 2 = ∑ j, y j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have wd := W_den y
    rw [← r2] at wd
    have yi : |y i| ≤ bx_nr y := by
      refine Real.abs_le_sqrt ?_
      exact single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have wy : |W y * y i| ≤ 2 / bx_nr y := by
      rw [abs_mul, abs_of_pos w, le_div_iff₀ r0]
      calc _ ≤ W y * bx_nr y * bx_nr y := by gcongr
        _ ≤ 2 := by nlinarith
    have n1 : ‖(ev i.succ : R5)‖ ≤ 1 := by unfold ev; simp
    have n0 : ‖(ev 0 : R5)‖ ≤ 1 := by unfold ev; simp
    have nt : ‖tg i y‖ ≤ W y + 2 * (2 / bx_nr y) := by
      rw [← smc_tgE, st_0, st_s]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, sub_add_cancel, abs_of_pos w]
      have n2 : ‖st y + ev 0‖ ≤ 2 := (norm_add_le _ _).trans (by rw [st_norm]; linarith)
      have n3 : |W y * y i| * ‖st y + ev 0‖ ≤ 2 / bx_nr y * 2 := mul_le_mul wy n2 (norm_nonneg _) (by positivity)
      have n4 : W y * ‖(ev i.succ : R5)‖ ≤ W y * 1 := mul_le_mul_of_nonneg_left n1 w.le
      linarith
    have b1 : |fderiv ℝ H (st y) (tg i y)| ≤ M * (W y + 2 * (2 / bx_nr y)) := by
      have := (fderiv ℝ H (st y)).le_opNorm (tg i y)
      rw [Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul (hM _ (by simp [st_norm])) nt (norm_nonneg _) M0)
    have b2 : |W y * y i * H (st y)| ≤ 2 / bx_nr y * C0 := by rw [abs_mul]; exact mul_le_mul wy (h0 y) (abs_nonneg _) (by positivity)
    unfold smc_u smc_To
    rw [smc_tgE, st_s, pow_one, abs_mul, abs_of_pos w]
    have b3 : |-((1 : ℕ) : ℝ) * (W y * y i) * H (st y) + fderiv ℝ H (st y) (tg i y)| ≤ 2 / bx_nr y * C0 + M * (W y + 2 * (2 / bx_nr y)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ b1)
      refine le_trans (le_of_eq ?_) b2
      rw [show -((1 : ℕ) : ℝ) * (W y * y i) * H (st y) = -(W y * y i * H (st y)) by push_cast; ring, abs_neg]
    calc _ ≤ W y * (2 / bx_nr y * C0 + M * (W y + 2 * (2 / bx_nr y))) := mul_le_mul_of_nonneg_left b3 w.le
      _ = (4 * M + 2 * C0) * (W y / bx_nr y) + M * (W y * W y) := by ring
      _ ≤ _ := by have : 0 ≤ W y / bx_nr y := by positivity
                  have := mul_pos w w; nlinarith [mul_nonneg M0 this.le, mul_nonneg M0 ‹0 ≤ W y / bx_nr y›]
  refine ⟨100 * (6 * M + 2 * C0), by positivity, fun y i a a0 a1 r1 s hs => ?_⟩
  have w := W_pos y
  have rr : ∀ s, |s| ≤ a → 2 / 3 * bx_nr y ≤ bx_nr (ln y i s) := fun s hs => by
    have h : ∑ j, ln y i s j ^ 2 = ∑ j, y j ^ 2 + 2 * s * y i + s ^ 2 := by
      have : ∀ j, ln y i s j ^ 2 = y j ^ 2 + if j = i then 2 * s * y i + s ^ 2 else 0 := fun j => by
        unfold ln
        by_cases h : j = i
        · subst h; simp; ring
        · simp [Pi.single_apply, h]
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; ring
    have r2 : bx_nr y ^ 2 = ∑ j, y j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have yi : |y i| ≤ bx_nr y := Real.abs_le_sqrt (single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
    refine Real.le_sqrt_of_sq_le ?_
    rw [h, ← r2]
    have e : -(1 / 4 * bx_nr y) ≤ s * y i := by
      have := neg_abs_le (s * y i); rw [abs_mul] at this
      have : |s| * |y i| ≤ 1 / 4 * bx_nr y := mul_le_mul (hs.trans a1) yi (abs_nonneg _) (by norm_num)
      linarith
    nlinarith [sq_nonneg s]
  have := smc_mv (g := fun s => smc_u 1 H (ln y i s)) (M := 100 * (6 * M + 2 * C0) * (W y / bx_nr y)) (smc_u_d i h y) (fun s hs => ?_) hs
  · simp only [ln_zero] at this
    refine this.trans ?_
    calc _ ≤ 100 * (6 * M + 2 * C0) * (W y / bx_nr y) * a := by gcongr
      _ = _ := by ring
  · have r3 := rr s hs
    have r0 : 0 < bx_nr (ln y i s) := by linarith
    have w1 := smc_Wln y i (hs.trans (a1.trans (by norm_num)))
    have w0 := W_pos (ln y i s)
    refine (key _ r0 i).trans ?_
    have t1 : W (ln y i s) / bx_nr (ln y i s) ≤ 6 * (W y / bx_nr y) := by
      rw [mul_div_assoc', div_le_div_iff₀ r0 (by linarith)]; nlinarith
    have wl : W y ≤ 2 / bx_nr y := by
      have r2 : bx_nr y ^ 2 = ∑ j, y j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
      have wd := W_den y
      rw [← r2] at wd
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have t2 : W (ln y i s) * W (ln y i s) ≤ 32 * (W y / bx_nr y) := by
      calc _ ≤ 4 * W y * (4 * W y) := mul_le_mul w1 w1 w0.le (by positivity)
        _ ≤ 4 * W y * (4 * (2 / bx_nr y)) := by gcongr
        _ = _ := by ring
    have q0 : 0 ≤ W y / bx_nr y := by have : 0 < bx_nr y := by linarith
                                      positivity
    calc _ ≤ (6 * M + 2 * C0) * (6 * (W y / bx_nr y)) + 2 * M * (32 * (W y / bx_nr y)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg M0 q0, mul_nonneg c0 q0]

/-- The second derivatives of `W H∘st`, and their sum. -/
theorem smc_lapW {H : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) H) (y : Fin 4 → ℝ) : ∑ i, smc_u 1 (smc_To 1 i (smc_To 1 i H)) y = -(W y ^ 3 * (-sphLap H (stereo y) + 2 * H (stereo y))) := by
  have h2 : ContDiff ℝ 2 H := by first | exact_mod_cast contDiff_infty.1 h 2 | exact h.of_le (by norm_num) | exact h.of_le (by simp)
  rw [← DSTriviality.S4.d2_sum h2]
  refine sum_congr rfl fun i _ => ?_
  have e : ∀ y, smc_u 1 (smc_To 1 i H) y = d1 H i y := fun y => by
    have a := d1_line h2 y i
    have b := smc_u_d (p := 1) i h y 0
    rw [ln_zero] at b
    refine b.unique (a.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp only [smc_u, pow_one, ext_st]
  have a := d2_line h2 y i
  have b := smc_u_d (p := 1) i (smc_To_s (p := 1) (i := i) h) y 0
  rw [ln_zero] at b
  refine b.unique (a.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  exact e _
end Rg
