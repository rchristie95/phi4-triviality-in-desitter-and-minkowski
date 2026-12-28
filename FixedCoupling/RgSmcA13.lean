import FixedCoupling.RgSmcA5

/-!
# Prop. S, part 13: the cutoff `η` (`1` for `|y| ≤ 2ρ`, `0` for `|y| ≥ 3ρ`) and its commutator with `n⁻² - Δ`
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

lemma smc_st : ∃ C, 0 ≤ C ∧ (∀ v, |deriv Real.smoothTransition v| ≤ C) ∧ ∀ v h, |Real.smoothTransition (v + h) - Real.smoothTransition v - deriv Real.smoothTransition v * h| ≤ C * h ^ 2 := by
  set φ := Real.smoothTransition with hφ
  have cd : ContDiff ℝ 2 φ := Real.smoothTransition.contDiff
  have cd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv (n := 1).1 cd).2.2
  have z0 : ∀ v, v ∉ Set.Icc (0 : ℝ) 1 → deriv φ v = 0 := fun v hv => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with h | h
    · have : φ =ᶠ[𝓝 v] fun _ => 0 := (gt_mem_nhds h).mono fun u hu => Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
      rw [this.deriv_eq, deriv_const]
    · have : φ =ᶠ[𝓝 v] fun _ => 1 := (lt_mem_nhds h).mono fun u hu => Real.smoothTransition.one_of_one_le (le_of_lt hu)
      rw [this.deriv_eq, deriv_const]
  have s1 : HasCompactSupport (deriv φ) := HasCompactSupport.intro isCompact_Icc z0
  obtain ⟨C1, h1⟩ := s1.exists_bound_of_continuous cd1.continuous
  obtain ⟨C2, h2⟩ := s1.deriv.exists_bound_of_continuous (cd1.continuous_deriv le_rfl)
  have C10 : 0 ≤ C1 := (norm_nonneg _).trans (h1 0)
  have C20 : 0 ≤ C2 := (norm_nonneg _).trans (h2 0)
  have lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C2 * |u - v| := fun u v =>
    Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv φ) (s := Set.univ) (fun x _ => (cd1.differentiable one_ne_zero).differentiableAt) (fun x _ => h2 x) convex_univ (Set.mem_univ v) (Set.mem_univ u)
  refine ⟨C1 + C2, by positivity, fun v => (h1 v).trans (by linarith), fun v h => ?_⟩
  have k := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => φ (v + t) - deriv φ v * t) (s := Set.uIcc 0 h) (C := C2 * |h|) (x := 0) (y := h)
    (fun t _ => ((cd.differentiable (by norm_num)).differentiableAt.comp t (by fun_prop)).sub (by fun_prop)) (fun t ht => by
      have d : HasDerivAt (fun t => φ (v + t) - deriv φ v * t) (deriv φ (v + t) - deriv φ v) t := by
        have a1 : HasDerivAt φ (deriv φ (v + t)) (v + t) := (cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
        have a2 := a1.comp_const_add v t
        have a3 := (hasDerivAt_id t).const_mul (deriv φ v)
        rw [mul_one] at a3
        exact a2.sub a3
      rw [d.deriv, Real.norm_eq_abs]
      refine (lip _ _).trans ?_
      rw [add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_left ?_ C20
      have := Set.abs_sub_left_of_mem_uIcc ht
      simpa using this) (convex_uIcc 0 h) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [add_zero, mul_zero, sub_zero, Real.norm_eq_abs] at k
  have e : φ (v + h) - φ v - deriv φ v * h = φ (v + h) - deriv φ v * h - φ v := by ring
  rw [e]
  refine k.trans ?_
  have : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
  calc _ = C2 * h ^ 2 := by rw [mul_assoc, this]
    _ ≤ _ := by nlinarith [sq_nonneg h]

/-- `ζ = 1` for `v ≤ 4`, `0` for `v ≥ 9`. -/
noncomputable def smc_ζ (v : ℝ) : ℝ := 1 - Real.smoothTransition ((v - 4) / 5)
lemma smc_ζ1 {v : ℝ} (h : v ≤ 4) : smc_ζ v = 1 := by unfold smc_ζ; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
lemma smc_ζ0 {v : ℝ} (h : 9 ≤ v) : smc_ζ v = 0 := by unfold smc_ζ; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
lemma smc_ζ01 (v : ℝ) : 0 ≤ smc_ζ v ∧ smc_ζ v ≤ 1 := by
  unfold smc_ζ; have := Real.smoothTransition.nonneg ((v - 4) / 5); have := Real.smoothTransition.le_one ((v - 4) / 5); constructor <;> linarith
lemma smc_ζt : ∃ C, 0 ≤ C ∧ ∃ ζ' : ℝ → ℝ, (∀ v, |ζ' v| ≤ C) ∧ ∀ v h, |smc_ζ (v + h) - smc_ζ v - ζ' v * h| ≤ C * h ^ 2 := by
  obtain ⟨C, C0, h1, h2⟩ := smc_st
  refine ⟨C, C0, fun v => -(deriv Real.smoothTransition ((v - 4) / 5) / 5), fun v => ?_, fun v h => ?_⟩
  · rw [abs_neg, abs_div]; refine (div_le_self (abs_nonneg _) (by norm_num)).trans (h1 _)
  · have k := h2 ((v - 4) / 5) (h / 5)
    unfold smc_ζ
    have e : 1 - Real.smoothTransition ((v + h - 4) / 5) - (1 - Real.smoothTransition ((v - 4) / 5)) - -(deriv Real.smoothTransition ((v - 4) / 5) / 5) * h =
      -(Real.smoothTransition ((v - 4) / 5 + h / 5) - Real.smoothTransition ((v - 4) / 5) - deriv Real.smoothTransition ((v - 4) / 5) * (h / 5)) := by
      rw [show (v + h - 4) / 5 = (v - 4) / 5 + h / 5 by ring]; ring
    rw [e, abs_neg]
    refine k.trans ?_
    rw [div_pow]; have := mul_nonneg C0 (sq_nonneg h); linarith

noncomputable def smc_cut {n : ℕ} [NeZero n] (a ρ : ℝ) (y : norm_Site 4 n) : ℝ := smc_ζ (smc_r a y ^ 2 / ρ ^ 2)

set_option maxHeartbeats 1600000 in
/-- The commutator. -/
theorem smc_comm : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a ρ : ℝ), 0 < a → 0 < ρ → 4 * a ≤ ρ → 12 * ρ ≤ a * n → ∀ (g : norm_Site 4 n → ℝ) (y : norm_Site 4 n),
    ((smc_r a y ≤ 3 / 2 * ρ ∨ 4 * ρ ≤ smc_r a y) → smc_H (fun z => smc_cut a ρ z * g z) y = smc_cut a ρ y * smc_H g y) ∧
    ∀ G₀ G₁ : ℝ, |g y| ≤ G₀ → (∀ i (σ : ℤ), σ = 1 ∨ σ = -1 → |g (y + Pi.single i (σ : ZMod n)) - g y| ≤ G₁) → smc_r a y ≤ 4 * ρ →
      |smc_H (fun z => smc_cut a ρ z * g z) y - smc_cut a ρ y * smc_H g y| ≤ C * (a ^ 2 / ρ ^ 2 * G₀ + a / ρ * G₁) := by
  obtain ⟨C, C0, ζ', h1, h2⟩ := smc_ζt
  refine ⟨4 * (170 * C) + 8 * (90 * C), by positivity, fun n _ a ρ a0 ρ0 aρ hP g y => ?_⟩
  have n12 : 12 ≤ n := by
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have : (12 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set r := smc_r a y with hr
  have r0 : 0 ≤ r := smc_r_nn y
  set v := r ^ 2 / ρ ^ 2 with hv
  -- the value at a neighbour
  have nb : ∀ i (σ : ℤ), σ = 1 ∨ σ = -1 → smc_cut a ρ (y + Pi.single i (σ : ZMod n)) = smc_ζ (v + (2 * a * (σ * smc_t a y i) + a ^ 2) / ρ ^ 2) := fun i σ hσ => by
    have k := smc_nbr a0 n12 y i σ hσ
    simp only at k
    have e : v + (2 * a * (σ * smc_t a y i) + a ^ 2) / ρ ^ 2 = (smc_r a y ^ 2 + 2 * a * (σ * smc_t a y i) + a ^ 2) / ρ ^ 2 := by rw [hv, ← add_div, hr]; ring_nf
    rw [e]; unfold smc_cut
    rcases k with k | ⟨k1, k2⟩
    · rw [k]
    · have q : 9 * ρ ^ 2 ≤ (a * n) ^ 2 / 16 := by have := pow_le_pow_left₀ (by positivity) hP 2; nlinarith
      rw [smc_ζ0, smc_ζ0]
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
  have com : smc_H (fun z => smc_cut a ρ z * g z) y - smc_cut a ρ y * smc_H g y = -∑ i, ((smc_cut a ρ (y + Pi.single i 1) + smc_cut a ρ (y - Pi.single i 1) - 2 * smc_cut a ρ y) * g y +
      ((smc_cut a ρ (y + Pi.single i 1) - smc_cut a ρ y) * (g (y + Pi.single i 1) - g y) + (smc_cut a ρ (y - Pi.single i 1) - smc_cut a ρ y) * (g (y - Pi.single i 1) - g y))) := by
    unfold smc_H
    have : smc_cut a ρ y * (((n : ℝ) ^ 2)⁻¹ * g y + ∑ i, (2 * g y - g (y + Pi.single i 1) - g (y - Pi.single i 1))) = ((n : ℝ) ^ 2)⁻¹ * (smc_cut a ρ y * g y) + ∑ i, smc_cut a ρ y * (2 * g y - g (y + Pi.single i 1) - g (y - Pi.single i 1)) := by rw [← mul_sum]; ring
    rw [this, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have nb1 : ∀ i, smc_cut a ρ (y + Pi.single i 1) = smc_ζ (v + (2 * a * smc_t a y i + a ^ 2) / ρ ^ 2) := fun i => by simpa using nb i 1 (Or.inl rfl)
  have nb2 : ∀ i, smc_cut a ρ (y - Pi.single i 1) = smc_ζ (v + (-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2) := fun i => by
    have := nb i (-1) (Or.inr rfl)
    simpa [Pi.single_neg, ← sub_eq_add_neg] using this
  have ct : smc_cut a ρ y = smc_ζ v := rfl
  have ti : ∀ i, |smc_t a y i| ≤ r := fun i => by
    refine abs_le_of_sq_le_sq ?_ r0
    rw [hr, ← smc_r2]; exact single_le_sum (f := fun i => smc_t a y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  constructor
  · intro h
    have z1 : ∀ i, smc_cut a ρ (y + Pi.single i 1) = smc_cut a ρ y ∧ smc_cut a ρ (y - Pi.single i 1) = smc_cut a ρ y := fun i => by
      have ht := abs_le.1 (ti i)
      rw [nb1, nb2, ct, hv, ← add_div, ← add_div]
      rcases h with h | h
      · have q1 : r ^ 2 ≤ 9 / 4 * ρ ^ 2 := by have := pow_le_pow_left₀ r0 h 2; nlinarith
        have q2 : 2 * a * r + a ^ 2 ≤ ρ ^ 2 := by nlinarith [mul_le_mul aρ h r0 ρ0.le]
        have q3 : 0 ≤ a * (r - smc_t a y i) := mul_nonneg a0.le (by linarith)
        have q4 : 0 ≤ a * (r + smc_t a y i) := mul_nonneg a0.le (by linarith)
        rw [smc_ζ1 (v := r ^ 2 / ρ ^ 2) (by rw [div_le_iff₀ (by positivity)]; nlinarith), smc_ζ1 (by rw [div_le_iff₀ (by positivity)]; nlinarith), smc_ζ1 (by rw [div_le_iff₀ (by positivity)]; nlinarith)]
        exact ⟨rfl, rfl⟩
      · have q2 : 9 * ρ ^ 2 ≤ r ^ 2 - 2 * a * r := by
          have : 0 ≤ (r - 4 * ρ) * (r + 4 * ρ - 2 * a) := mul_nonneg (by linarith) (by linarith)
          nlinarith [mul_nonneg ρ0.le (by linarith : 0 ≤ ρ - 4 * a)]
        have q3 : 0 ≤ a * (r - smc_t a y i) := mul_nonneg a0.le (by linarith)
        have q4 : 0 ≤ a * (r + smc_t a y i) := mul_nonneg a0.le (by linarith)
        have q5 : 0 ≤ a * r := by positivity
        rw [smc_ζ0 (v := r ^ 2 / ρ ^ 2) (by rw [le_div_iff₀ (by positivity)]; nlinarith), smc_ζ0 (by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg a]), smc_ζ0 (by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg a])]
        exact ⟨rfl, rfl⟩
    rw [← sub_eq_zero, com, neg_eq_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [(z1 i).1, (z1 i).2]; ring
  · intro G₀ G₁ g0 g1 hr4
    have G0 : 0 ≤ G₀ := (abs_nonneg _).trans g0
    have G1 : 0 ≤ G₁ := (abs_nonneg _).trans (g1 0 1 (Or.inl rfl))
    set q := a / ρ with hq
    have q0 : 0 < q := by positivity
    have q1 : q ≤ 1 / 4 := by rw [hq, div_le_iff₀ ρ0]; linarith
    have hb : ∀ i, |(2 * a * smc_t a y i + a ^ 2) / ρ ^ 2| ≤ 9 * q ∧ |(-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2| ≤ 9 * q := fun i => by
      have t4 := abs_le.1 ((ti i).trans hr4)
      have e : 9 * q = 9 * (a * ρ) / ρ ^ 2 := by rw [hq]; field_simp
      have k1 : a * smc_t a y i ≤ a * (4 * ρ) := mul_le_mul_of_nonneg_left t4.2 a0.le
      have k2 : a * -(4 * ρ) ≤ a * smc_t a y i := mul_le_mul_of_nonneg_left t4.1 a0.le
      have k3 : a ^ 2 ≤ a * ρ := by nlinarith
      rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < ρ ^ 2), e]
      constructor <;> refine div_le_div_of_nonneg_right ?_ (by positivity) <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg a]
    have one : ∀ h, |h| ≤ 9 * q → |smc_ζ (v + h) - smc_ζ v| ≤ 90 * C * q := fun h hh => by
      have k := h2 v h
      have e : smc_ζ (v + h) - smc_ζ v = (smc_ζ (v + h) - smc_ζ v - ζ' v * h) + ζ' v * h := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have k3 : |ζ' v * h| ≤ C * (9 * q) := by rw [abs_mul]; exact mul_le_mul (h1 v) hh (abs_nonneg _) C0
      have k4 : h ^ 2 ≤ (9 * q) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
      have k5 := mul_le_mul_of_nonneg_left k4 C0
      have k6 : C * (q * q) ≤ C * (1 / 4 * q) := by gcongr
      nlinarith [mul_nonneg C0 q0.le]
    have term : ∀ i, |(smc_cut a ρ (y + Pi.single i 1) + smc_cut a ρ (y - Pi.single i 1) - 2 * smc_cut a ρ y) * g y +
      ((smc_cut a ρ (y + Pi.single i 1) - smc_cut a ρ y) * (g (y + Pi.single i 1) - g y) + (smc_cut a ρ (y - Pi.single i 1) - smc_cut a ρ y) * (g (y - Pi.single i 1) - g y))| ≤
        170 * C * q ^ 2 * G₀ + 2 * (90 * C * q * G₁) := fun i => by
      obtain ⟨b1, b2⟩ := hb i
      have g2 := g1 i 1 (Or.inl rfl)
      have g3 := g1 i (-1) (Or.inr rfl)
      simp only [Int.cast_one, Int.cast_neg, Pi.single_neg, ← sub_eq_add_neg] at g2 g3
      rw [nb1, nb2, ct]
      have d1 := one _ b1
      have d2 := one _ b2
      have d3 : |smc_ζ (v + (2 * a * smc_t a y i + a ^ 2) / ρ ^ 2) + smc_ζ (v + (-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2) - 2 * smc_ζ v| ≤ 170 * C * q ^ 2 := by
        have k1 := h2 v ((2 * a * smc_t a y i + a ^ 2) / ρ ^ 2)
        have k2 := h2 v ((-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2)
        have m1 : ((2 * a * smc_t a y i + a ^ 2) / ρ ^ 2) ^ 2 ≤ (9 * q) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
        have m2 : ((-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2) ^ 2 ≤ (9 * q) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
        have k3 : |ζ' v * (2 * q ^ 2)| ≤ C * (2 * q ^ 2) := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q ^ 2)]; exact mul_le_mul_of_nonneg_right (h1 v) (by positivity)
        have e : smc_ζ (v + (2 * a * smc_t a y i + a ^ 2) / ρ ^ 2) + smc_ζ (v + (-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2) - 2 * smc_ζ v =
          (smc_ζ (v + (2 * a * smc_t a y i + a ^ 2) / ρ ^ 2) - smc_ζ v - ζ' v * ((2 * a * smc_t a y i + a ^ 2) / ρ ^ 2)) +
          (smc_ζ (v + (-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2) - smc_ζ v - ζ' v * ((-(2 * a * smc_t a y i) + a ^ 2) / ρ ^ 2)) + ζ' v * (2 * q ^ 2) := by rw [hq]; field_simp; ring
        rw [e]
        refine (abs_add_three _ _ _).trans ?_
        have := mul_le_mul_of_nonneg_left m1 C0
        have := mul_le_mul_of_nonneg_left m2 C0
        nlinarith [mul_nonneg C0 (sq_nonneg q)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
      · rw [abs_mul]; exact mul_le_mul d3 g0 (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, two_mul (90 * C * q * G₁)]
        exact add_le_add (mul_le_mul d1 g2 (abs_nonneg _) (by positivity)) (mul_le_mul d2 g3 (abs_nonneg _) (by positivity))
    rw [com, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => term i).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_pow, ← hq]
    push_cast
    have t1 : 0 ≤ C * (q ^ 2 * G₀) := by positivity
    have t2 : 0 ≤ C * (q * G₁) := by positivity
    nlinarith
end Rg
