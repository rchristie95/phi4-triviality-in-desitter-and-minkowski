import FixedCoupling.RgSmcC38
import FixedCoupling.RgSmcC1
/-!
# The other modes, part C40: `(n⁻² - Δ)` on the torus of functions `W^p H∘st`, and of `g = cut · W G∘st`
-/
open MeasureTheory Finset Filter Topology FlatTriviality Matrix
open DSTriviality.S4 (W W_pos st ln)
set_option linter.unusedVariables false
namespace Rg
variable {n : ℕ} [NeZero n] {a : ℝ}

/-- Away from the faces a neighbour is a formal neighbour. -/
lemma smc_tor (a0 : 0 < a) (hn : 12 ≤ n) (y : norm_Site 4 n) (hy : 8 * smc_r a y ≤ a * n) (i : Fin 4) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    bx_torY a (y + Pi.single i (σ : ZMod n)) = ln (bx_torY a y) i (σ * a) := by
  funext j
  unfold bx_torY ln
  by_cases h : j = i
  · subst h
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
    rcases smc_vnb (y j) σ hσ with e | ⟨e1, e2⟩
    · rw [e]; push_cast; ring
    · exfalso
      have r1 : |a * ((y j).valMinAbs : ℝ)| ≤ smc_r a y := by
        have := smc_r2 (a := a) y
        refine abs_le_of_sq_le_sq ?_ (smc_r_nn y)
        rw [← this]
        exact single_le_sum (f := fun i => smc_t a y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
      have h1 : ((y j).valMinAbs + σ).natAbs ≤ (y j).valMinAbs.natAbs + 1 := by rcases hσ with rfl | rfl <;> omega
      have h2 : n ≤ 2 * (y j).valMinAbs.natAbs + 7 := by omega
      have h3 : ((y j).valMinAbs.natAbs : ℝ) = |((y j).valMinAbs : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
      rw [abs_mul, abs_of_pos a0, ← h3] at r1
      have h4 : a * (8 * ((y j).valMinAbs.natAbs : ℝ)) ≤ a * n := by linarith
      have h5 : 8 * (y j).valMinAbs.natAbs ≤ n := by exact_mod_cast le_of_mul_le_mul_left h4 a0
      omega
  · simp [Pi.single_apply, h]

/-- The function `W^p H∘st` on the torus. -/
noncomputable def smc_ut (p : ℕ) (H : R5 → ℝ) (a : ℝ) (y : norm_Site 4 n) : ℝ := smc_u p H (bx_torY a y)
lemma smc_WO (y : norm_Site 4 n) : W (bx_torY a y) = smc_O a y := rfl

theorem smc_Hu (p : ℕ) {H : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a : ℝ), 0 < a → a ≤ 1 / 4 → 12 ≤ n → 1 ≤ a * n → ∀ y : norm_Site 4 n,
    |smc_ut p H a y| ≤ C * smc_O a y ^ p ∧ (8 * smc_r a y ≤ a * n →
      |smc_H (smc_ut p H a) y + a ^ 2 * ∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y)| ≤ C * (a ^ 2 * (a + ((a * n) ^ 2)⁻¹)) * smc_O a y ^ p ∧
      |smc_H (smc_ut p H a) y| ≤ C * a ^ 2 * smc_O a y ^ p) := by
  obtain ⟨C, C0, h0, h2, ht⟩ := smc_tay p h
  refine ⟨10 * C, by positivity, fun n _ a a0 a1 hn hP y => ?_⟩
  have o : 0 < smc_O a y ^ p := pow_pos (smc_O_pos y) p
  have n0 : (0 : ℝ) < n := by have := NeZero.pos n; exact_mod_cast this
  have b0 : |smc_ut p H a y| ≤ C * smc_O a y ^ p := h0 _
  refine ⟨b0.trans (by nlinarith [mul_nonneg C0 o.le]), fun hy => ?_⟩
  have nb : ∀ i : Fin 4, smc_ut p H a (y + Pi.single i 1) = smc_u p H (ln (bx_torY a y) i a) ∧ smc_ut p H a (y - Pi.single i 1) = smc_u p H (ln (bx_torY a y) i (-a)) := fun i => by
    obtain ⟨e1, e2⟩ := smc_O_p y i (smc_ut p H a)
    rw [e1, e2]; unfold smc_ut
    rw [smc_tor a0 hn y hy i 1 (Or.inl rfl), smc_tor a0 hn y hy i (-1) (Or.inr rfl)]
    push_cast; rw [one_mul, neg_one_mul]; exact ⟨rfl, rfl⟩
  have e : smc_H (smc_ut p H a) y + a ^ 2 * ∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y) = ((n : ℝ) ^ 2)⁻¹ * smc_ut p H a y
      - ∑ i, (smc_u p H (ln (bx_torY a y) i a) + smc_u p H (ln (bx_torY a y) i (-a)) - 2 * smc_u p H (bx_torY a y) - a ^ 2 * smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y)) := by
    unfold smc_H
    simp only [fun i => (nb i).1, fun i => (nb i).2, sum_sub_distrib, sum_add_distrib, mul_sum]
    unfold smc_ut
    ring
  have t : |∑ i, (smc_u p H (ln (bx_torY a y) i a) + smc_u p H (ln (bx_torY a y) i (-a)) - 2 * smc_u p H (bx_torY a y) - a ^ 2 * smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y))| ≤ 4 * (C * a ^ 3 * smc_O a y ^ p) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (ht (bx_torY a y) i a a0.le (by linarith)).2).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have ni : ((n : ℝ) ^ 2)⁻¹ = a ^ 2 * ((a * n) ^ 2)⁻¹ := by field_simp
  have P0 : 0 < ((a * n) ^ 2)⁻¹ := by positivity
  have P1 : ((a * n) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP)
  have m : |((n : ℝ) ^ 2)⁻¹ * smc_ut p H a y| ≤ a ^ 2 * ((a * n) ^ 2)⁻¹ * (C * smc_O a y ^ p) := by
    rw [ni, abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left b0 (by positivity)
  have Co : 0 ≤ C * smc_O a y ^ p := mul_nonneg C0 o.le
  have b1 : |smc_H (smc_ut p H a) y + a ^ 2 * ∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y)| ≤ 4 * (C * smc_O a y ^ p) * (a ^ 2 * (a + ((a * n) ^ 2)⁻¹)) := by
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add m t).trans ?_)
    have : 0 ≤ a ^ 2 * ((a * n) ^ 2)⁻¹ * (C * smc_O a y ^ p) := by positivity
    calc _ ≤ 4 * (a ^ 2 * ((a * n) ^ 2)⁻¹ * (C * smc_O a y ^ p)) + 4 * (C * a ^ 3 * smc_O a y ^ p) := by linarith
      _ = _ := by ring
  have q0 : 0 ≤ C * smc_O a y ^ p * (a ^ 2 * (a + ((a * n) ^ 2)⁻¹)) := by positivity
  refine ⟨b1.trans (by nlinarith), ?_⟩
  have s : |a ^ 2 * ∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y)| ≤ 4 * (a ^ 2 * (C * smc_O a y ^ p)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    have : |∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y)| ≤ 4 * (C * smc_O a y ^ p) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h2 (bx_torY a y) i).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
  have b2 : 4 * (C * smc_O a y ^ p) * (a ^ 2 * (a + ((a * n) ^ 2)⁻¹)) ≤ 6 * (a ^ 2 * (C * smc_O a y ^ p)) := by
    have : a + ((a * n) ^ 2)⁻¹ ≤ 3 / 2 := by linarith
    have w : 0 ≤ C * smc_O a y ^ p * a ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this w]
  have := abs_sub (smc_H (smc_ut p H a) y + a ^ 2 * ∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y)) (a ^ 2 * ∑ i, smc_u p (smc_To p i (smc_To p i H)) (bx_torY a y))
  rw [add_sub_cancel_right] at this
  refine this.trans ((add_le_add (b1.trans b2) s).trans (le_of_eq (by ring)))

/-- **The direction.** `g = cut · W G∘st` with `-Δ G + (2 - κ) G = h₀` : `Hg/a² - κ Ω² g = Ω³ h₀` up to the tail, the shell and small terms. -/
theorem smc_dg {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a ρ : ℝ), 0 < a → a ≤ 1 / 4 → 1 ≤ ρ → 32 * ρ ≤ a * n → ∀ y : norm_Site 4 n,
      |smc_cut a ρ y * smc_ut 1 G a y| ≤ C * smc_O a y ∧ (3 * ρ ≤ smc_r a y → smc_cut a ρ y * smc_ut 1 G a y = 0) ∧
      |smc_H (fun y => smc_cut a ρ y * smc_ut 1 G a y) y| ≤ C * a ^ 2 * smc_O a y ∧ (4 * ρ < smc_r a y → smc_H (fun y => smc_cut a ρ y * smc_ut 1 G a y) y = 0) ∧
      |smc_O a y ^ 3 * h0 (stereo (bx_torY a y)) - (smc_H (fun y => smc_cut a ρ y * smc_ut 1 G a y) y / a ^ 2 - κ * smc_O a y ^ 2 * (smc_cut a ρ y * smc_ut 1 G a y))|
        ≤ C * ((if ρ ≤ smc_r a y then smc_O a y ^ 3 else 0) + (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) + (a + ((a * n) ^ 2)⁻¹) * smc_O a y) := by
  obtain ⟨Cu, u0, hu⟩ := smc_Hu 1 hG
  obtain ⟨Cg, g0, hg⟩ := smc_grad hG
  obtain ⟨Cc, c0, hc⟩ := smc_comm
  obtain ⟨Ch, h00, hh0⟩ := smc_Hb hh
  set D := Cc * (Cu + Cg) * 2 with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨1 + Cu + Ch + D, by linarith, fun n _ a ρ a0 a1 ρ1 hρ y => ?_⟩
  have n12 : 12 ≤ n := by
    have : (12 : ℝ) ≤ n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                              nlinarith
    exact_mod_cast this
  have hP : 1 ≤ a * n := by linarith
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨h1, h2⟩ := hu n a a0 a1 n12 hP y
  rw [pow_one] at h1 h2
  have O := smc_O_pos (a := a) y
  obtain ⟨z0, z1⟩ := smc_cut01 (a := a) ρ y
  obtain ⟨m1, m2⟩ := hc n a ρ a0 ρ0 (by linarith) (by linarith) (smc_ut 1 G a) y
  set g := fun y : norm_Site 4 n => smc_cut a ρ y * smc_ut 1 G a y with hgd
  have CO : 0 ≤ Cu * smc_O a y := by positivity
  have O2 : 0 < smc_O a y ^ 2 := by positivity
  have O3 : 0 < smc_O a y ^ 3 := by positivity
  have gb : |smc_cut a ρ y * smc_ut 1 G a y| ≤ Cu * smc_O a y := by
    rw [abs_mul, abs_of_nonneg z0]; exact (mul_le_of_le_one_left (abs_nonneg _) z1).trans h1
  have far : 4 * ρ < smc_r a y → smc_H g y = 0 := fun h => by rw [m1 (Or.inr h.le), smc_cut_0 ρ0 (by linarith), zero_mul]
  -- the commutator
  have cm : smc_r a y ≤ 4 * ρ → |smc_H g y - smc_cut a ρ y * smc_H (smc_ut 1 G a) y| ≤ a ^ 2 * (D * (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0)) ∧ |smc_H g y - smc_cut a ρ y * smc_H (smc_ut 1 G a) y| ≤ a ^ 2 * (D * smc_O a y) := fun h4 => by
    by_cases h : smc_r a y ≤ 3 / 2 * ρ
    · rw [m1 (Or.inl h), sub_self, abs_zero]
      exact ⟨mul_nonneg (sq_nonneg a) (mul_nonneg D0 (by split_ifs <;> positivity)), by positivity⟩
    push Not at h
    have r1 : 1 ≤ bx_nr (bx_torY a y) := by change 1 ≤ smc_r a y; linarith
    have rρ : ρ ≤ smc_r a y := by linarith
    have r8 : 8 * smc_r a y ≤ a * n := by linarith
    have m := m2 (Cu * smc_O a y) (Cg * a * (smc_O a y / ρ)) h1 (fun i σ hσ => by
      have : smc_ut 1 G a (y + Pi.single i (σ : ZMod n)) = smc_u 1 G (ln (bx_torY a y) i (σ * a)) := by unfold smc_ut; rw [smc_tor a0 n12 y r8 i σ hσ]
      rw [this]
      refine (hg (bx_torY a y) i a a0.le a1 r1 (σ * a) (le_of_eq ?_)).trans ?_
      · rcases hσ with rfl | rfl <;> simp [abs_of_pos a0]
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_left O.le ρ0 rρ) h4
    have m' : |smc_H g y - smc_cut a ρ y * smc_H (smc_ut 1 G a) y| ≤ a ^ 2 * (Cc * (Cu + Cg) * (smc_O a y / ρ ^ 2)) := m.trans (le_of_eq (by field_simp))
    have k0 : 0 ≤ Cc * (Cu + Cg) := by positivity
    have oρ : smc_O a y / ρ ^ 2 ≤ 2 * (ρ ^ 4)⁻¹ := by
      rw [smc_O_eq, div_div, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : ρ ^ 2 ≤ smc_r a y ^ 2 := pow_le_pow_left₀ ρ0.le rρ 2
      nlinarith [sq_nonneg ρ]
    constructor
    · rw [ite_eq_left ⟨rρ, h4⟩]
      refine m'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a))
      calc _ ≤ Cc * (Cu + Cg) * (2 * (ρ ^ 4)⁻¹) := mul_le_mul_of_nonneg_left oρ k0
        _ = _ := by rw [hD]; ring
    · refine m'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a))
      have : smc_O a y / ρ ^ 2 ≤ smc_O a y := div_le_self O.le (one_le_pow₀ ρ1)
      calc _ ≤ Cc * (Cu + Cg) * smc_O a y := mul_le_mul_of_nonneg_left this k0
        _ ≤ _ := by rw [hD]; nlinarith [mul_nonneg k0 O.le]
  refine ⟨gb.trans (mul_le_mul_of_nonneg_right (by linarith) O.le), fun h => by rw [smc_cut_0 ρ0 h, zero_mul], ?_, far, ?_⟩
  · by_cases h4 : 4 * ρ < smc_r a y
    · rw [far h4, abs_zero]; positivity
    push Not at h4
    have := abs_add_le (smc_H g y - smc_cut a ρ y * smc_H (smc_ut 1 G a) y) (smc_cut a ρ y * smc_H (smc_ut 1 G a) y)
    rw [sub_add_cancel] at this
    have k : |smc_cut a ρ y * smc_H (smc_ut 1 G a) y| ≤ Cu * a ^ 2 * smc_O a y := by
      rw [abs_mul, abs_of_nonneg z0]; exact (mul_le_of_le_one_left (abs_nonneg _) z1).trans (h2 (by linarith)).2
    refine this.trans ((add_le_add (cm h4).2 k).trans ?_)
    have : 0 ≤ (1 + Ch) * (a ^ 2 * smc_O a y) := by positivity
    nlinarith
  have hb := hh0 (bx_torY a y)
  have i1 : (0 : ℝ) ≤ if ρ ≤ smc_r a y then smc_O a y ^ 3 else 0 := by split_ifs <;> positivity
  have i2 : (0 : ℝ) ≤ if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0 := by split_ifs <;> positivity
  have P0 : 0 < ((a * n) ^ 2)⁻¹ := by positivity
  have i3 : 0 ≤ (a + ((a * n) ^ 2)⁻¹) * smc_O a y := by positivity
  have hst : h0 (stereo (bx_torY a y)) = h0 (st (bx_torY a y)) := rfl
  rw [← hst] at hb
  by_cases h4 : 4 * ρ < smc_r a y
  · rw [far h4, smc_cut_0 ρ0 (by linarith), zero_mul, zero_div, mul_zero, sub_zero, sub_zero, abs_mul, abs_of_pos O3]
    rw [ite_eq_left (by linarith : ρ ≤ smc_r a y)] at i1 ⊢
    calc _ ≤ smc_O a y ^ 3 * Ch := mul_le_mul_of_nonneg_left hb O3.le
      _ ≤ (1 + Cu + Ch + D) * smc_O a y ^ 3 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  push Not at h4
  have hE := (h2 (by linarith)).1
  have cmy := (cm h4).1
  have L := smc_lapW hG (bx_torY a y)
  rw [L, smc_WO] at hE
  have ey := e (stereo (bx_torY a y))
  set E1 := smc_H (smc_ut 1 G a) y + a ^ 2 * -(smc_O a y ^ 3 * (-sphLap G (stereo (bx_torY a y)) + 2 * G (stereo (bx_torY a y)))) with hE1
  set c1 := smc_H g y - smc_cut a ρ y * smc_H (smc_ut 1 G a) y with hc1
  have ut : smc_ut 1 G a y = smc_O a y * G (stereo (bx_torY a y)) := by unfold smc_ut smc_u; rw [pow_one]; rfl
  have id1 : smc_O a y ^ 3 * h0 (stereo (bx_torY a y)) - (smc_H g y / a ^ 2 - κ * smc_O a y ^ 2 * (smc_cut a ρ y * smc_ut 1 G a y)) =
      (1 - smc_cut a ρ y) * (smc_O a y ^ 3 * h0 (stereo (bx_torY a y))) - smc_cut a ρ y * (E1 / a ^ 2) - c1 / a ^ 2 := by
    rw [ut, hc1, hE1, ey]; field_simp; ring
  rw [id1]
  have t1 : |(1 - smc_cut a ρ y) * (smc_O a y ^ 3 * h0 (stereo (bx_torY a y)))| ≤ Ch * (if ρ ≤ smc_r a y then smc_O a y ^ 3 else 0) := by
    split_ifs with h
    · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - smc_cut a ρ y), abs_of_pos O3]
      calc _ ≤ 1 * (smc_O a y ^ 3 * Ch) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hb O3.le) (by positivity) zero_le_one
        _ = _ := by ring
    · push Not at h; rw [smc_cut_1 ρ0 (by linarith)]; simp
  have a2 : 0 < a ^ 2 := by positivity
  have t2 : |smc_cut a ρ y * (E1 / a ^ 2)| ≤ Cu * ((a + ((a * n) ^ 2)⁻¹) * smc_O a y) := by
    rw [abs_mul, abs_of_nonneg z0, abs_div, abs_of_pos a2]
    refine (mul_le_of_le_one_left (by positivity) z1).trans ?_
    rw [div_le_iff₀ a2]; exact hE.trans (le_of_eq (by ring))
  have t3 : |c1 / a ^ 2| ≤ D * (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then (ρ ^ 4)⁻¹ else 0) := by
    rw [abs_div, abs_of_pos a2, div_le_iff₀ a2]; exact cmy.trans (le_of_eq (by ring))
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  nlinarith [mul_nonneg u0 i1, mul_nonneg D0 i1, mul_nonneg u0 i2, mul_nonneg h00 i2, mul_nonneg h00 i3, mul_nonneg D0 i3]
end Rg
