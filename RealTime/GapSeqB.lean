import RealTime.GapSeqA
import RealTime.GapSph

/-!
# Critical models that change with the spacing: the two-point function in units of `ζ(a)`
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)

section crit
variable {ρ ρ' : ℕ → Measure ℝ} (M : ∀ n, Mod (ρ n) (ρ' n)) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
  (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc (critHat (ρ n) (Jc (ρ' n))) (a n * k) / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 1))
include M ap a0 cr

/-- From real spacings to inverse integers. -/
lemma to_int_seq : ∃ L : ℕ → ℕ, (∀ n, 1 ≤ L n) ∧ Tendsto L atTop atTop ∧ Tendsto (fun n => a n * L n) atTop (𝓝 1) ∧ Tendsto (fun n => zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 1) ∧
    (∀ k : ℝ, 0 < k → Tendsto (fun n => zc (critHat (ρ n) (Jc (ρ' n))) ((L n : ℝ)⁻¹ * k) / zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹) atTop (𝓝 1)) ∧ ∀ᶠ n in atTop, L n = ⌊1 / a n⌋₊ := by
  have hρ : ∀ n, Law (ρ' n) := fun n => (M n).law
  have hL' : ∀ n, LiebLaw (ρ' n) := fun n => (M n).lieb
  have fin := fun n => (M n).fin
  have bd := fun n => (M n).bdd
  have gl := fun n => (M n).hat.1
  have hg := fun n => (M n).hat.2.2.2.2
  have pi3 := Real.pi_gt_three
  have ia : Tendsto (fun n => (a n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  set L : ℕ → ℕ := fun n => max 1 ⌊(a n)⁻¹⌋₊ with hLd
  have L1 : ∀ n, 1 ≤ L n := fun n => le_max_left _ _
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have ev : ∀ᶠ n in atTop, (L n : ℝ) ≤ (a n)⁻¹ ∧ (a n)⁻¹ < L n + 1 := by
    filter_upwards [ia.eventually_ge_atTop 1] with n hn
    have : 1 ≤ ⌊(a n)⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hn)
    simp only [hLd, max_eq_right this]
    exact ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have hLt : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) (tendsto_nat_floor_atTop.comp ia)
  have rat : ∀ᶠ n in atTop, a n ≤ (L n : ℝ)⁻¹ ∧ (L n : ℝ)⁻¹ ≤ a n * 2 := by
    filter_upwards [ev] with n hn
    have l1 : (1 : ℝ) ≤ L n := by exact_mod_cast L1 n
    have an := ap n
    refine ⟨(le_inv_comm₀ an (L0 n)).2 hn.1, ?_⟩
    rw [inv_le_comm₀ (L0 n) (by positivity), mul_inv]
    linarith [hn.2]
  have sm : ∀ k : ℝ, ∀ᶠ n in atTop, a n * k < Real.pi := fun k => (ev_small a0 k 1 one_pos).mono fun n h => by linarith
  have zp : ∀ᶠ n in atTop, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (a n) := (sm 1).mono fun n h => zc_pos (hρ n) (hL' n) (fin n) (bd n) (gl n) (hg n) (ap n) (by linarith)
  have R : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc (critHat (ρ n) (Jc (ρ' n))) ((L n : ℝ)⁻¹ * k) / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 1) := fun k k0 => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (cr k k0) (cr (2 * k) (by positivity)) ?_ ?_
    · filter_upwards [rat, sm (2 * k), zp] with n h1 h2 h3
      have an := ap n
      exact div_le_div_of_nonneg_right (zc_mono (hρ n) (hL' n) (fin n) (bd n) (gl n) (by positivity) (mul_le_mul_of_nonneg_right h1.1 k0.le) ((mul_le_mul_of_nonneg_right h1.2 k0.le).trans_lt (by linarith))) h3.le
    · filter_upwards [rat, sm (2 * k), zp] with n h1 h2 h3
      have an := ap n
      have l0 := inv_pos.2 (L0 n)
      exact div_le_div_of_nonneg_right (zc_mono (hρ n) (hL' n) (fin n) (bd n) (gl n) (by positivity) (by have := mul_le_mul_of_nonneg_right h1.2 k0.le; linarith) h2) h3.le
  have R1 := R 1 one_pos
  simp only [mul_one] at R1
  refine ⟨L, L1, hLt, ?_, R1, fun k k0 => ?_, ?_⟩
  · have low : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by simpa using a0.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_ <;> filter_upwards [ev] with n hn
    · have := mul_lt_mul_of_pos_left hn.2 (ap n)
      rw [mul_inv_cancel₀ (ap n).ne'] at this; linarith
    · have := mul_le_mul_of_nonneg_left hn.1 (ap n).le
      rwa [mul_inv_cancel₀ (ap n).ne'] at this
  · have := (R k k0).div R1 one_ne_zero
    rw [div_one] at this
    refine this.congr' (zp.mono fun n hn => ?_)
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn.ne']
  · filter_upwards [ia.eventually_ge_atTop 1] with n hn
    have : 1 ≤ ⌊(a n)⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hn)
    rw [one_div]; exact max_eq_right this

/-- **Theorem crit (a), at points.** -/
theorem crit_pt_seq {x : ℕ → Z4} {u : Fin 4 → ℝ} (u0 : u ≠ 0) (hx : ∀ j, Tendsto (fun n => a n * x n j) atTop (𝓝 (u j))) :
    Tendsto (fun n => GJ (ρ' n) (Jc (ρ' n)) (x n) / (a n ^ 2 * zc (critHat (ρ n) (Jc (ρ' n))) (a n))) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2))) := by
  have hρ : ∀ n, Law (ρ' n) := fun n => (M n).law
  have hL' : ∀ n, LiebLaw (ρ' n) := fun n => (M n).lieb
  have fin := fun n => (M n).fin
  have bd := fun n => (M n).bdd
  have gl := fun n => (M n).hat.1
  have hg := fun n => (M n).hat.2.2.2.2
  obtain ⟨L, L1, hLt, aL, R1, cr', -⟩ := to_int_seq M ap a0 cr
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have il : ∀ n, (L n : ℝ)⁻¹ < Real.pi := fun n => (inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)).trans_lt (by linarith [Real.pi_gt_three])
  have zp : ∀ n, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ := fun n => zc_pos (hρ n) (hL' n) (fin n) (bd n) (gl n) (hg n) (inv_pos.2 (L0 n)) (il n)
  have P := point_limS (S := fun n => GJ (ρ' n) (Jc (ρ' n))) (fun n => mon_of (M n).law ((M n).fin _)) hLt (N := fun n => zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ * L n ^ 6) (fun n => mul_pos (zp n) (by have := L0 n; positivity)) (fun m hm k => blocks_seq M L1 hLt cr' hm k) u0 (x := x) fun j => by
    have := (hx j).div aL one_ne_zero
    rw [div_one] at this
    refine this.congr fun n => ?_
    have := (ap n).ne'
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ this]
  have Q := (P.mul R1).div (aL.pow 2) (by simp)
  rw [one_pow, mul_one, div_one] at Q
  have gen : ∀ A z l y a : ℝ, z ≠ 0 → l ≠ 0 → a ≠ 0 → (A * l ^ 8 / (z * l ^ 6)) * (z / y) / (a * l) ^ 2 = A / (a ^ 2 * y) := fun A z l y a h1 h2 h3 => by field_simp
  exact Q.congr fun n => gen _ _ _ _ _ (zp n).ne' (L0 n).ne' (ap n).ne'

/-- **Theorem crit (a), as a distribution.** -/
theorem crit_dist_seq (f f' : Test) : Tendsto (fun n => a n ^ 6 * nur (GJ (ρ' n) (Jc (ρ' n))) (a n) f f' / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 (∫ z, f z.1 * f' z.2 ∂kmu)) := by
  have hρ : ∀ n, Law (ρ' n) := fun n => (M n).law
  have hL' : ∀ n, LiebLaw (ρ' n) := fun n => (M n).lieb
  have fin := fun n => (M n).fin
  have bd := fun n => (M n).bdd
  have gl := fun n => (M n).hat.1
  have hg := fun n => (M n).hat.2.2.2.2
  obtain ⟨L, L1, hLt, aL, R1, cr', -⟩ := to_int_seq M ap a0 cr
  have S0 : ∀ n x, 0 ≤ GJ (ρ' n) (Jc (ρ' n)) x := fun _ _ => ENNReal.toReal_nonneg
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have il : ∀ n, (L n : ℝ)⁻¹ < Real.pi := fun n => (inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)).trans_lt (by linarith [Real.pi_gt_three])
  have zp : ∀ n, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ := fun n => zc_pos (hρ n) (hL' n) (fin n) (bd n) (gl n) (hg n) (inv_pos.2 (L0 n)) (il n)
  have Np : ∀ n, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ * L n ^ 6 := fun n => mul_pos (zp n) (by have := L0 n; positivity)
  have nn : ∀ n f f', nur (GJ (ρ' n) (Jc (ρ' n))) (L n : ℝ)⁻¹ f f' = nu (GJ (ρ' n) (Jc (ρ' n))) (L n) f f' := fun n f f' => by
    have : ∀ x, ptr (L n : ℝ)⁻¹ x = Flat.pt (L n) x := fun x => by ext i; simp only [ptr, Flat.pt]; rw [inv_mul_eq_div]
    unfold nur nu; simp only [this]
  have P := fun f f' => pos_lim (S := fun n => GJ (ρ' n) (Jc (ρ' n))) S0 hLt Np (fun m hm k => blocks_seq M L1 hLt cr' hm k) f f'
  -- the two spacings are close
  have D : Tendsto (fun n => (nur (GJ (ρ' n) (Jc (ρ' n))) (a n) f f' - nu (GJ (ρ' n) (Jc (ρ' n))) (L n) f f') / (zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ * L n ^ 6)) atTop (𝓝 0) := by
    obtain ⟨R, R0, close⟩ := nur_close f f'
    set I := ∫ z, cub R z.1 * cub R z.2 ∂kmu with hI
    have I0 : 0 ≤ I := integral_nonneg fun z => mul_nonneg (cub_nonneg _ _) (cub_nonneg _ _)
    refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
    obtain ⟨δ, δ0, H⟩ := close (ε / (I + 1)) (by positivity)
    have e1 : ∀ᶠ n in atTop, |a n * L n - 1| < δ := by
      have := (aL.sub_const 1).abs
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const δ0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and ((P (cub R) (cub R)).eventually_lt_const (lt_add_one I)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn.le
    have k := H (GJ (ρ' n) (Jc (ρ' n))) (S0 n) (a n) (L n : ℝ)⁻¹ (ap n) (inv_pos.2 (L0 n)) (by rwa [div_inv_eq_mul])
    rw [nn, nn] at k
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (Np n), div_lt_iff₀ (Np n)]
    rw [div_lt_iff₀ (Np n)] at h2
    refine k.trans_lt ?_
    calc _ < ε / (I + 1) * ((I + 1) * (zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ * L n ^ 6)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by field_simp
  have Q := (((D.add (P f f')).mul R1).mul (aL.pow 6))
  rw [zero_add, one_pow, mul_one, mul_one] at Q
  refine Q.congr fun n => ?_
  have h2 := (L0 n).ne'
  have h3 := (zp n).ne'
  have gen : ∀ A B z l y a : ℝ, z ≠ 0 → l ≠ 0 → ((A - B) / (z * l ^ 6) + B / (z * l ^ 6)) * (z / y) * (a * l) ^ 6 = a ^ 6 * A / y := fun A B z l y a h1 h2 => by field_simp; ring
  exact gen _ _ _ _ _ _ h3 h2


theorem crit_cov_seq (f f' : Test) : Tendsto (fun n => Flat.cov (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ f f') atTop (𝓝 (Flat.free f f')) ∧
    Tendsto (fun n => a n ^ 6 * Flat.sg (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 (Flat.kmu (Flat.bx 1)).toReal) := by
  have hρ : ∀ n, Law (ρ' n) := fun n => (M n).law
  have hL' : ∀ n, LiebLaw (ρ' n) := fun n => (M n).lieb
  have fin := fun n => (M n).fin
  have bd := fun n => (M n).bdd
  have gl := fun n => (M n).hat.1
  have hg := fun n => (M n).hat.2.2.2.2
  obtain ⟨L, L1, hLt, aL, R1, cr', eL⟩ := to_int_seq M ap a0 cr
  have S0 : ∀ n x, 0 ≤ GJ (ρ' n) (Jc (ρ' n)) x := fun _ _ => ENNReal.toReal_nonneg
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have zp : ∀ n, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ := fun n => zc_pos (hρ n) (hL' n) (fin n) (bd n) (gl n) (hg n) (inv_pos.2 (L0 n)) ((inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)).trans_lt (by linarith [Real.pi_gt_three]))
  have Np : ∀ n, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ * L n ^ 6 := fun n => mul_pos (zp n) (by have := L0 n; positivity)
  have B := fun (m : ℕ) (hm : 1 ≤ m) k => blocks_seq M L1 hLt cr' hm k
  refine ⟨(cov_free (S := fun n => GJ (ρ' n) (Jc (ρ' n))) S0 hLt Np B f f').congr' (eL.mono fun n hn => by rw [hn]), ?_⟩
  have s := ((sg_lim (S := fun n => GJ (ρ' n) (Jc (ρ' n))) S0 hLt Np B).mul R1).mul (aL.pow 6)
  rw [one_pow, mul_one, mul_one] at s
  refine s.congr' (eL.mono fun n hn => ?_)
  dsimp only
  rw [← hn]
  have gen : ∀ A z l y a : ℝ, z ≠ 0 → l ≠ 0 → A / (z * l ^ 6) * (z / y) * (a * l) ^ 6 = a ^ 6 * A / y := fun A z l y a h1 h2 => by field_simp
  exact gen _ _ _ _ _ (zp n).ne' (L0 n).ne'

end crit
end RealTime.Gap
