import FixedCoupling.RgCrL10
import FixedCoupling.RgCrL2
/-!
# Package C14, part 11: the start of the flow does not depend on `σ`
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The first momentum. -/
def crL_e : Fin 4 → ℤ := Pi.single 0 1

theorem crL_sy0 (M : ℕ) : crit_sy M 0 = 0 := by simp [crit_sy]
theorem crL_sy1 (M : ℕ) : crit_sy M crL_e = 4 * Real.sin (Real.pi / M) ^ 2 := by
  have h : 2 - 2 * Real.cos (2 * Real.pi * (1 : ℝ) / M) = 4 * Real.sin (Real.pi / M) ^ 2 := by
    rw [show 2 * Real.pi * (1 : ℝ) / M = 2 * (Real.pi / M) by ring, Real.cos_two_mul, Real.sin_sq]; ring
  rw [crit_sy, Fin.sum_univ_four]
  simp only [crL_e, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 0 by decide), Pi.single_eq_of_ne (show (2 : Fin 4) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (3 : Fin 4) ≠ 0 by decide), Int.cast_one, Int.cast_zero, mul_zero, zero_div, Real.cos_zero]
  rw [h]; ring

theorem crL_syl {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ)) atTop atTop) : Tendsto (fun n => (M n : ℝ) ^ 2 * crit_sy (M n) crL_e) atTop (𝓝 (4 * Real.pi ^ 2)) := by
  have hp := Real.pi_pos
  have h1 : Tendsto (fun n => Real.pi / (M n : ℝ)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hM.const_div_atTop _,
    (hM.eventually_gt_atTop 0).mono fun n hn => by show Real.pi / (M n : ℝ) ≠ 0; positivity⟩
  have h2 := (Real.hasDerivAt_sin 0).tendsto_slope_zero.comp h1
  rw [Real.cos_zero] at h2
  have h3 := (h2.pow 2).const_mul (4 * Real.pi ^ 2)
  rw [one_pow, mul_one] at h3
  refine h3.congr' ((hM.eventually_gt_atTop 0).mono fun n hn => ?_)
  simp only [Function.comp, zero_add, Real.sin_zero, sub_zero, smul_eq_mul, crL_sy1]
  field_simp

/-- From `a * T → 1`, `a → α ≠ 0`. -/
theorem crL_quo {a T : ℕ → ℝ} {α : ℝ} (hα : α ≠ 0) (h : Tendsto a atTop (𝓝 α)) (h1 : Tendsto (fun n => a n * T n) atTop (𝓝 1)) : Tendsto T atTop (𝓝 (1 / α)) := by
  refine (h1.div h hα).congr' ((h.eventually_ne hα).mono fun n hn => ?_)
  simp only [Pi.div_apply]
  field_simp

section
variable {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B lam C C' nc : ℝ}

/-- What is used of `crit_a`, `crit_b`, `crit_c` at one `lam`. -/
structure crL_In (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR C lam C' nc : ℝ) : Prop where
  ex : ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, crL_Tor L N σ m2 → ∃ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K
  b : ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → ((L : ℝ) ^ (2 * N + 2))⁻¹ ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
    ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ k : Fin 4 → ℤ, (∀ μ, |k μ| ≤ 1) →
      |(crit_sy (L ^ N) k + m2) / (1 + (V 0).2.1) * crit_S (L ^ N) lam (crit_nu m2 (V 0)) k - 1| ≤ C' * gb (N - 1)
  c : ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → ((L : ℝ) ^ (2 * N + 2))⁻¹ ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
    ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → |crit_nu m2 (V 0) - nc| ≤ C' * (N : ℝ) ^ 3 / (L : ℝ) ^ (2 * N)

theorem crL_gbl {s m : ℕ → ℝ} {gb : ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℝ × ℝ × ℝ} {K : ∀ n j, st_Act L (n + 2) j} (l : crL_lm C gs lam)
    (h : crL_Sq Nc L q Cp CR C lam (fun n => n + 2) s m gb V K) : Tendsto (fun n => gb n (n + 2 - 1)) atTop (𝓝 0) := by
  have C0 := l.C0; have l0 := l.l0
  have h1 : Tendsto (fun n => 1 / gb n (n + 2 - 1)) atTop atTop := by
    have t : Tendsto (fun n : ℕ => (n : ℝ) / C - C) atTop atTop :=
      tendsto_atTop_add_const_right _ (-C) (tendsto_natCast_atTop_atTop.atTop_div_const C0)
    refine tendsto_atTop_mono (fun n => ?_) t
    have a := ((h.good n).asy (n + 2 - 1) (by show n + 2 - 1 < n + 2; omega)).1
    have b : (n : ℝ) / C ≤ ((n + 2 - 1 : ℕ) : ℝ) / C := by
      have : (n : ℝ) ≤ ((n + 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 2 - 1)
      gcongr
    have : 0 < 1 / lam := by positivity
    linarith
  exact (tendsto_inv_atTop_zero.comp h1).congr fun n => by simp

/-- One sequence of flows with masses `κ_n L^(-2N)`, `κ = r/2`: limits of the scaled two-point function at the two momenta, and of the critical point. -/
theorem crL_one_sig (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (l : crL_lm C gs lam) (I : crL_In Nc L q Cp CR C lam C' nc)
    (un : ∀ σ g V g' V', (L : ℝ)⁻¹ < σ → σ ≤ 1 → crL_Inf Nc L Cp C lam σ g V → crL_Inf Nc L Cp C lam σ g' V' → V 0 = V' 0)
    {σ : ℝ} (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) {g : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} (h : crL_Inf Nc L Cp C lam σ g V) :
    0 < 1 + (V 0).2.1 ∧ (V 0).2.2 = nc * (1 + (V 0).2.1) ∧ ∃ nu : ℕ → ℝ,
      Tendsto (fun n => crit_S (L ^ (n + 2)) lam (nu n) 0 / (L : ℝ) ^ (2 * (n + 2))) atTop (𝓝 2) ∧
      Tendsto (fun n => crit_S (L ^ (n + 2)) lam (nu n) crL_e / (L : ℝ) ^ (2 * (n + 2))) atTop (𝓝 (1 / ((4 * Real.pi ^ 2 + (1 + (V 0).2.1) / 2) / (1 + (V 0).2.1)))) := by
  have C0 := l.C0; have l0 := l.l0
  have L1 : (81 : ℝ) ≤ L := by exact_mod_cast X.hL
  have z := abs_le.1 ((h.z 0).trans (show C * g 0 ≤ 1 / 2 by
    calc _ ≤ C * (2 * lam) := by gcongr; exact h.up
      _ ≤ _ := by linarith [l.l2]))
  set r := 1 + (V 0).2.1 with hr
  have r0 : 0 < r := by linarith
  set m : ℕ → ℝ := fun n => r / 2 * ((L : ℝ) ^ (2 * (n + 2)))⁻¹ with hm
  have pL : ∀ n, 0 < (L : ℝ) ^ (2 * (n + 2)) := fun n => by positivity
  have mu : ∀ n, m n ≤ ((L : ℝ) ^ (2 * (n + 2)))⁻¹ := fun n => mul_le_of_le_one_left (inv_nonneg.2 (pL n).le) (by linarith)
  have ml : ∀ n, ((L : ℝ) ^ (2 * (n + 2) + 2))⁻¹ ≤ m n := fun n => by
    rw [pow_add, mul_inv, mul_comm]
    have : ((L : ℝ) ^ 2)⁻¹ ≤ r / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      have : (r / 2)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 (pL n).le)
  have t : ∀ n, crL_Tor L (n + 2) σ (m n) := fun n => ⟨h0, h1, by have := pL n; simp only [hm]; positivity, mu n⟩
  choose gb W K hW using fun n => I.ex (n + 2) (by omega) σ (m n) (t n)
  have Sq : crL_Sq Nc L q Cp CR C lam (fun n => n + 2) (fun _ => σ) m gb W K := ⟨fun n => le_rfl, t, hW⟩
  have cv := crL_cv X l Sq h0 tendsto_const_nhds (V₀ := V) fun g' V' hi => un σ _ _ _ _ h0 h1 hi h
  have cz : Tendsto (fun n => 1 + (W n 0).2.1) atTop (𝓝 r) := (((continuous_fst.comp continuous_snd).tendsto _).comp cv).const_add 1
  have cn : Tendsto (fun n => (W n 0).2.2) atTop (𝓝 (V 0).2.2) := ((continuous_snd.comp continuous_snd).tendsto _).comp cv
  have m0 : Tendsto m atTop (𝓝 0) := crL_m0 X.hL Sq
  have ge := (crL_gbl l Sq).const_mul C'
  rw [mul_zero] at ge
  have one : ∀ k : Fin 4 → ℤ, (∀ μ, |k μ| ≤ 1) → Tendsto (fun n => (crit_sy (L ^ (n + 2)) k + m n) / (1 + (W n 0).2.1) * crit_S (L ^ (n + 2)) lam (crit_nu (m n) (W n 0)) k)
      atTop (𝓝 1) := fun k hk => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) (fun n => I.b (n + 2) (by omega) σ (m n) h0 h1 (ml n) (mu n) _ _ _ (hW n) k hk) ge)
  refine ⟨r0, ?_, fun n => crit_nu (m n) (W n 0), ?_, ?_⟩
  · have a : Tendsto (fun n => crit_nu (m n) (W n 0)) atTop (𝓝 ((0 + (V 0).2.2) / r)) := (m0.add cn).div cz r0.ne'
    have p : Tendsto (fun n : ℕ => C' * (((n + 2 : ℕ) : ℝ) ^ 3 / ((L : ℝ) ^ 2) ^ (n + 2))) atTop (𝓝 (C' * 0)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < (L : ℝ) ^ 2 by nlinarith)).comp (tendsto_add_atTop_nat 2)).const_mul C'
    rw [mul_zero] at p
    have b : Tendsto (fun n => crit_nu (m n) (W n 0)) atTop (𝓝 nc) := tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (fun n => (I.c (n + 2) (by omega) σ (m n) h0 h1 (ml n) (mu n) _ _ _ (hW n)).trans (le_of_eq (by rw [pow_mul, mul_div_assoc]))) p)
    have e := tendsto_nhds_unique a b
    rw [← e]; field_simp; ring
  · have a : Tendsto (fun n => r / 2 / (1 + (W n 0).2.1)) atTop (𝓝 (r / 2 / r)) := tendsto_const_nhds.div cz r0.ne'
    have : (1 : ℝ) / (r / 2 / r) = 2 := by field_simp
    rw [← this]
    refine crL_quo (by positivity) a ((one 0 (by simp)).congr fun n => ?_)
    have := (pL n).ne'
    rw [crL_sy0, zero_add]
    simp only [hm]
    field_simp
  · have LL : Tendsto (fun n => ((L ^ (n + 2) : ℕ) : ℝ)) atTop atTop := by
      push_cast
      exact (tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < L)).comp (tendsto_add_atTop_nat 2)
    have a := ((crL_syl LL).add_const (r / 2)).div cz r0.ne'
    refine crL_quo (by positivity) a ((one crL_e (fun μ => ?_)).congr fun n => ?_)
    · unfold crL_e; rcases eq_or_ne μ 0 with rfl | h
      · simp
      · simp [Pi.single_eq_of_ne h]
    · have p := (pL n).ne'
      have e : ((L ^ (n + 2) : ℕ) : ℝ) ^ 2 = (L : ℝ) ^ (2 * (n + 2)) := by push_cast; rw [← pow_mul, mul_comm]
      simp only [Pi.div_apply, hm, e]
      generalize crit_sy (L ^ (n + 2)) crL_e = y
      field_simp

/-- **Independence of `σ`.** -/
theorem crL_two_sig (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (l : crL_lm C gs lam) (I : crL_In Nc L q Cp CR C lam C' nc)
    (un : ∀ σ g V g' V', (L : ℝ)⁻¹ < σ → σ ≤ 1 → crL_Inf Nc L Cp C lam σ g V → crL_Inf Nc L Cp C lam σ g' V' → V 0 = V' 0)
    {σ σ' : ℝ} (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) (h0' : (L : ℝ)⁻¹ < σ') (h1' : σ' ≤ 1) {g g' : ℕ → ℝ} {V V' : ℕ → ℝ × ℝ × ℝ}
    (h : crL_Inf Nc L Cp C lam σ g V) (h' : crL_Inf Nc L Cp C lam σ' g' V') : (V 0).2 = (V' 0).2 := by
  obtain ⟨r0, e, nu, a, b⟩ := crL_one_sig X l I un h0 h1 h
  obtain ⟨r0', e', nu', a', b'⟩ := crL_one_sig X l I un h0' h1' h'
  have hp := Real.pi_pos
  have key : ∀ n, |crit_S (L ^ (n + 2)) lam (nu n) crL_e / (L : ℝ) ^ (2 * (n + 2)) - crit_S (L ^ (n + 2)) lam (nu' n) crL_e / (L : ℝ) ^ (2 * (n + 2))| ≤
      |crit_S (L ^ (n + 2)) lam (nu n) 0 / (L : ℝ) ^ (2 * (n + 2)) - crit_S (L ^ (n + 2)) lam (nu' n) 0 / (L : ℝ) ^ (2 * (n + 2))| := fun n => by
    have p : 0 < (L : ℝ) ^ (2 * (n + 2)) := crE_Lp _
    rw [← sub_div, ← sub_div, abs_div, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    rcases le_total (nu n) (nu' n) with hh | hh
    · exact (crL_grif (M := L ^ (n + 2)) l.l0 hh crL_e).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (crit_S (L ^ (n + 2)) lam (nu n) 0)]
      exact (crL_grif (M := L ^ (n + 2)) l.l0 hh crL_e).trans (le_abs_self _)
  have z := (a.sub a').abs
  rw [sub_self, abs_zero] at z
  have d := tendsto_nhds_unique (b.sub b') ((tendsto_zero_iff_abs_tendsto_zero _).2 (squeeze_zero (fun n => abs_nonneg _) key z))
  have r : 1 + (V 0).2.1 = 1 + (V' 0).2.1 := by
    generalize 1 + (V 0).2.1 = r at *
    generalize 1 + (V' 0).2.1 = r' at *
    have d' := sub_eq_zero.1 d
    rw [one_div_div, one_div_div, div_eq_div_iff (by positivity) (by positivity)] at d'
    have : 4 * Real.pi ^ 2 * (r - r') = 0 := by linear_combination d'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  refine Prod.ext (add_left_cancel r) ?_
  show (V 0).2.2 = (V' 0).2.2
  rw [e, e', r]
end
end Rg
