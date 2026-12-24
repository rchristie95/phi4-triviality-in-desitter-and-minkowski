module

public import DSTriviality.BridgeLight
public import DSTriviality.ModeSph
public import DSTriviality.StatementSphereModes

/-!
# Light fields on the sphere at vanishing coupling: the statement of `StatementSphereModes.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont st sp)
open DSTriviality.Light1 (Low Mode Bs Sq vb Yp ap L1 pr zz tent)
open Weak4 (ls)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (V : Finset Z4)
include hl J0 a0

/-- The lattice model in the variables of the sphere. -/
lemma to_avg (A : ℝ) (u : V → ℝ) (F : (Site → ℝ) → ℝ) :
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V F = avg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (JS J.toNNReal a V + vb (fun x : V => ms a x.1) u A 0) fun χ => F (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) := by
  classical
  have JJ : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
  have hJ : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  rw [← (good_phi hl b).same.1, ← gibbsK_ev, GS.ev_avg hl, avg_rs _ _ _ (c := fun x : V => cS J.toNNReal a x.1) fun x => cS_pos hJ a0 x.1]
  have e1 : (fun x : V => 4 * l * cS J.toNNReal a x.1 ^ 4) = fun x : V => lS l J.toNNReal * ms a x.1 := by ext x; exact lS_c hJ a x.1
  have e2 : KK (Dom.res (siteK J a (2 - A)) V) (fun x : V => cS J.toNNReal a x.1) = JS J.toNNReal a V + vb (fun x : V => ms a x.1) u A 0 := by
    ext x y
    rw [Matrix.add_apply]
    unfold vb
    rw [Matrix.of_apply, zero_div, zero_mul, add_zero]
    change siteK J a (2 - A) x.1 y.1 * (cS J.toNNReal a x.1 * cS J.toNNReal a y.1) = fl J.toNNReal x.1 y.1 * (cS J.toNNReal a x.1 * cS J.toNNReal a y.1) + _
    have nn : fl J.toNNReal x.1 y.1 = if nbr x.1 y.1 then J else 0 := by unfold fl; rw [JJ]; exact if_congr (nbr_iff _ _).symm rfl rfl
    rw [nn]
    unfold siteK
    by_cases h : x = y
    · subst h
      have : ¬ nbr x.1 x.1 := by unfold nbr; simp
      rw [ite_eq_right this, ite_eq_left rfl, ite_eq_right this, ite_eq_left rfl, cS_mul, JJ, cf_W]
      unfold ms; field_simp; ring
    · have h' : x.1 ≠ y.1 := fun k => h (Subtype.ext k)
      rw [ite_eq_right h', ite_eq_right h, add_zero]
  rw [e1, e2]
  rfl

lemma chi_ext (χ : V → ℝ) (x : V) : chiL J a (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) x.1 = χ x := by
  have JJ : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
  have := W_pos (pt a x.1)
  have := Real.sqrt_pos.2 J0
  unfold chiL
  rw [Phi4.ext_in]
  unfold cS; rw [JJ, cf_W]; field_simp

omit hl J0 a0 in
lemma vS_ms (x : Site) : vS a x = ms a x := ms_cf a x

omit hl J0 a0 in
lemma volL_ms : volL a V = ∑ x : V, ms a x.1 := by
  unfold volL; simp only [ms_cf]; exact (Finset.sum_coe_sort V fun x => ms a x).symm

lemma avg_ext (χ : V → ℝ) : avgL l J a V (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) = Yp (lS l J.toNNReal) (fun x : V => ms a x.1) χ := by
  have JJ : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
  have l1 : lamL l J = lS l J.toNNReal := by unfold lamL lS; rw [JJ]
  have s1 : ∑ x ∈ V, (a * cf a x) ^ 4 * (√J * Phi4.ext V (fun x => cS J.toNNReal a x.1 * χ x) x / (a * cf a x)) = ∑ x : V, ms a x.1 * χ x := by
    rw [← Finset.sum_coe_sort V]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := chi_ext hl J0 a0 V χ x
    unfold chiL at this
    rw [this, ms_cf]
  unfold avgL
  rw [l1, volL_ms, s1]; rfl

lemma psi_ext (u : Site → ℝ) (f : S4 → ℝ) (χ : V → ℝ) : psiL J a V u f (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) =
    ls (fun x : V => ms a x.1 * pr (fun x : V => ms a x.1) (fun x => u x.1) (fun z => f (stereo (pt a z.1))) x) χ := by
  have am : ampL J a V u (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) = (∑ x : V, ms a x.1 * (u x.1 * χ x)) / ∑ x : V, ms a x.1 := by
    unfold ampL
    rw [volL_ms, ← Finset.sum_coe_sort V]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [chi_ext hl J0 a0, vS_ms]
  unfold psiL
  rw [am, ← Finset.sum_coe_sort V]
  set P := ∑ x : V, ms a x.1 * (u x.1 * χ x) with hP
  set T := ∑ x : V, ms a x.1
  have e1 : ∀ x : V, vS a x.1 * (f (stereo fun i => a * x.1 i) * (chiL J a (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) x.1 - P / T * u x.1)) = ms a x.1 * f (stereo (pt a x.1)) * χ x - ms a x.1 * (u x.1 * f (stereo (pt a x.1))) * (P / T) := fun x => by
    rw [chi_ext hl J0 a0, vS_ms]; change ms a x.1 * (f (stereo (pt a x.1)) * _) = _; ring
  simp only [e1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold ls Light1.pr
  set Q := ∑ x : V, ms a x.1 * (u x.1 * f (stereo (pt a x.1))) with hQ
  have e2 : ∀ x : V, ms a x.1 * (f (stereo (pt a x.1)) - Q / T * u x.1) * χ x = ms a x.1 * f (stereo (pt a x.1)) * χ x - Q / T * (ms a x.1 * (u x.1 * χ x)) := fun x => by ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => (e2 x).symm)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hP]
  ring

lemma low_Gs (x y : V) : lowK l b J a V x.1 y.1 = S2 (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (JS J.toNNReal a V) x y := by
  have h := to_avg (b := b) hl J0 a0 V 0 (fun _ => 0) fun φ => chiL J a φ x.1 * chiL J a φ y.1
  have z : vb (fun x : V => ms a x.1) (fun _ => 0) 0 0 = 0 := by ext x y; unfold vb; simp
  rw [sub_zero, z, add_zero] at h
  unfold lowK
  rw [h]
  simp only [chi_ext hl J0 a0]
  rfl

end one

/-- The tents have small mean. -/
lemma tent_small (κ : ℝ) : Tendsto (fun ε => meanL κ (tent ε)) (𝓝[>] 0) (𝓝 0) := by
  have I0 := I4_pos
  have q1 := q_int1 I0 (κ * I4)
  have h : Tendsto (fun ε => ∫ y, tent ε y * QuarticLaw.q I4 (κ * I4) y) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => QuarticLaw.q I4 (κ * I4) y) (Eventually.of_forall fun ε => ((Light1.tent_cont ε).aestronglyMeasurable).mul q1.aestronglyMeasurable) (Eventually.of_forall fun ε => ae_of_all _ fun y => ?_) q1 ?_
    · have h := Light1.tent_nn ε y; have q0 := QuarticLaw.q_pos I4 (κ * I4) y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.1 q0.le)]
      exact mul_le_of_le_one_left q0.le h.2
    · have : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with y hy
      have y0 := abs_pos.2 hy
      refine (tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < |y| / 3 by positivity)] with ε hε
      have : 3 ≤ |y| / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
      have t0 : tent ε y = 0 := by unfold tent; exact max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [t0, zero_mul]
  rw [integral_zero] at h
  have := h.div_const (∫ y, QuarticLaw.q I4 (κ * I4) y)
  rw [zero_div] at this
  exact this.congr fun ε => by rw [meanL_eq]; rfl

/-- **The other modes, for all masses for which the average has a quartic law in the limit.** -/
theorem modes_of_mean {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {Λ : ℕ → Finset Site} (s : SeqLight l b J a N Λ) : ∃ (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    (∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (Λ n) (u n) (τ n)) ∧ Tendsto (fun n => ∑ x ∈ Λ n, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    ∀ (κ : ℝ) (mb : ℕ → ℝ), Tendsto mb atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (mb n)) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ f))) →
      ∀ F : R5 → ℝ, ContDiff ℝ 3 F → ∀ c s : ℝ,
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (mb n)) (Λ n) fun φ =>
          Real.cos (s * avgL (l n) (J n) (a n) (Λ n) φ + psiL (J n) (a n) (Λ n) (u n) (fun p => -sphLap F p + c) φ)) atTop
            (𝓝 (Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (s * y))) ∧
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (mb n)) (Λ n) fun φ =>
          Real.sin (s * avgL (l n) (J n) (a n) (Λ n) φ + psiL (J n) (a n) (Λ n) (u n) (fun p => -sphLap F p + c) φ)) atTop (𝓝 0) := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ₁, e₀, e00, hok⟩ := low_ev I
  have c1 : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
  have c2 : ∀ n, (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).2
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have J0' : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (J0 n)
  have JJ : ∀ n, (((J n).toNNReal : ℝ≥0) : ℝ) = J n := fun n => Real.coe_toNNReal _ (J0 n).le
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  set Z : ℕ → ℝ := fun n => 1 + Real.log (1 + N n) with hZ
  have Z1 : ∀ n, 1 ≤ Z n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have XZ : ∀ n, X n ≤ 2 * Z n := fun n => by
    have N0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    have h : Real.log (1 + 2 * N n) ≤ Real.log ((1 + N n) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h
    simp only [hX, hZ]; push_cast at h; linarith
  set u : ℕ → ℝ := fun n => l n / J n ^ 2 * X n ^ 2 with hu
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  have ut : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (q0 n).le (sq_nonneg _)) (fun n => ?_) (by simpa using s.small.const_mul 4)
    calc u n ≤ l n / J n ^ 2 * (2 * Z n) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [X1 n]) (XZ n) 2) (q0 n).le
      _ = _ := by simp only [hZ]; ring
  have grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n := fun r => (s.grow r).mono fun n h x hx => h x fun i => by
    rw [abs_mul, abs_of_pos (s.pos n)]
    have : |(x i : ℝ)| ≤ nrm x := by
      have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    exact (mul_le_mul_of_nonneg_left this (s.pos n).le).trans hx
  set lam : ℕ → ℝ := fun n => lS (l n) (J n).toNNReal with hlam
  have lamE : ∀ n, lam n = 4 * (l n / J n ^ 2) := fun n => by simp only [hlam]; unfold lS; rw [JJ, mul_div_assoc]
  have lamL' : ∀ n, lamL (l n) (J n) = lam n := fun n => by rw [lamE]; unfold lamL; rw [mul_div_assoc]
  have lam00 : ∀ n, 0 < lam n := fun n => by rw [lamE]; exact mul_pos (by norm_num) (q0 n)
  have lam0 : Tendsto lam atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (lam00 n).le) (fun n => ?_) (by simpa using ut.const_mul 4)
    rw [lamE]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (q0 n).le (one_le_pow₀ (X1 n))) (by norm_num)
  set XX : ℕ → ℝ := fun n => 2 ^ 25 * C ^ 2 * X n with hXX
  have XX0 : ∀ n, 0 ≤ XX n := fun n => mul_nonneg (by positivity) (zero_le_one.trans (X1 n))
  have lX : Tendsto (fun n => √(lam n) * XX n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => lam n * XX n ^ 2) atTop (𝓝 0) := by
      have := ut.const_mul (4 * (2 ^ 25 * C ^ 2) ^ 2)
      rw [mul_zero] at this
      exact this.congr fun n => by rw [lamE]; simp only [hu, hXX]; ring
    refine (Light1.sq0 h).congr fun n => ?_
    rw [Real.sqrt_mul (lam00 n).le, Real.sqrt_sq (XX0 n)]
  -- the errors
  obtain ⟨e, et, ev⟩ := diagE (P := fun n η => lam n ≤ 1 ∧ ∃ (ρ : Λ n → ℝ) (A : Finset (Λ n)), Low (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) ρ A (2 * η) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1)) e00 fun η η0 hη => by
    obtain ⟨K, κ0, a₀, κ00, a₀0, H⟩ := hok η η0 hη
    filter_upwards [grow K, ut.eventually_le_const κ00, s.lim.eventually_le_const a₀0] with n g1 g2 g3
    have h := H (mu := 2 * b n) (N := N n) (s.quartic n) (s.pos n) g3 (by rw [← c1]; exact g2) (s.inside n) g1
    rw [← c2] at h
    have e1 : S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n)) = fun x y => Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x.1 y.1 := by
      ext x y; exact S2S (s.quartic n) (J0' n) (s.pos n) (Λ n) x y
    rw [e1]; exact h
  have e2t : Tendsto (fun n => 2 * e n) atTop (𝓝 0) := by simpa using et.const_mul 2
  have ev1 : ∀ᶠ n in atTop, a n ≤ 1 ∧ 1 ≤ N n := by
    filter_upwards [s.lim.eventually_le_const one_pos, grow 1] with n h1 h3
    refine ⟨h1, ?_⟩
    set v : Z4 := fun _ => 1 with hv
    have nv : nrm v = 1 := le_antisymm (Current.nrm_le.2 fun i => by simp [hv]) (by have := le_nrm v 0; simpa [hv] using this)
    have := mem_zb.1 (s.inside n (h3 v (by rw [nv]; simpa using h1)))
    omega
  -- the lowest mode
  have mk : ∀ᶠ n in atTop, ∃ U : (Site → ℝ) × ℝ, ∃ (ρ : Λ n → ℝ) (A : Finset (Λ n)), Bs (lam n) (fun x : Λ n => ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n)) ρ A (2 * e n) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) (fun x => U.1 x.1) U.2 (XX n) := by
    have t2 : Tendsto (fun n => (Light1.Eu B κ₁ (I4 / 2) (I4 + 1) + Light1.Cu B (I4 + 1) * (I4 + 1)) * (2 * e n)) atTop (𝓝 0) := by simpa using e2t.const_mul (Light1.Eu B κ₁ (I4 / 2) (I4 + 1) + Light1.Cu B (I4 + 1) * (I4 + 1))
    filter_upwards [ev, ev1, e2t.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), t2.eventually_le_const (by positivity : 0 < I4 / 2 / 2)] with n ⟨h0, ρ, A, L⟩ h1 h2 h3
    obtain ⟨u, τ, M⟩ := L.mode h2 h3
    refine ⟨(Phi4.ext (Λ n) u, τ), ρ, A, ⟨lam00 n, h0, JS_nn _ (s.pos n).le _, JS_symm _ _ _, L, ?_, h2, XX0 n, fun w => ?_⟩⟩
    · simpa only [Phi4.ext_in] using M
    · have h := bub_sum (s.quartic n) (by rw [c2]; exact I (s.quartic n) (2 * b n) : IR (l n) (2 * b n) (J n).toNNReal C) (s.pos n) h1.1 h1.2 (s.inside n) w.2
      refine le_trans (le_of_eq ?_) h
      rw [← Finset.sum_coe_sort (Λ n)]
      unfold Propagator.cmp
      exact Finset.sum_congr rfl fun z _ => by rw [S2S (s.quartic n) (J0' n) (s.pos n), S2S (s.quartic n) (J0' n) (s.pos n)]
  obtain ⟨U, hU⟩ := mk.choice
  refine ⟨fun n => (U n).1, fun n => (U n).2, hU.mono fun n ⟨ρ, A, H⟩ => ?_, ?_, fun κ => ?_⟩
  · -- the properties of the lowest mode
    have K : ∀ x y : Λ n, lowK (l n) (b n) (J n) (a n) (Λ n) x.1 y.1 = _ := fun x y => low_Gs (s.quartic n) (J0 n) (s.pos n) (Λ n) x y
    refine ⟨fun x hx => H.M.u0 ⟨x, hx⟩, ?_, fun x hx => ?_, fun f => ?_⟩
    · rw [volL_ms, ← Finset.sum_coe_sort (Λ n)]
      simp only [vS_ms]; exact H.M.nrm
    · have := H.M.eig ⟨x, hx⟩
      rw [← Finset.sum_coe_sort (Λ n)]
      simp only [vS_ms, K ⟨x, hx⟩]; exact this
    · have := H.M.mx fun x => f x.1
      rw [← Finset.sum_coe_sort (Λ n), ← Finset.sum_coe_sort (Λ n) fun x => vS (a n) x * f x ^ 2]
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_coe_sort (Λ n)]
        simp only [vS_ms, K x]; rfl
      · simp only [vS_ms]
  · refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun x _ => mul_nonneg (by rw [vS_ms]; exact (ms_pos (s.pos n) x).le) (sq_nonneg _)) (hU.mono fun n ⟨ρ, A, H⟩ => ?_) (by simpa using (e2t.const_mul (Light1.Eu B κ₁ (I4 / 2) (I4 + 1))).const_mul (Light1.Cu B (I4 + 1) + 1))
    have C0 := H.L.Cu0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left H.M.one (by linarith))
    rw [← Finset.sum_coe_sort (Λ n), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : |(U n).1 x.1 - 1| ≤ Light1.Cu B (I4 + 1) + 1 := by
      have := H.M.u0 x; have := H.M.bd x
      rw [abs_le]; constructor <;> linarith
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg ((U n).1 x.1 - 1))) (ms_pos (s.pos n) x.1).le
    rw [abs_mul_abs_self] at h2
    simp only [vS_ms]; linarith
  intro mb M20 law F hF c r
  set t : ℕ → ℝ := fun n => 2 - mb n with ht
  have tt : ∀ n, mb n = 2 - t n := fun n => by simp only [ht]; ring
  have t2 : Tendsto t atTop (𝓝 2) := by
    simpa using M20.const_sub 2
  -- everything in terms of the finite models
  have cv : ∀ n (G : ℝ → ℝ → ℝ) (f : S4 → ℝ), gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (mb n)) (Λ n) (fun φ => G (avgL (l n) (J n) (a n) (Λ n) φ) (psiL (J n) (a n) (Λ n) (U n).1 f φ))
      = avg (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n) + vb (fun x : Λ n => ms (a n) x.1) (fun x => (U n).1 x.1) (t n) 0)
        fun χ => G (Yp (lam n) (fun x : Λ n => ms (a n) x.1) χ) (ls (fun x : Λ n => ms (a n) x.1 * pr (fun x : Λ n => ms (a n) x.1) (fun x => (U n).1 x.1) (fun z => f (stereo (pt (a n) z.1))) x) χ) := fun n G f => by
    rw [tt, to_avg (s.quartic n) (J0 n) (s.pos n) (Λ n) (t n) fun x => (U n).1 x.1]
    simp only [avg_ext (s.quartic n) (J0 n) (s.pos n), psi_ext (s.quartic n) (J0 n) (s.pos n)]
    rfl
  constructor
  swap
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [cv n (fun y z => Real.sin (r * y + z))]
    refine (avg_odd _ _ _ fun χ => ?_).symm
    rw [← Real.sin_neg]; congr 1
    unfold Yp ls
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hU
  choose ρ A HB using fun m => hn0 (m + n0) (by omega)
  have sh : Tendsto (fun m : ℕ => m + n0) atTop atTop := tendsto_add_atTop_nat n0
  have S : Sq (fun m => lam (m + n0)) (fun m (x : Λ (m + n0)) => ms (a (m + n0)) x.1) (fun m => bS (2 * b (m + n0)) (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) (fun m => JS (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) ρ A
      (fun m => 2 * e (m + n0)) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) (fun m x => (U (m + n0)).1 x.1) (fun m => (U (m + n0)).2) (fun m => XX (m + n0)) (fun m => t (m + n0)) :=
    ⟨HB, lam0.comp sh, lX.comp sh, e2t.comp sh, t2.comp sh⟩
  -- the law of the average
  have lw : ∀ G : ℝ → ℝ, Continuous G → (∃ C c : ℝ, ∀ y, |G y| ≤ C * Real.exp (c * |y|)) → Tendsto (fun m => avg (fun x : Λ (m + n0) => lam (m + n0) * ms (a (m + n0)) x.1) (bS (2 * b (m + n0)) (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) (JS (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0)) + vb (fun x : Λ (m + n0) => ms (a (m + n0)) x.1) (fun x => (U (m + n0)).1 x.1) (t (m + n0)) 0)
        fun χ => G (Yp (lam (m + n0)) (fun x : Λ (m + n0) => ms (a (m + n0)) x.1) χ)) atTop (𝓝 (meanL κ G)) := fun G cG hG =>
    ((law G cG hG).comp sh).congr fun m => cv (m + n0) (fun y _ => G y) 0
  -- the test functions
  have F2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  obtain ⟨D, D0, hD⟩ := gLap_bd hF
  set f : ∀ m, Λ (m + n0) → ℝ := fun m x => -sphLap F (stereo (pt (a (m + n0)) x.1)) with hf
  set q : ∀ m, Λ (m + n0) → ℝ := fun m x => F (stereo (pt (a (m + n0)) x.1)) with hq
  have gg : ∀ m, (fun x : Λ (m + n0) => gLap F (pt (a (m + n0)) x.1)) = fun x => f m x + 2 * q m x := fun m => rfl
  have eq0 : Tendsto (fun m => L1 (fun x : Λ (m + n0) => ms (a (m + n0)) x.1) fun x => q m x - ap (fun x : Λ (m + n0) => ms (a (m + n0)) x.1) (S2 (fun x : Λ (m + n0) => lam (m + n0) * ms (a (m + n0)) x.1) (bS (2 * b (m + n0)) (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) (JS (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0)))) (fun x => gLap F (pt (a (m + n0)) x.1)) x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ δ0 => ?_
    obtain ⟨K, κ0, a₀, κ00, a₀0, H⟩ := eq_ev I hF (half_pos δ0)
    filter_upwards [sh.eventually (grow K), sh.eventually (ut.eventually_le_const κ00), sh.eventually (s.lim.eventually_le_const a₀0)] with m g1 g2 g3
    have Hm := HB m
    have up : ∀ x ∈ Λ (m + n0), ∑ z ∈ Λ (m + n0), ms (a (m + n0)) z * Gs (l (m + n0)) (2 * b (m + n0)) (Jc (nphi (l (m + n0)) (2 * b (m + n0)))) (a (m + n0)) (Λ (m + n0)) x z ≤ 1 := fun x hx => by
      have h1 := Hm.L.up ⟨x, hx⟩; have h2 := Hm.e1
      rw [← Finset.sum_coe_sort (Λ (m + n0)), ← c2]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (h1.trans (by linarith))
      rw [S2S (s.quartic _) (J0' _) (s.pos _)]
    have h := H (mu := 2 * b (m + n0)) (N := N (m + n0)) (s.quartic _) (s.pos _) g3 (by rw [← c1]; exact g2) (s.inside _) g1 up
    rw [← c2, ← Finset.sum_coe_sort (Λ (m + n0))] at h
    rw [Real.dist_0_eq_abs, abs_of_nonneg (Light1.L1_nn Hm.L.m0 _)]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h) (half_lt_self δ0)
    unfold L1 ap
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_sub_comm, ← Finset.sum_coe_sort (Λ (m + n0))]
    refine congrArg (fun z => ms (a (m + n0)) x.1 * |z - F (st (pt (a (m + n0)) x.1))|) (Finset.sum_congr rfl fun z _ => ?_)
    exact congrArg (fun w => ms (a (m + n0)) z.1 * (w * gLap F (pt (a (m + n0)) z.1))) (S2S (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (Λ (m + n0)) x z)
  have fD : ∀ m x, |f m x| ≤ D := fun m x => by simp only [hf]; rw [abs_neg]; exact (hD _).2.1
  have qD : ∀ m x, |q m x| ≤ D := fun m x => (hD _).1
  have full := S.full (𝓛 := meanL κ) (σ := meanL κ fun y => y ^ 2) (by rw [meanL_eq]; exact qav_pos I0 _)
    (fun G cG hG => lw G cG ⟨1, 0, fun y => by simpa using hG y⟩)
    (lw (fun y => y ^ 2) (by fun_prop) ⟨2, 1, fun y => by
      have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
      rw [abs_of_nonneg (sq_nonneg y), one_mul, ← sq_abs]; nlinarith [abs_nonneg y]⟩)
    (tent_small _) fD qD ?_ (Q := ∫ p : S4, F p * -sphLap F p ∂area) ?_ ?_ c r
  · rw [neg_div]
    refine (tendsto_add_atTop_iff_nat n0).1 (full.congr fun m => ?_)
    exact (cv (m + n0) (fun y z => Real.cos (r * y + z)) fun p => -sphLap F p + c).symm
  · refine eq0.congr fun m => ?_
    congr 1; ext x
    rw [gg m, Light1.ap_add, Light1.ap_smul]; ring
  · -- the covariance
    refine Metric.tendsto_nhds.2 fun η η0 => ?_
    have cL := S4.lap_cont F2
    have cF : Continuous fun p : S4 => F p := F2.continuous.comp continuous_subtypeVal
    obtain ⟨K, a₀, a₀0, H⟩ := riem_ev (h := fun y => W y ^ 4 * (F (stereo y) * -sphLap F (stereo y))) ((W_cont.pow 4).mul ((cF.mul cL.neg).comp S4.sp_cont)) (D := D * D) (fun y => by
      have w4 := pow_pos (W_pos y) 4
      rw [abs_mul, abs_of_pos w4, abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hD _).1 (hD _).2.1 (abs_nonneg _) D0.le) w4.le) (half_pos η0)
    filter_upwards [sh.eventually (grow K), sh.eventually (s.lim.eventually_le_const a₀0)] with m g1 g2
    have h := H _ (s.pos (m + n0)) g2 (Λ (m + n0)) g1
    have e1 : ∫ p : S4, F p * -sphLap F p ∂area = ∫ y, W y ^ 4 * (F (stereo y) * -sphLap F (stereo y)) := S4.area_chart (cF.mul cL.neg).measurable
    rw [Real.dist_eq, e1]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h) (half_lt_self η0)
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Λ (m + n0))]
    exact Finset.sum_congr rfl fun x _ => by simp only [hf, hq]; unfold ms; ring
  · -- the mean of a Laplacian
    refine squeeze_zero_norm (a := fun m => D * (2 * e (m + n0) * (I4 + 1)) + 2 * L1 (fun x : Λ (m + n0) => ms (a (m + n0)) x.1) fun x => q m x - ap (fun x : Λ (m + n0) => ms (a (m + n0)) x.1) (S2 (fun x : Λ (m + n0) => lam (m + n0) * ms (a (m + n0)) x.1) (bS (2 * b (m + n0)) (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) (JS (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0)))) (fun x => gLap F (pt (a (m + n0)) x.1)) x) (fun m => ?_)
      (by simpa using (((e2t.comp sh).mul_const (I4 + 1)).const_mul D).add (eq0.const_mul 2))
    have L := (HB m).L
    set mm : Λ (m + n0) → ℝ := fun x => ms (a (m + n0)) x.1 with hmm
    set G0 := S2 (fun x : Λ (m + n0) => lam (m + n0) * mm x) (bS (2 * b (m + n0)) (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) (JS (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0))) with hG0
    set g : Λ (m + n0) → ℝ := fun x => gLap F (pt (a (m + n0)) x.1) with hg
    have gD : ∀ x, |g x| ≤ D := fun x => (hD _).2.2
    have sy := Light1.ap_symm (m := mm) L.s0 (fun _ => 1) g
    simp only [one_mul] at sy
    have e1 : ∑ x, mm x * f m x = ∑ x, mm x * ((1 - 2 * ap mm G0 (fun _ => 1) x) * g x) - 2 * ∑ x, mm x * (q m x - ap mm G0 g x) := by
      have h1 : ∑ x, mm x * ((1 - 2 * ap mm G0 (fun _ => 1) x) * g x) = ∑ x, mm x * g x - 2 * ∑ x, mm x * (ap mm G0 (fun _ => 1) x * g x) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x, mm x * (q m x - ap mm G0 g x) = ∑ x, mm x * q m x - ∑ x, mm x * ap mm G0 g x := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h3 : ∑ x, mm x * g x = ∑ x, mm x * f m x + 2 * ∑ x, mm x * q m x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [show g x = f m x + 2 * q m x from rfl]; ring
      rw [h1, h2, h3, ← sy]; ring
    rw [Real.norm_eq_abs, e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have h := mul_le_mul_of_nonneg_left (L.small.trans (mul_le_mul_of_nonneg_left L.vol2 L.e0)) D0.le
      refine le_trans ?_ h
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      have r := L.row x
      have a1 : ap mm G0 (fun _ => 1) x = ∑ z, mm z * G0 x z := by unfold ap; simp only [mul_one]
      rw [abs_mul, abs_mul, abs_of_pos (L.m0 x), a1, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left (mul_le_mul r (gD x) (abs_nonneg _) ((abs_nonneg _).trans r)) (L.m0 x).le
      linarith
    · rw [abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) zero_le_two
      exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_pos (L.m0 x)]

/-- **The average and the other modes of a light field on the sphere.** -/
theorem light_modes : LightModes := by
  intro l b J a N Λ s
  obtain ⟨u, τ, h1, h2, h3⟩ := modes_of_mean s
  refine ⟨u, τ, h1, h2, fun κ => ?_⟩
  obtain ⟨M2, M20, sm, law⟩ := light_mean.2 l b J a N Λ s κ
  refine ⟨M2, M20, sm, fun θ => h3 (κ + θ) _ ?_ (law θ)⟩
  have lt : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using s.small.const_mul 4)
    · have := s.quartic n; unfold lamL; positivity
    · have q0 : 0 ≤ l n / J n ^ 2 := div_nonneg (s.quartic n).le (sq_nonneg _)
      have x1 : 1 ≤ (1 + Real.log (1 + (N n : ℝ))) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))))
      have : lamL (l n) (J n) = 4 * (l n / J n ^ 2) := by unfold lamL; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right q0 x1) (by norm_num)
  simpa using M20.add ((Light1.sq0 lt).const_mul θ)

end FlatTriviality
