module

public import DSTriviality.LightHyp
public import DSTriviality.RegionGrow

/-!
# Light fields in all regions that contain a large cube
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-! ## The cubes -/

lemma log_le4 {y : ℝ} (y0 : 0 < y) : Real.log y ≤ 4 * √√y := by
  have q := Real.sqrt_pos.2 (Real.sqrt_pos.2 y0)
  have e : y = √√y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt y0.le]
  conv_lhs => rw [e, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos q]

lemma lam_pos {l J : ℝ} (hl : 0 < l) (J0 : 0 < J) : 0 < lamL l J := by unfold lamL; positivity

/-- `λ → 0`, and `λ^{2/3} log → 0`. -/
lemma inf_lam {l b J a : ℕ → ℝ} (s : SeqInf l b J a) : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0) ∧ Tendsto (fun n => lamL (l n) (J n) ^ (2 / 3 : ℝ) * (1 + Real.log (1 + 1 / a n))) atTop (𝓝 0) := by
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 := fun n => lam_pos (s.quartic n) (J0 n)
  have X1 := s.lg
  have h : Tendsto (fun n => lamL (l n) (J n) * (1 + Real.log (1 + 1 / a n)) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have := s.small.const_mul 4
    rw [mul_zero] at this
    exact this.congr fun n => by unfold lamL; ring
  refine ⟨squeeze_zero (fun n => (L0 n).le) (fun n => le_mul_of_one_le_right (L0 n).le ((X1 n).trans (rp32_ge (X1 n)))) h, ?_⟩
  have h2 := h.rpow_const (p := (2 / 3 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h2
  refine h2.congr fun n => ?_
  have x0 := zero_le_one.trans (X1 n)
  rw [Real.mul_rpow (L0 n).le (Real.rpow_nonneg x0 _), ← Real.rpow_mul x0]; norm_num

/-- The size of the cubes. -/
noncomputable def szN (l J a g : ℝ) : ℕ := ⌈g / (a ^ 3 * lamL l J ^ 2)⌉₊ + 1

lemma szN_ge {l J a g : ℝ} : g / (a ^ 3 * lamL l J ^ 2) ≤ szN l J a g := by
  unfold szN; push_cast; exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

/-- The cubes are large, and still small enough for the theorems on finite regions. -/
lemma cube_ok {l b J a g : ℕ → ℝ} (s : SeqInf l b J a) (g1 : ∀ n, 1 ≤ g n) (gt : Tendsto (fun n => √(lamL (l n) (J n)) * Real.log (g n)) atTop (𝓝 0)) :
    SeqLight l b J a (fun n => szN (l n) (J n) (a n) (g n)) (fun n => cube (szN (l n) (J n) (a n) (g n))) ∧ BigCube l J a (fun n => szN (l n) (J n) (a n) (g n)) ∧
    Tendsto (fun n => a n * szN (l n) (J n) (a n) (g n)) atTop atTop := by
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have a0 := s.pos
  obtain ⟨Lt, sX⟩ := inf_lam s
  set L : ℕ → ℝ := fun n => lamL (l n) (J n) with hL
  have L0 : ∀ n, 0 < L n := fun n => lam_pos (s.quartic n) (J0 n)
  set N : ℕ → ℕ := fun n => szN (l n) (J n) (a n) (g n) with hN
  have Ng : ∀ n, g n / (a n ^ 3 * L n ^ 2) ≤ N n := fun n => szN_ge
  set r : ℕ → ℝ := fun n => L n ^ (2 / 3 : ℝ) with hr
  have r0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (L0 n).le _
  have rs : ∀ n, L n ≤ 1 → r n ≤ √(L n) := fun n h => by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge (L0 n) h (by norm_num)
  have ev : ∀ᶠ n in atTop, a n ≤ 1 ∧ L n ≤ 1 := (s.lim.eventually_le_const one_pos).and (Lt.eventually_le_const one_pos)
  have aN : Tendsto (fun n => a n * N n) atTop atTop := by
    have h : Tendsto (fun n => (a n)⁻¹) atTop atTop := (tendsto_nhdsWithin_iff.2 ⟨s.lim, Eventually.of_forall a0⟩).inv_tendsto_nhdsGT_zero
    refine tendsto_atTop_mono' _ (ev.mono fun n h => ?_) h
    have p := a0 n; have q := L0 n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Ng n) p.le)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc (a n)⁻¹ * (a n ^ 3 * L n ^ 2) = a n * (a n * L n ^ 2) := by field_simp
      _ ≤ a n * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ h.1 (sq_nonneg _) (pow_le_one₀ q.le h.2)) p.le
      _ ≤ a n * g n := mul_le_mul_of_nonneg_left (g1 n) p.le
  refine ⟨⟨s.quartic, s.crit, a0, s.lim, fun n => Finset.Subset.rfl, fun r => ?_, ?_⟩, ⟨fun n => Nat.le_add_left 1 _, ?_⟩, aN⟩
  · filter_upwards [aN.eventually_ge_atTop r] with n hn x hx
    refine mem_zb.2 (Current.nrm_le.2 fun i => ?_)
    have h := (hx i).trans hn
    rw [abs_mul, abs_of_pos (a0 n)] at h
    have h := le_of_mul_le_mul_left h (a0 n)
    have h2 : ((x i).natAbs : ℝ) ≤ N n := by rwa [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h2
  · have t1 : Tendsto (fun n => √(L n) * Real.log (1 + 1 / L n)) atTop (𝓝 0) := by
      have c : Tendsto (fun n => 4 * √√(L n ^ 2 + L n)) atTop (𝓝 0) := by
        have h : Tendsto (fun n => L n ^ 2 + L n) atTop (𝓝 0) := by simpa using (Lt.pow 2).add Lt
        simpa using ((Real.continuous_sqrt.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp h)).const_mul 4
      refine squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (le_add_of_nonneg_right (by have := L0 n; positivity)))) (fun n => ?_) c
      have q := L0 n
      refine (mul_le_mul_of_nonneg_left (log_le4 (by positivity)) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      have e : L n ^ 2 + L n = L n ^ 2 * (1 + 1 / L n) := by field_simp
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq q.le, Real.sqrt_mul q.le]; ring
    have t2 : Tendsto (fun n => r n * (1 + Real.log (4 * g n * (1 + 1 / a n) ^ 3 * (1 + 1 / L n) ^ 2))) atTop (𝓝 0) := by
      have rt : Tendsto (fun n => √(L n)) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp Lt; rw [Real.sqrt_zero] at h; exact h
      have := (((rt.mul_const (Real.log 4)).add gt).add (sX.const_mul 3)).add (t1.const_mul 2)
      have z : 0 * Real.log 4 + 0 + 3 * 0 + 2 * 0 = (0:ℝ) := by ring
      rw [z] at this
      refine squeeze_zero' (.of_forall fun n => ?_) (ev.mono fun n hn => ?_) this
      · have p := a0 n; have q := L0 n
        refine mul_nonneg (r0 n) (add_nonneg zero_le_one (Real.log_nonneg ?_))
        have h1 : 1 ≤ (1 + 1 / a n) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
        have h2 : 1 ≤ (1 + 1 / L n) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [g1 n]) h1) h2
      · have p := a0 n; have q := L0 n; have g0 : 0 < g n := one_pos.trans_le (g1 n)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) g0.ne', Real.log_pow, Real.log_pow]
        push_cast
        have k := rs n hn.2
        have k1 := mul_le_mul_of_nonneg_right k (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
        have k2 := mul_le_mul_of_nonneg_right k (Real.log_nonneg (g1 n))
        have k3 := mul_le_mul_of_nonneg_right k (Real.log_nonneg (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / L n)))
        have k4 := r0 n
        have e : r n * (1 + (Real.log 4 + Real.log (g n) + 3 * Real.log (1 + 1 / a n) + 2 * Real.log (1 + 1 / L n))) = r n + r n * Real.log 4 + r n * Real.log (g n) + 3 * (r n * Real.log (1 + 1 / a n)) + 2 * (r n * Real.log (1 + 1 / L n)) := by ring
        have e2 : 3 * (r n * (1 + Real.log (1 + 1 / a n))) = 3 * r n + 3 * (r n * Real.log (1 + 1 / a n)) := by ring
        rw [e]
        change _ ≤ _ + 3 * (r n * (1 + Real.log (1 + 1 / a n))) + _
        rw [e2]; linarith
    have t3 := t2.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at t3
    have t4 := t3.div_const 4
    rw [zero_div] at t4
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (div_nonneg (s.quartic n).le (sq_nonneg _)) (Real.rpow_nonneg (zero_le_one.trans (one_lg (Nat.cast_nonneg _))) _)) (ev.mono fun n h => ?_) t4
    have p := a0 n; have q := L0 n; have g0 := g1 n
    have b : 1 + (N n : ℝ) ≤ 4 * g n * (1 + 1 / a n) ^ 3 * (1 + 1 / L n) ^ 2 := by
      have c1 : (N n : ℝ) ≤ g n / (a n ^ 3 * L n ^ 2) + 2 := by
        simp only [hN]; unfold szN; push_cast
        have := (Nat.ceil_lt_add_one (show 0 ≤ g n / (a n ^ 3 * L n ^ 2) by positivity)).le
        linarith
      have c2 : g n / (a n ^ 3 * L n ^ 2) = g n * ((1 / a n) ^ 3 * (1 / L n) ^ 2) := by field_simp
      set A := 1 / a n with hA; set B := 1 / L n with hB
      have A0 : 0 ≤ A := by positivity
      have B0 : 0 ≤ B := by positivity
      have h1 : 1 ≤ (1 + A) ^ 3 := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ (1 + B) ^ 2 := one_le_pow₀ (by linarith)
      have h3 : A ^ 3 * B ^ 2 ≤ (1 + A) ^ 3 * (1 + B) ^ 2 := mul_le_mul (pow_le_pow_left₀ A0 (by linarith) 3) (pow_le_pow_left₀ B0 (by linarith) 2) (by positivity) (by positivity)
      have h4 : 1 ≤ (1 + A) ^ 3 * (1 + B) ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
      have h5 : 1 ≤ g n * ((1 + A) ^ 3 * (1 + B) ^ 2) := one_le_mul_of_one_le_of_one_le g0 h4
      have h6 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans g0)
      rw [c2] at c1
      calc 1 + (N n : ℝ) ≤ 4 * (g n * ((1 + A) ^ 3 * (1 + B) ^ 2)) := by linarith
        _ = _ := by ring
    have lg := Real.log_le_log (by positivity : (0:ℝ) < 1 + N n) b
    have l0 : 0 ≤ Real.log (1 + (N n : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have x0 : 0 ≤ 1 + Real.log (1 + (N n : ℝ)) := by linarith
    have e : l n / J n ^ 2 * (1 + Real.log (1 + (N n : ℝ))) ^ (3 / 2 : ℝ) = (r n * (1 + Real.log (1 + (N n : ℝ)))) ^ (3 / 2 : ℝ) / 4 := by
      rw [Real.mul_rpow (r0 n) x0, hr, ← Real.rpow_mul q.le, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]; simp only [hL]; unfold lamL; ring
    rw [e]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg (r0 n) x0) (mul_le_mul_of_nonneg_left (add_le_add le_rfl lg) (r0 n)) (by norm_num)) (by norm_num)
  · refine squeeze_zero' (Eventually.of_forall fun n => by have := L0 n; have := a0 n; positivity) (ev.mono fun n h => ?_) s.lim
    have p := a0 n; have q := L0 n
    have c : 1 / (a n * L n) ≤ L n * (a n ^ 2 * N n) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ng n) (by positivity)) q.le)
      have : L n * (a n ^ 2 * (g n / (a n ^ 3 * L n ^ 2))) = g n / (a n * L n) := by field_simp
      rw [this]; exact div_le_div_of_nonneg_right (g1 n) (by positivity)
    calc 1 / (L n * (a n ^ 2 * N n)) ≤ 1 / (1 / (a n * L n)) := one_div_le_one_div_of_le (by positivity) c
      _ = a n * L n := one_div_one_div _
      _ ≤ a n := mul_le_of_le_one_right p.le h.2

/-- A larger factor gives a larger cube. -/
lemma szN_mono {l J a g g' : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (h : g ≤ g') : cube (szN l J a g) ⊆ cube (szN l J a g') := by
  have := lam_pos hl J0
  exact zb_sub (Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_right h (by positivity))) 1)

/-! ## The mass -/

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a)
include hl J0 a0

/-- Second moments and exponential moments increase when the mass decreases. -/
lemma site_mass (V : Finset Z4) {A A' : ℝ} (A0 : 0 ≤ A) (hA : A ≤ A') {ρ : Site → ℝ} (h0 : ∀ x, 0 ≤ ρ x) :
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V ρ φ ^ 2) ≤ gibbsK (phiSpin l b) (siteK J a (2 - A')) V (fun φ => Lf J a V ρ φ ^ 2) ∧
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (Lf J a V ρ φ)) ≤ gibbsK (phiSpin l b) (siteK J a (2 - A')) V (fun φ => Real.exp (Lf J a V ρ φ)) := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have P := lin_sm hl J0 a0 V
  have K0 := all_nn hl J0 a0 V A0
  have le : ∀ x y : V, (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) x y ≤ (JS J.toNNReal a V + Matrix.diagonal fun x : V => A' * ms a x.1) x y := fun x y => by
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    refine add_le_add le_rfl ?_
    split_ifs; exacts [mul_le_mul_of_nonneg_right hA (ms_pos a0 x.1).le, le_rfl]
  have k0 : ∀ x : V, 0 ≤ ms a x.1 * ρ x.1 := fun x => mul_nonneg (ms_pos a0 x.1).le (h0 _)
  constructor
  · rw [sq_sum P, sq_sum P]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mf_mono P K0 le k0 (fun _ => le_rfl) x) (k0 x)
  · have := (trig_mono (b := bS (2 * b) J.toNNReal a V) P K0 le (h := fun x : V => ms a x.1 * ρ x.1) (k := fun x : V => ms a x.1 * ρ x.1) fun x => (abs_of_nonneg (k0 x)).le).1
    linarith [(abs_nonneg _).trans this]

/-- Growth of exponential moments. -/
lemma site_grow (V : Finset Z4) {A : ℝ} (A0 : 0 ≤ A) {ρ : Site → ℝ} (h0 : ∀ x, 0 ≤ ρ x) {T L : ℝ} (T1 : 1 ≤ T) (h : gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (Lf J a V ρ φ)) ≤ Real.exp L) :
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (T * Lf J a V ρ φ)) ≤ Real.exp (T ^ 2 * L) := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0] at h ⊢
  exact grow_sq (lin_sm hl J0 a0 V) (all_nn hl J0 a0 V A0) (fun x => mul_nonneg (ms_pos a0 x.1).le (h0 _)) T1 h

/-- A smaller factor in the exponent. -/
lemma site_le (V : Finset Z4) (A : ℝ) (ρ : Site → ℝ) {q k : ℝ} (q0 : 0 ≤ q) (hq : q ≤ k) :
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (q * Lf J a V ρ φ)) ≤ gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (k * Lf J a V ρ φ)) + 1 := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have P := lin_sm hl J0 a0 V
  rw [← avg_one (b := bS (2 * b) J.toNNReal a V) P (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1), ← avg_add' P _ (tame_exps _ _) (.const 1)]
  refine avg_mono' P _ (tame_exps _ _) ((tame_exps _ _).add (.const 1)) fun φ => ?_
  rcases le_total 0 (Src.lin (fun x : V => ms a x.1 * ρ x.1) φ) with h | h
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hq h)).trans (le_add_of_nonneg_right zero_le_one)
  · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos q0 h)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

end one

/-! ## From a cube to larger regions -/

/-- What `region` gives for the cube of size `N` and the region `Λ`. -/
structure Fk (l b J a A : ℝ) (N : ℕ) (Λ : Finset Site) (C R Q : ℝ) : Prop where
  A0 : 0 ≤ A
  vW : I4 / 2 ≤ volL a (cube N)
  vL : I4 / 2 ≤ volL a Λ
  vU : volL a Λ ≤ I4 + 1
  dv : 0 ≤ volL a Λ - volL a (cube N)
  dt : volL a Λ - volL a (cube N) ≤ 216 * 256 / (a * N) ^ 4
  Q0 : 0 ≤ Q
  QC : √(lamL l J) * Q ≤ C
  all : ∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a Λ ρ φ ^ 2) ≤ R * Q
  l1 : ∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a Λ ρ φ ^ 2) ≤ (∑ x ∈ Λ, vS a x * |ρ x|) * (R * Q)
  rest : ∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a (Λ \ zb N) ρ φ ^ 2) ≤ R * (volL a Λ - volL a (cube N)) * Q
  trig : ∀ q : ℝ, 0 ≤ q → ∀ ρ : Site → ℝ, (∀ x ∈ cube N, |ρ x| ≤ q) →
    |gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Real.cos (Lf J a (cube N) ρ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) (cube N) fun φ => Real.cos (Lf J a (cube N) ρ φ)|
      ≤ (Real.exp (q ^ 2 * C * (1 / (lamL l J * (a ^ 2 * N)))) - 1) * gibbsK (phiSpin l b) (siteK J a (2 - A)) (cube N) fun φ => Real.exp (q * Lf J a (cube N) (fun _ => 1) φ)

/-- `region` along a sequence, and for each member of the sequence for all larger cubes. -/
lemma facts_core {l b J a A : ℕ → ℝ} {N : ℕ → ℕ} {R : ℝ} (s : CubeSeq l b J a A N R) (B : BigCube l J a N) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K) :
    ∃ (C : ℝ) (Q : ℕ → ℝ), 0 < C ∧ ∀ᶠ n in atTop, lamL (l n) (J n) ≤ 1 ∧ (∀ Λ : Finset Site, cube (N n) ⊆ Λ → Fk (l n) (b n) (J n) (a n) (A n) (N n) Λ C R (Q n)) ∧
      ∃ (C' Q' G' : ℝ) (N' : ℕ), 0 < C' ∧ N n ≤ N' ∧ ∀ M : ℕ, N' ≤ M → (∀ Λ : Finset Site, cube M ⊆ Λ → Fk (l n) (b n) (J n) (a n) (A n) M Λ C' R Q') ∧
        gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => Lf (J n) (a n) (cube M) (fun _ => 1) φ ^ 2) ≤ G' := by
  have I0 := I4_pos
  have R0 := s.R0
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have hl := s.quartic
  have a0 := s.pos
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have Lt := s.lam
  have ve : ∀ n (V : Finset Site), volL (a n) V = ∑ x ∈ V, ms (a n) x := fun n V => by unfold volL; simp only [ms_cf]
  have rest : ∀ n (M : ℕ) (Λ : Finset Site), cube M ⊆ Λ → ∑ x ∈ Λ \ zb M, ms (a n) x = volL (a n) Λ - volL (a n) (cube M) := fun n M Λ sub => by
    have h : zb M ⊆ Λ := sub
    simp only [ve]
    exact Finset.sum_sdiff_eq_sub h
  obtain ⟨r1, a1, r10, a10, -, h1⟩ := vol_ev (show 0 < min (I4 / 2) (1 / (2 * R)) by positivity)
  have vv : ∀ᶠ n in atTop, ∀ V : Finset Site, cube (N n) ⊆ V → |volL (a n) V - I4| ≤ min (I4 / 2) (1 / (2 * R)) ∧ volL (a n) V ≤ I4 + 1 := by
    obtain ⟨r2, a2, r20, a20, -, h2⟩ := vol_ev one_pos
    filter_upwards [s.grow r1, s.lim.eventually_le_const a10, s.lim.eventually_le_const a20] with n g1 g2 g3 V hV
    have k := h1 (a n) (a0 n) g2 V
    have k2 := k.2 fun x hx => hV (g1 x fun i => by
      rw [abs_mul, abs_of_pos (a0 n)]
      have : |(x i : ℝ)| ≤ nrm x := by
        have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
        rwa [Nat.cast_natAbs, Int.cast_abs] at h
      exact (mul_le_mul_of_nonneg_left this (a0 n).le).trans hx)
    rw [ve]
    exact ⟨abs_le.2 ⟨by linarith, by linarith [k.1]⟩, (h2 (a n) (a0 n) g3 V).1⟩
  set T : ℕ → ℝ := fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) fun φ => Lf (J n) (a n) (cube (N n)) (fun _ => 1) φ ^ 2 with hT
  have T0 : ∀ n, 0 ≤ T n := fun n => site_sq (hl n) (J0 n) (a0 n) _ _ _
  have ST : ∀ n, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) = √(lamL (l n) (J n)) / volL (a n) (cube (N n)) ^ 2 * T n := fun n => by
    have smul : ∀ (V : Finset Site) (c : ℝ) (F : (Site → ℝ) → ℝ), gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) V (fun φ => c * F φ) = c * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) V F := fun V c F => by
      rw [to_all (hl n) (J0 n) (a0 n), to_all (hl n) (J0 n) (a0 n), avg_smul']
    simp only [hT, ← smul]
    congr 1; ext φ
    rw [avgL_Lf, mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  set C1 := (I4 + 1) ^ 2 * |K| + 1 with hC1
  have C10 : 0 < C1 := by positivity
  have aN : ∀ n, 0 < a n ^ 2 * N n := fun n => mul_pos (pow_pos (a0 n) 2) (by exact_mod_cast B.one n)
  -- the bound for the second moment
  have Tb : ∀ᶠ n in atTop, √(lamL (l n) (J n)) * (1 + T n) ≤ C1 := by
    filter_upwards [hS, vv, Lt.eventually_le_const one_pos] with n h1 h2 h3
    have k := (h2 _ (Finset.Subset.refl _))
    have k1 := abs_le.1 k.1
    have v0 : 0 < volL (a n) (cube (N n)) := by linarith [min_le_left (I4 / 2) (1 / (2 * R)), k1.1]
    have s1 : √(lamL (l n) (J n)) ≤ 1 := Real.sqrt_le_one.2 h3
    have e : √(lamL (l n) (J n)) * T n = volL (a n) (cube (N n)) ^ 2 * (√(lamL (l n) (J n)) / volL (a n) (cube (N n)) ^ 2 * T n) := by field_simp
    rw [ST] at h1
    have : volL (a n) (cube (N n)) ^ 2 * (√(lamL (l n) (J n)) / volL (a n) (cube (N n)) ^ 2 * T n) ≤ (I4 + 1) ^ 2 * |K| :=
      mul_le_mul (pow_le_pow_left₀ v0.le k.2 2) (h1.trans (le_abs_self K)) (mul_nonneg (by positivity) (T0 n)) (by positivity)
    rw [mul_add, mul_one, e]; linarith
  have key : ∀ n, √(lamL (l n) (J n)) * (1 + T n) ≤ C1 → R / (a n ^ 2 * N n) * (1 + T n) ^ 2 ≤ R * C1 ^ 2 * (1 / (lamL (l n) (J n) * (a n ^ 2 * N n))) := fun n h => by
    have k := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by linarith [T0 n])) h 2
    rw [mul_pow, Real.sq_sqrt (L0 n).le] at k
    have := aN n; have l1 := L0 n
    calc R / (a n ^ 2 * N n) * (1 + T n) ^ 2 = R / (lamL (l n) (J n) * (a n ^ 2 * N n)) * (lamL (l n) (J n) * (1 + T n) ^ 2) := by field_simp
      _ ≤ R / (lamL (l n) (J n) * (a n ^ 2 * N n)) * C1 ^ 2 := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by ring
  refine ⟨max C1 (R * C1 ^ 2), fun n => 1 + T n, lt_max_of_lt_left C10, ?_⟩
  have big : Tendsto (fun n => R * C1 ^ 2 * (1 / (lamL (l n) (J n) * (a n ^ 2 * N n)))) atTop (𝓝 0) := by simpa using B.big.const_mul (R * C1 ^ 2)
  filter_upwards [s.rgn, Lt.eventually_le_const one_pos, vv, Tb, big.eventually_le_const one_pos] with n ⟨h3, H⟩ h2 h5 h6 h7
  -- one cube
  have one : ∀ (M : ℕ) (T : ℝ) (C : ℝ), 1 ≤ M → cube (N n) ⊆ cube M → gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => Lf (J n) (a n) (cube M) (fun _ => 1) φ ^ 2) ≤ T → 0 ≤ T →
      R / (a n ^ 2 * M) * (1 + T) ≤ 1 → √(lamL (l n) (J n)) * (1 + T) ≤ C → R / (a n ^ 2 * M) * (1 + T) ^ 2 ≤ C * (1 / (lamL (l n) (J n) * (a n ^ 2 * M))) →
        ∀ Λ : Finset Site, cube M ⊆ Λ → Fk (l n) (b n) (J n) (a n) (A n) M Λ C R (1 + T) := fun M T C M1 hM hT T0 sm hC hk Λ sub => by
    have w1 := h5 _ hM
    have w2 := h5 _ (hM.trans sub)
    have x1 := abs_le.1 w1.1; have x2 := abs_le.1 w2.1
    have m1 := min_le_left (I4 / 2) (1 / (2 * R)); have m2 := min_le_right (I4 / 2) (1 / (2 * R))
    have dv : R * (volL (a n) Λ - volL (a n) (cube M)) ≤ 1 := by
      have : volL (a n) Λ - volL (a n) (cube M) ≤ 1 / R := by
        have e : 1 / R = 1 / (2 * R) + 1 / (2 * R) := by field_simp; norm_num
        rw [e]; linarith
      calc _ ≤ R * (1 / R) := mul_le_mul_of_nonneg_left this R0.le
        _ = 1 := mul_one_div_cancel R0.ne'
    obtain ⟨g1, g1', g2, g3⟩ := H (T := T) (v := volL (a n) Λ - volL (a n) (cube M)) M1 sub (rest n M Λ sub).le dv hT sm
    refine ⟨h3, by linarith, by linarith, w2.2, ?_, ?_, by linarith, hC, g1, fun ρ hρ => by simpa only [vS_ms] using g1' ρ hρ, g2, fun q q0 ρ hρ => ?_⟩
    · rw [← rest n M Λ sub]; exact Finset.sum_nonneg fun x _ => (ms_pos (a0 n) x).le
    · rw [← rest n M Λ sub]; exact vol_tail (a0 n) M1 _
    · refine (((g3 q q0 _ rfl).2 ρ hρ).1).trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) ?_)
      · calc _ = q ^ 2 * (R / (a n ^ 2 * M) * (1 + T) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hk (sq_nonneg q)
          _ = _ := by ring
      · rw [to_all (hl n) (J0 n) (a0 n)]; exact avg_nonneg' (lin_sm (hl n) (J0 n) (a0 n) _) _ fun φ => (Real.exp_pos _).le
  have sm : R / (a n ^ 2 * N n) * (1 + T n) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_pos R0 (aN n)).le) ((key n h6).trans h7)
    nlinarith [T0 n]
  have fk := one (N n) (T n) (max C1 (R * C1 ^ 2)) (B.one n) (Finset.Subset.refl _) le_rfl (T0 n) sm (h6.trans (le_max_left _ _))
    ((key n h6).trans (mul_le_mul_of_nonneg_right (le_max_right C1 _) (by have := L0 n; have := aN n; positivity)))
  refine ⟨h2, fk, ?_⟩
  -- larger cubes
  set T' := R * (1 + T n) with hT'
  have T0' : 0 ≤ T' := mul_nonneg R0.le (by linarith [T0 n])
  have L1 := L0 n
  have p := a0 n
  obtain ⟨N', hN'⟩ := exists_nat_ge (R * (1 + T') / a n ^ 2)
  refine ⟨√(lamL (l n) (J n)) * (1 + T') + R * (1 + T') ^ 2 * lamL (l n) (J n) + 1, 1 + T', T', max (N n) N', by positivity, le_max_left _ _, fun M hM => ?_⟩
  have M1 : 1 ≤ M := (B.one n).trans ((le_max_left _ _).trans hM)
  have M0 : (0 : ℝ) < M := by exact_mod_cast M1
  have sub : cube (N n) ⊆ cube M := zb_sub ((le_max_left _ _).trans hM)
  have TM := (fk (cube M) sub).all (fun _ => 1) fun _ => by simp
  refine ⟨one M T' _ M1 sub TM T0' ?_ ?_ ?_, TM⟩
  · have : (N' : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
    have := (div_le_iff₀ (by positivity)).1 (hN'.trans this)
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  · have : 0 ≤ R * (1 + T') ^ 2 * lamL (l n) (J n) := by positivity
    linarith
  · have e : R / (a n ^ 2 * M) * (1 + T') ^ 2 = R * (1 + T') ^ 2 * lamL (l n) (J n) * (1 / (lamL (l n) (J n) * (a n ^ 2 * M))) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ √(lamL (l n) (J n)) * (1 + T') := by positivity
    linarith

/-- The case `λ log^{3/2} → 0`. -/
lemma facts {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {A : ℕ → ℝ} (At : Tendsto A atTop (𝓝 2)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K) :
    ∃ (C R : ℝ) (Q : ℕ → ℝ), 0 < C ∧ 0 < R ∧ ∀ᶠ n in atTop, lamL (l n) (J n) ≤ 1 ∧ (∀ Λ : Finset Site, cube (N n) ⊆ Λ → Fk (l n) (b n) (J n) (a n) (A n) (N n) Λ C R (Q n)) ∧
      ∃ (C' Q' G' : ℝ) (N' : ℕ), 0 < C' ∧ N n ≤ N' ∧ ∀ M : ℕ, N' ≤ M → (∀ Λ : Finset Site, cube M ⊆ Λ → Fk (l n) (b n) (J n) (a n) (A n) M Λ C' R Q') ∧
        gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => Lf (J n) (a n) (cube M) (fun _ => 1) φ ^ 2) ≤ G' := by
  obtain ⟨R, S⟩ := cube_seq s At
  obtain ⟨C, Q, C0, ev⟩ := facts_core S B hS
  exact ⟨C, R, Q, C0, S.R0, ev⟩

end FlatTriviality
