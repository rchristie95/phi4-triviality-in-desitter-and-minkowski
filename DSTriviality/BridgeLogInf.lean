module

public import DSTriviality.BridgeLog
public import DSTriviality.BridgeExact
public import DSTriviality.StatementSphereLogInf

/-!
# Light fields with one logarithm on the infinite lattice: the statement of `StatementSphereLogInf.lean`

The law in cubes of the size `N = 1/(λ² a²)` is `log_core`.  The transfer to larger regions uses the propagator divided by its constant `ζ`; the offsets `2 - M²` can be as large as `3/ζ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.QuarticLaw
open DSTriviality.Current (Z4 zb mem_zb nrm le_nrm)
open GS (nphi)

set_option maxHeartbeats 2000000

namespace FlatTriviality

/-- The size of the cubes. -/
noncomputable def lgN (l J a : ℕ → ℝ) (n : ℕ) : ℕ := ⌈1 / (lamL (l n) (J n) ^ 2 * a n ^ 2)⌉₊ + 1

section
variable {l b J a : ℕ → ℝ} (s : SeqLog l b J a)
include s

lemma lg_L0 (n : ℕ) : 0 < lamL (l n) (J n) := lam_pos (s.quartic n) (s.crit n).1.1

lemma lg_lam : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n => 4 * (l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n)))) (fun n => (lg_L0 s n).le) (fun n => ?_) (by have h := s.small.const_mul 4; rw [mul_zero] at h; exact h)
  have q0 : 0 ≤ l n / J n ^ 2 := div_nonneg (s.quartic n).le (sq_nonneg _)
  have x1 : 1 ≤ 1 + Real.log (1 + 1 / a n) := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by have := s.pos n; positivity)))
  have : lamL (l n) (J n) = 4 * (l n / J n ^ 2) := by unfold lamL; ring
  rw [this]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right q0 x1) (by norm_num)

lemma lgN_ge (n : ℕ) : 1 / (lamL (l n) (J n) ^ 2 * a n ^ 2) ≤ lgN l J a n := by
  unfold lgN; push_cast; exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

lemma lgN_big : BigCube l J a (lgN l J a) := by
  refine ⟨fun n => Nat.le_add_left 1 _, squeeze_zero (fun n => ?_) (fun n => ?_) (lg_lam s)⟩
  · have := lg_L0 s n; positivity
  · have L := lg_L0 s n; have p := s.pos n
    have h := mul_le_mul_of_nonneg_left (lgN_ge s n) (by positivity : 0 ≤ lamL (l n) (J n) * a n ^ 2)
    have e : lamL (l n) (J n) * a n ^ 2 * (1 / (lamL (l n) (J n) ^ 2 * a n ^ 2)) = 1 / lamL (l n) (J n) := by field_simp
    rw [e, mul_assoc] at h
    calc _ ≤ 1 / (1 / lamL (l n) (J n)) := one_div_le_one_div_of_le (by positivity) h
      _ = _ := one_div_one_div _

lemma lgN_size : Tendsto (fun n => a n * lgN l J a n) atTop atTop := by
  have t : Tendsto (fun n => (a n)⁻¹) atTop atTop := (tendsto_nhdsWithin_iff.2 ⟨s.lim, Eventually.of_forall s.pos⟩ : Tendsto a atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ t
  filter_upwards [(lg_lam s).eventually_le_const one_pos] with n h
  have L := lg_L0 s n; have p := s.pos n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lgN_ge s n) p.le)
  have e : a n * (1 / (lamL (l n) (J n) ^ 2 * a n ^ 2)) = (a n)⁻¹ * (1 / lamL (l n) (J n) ^ 2) := by field_simp
  rw [e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 (pow_le_one₀ L.le h))

lemma lgN_grow (r : ℝ) : ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ cube (lgN l J a n) := by
  filter_upwards [(lgN_size s).eventually_ge_atTop r] with n h x hx
  have := le_of_mul_le_mul_left (hx.trans h) (s.pos n)
  exact mem_zb.2 (by exact_mod_cast this)

lemma lgN_log : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 2 * lgN l J a n))) atTop (𝓝 0) := by
  have Lt := lg_lam s
  -- `λ log λ → 0`
  have t0 : Tendsto (fun n => lamL (l n) (J n) * Real.log (lamL (l n) (J n))) atTop (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).comp Lt
    rw [zero_mul] at this; exact this
  have t : Tendsto (fun n => 2 * (l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n))) + (lamL (l n) (J n) * Real.log 7 - 2 * (lamL (l n) (J n) * Real.log (lamL (l n) (J n))))) atTop (𝓝 0) := by
    simpa using (s.small.const_mul 2).add ((Lt.mul_const (Real.log 7)).sub (t0.const_mul 2))
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ t
  · exact mul_nonneg (div_nonneg (s.quartic n).le (sq_nonneg _)) (add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
  filter_upwards [Lt.eventually_le_const one_pos] with n h
  have L := lg_L0 s n; have p := s.pos n
  have qe : l n / J n ^ 2 = lamL (l n) (J n) / 4 := by unfold lamL; ring
  set x := lamL (l n) (J n) with hx
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ L.le h
  have i0 : 0 < 1 / a n := by positivity
  have N1 : (lgN l J a n : ℝ) ≤ 1 / x ^ 2 * (1 / a n) ^ 2 + 2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (x ^ 2 * a n ^ 2))).le
    have e : 1 / (x ^ 2 * a n ^ 2) = 1 / x ^ 2 * (1 / a n) ^ 2 := by field_simp
    unfold lgN; push_cast; rw [← e]; linarith
  have b1 : 1 ≤ 1 / x ^ 2 := (one_le_div (by positivity)).2 x2
  have L1 : Real.log (1 + 2 * lgN l J a n) ≤ 2 * Real.log (1 + 1 / a n) + (Real.log 7 - 2 * Real.log x) := by
    have e : 2 * Real.log (1 + 1 / a n) + (Real.log 7 - 2 * Real.log x) = Real.log ((1 + 1 / a n) ^ 2 * (7 / x ^ 2)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have e2 : (1 + 1 / a n) ^ 2 * (7 / x ^ 2) = 7 * (1 / x ^ 2) * (1 + 2 * (1 / a n) + (1 / a n) ^ 2) := by ring
    rw [e2]
    have h1 : 0 ≤ 1 / x ^ 2 * (1 / a n) := by positivity
    have h2 : 0 ≤ 1 / x ^ 2 * (1 / a n) ^ 2 := by positivity
    linarith
  have L0 : 0 ≤ Real.log (1 + 1 / a n) := Real.log_nonneg (by linarith)
  rw [qe]
  have h7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have lx : Real.log x ≤ 0 := Real.log_nonpos L.le h
  have m := mul_le_mul_of_nonneg_left L1 L.le
  have m1 := mul_nonneg L.le L0
  have m2 := mul_nonneg L.le h7
  have m3 := mul_nonneg L.le (neg_nonneg.2 lx)
  linarith

end

/-- **The law of the average of a light field, with one logarithm, in all large regions and on the infinite lattice.** -/
theorem light_log_inf : LightLogInf := by
  intro l b J a s
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 := lg_L0 s
  obtain ⟨N, B, grow0, log0, size⟩ : ∃ N : ℕ → ℕ, BigCube l J a N ∧ (∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ cube (N n)) ∧
      Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 2 * N n))) atTop (𝓝 0) ∧ Tendsto (fun n => a n * N n) atTop atTop := ⟨lgN l J a, lgN_big s, lgN_grow s, lgN_log s, lgN_size s⟩
  obtain ⟨D, S, z, D1, S0, hz, core⟩ := log_core s (Λ := fun n => cube (N n)) B.one (fun n => Finset.Subset.refl _) grow0 log0
  obtain ⟨R, a₀, R0, a00, -, H⟩ := regionZ S0 D1
  obtain ⟨R', a₁, R0', a10, lip⟩ := mass_lipZ S0 D1
  refine ⟨N, size, fun κ => ?_⟩
  obtain ⟨M, -, bd, law⟩ := core κ
  set r : ℕ → ℝ := fun n => √(lamL (l n) (J n)) with hr
  have r0 : ∀ n, 0 < r n := fun n => Real.sqrt_pos.2 (L0 n)
  -- the cubes, for offsets between zero and `3/z`
  have grow : ∀ t : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ t) → x ∈ cube (N n) := fun t => (grow0 t).mono fun n h x hx => h x (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i).natAbs
    change nrm x = _ at hi
    have h := hx i
    rw [abs_mul, abs_of_pos (a0 n)] at h
    rw [hi, Nat.cast_natAbs, Int.cast_abs]; exact h)
  have seq : ∀ A : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ A n ∧ z n * A n ≤ 3) → CubeSeq l b J a A N R := fun A hA =>
    ⟨hl, s.crit, a0, s.lim, lg_lam s, grow, R0, by
      filter_upwards [hA, hz, s.lim.eventually_le_const a00] with n h1 h2 h3
      exact ⟨h1.1, H (hl n) (s.crit n) (a0 n) h3 h1.1 h2.1 h2.2.1 h1.2 h2.2.2⟩⟩
  -- the law in the regions, for the masses `M`
  have mean := fun (θ : ℝ) (Λ : ℕ → Finset Site) (sub : ∀ n, cube (N n) ⊆ Λ n) (f : ℝ → ℝ) (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) =>
    mean_core (seq (fun n => 2 - (M n + θ * r n)) (bd θ)) B (κ := κ + θ) (by simpa only [sub_sub_cancel] using law θ) sub cf hf
  simp only [sub_sub_cancel] at mean
  have le2 : ∀ θ : ℝ, ∀ᶠ n in atTop, M n + θ * √(lamL (l n) (J n)) ≤ 2 := fun θ => (bd θ).mono fun n h => by linarith [h.1]
  -- the exact masses
  have lip' : ∀ᶠ n in atTop, ∃ R A₂ : ℝ, 0 ≤ R ∧ 2 - (M n + -1 * √(lamL (l n) (J n))) ≤ A₂ ∧ ∀ {A A' : ℝ} (V : Finset Site), 0 ≤ A → A ≤ A' → A' ≤ A₂ →
      1 / (1 + SV (l n) (b n) (J n) (a n) A V) - R * (A' - A) ≤ 1 / (1 + SV (l n) (b n) (J n) (a n) A' V) := by
    filter_upwards [bd (-1), hz, s.lim.eventually_le_const a10] with n h1 h2 h3
    have h4 : 2 - (M n + -1 * √(lamL (l n) (J n))) ≤ 3 / z n := by rw [le_div_iff₀' h2.1]; exact h1.2
    exact ⟨R', 3 / z n, R0', h4, fun V A0 h h' => lip V (hl n) (s.crit n) (a0 n) h3 h2.1 h2.2.1 h2.2.2 A0 h h'⟩
  have sm : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + θ * √(lamL (l n) (J n)))) Λ (fun φ => avgL (l n) (J n) (a n) Λ φ ^ 2) - meanL (κ + θ) fun y => y ^ 2| < ε := fun θ ε ε0 => by
    refine unif (N := N) (F := fun n Λ => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + θ * √(lamL (l n) (J n)))) Λ fun φ => avgL (l n) (J n) (a n) Λ φ ^ 2) (fun Λ sub => ?_) ε0
    exact mean θ Λ sub (fun y => y ^ 2) (by fun_prop) sq_growth
  obtain ⟨m, ex, near⟩ := exact_core (b := b) (N := N) hl J0 a0 s.lim le2 lip' sm
  refine ⟨m, ex, fun θ => ?_⟩
  have vp : ∀ n (V : Finset Site), cube (N n) ⊆ V → 0 < volL (a n) V := fun n V hV => by
    have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
    rw [ve]; exact Finset.sum_pos (fun x _ => ms_pos (a0 n) x) ⟨0, hV (by unfold cube; rw [Fintype.mem_piFinset]; intro i; simp)⟩
  have avg : ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) Λ (fun φ => f (avgL (l n) (J n) (a n) Λ φ)) - meanL (κ + θ) f| < ε := fun f cf hf ε ε0 => by
    refine unif (N := N) (F := fun n Λ => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) Λ fun φ => f (avgL (l n) (J n) (a n) Λ φ)) (fun Λ sub => ?_) ε0
    refine law_near hl J0 a0 (Eventually.of_forall fun n => vp n _ (sub n)) (M := fun n => M n + θ * √(lamL (l n) (J n))) (fun θ' => (le2 (θ + θ')).mono fun n h => by linarith) (fun θ' f cf hf => ?_) (fun ε ε0 => (near ε ε0).mono fun n h => by rwa [add_sub_add_right_eq_sub]) cf hf
    have := mean (θ + θ') Λ sub f cf hf
    rw [← add_assoc] at this
    refine this.congr fun n => ?_
    rw [add_mul, ← add_assoc]
  refine ⟨avg, fun t => ?_⟩
  -- the infinite lattice
  have sA : CubeSeq l b J a (fun n => 2 - (m n + θ * r n)) N R := seq _ (by
    filter_upwards [near 1 one_pos, bd (θ + 1), bd (θ - 1), hz] with n h1 h2 h3 h4
    have k := abs_le.1 h1
    have := r0 n
    refine ⟨by linarith [h2.1, k.2], le_trans (mul_le_mul_of_nonneg_left ?_ h4.1.le) h3.2⟩
    linarith [k.1])
  have hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - (2 - (m n + θ * r n)))) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ meanL (κ + θ) (fun y => y ^ 2) + 1 := by
    filter_upwards [avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos] with n h
    rw [sub_sub_cancel]
    linarith [(abs_lt.1 (h _ (Finset.Subset.refl _))).2]
  have e0 : ∀ n (Λ : Finset Site), cosL (l n) (b n) (J n) (a n) (2 - (2 - (m n + θ * r n))) (fun _ => 0) t (fun _ => 0) Λ = gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) Λ fun φ => Real.cos (t * avgL (l n) (J n) (a n) Λ φ) := fun n Λ => by
    unfold cosL psiL
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, sub_sub_cancel]; rfl
  have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (fun Λ : Finset Site => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) Λ fun φ => Real.cos (t * avgL (l n) (J n) (a n) Λ φ)) atTop (𝓝 L) := by
    filter_upwards [lim_core sA B hS (U := 0) le_rfl (f := fun _ => 0) (D := 0) le_rfl (fun _ => by simp) t] with n h
    obtain ⟨L, hL⟩ := h (fun _ => 0) (fun _ => by simp) 0 fun _ _ => rfl
    exact ⟨L, hL.congr fun Λ => e0 n Λ⟩
  refine ⟨fun n => limUnder atTop fun Λ : Finset Site => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) Λ fun φ => Real.cos (t * avgL (l n) (J n) (a n) Λ φ),
    r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
  filter_upwards [r2, avg (fun y => Real.cos (t * y)) (by fun_prop) ⟨1, 0, fun y => by simpa using Real.abs_cos_le_one _⟩ (ε / 2) (half_pos ε0)] with n h1 h2
  have h := ((tendsto_nhds_limUnder h1).sub_const (meanL (κ + θ) fun y => Real.cos (t * y))).abs
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
  filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le

end FlatTriviality
