module

public import DSTriviality.RefZ
public import DSTriviality.StatementSphereLog

/-!
# Light fields on the sphere, with one logarithm: the statement of `StatementSphereLog.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont)
open GS (nphi nphi_law)

set_option maxHeartbeats 2000000

namespace FlatTriviality

/-- A diagonal sequence of integers. -/
lemma diagN {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P n k) : ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P n (k n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [h j, eventually_ge_atTop j] with n h1 h2
    exact Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with n h1
    exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) h1

theorem log_exist : LogExist := by
  intro a q a0 at0 q0 hq
  have cr : ∀ n, ∃ b, Critical (phiSpin (q n) b) 1 := fun n => by
    obtain ⟨b, hb, -⟩ := crit_mass (q0 n) one_pos
    exact ⟨b, hb⟩
  choose b hb using cr
  refine ⟨q, b, fun _ => 1, ⟨q0, hb, a0, at0, hq.congr fun n => by rw [one_pow, div_one]⟩, fun n => by rw [one_pow, div_one]⟩

/-- **The law of the average in regions of the size `N`**, if `λ log N → 0`.  `z` is the constant of the propagator; the offsets `2 - M²` are between zero and `3/z`. -/
theorem log_core {l b J a : ℕ → ℝ} (s : SeqLog l b J a) {N : ℕ → ℕ} {Λ : ℕ → Finset Site} (N1 : ∀ n, 1 ≤ N n) (LN : ∀ n, Λ n ⊆ zb (N n)) (grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n)
    (qN : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 2 * N n))) atTop (𝓝 0)) :
    ∃ (D S : ℝ) (z : ℕ → ℝ), 1 ≤ D ∧ 0 ≤ S ∧ (∀ᶠ n in atTop, 0 < z n ∧ z n ≤ D ∧ ∀ (V : Finset Z4) (x : Z4), ∑ y ∈ V, ms (a n) y * √(Gs (l n) (2 * b n) (J n).toNNReal (a n) V x y / z n) ^ 3 ≤ S) ∧
      ∀ κ : ℝ, ∃ M2 : ℕ → ℝ,
        (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = meanL κ fun y => y ^ 2) ∧
        (∀ θ : ℝ, ∀ᶠ n in atTop, 0 ≤ 2 - (M2 n + θ * √(lamL (l n) (J n))) ∧ z n * (2 - (M2 n + θ * √(lamL (l n) (J n)))) ≤ 3) ∧
        ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
          Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f)) := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ₁, e₀, D, S, B0, k0, e00, D1, S0', hok⟩ := ok_evZ I
  have ηk : ∀ k : ℕ, 0 < e₀ / ((k : ℝ) + 1) ∧ e₀ / ((k : ℝ) + 1) ≤ e₀ := fun k => ⟨by positivity, div_le_self e00.le (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  choose K κ0 a₀ κ00 a₀0 hT using fun k : ℕ => hok _ (ηk k).1 (ηk k).2
  have c1 : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
  have c2 : ∀ n, (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).2
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have J0' : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (J0 n)
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  -- the errors
  obtain ⟨k, kt, ev⟩ := diagN (P := fun n k => ∃ (ζ : ℝ) (ρ : Λ n → ℝ), ζ ≤ D ∧ (∀ (V : Finset Z4) (x : Z4), ∑ y ∈ V, ms (a n) y * √(Gs (l n) (2 * b n) (J n).toNNReal (a n) V x y / ζ) ^ 3 ≤ S) ∧
      OkZ B κ₁ (I4 / 2) (I4 + 1) (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) (2 * (e₀ / ((k : ℝ) + 1))) ζ ρ) fun k => by
    filter_upwards [grow (K k), s.small.eventually_le_const (κ00 k), s.lim.eventually_le_const (a₀0 k)] with n g1 h1 h2
    obtain ⟨ζ, -, h3, h4, h5⟩ := hT k (mu := 2 * b n) (s.quartic n) (s.pos n) h2 (by rw [← c1]; exact h1)
    obtain ⟨ρ, h6⟩ := h5 (Λ n) g1
    rw [c2]; exact ⟨ζ, ρ, h3, h4, h6⟩
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (ev.and (s.lim.eventually_le_const one_pos))
  have E : ∀ m, _ := fun m => (hn0 (m + n0) (by omega)).1
  choose ζ ρ ζD pw hρ using E
  set R : ℕ → Ref.{0} B κ₁ (I4 / 2) (I4 + 1) := fun m => mkZ (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (hρ m) with hR
  have sh : Tendsto (fun m : ℕ => m + n0) atTop atTop := tendsto_add_atTop_nat n0
  have JJ : ∀ n, (((J n).toNNReal : ℝ≥0) : ℝ) = J n := fun n => Real.coe_toNNReal _ (J0 n).le
  have ζ0 : ∀ m, 0 < ζ m := fun m => (hρ m).z0
  have lSe : ∀ n, lS (l n) (J n).toNNReal = 4 * (l n / J n ^ 2) := fun n => by unfold lS; rw [JJ, mul_div_assoc]
  have Rl : ∀ m, (R m).lam = 4 * (l (m + n0) / J (m + n0) ^ 2) * ζ m ^ 2 := fun m => by
    change lS _ _ * _ = _; rw [lSe]
  have Rl' : ∀ m, √(R m).lam = ζ m * √(lamL (l (m + n0)) (J (m + n0))) := fun m => by
    have p := q0 (m + n0)
    rw [Rl, Real.sqrt_mul (by positivity), Real.sqrt_sq (ζ0 m).le, mul_comm]
    unfold lamL; rw [mul_div_assoc]
  -- the products with the logarithm
  set g : ℕ → ℝ := fun m => l (m + n0) / J (m + n0) ^ 2 * X (m + n0) with hg
  have g0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (q0 _).le (by linarith [X1 (m + n0)])
  have gt : Tendsto g atTop (𝓝 0) := qN.comp sh
  have qg : ∀ m, l (m + n0) / J (m + n0) ^ 2 ≤ g m := fun m => le_mul_of_one_le_right (q0 _).le (X1 _)
  have h1 : Tendsto (fun n => (R n).lam) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m => 4 * D ^ 2 * g m) (fun m => (R m).hl.le) (fun m => ?_) (by simpa using gt.const_mul (4 * D ^ 2))
    rw [Rl]
    have p := q0 (m + n0)
    calc _ ≤ 4 * g m * D ^ 2 := by have := qg m; have := ζD m; have := (ζ0 m).le; have := g0 m; gcongr
      _ = _ := by ring
  have Qb : ∀ m, _ := fun m => Qq_leZ (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (hn0 (m + n0) (by omega)).2 (hρ m) (by rw [c2]; exact I (s.quartic _) _) (N1 (m + n0)) (LN _)
  set D' := (I4 + 1) * (2 ^ 25 * C ^ 2) with hD
  have h2 : Tendsto (fun n => (R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m => 4 * D' * g m) (fun m => mul_nonneg (R m).hl.le (Qb m).1) (fun m => ?_) (by simpa using gt.const_mul (4 * D'))
    refine (Qb m).2.1.trans (le_of_eq ?_)
    rw [lSe]; simp only [hD, hg, hX]; ring
  have h4 : Tendsto (fun n => (R n).lam ^ 2 * Q2 (R n).m (R n).G0) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m => 16 * ((I4 + 1) * (2 ^ 25 * C ^ 2) ^ 2) * g m ^ 2) (fun m => mul_nonneg (sq_nonneg _) (Qb m).2.2.1) (fun m => ?_) (by simpa using (gt.pow 2).const_mul (16 * ((I4 + 1) * (2 ^ 25 * C ^ 2) ^ 2)))
    refine (Qb m).2.2.2.trans (le_of_eq ?_)
    rw [lSe]; simp only [hg, hX]; ring
  have h3 : Tendsto (fun n => (R n).e) atTop (𝓝 0) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (kt.comp sh)).const_mul (2 * e₀))
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    change 2 * e₀ * (1 / ((k (m + n0) : ℝ) + 1)) = 2 * (e₀ / ((k (m + n0) : ℝ) + 1)); ring
  have hV : Tendsto (fun n => (R n).V) atTop (𝓝 I4) := by
    have Ve : ∀ m, (R m).V = ∑ x ∈ Λ (m + n0), ms (a (m + n0)) x := fun m => Finset.sum_coe_sort (Λ (m + n0)) fun x => ms (a (m + n0)) x
    simp only [Ve]
    refine Metric.tendsto_nhds.2 fun η η0 => ?_
    obtain ⟨r, a₀, r0, a₀0, -, hv⟩ := vol_ev (half_pos η0)
    filter_upwards [sh.eventually (grow r), sh.eventually (s.lim.eventually_le_const a₀0)] with m g1 g2
    have := hv _ (s.pos (m + n0)) g2 (Λ (m + n0))
    have k1 := this.1; have k2 := this.2 g1
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- the masses
  refine ⟨D, S, fun n => ζ (n - n0), D1, S0', ?_, fun κ => ?_⟩
  · refine eventually_atTop.2 ⟨n0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
    dsimp only
    rw [Nat.add_sub_cancel]
    exact ⟨ζ0 m, ζD m, pw m⟩
  have S0 : 0 < meanL κ fun y => y ^ 2 := by rw [meanL_eq]; exact qav_pos I0 _
  obtain ⟨A, k', hk, At, As, law⟩ := light_ref B0 k0 R h1 h2 h3 h4 hV S0
  rw [meanL_eq, meanL_eq] at hk
  obtain rfl : k' = κ := mul_right_cancel₀ I0.ne' (qav_inj I0 hk)
  have br : ∀ m A f, gibbsK (phiSpin (l (m + n0)) (b (m + n0))) (siteK (J (m + n0)) (a (m + n0)) (2 - A)) (Λ (m + n0)) (fun φ => f (avgL (l (m + n0)) (J (m + n0)) (a (m + n0)) (Λ (m + n0)) φ)) = (R m).evY (ζ m * A) f := fun m A f =>
    avg_lightZ (s.quartic _) (J0 _) (s.pos _) (J0' _) (hρ m) A f
  refine ⟨fun n => 2 - A (n - n0) / ζ (n - n0), ?_, fun θ => ?_, fun θ f cf ⟨C', c', hf⟩ => ?_⟩
  · obtain ⟨m0, hm0⟩ := eventually_atTop.1 As
    refine eventually_atTop.2 ⟨m0 + n0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
    dsimp only
    rw [Nat.add_sub_cancel]
    refine (br m (A m / ζ m) fun y => y ^ 2).trans ?_
    rw [mul_div_cancel₀ _ (ζ0 m).ne']
    exact hm0 m (by omega)
  · have rl : Tendsto (fun m => √(R m).lam) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp h1; rw [Real.sqrt_zero] at h; exact h
    have t : Tendsto (fun m => A m - θ * √(R m).lam) atTop (𝓝 2) := by simpa using At.sub (rl.const_mul θ)
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 ((t.eventually_const_le (by norm_num : (0:ℝ) < 2)).and (t.eventually_le_const (by norm_num : (2:ℝ) < 3)))
    refine eventually_atTop.2 ⟨m0 + n0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
    dsimp only
    rw [Nat.add_sub_cancel]
    obtain ⟨k1, k2⟩ := hm0 m (by omega)
    have z := ζ0 m
    have e : ζ m * (2 - (2 - A m / ζ m + θ * √(lamL (l (m + n0)) (J (m + n0))))) = A m - θ * √(R m).lam := by rw [Rl']; field_simp; ring
    refine ⟨?_, by rw [e]; exact k2⟩
    by_contra hc
    have := mul_neg_of_pos_of_neg z (not_le.1 hc)
    linarith
  · refine (tendsto_add_atTop_iff_nat n0).1 ?_
    simp only [Nat.add_sub_cancel]
    have C0 : 0 ≤ C' := by have := (abs_nonneg _).trans (hf 0); simpa using this
    refine (law θ f cf C' |c'| ⟨C0, abs_nonneg _, fun y => (hf y).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩).congr fun m => ?_
    · have k1 : c' * |y| ≤ |c'| * |y| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at k1 ⊢
        exact (Real.exp_le_exp.2 k1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [h] at k1 ⊢
        exact (Real.exp_le_exp.2 (k1.trans (le_of_eq (by ring)))).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · have z := (ζ0 m).ne'
      have e : A m - θ * √(R m).lam = ζ m * (A m / ζ m - θ * √(lamL (l (m + n0)) (J (m + n0)))) := by rw [Rl']; field_simp
      rw [e, ← br m]
      congr 2; ring

/-- **The law of the average of a light field on the sphere, with one logarithm.** -/
theorem light_log : LightLog := by
  intro l b J a s
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  set u : ℕ → ℝ := fun n => l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n)) with hu
  have ut : Tendsto u atTop (𝓝 0) := s.small
  have Lt : ∀ t : ℕ, 0 ≤ Real.log (5 + 2 * (t : ℝ)) := fun t => Real.log_nonneg (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith)
  -- the radii
  obtain ⟨T, Tt, hTn⟩ := diagN (P := fun n t => u n * (1 + Real.log (5 + 2 * (t : ℝ))) ≤ 1 / ((t : ℝ) + 1)) fun t => by
    have : Tendsto (fun n => u n * (1 + Real.log (5 + 2 * (t : ℝ)))) atTop (𝓝 0) := by simpa using ut.mul_const (1 + Real.log (5 + 2 * (t : ℝ)))
    exact this.eventually_le_const (by positivity)
  refine ⟨fun n => T n, tendsto_natCast_atTop_atTop.comp Tt, fun Λ inside grow' κ => ?_⟩
  have ab : ∀ n, ∀ x : Z4, ∀ i, |a n * (x i : ℝ)| ≤ a n * nrm x := fun n x i => by
    rw [abs_mul, abs_of_pos (s.pos n)]
    have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    exact mul_le_mul_of_nonneg_left h (s.pos n).le
  have grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n := fun r => (grow' r).mono fun n h x hx => h x fun i => (ab n x i).trans hx
  have ins : ∀ n, ∀ x ∈ Λ n, a n * nrm x ≤ T n := fun n x hx => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i).natAbs
    change nrm x = _ at hi
    have h := inside n x hx i
    rw [abs_mul, abs_of_pos (s.pos n)] at h
    rw [hi, Nat.cast_natAbs, Int.cast_abs]; exact h
  set N : ℕ → ℕ := fun n => ⌈(T n : ℝ) / a n⌉₊ + 1 with hN
  have LN : ∀ n, Λ n ⊆ zb (N n) := fun n x hx => mem_zb.2 (by
    have h : (nrm x : ℝ) ≤ T n / a n := by rw [le_div_iff₀ (s.pos n)]; have := ins n x hx; linarith
    have : (nrm x : ℝ) ≤ ⌈(T n : ℝ) / a n⌉₊ := h.trans (Nat.le_ceil _)
    have : nrm x ≤ ⌈(T n : ℝ) / a n⌉₊ := by exact_mod_cast this
    simp only [hN]; omega)
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have XL : ∀ n, X n ≤ (1 + Real.log (1 + 1 / a n)) * (1 + Real.log (5 + 2 * (T n : ℝ))) := fun n => by
    have ap := s.pos n
    have T0 : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    have i0 : 0 < 1 / a n := by positivity
    have N1 : (N n : ℝ) ≤ T n * (1 / a n) + 2 := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (T n : ℝ) / a n)).le
      simp only [hN]; push_cast; rw [mul_one_div]; linarith
    have L1 : Real.log (1 + 2 * N n) ≤ Real.log (1 + 1 / a n) + Real.log (5 + 2 * (T n : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [mul_nonneg i0.le T0]
    have L2 : 0 ≤ Real.log (1 + 1 / a n) := Real.log_nonneg (by linarith)
    have := Lt (T n)
    simp only [hX]; nlinarith
  have qN : Tendsto (fun n => l n / J n ^ 2 * X n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (q0 n).le (by linarith [X1 n])) (hTn.mono fun n h => le_trans ?_ h) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp Tt)
    calc _ ≤ l n / J n ^ 2 * ((1 + Real.log (1 + 1 / a n)) * (1 + Real.log (5 + 2 * (T n : ℝ)))) := mul_le_mul_of_nonneg_left (XL n) (q0 n).le
      _ = _ := by simp only [hu]; ring
  obtain ⟨_, _, _, _, _, _, h⟩ := log_core s (N := N) (fun n => Nat.le_add_left 1 _) LN grow qN
  obtain ⟨M2, h1, -, h3⟩ := h κ
  exact ⟨M2, h1, h3⟩

end FlatTriviality
