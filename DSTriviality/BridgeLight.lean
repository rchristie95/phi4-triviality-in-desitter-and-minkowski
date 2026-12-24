module

public import DSTriviality.SphLight
public import DSTriviality.StatementSphereLight
public import DSTriviality.BridgeSmall

/-!
# Light fields on the sphere at vanishing coupling: the statement of `StatementSphereLight.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma cf_W (a : ℝ) (x : Site) : cf a x = W (pt a x) := rfl

lemma ms_cf (a : ℝ) (x : Site) : (a * cf a x) ^ 4 = ms a x := by rw [cf_W]; unfold ms; ring

/-- The law of the average in the language of the reference model. -/
lemma avg_light {B κ V1 V2 l b J : ℝ} (hl : 0 < l) (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) {V : Finset Z4} {e : ℝ} {ρ : V → ℝ} (hJ : 0 < J.toNNReal) (H : Ok B κ V1 V2 l (2 * b) J.toNNReal a V e ρ) (A : ℝ) (f : ℝ → ℝ) :
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => f (avgL l J a V φ)) = (mkRef hl hJ a0 H).evY A f := by
  classical
  have JJ : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
  rw [← (good_phi hl b).same.1, ← gibbsK_ev, GS.ev_avg hl, avg_rs _ _ _ (c := fun x : V => cS J.toNNReal a x.1) fun x => cS_pos hJ a0 x.1]
  have e1 : (fun x : V => 4 * l * cS J.toNNReal a x.1 ^ 4) = fun x : V => lS l J.toNNReal * ms a x.1 := by ext x; exact lS_c hJ a x.1
  have e2 : KK (Dom.res (siteK J a (2 - A)) V) (fun x : V => cS J.toNNReal a x.1) = JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1 := by
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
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
  have e3 : ∀ χ : V → ℝ, avgL l J a V (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) = (mkRef hl hJ a0 H).base.Y χ := fun χ => by
    have l1 : lamL l J = lS l J.toNNReal := by unfold lamL lS; rw [JJ]
    have v1 : volL a V = ∑ x : V, ms a x.1 := by
      unfold volL; simp only [ms_cf]; exact (Finset.sum_coe_sort V fun x => ms a x).symm
    have s1 : ∑ x ∈ V, (a * cf a x) ^ 4 * (√J * Phi4.ext V (fun x => cS J.toNNReal a x.1 * χ x) x / (a * cf a x)) = ∑ x : V, ms a x.1 * χ x := by
      rw [← Finset.sum_coe_sort V]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Phi4.ext_in, ms_cf]
      congr 1
      have := W_pos (pt a x.1)
      have := Real.sqrt_pos.2 J0
      unfold cS; rw [JJ, cf_W]; field_simp
    unfold avgL
    rw [l1, v1, s1]; rfl
  simp only [e3]
  rfl

lemma meanL_eq (κ : ℝ) (f : ℝ → ℝ) : meanL κ f = qav I4 (κ * I4) f := by
  have : quartL κ = QuarticLaw.q I4 (κ * I4) := by
    ext y; unfold quartL QuarticLaw.q; rw [vol_val]; congr 1; ring
  unfold meanL qav; rw [this]

/-- The conclusion for a sequence of reference models. -/
lemma light_ref {B κ : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (R : ℕ → Ref.{0} B κ (I4 / 2) (I4 + 1)) (h1 : Tendsto (fun n => (R n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (R n).e) atTop (𝓝 0)) (h4 : Tendsto (fun n => (R n).lam ^ 2 * Q2 (R n).m (R n).G0) atTop (𝓝 0)) (hV : Tendsto (fun n => (R n).V) atTop (𝓝 I4)) {S : ℝ} (S0 : 0 < S) :
    ∃ (A : ℕ → ℝ) (k : ℝ), meanL k (fun y => y ^ 2) = S ∧ Tendsto A atTop (𝓝 2) ∧ (∀ᶠ n in atTop, (R n).evY (A n) (fun y => y ^ 2) = S) ∧
      ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g → Tendsto (fun n => (R n).evY (A n - θ * √(R n).lam) f) atTop (𝓝 (meanL (k + θ) f)) := by
  have I0 := I4_pos
  have cj : ∀ n, ∀ a, 0 ≤ a → a ≤ 5 / 2 → CJN (fun x => (R n).lam * (R n).m x) (R n).b ((R n).J + Matrix.diagonal fun x => a * (R n).m x) := fun n a a0 _ => by
    refine cjn (fun x => mul_pos (R n).hl ((R n).hm x)) _ (fun x y => ?_) ((R n).sJ.add (Matrix.isSymm_diagonal _))
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    refine add_nonneg ((R n).hJ x y) ?_
    split_ifs
    · exact mul_nonneg a0 ((R n).hm x).le
    · exact le_rfl
  obtain ⟨A, c, ha, hc, -, law, -⟩ := quartic_law B0 k0 (half_pos I0) R h1 h2 h3 h4 hV cj S0
  · have ck : c / I4 * I4 = c := div_mul_cancel₀ _ I0.ne'
    refine ⟨A, c / I4, by rw [meanL_eq, ck]; exact hc, offs B0 (half_pos I0) R h1 h2 h3 S0 ha, ha.mono fun n h => by rw [← Ref.s_evY]; exact h.2.2, fun θ f cf C g hf => ?_⟩
    rw [meanL_eq, add_mul, ck]
    exact law θ f cf C g hf

/-- **Such sequences exist.** -/
theorem light_exist : LightExist := by
  intro a N a0 at0 aN
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + N n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  set l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) / X n ^ 2 with hl
  have l0 : ∀ n, 0 < l n := fun n => by have := X1 n; simp only [hl]; positivity
  have lX : ∀ n, l n / 1 ^ 2 * X n ^ 2 = 1 / ((n : ℝ) + 1) := fun n => by
    have := X1 n
    simp only [hl]; rw [one_pow, div_one]; exact div_mul_cancel₀ _ (by positivity)
  have cr : ∀ n, ∃ b, Critical (phiSpin (l n) b) 1 := fun n => by
    obtain ⟨b, hb, -⟩ := crit_mass (l0 n) one_pos
    exact ⟨b, hb⟩
  choose b hb using cr
  refine ⟨l, b, fun _ => 1, l0, hb, a0, at0, fun n => Finset.Subset.rfl, fun r => ?_, ?_⟩
  · filter_upwards [aN.eventually_ge_atTop r] with n hn x hx
    refine mem_zb.2 (Current.nrm_le.2 fun i => ?_)
    have h := (hx i).trans hn
    rw [abs_mul, abs_of_pos (a0 n)] at h
    have h := le_of_mul_le_mul_left h (a0 n)
    have h2 : ((x i).natAbs : ℝ) ≤ N n := by rwa [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h2
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => (lX n).symm

/-- **The law of the average of a light field on the sphere.** -/
theorem light_mean : LightMean := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ₁, e₀, B0, k0, e00, hok⟩ := ok_ev I
  -- the main part, for a given second moment
  have main : ∀ l b J a N Λ, SeqLight l b J a N Λ → ∀ S : ℝ, 0 < S → ∃ (M2 : ℕ → ℝ) (k : ℝ), meanL k (fun y => y ^ 2) = S ∧ Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = S) ∧
      ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (k + θ) f)) := by
    intro l b J a N Λ s S S0
    have c1 : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
    have c2 : ∀ n, (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).2
    have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
    have J0' : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (J0 n)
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
    -- the errors
    obtain ⟨e, et, ev⟩ := diagE (P := fun n η => 0 ≤ η ∧ ∃ ρ : Λ n → ℝ, Ok B κ₁ (I4 / 2) (I4 + 1) (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) (2 * η) ρ) e00 fun η η0 hη => by
      obtain ⟨K, κ0, a₀, κ00, a₀0, H⟩ := hok η η0 hη
      filter_upwards [grow K, ut.eventually_le_const κ00, s.lim.eventually_le_const a₀0] with n g1 g2 g3
      refine ⟨η0.le, ?_⟩
      have := H (mu := 2 * b n) (N := N n) (s.quartic n) (s.pos n) g3 (by rw [← c1]; exact g2) (s.inside n) g1
      rw [c2]; exact this
    have ev1 : ∀ᶠ n in atTop, a n ≤ 1 ∧ 1 ≤ N n := by
      filter_upwards [s.lim.eventually_le_const one_pos, s.lim.eventually_le_const one_pos, grow 1] with n h1 h2 h3
      refine ⟨h1, ?_⟩
      set v : Z4 := fun _ => 1 with hv
      have nv : nrm v = 1 := le_antisymm (Current.nrm_le.2 fun i => by simp [hv]) (by have := le_nrm v 0; simpa [hv] using this)
      have := mem_zb.1 (s.inside n (h3 v (by rw [nv]; simpa using h1)))
      omega
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (ev.and ev1)
    have E : ∀ m, ∃ ρ : Λ (m + n0) → ℝ, Ok B κ₁ (I4 / 2) (I4 + 1) (l (m + n0)) (2 * b (m + n0)) (J (m + n0)).toNNReal (a (m + n0)) (Λ (m + n0)) (2 * e (m + n0)) ρ := fun m => (hn0 (m + n0) (by omega)).1.2
    choose ρ hρ using E
    set R : ℕ → Ref.{0} B κ₁ (I4 / 2) (I4 + 1) := fun m => mkRef (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (hρ m) with hR
    have sh : Tendsto (fun m : ℕ => m + n0) atTop atTop := tendsto_add_atTop_nat n0
    have JJ : ∀ n, (((J n).toNNReal : ℝ≥0) : ℝ) = J n := fun n => Real.coe_toNNReal _ (J0 n).le
    have Rl : ∀ m, (R m).lam = 4 * (l (m + n0) / J (m + n0) ^ 2) := fun m => by
      change lS _ _ = _; unfold lS; rw [JJ, mul_div_assoc]
    have Rl' : ∀ m, (R m).lam = lamL (l (m + n0)) (J (m + n0)) := fun m => by rw [Rl]; unfold lamL; rw [mul_div_assoc]
    have ut' : Tendsto (fun m => u (m + n0)) atTop (𝓝 0) := ut.comp sh
    have lu : ∀ m, (R m).lam ≤ 4 * u (m + n0) := fun m => by
      rw [Rl]
      have := le_mul_of_one_le_right (q0 (m + n0)).le (one_le_pow₀ (n := 2) (X1 (m + n0)))
      simp only [hu]; linarith
    have h1 : Tendsto (fun n => (R n).lam) atTop (𝓝 0) := squeeze_zero (fun m => (R m).hl.le) lu (by simpa using ut'.const_mul 4)
    have Qb : ∀ m, _ := fun m => Qq_le (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (hn0 (m + n0) (by omega)).2.1 (hρ m) (by rw [c2]; exact I (s.quartic _) _) (hn0 (m + n0) (by omega)).2.2 (s.inside _)
    set D := (I4 + 1) * (2 ^ 25 * C ^ 2) with hD
    have D0 : 0 ≤ D := by positivity
    have h2 : Tendsto (fun n => (R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun m => 4 * D * u (m + n0)) (fun m => mul_nonneg (R m).hl.le (Qb m).1) (fun m => ?_) (by simpa using ut'.const_mul (4 * D))
      refine (mul_le_mul_of_nonneg_left (Qb m).2.1 (R m).hl.le).trans ?_
      rw [Rl]
      have x1 := X1 (m + n0)
      have : X (m + n0) ≤ X (m + n0) ^ 2 := by nlinarith
      calc _ = 4 * D * (l (m + n0) / J (m + n0) ^ 2 * X (m + n0)) := by simp only [hD, hX]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (q0 _).le) (by positivity)
    have h4 : Tendsto (fun n => (R n).lam ^ 2 * Q2 (R n).m (R n).G0) atTop (𝓝 0) := by
      set D' := 16 * ((I4 + 1) * (2 ^ 25 * C ^ 2) ^ 2) with hD'
      refine squeeze_zero (g := fun m => D' * u (m + n0) ^ 2) (fun m => mul_nonneg (sq_nonneg _) (Qb m).2.2.1) (fun m => ?_) (by simpa using (ut'.pow 2).const_mul D')
      refine (mul_le_mul_of_nonneg_left (Qb m).2.2.2 (sq_nonneg _)).trans ?_
      rw [Rl]
      have x1 := X1 (m + n0)
      have : X (m + n0) ^ 2 ≤ X (m + n0) ^ 4 := pow_le_pow_right₀ x1 (by norm_num)
      calc _ = D' * ((l (m + n0) / J (m + n0) ^ 2) ^ 2 * X (m + n0) ^ 2) := by simp only [hD', hX]; ring
        _ ≤ D' * ((l (m + n0) / J (m + n0) ^ 2) ^ 2 * X (m + n0) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) (by positivity)
        _ = _ := by simp only [hu]; ring
    have h3 : Tendsto (fun n => (R n).e) atTop (𝓝 0) := by
      have := (et.comp sh).const_mul 2
      rw [mul_zero] at this; exact this
    have hV : Tendsto (fun n => (R n).V) atTop (𝓝 I4) := by
      have Ve : ∀ m, (R m).V = ∑ x ∈ Λ (m + n0), ms (a (m + n0)) x := fun m => Finset.sum_coe_sort (Λ (m + n0)) fun x => ms (a (m + n0)) x
      simp only [Ve]
      refine Metric.tendsto_nhds.2 fun η η0 => ?_
      obtain ⟨r, a₀, r0, a₀0, -, hv⟩ := vol_ev (half_pos η0)
      filter_upwards [sh.eventually (grow r), sh.eventually (s.lim.eventually_le_const a₀0)] with m g1 g2
      have := hv _ (s.pos (m + n0)) g2 (Λ (m + n0))
      have k1 := this.1; have k2 := this.2 g1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨A, k, hk, At, As, law⟩ := light_ref B0 k0 R h1 h2 h3 h4 hV S0
    have br : ∀ m A f, gibbsK (phiSpin (l (m + n0)) (b (m + n0))) (siteK (J (m + n0)) (a (m + n0)) (2 - A)) (Λ (m + n0)) (fun φ => f (avgL (l (m + n0)) (J (m + n0)) (a (m + n0)) (Λ (m + n0)) φ)) = (R m).evY A f := fun m A f =>
      avg_light (s.quartic _) (J0 _) (s.pos _) (J0' _) (hρ m) A f
    refine ⟨fun n => 2 - A (n - n0), k, hk, ?_, ?_, fun θ f cf ⟨C', c', hf⟩ => ?_⟩
    · refine (tendsto_add_atTop_iff_nat n0).1 ?_
      simp only [Nat.add_sub_cancel]
      simpa using At.const_sub 2
    · obtain ⟨m0, hm0⟩ := eventually_atTop.1 As
      refine eventually_atTop.2 ⟨m0 + n0, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
      dsimp only
      rw [Nat.add_sub_cancel]
      exact (br m (A m) fun y => y ^ 2).trans (hm0 m (by omega))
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
      · rw [← br m, Rl' m]
        congr 2; ring
  refine ⟨fun S S0 => ?_, fun l b J a N Λ s κ => ?_⟩
  · -- every value occurs, because a sequence exists
    have g : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ((n + 1) ^ 2 : ℕ)) atTop atTop := by
      refine (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp]; push_cast; field_simp
    obtain ⟨l, b, J, s⟩ := light_exist (fun n => 1 / ((n : ℝ) + 1)) (fun n => (n + 1) ^ 2) (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat g
    obtain ⟨-, k, hk, -⟩ := main _ _ _ _ _ _ s S S0
    refine ⟨k, hk, fun k' hk' => ?_⟩
    dsimp only at hk'
    rw [← hk, meanL_eq, meanL_eq] at hk'
    exact mul_right_cancel₀ I0.ne' (qav_inj I0 hk')
  · have S0 : 0 < meanL κ fun y => y ^ 2 := by rw [meanL_eq]; exact qav_pos I0 _
    obtain ⟨M2, k, hk, h⟩ := main _ _ _ _ _ _ s _ S0
    rw [meanL_eq, meanL_eq] at hk
    obtain rfl : k = κ := mul_right_cancel₀ I0.ne' (qav_inj I0 hk)
    exact ⟨M2, h⟩

end FlatTriviality
