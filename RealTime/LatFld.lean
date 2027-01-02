import RealTime.LatL2
import RealTime.LatSharp
import RealTime.LatBump
import RealTime.LatSoft

/-!
# Smeared fields on the lattice

`sm q a f = ∑ q a³ f(a x) φ_x`, `q = √(J/ζ(a))`: the field `χ/√ζ` smeared with a test function `f` on `ℝ⁴`.  `LSeq`: what is used about a sequence of states.
`LSeq.small`: coefficients that are small, and zero far away, give fields that are small in `L²`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Current DSTriviality.Flat

lemma fs_apply {X : Type*} {g : X → ℝ} (h : (Function.support g).Finite) (x : X) : fs g x = g x := by
  unfold fs; rw [dite_eq_left h]; rfl

/-- The coefficients of the smeared field. -/
noncomputable def sm (q a : ℝ) (f : Test) : Site →₀ ℝ := fs fun x => q * a ^ 3 * f (Gap.ptr a x)

section sm
variable {q a : ℝ} (ap : 0 < a)
include ap

lemma sm_fin (f : Test) : (Function.support fun x : Site => q * a ^ 3 * f (Gap.ptr a x)).Finite := by
  obtain ⟨R, -, h, -⟩ := Gap.test_sup f
  obtain ⟨V, hV⟩ := Gap.ptr_fin ap R
  refine V.finite_toSet.subset fun x hx => ?_
  by_contra k
  exact hx (by dsimp only; rw [h _ (hV x k), mul_zero])

lemma sm_apply (f : Test) (x : Site) : sm q a f x = q * a ^ 3 * f (Gap.ptr a x) := fs_apply (sm_fin ap f) x

lemma sm_add (f g : Test) : sm q a (f + g) = sm q a f + sm q a g := by
  ext x; simp only [FunLike.coe_add, Pi.add_apply, sm_apply ap, CompactlySupportedContinuousMap.add_apply]; ring

lemma sm_sub (f g : Test) : sm q a (f - g) = sm q a f - sm q a g := by
  ext x; simp only [FunLike.coe_sub, Pi.sub_apply, sm_apply ap, CompactlySupportedContinuousMap.sub_apply]; ring

lemma sm_refl (f : Test) : sm q a (timeRefl f) = mv th (sm q a f) := by
  ext x
  rw [mv_apply, sm_apply ap, sm_apply ap, th_symm]
  congr 1
  change f _ = f _
  congr 1
  ext i
  by_cases h : i = 0
  · subst h; simp [cubeSym, Gap.ptr, th0]
  · simp [cubeSym, Gap.ptr, th_apply, h]

/-- A test function at positive times. -/
lemma sm_fut {f : Test} (hf : PosTime f) (x : Site) (h : sm q a f x ≠ 0) : 0 ≤ x 0 := by
  rw [sm_apply ap] at h
  have := hf _ (right_ne_zero_of_mul h)
  rw [Gap.ptr] at this
  have : (0 : ℝ) < x 0 := (mul_pos_iff_of_pos_left ap).1 this
  exact_mod_cast this.le

lemma pr_sm {J : ℝ} (J0 : 0 ≤ J) (ζ : ℝ) (f : Test) (φ : Site → ℝ) : pr (sm √(J / ζ) a f) φ = Gap.chi J a f φ / √ζ := by
  have e : pr (sm √(J / ζ) a f) φ = ∑' x : Site, sm √(J / ζ) a f x * φ x := by
    rw [pr_eq, tsum_eq_sum]; intro x hx; rw [Finsupp.notMem_support_iff.1 hx, zero_mul]
  rw [e, Gap.chi, mul_div_right_comm, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [sm_apply ap, Real.sqrt_div J0]; change _ = _ * (f (Gap.ptr a x) * _); ring

end sm

/-! ### Covariances -/

lemma cv_sum (S : Site → ℝ) {f g : Site →₀ ℝ} {V : Finset Site} (hf : ∀ x ∉ V, f x = 0) (hg : ∀ x ∉ V, g x = 0) : cv S f g = ∑ x ∈ V, ∑ y ∈ V, f x * g y * S (x - y) := by
  unfold cv
  rw [Finsupp.sum_of_support_subset (s := V) _ (fun x hx => by by_contra k; exact Finsupp.mem_support_iff.1 hx (hf x k)) _ (by simp [Finsupp.sum])]
  refine sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset (s := V) _ (fun x hx => by by_contra k; exact Finsupp.mem_support_iff.1 hx (hg x k)) _ (by simp)]

lemma cv_dom {S : Site → ℝ} (S0 : ∀ x, 0 ≤ S x) {u w : Site →₀ ℝ} {δ : ℝ} (h : ∀ x, |u x| ≤ δ * w x) : cv S u u ≤ δ ^ 2 * cv S w w := by
  classical
  have hu : ∀ x ∉ u.support ∪ w.support, u x = 0 := fun x hx => Finsupp.notMem_support_iff.1 fun k => hx (mem_union_left _ k)
  have hw : ∀ x ∉ u.support ∪ w.support, w x = 0 := fun x hx => Finsupp.notMem_support_iff.1 fun k => hx (mem_union_right _ k)
  rw [cv_sum S hu hu, cv_sum S hw hw, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (S0 _)
  calc u x * u y ≤ |u x| * |u y| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (δ * w x) * (δ * w y) := mul_le_mul (h x) (h y) (abs_nonneg _) ((abs_nonneg _).trans (h x))
    _ = _ := by ring

/-! ### A sequence of states -/

/-- The normalisation of the field. -/
noncomputable def qn (J : ℝ) (ζ : ℝ → ℝ) (a : ℝ) : ℝ := √(J / ζ a)

/-- What is used about the states. -/
structure LSeq (S : Site → ℝ) (J : ℝ) (ζ : ℝ → ℝ) (a : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  c : Crit S J ζ a
  l2 : ∀ n, HasL2 (μ n)
  two : ∀ n x y, ∫ φ, φ x * φ y ∂(μ n : Measure (Site → ℝ)) = S (x - y)
  sym : ∀ n, Sym (μ n)
  law : ∀ f : Test, Tendsto (fun n => chr (μ n) (sm (qn J ζ (a n)) (a n) f)) atTop (𝓝 (Real.exp (-(Gap.massless f f) / 2)))
  dist : ∀ f g : Test, Tendsto (fun n => cv S (sm (qn J ζ (a n)) (a n) f) (sm (qn J ζ (a n)) (a n) g)) atTop (𝓝 (Gap.massless f g))

/-- **Critical models.** -/
theorem lseq {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Gap.Slow ρ (Jc ρ') a) (tm : Tame ρ (Jc ρ') a)
    {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ (Jc ρ') (μ n)) : LSeq (GJ ρ' (Jc ρ')) (Jc ρ') (Gap.zeta ρ (Jc ρ')) a μ := by
  have Jp := M.Jpos
  have c := crit_mod M ap a0 cr tm
  have tp := ((Gap.transform_of M).2 _ ((M.crit _).2 rfl)).1 _ Jp.le
  rw [M.tpc] at tp
  obtain ⟨-, -, ds, lw⟩ := Gap.critA_of M _ ((M.crit _).2 rfl) a ap a0 cr
  refine ⟨c, fun n => state_L2 G Jp.le (hμ n), fun n => state_two G Jp.le (hμ n) tp, fun n => sym_state G Jp.le (hμ n), fun f => ?_, fun f g => ?_⟩
  · refine (lw μ hμ f).congr fun n => ?_
    unfold chr
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [qn, pr_sm (ap n) Jp.le, mul_comm]
  · refine (ds f g).congr' ?_
    filter_upwards [c.za] with n zn
    have an := ap n
    obtain ⟨R1, -, h1, -⟩ := Gap.test_sup f
    obtain ⟨R2, -, h2, -⟩ := Gap.test_sup g
    obtain ⟨V, hV⟩ := Gap.ptr_fin an (max R1 R2)
    have f0 : ∀ x ∉ V, f (Gap.ptr (a n) x) = 0 := fun x hx => h1 _ ((le_max_left _ _).trans (hV x hx))
    have g0 : ∀ x ∉ V, g (Gap.ptr (a n) x) = 0 := fun x hx => h2 _ ((le_max_right _ _).trans (hV x hx))
    have s0 : ∀ u : Test, (∀ x ∉ V, u (Gap.ptr (a n) x) = 0) → ∀ x ∉ V, sm (qn (Jc ρ') (Gap.zeta ρ (Jc ρ')) (a n)) (a n) u x = 0 := fun u hu x hx => by rw [sm_apply an, hu x hx, mul_zero]
    have q2 : qn (Jc ρ') (Gap.zeta ρ (Jc ρ')) (a n) ^ 2 = Jc ρ' / Gap.zeta ρ (Jc ρ') (a n) := Real.sq_sqrt (by positivity)
    have i1 : ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * g (fun i => a n * y i) * ((Jc ρ' : ℝ) * Gap.twoPt ρ (Jc ρ') (x - y) / a n ^ 2) =
        ∑ x ∈ V, ∑ y ∈ V, f (Gap.ptr (a n) x) * g (Gap.ptr (a n) y) * ((Jc ρ' : ℝ) * GJ ρ' (Jc ρ') (x - y) / a n ^ 2) := by
      rw [M.tpc]
      exact Gap.nur_sum (S := fun x => (Jc ρ' : ℝ) * GJ ρ' (Jc ρ') x / a n ^ 2) f0 g0
    rw [i1, cv_sum _ (s0 f f0) (s0 g g0), mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sm_apply an, sm_apply an]
    have e : ∀ q r s t u : ℝ, q * r * s * (q * r * t) * u = q ^ 2 * (r ^ 2 * (s * t * u)) := fun _ _ _ _ _ => by ring
    rw [e, q2]
    field_simp

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : LSeq S J ζ a μ)
include L

/-- **Small fields.** -/
theorem LSeq.small (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ (δ : ℝ), 0 ≤ δ → ∀ u : Site →₀ ℝ, (∀ x, |u x| ≤ δ * (qn J ζ (a n) * a n ^ 3)) → (∀ x, R < ‖Gap.ptr (a n) x‖ → u x = 0) → ‖fld (L.l2 n) u‖ ≤ C * δ := by
  have m0 : 0 ≤ Gap.massless (Gap.cub R) (Gap.cub R) := integral_nonneg fun z => by
    have := Gap.cub_nonneg R z.1; have := Gap.cub_nonneg R z.2; dsimp only; positivity
  refine ⟨√(Gap.massless (Gap.cub R) (Gap.cub R) + 1), by positivity, ?_⟩
  filter_upwards [(L.dist (Gap.cub R) (Gap.cub R)).eventually_le_const (lt_add_one _)] with n hn δ d0 u h1 h2
  have ap := L.c.ap n
  have q0 : 0 ≤ qn J ζ (a n) := Real.sqrt_nonneg _
  have k : cv S u u ≤ δ ^ 2 * cv S (sm (qn J ζ (a n)) (a n) (Gap.cub R)) (sm (qn J ζ (a n)) (a n) (Gap.cub R)) := cv_dom L.c.S0 fun x => by
    rw [sm_apply ap]
    by_cases h : ‖Gap.ptr (a n) x‖ ≤ R
    · rw [Gap.cub_one h, mul_one]; exact h1 x
    · rw [h2 x (not_le.1 h), abs_zero]; have := Gap.cub_nonneg R (Gap.ptr (a n) x); positivity
  rw [← fld_cv (L.l2 n) (L.two n), real_inner_self_eq_norm_sq] at k
  refine le_of_sq_le_sq (k.trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  gcongr

lemma LSeq.qpos : ∀ᶠ n in atTop, 0 < qn J ζ (a n) := L.c.za.mono fun _ hn => Real.sqrt_pos.2 (div_pos L.c.Jp hn)

end seq

/-! ### The vectors of test functions -/

/-- Test functions at positive times. -/
abbrev PT := {f : Test // PosTime f}

/-- The smeared field as a function at positive times. -/
noncomputable def smF {a : ℝ} (ap : 0 < a) (q : ℝ) (f : PT) : Fut := ⟨sm q a f.1, sm_fut ap f.2⟩

lemma tau_iter (f : Fut) (k : ℕ) (x : Site) : (tau^[k] f).1 x = f.1 (x - Pi.single 0 (k : ℤ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change mv (tr e0) _ x = _
    rw [mv_apply, tr_symm, ih, sub_sub]
    congr 2
    ext i; by_cases h : i = 0
    · subst h; simp [e0]; ring
    · simp [e0, h]

section lat
variable {μ : ProbabilityMeasure (Site → ℝ)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Fut → H} {T : H →L[ℂ] H} {W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H} {E : ℂ → H →L[ℂ] H}
  (Q : Theory μ v T W E)
include Q

lemma Theory.iter (k : ℕ) (f : Fut) : (T ^ k) (v f) = v (tau^[k] f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) (v f)) = _
    rw [ih, Function.iterate_succ_apply', Q.T_v _ (tau (tau^[k] f)) rfl]

end lat

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : LSeq S J ζ a μ)
  {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] {v : ∀ n, Fut → H n} {T : ∀ n, H n →L[ℂ] H n} {W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n} {E : ∀ n, ℂ → H n →L[ℂ] H n}
  (Q : ∀ n, Theory (μ n) (v n) (T n) (W n) (E n))

/-- The vectors of the smeared fields in the lattice Hilbert spaces. -/
noncomputable def VV (ap : ∀ n, 0 < a n) (J : ℝ) (ζ : ℝ → ℝ) (v : ∀ n, Fut → H n) (n : ℕ) (f : PT) : H n := v n (smF (ap n) (qn J ζ (a n)) f)

include L Q in
theorem gram_lim (f g : PT) : Tendsto (fun n => inner ℂ (VV L.c.ap J ζ v n f) (VV L.c.ap J ζ v n g)) atTop (𝓝 (Real.exp (-(Gap.massless (g.1 - timeRefl f.1) (g.1 - timeRefl f.1)) / 2))) := by
  refine (L.law (g.1 - timeRefl f.1)).congr fun n => ?_
  rw [VV, VV, (Q n).ip, sm_sub (L.c.ap n), sm_refl (L.c.ap n)]; rfl

/-- The shift of a test function in time. -/
def shT (t : ℝ) (t0 : 0 ≤ t) (f : PT) : PT := ⟨shift (timeVec t) f.1, fun y hy => by
  have h : 0 < (y - timeVec t) 0 := f.2 _ hy
  rw [Pi.sub_apply, timeVec, Pi.single_eq_same] at h
  linarith⟩

include L Q in
/-- Test functions that are moved on the lattice. -/
theorem move_lim {w : ℕ → Fin 4 → ℝ} {w₀ : Fin 4 → ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (f g : PT) (hg : ∀ y, g.1 y = f.1 (y - w₀)) (F : ℕ → Fut)
    (hF : ∀ n x, (F n).1 x = qn J ζ (a n) * a n ^ 3 * f.1 (Gap.ptr (a n) x - w n)) : Tendsto (fun n => ‖v n (F n) - VV L.c.ap J ζ v n g‖) atTop (𝓝 0) := by
  obtain ⟨R, R0, h0, -⟩ := Gap.test_sup f.1
  obtain ⟨C, C0, sml⟩ := L.small (R + ‖w₀‖ + 1)
  have uc : UniformContinuous f.1 := f.1.hasCompactSupport.uniformContinuous_of_continuous f.1.continuous
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 uc (ε / (2 * C)) (by positivity)
  filter_upwards [sml, (Metric.tendsto_nhds.1 hw) (min η 1) (by positivity)] with n h1 h2
  have ap := L.c.ap n
  rw [lt_min_iff, dist_eq_norm] at h2
  have q0 : 0 ≤ qn J ζ (a n) := Real.sqrt_nonneg _
  rw [dist_zero_right, norm_norm, VV]
  refine ((Q n).near (L.l2 n) (L.sym n) _ _).trans_lt ?_
  have cf : ∀ x, ((F n).1 - (smF ap (qn J ζ (a n)) g).1) x = qn J ζ (a n) * a n ^ 3 * (f.1 (Gap.ptr (a n) x - w n) - f.1 (Gap.ptr (a n) x - w₀)) := fun x => by
    rw [FunLike.coe_sub, Pi.sub_apply, hF]
    change _ - sm _ _ _ _ = _
    rw [sm_apply ap, hg, mul_sub]
  refine (h1 (ε / (2 * C)) (by positivity) _ (fun x => ?_) fun x hx => ?_).trans_lt ?_
  · rw [cf, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (hη ?_).le
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    exact h2.1
  · have b : ∀ u : Fin 4 → ℝ, ‖u - w₀‖ < 1 → R ≤ ‖Gap.ptr (a n) x - u‖ := fun u hu => by
      have h3 := norm_sub_norm_le (Gap.ptr (a n) x) u
      have h4 := norm_sub_norm_le u w₀
      linarith
    rw [cf, h0 _ (b _ h2.2), h0 _ (b w₀ (by simp)), sub_self, mul_zero]
  · field_simp; linarith

include L Q in
/-- **The transfer matrix moves the fields in time.** -/
theorem shift_lim {t : ℝ} (t0 : 0 ≤ t) {k : ℕ → ℕ} (ka : Tendsto (fun n => a n * k n) atTop (𝓝 t)) (f : PT) :
    Tendsto (fun n => ‖(T n ^ k n) (VV L.c.ap J ζ v n f) - VV L.c.ap J ζ v n (shT t t0 f)‖) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => timeVec (a n * k n)) atTop (𝓝 (timeVec t)) := by
    have c : Continuous timeVec := by exact continuous_single (A := fun _ : Fin 4 => ℝ) 0
    exact (c.tendsto t).comp ka
  refine (move_lim L Q hw f (shT t t0 f) (fun y => rfl) (fun n => tau^[k n] (smF (L.c.ap n) (qn J ζ (a n)) f)) fun n x => ?_).congr fun n => by rw [VV, VV, (Q n).iter]
  have pt : Gap.ptr (a n) (x - Pi.single 0 (k n : ℤ)) = Gap.ptr (a n) x - timeVec (a n * k n) := by
    ext i; by_cases h : i = 0
    · subst h; simp [Gap.ptr, timeVec]; ring
    · simp [Gap.ptr, timeVec, h]
  rw [tau_iter]
  change sm _ _ _ _ = _
  rw [sm_apply (L.c.ap n), pt]

end seq

end RealTime.Lat
