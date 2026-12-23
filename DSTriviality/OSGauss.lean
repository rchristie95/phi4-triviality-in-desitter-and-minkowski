module

public import DSTriviality.OSKernel
public import DSTriviality.StatementMink

/-!
# From a reflection-positive Gaussian field to real time

`real_time`: every covariance `C` with `FlatTriviality.EuclidCov C` has a quantum theory in real time, `FlatTriviality.RealTime C`.
The Hilbert space `H` belongs to the kernel `⟨exp(i φ(g) - i φ(θf))⟩ = exp(-(C f f + C g g)/2 + C (θf) g)`, the one-particle space `K` to `C (θf) g`.
The kernel of `H` is positive by the Schur product theorem.
-/

@[expose] public section

open Filter Topology Complex
open scoped ComplexOrder CompactlySupported Matrix

namespace DSTriviality.OS

open FlatTriviality

/-! ### Exponentials of positive kernels -/

lemma psd_lim {X ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Matrix X X ℂ} {B : Matrix X X ℂ} (h : ∀ i, (A i).PosSemidef) (L : ∀ x y, Tendsto (fun i => A i x y) l (𝓝 (B x y))) : B.PosSemidef := by
  refine ⟨?_, fun c => ?_⟩
  · ext x y
    refine tendsto_nhds_unique ((continuous_star.tendsto _).comp (L y x)) ((L x y).congr fun i => ?_)
    exact ((h i).1.apply x y).symm
  · refine ge_of_tendsto' (x := l) (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ((L x y).const_mul _).mul_const _) fun i => (h i).2 c

lemma psd_one {X : Type*} : (Matrix.of fun _ _ : X => (1 : ℂ)).PosSemidef := by
  refine ⟨by ext; simp, fun c => ?_⟩
  have : (c.sum fun x a => c.sum fun y b => star a * (Matrix.of fun _ _ : X => (1 : ℂ)) x y * b) = star (c.sum fun _ a => a) * c.sum fun _ a => a := by
    simp only [Finsupp.sum, Matrix.of_apply, mul_one, star_sum, Finset.sum_mul_sum]
  rw [this]; exact star_mul_self_nonneg _

lemma psd_pow {X : Type*} {A : Matrix X X ℂ} (h : A.PosSemidef) (n : ℕ) : (Matrix.of fun x y => A x y ^ n).PosSemidef := by
  induction n with
  | zero => simpa using psd_one
  | succ n ih => exact (by ext; simp [pow_succ] : Matrix.of (fun x y => A x y ^ (n + 1)) = (Matrix.of fun x y => A x y ^ n) ⊙ A) ▸ ih.hadamard h

/-- The entrywise exponential of a positive semidefinite kernel is positive semidefinite. -/
lemma psd_exp {X : Type*} {A : Matrix X X ℂ} (h : A.PosSemidef) : (Matrix.of fun x y => exp (A x y)).PosSemidef := by
  refine psd_lim (l := atTop) (A := fun n : ℕ => ∑ k ∈ Finset.range n, ((1 / (k.factorial : ℝ) : ℝ) : ℂ) • Matrix.of fun x y => A x y ^ k) (fun n => ?_) fun x y => ?_
  · refine Matrix.posSemidef_sum _ fun k _ => (psd_pow h k).smul ?_
    exact Complex.zero_le_real.2 (by positivity)
  · have := (NormedSpace.expSeries_div_hasSum_exp (A x y)).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at this
    refine this.congr fun n => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; push_cast; ring

/-- Rescaling of the vectors. -/
lemma psd_diag {X : Type*} {A : Matrix X X ℂ} (h : A.PosSemidef) (d : X → ℝ) : (Matrix.of fun x y => (d x : ℂ) * d y * A x y).PosSemidef := by
  have k : (Matrix.of fun x y : X => (d x : ℂ) * d y).PosSemidef := by
    refine ⟨by ext; simp [mul_comm], fun c => ?_⟩
    have : (c.sum fun x a => c.sum fun y b => star a * (Matrix.of fun x y : X => (d x : ℂ) * d y) x y * b) = star (c.sum fun x a => d x * a) * c.sum fun x a => d x * a := by
      simp only [Finsupp.sum, Matrix.of_apply, star_sum, Finset.sum_mul_sum, star_mul']
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [RCLike.star_def, conj_ofReal]; ring
    rw [this]; exact star_mul_self_nonneg _
  exact k.hadamard h

/-! ### Test functions -/

@[simp] lemma comp_apply (f : Test) (e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ)) (y) : f.comp e y = f (e y) := rfl
@[simp] lemma shift_apply (a : Fin 4 → ℝ) (f : Test) (y) : shift a f y = f (y - a) := rfl

lemma refl_apply (f : Test) (y : Fin 4 → ℝ) : timeRefl f y = f (Function.update y 0 (-y 0)) := by
  change f _ = _
  congr 1; ext i
  change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤ) : ℝ) * y i = _
  by_cases h : i = 0
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma refl_refl (f : Test) : timeRefl (timeRefl f) = f := by
  ext y; rw [refl_apply, refl_apply]; simp

lemma refl_add (f g : Test) : timeRefl (f + g) = timeRefl f + timeRefl g := rfl
lemma refl_smul (c : ℝ) (f : Test) : timeRefl (c • f) = c • timeRefl f := rfl
lemma shift_shift (a b : Fin 4 → ℝ) (f : Test) : shift a (shift b f) = shift (a + b) f := by
  ext y; simp only [shift_apply]; congr 1; abel
lemma shift_zero (f : Test) : shift 0 f = f := by ext y; simp

lemma refl_shift_time (t : ℝ) (f : Test) : timeRefl (shift (timeVec t) f) = shift (timeVec (-t)) (timeRefl f) := by
  ext y
  simp only [refl_apply, shift_apply]
  congr 1; ext i
  by_cases h : i = 0
  · subst h; simp [timeVec]; ring
  · simp [timeVec, Function.update_of_ne h, Pi.single_eq_of_ne h]

lemma refl_shift_space {a : Fin 4 → ℝ} (ha : a 0 = 0) (f : Test) : timeRefl (shift a f) = shift a (timeRefl f) := by
  ext y
  simp only [refl_apply, shift_apply]
  congr 1; ext i
  by_cases h : i = 0
  · subst h; simp [ha]
  · simp [Function.update_of_ne h]

lemma pos_shift {a : Fin 4 → ℝ} (ha : 0 ≤ a 0) {f : Test} (h : PosTime f) : PosTime (shift a f) := fun y hy => by
  have : 0 < y 0 - a 0 := h _ hy
  linarith

lemma pos_zero : PosTime 0 := fun y h => absurd rfl h

lemma pos_add {f g : Test} (hf : PosTime f) (hg : PosTime g) : PosTime (f + g) := fun y h => by
  by_cases k : f y = 0
  · refine hg y fun e => h ?_; rw [CompactlySupportedContinuousMap.add_apply, k, e, add_zero]
  · exact hf y k

lemma pos_smul (c : ℝ) {f : Test} (hf : PosTime f) : PosTime (c • f) := fun y h => hf y fun e => h (by rw [CompactlySupportedContinuousMap.smul_apply, e, smul_zero])

lemma supp_ball (f : Test) : ∃ r : ℝ, 0 ≤ r ∧ ∀ y, f y ≠ 0 → ‖y‖ ≤ r := by
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  exact ⟨max r 0, le_max_right _ _, fun y h => (hr y (subset_tsupport f h)).trans (le_max_left _ _)⟩

lemma bdd_abs (f : Test) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-! ### The covariance -/

section cov
variable {C : Test → Test → ℝ} (h : EuclidCov C)
include h

lemma add_r (f g k : Test) : C k (f + g) = C k f + C k g := by rw [h.symm, h.add, h.symm f, h.symm g]
lemma smul_r (c : ℝ) (f g : Test) : C f (c • g) = c * C f g := by rw [h.symm, h.smul, h.symm]
lemma zero_l (f : Test) : C 0 f = 0 := by simpa using h.smul 0 0 f
lemma sub_l (f g k : Test) : C (f - g) k = C f k - C g k := by
  have := h.add (f - g) g k
  rw [sub_add_cancel] at this; linarith
lemma sub_r (f g k : Test) : C k (f - g) = C k f - C k g := by rw [h.symm, sub_l h, h.symm f, h.symm g]

lemma refl_inv (f g : Test) : C (timeRefl f) (timeRefl g) = C f g := h.cube _ _ f g

lemma refl_symm (f g : Test) : C (timeRefl f) g = C (timeRefl g) f := by
  conv_lhs => rw [← refl_refl g, refl_inv h, h.symm]

/-- Cauchy–Schwarz in the form that is needed. -/
lemma cov_le (f g : Test) : C f g ≤ (C f f + C g g) / 2 := by
  have := h.nonneg (f - g)
  rw [sub_l h, sub_r h, sub_r h, h.symm g f] at this; linarith

/-- `C` is continuous under translations. -/
lemma cov_cont (f g : Test) : Tendsto (fun a => C f (shift a g)) (𝓝 0) (𝓝 (C f g)) := by
  obtain ⟨r1, r10, h1⟩ := supp_ball f
  obtain ⟨r2, r20, h2⟩ := supp_ball g
  obtain ⟨M, M0, hM⟩ := bdd_abs f
  obtain ⟨B, hB⟩ := h.bound (r1 + r2 + 1)
  have uc := g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (|B| * M + 1) with hδ
  have d0 : 0 < δ := by positivity
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 uc δ d0
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) (lt_min η0 one_pos)] with a ha
  have ha : ‖a‖ < min η 1 := by simpa using ha
  have a1 := ha.trans_le (min_le_left _ _)
  have a2 := ha.trans_le (min_le_right _ _)
  have s : ∀ y, |(shift a g - g) y| ≤ δ := fun y => by
    rw [CompactlySupportedContinuousMap.sub_apply, shift_apply, ← Real.dist_eq]
    exact (hη (by rw [dist_eq_norm]; simpa using a1)).le
  have sp : ∀ y, (shift a g - g) y ≠ 0 → ‖y‖ ≤ r1 + r2 + 1 := fun y hy => by
    by_cases k : g y = 0
    · have : g (y - a) ≠ 0 := fun e => hy (by rw [CompactlySupportedContinuousMap.sub_apply, shift_apply, e, k, sub_zero])
      have := h2 _ this
      have t := norm_add_le (y - a) a
      rw [sub_add_cancel] at t; linarith
    · linarith [h2 y k]
  have := hB f (shift a g - g) (fun y hy => by linarith [h1 y hy]) sp M δ hM s
  rw [Real.dist_eq, ← sub_r h]
  refine this.trans_lt ?_
  have b : B * M * δ ≤ |B| * M * δ := by gcongr; exact le_abs_self B
  refine b.trans_lt ?_
  rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg B) M0]

/-- The functionals at positive times. -/
abbrev PT := {f : Test // PosTime f}

/-- The kernel of the one-particle space. -/
def K1 (C : Test → Test → ℝ) : Matrix PT PT ℂ := .of fun f g => (C (timeRefl f.1) g.1 : ℂ)

/-- The kernel of the Hilbert space of the field. -/
noncomputable def KF (C : Test → Test → ℝ) : Matrix PT PT ℂ := .of fun f g => (Real.exp (-C f.1 f.1 / 2) : ℂ) * Real.exp (-C g.1 g.1 / 2) * exp (K1 C f g)

theorem K1_psd : (K1 C).PosSemidef := by
  refine ⟨?_, fun c => ?_⟩
  · ext f g; simp only [K1, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, conj_ofReal, refl_symm h g.1 f.1]
  · -- real and imaginary part
    set F : (PT → ℝ) → Test := fun a => ∑ f ∈ c.support, a f • f.1 with hF
    have P : ∀ a, PosTime (F a) := fun a => Finset.sum_induction _ PosTime (fun _ _ => pos_add) pos_zero fun f _ => pos_smul _ f.2
    have sl : ∀ (s : Finset PT) (a : PT → ℝ) (k : Test), C (∑ f ∈ s, a f • timeRefl f.1) k = ∑ f ∈ s, a f * C (timeRefl f.1) k := fun s a k => by
      classical
      induction s using Finset.induction_on with
      | empty => simp [zero_l h]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, h.add, h.smul, ih]
    have sr : ∀ (s : Finset PT) (a : PT → ℝ) (k : Test), C k (∑ f ∈ s, a f • f.1) = ∑ f ∈ s, a f * C k f.1 := fun s a k => by
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, h.symm, zero_l h]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_r h, smul_r h, ih]
    have rs : ∀ (s : Finset PT) (a : PT → ℝ), timeRefl (∑ f ∈ s, a f • f.1) = ∑ f ∈ s, a f • timeRefl f.1 := fun s a => by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, refl_add, refl_smul, ih]
    have q : ∀ a b, C (timeRefl (F a)) (F b) = ∑ f ∈ c.support, ∑ g ∈ c.support, a f * b g * C (timeRefl f.1) g.1 := fun a b => by
      rw [hF]; beta_reduce
      rw [rs, sl]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [sr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    have a1 := h.refl_pos _ (P fun f => (c f).re)
    have a2 := h.refl_pos _ (P fun f => (c f).im)
    have a3 := refl_symm h (F fun f => (c f).re) (F fun f => (c f).im)
    rw [q] at a1 a2
    rw [q, q] at a3
    simp only [Finsupp.sum, K1, Matrix.of_apply]
    rw [Complex.le_def]
    constructor
    · refine (add_nonneg a1 a2).trans_eq ?_
      rw [re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp; ring
    · rw [zero_im, im_sum]
      have : ∑ f ∈ c.support, (∑ g ∈ c.support, star (c f) * (C (timeRefl f.1) g.1 : ℂ) * c g).im
          = ∑ f ∈ c.support, ∑ g ∈ c.support, (c f).re * (c g).im * C (timeRefl f.1) g.1 - ∑ f ∈ c.support, ∑ g ∈ c.support, (c f).im * (c g).re * C (timeRefl f.1) g.1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [im_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp; ring
      rw [this, a3, sub_self]

theorem KF_psd : (KF C).PosSemidef := psd_diag (psd_exp (K1_psd h)) fun f => Real.exp (-C f.1 f.1 / 2)

omit h in
lemma KF_eq (f g : PT) : KF C f g = Real.exp (-(C f.1 f.1 + C g.1 g.1) / 2 + C (timeRefl f.1) g.1) := by
  simp only [KF, K1, Matrix.of_apply]
  rw [← ofReal_exp, ← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- The shift in time. -/
noncomputable def tau (t : ℝ) (f : PT) : PT := ⟨shift (timeVec (max t 0)) f.1, pos_shift (by simp [timeVec]) f.2⟩

omit h in
lemma tau_val {t : ℝ} (ht : 0 ≤ t) (f : PT) : (tau t f).1 = shift (timeVec t) f.1 := by
  change shift (timeVec (max t 0)) f.1 = _; rw [max_eq_left ht]

/-- The shift in space. -/
def sig (a : Fin 4 → ℝ) (ha : a 0 = 0) (f : PT) : PT := ⟨shift a f.1, pos_shift ha.ge f.2⟩

lemma tau_symm {t : ℝ} (ht : 0 ≤ t) (f g : PT) : C (timeRefl (tau t f).1) g.1 = C (timeRefl f.1) (tau t g).1 := by
  rw [tau_val ht, tau_val ht, refl_shift_time, ← h.transl (timeVec t), shift_shift]
  have : timeVec t + timeVec (-t) = 0 := by unfold timeVec; rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]
  rw [this, shift_zero]

lemma tau_cont (f g : PT) : Tendsto (fun t => C (timeRefl f.1) (tau t g).1) (𝓝[>] 0) (𝓝 (C (timeRefl f.1) g.1)) := by
  have c : Tendsto timeVec (𝓝[>] 0) (𝓝 0) := by
    have : Continuous timeVec := continuous_single (A := fun _ : Fin 4 => ℝ) 0
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [show timeVec 0 = 0 from Pi.single_zero 0] at this
  refine ((cov_cont h (timeRefl f.1) g.1).comp c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [tau_val (le_of_lt ht)]; rfl

lemma tau_self {t : ℝ} (ht : 0 ≤ t) (f : PT) : C (tau t f).1 (tau t f).1 = C f.1 f.1 := by rw [tau_val ht, h.transl]

lemma refl_le (f g : PT) : C (timeRefl f.1) g.1 ≤ (C f.1 f.1 + C g.1 g.1) / 2 := by
  have := cov_le h (timeRefl f.1) g.1
  rwa [refl_inv h] at this

omit h in
lemma tau_zero (f : PT) : tau 0 f = f := Subtype.ext (by rw [tau_val le_rfl, show timeVec 0 = 0 from Pi.single_zero 0, shift_zero])

omit h in
lemma tau_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : PT) : tau (s + t) f = tau s (tau t f) := Subtype.ext (by
  rw [tau_val (add_nonneg hs ht), tau_val hs, tau_val ht, shift_shift]; congr 1; unfold timeVec; rw [Pi.single_add])

theorem shift1 : Shift (K1 C) tau where
  zero := tau_zero
  add _ _ hs ht f := tau_add hs ht f
  symm t ht f g := by simp only [K1, Matrix.of_apply, tau_symm h ht]
  bdd f := ⟨C f.1 f.1, fun t ht => by
    simp only [K1, Matrix.of_apply]
    rw [norm_real, Real.norm_eq_abs, abs_le]
    have a := refl_le h f (tau t f)
    rw [tau_self h ht] at a
    have b := h.nonneg (timeRefl f.1 + (tau t f).1)
    rw [h.add, add_r h, add_r h, refl_inv h, tau_self h ht, h.symm (tau t f).1] at b
    constructor <;> linarith⟩
  cont f := by
    simp only [K1, Matrix.of_apply]
    exact (continuous_ofReal.tendsto _).comp (tau_cont h f f)

theorem shiftF : Shift (KF C) tau where
  zero := tau_zero
  add _ _ hs ht f := tau_add hs ht f
  symm t ht f g := by rw [KF_eq, KF_eq, tau_symm h ht, tau_self h ht, tau_self h ht]
  bdd f := ⟨1, fun t ht => by
    rw [KF_eq, norm_real, Real.norm_eq_abs, Real.abs_exp]
    have a := refl_le h f (tau t f)
    exact Real.exp_le_one_iff.2 (by linarith)⟩
  cont f := by
    simp only [KF_eq]
    refine (continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    refine Tendsto.congr' ?_ ((tau_cont h f f).const_add (-(C f.1 f.1 + C f.1 f.1) / 2))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [tau_self h (le_of_lt ht)]

/-! ### The theorem -/

omit h in
open Classical in
/-- Extension of the vectors by zero to all test functions. -/
noncomputable def ext0 {H : Type*} [Zero H] (v : PT → H) (f : Test) : H := if k : PosTime f then v ⟨f, k⟩ else 0

omit h in
lemma ext0_pos {H : Type*} [Zero H] (v : PT → H) {f : Test} (k : PosTime f) : ext0 v f = v ⟨f, k⟩ := dite_eq_left k

omit h in
lemma evolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : Matrix PT PT ℂ} {v : PT → H} (R : Rep K H v) (S : Shift K tau) :
    Evolution (ext0 v) (E fun t => op v (tau t)) := by
  have T := R.csemi S
  refine ⟨?_, fun t ht f hf => ?_, T.E_zero, fun z w hz hw => T.E_add hz hw, fun z hz => T.E_norm hz, fun z hz => T.E_adj hz, T.E_diff, T.E_cont, T.U_inner⟩
  · have e : ext0 v '' {f | PosTime f} = Set.range v := by
      ext x; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, (ext0_pos v hf).symm⟩
      · rintro ⟨f, rfl⟩; exact ⟨f.1, f.2, ext0_pos v f.2⟩
    rw [e, ← Finsupp.range_linearCombination, LinearMap.coe_range]
    exact R.dense
  · rw [T.E_ofReal ht, ext0_pos v hf, R.op_v (R.contr_shift S ht), ext0_pos v (pos_shift (by simpa [timeVec] using ht) hf)]
    exact congrArg v (Subtype.ext (tau_val ht _))

/-- **Real time.**  A reflection-positive Gaussian field on Euclidean `ℝ⁴` gives a quantum theory in real time, without interaction. -/
theorem real_time : RealTime C := by
  obtain ⟨H, i1, i2, i3, v, R⟩ := exists_hilbert (KF C) (KF_psd h)
  obtain ⟨K, j1, j2, j3, k, Q⟩ := exists_hilbert (K1 C) (K1_psd h)
  have S := shiftF h
  have S1 := shift1 h
  have T := R.csemi S
  have T1 := Q.csemi S1
  have sy : ∀ a ha f g, KF C (sig a ha f) (sig a ha g) = KF C f g := fun a ha f g => by
    simp only [KF_eq, sig, refl_shift_space ha, h.transl]
  classical
  set W : (Fin 4 → ℝ) → H →L[ℂ] H := fun a => if ha : a 0 = 0 then op v (sig a ha) else 0 with hW
  have Wa : ∀ a (ha : a 0 = 0), W a = op v (sig a ha) := fun a ha => dite_eq_left ha
  have Wv : ∀ a (ha : a 0 = 0) f, W a (v f) = v (sig a ha f) := fun a ha f => by rw [Wa a ha]; exact R.op_v (R.contr_sym (sy a ha)) f
  have Wi : ∀ a, a 0 = 0 → ∀ x y, inner ℂ (W a x) (W a y) = inner ℂ x y := fun a ha => by rw [Wa a ha]; exact R.op_inner (sy a ha)
  refine ⟨H, i1, i2, i3, ext0 v, E fun t => op v (tau t), W, fun f g hf hg => ?_, evolution R S, ?_, fun z hz => ?_, fun a ha => ⟨fun f hf => ?_, Wi a ha, fun z hz => ?_, fun b hb => ?_⟩, ?_,
    K, j1, j2, j3, ext0 k, E fun t => op k (tau t), fun f g hf hg => ?_, evolution Q S1, fun z hz f g hf hg => ?_⟩
  · rw [ext0_pos v hf, ext0_pos v hg, R.ip, KF_eq]
    congr 2
    simp only [sub_l h, sub_r h, refl_inv h, h.symm g (timeRefl f)]; ring
  · have n := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v ⟨0, pos_zero⟩)
    rw [R.ip, KF_eq] at n
    have z : timeRefl 0 = 0 := rfl
    simp only [z, zero_l h, add_zero, neg_zero, zero_div, Real.exp_zero, ofReal_one] at n
    have n : (1 : ℝ) = ‖v ⟨0, pos_zero⟩‖ ^ 2 := ofReal_injective (by rw [ofReal_pow]; exact n)
    rw [ext0_pos v pos_zero]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n.symm
  · rw [ext0_pos v pos_zero]
    refine ext_inner_left ℂ fun x => sub_eq_zero.1 ?_
    refine half_unique (F := fun z => inner ℂ x (E (fun t => op v (tau t)) z (v ⟨0, pos_zero⟩)) - inner ℂ x (v ⟨0, pos_zero⟩)) (fun z hz => ?_) ?_ (fun t ht => ?_) hz
    · have d := T.E_diff z hz
      have d2 := d.clm_apply (differentiableWithinAt_const (v ⟨0, pos_zero⟩))
      exact (((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt z d2)).sub_const _
    · exact ((innerSL ℂ x).continuous.comp_continuousOn (T.E_cont _)).sub continuousOn_const
    · rw [T.E_ofReal ht.le, R.op_v (R.contr_shift S ht.le)]
      have : tau t ⟨0, pos_zero⟩ = ⟨0, pos_zero⟩ := Subtype.ext rfl
      rw [this, sub_self]
  · rw [ext0_pos v hf, Wv a ha, ext0_pos v (pos_shift ha.ge hf)]; rfl
  · -- the translations of space commute with the evolution
    refine R.ext fun f => ext_inner_left ℂ fun x => sub_eq_zero.1 ?_
    refine half_unique (F := fun z => inner ℂ x ((W a * E (fun t => op v (tau t)) z) (v f)) - inner ℂ x ((E (fun t => op v (tau t)) z * W a) (v f))) (fun z hz => ?_) ?_ (fun t ht => ?_) hz
    · have d := T.E_diff z hz
      have d1 := (W a).differentiableAt.comp_differentiableWithinAt z (d.clm_apply (differentiableWithinAt_const (v f)))
      have d2 := d.clm_apply (differentiableWithinAt_const (W a (v f)))
      exact ((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt z d1).sub ((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt z d2)
    · exact ((innerSL ℂ x).continuous.comp_continuousOn ((W a).continuous.comp_continuousOn (T.E_cont _))).sub ((innerSL ℂ x).continuous.comp_continuousOn (T.E_cont _))
    · rw [T.E_ofReal ht.le]
      change inner ℂ x (W a (op v (tau t) (v f))) - inner ℂ x (op v (tau t) (W a (v f))) = 0
      rw [R.op_v (R.contr_shift S ht.le), Wv a ha, Wv a ha, R.op_v (R.contr_shift S ht.le)]
      have : sig a ha (tau t f) = tau t (sig a ha f) := Subtype.ext (by
        change shift a (tau t f).1 = _
        rw [tau_val ht.le, tau_val ht.le]
        change _ = shift _ (shift a f.1)
        rw [shift_shift, shift_shift, add_comm])
      rw [this, sub_self]
  · refine R.ext fun f => ?_
    change _ = W a (W b (v f))
    rw [Wv _ (by rw [Pi.add_apply, ha, hb, add_zero]), Wv b hb, Wv a ha]
    exact congrArg v (Subtype.ext (shift_shift a b f.1).symm)
  · -- strong continuity in space
    intro x a ha
    have ha : a 0 = 0 := ha
    have near : Tendsto (fun b => W (b - a) x) (𝓝[{a | a 0 = 0}] a) (𝓝 x) := by
      refine strong_of (v := v) ?_ R.dense (fun f => ?_) x
      · filter_upwards [self_mem_nhdsWithin] with b hb y
        have hb : b 0 = 0 := hb
        have c : (b - a) 0 = 0 := by rw [Pi.sub_apply, ha, hb, sub_self]
        rw [Wa _ c]; exact R.op_norm (R.contr_sym (sy _ c)) y
      · have z : Tendsto (fun b => b - a) (𝓝[{a | a 0 = 0}] a) (𝓝 0) := by
          have : Continuous fun b : Fin 4 → ℝ => b - a := by fun_prop
          simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
        have c := (cov_cont h (timeRefl f.1) f.1).comp z
        rw [tendsto_iff_norm_sub_tendsto_zero]
        set e0 : ℝ := -(C f.1 f.1 + C f.1 f.1) / 2 with he0
        have l : Tendsto (fun b => √(2 * Real.exp (e0 + C (timeRefl f.1) f.1) - 2 * Real.exp (e0 + C (timeRefl f.1) (shift (b - a) f.1)))) (𝓝[{a | a 0 = 0}] a) (𝓝 0) := by
          have := (Real.continuous_sqrt.tendsto _).comp ((((Real.continuous_exp.tendsto _).comp (c.const_add e0)).const_mul 2).const_sub (2 * Real.exp (e0 + C (timeRefl f.1) f.1)))
          rwa [sub_self, Real.sqrt_zero] at this
        refine l.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with b hb
        have hb : b 0 = 0 := hb
        have g : (b - a) 0 = 0 := by rw [Pi.sub_apply, ha, hb, sub_self]
        have n : ∀ y, ‖v y‖ ^ 2 = (KF C y y).re := fun y => by rw [← R.ip]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v y)).symm
        have e : (KF C (sig (b - a) g f) f).re = Real.exp (e0 + C (timeRefl f.1) (shift (b - a) f.1)) := by
          rw [KF_eq, ofReal_re, refl_symm h]
          simp only [sig, h.transl, he0]
        rw [Wv _ g, ← Real.sqrt_sq (norm_nonneg (v (sig (b - a) g f) - v f)), norm_sub_sq (𝕜 := ℂ), n, n, sy, R.ip]
        congr 1
        change _ = _ - 2 * (KF C (sig (b - a) g f) f).re + _
        rw [e, KF_eq, ofReal_re]; ring
    refine (((W a).continuous.tendsto x).comp near).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb : b 0 = 0 := hb
    have g : (b - a) 0 = 0 := by rw [Pi.sub_apply, ha, hb, sub_self]
    have m : W a * W (b - a) = W b := R.ext fun f => by
      change W a (W (b - a) (v f)) = _
      rw [Wv _ g, Wv a ha, Wv b hb]
      refine congrArg v (Subtype.ext ((shift_shift a (b - a) f.1).trans ?_))
      rw [add_sub_cancel]; rfl
    exact congrArg (fun P : H →L[ℂ] H => P x) m
  · rw [ext0_pos k hf, ext0_pos k hg, Q.ip]; rfl
  · rw [ext0_pos v hf, ext0_pos v hg, ext0_pos k hf, ext0_pos k hg]
    refine sub_eq_zero.1 ?_
    refine half_unique (F := fun z => inner ℂ (v ⟨f, hf⟩) (E (fun t => op v (tau t)) z (v ⟨g, hg⟩)) - Real.exp (-(C f f + C g g) / 2) * exp (inner ℂ (k ⟨f, hf⟩) (E (fun t => op k (tau t)) z (k ⟨g, hg⟩))))
      (fun z hz => ?_) ?_ (fun t ht => ?_) hz
    · have d := (T.E_diff z hz).clm_apply (differentiableWithinAt_const (v ⟨g, hg⟩))
      have d1 := (T1.E_diff z hz).clm_apply (differentiableWithinAt_const (k ⟨g, hg⟩))
      exact ((innerSL ℂ (v ⟨f, hf⟩)).differentiableAt.comp_differentiableWithinAt z d).sub ((((innerSL ℂ (k ⟨f, hf⟩)).differentiableAt.comp_differentiableWithinAt z d1).cexp).const_mul _)
    · exact ((innerSL ℂ (v ⟨f, hf⟩)).continuous.comp_continuousOn (T.E_cont _)).sub (continuousOn_const.mul (continuous_exp.comp_continuousOn ((innerSL ℂ (k ⟨f, hf⟩)).continuous.comp_continuousOn (T1.E_cont _))))
    · rw [T.E_ofReal ht.le, T1.E_ofReal ht.le, R.op_v (R.contr_shift S ht.le), Q.op_v (Q.contr_shift S1 ht.le), R.ip, Q.ip, KF_eq, tau_self h ht.le]
      simp only [K1, Matrix.of_apply]
      rw [← ofReal_exp, ← ofReal_mul, ← Real.exp_add, sub_self]

end cov

end DSTriviality.OS
