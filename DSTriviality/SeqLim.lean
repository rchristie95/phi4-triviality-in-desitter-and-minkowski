module

public import DSTriviality.SeqGauss
public import DSTriviality.Transport1
public import DSTriviality.Transport3

/-!
# Theorems 1 and 2 of `notes/transport_notes.md` along sequences of systems

`WeakLim`: weak convergence.  `GaussLim ν w m`: along every subsequence, the joint laws of finitely many smeared fields `∑ w_x F_i(x) (φ_x - m_x)`, `F_i` bounded, have a further subsequence that converges weakly to a
centred Gaussian law; so every limit is Gaussian (`GaussLim.limit`).
`theorem_one`, `theorem_two`: the two theorems.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour
open LeeYang (one one_nonneg)

universe u

/-- Weak convergence: the integrals of all bounded continuous functions converge. -/
def WeakLim {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (μ : ℕ → Measure E) (μ' : Measure E) : Prop :=
  ∀ g : E →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂μ'))

lemma weakLim_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : ℕ → ProbabilityMeasure E} {μ' : ProbabilityMeasure E} :
    WeakLim (fun n => (μ n : Measure E)) μ' ↔ Tendsto μ atTop (𝓝 μ') := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.symm

lemma WeakLim.comp {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : ℕ → Measure E} {μ' : Measure E} (h : WeakLim μ μ') {σ : ℕ → ℕ} (hσ : StrictMono σ) : WeakLim (fun n => μ (σ n)) μ' :=
  fun g => (h g).comp hσ.tendsto_atTop

lemma WeakLim.unique {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E] {μ : ℕ → Measure E} {μ1 μ2 : Measure E} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μ1]
    [IsProbabilityMeasure μ2] (h1 : WeakLim μ μ1) (h2 : WeakLim μ μ2) : μ1 = μ2 := by
  set ν : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, inferInstance⟩
  set ν1 : ProbabilityMeasure E := ⟨μ1, inferInstance⟩
  set ν2 : ProbabilityMeasure E := ⟨μ2, inferInstance⟩
  have a : Tendsto ν atTop (𝓝 ν1) := weakLim_iff.1 h1
  have b : Tendsto ν atTop (𝓝 ν2) := weakLim_iff.1 h2
  exact congrArg (fun q : ProbabilityMeasure E => (q : Measure E)) (tendsto_nhds_unique a b)

/-- **All limits are Gaussian**, for finitely many smeared fields with bounded test functions. -/
def GaussLim {ι : ℕ → Type u} [∀ n, Fintype (ι n)] (ν : ∀ n, Measure (ι n → ℝ)) (w m : ∀ n, ι n → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (F : κ → ∀ n, ι n → ℝ) (R : ℝ), (∀ i n x, |F i n x| ≤ R) → ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ σ' : ℕ → ℕ, StrictMono σ' ∧ ∃ S : Matrix κ κ ℝ, S.PosSemidef ∧
      WeakLim (fun n => flaw (ν (σ (σ' n))) (fun i x => w _ x * F i _ x) fun i => lin (fun x => w _ x * F i _ x) (m (σ (σ' n)))) (multivariateGaussian 0 S)

lemma GaussLim.limit {ι : ℕ → Type u} [∀ n, Fintype (ι n)] {ν : ∀ n, Measure (ι n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)] {w m : ∀ n, ι n → ℝ} (h : GaussLim ν w m)
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : κ → ∀ n, ι n → ℝ} {R : ℝ} (hF : ∀ i n x, |F i n x| ≤ R) {σ : ℕ → ℕ} (hσ : StrictMono σ) {μ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure μ]
    (hμ : WeakLim (fun n => flaw (ν (σ n)) (fun i x => w _ x * F i _ x) fun i => lin (fun x => w _ x * F i _ x) (m (σ n))) μ) : ∃ S : Matrix κ κ ℝ, S.PosSemidef ∧ μ = multivariateGaussian 0 S := by
  obtain ⟨σ', h1, S, hS, h2⟩ := h κ F R hF σ hσ
  exact ⟨S, hS, (hμ.comp h1).unique h2⟩

/-- A criterion. -/
lemma gaussLim_of {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ν : ∀ n, Measure (ι n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)] {w m : ∀ n, ι n → ℝ}
    (g : ∀ n, ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (ν n))
    (hQ : ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ∀ n, ι n → ℝ) (R : ℝ), (∀ j n x, 0 ≤ f j n x) → (∀ j n x, f j n x ≤ R) → ∃ (Q : ℕ → J → J → ℝ) (B : ℝ), (∀ n i j, Q n i j = Q n j i) ∧ (∀ n i j, |Q n i j| ≤ B) ∧
      ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → Tendsto (fun n => cg (ν n) (m n) (∑ j, a j • fun x => w n x * f j n x) - qf (Q n) a a / 2) atTop (𝓝 0)) : GaussLim ν w m := by
  intro κ _ _ F R hF σ hσ
  have R0 : ∀ i n x, 0 ≤ R := fun i n x => (abs_nonneg _).trans (hF i n x)
  obtain ⟨Q, B, h1, h2, h3⟩ := hQ (κ × Bool) (fun j n x => bif j.2 then max (F j.1 n x) 0 else max (-F j.1 n x) 0) R (fun j n x => by cases j.2 <;> exact le_max_right _ _)
    fun j n x => by have := abs_le.1 (hF j.1 n x); cases j.2 <;> exact max_le (by linarith) (R0 j.1 n x)
  obtain ⟨σ', s1, S, hS, s2⟩ := quad_gauss (ν := fun n => ν (σ n)) (fun n => g (σ n)) (fun n => m (σ n)) (fun j n x => w (σ n) x * bif j.2 then max (F j.1 (σ n) x) 0 else max (-F j.1 (σ n) x) 0) (fun n => Q (σ n))
    (fun n => h1 _) (fun n => h2 _) fun a a0 => (h3 a a0).comp hσ.tendsto_atTop
  refine ⟨σ', s1, S, hS, ?_⟩
  have s3 := weakLim_iff.2 s2
  have e : ∀ i n, ((fun x => w n x * max (F i n x) 0) - fun x => w n x * max (-F i n x) 0) = fun x => w n x * F i n x := fun i n => by
    ext x
    simp only [Pi.sub_apply]
    rw [← mul_sub]; congr 1
    rcases le_total 0 (F i n x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  simp only [Bool.cond_true, Bool.cond_false, e] at s3
  exact s3

/-! ### One state -/

section state
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : Law ρ)

/-- The covariance of two smeared fields. -/
noncomputable def cf (ν : Measure (ι → ℝ)) (k l : ι → ℝ) : ℝ := ∑ x, ∑ y, k x * l y * cv ν x y

lemma cf_symm (ν : Measure (ι → ℝ)) (k l : ι → ℝ) : cf ν k l = cf ν l k := by
  unfold cf; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [cv_symm]; ring

lemma vr_sum {J : Type*} [Fintype J] (ν : Measure (ι → ℝ)) (a : J → ℝ) (P : J → ι → ℝ) : vr ν (∑ j, a j • P j) = qf (fun i j => cf ν (P i) (P j)) a a := by
  unfold vr qf cf
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  have e : ∀ x y, ∑ j, ∑ i, a i * P i x * (a j * P j y) * cv ν x y = ∑ i, ∑ j, a i * a j * (P i x * P j y * cv ν x y) := fun x y => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  calc ∑ x, ∑ y, ∑ i, ∑ j, a i * a j * (P i x * P j y * cv ν x y) = ∑ x, ∑ i, ∑ y, ∑ j, a i * a j * (P i x * P j y * cv ν x y) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, ∑ j, a i * a j * (P i x * P j y * cv ν x y) := Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ j, ∑ y, a i * a j * (P i x * P j y * cv ν x y) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hρ in
lemma lg_split (N : Matrix ι ι ℝ) (H k g : ι → ℝ) : lg (st ρ N H) (k + g) = lg (st ρ N H) k + lg (st ρ N (H + k)) g := by
  rw [lg_eq hρ, lg_eq hρ, lg_eq hρ, add_assoc]; ring

variable (h4 : Four ρ) {N : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ N x y) {H : ι → ℝ} (n0 : ∀ x, 0 ≤ H x)
include hρ h0 n0

/-- Jensen's inequality. -/
lemma cg_nonneg {k : ι → ℝ} (k0 : ∀ x, 0 ≤ k x) : 0 ≤ cg (st ρ N H) (mn (st ρ N H)) k := by
  have := logZ_ge hρ N H k (C := 0) fun s hs => vr_nonneg hρ h0 (fun x => add_nonneg (n0 x) (mul_nonneg hs.1 (k0 x))) k0
  rw [ev_lin hρ] at this
  unfold cg lin; linarith

lemma cg_mono {k k' : ι → ℝ} (k0 : ∀ x, 0 ≤ k x) (hk : ∀ x, k x ≤ k' x) : cg (st ρ N H) (mn (st ρ N H)) k ≤ cg (st ρ N H) (mn (st ρ N H)) k' := by
  have d0 : ∀ x, 0 ≤ (k' - k) x := fun x => sub_nonneg.2 (hk x)
  have Hk : ∀ x, 0 ≤ (H + k) x := fun x => add_nonneg (n0 x) (k0 x)
  have a := cg_nonneg hρ h0 Hk d0
  have b : lin (k' - k) (mn (st ρ N H)) ≤ lin (k' - k) (mn (st ρ N (H + k))) := by
    unfold lin
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mn_mono hρ h0 (fun _ _ => le_rfl) n0 (fun x => le_add_of_nonneg_right (k0 x)) x) (d0 x)
  have e : k' = k + (k' - k) := by ext x; simp
  have c := lg_split hρ N H k (k' - k)
  have d := lin_add k (k' - k) (mn (st ρ N H))
  rw [← e] at c d
  unfold cg at a ⊢
  linarith

include h4
lemma cg_le {k : ι → ℝ} (k0 : ∀ x, 0 ≤ k x) : cg (st ρ N H) (mn (st ρ N H)) k ≤ vr (st ρ N H) k / 2 := by
  have := logZ_le hρ N H k (C := vr (st ρ N H) k) fun s hs => vr_mono hρ h4 h0 n0 (fun x => le_add_of_nonneg_right (mul_nonneg hs.1 (k0 x))) k0 fun _ => le_rfl
  rw [ev_lin hρ] at this
  unfold cg lg lin at *; linarith

omit h4 in
/-- Bounds on the covariances of smeared fields. -/
lemma cf_abs {w f f' : ι → ℝ} (w0 : ∀ x, 0 ≤ w x) {R V : ℝ} (hV : vr (st ρ N H) w ≤ V) (hf : ∀ x, |f x| ≤ R) (hf' : ∀ x, |f' x| ≤ R) : |cf (st ρ N H) (fun x => w x * f x) fun x => w x * f' x| ≤ R ^ 2 * V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (sq_nonneg R))
  unfold cf vr
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  have c := cv_nonneg hρ h0 n0 x y
  have R0 : 0 ≤ R := (abs_nonneg _).trans (hf x)
  have := mul_le_mul (hf x) (hf' y) (abs_nonneg _) R0
  rw [show w x * f x * (w y * f' y) * cv (st ρ N H) x y = f x * f' y * (w x * w y * cv (st ρ N H) x y) by ring, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (w0 x) (w0 y)) c), sq]
  exact mul_le_mul_of_nonneg_right this (mul_nonneg (mul_nonneg (w0 x) (w0 y)) c)

end state

/-! ### The theorems -/

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (ly : ∀ n, LY.{u} (ρ n)) (h4 : ∀ n, Four (ρ n))
  {M : ∀ n, Matrix (ι n) (ι n) ℝ} (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) {w : ∀ n, ι n → ℝ} (w0 : ∀ n x, 0 < w n x)
include hρ ly h4 h0 w0

/-- **Theorem 1.**  If the answer `m_n(1)` of `X = ∑ w_x φ_x` to a unit source tends to infinity, there are `δ_n → 0`, `κ_n → ∞` and symmetric laws `P_n` on the line such that, for large `n`, the lattice with `(δ_n/2) X²` added is the
original lattice in a uniform random source with law `P_n`; `P_n(|s| ≤ κ_n/2) → 0`; and all cumulants of order `k ≥ 3` of smeared fields tend to zero, uniformly in `|f| ≤ 1` and `|s| ≥ κ_n/2`. -/
theorem theorem_one (hm : Tendsto (fun n => mX (ρ n) (M n) (w n) 1) atTop atTop) : ∃ (δ κ : ℕ → ℝ) (P : ℕ → Measure ℝ), Tendsto δ atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
    (∀ᶠ n in atTop, 0 < δ n ∧ IsProbabilityMeasure (P n) ∧ MeasurePreserving (fun s : ℝ => -s) (P n) (P n) ∧
      ∀ f : (ι n → ℝ) → ℝ, Tm nsq f → ∫ φ, f φ ∂st (ρ n) (M n + δ n • Matrix.of fun x y => w n x * w n y) 0 = ∫ s, (∫ φ, f φ ∂st (ρ n) (M n) (s • w n)) ∂P n) ∧
    Tendsto (fun n => (P n).real {s | |s| ≤ κ n / 2}) atTop (𝓝 0) ∧
    ∀ k : ℕ, 3 ≤ k → ∀ ε > 0, ∀ᶠ n in atTop, ∀ s : ℝ, κ n / 2 ≤ |s| → ∀ f : ι n → ℂ, (∀ x, ‖f x‖ ≤ 1) → ‖cu (st (ρ n) (M n) (s • w n)) (fun x => w n x * f x) k‖ ≤ ε := by
  set b : ℕ → ℝ := fun n => √(mX (ρ n) (M n) (w n) 1) with hb
  have bt : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hm
  have qt : Tendsto (fun n => √(b n)) atTop atTop := Real.tendsto_sqrt_atTop.comp bt
  have key : ∀ n, ∃ p : ℝ × ℝ × Measure ℝ, 1 ≤ b n → 0 < p.1 ∧ p.1 ≤ 8 / √(b n) ∧ b n ≤ p.2.1 ∧ IsProbabilityMeasure p.2.2 ∧ MeasurePreserving (fun s : ℝ => -s) p.2.2 p.2.2 ∧
      (∀ f : (ι n → ℝ) → ℝ, Tm nsq f → ∫ φ, f φ ∂st (ρ n) (M n + p.1 • Matrix.of fun x y => w n x * w n y) 0 = ∫ s, (∫ φ, f φ ∂st (ρ n) (M n) (s • w n)) ∂p.2.2) ∧
      p.2.2.real {s | |s| ≤ p.2.1 / 2} ≤ Real.exp (-(√(b n) * p.2.1 / 64)) ∧
      ∀ s : ℝ, p.2.1 / 2 ≤ |s| → ∀ f : ι n → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ k : ℕ, 3 ≤ k → ‖cu (st (ρ n) (M n) (s • w n)) (fun x => w n x * f x) k‖ ≤ k.factorial * 4 ^ (k - 2) / √(b n) := fun n => by
    by_cases h : 1 ≤ b n
    · have m0 : 0 ≤ mX (ρ n) (M n) (w n) 1 := by
        by_contra c
        have : b n = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.1 c).le
        linarith
      obtain ⟨δ, κ, d0, d1, k1, P, a1, a2, a3, a4, a5⟩ := transport_one (hρ n) (ly n) (h4 n) (h0 n) (w0 n) h (Real.sq_sqrt m0).le
      exact ⟨(δ, κ, P), fun _ => ⟨d0, d1, k1, a1, a2, a3, a4, a5⟩⟩
    · exact ⟨(0, 0, 0), fun c => absurd c h⟩
  choose p hp using key
  have b1 := bt.eventually_ge_atTop 1
  have t0 : ∀ c : ℝ, Tendsto (fun n => c / √(b n)) atTop (𝓝 0) := fun c => qt.const_div_atTop c
  have kt : Tendsto (fun n => (p n).2.1) atTop atTop := tendsto_atTop_mono' _ (b1.mono fun n h => (hp n h).2.2.1) bt
  refine ⟨fun n => (p n).1, fun n => (p n).2.1, fun n => (p n).2.2, ?_, kt, b1.mono fun n h => ?_, ?_, fun k hk ε e0 => ?_⟩
  · exact squeeze_zero' (b1.mono fun n h => (hp n h).1.le) (b1.mono fun n h => (hp n h).2.1) (t0 8)
  · obtain ⟨a, -, -, b, c, d, -⟩ := hp n h
    exact ⟨a, b, c, d⟩
  · refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) (b1.mono fun n h => (hp n h).2.2.2.2.2.2.1) ?_
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ((qt.atTop_mul_atTop₀ kt).atTop_div_const (by norm_num))
  · filter_upwards [b1, (t0 (k.factorial * 4 ^ (k - 2))).eventually_le_const e0] with n h h' s hs f hf
    exact ((hp n h).2.2.2.2.2.2.2 s hs f hf k hk).trans h'

omit ly in
/-- The means and covariances of a state in a source, as the quadratic form of the criterion. -/
lemma gaussLim_meas {ν : ∀ n, Measure (ι n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)] (g : ∀ n, ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (ν n)) {N' : ∀ n, Matrix (ι n) (ι n) ℝ} (N0 : ∀ n x y, x ≠ y → 0 ≤ N' n x y)
    {H' : ∀ n, ι n → ℝ} (n0 : ∀ n x, 0 ≤ H' n x) {V : ℝ} (hV : ∀ n, vr (st (ρ n) (N' n) (H' n)) (w n) ≤ V)
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
      |lg (ν n) (fun x => w n x * f x) - (lin (fun x => w n x * f x) (mn (st (ρ n) (N' n) (H' n))) + 1 / 2 * vr (st (ρ n) (N' n) (H' n)) fun x => w n x * f x)| ≤ ε) :
    GaussLim ν w fun n => mn (st (ρ n) (N' n) (H' n)) := by
  refine gaussLim_of g fun J _ _ f R f0 fR => ?_
  refine ⟨fun n i j => cf (st (ρ n) (N' n) (H' n)) (fun x => w n x * f i n x) fun x => w n x * f j n x, R ^ 2 * V, fun n i j => cf_symm _ _ _, fun n i j => ?_, fun a a0 => ?_⟩
  · exact cf_abs (hρ n) (N0 n) (n0 n) (fun x => (w0 n x).le) (hV n) (fun x => by rw [abs_of_nonneg (f0 i n x)]; exact fR i n x) fun x => by rw [abs_of_nonneg (f0 j n x)]; exact fR j n x
  · rw [Metric.tendsto_atTop']
    intro ε e0
    set R' := ∑ j, a j * |R| + 1 with hR'
    have R0 : 0 < R' := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => mul_nonneg (a0 j) (abs_nonneg _)) one_pos
    obtain ⟨n1, hn⟩ := eventually_atTop.1 (h R' (ε / 2) R0 (by positivity))
    refine ⟨n1, fun n hn1 => ?_⟩
    have := hn n (le_of_lt hn1) (fun x => ∑ j, a j * f j n x) (fun x => Finset.sum_nonneg fun j _ => mul_nonneg (a0 j) (f0 j n x)) fun x =>
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((fR j n x).trans (le_abs_self R)) (a0 j)).trans (le_add_of_nonneg_right zero_le_one)
    have e : (fun x => w n x * ∑ j, a j * f j n x) = ∑ j, a j • fun x => w n x * f j n x := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, vr_sum] at this
    rw [Real.dist_eq, sub_zero]; unfold cg
    refine lt_of_le_of_lt (le_of_eq ?_) (this.trans_lt (by linarith))
    congr 1; ring

omit ly in
/-- The same for states. -/
lemma gaussLim_state {N : ∀ n, Matrix (ι n) (ι n) ℝ} {H : ∀ n, ι n → ℝ} {N' : ∀ n, Matrix (ι n) (ι n) ℝ} (N0 : ∀ n x y, x ≠ y → 0 ≤ N' n x y) {H' : ∀ n, ι n → ℝ} (n0 : ∀ n x, 0 ≤ H' n x) {V : ℝ}
    (hV : ∀ n, vr (st (ρ n) (N' n) (H' n)) (w n) ≤ V)
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
      |lg (st (ρ n) (N n) (H n)) (fun x => w n x * f x) - (lin (fun x => w n x * f x) (mn (st (ρ n) (N' n) (H' n))) + 1 / 2 * vr (st (ρ n) (N' n) (H' n)) fun x => w n x * f x)| ≤ ε) :
    GaussLim (fun n => st (ρ n) (N n) (H n)) w fun n => mn (st (ρ n) (N' n) (H' n)) := by
  have := fun n => st_prob (hρ n) (N n) (H n)
  exact gaussLim_meas hρ h4 h0 w0 (fun n => st_one (hρ n) _ _) N0 n0 hV h

/-- **Theorem 2.**  Let `τ_n sup K_n → 0` (B1); let the variance of `X = ∑ w_x φ_x` in the uniform source `h_n ≥ 0` be at most `V` for all couplings `M_n + s K_n`, `0 ≤ s ≤ τ_n` (B2); and let
`L_n = τ_n min_x ∑_y w_y K_n(x,y) m_y → ∞` (B3).  Then there are sources `J_n ≥ h_n + L_n` such that the lattice with couplings `M_n + τ_n K_n` in the source `h_n` has, for all bounded test functions `f ≥ 0`, uniformly,
the generating function of a Gaussian field with the mean and the covariance of the plain lattice `M_n` in the source `J_n`, up to `o(1)`; and all limits of `φ`, centred with that mean, are Gaussian. -/
theorem theorem_two {K : ∀ n, Matrix (ι n) (ι n) ℝ} (Ks : ∀ n x y, K n x y = K n y x) (K0 : ∀ n x y, 0 ≤ K n x y) {κ τ h L : ℕ → ℝ} {V : ℝ} (κ0 : ∀ n, 0 ≤ κ n) (hK : ∀ n x y, K n x y ≤ κ n) (t0 : ∀ n, 0 ≤ τ n) (hh : ∀ n, 0 ≤ h n)
    (L0 : ∀ n, 0 < L n) (B1 : Tendsto (fun n => τ n * κ n) atTop (𝓝 0))
    (B2 : ∀ n, ∀ s ∈ Set.Icc 0 (τ n), vr (st (ρ n) (M n + s • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) (w n) ≤ V)
    (B3 : ∀ n x, L n ≤ τ n * ∑ y, w n y * K n x y * mn (st (ρ n) (M n) (h n • w n)) y) (B3' : Tendsto L atTop atTop) :
    ∃ J : ∀ n, ι n → ℝ, (∀ n x, h n + L n ≤ J n x) ∧
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
        |lg (st (ρ n) (M n + τ n • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) (fun x => w n x * f x)
          - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) fun x => w n x * J n x)) + 1 / 2 * vr (st (ρ n) (M n) fun x => w n x * J n x) fun x => w n x * f x)| ≤ ε) ∧
      GaussLim (fun n => st (ρ n) (M n + τ n • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) w fun n => mn (st (ρ n) (M n) fun x => w n x * J n x) := by
  choose J hJ hJ2 using fun n => transport_two (hρ n) (ly n) (h4 n) (h0 n) (w0 n) (Ks n) (K0 n) (κ0 n) (hK n) (t0 n) (hh n) (L0 n) (B2 n) (B3 n)
  have main : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
        |lg (st (ρ n) (M n + τ n • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) (fun x => w n x * f x)
          - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) fun x => w n x * J n x)) + 1 / 2 * vr (st (ρ n) (M n) fun x => w n x * J n x) fun x => w n x * f x)| ≤ ε := fun R ε R0 e0 => by
    have t : Tendsto (fun n => 1 / 2 * (τ n * κ n) * (R ^ 2 * V ^ 2 + V) + 6 * R ^ 3 * V / L n) atTop (𝓝 0) := by
      have a := (B1.const_mul (1 / 2)).mul_const (R ^ 2 * V ^ 2 + V)
      have b := a.add (B3'.const_div_atTop (6 * R ^ 3 * V))
      simpa using b
    filter_upwards [t.eventually_le_const e0] with n hn f f0 fR
    exact (hJ2 n R R0 f f0 fR).trans hn
  have nn : ∀ n x, 0 ≤ (h n • w n) x := fun n x => mul_nonneg (hh n) (w0 n x).le
  refine ⟨J, hJ, main, gaussLim_state hρ h4 h0 w0 h0 (V := V) (fun n x => mul_nonneg (w0 n x).le (by linarith [hJ n x, hh n, L0 n])) (fun n => ?_) main⟩
  have := B2 n 0 ⟨le_rfl, t0 n⟩
  rw [zero_smul, add_zero] at this
  refine (vr_mono (hρ n) (h4 n) (h0 n) (nn n) (fun x => ?_) (fun x => (w0 n x).le) fun _ => le_rfl).trans this
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [hJ n x, L0 n]) (w0 n x).le

end DSTriviality.Src
