module

public import DSTriviality.GaussConv

/-!
# Proposition 3 of `notes/transport_notes.md` along sequences of systems

`LinQuad β`: on finitely many bounded test functions `≥ 0`, `β_n(∑ u_j F_j)` is, up to `o(1)` uniformly in `u ∈ [0,R]^J`, a linear plus a quadratic form in `u`.
`AllGauss`: every weak limit of the joint laws of finitely many smeared fields is Gaussian.
`prop_three`: under the assumptions of the notes, all limits in the plain lattice with the raised mass are Gaussian if and only if `LinQuad` holds for the integrated response of the local variance.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour
open LeeYang (one one_nonneg)

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

/-- **Every weak limit is Gaussian**, for finitely many smeared fields with bounded test functions. -/
def AllGauss (ν : ∀ n, Measure (ι n → ℝ)) (w m : ∀ n, ι n → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (F : κ → ∀ n, ι n → ℝ) (R : ℝ), (∀ i n x, |F i n x| ≤ R) → ∀ σ : ℕ → ℕ, StrictMono σ → ∀ μ : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure μ →
    WeakLim (fun n => flaw (ν (σ n)) (fun i x => w _ x * F i _ x) fun i => lin (fun x => w _ x * F i _ x) (m (σ n))) μ → IsGaussian μ

/-- **Property (E)**: linear plus quadratic up to `o(1)`. -/
def LinQuad (β : ∀ n, (ι n → ℝ) → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (F : J → ∀ n, ι n → ℝ) (B : ℝ), (∀ j n x, 0 ≤ F j n x) → (∀ j n x, F j n x ≤ B) → ∀ R : ℝ, 0 < R →
    ∃ (l : ℕ → J → ℝ) (q : ℕ → J → J → ℝ), ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : J → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ R) → |β n (fun x => ∑ j, u j * F j n x) - (∑ j, u j * l n j + qf (q n) u u)| ≤ ε

lemma smear_sum {ι J : Type*} [Fintype J] (w : ι → ℝ) (F : J → ι → ℝ) (u : J → ℝ) : (fun x => w x * ∑ j, u j * F j x) = ∑ j, u j • fun x => w x * F j x := by
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Adding a linear and a quadratic form does not matter. -/
lemma LinQuad.trans {β γ : ∀ n, (ι n → ℝ) → ℝ} (h : LinQuad β) (w m : ∀ n, ι n → ℝ) (ν : ∀ n, Measure (ι n → ℝ)) (s t : ℝ)
    (e : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) → |γ n f - (lin (fun x => w n x * f x) (m n) + s * vr (ν n) (fun x => w n x * f x) + t * β n f)| ≤ ε) : LinQuad γ := by
  intro J _ _ F B F0 FB R R0
  obtain ⟨l, q, H⟩ := h J F B F0 FB R R0
  refine ⟨fun n j => lin (fun x => w n x * F j n x) (m n) + t * l n j, fun n i j => s * cf (ν n) (fun x => w n x * F i n x) (fun x => w n x * F j n x) + t * q n i j, fun ε e0 => ?_⟩
  set R' := (Fintype.card J : ℝ) * (R * |B|) + 1
  filter_upwards [H (ε / (2 * (|t| + 1))) (by positivity), e R' (ε / 2) (by positivity) (by positivity)] with n h1 h2 u u0 uR
  have a := h1 u u0 uR
  have b := h2 (fun x => ∑ j, u j * F j n x) (fun x => Finset.sum_nonneg fun j _ => mul_nonneg (u0 j) (F0 j n x)) fun x => by
    refine (Finset.sum_le_card_nsmul Finset.univ _ (R * |B|) fun j _ => mul_le_mul (uR j) ((FB j n x).trans (le_abs_self B)) (F0 j n x) R0.le).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]; simp only [R']; linarith
  rw [smear_sum (w n) (fun j => F j n) u, lin_sum, vr_sum] at b
  set x1 := β n (fun x => ∑ j, u j * F j n x)
  set x2 := γ n (fun x => ∑ j, u j * F j n x)
  have c : |t| * |x1 - (∑ j, u j * l n j + qf (q n) u u)| ≤ ε / 2 := by
    have : |t| * |x1 - (∑ j, u j * l n j + qf (q n) u u)| ≤ (|t| + 1) * (ε / (2 * (|t| + 1))) := mul_le_mul (by linarith) a (abs_nonneg _) (by positivity)
    refine this.trans_eq ?_; field_simp
  rw [← abs_mul] at c
  have e1 : ∑ j, u j * (lin (fun x => w n x * F j n x) (m n) + t * l n j) = ∑ j, u j * lin (fun x => w n x * F j n x) (m n) + t * ∑ j, u j * l n j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : qf (fun i j => s * cf (ν n) (fun x => w n x * F i n x) (fun x => w n x * F j n x) + t * q n i j) u u = s * qf (fun i j => cf (ν n) (fun x => w n x * F i n x) fun x => w n x * F j n x) u u + t * qf (q n) u u := by
    unfold qf; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  rw [abs_le] at b c ⊢
  constructor <;> linarith [b.1, b.2, c.1, c.2]

lemma ee_sum {J : Type} [Fintype J] [DecidableEq J] (r B : ℝ) (j : J) : ∑ i, (r • ee j) i * B = r * B := by
  unfold ee; rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp)]; simp

section single
variable {κ : Type u} [Fintype κ] [DecidableEq κ] {ρ : Measure ℝ} (hρ : Law ρ) (N : Matrix κ κ ℝ) (H : κ → ℝ) {J : Type} [Fintype J] [DecidableEq J] (P : J → κ → ℝ)
include hρ

/-- Second moments of the joint law. -/
lemma flaw_sq : Integrable (fun x : EuclideanSpace ℝ J => ‖x‖ ^ 2) (flaw (st ρ N H) P fun j => lin (P j) (mn (st ρ N H))) ∧
    ∫ x : EuclideanSpace ℝ J, ‖x‖ ^ 2 ∂flaw (st ρ N H) P (fun j => lin (P j) (mn (st ρ N H))) = ∑ j, vr (st ρ N H) (P j) := by
  have := st_prob hρ N H
  have mp := (flaw_meas P fun j => lin (P j) (mn (st ρ N H))).measurable.aemeasurable (μ := st ρ N H)
  have sqi : ∀ j, Integrable (fun φ => (lin (P j) φ - lin (P j) (mn (st ρ N H))) ^ 2) (st ρ N H) ∧ ∫ φ, (lin (P j) φ - lin (P j) (mn (st ρ N H))) ^ 2 ∂st ρ N H = vr (st ρ N H) (P j) := fun j => by
    generalize P j = k
    have m : ∫ φ, lin k φ ∂st ρ N H = lin k (mn (st ρ N H)) := ev_lin hρ _ _ _
    have M2 : MemLp (lin k) 2 (st ρ N H) := st_memLp hρ _ _ (tm_lin k)
    have i1 : Integrable (lin k) (st ρ N H) := M2.integrable one_le_two
    have i2 : Integrable (fun φ => lin k φ * lin k φ) (st ρ N H) := by simpa only [sq] using M2.integrable_sq
    have v := vr_eq hρ N H k
    rw [m] at v
    generalize lin k (mn (st ρ N H)) = z at *
    have e : (fun φ => (lin k φ - z) ^ 2) = fun φ => lin k φ * lin k φ - (2 * z * lin k φ - z ^ 2) := by ext φ; ring
    have i3 : Integrable (fun φ => 2 * z * lin k φ - z ^ 2) (st ρ N H) := (i1.const_mul _).sub (integrable_const _)
    refine ⟨by rw [e]; exact i2.sub i3, ?_⟩
    rw [← v, e, integral_sub i2 i3, integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, m]
    simp only [integral_const, probReal_univ, one_smul]; ring
  constructor
  · refine (integrable_map_measure (by fun_prop) mp).2 ?_
    refine (integrable_finsetSum Finset.univ fun j _ => (sqi j).1).congr (ae_of_all _ fun φ => ?_)
    simp only [Function.comp, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  · unfold flaw
    rw [integral_map mp (by fun_prop)]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [integral_finsetSum _ fun j _ => (sqi j).1]
    exact Finset.sum_congr rfl fun j _ => (sqi j).2

/-- Exponential moments of the joint law. -/
lemma flaw_exp (a : J → ℝ) : Integrable (fun x : EuclideanSpace ℝ J => Real.exp (∑ j, a j * x j)) (flaw (st ρ N H) P fun j => lin (P j) (mn (st ρ N H))) ∧
    ∫ x : EuclideanSpace ℝ J, Real.exp (∑ j, a j * x j) ∂flaw (st ρ N H) P (fun j => lin (P j) (mn (st ρ N H))) = Real.exp (cg (st ρ N H) (mn (st ρ N H)) (∑ j, a j • P j)) := by
  have := st_prob hρ N H
  have mp := (flaw_meas P fun j => lin (P j) (mn (st ρ N H))).measurable.aemeasurable (μ := st ρ N H)
  have o := st_one hρ N H
  set k := ∑ j, a j • P j with hk
  set z := lin k (mn (st ρ N H)) with hz
  have e : ∀ φ : κ → ℝ, ∑ j, a j * (lin (P j) φ - lin (P j) (mn (st ρ N H))) = xy k 0 z 0 1 0 φ := fun φ => by
    unfold xy; rw [hz, hk, lin_sum, lin_sum]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  constructor
  · refine (integrable_map_measure (by fun_prop) mp).2 ?_
    refine (xy_int o k 0 z 0 1 0).congr (ae_of_all _ fun φ => ?_)
    simp only [Function.comp, e]
  · unfold flaw
    rw [integral_map mp (by fun_prop)]
    simp only [e]
    have t := gn_lg o k 0 z 0 1 0
    unfold gn at t
    rw [t, one_smul, zero_smul, add_zero, one_mul, zero_mul, add_zero]; rfl

end single

/-! ### States in a source with bounded variance -/

section states
variable {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (h4 : ∀ n, Four (ρ n)) {N : ∀ n, Matrix (ι n) (ι n) ℝ} (h0 : ∀ n x y, x ≠ y → 0 ≤ N n x y) {w : ∀ n, ι n → ℝ} (w0 : ∀ n x, 0 < w n x)
  {H : ∀ n, ι n → ℝ} (n0 : ∀ n x, 0 ≤ H n x) {V : ℝ} (hV : ∀ n, vr (st (ρ n) (N n) (H n)) (w n) ≤ V)
include hρ h4 h0 w0 n0 hV

omit h4 in
/-- Bounds on the centred logarithm of the generating function. -/
lemma cgF_bd {J : Type} [Fintype J] [DecidableEq J] {F : J → ∀ n, ι n → ℝ} {B : ℝ} (F0 : ∀ j n x, 0 ≤ F j n x) (h4 : ∀ n, Four (ρ n)) (FB : ∀ j n x, F j n x ≤ B) (n : ℕ) {u : J → ℝ} (u0 : ∀ j, 0 ≤ u j) :
    0 ≤ cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) (∑ j, u j • fun x => w n x * F j n x) ∧
    cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) (∑ j, u j • fun x => w n x * F j n x) ≤ (∑ j, u j * B) ^ 2 * V / 2 := by
  have k0 : ∀ x, 0 ≤ w n x * ∑ j, u j * F j n x := fun x => mul_nonneg (w0 n x).le (Finset.sum_nonneg fun j _ => mul_nonneg (u0 j) (F0 j n x))
  rw [← smear_sum]
  refine ⟨cg_nonneg (hρ n) (h0 n) (n0 n) k0, (cg_le (hρ n) (h4 n) (h0 n) (n0 n) k0).trans (div_le_div_of_nonneg_right ?_ zero_le_two)⟩
  have b : ∀ x, |∑ j, u j * F j n x| ≤ ∑ j, u j * B := fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (u0 j) (F0 j n x))]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (FB j n x) (u0 j)
  exact (le_abs_self _).trans (cf_abs (hρ n) (h0 n) (n0 n) (fun x => (w0 n x).le) (hV n) b b)

omit h4 hV in
lemma cgF_mono {J : Type} [Fintype J] [DecidableEq J] {F : J → ∀ n, ι n → ℝ} (F0 : ∀ j n x, 0 ≤ F j n x) (n : ℕ) {u v : J → ℝ} (u0 : ∀ j, 0 ≤ u j) (uv : ∀ j, u j ≤ v j) :
    cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) (∑ j, u j • fun x => w n x * F j n x) ≤ cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) (∑ j, v j • fun x => w n x * F j n x) := by
  rw [← smear_sum, ← smear_sum]
  exact cg_mono (hρ n) (h0 n) (n0 n) (fun x => mul_nonneg (w0 n x).le (Finset.sum_nonneg fun j _ => mul_nonneg (u0 j) (F0 j n x)))
    fun x => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (uv j) (F0 j n x)) (w0 n x).le

/-- Asymptotically linear plus quadratic gives Gaussian limits. -/
theorem gauss_of_linQuad (h : LinQuad fun n f => cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) fun x => w n x * f x) :
    GaussLim (fun n => st (ρ n) (N n) (H n)) w fun n => mn (st (ρ n) (N n) (H n)) := by
  have := fun n => st_prob (hρ n) (N n) (H n)
  refine gaussLim_of (fun n => st_one (hρ n) _ _) fun J _ _ F B F0 FB => ?_
  set c : ℕ → (J → ℝ) → ℝ := fun n u => cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) (∑ j, u j • fun x => w n x * F j n x) with hc
  have bd := fun n (u : J → ℝ) (u0 : ∀ j, 0 ≤ u j) => cgF_bd hρ h0 w0 n0 hV F0 h4 FB n u0
  have V0 : 0 ≤ V := (vr_nonneg (hρ 0) (h0 0) (n0 0) fun x => (w0 0 x).le).trans (hV 0)
  refine ⟨fun n => pol (c n), 3 * (2 * |B|) ^ 2 * V, fun n i j => pol_symm _ _ _, fun n i j => ?_, fun a a0 => ?_⟩
  · have e1 := bd n (ee i) (ee_nonneg i)
    have e2 := bd n (ee j) (ee_nonneg j)
    have e3 := bd n (ee i + ee j) fun a => add_nonneg (ee_nonneg i a) (ee_nonneg j a)
    have s1 : ∀ i : J, ∑ a, ee i a * B = B := fun i => by have := ee_sum (J := J) 1 B i; simpa using this
    have s2 : ∑ a, (ee i + ee j) a * B = 2 * B := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, s1]; ring
    rw [s1] at e1 e2; rw [s2] at e3
    have q : 0 ≤ B ^ 2 * V := by positivity
    unfold pol
    simp only [hc]
    rw [abs_le, mul_pow, sq_abs]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  · refine quad_fit (c := c) (C := B ^ 2 * V / 2) (fun n j r r0 => ?_) (fun R R0 => ?_) a a0
    · have := bd n (r • ee j) fun i => mul_nonneg r0 (ee_nonneg j i)
      rw [ee_sum] at this
      exact ⟨this.1, this.2.trans_eq (by ring)⟩
    · obtain ⟨l, q, h1⟩ := h J F B F0 FB R R0
      refine ⟨l, q, fun u u0 uR => ?_⟩
      rw [Metric.tendsto_atTop']
      intro ε e0
      obtain ⟨n1, hn⟩ := eventually_atTop.1 (h1 (ε / 2) (by positivity))
      refine ⟨n1, fun n h2 => ?_⟩
      have := hn n (le_of_lt h2) u u0 uR
      dsimp only at this
      rw [smear_sum (w n) (fun j => F j n) u] at this
      rw [Real.dist_eq, sub_zero]
      exact this.trans_lt (by linarith)

/-- Gaussian limits make the centred logarithm of the generating function asymptotically quadratic. -/
theorem linQuad_of_gauss (h : AllGauss (fun n => st (ρ n) (N n) (H n)) w fun n => mn (st (ρ n) (N n) (H n))) :
    LinQuad fun n f => cg (st (ρ n) (N n) (H n)) (mn (st (ρ n) (N n) (H n))) fun x => w n x * f x := by
  have pr := fun n => st_prob (hρ n) (N n) (H n)
  intro J _ _ F B F0 FB R R0
  set ν := fun n => st (ρ n) (N n) (H n) with hν
  set c : ℕ → (J → ℝ) → ℝ := fun n u => cg (ν n) (mn (ν n)) (∑ j, u j • fun x => w n x * F j n x) with hc
  have bd := fun n (u : J → ℝ) (u0 : ∀ j, 0 ≤ u j) => cgF_bd hρ h0 w0 n0 hV F0 h4 FB n u0
  have mo := fun n (u v : J → ℝ) (u0 : ∀ j, 0 ≤ u j) (uv : ∀ j, u j ≤ v j) => cgF_mono hρ h0 w0 n0 F0 n u0 uv
  refine ⟨fun _ _ => 0, fun n i j => pol (c n) i j / 2, fun ε e0 => ?_⟩
  by_contra hcon
  obtain ⟨σ, hσ, bad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at bad
  choose u u0 uR hu using bad
  -- the parameters converge along a subsequence
  obtain ⟨v, -, σ1, hσ1, hv⟩ := (isCompact_Icc : IsCompact (Set.Icc (fun _ : J => (0:ℝ)) fun _ => R)).tendsto_subseq (x := u) fun n => ⟨u0 n, uR n⟩
  -- the laws converge along a further subsequence
  set P : J → ∀ n, ι n → ℝ := fun j n x => w n x * F j n x with hP
  set La : ℕ → Measure (EuclideanSpace ℝ J) := fun n => flaw (ν n) (fun j => P j n) fun j => lin (P j n) (mn (ν n)) with hLa
  have aF : ∀ j n x, |F j n x| ≤ B := fun j n x => by rw [abs_of_nonneg (F0 j n x)]; exact FB j n x
  have PL : ∀ n, IsProbabilityMeasure (La n) := fun n => inferInstance
  have tI : ∀ n, Integrable (fun x : EuclideanSpace ℝ J => ‖x‖ ^ 2) (La n) := fun n => (flaw_sq (hρ n) (N n) (H n) fun j => P j n).1
  have tB : ∀ n, ∫ x : EuclideanSpace ℝ J, ‖x‖ ^ 2 ∂La n ≤ ∑ _j : J, B ^ 2 * V := fun n => (flaw_sq (hρ n) (N n) (H n) fun j => P j n).2.trans_le
    (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (cf_abs (hρ n) (h0 n) (n0 n) (fun x => (w0 n x).le) (hV n) (aF j n) (aF j n)))
  obtain ⟨σ2, hσ2, μ, hμ, lim⟩ := tight_sub (μ := fun n => La (σ (σ1 n))) (fun n => tI _) fun n => tB _
  set s : ℕ → ℕ := fun n => σ (σ1 (σ2 n)) with hs
  have hs' : StrictMono s := hσ.comp (hσ1.comp hσ2)
  have G : IsGaussian μ := h J F B aF s hs' μ hμ lim
  obtain ⟨l, S, Ss, gm⟩ := gauss_mgf μ
  -- exponential moments
  have ex : ∀ n (a : J → ℝ), Integrable (fun x : EuclideanSpace ℝ J => Real.exp (∑ j, a j * x j)) (La n) ∧ ∫ x, Real.exp (∑ j, a j * x j) ∂La n = Real.exp (c n a) :=
    fun n a => flaw_exp (hρ n) (N n) (H n) (fun j => P j n) a
  have lc : ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → Tendsto (fun n => c (s n) a) atTop (𝓝 (∑ j, a j * l j + qf S a a / 2)) := fun a a0 => by
    have sq' : ∀ x : EuclideanSpace ℝ J, Real.exp (∑ j, a j * x j) ^ 2 = Real.exp (∑ j, (2 • a) j * x j) := fun x => by
      rw [← Real.exp_natCast_mul]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, nsmul_eq_mul]; ring
    have t := weak_exp (μ := fun n => La (s n)) (μ' := μ) lim (g := fun x => Real.exp (∑ j, a j * x j)) (by fun_prop) (fun x => (Real.exp_pos _).le)
      (C := max (Real.exp ((∑ j, (2 • a) j * B) ^ 2 * V / 2)) (∫ x, Real.exp (∑ j, a j * x j) ^ 2 ∂μ)) (fun n => (ex _ a).1) (fun n => by simp only [sq']; exact (ex _ _).1)
      (fun n => by
        simp only [sq']
        rw [(ex _ _).2]
        refine le_trans ?_ (le_max_left _ _)
        exact Real.exp_le_exp.2 (bd (s n) (2 • a) fun j => by simp only [Pi.smul_apply]; exact nsmul_nonneg (a0 j) 2).2)
      (gm a).1 (by simp only [sq']; exact (gm _).1) (le_max_right _ _)
    rw [(gm a).2] at t
    have t2 := (Real.continuousAt_log (Real.exp_pos (∑ j, a j * l j + qf S a a / 2)).ne').tendsto.comp t
    rw [Real.log_exp] at t2
    refine t2.congr fun n => ?_
    simp only [Function.comp, (ex _ a).2, Real.log_exp]
  -- the mean vanishes
  have se : ∀ (r : ℝ) j, ∑ i, (r • ee j) i * l i = r * l j := fun r j => by
    unfold ee; rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp)]; simp
  have lz : ∀ j, l j = 0 := fun j => by
    have a : ∀ r : ℝ, 0 < r → 0 ≤ r * l j + r ^ 2 * S j j / 2 ∧ r * l j + r ^ 2 * S j j / 2 ≤ (r * B) ^ 2 * V / 2 := fun r r0 => by
      have t := lc (r • ee j) fun i => mul_nonneg r0.le (ee_nonneg j i)
      rw [se, qf_smul, qf_ee] at t
      have b := fun n => bd (s n) (r • ee j) fun i => mul_nonneg r0.le (ee_nonneg j i)
      simp only [ee_sum] at b
      exact ⟨ge_of_tendsto' t fun n => (b n).1, le_of_tendsto' t fun n => (b n).2⟩
    have a1 : ∀ r : ℝ, 0 < r → -(r * (S j j / 2)) ≤ l j := fun r r0 => by
      have : r * (-(r * (S j j / 2))) ≤ r * l j := by linarith [(a r r0).1]
      exact le_of_mul_le_mul_left this r0
    have a2 : ∀ r : ℝ, 0 < r → l j ≤ r * (B ^ 2 * V / 2 - S j j / 2) := fun r r0 => by
      have : r * l j ≤ r * (r * (B ^ 2 * V / 2 - S j j / 2)) := by linarith [(a r r0).2]
      exact le_of_mul_le_mul_left this r0
    have t1 : Tendsto (fun r : ℝ => -(r * (S j j / 2))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => -(r * (S j j / 2)) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have t2 : Tendsto (fun r : ℝ => r * (B ^ 2 * V / 2 - S j j / 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => r * (B ^ 2 * V / 2 - S j j / 2) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact le_antisymm (ge_of_tendsto t2 (eventually_mem_nhdsWithin.mono a2)) (le_of_tendsto t1 (eventually_mem_nhdsWithin.mono a1))
  simp only [lz, mul_zero, Finset.sum_const_zero, zero_add] at lc
  -- the coefficients converge
  have pc : ∀ i j, Tendsto (fun n => pol (c (s n)) i j) atTop (𝓝 (S i j)) := fun i j => by
    have := ((lc (ee i + ee j) fun a => add_nonneg (ee_nonneg i a) (ee_nonneg j a)).sub (lc (ee i) (ee_nonneg i))).sub (lc (ee j) (ee_nonneg j))
    have e := qf_pair S i j
    have q : qf S (ee i + ee j) (ee i + ee j) / 2 - qf S (ee i) (ee i) / 2 - qf S (ee j) (ee j) / 2 = S i j := by rw [Ss j i] at e; linarith
    rw [q] at this
    exact this
  have hu' : Tendsto (fun n => u (σ1 (σ2 n))) atTop (𝓝 v) := hv.comp hσ2.tendsto_atTop
  have φc : Continuous fun a : J → ℝ => qf S a a / 2 := by unfold qf; fun_prop
  have z1 := mono_lim (c := fun n => c (s n)) (fun n a b => mo (s n) a b) φc lc (fun n j => u0 _ j) hu'
  have z2 : Tendsto (fun n => qf (fun i j => pol (c (s n)) i j / 2) (u (σ1 (σ2 n))) (u (σ1 (σ2 n)))) atTop (𝓝 (qf S v v / 2)) := by
    have uj := fun j => tendsto_pi_nhds.1 hu' j
    have := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => ((uj i).mul (uj j)).mul ((pc i j).div_const 2)
    have e : qf S v v / 2 = ∑ i, ∑ j, v i * v j * (S i j / 2) := by
      unfold qf; simp only [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; exact this
  have z := z1.sub z2
  rw [sub_self] at z
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 z ε e0).exists
  have b := hu (σ1 (σ2 n))
  rw [smear_sum (w _) (fun j => F j _) _] at b
  rw [Real.dist_eq, sub_zero] at hn
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at b
  exact absurd hn (not_lt.2 b.le)

end states

/-! ### The proposition -/

/-- **Proposition 3.**  Raise the mass parameter by `τ_n → 0`: the couplings become `M_n + τ_n diag(w_n)`.  Let the variance of `X = ∑ w_x φ_x` in the source `h_n` be at most `V` for all couplings on the way (B2), let
`L_n ≤ τ_n min_x m_x → ∞` (B3), let `H_n` be the path (3.1) of sources, and let the local responses `χ_x = ∑_z w_z G_xz` along it be at most `χ`.  With `B_s(f) = ∑ w_x [Var_{H(s)}(φ_x) - Var_{H(s) + w f}(φ_x)]`:

* `log ⟨exp φ(f)⟩ = m*(f) + G*(f,f)/2 - (1/2) ∫₀^τ B_s(f) ds + o(1)`, uniformly in `0 ≤ f ≤ R`, with the mean and covariance of the plain lattice `M_n` in the source `H_n(0)`;
* all weak limits of the smeared fields in the raised lattice, centred with their means, are Gaussian if and only if `∫₀^τ B_s(∑ u_j F_j) ds` is asymptotically linear plus quadratic in `u`. -/
theorem prop_three {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (ly : ∀ n, LY.{u} (ρ n)) (h4 : ∀ n, Four (ρ n)) {M : ∀ n, Matrix (ι n) (ι n) ℝ} (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) {w : ∀ n, ι n → ℝ} (w0 : ∀ n x, 0 < w n x)
    {τ h L : ℕ → ℝ} {V χ : ℝ} (χ0 : 0 ≤ χ) (t0 : ∀ n, 0 ≤ τ n) (hh : ∀ n, 0 ≤ h n) (L0 : ∀ n, 0 < L n) (tz : Tendsto τ atTop (𝓝 0))
    (B2 : ∀ n, ∀ s ∈ Set.Icc 0 (τ n), vr (st (ρ n) (M n + s • Matrix.diagonal (w n)) (h n • w n)) (w n) ≤ V)
    (B3 : ∀ n x, L n ≤ τ n * mn (st (ρ n) (M n) (h n • w n)) x) (B3' : Tendsto L atTop atTop)
    {H : ∀ n, ℝ → ι n → ℝ} (fl : ∀ n, Flow (ρ n) (M n) (Matrix.diagonal (w n)) (τ n) (h n • w n) (H n))
    (Hχ : ∀ n, ∀ s ∈ Set.Icc 0 (τ n), ∀ x, ∑ z, w n z * cv (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s)) x z ≤ χ) :
    (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
      |lg (st (ρ n) (M n + τ n • Matrix.diagonal (w n)) (h n • w n)) (fun x => w n x * f x)
        - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) (H n 0))) + 1 / 2 * vr (st (ρ n) (M n) (H n 0)) (fun x => w n x * f x)
          - 1 / 2 * ∫ s in (0:ℝ)..τ n, bs (w n) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s)) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s + fun x => w n x * f x)))| ≤ ε) ∧
    (AllGauss (fun n => st (ρ n) (M n + τ n • Matrix.diagonal (w n)) (h n • w n)) w (fun n => mn (st (ρ n) (M n + τ n • Matrix.diagonal (w n)) (h n • w n))) ↔
      LinQuad fun n f => ∫ s in (0:ℝ)..τ n, bs (w n) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s)) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s + fun x => w n x * f x))) ∧
    (GaussLim (fun n => st (ρ n) (M n + τ n • Matrix.diagonal (w n)) (h n • w n)) w (fun n => mn (st (ρ n) (M n + τ n • Matrix.diagonal (w n)) (h n • w n))) ↔
      LinQuad fun n f => ∫ s in (0:ℝ)..τ n, bs (w n) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s)) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s + fun x => w n x * f x))) := by
  set ν := fun n => st (ρ n) (M n + τ n • Matrix.diagonal (w n)) (h n • w n) with hν
  have pr : ∀ n, IsProbabilityMeasure (ν n) := fun n => st_prob (hρ n) _ _
  set β : ∀ n, (ι n → ℝ) → ℝ := fun n f => ∫ s in (0:ℝ)..τ n, bs (w n) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s)) (st (ρ n) (M n + s • Matrix.diagonal (w n)) (H n s + fun x => w n x * f x)) with hβ
  have main : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
      |lg (ν n) (fun x => w n x * f x) - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) (H n 0))) + 1 / 2 * vr (st (ρ n) (M n) (H n 0)) (fun x => w n x * f x) - 1 / 2 * β n f)| ≤ ε := fun R ε R0 e0 => by
    have t : Tendsto (fun n => 1 / 2 * τ n * (R ^ 2 * χ * V) + 6 * R ^ 3 * V / L n) atTop (𝓝 0) := by
      have := ((tz.const_mul (1 / 2)).mul_const (R ^ 2 * χ * V)).add (B3'.const_div_atTop (6 * R ^ 3 * V))
      simpa using this
    filter_upwards [t.eventually_le_const e0] with n hn f f0 fR
    exact (transport_three (hρ n) (ly n) (h4 n) (h0 n) (w0 n) χ0 (t0 n) (hh n) (L0 n) (B2 n) (B3 n) (fl n) (Hχ n) R0 f0 fR).2.trans hn
  have D0 : ∀ n x y, 0 ≤ Matrix.diagonal (w n) x y := fun n x y => by rw [Matrix.diagonal_apply]; split_ifs; exacts [(w0 n x).le, le_rfl]
  have N0 : ∀ n x y, x ≠ y → 0 ≤ (M n + τ n • Matrix.diagonal (w n)) x y := fun n => off_nonneg (h0 n) (D0 n) (t0 n)
  have nn : ∀ n x, 0 ≤ (h n • w n) x := fun n x => mul_nonneg (hh n) (w0 n x).le
  have hV : ∀ n, vr (ν n) (w n) ≤ V := fun n => B2 n (τ n) ⟨t0 n, le_rfl⟩
  have lsub : ∀ n (k m m' : ι n → ℝ), lin k (m - m') = lin k m - lin k m' := fun n k m m' => by
    unfold lin; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.sub_apply, mul_sub]
  have E1 : LinQuad β → LinQuad fun n f => cg (ν n) (mn (ν n)) fun x => w n x * f x := fun hb => by
    refine hb.trans w (fun n => mn (st (ρ n) (M n) (H n 0)) - mn (ν n)) (fun n => st (ρ n) (M n) (H n 0)) (1 / 2) (-(1 / 2)) fun R ε R0 e0 => (main R ε R0 e0).mono fun n hn f f0 fR => ?_
    refine (le_of_eq ?_).trans (hn f f0 fR)
    rw [lsub]; unfold cg; congr 1; ring
  have E2 : (LinQuad fun n f => cg (ν n) (mn (ν n)) fun x => w n x * f x) → LinQuad β := fun hb => by
    refine hb.trans w (fun n => (2:ℝ) • (mn (st (ρ n) (M n) (H n 0)) - mn (ν n))) (fun n => st (ρ n) (M n) (H n 0)) 1 (-2) fun R ε R0 e0 => (main R (ε / 2) R0 (by positivity)).mono fun n hn f f0 fR => ?_
    have l2 : lin (fun x => w n x * f x) ((2:ℝ) • (mn (st (ρ n) (M n) (H n 0)) - mn (ν n))) = 2 * (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) (H n 0))) - lin (fun x => w n x * f x) (mn (ν n))) := by
      rw [← lsub]; unfold lin; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    have := abs_le.1 (hn f f0 fR)
    rw [l2]; unfold cg; rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have G1 := gauss_of_linQuad hρ h4 N0 w0 nn hV
  have G2 := linQuad_of_gauss hρ h4 N0 w0 nn hV
  have G3 : GaussLim ν w (fun n => mn (ν n)) → AllGauss ν w fun n => mn (ν n) := fun g κ _ _ F R hF σ hσ μ hμ lim => by
    obtain ⟨S, -, rfl⟩ := g.limit hF hσ lim
    infer_instance
  exact ⟨main, ⟨fun g => E2 (G2 g), fun b => G3 (G1 (E1 b))⟩, ⟨fun g => E2 (G2 (G3 g)), fun b => G1 (E1 b)⟩⟩

end DSTriviality.Src
