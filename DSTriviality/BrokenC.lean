module

public import DSTriviality.PropThree

/-!
# Theorem C of `notes/broken_phase_notes.md`

In a uniform source `h₀(n) → 0` with a bounded variance of `X = ∑ w_x φ_x`, all limits of the smeared fields are Gaussian if and only if `V_n(h₁) - V_n(h) → 0` for all fixed `0 < h₁ < h`, with `V_n(h)` the variance of `X` in the
uniform source `h`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u

section one
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

lemma vr_smul (ν : Measure (ι → ℝ)) (c : ℝ) (k : ι → ℝ) : vr ν (c • k) = c ^ 2 * vr ν k := by
  unfold vr; simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {ρ : Measure ℝ} (hρ : Law ρ) (h4 : Four ρ) {M : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x)
include hρ h4 h0 w0

/-- The second difference of the logarithm of the generating function in a uniform source. -/
lemma second_diff {x δ : ℝ} (d0 : 0 ≤ δ) (xd : δ ≤ x) :
    δ ^ 2 * vX ρ M w (x + δ) ≤ lg (st ρ M (x • w)) (δ • w) + lg (st ρ M (x • w)) (-δ • w) ∧ lg (st ρ M (x • w)) (δ • w) + lg (st ρ M (x • w)) (-δ • w) ≤ δ ^ 2 * vX ρ M w (x - δ) := by
  have e1 : ∀ s : ℝ, x • w + s • δ • w = (x + s * δ) • w := fun s => by rw [smul_smul, ← add_smul]
  have e2 : ∀ s : ℝ, x • w + s • -δ • w = (x - s * δ) • w := fun s => by rw [smul_smul, ← add_smul]; congr 1; ring
  have an := fun {s t : ℝ} (a : 0 ≤ s) (b : s ≤ t) => vX_anti hρ h4 h0 w0 a b
  have v1 : ∀ s, vr (st ρ M (x • w + s • δ • w)) (δ • w) = δ ^ 2 * vX ρ M w (x + s * δ) := fun s => by rw [e1, vr_smul]; rfl
  have v2 : ∀ s, vr (st ρ M (x • w + s • -δ • w)) (-δ • w) = δ ^ 2 * vX ρ M w (x - s * δ) := fun s => by rw [e2, vr_smul, neg_sq]; rfl
  have q : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ s * δ ∧ s * δ ≤ δ := fun s hs => ⟨mul_nonneg hs.1 d0, mul_le_of_le_one_left d0 hs.2⟩
  have a1 := logZ_ge hρ M (x • w) (δ • w) (C := δ ^ 2 * vX ρ M w (x + δ)) fun s hs => by
    rw [v1]; exact mul_le_mul_of_nonneg_left (an (by linarith [(q s hs).1]) (by linarith [(q s hs).2])) (sq_nonneg _)
  have a2 := logZ_ge hρ M (x • w) (-δ • w) (C := δ ^ 2 * vX ρ M w (x + δ)) fun s hs => by
    rw [v2]; exact mul_le_mul_of_nonneg_left (an (by linarith [(q s hs).2]) (by linarith [(q s hs).1])) (sq_nonneg _)
  have b1 := logZ_le hρ M (x • w) (δ • w) (C := δ ^ 2 * vX ρ M w (x - δ)) fun s hs => by
    rw [v1]; exact mul_le_mul_of_nonneg_left (an (by linarith) (by linarith [(q s hs).1])) (sq_nonneg _)
  have b2 := logZ_le hρ M (x • w) (-δ • w) (C := δ ^ 2 * vX ρ M w (x - δ)) fun s hs => by
    rw [v2]; exact mul_le_mul_of_nonneg_left (an (by linarith) (by linarith [(q s hs).2])) (sq_nonneg _)
  rw [ev_lin hρ] at a1 a2 b1 b2
  have z : ∑ y, (-δ • w) y * mn (st ρ M (x • w)) y = -∑ y, (δ • w) y * mn (st ρ M (x • w)) y := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [z] at a2 b2
  change lg _ _ ≤ _ at b1
  change lg _ _ ≤ _ at b2
  constructor <;> linarith

/-- **The state in a small source `h`, compared with the source one.** -/
lemma near_one {h η R V : ℝ} (hh : 0 ≤ h) (e0 : 0 ≤ η) (he : h + η ≤ 1) (hV : vX ρ M w h ≤ V) {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (fR : ∀ x, f x ≤ R) (R0 : 0 ≤ R) :
    |cg (st ρ M (h • w)) (mn (st ρ M (h • w))) (fun x => w x * f x) - vr (st ρ M ((1:ℝ) • w)) (fun x => w x * f x) / 2| ≤ η * R * V + η ^ 2 * V + R ^ 2 * (vX ρ M w (h + η) - vX ρ M w (h + η + R + 1)) / 2 := by
  set k : ι → ℝ := fun x => w x * f x with hk
  have k0 : ∀ x, 0 ≤ k x := fun x => mul_nonneg (w0 x) (f0 x)
  have kR : ∀ x, k x ≤ R * w x := fun x => by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (fR x) (w0 x)
  set H := h • w with hH
  have H0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg hh (w0 x)
  set j := η • w with hj
  have j0 : ∀ x, 0 ≤ j x := fun x => mul_nonneg e0 (w0 x)
  have Hk0 : ∀ x, 0 ≤ (H + k) x := fun x => add_nonneg (H0 x) (k0 x)
  have hV' : vr (st ρ M H) w ≤ V := hV
  -- the change of the base point
  have s1 := lg_split hρ M H j k
  have s2 := lg_split hρ M H k j
  rw [add_comm k j] at s2
  have c1 := cg_nonneg hρ h0 H0 j0
  have c2 := cg_le hρ h4 h0 H0 j0
  have c3 := cg_nonneg hρ h0 Hk0 j0
  have c4 := cg_le hρ h4 h0 Hk0 j0
  have v1 : vr (st ρ M H) j ≤ η ^ 2 * V := by rw [hj, vr_smul]; exact mul_le_mul_of_nonneg_left hV' (sq_nonneg _)
  have v2 : vr (st ρ M (H + k)) j ≤ η ^ 2 * V := (vr_mono hρ h4 h0 H0 (fun x => le_add_of_nonneg_right (k0 x)) j0 fun _ => le_rfl).trans v1
  have mm : ∀ a b : ι → ℝ, (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → 0 ≤ lin a (mn (st ρ M (H + b))) - lin a (mn (st ρ M H)) ∧ lin a (mn (st ρ M (H + b))) - lin a (mn (st ρ M H)) ≤ cf (st ρ M H) a b := fun a b a0 b0 => by
    unfold lin cf; rw [← Finset.sum_sub_distrib]; simp only [← mul_sub]
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (a0 x) (resp hρ h4 h0 H0 b0 x).1, Finset.sum_le_sum fun x _ => ?_⟩
    refine (mul_le_mul_of_nonneg_left (resp hρ h4 h0 H0 b0 x).2 (a0 x)).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have cb : cf (st ρ M H) j k ≤ η * R * V := by
    have V0 := vr_nonneg hρ h0 H0 w0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hV' (mul_nonneg e0 R0))
    unfold cf vr; simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have c := cv_nonneg hρ h0 H0 x y
    have := mul_le_mul_of_nonneg_left (kR y) (j0 x)
    refine (mul_le_mul_of_nonneg_right this c).trans_eq ?_
    simp only [hj, Pi.smul_apply, smul_eq_mul]; ring
  have m1 := mm j k j0 k0
  have m2 := mm k j k0 j0
  rw [cf_symm] at m2
  -- the state in the source `h + η`
  have u1 : H + j = (h + η) • w := by rw [hH, hj, ← add_smul]
  have L0 : ∀ x, 0 ≤ (H + j) x := fun x => add_nonneg (H0 x) (j0 x)
  have dif : ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, a ≤ b → vr (st ρ M (a • w)) k - vr (st ρ M (b • w)) k ≤ R ^ 2 * (vX ρ M w a - vX ρ M w b) := fun a a0 b ab => by
    unfold vX vr; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have g := ghs_cov hρ h4 h0 (h := a • w) (h' := b • w) (fun x => mul_nonneg a0 (w0 x)) (fun x => mul_le_mul_of_nonneg_right ab (w0 x)) x y
    have := mul_le_mul_of_nonneg_right (mul_le_mul (kR x) (kR y) (k0 y) (mul_nonneg R0 (w0 x))) (sub_nonneg.2 g)
    linarith
  set U := h + η + R + 1 with hU
  have q : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x, s * k x ≤ R * w x := fun s hs x => (mul_le_of_le_one_left (k0 x) hs.2).trans (kR x)
  have a1 := logZ_ge hρ M (H + j) k (C := vr (st ρ M (U • w)) k) fun s hs => vr_mono hρ h4 h0 (fun x => add_nonneg (L0 x) (mul_nonneg hs.1 (k0 x))) (fun x => by
    have := q s hs x; have := w0 x
    rw [u1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU]; linarith) k0 fun _ => le_rfl
  have a2 := logZ_le hρ M (H + j) k (C := vr (st ρ M ((h + η) • w)) k) fun s hs => vr_mono hρ h4 h0 (fun x => mul_nonneg (add_nonneg hh e0) (w0 x)) (fun x => by
    rw [u1]; exact le_add_of_nonneg_right (mul_nonneg hs.1 (k0 x))) k0 fun _ => le_rfl
  rw [ev_lin hρ] at a1 a2
  have o1 : vr (st ρ M ((1:ℝ) • w)) k ≤ vr (st ρ M ((h + η) • w)) k := vr_mono hρ h4 h0 (fun x => mul_nonneg (add_nonneg hh e0) (w0 x)) (fun x => mul_le_mul_of_nonneg_right he (w0 x)) k0 fun _ => le_rfl
  have o2 : vr (st ρ M (U • w)) k ≤ vr (st ρ M ((1:ℝ) • w)) k := vr_mono hρ h4 h0 (fun x => mul_nonneg zero_le_one (w0 x)) (fun x => mul_le_mul_of_nonneg_right (by linarith) (w0 x)) k0 fun _ => le_rfl
  have o3 := dif (h + η) (add_nonneg hh e0) U (by linarith)
  change lg _ _ ≤ _ at a2
  change lin k (mn _) + _ ≤ _ at a1
  change _ ≤ lin k (mn _) + _ at a2
  unfold cg at *
  rw [abs_le]
  constructor <;> linarith [m1.1, m1.2, m2.1, m2.2]

end one

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (h4 : ∀ n, Four (ρ n))
  {M : ∀ n, Matrix (ι n) (ι n) ℝ} (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) {w : ∀ n, ι n → ℝ} (w0 : ∀ n x, 0 < w n x)
include hρ h4 h0 w0

/-- **Theorem C.**  Let `h₀(n) ≥ 0` tend to zero, and let the variance of `X` in the uniform source `h₀(n)` be at most `V`.  All weak limits of finitely many smeared fields in this source, centred with their means, are Gaussian if and
only if `V_n(h₁) - V_n(h) → 0` for all fixed `0 < h₁ < h`. -/
theorem theorem_c {s : ℕ → ℝ} {V : ℝ} (s0 : ∀ n, 0 ≤ s n) (sz : Tendsto s atTop (𝓝 0)) (hV : ∀ n, vX (ρ n) (M n) (w n) (s n) ≤ V) :
    (AllGauss (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) ↔
      ∀ h₁ h : ℝ, 0 < h₁ → h₁ < h → Tendsto (fun n => vX (ρ n) (M n) (w n) h₁ - vX (ρ n) (M n) (w n) h) atTop (𝓝 0)) ∧
    (GaussLim (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) ↔
      ∀ h₁ h : ℝ, 0 < h₁ → h₁ < h → Tendsto (fun n => vX (ρ n) (M n) (w n) h₁ - vX (ρ n) (M n) (w n) h) atTop (𝓝 0)) := by
  have w0' := fun n x => (w0 n x).le
  have nn : ∀ n x, 0 ≤ (s n • w n) x := fun n x => mul_nonneg (s0 n) (w0' n x)
  have pr := fun n => st_prob (hρ n) (M n) (s n • w n)
  have V0 : 0 ≤ V := (vX_nonneg (hρ 0) (h0 0) (w0' 0) (s0 0)).trans (hV 0)
  have an := fun n {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) => vX_anti (hρ n) (h4 n) (h0 n) (w0' n) a0 ab
  have A : AllGauss (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) →
      ∀ h₁ h : ℝ, 0 < h₁ → h₁ < h → Tendsto (fun n => vX (ρ n) (M n) (w n) h₁ - vX (ρ n) (M n) (w n) h) atTop (𝓝 0) := fun g h₁ h p1 p2 => by
    obtain ⟨l, q, H⟩ := linQuad_of_gauss hρ h4 h0 w0 nn hV g Unit (fun _ n _ => 1) 1 (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (2 * h) (by linarith)
    set c : ℕ → ℝ → ℝ := fun n u => cg (st (ρ n) (M n) (s n • w n)) (mn (st (ρ n) (M n) (s n • w n))) (u • w n) with hc
    have H' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ 2 * h → |c n u - (u * l n () + u ^ 2 * q n () ())| ≤ ε := fun ε e0 => (H ε e0).mono fun n hn u u0 uR => by
      have := hn (fun _ => u) (fun _ => u0) fun _ => uR
      simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, qf] at this
      have e : (fun x => w n x * u) = u • w n := by ext x; rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [e] at this
      simp only [hc]
      refine (le_of_eq ?_).trans this
      congr 1; ring
    set δ := h₁ / 4 with hd
    have d0 : 0 < δ := by positivity
    have D : ∀ n y, c n (y + δ) + c n (y - δ) - 2 * c n y = lg (st (ρ n) (M n) ((s n + y) • w n)) (δ • w n) + lg (st (ρ n) (M n) ((s n + y) • w n)) (-δ • w n) := fun n y => by
      have a1 := lg_split (hρ n) (M n) (s n • w n) (y • w n) (δ • w n)
      have a2 := lg_split (hρ n) (M n) (s n • w n) (y • w n) (-δ • w n)
      rw [← add_smul, ← add_smul] at a1 a2
      rw [← sub_eq_add_neg] at a2
      simp only [hc]; unfold cg
      rw [lin_smul, lin_smul, lin_smul]; linarith
    rw [Metric.tendsto_atTop']
    intro ε e0
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((H' (δ ^ 2 * ε / 16) (by positivity)).and (sz.eventually_le_const d0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k1, k2⟩ := hN n (le_of_lt hn)
    have sn := s0 n
    have T : ∀ y, δ ≤ y → y + δ ≤ 2 * h → |c n (y + δ) + c n (y - δ) - 2 * c n y - 2 * δ ^ 2 * q n () ()| ≤ δ ^ 2 * ε / 4 := fun y y0 y1 => by
      have b1 := abs_le.1 (k1 (y + δ) (by linarith) y1)
      have b2 := abs_le.1 (k1 (y - δ) (by linarith) (by linarith))
      have b3 := abs_le.1 (k1 y (by linarith) (by linarith))
      rw [abs_le]; constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    have t1 := abs_le.1 (T (h₁ - 2 * δ) (by linarith) (by linarith))
    have t2 := abs_le.1 (T (h + δ) (by linarith) (by linarith))
    rw [D] at t1 t2
    have r1 := (second_diff (hρ n) (h4 n) (h0 n) (w0' n) (x := s n + (h₁ - 2 * δ)) d0.le (by linarith)).1
    have r2 := (second_diff (hρ n) (h4 n) (h0 n) (w0' n) (x := s n + (h + δ)) d0.le (by linarith)).2
    have m1 := mul_le_mul_of_nonneg_left (an n (a := s n + (h₁ - 2 * δ) + δ) (b := h₁) (by linarith) (by linarith)) (sq_nonneg δ)
    have m2 := mul_le_mul_of_nonneg_left (an n (a := h) (b := s n + (h + δ) - δ) (by linarith) (by linarith)) (sq_nonneg δ)
    have m3 := an n p1.le p2.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2 m3)]
    have fin : δ ^ 2 * (vX (ρ n) (M n) (w n) h₁ - vX (ρ n) (M n) (w n) h) ≤ δ ^ 2 * (ε / 2) := by linarith [t1.1, t1.2, t2.1, t2.2]
    exact (le_of_mul_le_mul_left fin (by positivity)).trans_lt (by linarith)
  have B : (∀ h₁ h : ℝ, 0 < h₁ → h₁ < h → Tendsto (fun n => vX (ρ n) (M n) (w n) h₁ - vX (ρ n) (M n) (w n) h) atTop (𝓝 0)) →
      GaussLim (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) := fun r => by
    refine gauss_of_linQuad hρ h4 h0 w0 nn hV ?_
    have z : LinQuad (ι := ι) fun _ _ => 0 := fun J _ _ F B _ _ R _ => ⟨fun _ _ => 0, fun _ _ _ => 0, fun ε e0 => .of_forall fun n u _ _ => by simp [qf, e0.le]⟩
    refine z.trans w (fun _ _ => 0) (fun n => st (ρ n) (M n) ((1:ℝ) • w n)) (1 / 2) 0 fun R ε R0 e0 => ?_
    set η := min (1 / 2) (ε / (4 * ((R + 1) * V + 1))) with hη
    have n0 : 0 < η := lt_min (by norm_num) (by positivity)
    have n1 : η ≤ 1 / 2 := min_le_left _ _
    have n2 : η * R * V + η ^ 2 * V ≤ ε / 4 := by
      have a : η * ((R + 1) * V + 1) ≤ ε / 4 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_; field_simp
      have b : η ^ 2 * V ≤ η * V := mul_le_mul_of_nonneg_right (by nlinarith) V0
      nlinarith
    have t := ((r η (η + R + 2) n0 (by linarith)).const_mul (R ^ 2)).div_const 2
    rw [mul_zero, zero_div] at t
    filter_upwards [t.eventually_le_const (show 0 < ε / 2 by positivity), sz.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)] with n k1 k2 f f0 fR
    have b := near_one (hρ n) (h4 n) (h0 n) (w0' n) (s0 n) n0.le (by linarith) (hV n) f0 fR R0.le
    have v1 := an n (a := η) (b := s n + η) n0.le (by linarith [s0 n])
    have v2 := an n (a := s n + η + R + 1) (b := η + R + 2) (by linarith [s0 n]) (by linarith)
    have v3 := mul_le_mul_of_nonneg_left (sub_le_sub v1 v2) (sq_nonneg R)
    have l0 : lin (fun x => w n x * f x) (fun _ => (0:ℝ)) = 0 := by unfold lin; simp
    rw [l0]
    refine (le_of_eq ?_).trans (b.trans (by linarith))
    congr 1; ring
  have C : GaussLim (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) → AllGauss (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) := fun g κ _ _ F R hF σ hσ μ hμ lim => by
    obtain ⟨S, -, rfl⟩ := g.limit hF hσ lim
    infer_instance
  exact ⟨⟨A, fun r => C (B r)⟩, ⟨fun g => A (C g), B⟩⟩

end DSTriviality.Src
