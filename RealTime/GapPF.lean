import DSTriviality.StatementSphereFull
import DSTriviality.BridgeAdS
import DSTriviality.SphOffset
import DSTriviality.ModeInf

/-!
# The lowest mode is unique

`pf_unique`: a positive symmetric kernel has at most one non-negative eigenfunction with a given positive norm in `ℓ²(m)`; the eigenvalue is not assumed to be the same, nor the largest.
`lowInf_unique`: so the infinite lattice has at most one lowest mode.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

section pf
variable {ι : Type*} {m : ι → ℝ} (m0 : ∀ x, 0 < m x) {K : ι → ι → ℝ} (K0 : ∀ x y, 0 < K x y) (Ks : ∀ x y, K x y = K y x)
include m0 K0

lemma pf_pos {u : ι → ℝ} {τ V : ℝ} (V0 : 0 < V) (u0 : ∀ x, 0 ≤ u x) (nu : HasSum (fun x => m x * u x ^ 2) V) (eu : ∀ x, HasSum (fun z => m z * (K x z * u z)) (τ * u x)) :
    0 < τ ∧ ∀ x, 0 < u x := by
  obtain ⟨y, hy⟩ : ∃ y, u y ≠ 0 := by
    by_contra! h
    have e : (fun x => m x * u x ^ 2) = fun _ => 0 := funext fun x => by rw [h x]; ring
    rw [e] at nu
    exact V0.ne' (nu.unique hasSum_zero)
  have y0 : 0 < u y := (u0 y).lt_of_ne' hy
  have p : ∀ x, 0 < τ * u x := fun x => by
    have a := le_hasSum (eu x) y fun z _ => mul_nonneg (m0 z).le (mul_nonneg (K0 x z).le (u0 z))
    exact (mul_pos (m0 y) (mul_pos (K0 x y) y0)).trans_le a
  have t0 : 0 < τ := pos_of_mul_pos_left (p y) y0.le
  exact ⟨t0, fun x => pos_of_mul_pos_right (p x) t0.le⟩

include Ks in
/-- Symmetry, for non-negative functions. -/
lemma pf_symm {u w : ι → ℝ} {U W : ι → ℝ} (u0 : ∀ x, 0 ≤ u x) (w0 : ∀ x, 0 ≤ w x) (eu : ∀ x, HasSum (fun z => m z * (K x z * u z)) (U x)) (ew : ∀ x, HasSum (fun z => m z * (K x z * w z)) (W x)) :
    ∑' x, ENNReal.ofReal (m x * (w x * U x)) = ∑' x, ENNReal.ofReal (m x * (u x * W x)) := by
  have e : ∀ {u w U : ι → ℝ}, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ w x) → (∀ x, HasSum (fun z => m z * (K x z * u z)) (U x)) → ∀ x, ENNReal.ofReal (m x * (w x * U x)) = ∑' z, ENNReal.ofReal (m x * w x * (m z * (K x z * u z))) := fun {u w U} u0 w0 eu x => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (mul_nonneg (m0 x).le (w0 x)) (mul_nonneg (m0 z).le (mul_nonneg (K0 x z).le (u0 z)))) ((eu x).summable.mul_left _), tsum_mul_left, (eu x).tsum_eq, mul_assoc]
  rw [tsum_congr (e u0 w0 eu), tsum_congr (e w0 u0 ew), _root_.tsum_comm]
  refine tsum_congr fun z => tsum_congr fun x => ?_
  congr 1; rw [Ks x z]; ring

include Ks in
theorem pf_unique {u w : ι → ℝ} {τ σ V : ℝ} (V0 : 0 < V) (u0 : ∀ x, 0 ≤ u x) (w0 : ∀ x, 0 ≤ w x) (nu : HasSum (fun x => m x * u x ^ 2) V) (nw : HasSum (fun x => m x * w x ^ 2) V)
    (eu : ∀ x, HasSum (fun z => m z * (K x z * u z)) (τ * u x)) (ew : ∀ x, HasSum (fun z => m z * (K x z * w z)) (σ * w x)) : u = w ∧ τ = σ := by
  obtain ⟨t0, up⟩ := pf_pos m0 K0 V0 u0 nu eu
  obtain ⟨s0, wp⟩ := pf_pos m0 K0 V0 w0 nw ew
  obtain ⟨y⟩ : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.1 h
    exact V0.ne' (nu.unique hasSum_empty)
  -- products are summable
  have sm : ∀ {f g : ι → ℝ}, Summable (fun x => m x * f x ^ 2) → Summable (fun x => m x * g x ^ 2) → Summable fun x => m x * (f x * g x) := fun {f g} hf hg => by
    refine Summable.of_norm_bounded (hf.add hg) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (m0 x), ← mul_add]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (m0 x).le <;> nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]
  have uw := sm nu.summable nw.summable
  have uw0 : ∀ x, 0 ≤ m x * (u x * w x) := fun x => mul_nonneg (m0 x).le (mul_nonneg (u0 x) (w0 x))
  have I0 : 0 < ∑' x, m x * (u x * w x) := uw.tsum_pos uw0 y (mul_pos (m0 y) (mul_pos (up y) (wp y)))
  have eq : τ = σ := by
    have h := pf_symm m0 K0 Ks u0 w0 eu ew
    have a : ∀ (c : ℝ) x, 0 ≤ c → 0 ≤ c * (m x * (u x * w x)) := fun c x hc => mul_nonneg hc (uw0 x)
    have e1 : ∀ x, m x * (w x * (τ * u x)) = τ * (m x * (u x * w x)) := fun x => by ring
    have e2 : ∀ x, m x * (u x * (σ * w x)) = σ * (m x * (u x * w x)) := fun x => by ring
    simp only [e1, e2] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => a τ x t0.le) (uw.mul_left _), ← ENNReal.ofReal_tsum_of_nonneg (fun x => a σ x s0.le) (uw.mul_left _), tsum_mul_left, tsum_mul_left,
      ENNReal.ofReal_eq_ofReal_iff (mul_nonneg t0.le I0.le) (mul_nonneg s0.le I0.le)] at h
    exact mul_right_cancel₀ I0.ne' h
  refine ⟨?_, eq⟩
  subst eq
  -- the difference and its absolute value
  set f : ι → ℝ := fun x => w x - u x with hf
  have ef : ∀ x, HasSum (fun z => m z * (K x z * f z)) (τ * f x) := fun x => by
    have := (ew x).sub (eu x)
    have e : τ * w x - τ * u x = τ * f x := by rw [hf]; ring
    rw [e] at this
    exact this.congr_fun fun z => by rw [hf]; ring
  have sf : Summable fun x => m x * f x ^ 2 := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (m0 x).le (sq_nonneg _)) (fun x => ?_) (nw.summable.add nu.summable |>.mul_left 2)
    rw [hf]; nlinarith [m0 x, sq_nonneg (w x + u x), mul_nonneg (m0 x).le (sq_nonneg (w x + u x))]
  have saf : Summable fun x => m x * |f x| ^ 2 := by simpa only [sq_abs] using sf
  have abs_s : ∀ x, Summable fun z => m z * (K x z * |f z|) := fun x => by
    refine (ef x).summable.abs.congr fun z => ?_
    rw [abs_mul, abs_mul, abs_of_pos (m0 z), abs_of_pos (K0 x z)]
  have ge : ∀ x, τ * |f x| ≤ ∑' z, m z * (K x z * |f z|) := fun x => by
    have h := norm_tsum_le_tsum_norm (f := fun z => m z * (K x z * f z)) (ef x).summable.abs
    rw [(ef x).tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_pos t0] at h
    refine h.trans_eq (tsum_congr fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (m0 z), abs_of_pos (K0 x z)]
  have all : ∀ x, τ * |f x| = ∑' z, m z * (K x z * |f z|) := by
    have h := pf_symm m0 K0 Ks (u := fun x => |f x|) (w := u) (fun x => abs_nonneg _) u0 (fun x => (abs_s x).hasSum) eu
    have s1 := (sm saf nu.summable).mul_left τ
    have e1 : ∀ x, m x * (|f x| * (τ * u x)) = τ * (m x * (|f x| * u x)) := fun x => by ring
    simp only [e1] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg t0.le (mul_nonneg (m0 x).le (mul_nonneg (abs_nonneg _) (u0 x)))) s1] at h
    have nn : ∀ x, 0 ≤ m x * (u x * ∑' z, m z * (K x z * |f z|)) := fun x => mul_nonneg (m0 x).le (mul_nonneg (u0 x) ((mul_nonneg t0.le (abs_nonneg _)).trans (ge x)))
    have s2 : Summable fun x => m x * (u x * ∑' z, m z * (K x z * |f z|)) := by
      have := ENNReal.summable_toReal (h.trans_ne ENNReal.ofReal_ne_top)
      exact this.congr fun x => ENNReal.toReal_ofReal (nn x)
    rw [← ENNReal.ofReal_tsum_of_nonneg nn s2, ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg nn) (tsum_nonneg fun x => mul_nonneg t0.le (mul_nonneg (m0 x).le (mul_nonneg (abs_nonneg _) (u0 x))))] at h
    have d0 : ∀ x, 0 ≤ m x * (u x * ∑' z, m z * (K x z * |f z|)) - τ * (m x * (|f x| * u x)) := fun x => by
      have := mul_le_mul_of_nonneg_left (ge x) (mul_pos (m0 x) (up x)).le
      nlinarith
    have z : HasSum (fun x => m x * (u x * ∑' z, m z * (K x z * |f z|)) - τ * (m x * (|f x| * u x))) 0 := by
      have := s2.hasSum.sub s1.hasSum
      rwa [h, sub_self] at this
    intro x
    have zx := congrFun ((hasSum_zero_iff_of_nonneg d0).1 z) x
    simp only [Pi.zero_apply] at zx
    have : m x * u x * (∑' z, m z * (K x z * |f z|) - τ * |f x|) = 0 := by rw [← zx]; ring
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_pos (m0 x) (up x)).ne')).symm
  -- so `f` has one sign
  have sgn : (∀ x, 0 ≤ f x) ∨ ∀ x, f x ≤ 0 := by
    have A : ∀ s : ℝ, (s * f y = |f y| ∧ ∀ x, s * f x ≤ |f x|) → ∀ x, s * f x = |f x| := fun s ⟨h1, h2⟩ => by
      have hs : HasSum (fun z => m z * (K y z * |f z|) - s * (m z * (K y z * f z))) 0 := by
        have := (abs_s y).hasSum.sub ((ef y).mul_left s)
        rwa [← all y, ← h1, show τ * (s * f y) - s * (τ * f y) = 0 by ring] at this
      have nn : ∀ z, 0 ≤ m z * (K y z * |f z|) - s * (m z * (K y z * f z)) := fun z => by
        have := mul_le_mul_of_nonneg_left (h2 z) (mul_pos (m0 z) (K0 y z)).le
        nlinarith
      intro x
      have zx := congrFun ((hasSum_zero_iff_of_nonneg nn).1 hs) x
      simp only [Pi.zero_apply] at zx
      have : m x * K y x * (|f x| - s * f x) = 0 := by rw [← zx]; ring
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_pos (m0 x) (K0 y x)).ne')).symm
    rcases le_total 0 (f y) with h | h
    · left; intro x
      have := A 1 ⟨by rw [one_mul, abs_of_nonneg h], fun x => by rw [one_mul]; exact le_abs_self _⟩ x
      rw [one_mul] at this; rw [this]; exact abs_nonneg _
    · right; intro x
      have := A (-1) ⟨by rw [neg_one_mul, abs_of_nonpos h], fun x => by rw [neg_one_mul]; exact neg_le_abs _⟩ x
      have := abs_nonneg (f x); linarith
  -- equal norms
  have last : ∀ {u w : ι → ℝ}, (∀ x, 0 ≤ u x) → (∀ x, 0 < w x) → HasSum (fun x => m x * u x ^ 2) V → HasSum (fun x => m x * w x ^ 2) V → (∀ x, u x ≤ w x) → u = w := fun {u w} u0 wp nu nw h => by
    have z := nw.sub nu
    rw [sub_self] at z
    funext x
    have zx := congrFun ((hasSum_zero_iff_of_nonneg fun x => by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u0 x) (h x) 2) (m0 x).le
      linarith).1 z) x
    simp only [Pi.zero_apply] at zx
    have : m x * (w x - u x) * (w x + u x) = 0 := by rw [← zx]; ring
    have := (mul_eq_zero.1 this).resolve_right (by have := wp x; have := u0 x; linarith)
    have := (mul_eq_zero.1 this).resolve_left (m0 x).ne'
    linarith
  rcases sgn with h | h
  · exact last u0 wp nu nw fun x => by have : 0 ≤ w x - u x := h x; linarith
  · exact (last w0 up nw nu fun x => by have : w x - u x ≤ 0 := h x; linarith).symm

end pf

open FlatTriviality DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS

lemma lowI_symm (l b J a : ℝ) (x y : Site) : lowI l b J a x y = lowI l b J a y x := by
  unfold lowI lowK; simp only [mul_comm]

/-- The two-point function is positive. -/
lemma lowI_pos {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (conv : ∀ x y : Site, Tendsto (fun Λ : Finset Site => lowK l b J a Λ x y) atTop (𝓝 (lowI l b J a x y))) (x y : Site) : 0 < lowI l b J a x y := by
  have l1 := (conv x y).comp cube_top
  have J0' : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  have f := fin_phi hl (2 * b)
  have l2 := gV_lim (J := J.toNNReal) (nphi_law hl) (f _) (V := zb) (fun _ => subset_rfl) x y
  have c0 : 0 < √J / (a * cf a x) * (√J / (a * cf a y)) := by have := cf_pos a x; have := cf_pos a y; have := Real.sqrt_pos.2 J0; positivity
  have l3 := l2.const_mul (√J / (a * cf a x) * (√J / (a * cf a y)))
  have e : lowI l b J a x y = _ := tendsto_nhds_unique l1 (l3.congr' ?_)
  · rw [e]
    exact mul_pos c0 (ENNReal.toReal_pos (phi_pos hl (2 * b) J0' _).ne' (f _ _))
  · filter_upwards [eventually_ge_atTop (max (nrm x) (nrm y))] with n hn
    have hx : x ∈ zb n := mem_zb.2 ((le_max_left _ _).trans hn)
    have hy : y ∈ zb n := mem_zb.2 ((le_max_right _ _).trans hn)
    simp only [Function.comp_apply]
    have s : siteK J a 2 = cp J.toNNReal (0, 0) a := by
      ext x y
      have := siteK_cp J.toNNReal 0 a x y
      rwa [sub_zero, Real.coe_toNNReal _ J0.le] at this
    unfold lowK
    rw [← (good_phi hl b).same.1, s]
    have g : gibbsK (nphi l (2 * b)) (cp J.toNNReal (0, 0) a) (cube n) (fun φ => chiL J a φ x * chiL J a φ y) = √J / (a * cf a x) * (√J / (a * cf a y)) * gibbsK (nphi l (2 * b)) (cp J.toNNReal (0, 0) a) (cube n) fun φ => φ x * φ y := by
      unfold gibbsK
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      unfold chiL
      ring
    rw [g]
    congr 1
    unfold Spin.gV Spin.G
    rw [dite_eq_left ⟨hx, hy⟩, ← gibbsK_ev]
    have r : (fun x y : zb n => fl J.toNNReal x y) = fun x y : zb n => cp J.toNNReal (0, 0) a x y := by
      ext u v; exact (by simp [cp, Spin.cpl, fl] : fl J.toNNReal (u : Z4) v = cp J.toNNReal (0, 0) a u v)
    rw [r]
    refine congrArg (Spin.ev (nphi l (2 * b)) fun x y : zb n => cp J.toNNReal (0, 0) a x y) ?_
    ext φ
    change φ ⟨x, hx⟩ * φ ⟨y, hy⟩ = (if h : x ∈ zb n then φ ⟨x, h⟩ else 0) * if h : y ∈ zb n then φ ⟨y, h⟩ else 0
    simp only [hx, hy, dite_true]

/-- **There is at most one lowest mode on the infinite lattice**, for every `l > 0`, `J > 0`, `a > 0`. -/
theorem lowInf_unique {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) {u w : Site → ℝ} {τ σ : ℝ} (hu : IsLowInf l b J a u τ) (hw : IsLowInf l b J a w σ) : u = w ∧ τ = σ := by
  have m0 : ∀ x, 0 < vS a x := fun x => by have := cf_pos a x; unfold vS; positivity
  exact pf_unique m0 (lowI_pos hl J0 a0 hu.conv) (lowI_symm l b J a) (hu.vol.tsum_pos (fun x => (m0 x).le) 0 (m0 0)) hu.nonneg hw.nonneg hu.norm hw.norm hu.eigen hw.eigen

end RealTime.Gap
