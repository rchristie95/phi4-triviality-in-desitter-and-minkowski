module

public import DSTriviality.SrcMix

/-!
# Theorem 1 of `notes/transport_notes.md`

If the answer `m(1)` of `X = ∑ w_x φ_x` to a unit source is large, there is a small `δ` such that the model with `(δ/2) X²` added is a mixture over a random uniform source `s`.  With a probability close to one `|s|` is
large, and then all cumulants of order `≥ 3` are small.  `transport_one` is the statement for one system, with explicit bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The choice of the scale.**  `v` is non-increasing and continuous. -/
lemma scale {v m : ℝ → ℝ} (vc : Continuous v) (va : ∀ s t, 0 ≤ s → s ≤ t → v t ≤ v s) (v0 : ∀ s, 0 ≤ s → 0 ≤ v s) (mm : ∀ s t, 0 ≤ s → s ≤ t → m s ≤ m t) (mv : ∀ s, 0 < s → s * v s ≤ m s)
    {b : ℝ} (b1 : 1 ≤ b) (hb : b ^ 2 ≤ m 1) : ∃ κ, b ≤ κ ∧ v (κ / 4) ≤ κ / √b ∧ √b / 4 * κ ≤ m κ := by
  have b0 : 0 < b := by linarith
  set ω := √b with hω
  have w1 : 1 ≤ ω := by rw [hω]; exact Real.one_le_sqrt.2 b1
  have wb : ω * ω = b := Real.mul_self_sqrt b0.le
  have w0 : 0 < ω := by linarith
  have wle : ω ≤ b := by nlinarith
  -- the solution of `ω v(κ/4) = κ`
  have B0 : 0 ≤ ω * v 0 := mul_nonneg w0.le (v0 0 le_rfl)
  obtain ⟨c, hc, e⟩ := intermediate_value_Icc B0 (f := fun κ => κ - ω * v (κ / 4)) (by fun_prop) (show (0:ℝ) ∈ _ from ⟨by simpa using B0, by
    have := mul_le_mul_of_nonneg_left (va 0 (ω * v 0 / 4) le_rfl (by positivity)) w0.le
    linarith⟩)
  have e : ω * v (c / 4) = c := by simp only at e; linarith
  refine ⟨max c b, le_max_right _ _, ?_, ?_⟩
  · rw [le_div_iff₀ w0]
    calc v (max c b / 4) * ω ≤ v (c / 4) * ω := mul_le_mul_of_nonneg_right (va _ _ (by linarith [hc.1]) (by linarith [le_max_left c b])) w0.le
      _ = c := by rw [mul_comm]; exact e
      _ ≤ _ := le_max_left _ _
  · rcases le_total c b with h | h
    · rw [max_eq_right h]
      have := mm 1 b zero_le_one b1
      nlinarith
    · rw [max_eq_left h]
      have c0 : 0 < c := by linarith
      have h1 := mv (c / 4) (by positivity)
      have h2 := mm (c / 4) c (by positivity) (by linarith)
      have h3 : v (c / 4) = c / ω := by rw [eq_div_iff w0.ne', mul_comm]; exact e
      rw [h3] at h1
      refine le_trans ?_ (h1.trans h2)
      rw [show c / 4 * (c / ω) = c / 4 * (c / ω) from rfl]
      have h4 : ω ≤ c / ω := by rw [le_div_iff₀ w0, wb]; exact h
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c / 4)
      linarith

variable {ρ : Measure ℝ} (hρ : Law ρ) (ly : LY.{u} ρ) (h4 : Four ρ) {M : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 < w x)
include hρ h4 h0 w0

/-- The law of the source has little mass near zero. -/
lemma source_large {κ δ : ℝ} (k0 : 0 < κ) (d0 : 0 < δ) (hm : 2 * κ / δ ≤ mX ρ M w κ) : (mixL ρ M w δ).real {s | |s| ≤ κ / 2} ≤ exp (-(κ ^ 2 / (8 * δ))) := by
  have w0' := fun x => (w0 x).le
  refine mixL_tail hρ M w d0 (by positivity) (exp_pos _).le fun s hs => ?_
  have L : MonotoneOn (fun s => log (zs ρ M w s) - s ^ 2 / δ) (Set.Icc 0 κ) := by
    have d : ∀ s, HasDerivAt (fun s => log (zs ρ M w s) - s ^ 2 / δ) (mX ρ M w s - 2 * s / δ) s := fun s => by
      refine ((zs_deriv hρ M w s).sub ((hasDerivAt_pow 2 s).div_const δ)).congr_deriv ?_
      push_cast; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 κ) (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(d s).deriv, sub_nonneg]
    refine le_trans ?_ (mX_ge hρ h4 h0 w0' hs.1.le k0 hs.2.le)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (div_nonneg hs.1.le k0.le))
    field_simp
  have h1 := L ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (show s ≤ s + κ / 2 by linarith)
  have z1 := zs_pos hρ M w s
  have z2 := zs_pos hρ M w (s + κ / 2)
  unfold dn
  rw [← exp_log z1, ← exp_log z2, ← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have h2 : (s + κ / 2) ^ 2 / δ - s ^ 2 / δ - 1 / (2 * δ) * (s + κ / 2) ^ 2 + 1 / (2 * δ) * s ^ 2 = κ ^ 2 / (8 * δ) + s * κ / (2 * δ) := by field_simp; ring
  have h3 : 0 ≤ s * κ / (2 * δ) := div_nonneg (mul_nonneg hs.1 k0.le) (by positivity)
  linarith

include ly
/-- Cumulants in a large uniform source. -/
lemma cum_large {κ s : ℝ} (k0 : 0 < κ) (hs : κ / 2 ≤ |s|) {f : ι → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖cu (st ρ M (s • w)) (fun x => w x * f x) n‖ ≤ n.factorial * (vX ρ M w (κ / 4) / (κ / 4) ^ (n - 2)) := by
  have w0' := fun x => (w0 x).le
  -- positive sources
  have pos : ∀ {s : ℝ}, κ / 2 ≤ s → ∀ {f : ι → ℂ}, (∀ x, ‖f x‖ ≤ 1) → ‖cu (st ρ M (s • w)) (fun x => w x * f x) n‖ ≤ n.factorial * (vX ρ M w (κ / 4) / (κ / 4) ^ (n - 2)) := fun {s} hs {f} hf => by
    have a := theoremA hρ ly h4 h0 w0 (J := fun _ => s) (h := κ / 2) (r := κ / 4) (fun _ => hs) (by positivity) (by linarith) hf hn
    have e : (fun x => w x * s) = s • w := by ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at a
    refine a.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _))
    refine vr_mono hρ h4 h0 (fun x => ?_) (fun x => ?_) (fun x => mul_nonneg (w0' x) (norm_nonneg _)) fun x => mul_le_of_le_one_right (w0' x) (hf x)
    · simp only [Pi.smul_apply, smul_eq_mul]; have := w0' x; positivity
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (w0' x)
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs; exact pos hs hf
  · rw [abs_of_nonpos h] at hs
    have e : s • w = -((-s) • w) := by rw [neg_smul, neg_neg]
    rw [e, cu_neg hρ]
    have := pos hs (f := fun x => -f x) fun x => by rw [norm_neg]; exact hf x
    have e2 : (-fun x => (w x : ℂ) * f x) = fun x => (w x : ℂ) * -f x := by ext x; simp
    rw [e2]; exact this

/-- **Theorem 1 for one system.** -/
theorem transport_one {b : ℝ} (b1 : 1 ≤ b) (hb : b ^ 2 ≤ mX ρ M w 1) : ∃ δ κ : ℝ, 0 < δ ∧ δ ≤ 8 / √b ∧ b ≤ κ ∧ ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ MeasurePreserving (fun s : ℝ => -s) P P ∧
    (∀ f : (ι → ℝ) → ℝ, Tm nsq f → ∫ φ, f φ ∂st ρ (M + δ • Matrix.of fun x y => w x * w y) 0 = ∫ s, (∫ φ, f φ ∂st ρ M (s • w)) ∂P) ∧
    P.real {s | |s| ≤ κ / 2} ≤ exp (-(√b * κ / 64)) ∧
    ∀ s : ℝ, κ / 2 ≤ |s| → ∀ f : ι → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ n : ℕ, 3 ≤ n → ‖cu (st ρ M (s • w)) (fun x => w x * f x) n‖ ≤ n.factorial * 4 ^ (n - 2) / √b := by
  have w0' := fun x => (w0 x).le
  have b0 : 0 < b := by linarith
  obtain ⟨κ, bk, h1, h2⟩ := scale (vX_cont hρ M w) (fun s t => vX_anti hρ h4 h0 w0') (fun s => vX_nonneg hρ h0 w0') (fun s t => mX_mono hρ h0 w0') (fun s => mX_ge_vX hρ h4 h0 w0') b1 hb
  have k0 : 0 < κ := by linarith
  have q0 : 0 < √b := Real.sqrt_pos.2 b0
  have m0 : 0 < mX ρ M w κ := lt_of_lt_of_le (by positivity) h2
  set δ := 2 * κ / mX ρ M w κ with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 8 / √b := by
    rw [hδ, div_le_div_iff₀ m0 q0]; nlinarith
  refine ⟨δ, κ, d0, d1, bk, mixL ρ M w δ, mixL_prob hρ M w d0, mixL_neg hρ M w δ, fun f hf => mix hρ M w d0 hf, ?_, fun s hs f hf n hn => ?_⟩
  · refine (source_large hρ h4 h0 w0 k0 d0 (le_of_eq ?_)).trans (exp_le_exp.2 (neg_le_neg ?_))
    · rw [hδ]; field_simp
    · rw [le_div_iff₀ (by positivity)]
      have : δ * √b ≤ 8 := by rwa [le_div_iff₀ q0] at d1
      calc √b * κ / 64 * (8 * δ) = κ / 8 * (δ * √b) := by ring
        _ ≤ κ / 8 * 8 := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ κ ^ 2 := by nlinarith
  · refine (cum_large hρ ly h4 h0 w0 k0 hs hf (by omega)).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 2 = m + 1 by omega, div_pow, div_div_eq_mul_div]
    have km : 1 ≤ κ ^ m := one_le_pow₀ (by linarith)
    rw [div_le_div_iff₀ (by positivity) q0]
    rw [le_div_iff₀ q0] at h1
    calc vX ρ M w (κ / 4) * 4 ^ (m + 1) * √b = 4 ^ (m + 1) * (vX ρ M w (κ / 4) * √b) := by ring
      _ ≤ 4 ^ (m + 1) * κ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 4 ^ (m + 1) * κ ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [pow_succ]; nlinarith

end DSTriviality.Src
