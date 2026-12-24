module

public import DSTriviality.BrokenC

/-!
# The law of the random source with positive sign (Theorem B of `notes/broken_phase_notes.md`)

`dn` is the density of the random source `s`.  With `V(1) ≤ V`, `δ V ≤ 1/2` and `δ m(1)` large, its logarithm has a maximum at a point `t ≥ δ m(1)/2` (`star`), and on `s > 0` the source is within `O(√δ)` of `t`,
in the strong form that `exp(C |s - t|) - 1` has mean at most `const(C) √δ` (`plus_exp`).
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The integral of `|x| exp(-x²/(8δ))`. -/
lemma abs_gauss {δ c : ℝ} (d0 : 0 < δ) : Integrable (fun s : ℝ => |s - c| * exp (-(1 / (8 * δ)) * (s - c) ^ 2)) ∧ ∫ s : ℝ, |s - c| * exp (-(1 / (8 * δ)) * (s - c) ^ 2) = 8 * δ := by
  have b0 : 0 < 1 / (8 * δ) := by positivity
  constructor
  · have := (integrable_mul_exp_neg_mul_sq b0).norm
    have h : Integrable fun s : ℝ => |s| * exp (-(1 / (8 * δ)) * s ^ 2) := this.congr (ae_of_all _ fun s => by simp only [norm_mul, Real.norm_eq_abs, abs_exp])
    exact h.comp_sub_right c
  · rw [integral_sub_right_eq_self (fun s : ℝ => |s| * exp (-(1 / (8 * δ)) * s ^ 2)) c]
    have e : (fun s : ℝ => |s| * exp (-(1 / (8 * δ)) * s ^ 2)) = fun s => (fun r : ℝ => r * exp (-(1 / (8 * δ)) * r ^ 2)) |s| := by ext s; simp only [sq_abs]
    rw [e, integral_comp_abs (f := fun r : ℝ => r * exp (-(1 / (8 * δ)) * r ^ 2))]
    have h := integral_mul_cexp_neg_mul_sq (b := ((1 / (8 * δ) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact b0)
    have h' : ∫ r : ℝ in Ioi 0, r * exp (-(1 / (8 * δ)) * r ^ 2) = (2 * (1 / (8 * δ)))⁻¹ := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      push_cast
      push_cast at h
      exact h
    rw [h']; field_simp

variable {ρ : Measure ℝ} (hρ : Law ρ) (h4 : Four ρ) {M : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x)
include hρ h4 h0 w0

/-- The maximum of the density. -/
lemma star {δ V : ℝ} (d0 : 0 < δ) (hV : vX ρ M w 1 ≤ V) (dV : δ * V ≤ 1 / 2) (hm : 2 ≤ δ * mX ρ M w 1 / 2) : ∃ t, δ * mX ρ M w 1 / 2 ≤ t ∧ mX ρ M w t = t / δ := by
  set m := mX ρ M w 1
  have mc : Continuous (mX ρ M w) := continuous_iff_continuousAt.2 fun s => (mX_deriv hρ M w s).continuousAt
  have m0 : 0 < m := by
    by_contra c; have := mul_nonpos_of_nonneg_of_nonpos d0.le (not_lt.1 c); linarith
  set a := δ * m / 2
  set b := 2 * δ * m
  have ab : a ≤ b := by simp only [a, b]; nlinarith [mul_pos d0 m0]
  have ga : 0 ≤ mX ρ M w a - a / δ := by
    have := mX_mono hρ h0 w0 zero_le_one (show 1 ≤ a by linarith)
    have e : a / δ = m / 2 := by simp only [a]; field_simp
    rw [e]; linarith
  have gb : mX ρ M w b - b / δ ≤ 0 := by
    have b1 : 1 ≤ b := by linarith
    have an : AntitoneOn (fun s => mX ρ M w s - V * s) (Ici 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => vX ρ M w s - V) (convex_Ici 1) ((mc.sub (by fun_prop)).continuousOn) (fun s _ => ?_) fun s hs => ?_
      · exact (((mX_deriv hρ M w s).sub ((hasDerivAt_id s).const_mul V)).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ici] at hs; have := vX_anti hρ h4 h0 w0 zero_le_one (le_of_lt hs); linarith
    have h1 := an self_mem_Ici (mem_Ici.2 b1) b1
    dsimp only at h1
    have V0 : 0 ≤ V := (vX_nonneg hρ h0 w0 zero_le_one).trans hV
    have e : b / δ = 2 * m := by simp only [b]; field_simp
    have h2 : V * b ≤ m := by simp only [b]; nlinarith
    rw [e]; linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' ab (f := fun s => mX ρ M w s - s / δ) ((mc.sub (by fun_prop)).continuousOn) ⟨gb, ga⟩
  exact ⟨t, ht.1, by dsimp only at e; linarith⟩

section peak
variable {δ V t : ℝ} (d0 : 0 < δ) (hV : vX ρ M w 1 ≤ V) (dV : δ * V ≤ 1 / 2) (t2 : 2 ≤ t) (ht : mX ρ M w t = t / δ)
include d0 hV dV t2 ht

omit h4 h0 w0 hV dV t2 ht in
/-- The logarithm of the density. -/
lemma dn_exp (s : ℝ) : dn ρ M w δ s = exp (-(1 / (2 * δ)) * s ^ 2 + log (zs ρ M w s)) ∧ HasDerivAt (fun s => -(1 / (2 * δ)) * s ^ 2 + log (zs ρ M w s)) (mX ρ M w s - s / δ) s := by
  constructor
  · unfold dn; rw [exp_add, exp_log (zs_pos hρ M w s)]
  · refine ((((hasDerivAt_id s).pow 2).const_mul (-(1 / (2 * δ)))).add (zs_deriv hρ M w s)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat]; field_simp; ring

/-- Bounds on the density. -/
lemma dn_bounds : (∀ s, 1 ≤ s → dn ρ M w δ s ≤ dn ρ M w δ t * exp (-(1 / (4 * δ)) * (s - t) ^ 2)) ∧ (∀ s, 0 ≤ s → dn ρ M w δ t * exp (-(1 / (2 * δ)) * (s - t) ^ 2) ≤ dn ρ M w δ s) ∧
    ∀ s ∈ Icc (0:ℝ) 1, dn ρ M w δ s ≤ dn ρ M w δ 1 := by
  set u : ℝ → ℝ := fun s => -(1 / (2 * δ)) * s ^ 2 + log (zs ρ M w s) with hu
  have ud := fun s => (dn_exp hρ (M := M) (w := w) d0 s).2
  have t0 : 0 < t := by linarith
  have V' : V ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have qd : ∀ c s : ℝ, HasDerivAt (fun s => u s + c * (s - t) ^ 2) (mX ρ M w s - s / δ + 2 * c * (s - t)) s := fun c s => by
    refine ((ud s).add ((((hasDerivAt_id s).sub_const t).pow 2).const_mul c)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat]; ring
  have an : AntitoneOn (fun s => mX ρ M w s - V * s) (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => vX ρ M w s - V) (convex_Ici 1) (fun s _ => ((mX_deriv hρ M w s).sub ((hasDerivAt_id s).const_mul V)).continuousAt.continuousWithinAt) (fun s _ => ?_) fun s hs => ?_
    · exact (((mX_deriv hρ M w s).sub ((hasDerivAt_id s).const_mul V)).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Ici] at hs; have := vX_anti hρ h4 h0 w0 zero_le_one (le_of_lt hs); linarith
  have sd : ∀ s : ℝ, s / δ = t / δ + (s - t) * (1 / δ) := fun s => by field_simp; ring
  have h2 : 1 / δ = 2 * (1 / (2 * δ)) := by field_simp
  have h3 : 1 / (2 * δ) = 2 * (1 / (4 * δ)) := by field_simp; norm_num
  have two : (1:ℝ) ≤ t := by linarith
  refine ⟨fun s s1 => ?_, fun s s0 => ?_, fun s hs => ?_⟩
  · have key : u s + 1 / (4 * δ) * (s - t) ^ 2 ≤ u t + 1 / (4 * δ) * (t - t) ^ 2 := by
      rcases le_total s t with st | st
      · refine monotoneOn_of_hasDerivWithinAt_nonneg (f := fun s => u s + 1 / (4 * δ) * (s - t) ^ 2) (convex_Icc 1 t) (fun s _ => (qd _ s).continuousAt.continuousWithinAt) (fun s _ => (qd _ s).hasDerivWithinAt) (fun s hs => ?_) ⟨s1, st⟩ ⟨two, le_rfl⟩ st
        rw [interior_Icc] at hs
        have := an (mem_Ici.2 hs.1.le) (mem_Ici.2 two) hs.2.le
        dsimp only at this
        rw [sd s]; rw [ht] at this
        have v := mul_le_mul_of_nonneg_right V' (sub_nonneg.2 hs.2.le)
        rw [h3] at v; rw [h2, h3]
        linarith
      · refine antitoneOn_of_hasDerivWithinAt_nonpos (f := fun s => u s + 1 / (4 * δ) * (s - t) ^ 2) (convex_Ici t) (fun s _ => (qd _ s).continuousAt.continuousWithinAt) (fun s _ => (qd _ s).hasDerivWithinAt) (fun s hs => ?_) (mem_Ici.2 le_rfl) (mem_Ici.2 st) st
        rw [interior_Ici] at hs
        have hs' : t ≤ s := le_of_lt hs
        have := an (mem_Ici.2 two) (mem_Ici.2 (two.trans hs')) hs'
        dsimp only at this
        rw [sd s]; rw [ht] at this
        nlinarith [mul_le_mul_of_nonneg_right V' (sub_nonneg.2 hs')]
    rw [(dn_exp hρ d0 s).1, (dn_exp hρ d0 t).1, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [sub_self] at key
    simp only [hu] at key; linarith
  · have key : u t + 1 / (2 * δ) * (t - t) ^ 2 ≤ u s + 1 / (2 * δ) * (s - t) ^ 2 := by
      rcases le_total s t with st | st
      · refine antitoneOn_of_hasDerivWithinAt_nonpos (f := fun s => u s + 1 / (2 * δ) * (s - t) ^ 2) (convex_Icc 0 t) (fun s _ => (qd _ s).continuousAt.continuousWithinAt) (fun s _ => (qd _ s).hasDerivWithinAt) (fun s hs => ?_) ⟨s0, st⟩ ⟨t0.le, le_rfl⟩ st
        rw [interior_Icc] at hs
        have := mX_mono hρ h0 w0 hs.1.le hs.2.le
        rw [sd s, h2]; rw [ht] at this; linarith
      · refine monotoneOn_of_hasDerivWithinAt_nonneg (f := fun s => u s + 1 / (2 * δ) * (s - t) ^ 2) (convex_Ici t) (fun s _ => (qd _ s).continuousAt.continuousWithinAt) (fun s _ => (qd _ s).hasDerivWithinAt) (fun s hs => ?_) (mem_Ici.2 le_rfl) (mem_Ici.2 st) st
        rw [interior_Ici] at hs
        have := mX_mono hρ h0 w0 t0.le (le_of_lt hs)
        rw [sd s, h2]; rw [ht] at this; linarith
    rw [(dn_exp hρ d0 s).1, (dn_exp hρ d0 t).1, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [sub_self] at key
    simp only [hu] at key; linarith
  · rw [(dn_exp hρ d0 s).1, (dn_exp hρ d0 1).1]
    refine exp_le_exp.2 ?_
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun s _ => (ud s).continuousAt.continuousWithinAt) (fun s _ => (ud s).hasDerivWithinAt) (fun s hs => ?_) hs ⟨zero_le_one, le_rfl⟩ hs.2
    rw [interior_Icc] at hs
    have := mX_ge hρ h4 h0 w0 hs.1.le t0 (hs.2.le.trans two)
    rw [ht] at this
    have e : s / t * (t / δ) = s / δ := by field_simp
    rw [e] at this; linarith

/-- **On `s > 0` the source is close to `t`.** -/
theorem plus_exp (d1 : δ ≤ 1) {C : ℝ} (C0 : 0 ≤ C) : IntegrableOn (fun s => (exp (C * |s - t|) - 1) * dn ρ M w δ s) (Ioi 0) ∧
    ∫ s in Ioi 0, (exp (C * |s - t|) - 1) * dn ρ M w δ s ≤ (8 * C * exp (2 * C ^ 2) + 8 * exp (8 * C ^ 2)) * √δ * ∫ s in Ioi 0, dn ρ M w δ s := by
  obtain ⟨B1, B2, B3⟩ := dn_bounds hρ h4 h0 w0 d0 hV dV t2 ht
  set D := dn ρ M w δ t with hD
  have D0 : 0 < D := dn_pos hρ M w δ t
  have dc := dn_cont hρ M w δ
  have di := dn_int hρ M w d0
  obtain ⟨g1, g2⟩ := abs_gauss (c := t) d0
  set F : ℝ → ℝ := fun s => D * (C * exp (2 * C ^ 2)) * (|s - t| * exp (-(1 / (8 * δ)) * (s - t) ^ 2)) + (Ioo (0:ℝ) 1).indicator (fun _ => D * (8 * δ * exp (8 * C ^ 2))) s with hF
  have i2 : Integrable ((Ioo (0:ℝ) 1).indicator fun _ => D * (8 * δ * exp (8 * C ^ 2))) := (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have Fi : Integrable F := (g1.const_mul _).add i2
  have F0 : ∀ s, 0 ≤ F s := fun s => add_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
  have nn : ∀ s, 0 ≤ (exp (C * |s - t|) - 1) * dn ρ M w δ s := fun s => mul_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) (dn_pos hρ M w δ s).le
  have amgm : ∀ x c : ℝ, 0 < c → C * x ≤ x ^ 2 / (4 * c * δ) + c * C ^ 2 * δ := fun x c c0 => by
    have : 0 ≤ (x - 2 * c * C * δ) ^ 2 / (4 * c * δ) := by positivity
    have e : (x - 2 * c * C * δ) ^ 2 / (4 * c * δ) = x ^ 2 / (4 * c * δ) - C * x + c * C ^ 2 * δ := by field_simp; ring
    linarith
  have bd : ∀ s ∈ Ioi (0:ℝ), (exp (C * |s - t|) - 1) * dn ρ M w δ s ≤ F s := fun s hs => by
    have hs : 0 < s := hs
    rcases lt_or_ge s 1 with s1 | s1
    · have m : s ∈ Ioo (0:ℝ) 1 := ⟨hs, s1⟩
      simp only [hF, indicator_of_mem m]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have a1 : exp (C * |s - t|) - 1 ≤ exp (C * t) := by
        have : |s - t| ≤ t := by rw [abs_le]; constructor <;> linarith
        have := exp_le_exp.2 (mul_le_mul_of_nonneg_left this C0); linarith
      have a2 := (B3 s ⟨hs.le, s1.le⟩).trans (B1 1 le_rfl)
      refine (mul_le_mul a1 a2 (dn_pos hρ M w δ s).le (exp_pos _).le).trans ?_
      rw [show exp (C * t) * (D * exp (-(1 / (4 * δ)) * (1 - t) ^ 2)) = D * (exp (C * t) * exp (-(1 / (4 * δ)) * (1 - t) ^ 2)) by ring, ← exp_add]
      refine mul_le_mul_of_nonneg_left ?_ D0.le
      have a3 : C * t + -(1 / (4 * δ)) * (1 - t) ^ 2 ≤ -(t ^ 2 / (32 * δ)) + 8 * C ^ 2 := by
        have b1 := amgm t 8 (by norm_num)
        have b2 : t ^ 2 / (16 * δ) ≤ 1 / (4 * δ) * (1 - t) ^ 2 := by
          rw [div_le_iff₀ (by positivity), show 1 / (4 * δ) * (1 - t) ^ 2 * (16 * δ) = 4 * (1 - t) ^ 2 by field_simp; ring]; nlinarith
        have b3 : t ^ 2 / (16 * δ) = 2 * (t ^ 2 / (32 * δ)) := by field_simp; norm_num
        have b4 : 8 * C ^ 2 * δ ≤ 8 * C ^ 2 := mul_le_of_le_one_right (by positivity) d1
        rw [show 4 * 8 * δ = 32 * δ by ring] at b1
        linarith
      refine (exp_le_exp.2 a3).trans ?_
      rw [exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have p : 0 < t ^ 2 / (32 * δ) := by positivity
      rw [exp_neg]
      have h1 : t ^ 2 / (32 * δ) ≤ exp (t ^ 2 / (32 * δ)) := by have := add_one_le_exp (t ^ 2 / (32 * δ)); linarith
      refine (inv_anti₀ p h1).trans ?_
      rw [inv_div, div_le_iff₀ (by positivity)]
      have t4 : 4 ≤ t ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ 8 * δ); linarith
    · have m : s ∉ Ioo (0:ℝ) 1 := fun h => absurd h.2 (not_lt.2 s1)
      simp only [hF, indicator_of_notMem m, add_zero]
      set x := |s - t| with hx
      have x0 : 0 ≤ x := abs_nonneg _
      have xs : (s - t) ^ 2 = x ^ 2 := (sq_abs _).symm
      have a1 : exp (C * x) - 1 ≤ C * x * exp (C * x) := by
        have := add_one_le_exp (-(C * x))
        have e : exp (-(C * x)) * exp (C * x) = 1 := by rw [← exp_add]; simp
        nlinarith [mul_le_mul_of_nonneg_right this (exp_pos (C * x)).le]
      have a2 := B1 s s1
      rw [xs] at a2 ⊢
      refine (mul_le_mul a1 a2 (dn_pos hρ M w δ s).le (by positivity)).trans ?_
      rw [show C * x * exp (C * x) * (D * exp (-(1 / (4 * δ)) * x ^ 2)) = D * C * x * (exp (C * x) * exp (-(1 / (4 * δ)) * x ^ 2)) by ring,
        show D * (C * exp (2 * C ^ 2)) * (x * exp (-(1 / (8 * δ)) * x ^ 2)) = D * C * x * (exp (2 * C ^ 2) * exp (-(1 / (8 * δ)) * x ^ 2)) by ring, ← exp_add, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have b1 := amgm x 2 (by norm_num)
      have b2 : x ^ 2 / (4 * 2 * δ) = 1 / (8 * δ) * x ^ 2 := by field_simp; ring
      have b3 : 1 / (4 * δ) * x ^ 2 = 2 * (1 / (8 * δ) * x ^ 2) := by field_simp; ring
      have b4 : 2 * C ^ 2 * δ ≤ 2 * C ^ 2 := mul_le_of_le_one_right (by positivity) d1
      linarith
  have Li : IntegrableOn (fun s => (exp (C * |s - t|) - 1) * dn ρ M w δ s) (Ioi 0) := by
    refine Integrable.mono' Fi.integrableOn (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (nn s)]; exact bd s hs
  refine ⟨Li, ?_⟩
  have up : ∫ s in Ioi 0, (exp (C * |s - t|) - 1) * dn ρ M w δ s ≤ D * δ * (8 * C * exp (2 * C ^ 2) + 8 * exp (8 * C ^ 2)) := by
    refine (setIntegral_mono_on Li Fi.integrableOn measurableSet_Ioi bd).trans ((setIntegral_le_integral Fi (ae_of_all _ F0)).trans_eq ?_)
    simp only [hF]
    rw [integral_add (g1.const_mul _) i2, integral_const_mul, g2, integral_indicator measurableSet_Ioo, setIntegral_const]
    simp; ring
  have q0 : 0 < √δ := Real.sqrt_pos.2 d0
  have qq : √δ * √δ = δ := Real.mul_self_sqrt d0.le
  have q1 : √δ ≤ 1 := Real.sqrt_le_one.2 d1
  have lo : D * √δ ≤ ∫ s in Ioi 0, dn ρ M w δ s := by
    have sub : Icc (t - √δ) (t + √δ) ⊆ Ioi 0 := fun s hs => by have := hs.1; rw [mem_Ioi]; linarith
    refine le_trans ?_ (setIntegral_mono_set di.integrableOn (ae_of_all _ fun s => (dn_pos hρ M w δ s).le) (ae_of_all _ sub))
    have : ∫ _ in Icc (t - √δ) (t + √δ), D * exp (-(1 / 2)) ≤ ∫ s in Icc (t - √δ) (t + √δ), dn ρ M w δ s := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) di.integrableOn measurableSet_Icc fun s hs => ?_
      refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) D0.le) (B2 s (le_of_lt (sub hs)))
      have : (s - t) ^ 2 ≤ δ := by
        rw [← qq, ← sq, sq_le_sq, abs_of_pos q0, abs_le]; constructor <;> linarith [hs.1, hs.2]
      have e : 1 / (2 * δ) * δ = 1 / 2 := by field_simp
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (2 * δ))
      linarith
    refine le_trans ?_ this
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have := add_one_le_exp (-(1 / 2 : ℝ))
    nlinarith [mul_pos D0 q0]
  refine up.trans ?_
  have K0 : 0 ≤ 8 * C * exp (2 * C ^ 2) + 8 * exp (8 * C ^ 2) := by positivity
  calc D * δ * (8 * C * exp (2 * C ^ 2) + 8 * exp (8 * C ^ 2)) = (8 * C * exp (2 * C ^ 2) + 8 * exp (8 * C ^ 2)) * √δ * (D * √δ) := by rw [← qq]; rw [Real.sqrt_mul_self q0.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)

end peak

end DSTriviality.Src
