import RealTime.DsMThTail
import RealTime.DsMThGamma

/-!
# The late-time asymptotics for test functions

`tail_bd`: the limit at real times, from the limit inside the strip and the uniform approach to the boundary (`Wz_near`).  `ov_chart`, `ov_time`, `ov_pos`: the overlaps with the functions
`(X₄ ± X₀)^(-Δ)`.  `particle_tail`: for every realisation and every observer.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ}

/-- The constant. -/
noncomputable def CL (k : ℝ) : ℝ := C3 * cJ k * 2 ^ (3 / 2 - k)

/-- The constant in closed form. -/
theorem CL_eq {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) : CL k = Real.Gamma k * Real.Gamma (3 / 2 - k) / (4 * Real.pi ^ (5 / 2 : ℝ)) := by
  have pi0 := Real.pi_pos
  have b := (beta_line (p := (k : ℂ)) (q := ((3 / 2 - k : ℝ) : ℂ)) (by simpa using k0) (by rw [ofReal_re]; linarith)).2
  have s : (k : ℂ) + ((3 / 2 - k : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have e : ∀ u : ℝ, cexp ((k : ℂ) * u) * ((1 + Real.exp u : ℝ) : ℂ) ^ (-((k : ℂ) + ((3 / 2 - k : ℝ) : ℂ))) = ((Real.exp (k * u) * (1 + Real.exp u) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := fun u => by
    rw [s, ofReal_mul, ofReal_exp, ofReal_cpow (by positivity)]; push_cast; rfl
  simp only [e] at b
  rw [s, integral_complex_ofReal, gam32, Gamma_ofReal, Gamma_ofReal, ← ofReal_mul, ← ofReal_div] at b
  have b' := ofReal_injective b
  have c : cJ k = 2 ^ k * (Real.Gamma k * Real.Gamma (3 / 2 - k) / (√Real.pi / 2)) := by
    rw [← b', cJ, ← integral_add_right_eq_self _ (Real.log 2), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [mul_add, Real.exp_add, Real.exp_add, Real.exp_log two_pos, show Real.exp (k * Real.log 2) = 2 ^ k by rw [Real.rpow_def_of_pos two_pos, mul_comm], show Real.exp u * 2 / 2 + 1 = 1 + Real.exp u by ring]; ring
  have t : (2 : ℝ) ^ k * 2 ^ (3 / 2 - k) = 2 * √2 := by
    rw [← Real.rpow_add two_pos, show k + (3 / 2 - k) = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have p : Real.pi ^ (5 / 2 : ℝ) = Real.pi ^ 2 * √Real.pi := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add pi0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have q0 := Real.sqrt_pos.2 pi0
  have q2 : 0 < √(2 : ℝ) := by positivity
  rw [CL, c, p, show C3 * (2 ^ k * (Real.Gamma k * Real.Gamma (3 / 2 - k) / (√Real.pi / 2))) * 2 ^ (3 / 2 - k) = C3 * (2 ^ k * 2 ^ (3 / 2 - k)) * (Real.Gamma k * Real.Gamma (3 / 2 - k) / (√Real.pi / 2)) by ring, t, C3]
  field_simp; ring

lemma qr_div_pos {f : (Fin 4 → ℝ) → ℝ} (cf : InC f) {y : Fin 4 → ℝ} (hy : y ∈ tsupport f) : 0 < qr y / -y 0 := div_pos (qr_pos (cf y hy)) (cf.neg hy)

/-- The power of the leading coefficient. -/
lemma al_pow {Δ θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) {x y : Fin 4 → ℝ} (hx : 0 < -x 0) (hy : 0 < -y 0) (hq : 0 < qr y) :
    (-(cexp (θ * I) * al x y)) ^ ((-Δ : ℝ) : ℂ) = ((2 ^ Δ * ((-x 0) ^ Δ * (qr y / -y 0) ^ (-Δ)) : ℝ) : ℂ) * cexp (I * ((Δ * (Real.pi - θ) : ℝ) : ℂ)) := by
  have a0 : 0 < al x y := div_pos hq (by nlinarith [mul_pos hx hy])
  have e : -(cexp (θ * I) * al x y) = (al x y : ℂ) * cexp (((θ - Real.pi : ℝ) : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have l : Complex.log (cexp (((θ - Real.pi : ℝ) : ℂ) * I)) = ((θ - Real.pi : ℝ) : ℂ) * I := Complex.log_exp (by simp; linarith) (by simp; linarith [Real.pi_pos])
  have al' : al x y = (2 : ℝ)⁻¹ * ((-x 0)⁻¹ * (qr y / -y 0)) := by
    have := (neg_pos.1 hx).ne; have := (neg_pos.1 hy).ne
    unfold al; field_simp
  have q0 : 0 < qr y / -y 0 := div_pos hq hy
  rw [e, pos_mul_cpow a0 (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _), l]
  congr 1
  · rw [al', Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) q0.le, Real.inv_rpow two_pos.le, Real.inv_rpow hx.le, Real.rpow_neg two_pos.le, Real.rpow_neg hx.le, inv_inv, inv_inv]
  · congr 1; push_cast; ring

/-- The overlaps in the coordinates of Minkowski space. -/
noncomputable def ovp (Δ : ℝ) (g : (Fin 4 → ℝ) → ℝ) : ℝ := ∫ x, g x * (-x 0) ^ Δ

/-- The overlaps in the coordinates of Minkowski space. -/
noncomputable def ovm (Δ : ℝ) (f : (Fin 4 → ℝ) → ℝ) : ℝ := ∫ y, f y * (qr y / -y 0) ^ (-Δ)

/-- The value of the limit inside the strip. -/
lemma tail_val {f g : (Fin 4 → ℝ) → ℝ} (cf : InC f) (cg : InC g) (c Δ : ℝ) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * ((c : ℂ) * (-(cexp (θ * I) * al x y)) ^ ((-Δ : ℝ) : ℂ)) = ((c * 2 ^ Δ * (ovp Δ g * ovm Δ f) : ℝ) : ℂ) * cexp (I * ((Δ * (Real.pi - θ) : ℝ) : ℂ)) := by
  set E := cexp (I * ((Δ * (Real.pi - θ) : ℝ) : ℂ)) with hE
  have e : ∀ x, (g x : ℂ) * ∫ y, (f y : ℂ) * ((c : ℂ) * (-(cexp (θ * I) * al x y)) ^ ((-Δ : ℝ) : ℂ)) = ((g x * (-x 0) ^ Δ : ℝ) : ℂ) * (((c * 2 ^ Δ * ovm Δ f : ℝ) : ℂ) * E) := fun x => by
    by_cases k : g x = 0
    · simp [k]
    have hx := cg.neg (subset_tsupport _ k)
    have i : ∀ y, (f y : ℂ) * ((c : ℂ) * (-(cexp (θ * I) * al x y)) ^ ((-Δ : ℝ) : ℂ)) = ((f y * (qr y / -y 0) ^ (-Δ) : ℝ) : ℂ) * (((c * 2 ^ Δ * (-x 0) ^ Δ : ℝ) : ℂ) * E) := fun y => by
      by_cases k' : f y = 0
      · simp [k']
      have hy := subset_tsupport _ k'
      rw [al_pow t0 t1 hx (cf.neg hy) (qr_pos (cf y hy)), ← hE]; push_cast; ring
    simp only [i]
    rw [integral_mul_const, integral_complex_ofReal]
    change (g x : ℂ) * ((ovm Δ f : ℝ) * _) = _
    push_cast; ring
  simp only [e]
  rw [integral_mul_const, integral_complex_ofReal]
  change ((ovp Δ g : ℝ) : ℂ) * _ = _
  push_cast; ring

/-- **The limit at real times.** -/
theorem tail_bd (h0 : 0 < m) (h1 : m < 9 / 4) {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) :
    Tendsto (fun s : ℝ => (Real.exp ((3 / 2 - kap m) * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g s)) atTop
      (𝓝 (((CL (kap m) * (ovp (3 / 2 - kap m) g * ovm (3 / 2 - kap m) f) : ℝ) : ℂ) * cexp (I * (((3 / 2 - kap m) * Real.pi : ℝ) : ℂ)))) := by
  have km := kap_lt h0
  have k0 : 0 < kap m := Real.sqrt_pos.2 (by linarith)
  obtain ⟨C, C0, hC⟩ := Wz_late km hf cf (gL_tf hg) (gL_inC cg) le_rfl k0 km
  set L : ℝ → ℂ := fun θ => ((CL (kap m) * (ovp (3 / 2 - kap m) g * ovm (3 / 2 - kap m) f) : ℝ) : ℂ) * cexp (I * (((3 / 2 - kap m) * (Real.pi - θ) : ℝ) : ℂ)) with hL
  have cL : Continuous L := by fun_prop
  have L0 : ((CL (kap m) * (ovp (3 / 2 - kap m) g * ovm (3 / 2 - kap m) f) : ℝ) : ℂ) * cexp (I * (((3 / 2 - kap m) * Real.pi : ℝ) : ℂ)) = L 0 := by rw [hL]; simp only [sub_zero]
  rw [L0]
  refine tendsto_approx fun ε e0 => ?_
  have ev : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖L 0 - L θ‖ < ε ∧ C * θ < ε ∧ θ ∈ Ioo 0 Real.pi := by
    have a : ∀ᶠ θ : ℝ in 𝓝 0, ‖L 0 - L θ‖ < ε := (by fun_prop : Continuous fun θ => ‖L 0 - L θ‖).continuousAt.eventually (gt_mem_nhds (by simpa using e0))
    have b : ∀ᶠ θ : ℝ in 𝓝 0, C * θ < ε := (by fun_prop : Continuous fun θ : ℝ => C * θ).continuousAt.eventually (gt_mem_nhds (by simpa using e0))
    exact (a.filter_mono nhdsWithin_le_nhds).and ((b.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT Real.pi_pos))
  obtain ⟨θ, a, b, t0, t1⟩ := ev.exists
  have T := tail_in h0 h1 hf cf hg cg t0 t1
  rw [tail_val cf cg _ _ t0 t1] at T
  refine ⟨_, L θ, T, fun s => ?_, a.le⟩
  · rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sub_rev]
    have n := Wz_near km hg cg (Wz m f 0) (b := 3 / 2 - kap m) hC s t0 t1
    calc _ ≤ Real.exp ((3 / 2 - kap m) * s) * (C * Real.exp (-((3 / 2 - kap m) * s)) * θ) := mul_le_mul_of_nonneg_left n (Real.exp_pos _).le
      _ = C * θ * (Real.exp ((3 / 2 - kap m) * s) * Real.exp (-((3 / 2 - kap m) * s))) := by ring
      _ = C * θ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ε := b.le

end RealTime.DsM.Th
