import FixedCoupling.RgStG5c
import FixedCoupling.RgStG1b
/-!
# Package 7: 7d. Expansion of `δI(b)`: the parts of order `ε`, `ε²`, `ε³`
`stG_r` is `δI + e^{-U} δV` (second order), `stG_R1` is `δI - e^{-U}(-δV + ½δV² + θW - W₊[U])` (third order).
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

noncomputable def stG_e0 (E : st_Env) (A : E.Pot) (b : E.Bk) : E.Fn := fun ψ => Complex.exp (-st_Vb (E.fU A) b ψ)
noncomputable def stG_r (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ ψ : E.Fld) : ℂ := E.dI A b ψ ζ + stG_e0 E A b ψ * stG_d E A b ζ ψ
noncomputable def stG_R1 (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ ψ : E.Fld) : ℂ :=
  E.dI A b ψ ζ - stG_e0 E A b ψ * (-stG_d E A b ζ ψ + 1 / 2 * stG_d E A b ζ ψ ^ 2 + st_WB E.w A b (ψ + ζ) - st_WB (E.w + E.Γ) (E.fU A) b ψ)

theorem stG_e0_smooth (E : st_Env) (A : E.Pot) (b : E.Bk) : ContDiff ℝ ∞ (stG_e0 E A b) := Complex.contDiff_exp.comp (stG_Vb_smooth _ b).neg

theorem stG_ph_nz {E : st_Env} (hE : E.Ok) (s : Bool) {Λ : ℝ} (h1 : 1 ≤ Λ) (h : E.ra s ≤ Λ) (b : E.Bk) (ζ : E.Fld) : E.ph s (st_nb 15 b) ζ ≤ Λ * E.nz E.j b ζ := by
  have p1 := (st_H_pos hE false).1
  have p2 := (st_H_pos hE s).1
  have q : (E.H false : ℝ) / E.H s ≤ Λ := by
    have : (0 : ℝ) ≤ (E.H false : ℝ) / E.H s := by positivity
    unfold ra at h
    nlinarith
  refine (stD_PhiY_scale p2.ne' p1.ne' _ _ _ _).trans (mul_le_mul q ?_ (apply_nonneg _ _) (by linarith))
  exact sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) ζ

/-- The two expansions of `δI(b)`. -/
theorem stG_r_eq (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) : stG_r E A b ζ = fun ψ =>
    (Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ) + (st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) * Complex.exp (-st_Vb (E.fU A) b ψ)) +
      (Complex.exp (-st_Vb A b (ψ + ζ)) * st_WB E.w A b (ψ + ζ) - stG_e0 E A b ψ * st_WB (E.w + E.Γ) (E.fU A) b ψ) := by
  funext ψ; simp only [stG_r, stG_e0, stG_d, dI, fIt, st_I]; ring
theorem stG_R1_eq (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) : stG_R1 E A b ζ = fun ψ =>
    (Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ) + (st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) * Complex.exp (-st_Vb (E.fU A) b ψ) -
      1 / 2 * (st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) ^ 2 * Complex.exp (-st_Vb (E.fU A) b ψ)) +
      (Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ)) * st_WB E.w A b (ψ + ζ) := by
  funext ψ; simp only [stG_R1, stG_e0, stG_d, dI, fIt, st_I]; ring

/-- `θW_V̂(b)` in the norm of scale `j`. -/
theorem stG_wbd {E : st_Env} (hE : E.Ok) {s : Bool} {C₃ M Λ z : ℝ} (Λ1 : 1 ≤ Λ) (raL : E.ra s ≤ Λ) (M1 : 1 ≤ M) (ΛM : Λ ≤ M) (k3 : C₃ ≤ M) (z1 : 1 ≤ z) {A : E.Pot} {b : E.Bk} {ζ φ : E.Fld}
    (rA2 : E.ra s * E.nv s A * E.nv s A ≤ 2 * M ^ 2 * E.ep s ^ 2) (hph : 1 + E.ph s (st_nb 15 b) φ ≤ z)
    (f2f : E.T' s (∑ x ∈ st_bl b, st_Wb E.w A A x) (φ + ζ) ≤ ENNReal.ofReal (C₃ * E.ra s * E.nv s A * E.nv s A * (1 + E.ph s (st_nb 15 b) (φ + ζ)) ^ 6)) :
    E.T' s (fun ψ => st_WB E.w A b (ψ + ζ)) φ ≤ ENNReal.ofReal (2 * M ^ 9 * E.ep s ^ 2 * z ^ 6 * (1 + E.nz E.j b ζ) ^ 6) := by
  have n0 := stG_nz0 E E.j b ζ
  unfold T'
  rw [stG_T_shift (st_Ph E.q E.N E.j (E.H s)) (st_WB E.w A b) ζ φ]
  refine LE.le.trans f2f (ENNReal.ofReal_le_ofReal ?_)
  have q0 := stG_ph0 E s (st_nb 15 b) (φ + ζ)
  have q1 : 1 + E.ph s (st_nb 15 b) (φ + ζ) ≤ Λ * z * (1 + E.nz E.j b ζ) := by
    have t1 : E.ph s (st_nb 15 b) (φ + ζ) ≤ E.ph s (st_nb 15 b) φ + E.ph s (st_nb 15 b) ζ := map_add_le_add _ _ _
    have t2 := stG_ph_nz hE s Λ1 raL b ζ
    have t3 : z ≤ Λ * z := le_mul_of_one_le_left (by linarith) Λ1
    have t4 : Λ * E.nz E.j b ζ ≤ Λ * z * E.nz E.j b ζ := by gcongr; exact le_mul_of_one_le_right (by linarith) z1
    calc _ ≤ z + Λ * E.nz E.j b ζ := by linarith
      _ ≤ Λ * z + Λ * z * E.nz E.j b ζ := add_le_add t3 t4
      _ = _ := by ring
  calc _ = C₃ * (E.ra s * E.nv s A * E.nv s A) * (1 + E.ph s (st_nb 15 b) (φ + ζ)) ^ 6 := by ring
    _ ≤ M * (2 * M ^ 2 * E.ep s ^ 2) * (M * z * (1 + E.nz E.j b ζ)) ^ 6 := by
        have := stG_ra0 E s; have := stG_nv0 E s A
        refine mul_le_mul (mul_le_mul k3 rA2 (by positivity) (by linarith)) (pow_le_pow_left₀ (by linarith) (q1.trans (by gcongr)) 6) (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The parts of `δI(b)`** in a norm `p` weaker than that of scale `j`; `θ` compares `p` with the norm of scale `j+1` on polynomials. -/
theorem stG_pieces (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h1g : Spec1g) (h1j : Spec1j) (h2b : Spec2b) (h2c : Spec2c) (h2e : Spec2e)
    (h2f : Spec2f) (h2g : Spec2g) (h2i : Spec2i) (h4c : Spec4c) (h4d : Spec4d) (h4g : Spec4g) (h5h : Spec5h) (h6f : Spec6f) :
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (p : Seminorm ℝ E.Fld) (s : Bool) (θ : ℝ), 1 ≤ θ →
      (∀ (F : E.Fn) φ, norm_T p F φ ≤ E.T' s F φ) → (∀ (F : E.Fn) φ, mom_pol 7 F → norm_T p F φ ≤ ENNReal.ofReal θ * E.Tp s F φ) →
      ∀ (b : E.Bk) (ζ φ : E.Fld), (s = false → φ = 0) →
      norm_T p (stG_e0 E A b) φ ≤ ENNReal.ofReal (C * (E.PB (st_up b) φ ^ 6 * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.PB (st_up b) φ ^ 2))) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) ∧
      norm_T p (fun ψ => stG_e0 E A b ψ * stG_d E A b ζ ψ) φ ≤ ENNReal.ofReal (C * E.ep s * (E.PB (st_up b) φ ^ 6 * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.PB (st_up b) φ ^ 2))) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) ∧
      norm_T p (stG_r E A b ζ) φ ≤ ENNReal.ofReal (C * θ * E.ep s ^ 2 * (E.PB (st_up b) φ ^ 6 * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.PB (st_up b) φ ^ 2))) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) ∧
      norm_T p (stG_R1 E A b ζ) φ ≤ ENNReal.ofReal (C * E.ep s ^ 3 * (E.PB (st_up b) φ ^ 6 * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.PB (st_up b) φ ^ 2))) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) := by
  obtain ⟨K, K1, hK⟩ := stG_Sv_abs 18
  have a0 := stG_gB (st_lvl1_and (st_lvl1_and h2b (st_lvl1_and h2g (st_lvl1_and h2f (st_lvl01 h1j)))) (st_lvl1_and (stG_core h4c h4d h4g) (stG_det h1a h1b h1c h1d h1f h1g h1j h2b h2c h2e h2f h2g h2i)))
  have pos : ∀ (l₀ : ℝ≥0) (k₀ c C : ℝ), 1 ≤ C → 1 ≤ C * (1 + (l₀ / k₀) ^ 2 + |c|) := fun l₀ k₀ c C h =>
    one_le_mul_of_one_le_of_one_le h (by linarith [show 0 ≤ (l₀ / k₀) ^ 2 + |c| by positivity])
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ c C => C * K * (1 + 2 * (C * (1 + (l₀ / k₀) ^ 2 + |c|)) ^ 9 + C)) (fun _ _ k₀ _ _ l₀ _ c C h => by
    have := one_le_pow₀ (n := 9) (pos l₀ k₀ c C h)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h K1) (by linarith)) ?_ a0
  rintro E hE C hC ⟨⟨⟨D₁, d1, d1', ⟨C₁, c1, c1', f2b⟩, D₂, d2, d2', ⟨C₂, c2, c2', f2g⟩, D₃, d3, d3', ⟨C₃, c3, c3', f2f⟩, C₄, c4, c4', f1j⟩, D₅, d5, d5', ⟨C₅, c5, c5', fco⟩, C₆, c6, c6', fdet⟩, hB', hg⟩
    γ A hA p s θ hθ hp hpol b ζ φ hφ
  clear a0
  have m2 : D₂ ≤ C := d2'.trans d1'
  have m3 : D₃ ≤ C := d3'.trans m2
  have k5 : C₅ ≤ C := c5'.trans d5'
  have k6 : C₆ ≤ C := c6'.trans d5'
  have k3 : C₃ ≤ C := c3'.trans m3
  have hC0 : 0 < C := by linarith
  have g0 := hE.g0; have hc := hE.c1
  have hc0 : 0 ≤ E.c := by linarith
  have ep0 := (stG_ep_pos hE s).le
  rw [abs_of_nonneg hc0]
  obtain ⟨raL, -, -, rA2⟩ := stG_sizes hE hC (c1'.trans d1') (c2'.trans m2) hB' f2b f2g.1 hA s
  set Λ := 1 + (E.q.l₀ / E.q.k₀) ^ 2 + E.c with hΛ
  have Λ1 : 1 ≤ Λ := by linarith [sq_nonneg ((E.q.l₀ : ℝ) / E.q.k₀)]
  set M := C * Λ with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC Λ1
  have CM : C ≤ M := le_mul_of_one_le_right hC0.le Λ1
  have ΛM : Λ ≤ M := le_mul_of_one_le_left (by linarith) hC
  have n0 := stG_nz0 E E.j b ζ
  set z := E.PB (st_up b) φ with hz
  have z1 : 1 ≤ z := by
    have : 0 ≤ norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 (st_up b)) φ := apply_nonneg _ _
    rw [hz]; unfold PB; linarith
  have hpf : E.pf b φ ≤ z := ((h5h E hE).2.2.2.2.2 (st_up b) b (by simp [st_pre]) φ).2
  have pf0 : 0 ≤ E.pf b φ := by unfold pf; linarith [stG_ph0 E true (st_nb 15 b) φ]
  have hph : 1 + E.ph s (st_nb 15 b) φ ≤ z := by
    cases s
    · rw [hφ rfl]; unfold ph; rw [map_zero, add_zero]; exact z1
    · exact hpf
  have hphp : 1 + E.php s (st_nb 15 (st_up b)) φ ≤ z := by
    cases s
    · rw [hφ rfl, stG_php_zero, add_zero]; exact z1
    · exact le_of_eq (stG_PB_eq E _ _).symm
  set X := Real.exp (4 * E.g ^ (1 / 4 : ℝ) * z ^ 2) with hX
  have z6 : 1 ≤ z ^ 6 := one_le_pow₀ z1
  set S := ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) with hS
  -- the core with a power of the noise
  have cr : ∀ (t : unitInterval) (n : ℕ), n ≤ 3 → ∀ Y : ℝ, 0 ≤ Y → norm_T p (fun ψ => stG_d E A b ζ ψ ^ n * stG_ex E A b ζ t ψ) φ * ENNReal.ofReal (Y * (1 + E.nz E.j b ζ) ^ 6) ≤
      ENNReal.ofReal (C * K * E.ep s ^ n * X * Y) * S := by
    intro t n hn Y hY
    refine (mul_le_mul_left (fco γ A hA b ζ p s hp φ hφ t n hn) _).trans ?_
    have R0 := stG_RR0 E s b φ ζ t
    have S0 := stG_Sv0 E s b φ ζ t
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal (?_ : _ ≤ C * K * E.ep s ^ n * X * Y * stG_Sv E s b φ ζ t)) ?_
    · have h1 : Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) ≤ X := by rw [hX]; gcongr
      have h2 : (1 + E.nz E.j b ζ) ^ (4 * n + 6) ≤ (1 + E.nz E.j b ζ) ^ 18 := pow_le_pow_right₀ (by linarith) (by omega)
      calc _ = C₅ * E.ep s ^ n * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) * Y * (stG_RR E s b φ ζ t * (Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (4 * n + 6))) := by
            rw [pow_add _ (4 * n) 6]; ring
        _ ≤ C * E.ep s ^ n * X * Y * (stG_RR E s b φ ζ t * (Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ 18)) := by gcongr
        _ ≤ C * E.ep s ^ n * X * Y * (K * stG_Sv E s b φ ζ t) := mul_le_mul_of_nonneg_left (hK E hg s b φ ζ t) (by positivity)
        _ = _ := by ring
    · rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (le_iSup (fun t => ENNReal.ofReal (stG_Sv E s b φ ζ t)) t) _
  have cr1 : ∀ (t : unitInterval) (n : ℕ), n ≤ 3 → norm_T p (fun ψ => stG_d E A b ζ ψ ^ n * stG_ex E A b ζ t ψ) φ ≤ ENNReal.ofReal (C * K * E.ep s ^ n * X) * S := by
    intro t n hn
    have := cr t n hn 1 zero_le_one
    rw [one_mul, mul_one] at this
    refine le_trans ?_ this
    exact le_mul_of_one_le_right zero_le (by rw [ENNReal.one_le_ofReal]; exact one_le_pow₀ (by linarith))
  -- `θW`
  have sh : ContDiff ℝ ∞ (fun ψ : E.Fld => ψ + ζ) := contDiff_id.add contDiff_const
  have sW : ContDiff ℝ ∞ (fun ψ => st_WB E.w A b (ψ + ζ)) := (stG_WB_smooth h6f hE A b).comp sh
  have wb : norm_T p (fun ψ => st_WB E.w A b (ψ + ζ)) φ ≤ ENNReal.ofReal (2 * M ^ 9 * E.ep s ^ 2 * z ^ 6 * (1 + E.nz E.j b ζ) ^ 6) := by
    exact (hp _ _).trans (stG_wbd hE Λ1 raL M1 ΛM (k3.trans CM) z1 rA2 hph ((f2f s A A (φ + ζ)).1 b))
  -- the exponentials at the ends
  have ex0 : (fun ψ => stG_d E A b ζ ψ ^ 0 * stG_ex E A b ζ ((0 : unitInterval) : ℝ) ψ) = stG_e0 E A b := by
    funext ψ; simp [stG_ex, stG_e0]
  have ex0' : (fun ψ => stG_d E A b ζ ψ ^ 1 * stG_ex E A b ζ ((0 : unitInterval) : ℝ) ψ) = fun ψ => stG_e0 E A b ψ * stG_d E A b ζ ψ := by
    funext ψ; simp [stG_ex, stG_e0, mul_comm]
  have ex1 : (fun ψ => stG_d E A b ζ ψ ^ 0 * stG_ex E A b ζ ((1 : unitInterval) : ℝ) ψ) = fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) := by
    funext ψ; simp [stG_ex]
  have p0 := cr1 0 0 (by norm_num)
  rw [ex0, pow_zero, mul_one] at p0
  have p1 := cr1 0 1 (by norm_num)
  rw [ex0', pow_one] at p1
  -- Taylor
  have sV := stG_Vb_smooth A b
  have sU := stG_Vb_smooth (E.fU A) b
  have sV' : ContDiff ℝ ∞ (fun ψ => st_Vb A b (ψ + ζ)) := sV.comp sh
  have cR : ∀ V : E.Pot, Continuous fun φ => C₄ * E.nv s V * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := fun V => by
    have := stG_ph_cont E s (st_nb 15 b); fun_prop
  have nn : ∀ (V : E.Pot) φ, 0 ≤ C₄ * E.nv s V * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := fun V φ => by
    have := stG_nv0 E s V; have := stG_ph0 E s (st_nb 15 b) φ; positivity
  have bV : ∀ (V : E.Pot) φ, E.T' s (st_Vb V b) φ ≤ ENNReal.ofReal (C₄ * E.nv s V * (1 + E.ph s (st_nb 15 b) φ) ^ 4) := fun V φ => ((f1j s).2 V φ).2.2.1 b
  have bV' : ∀ φ, norm_T p (fun ψ => st_Vb A b (ψ + ζ)) φ ≤ ENNReal.ofReal (C₄ * E.nv s A * (1 + E.ph s (st_nb 15 b) (φ + ζ)) ^ 4) :=
    fun φ => (hp _ _).trans (by unfold T'; rw [stG_T_shift]; exact bV A (φ + ζ))
  have tay := stG_tay p sU sV' (cR (E.fU A)) ((cR A).comp (continuous_add_const ζ)) (nn _) (fun _ => nn _ _) (fun φ => (hp _ _).trans (bV _ φ)) bV' φ
  have seg := stG_seg_exp p sU sV' (cR (E.fU A)) ((cR A).comp (continuous_add_const ζ)) (nn _) (fun _ => nn _ _) (fun φ => (hp _ _).trans (bV _ φ)) bV' φ
  have T2 := tay.1.trans (iSup_le fun t => cr1 t 2 (by norm_num))
  have T3 := tay.2.trans (iSup_le fun t => cr1 t 3 (by norm_num))
  have cE1 : ContDiff ℝ ∞ (fun ψ => Complex.exp (-st_Vb A b (ψ + ζ))) := Complex.contDiff_exp.comp sV'.neg
  have cE0 : ContDiff ℝ ∞ (fun ψ => Complex.exp (-st_Vb (E.fU A) b ψ)) := Complex.contDiff_exp.comp sU.neg
  set Y := 2 * M ^ 9 * E.ep s ^ 2 * z ^ 6 with hY
  have Y0 : 0 ≤ Y := by positivity
  have T4 : norm_T p (fun ψ => (Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ)) * st_WB E.w A b (ψ + ζ)) φ ≤ ENNReal.ofReal (C * K * E.ep s * X * Y) * S := by
    refine (norm_T_mul_le p (cE1.sub cE0) sW φ).trans ((mul_le_mul' seg wb).trans ?_)
    rw [ENNReal.iSup_mul]
    refine iSup_le fun t => ?_
    have := cr t 1 (by norm_num) Y Y0
    simp only [pow_one] at this
    exact this
  have T5 : norm_T p (fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) * st_WB E.w A b (ψ + ζ)) φ ≤ ENNReal.ofReal (C * K * X * Y) * S := by
    refine (norm_T_mul_le p cE1 sW φ).trans ((mul_le_mul_right wb _).trans ?_)
    have := cr 1 0 (by norm_num) Y Y0
    rw [ex1, pow_zero, mul_one] at this
    exact this
  obtain ⟨w1, -, -, -, w2, -, -⟩ := fdet γ A hA s b φ
  have T6 : norm_T p (fun ψ => stG_e0 E A b ψ * st_WB (E.w + E.Γ) (E.fU A) b ψ) φ ≤ ENNReal.ofReal (C * K * X * (θ * (C * E.ep s ^ 2 * z ^ 6))) * S := by
    refine (norm_T_mul_le p (stG_e0_smooth E A b) w2.1 φ).trans ((mul_le_mul' p0 ((hpol _ φ w2).trans (mul_le_mul_right w1 _))).trans ?_)
    rw [← ENNReal.ofReal_mul (by linarith), mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have := stG_php0 E s (st_nb 15 (st_up b)) φ
    gcongr
  have cd : C ≤ C * K := le_mul_of_one_le_right hC0.le K1
  have CK : 0 ≤ C * K := by linarith
  have M9 : 0 ≤ M ^ 9 := by positivity
  have H1 : 1 ≤ 1 + 2 * M ^ 9 + C := by linarith
  have X1 : X ≤ z ^ 6 * X := le_mul_of_one_le_left (Real.exp_pos _).le z6
  have X0 : 0 < X := Real.exp_pos _
  have HQ : C * K ≤ C * K * (1 + 2 * M ^ 9 + C) := le_mul_of_one_le_right CK H1
  refine ⟨p0.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), p1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), ?_, ?_⟩
  · calc C * K * X ≤ C * K * (z ^ 6 * X) := by gcongr
      _ ≤ _ := by have := X0.le; exact mul_le_mul_of_nonneg_right HQ (by positivity)
  · calc C * K * E.ep s * X ≤ C * K * E.ep s * (z ^ 6 * X) := by gcongr
      _ ≤ _ := by have := X0.le; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HQ ep0) (by positivity)
  · rw [stG_r_eq]
    refine (norm_T_add_le p ((cE1.sub cE0).add ((sV'.sub sU).mul cE0)) ((cE1.mul sW).sub ((stG_e0_smooth E A b).mul w2.1)) φ).trans
      ((add_le_add T2 ((norm_sub_T_le p (cE1.mul sW) ((stG_e0_smooth E A b).mul w2.1) φ).trans (add_le_add T5 T6))).trans ?_)
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have o1 : C * K * E.ep s ^ 2 * X ≤ C * K * E.ep s ^ 2 * (z ^ 6 * X) * θ := (by gcongr : _ ≤ C * K * E.ep s ^ 2 * (z ^ 6 * X)).trans (le_mul_of_one_le_right (by positivity) hθ)
    have o2 : C * K * X * Y ≤ C * K * X * Y * θ := le_mul_of_one_le_right (by positivity) hθ
    calc _ ≤ C * K * E.ep s ^ 2 * (z ^ 6 * X) * θ + (C * K * X * Y * θ + C * K * X * (θ * (C * E.ep s ^ 2 * z ^ 6))) := by linarith
      _ = _ := by rw [hY]; ring
  · rw [stG_R1_eq]
    refine (norm_T_add_le p (((cE1.sub cE0).add ((sV'.sub sU).mul cE0)).sub ((contDiff_const.mul ((sV'.sub sU).pow 2)).mul cE0)) ((cE1.sub cE0).mul sW) φ).trans ((add_le_add T3 T4).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc _ ≤ C * K * E.ep s ^ 3 * (z ^ 6 * X) + C * K * E.ep s * X * Y := by gcongr
      _ = C * K * (1 + 2 * M ^ 9) * E.ep s ^ 3 * (z ^ 6 * X) := by rw [hY]; ring
      _ ≤ _ := by have := X0.le; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) CK) (by positivity)) (by positivity)
end Rg
