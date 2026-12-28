import FixedCoupling.RgStG5b
import FixedCoupling.RgStB5a
import FixedCoupling.RgStD1c
/-!
# Package 7: 7d. The polynomials without noise: `P(b)`, `W₊[U](b)`, `W₊[E₊θV̂](b) - W₊[U](b)`, `Cov[V̂(b); V̂(T)]`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

/-- `W₊[E₊θV̂](b) - W₊[U](b)`. -/
noncomputable def stG_DW (E : st_Env) (A : E.Pot) (b : E.Bk) : E.Fn := st_WB (E.w + E.Γ) (st_EV E.Γ A) b - st_WB (E.w + E.Γ) (E.fU A) b

theorem stG_DW_eq (h1g : Spec1g) {E : st_Env} (hE : E.Ok) (hw : (E.w + E.Γ).PosSemidef) (hΓ : E.Γ.PosSemidef) (A : E.Pot) (b : E.Bk) :
    stG_DW E A b = ∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) (st_PP E.w E.Γ A) (st_EV E.Γ A) x + ∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) (E.fU A) (st_PP E.w E.Γ A) x := by
  rw [← sum_add_distrib]
  change ∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) (st_EV E.Γ A) (st_EV E.Γ A) x - ∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) (E.fU A) (E.fU A) x = _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have e : (1 : ℂ) • st_PP E.w E.Γ A + E.fU A = st_EV E.Γ A := by rw [one_smul, fU]; abel
  have u1 := congrFun (h1g E hE _ E.Γ hw hΓ 1 (st_PP E.w E.Γ A) (E.fU A) (st_EV E.Γ A)).1 x
  have u2 := congrFun (h1g E hE _ E.Γ hw hΓ 1 (st_PP E.w E.Γ A) (E.fU A) (E.fU A)).2.1 x
  rw [e, one_smul, Pi.add_apply] at u1 u2
  rw [u1, u2]; abel

/-- `g^{1/4}(1+B) ≤ 1` and `g^{1/4} ≤ 1/2`. -/
theorem stG_gB {Φ : st_Env → ℝ → Prop} (h : st_lvl1 Φ) : st_lvl1 fun E C => Φ E C ∧ E.g ^ (1 / 4 : ℝ) * (1 + E.B) ≤ 1 ∧ E.g ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
  refine st_lvl1_imp ?_ (st_lvl1_g (fun _ _ _ _ _ _ _ B => if 0 < B then (2 + 2 * B)⁻¹ ^ 4 else 1) (fun _ _ _ _ _ _ _ B => by split_ifs <;> positivity) h)
  rintro E hE C hC ⟨h1, h2⟩
  have hB := hE.B1; have h0 := hE.g0
  rw [ite_eq_left (by linarith)] at h2
  have : E.g ^ (1 / 4 : ℝ) ≤ (2 + 2 * E.B)⁻¹ := by
    refine (Real.rpow_le_rpow h0.le h2 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨h1, ?_, this.trans ?_⟩
  · calc _ ≤ (2 + 2 * E.B)⁻¹ * (1 + E.B) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  · rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Sizes of `P`, `U`, `V̂` as potentials: `M = C (1 + (ℓ₀/k₀)² + c)`. -/
theorem stG_sizes {E : st_Env} (hE : E.Ok) {C C₁ C₄ : ℝ} (hC : 1 ≤ C) (c1' : C₁ ≤ C) (k4 : C₄ ≤ C) (hB' : E.g ^ (1 / 4 : ℝ) * (1 + E.B) ≤ 1)
    (f2b : ∀ (s : Bool) (V : E.Pot), E.nvp s V ≤ C₁ * E.nv s V ∧ E.nv s V ≤ C₁ * E.nvp s V ∧
      E.nv true V ≤ C₁ * E.g⁻¹ * E.nv false V ∧ (E.Gd E.c V → E.nv true V ≤ C₁ * (1 + E.B * E.g ^ (1 / 2 : ℝ))) ∧ (E.Gdp E.c V → E.nvp true V ≤ C₁ * (1 + E.B * E.g ^ (1 / 2 : ℝ))))
    (f2g : ∀ A A' : E.Pot, E.nv false (st_PPb E.w E.Γ A A') ≤ C₄ * E.nv false A * E.nv false A') {γ : ℂ} {A : E.Pot} (hA : E.Vok E.c γ A) (s : Bool) :
    E.ra s ≤ 1 + (E.q.l₀ / E.q.k₀) ^ 2 + E.c ∧ E.nv s (st_PP E.w E.Γ A) ≤ (C * (1 + (E.q.l₀ / E.q.k₀) ^ 2 + E.c)) ^ 2 * E.ep s ^ 2 ∧
    E.ra s * E.nv s (E.fU A) ≤ C * (1 + (E.q.l₀ / E.q.k₀) ^ 2 + E.c) * E.ep s ∧
    E.ra s * E.nv s A * E.nv s A ≤ 2 * (C * (1 + (E.q.l₀ / E.q.k₀) ^ 2 + E.c)) ^ 2 * E.ep s ^ 2 := by
  have hC0 : 0 < C := by linarith
  have g0 := hE.g0; have g1 := hE.g1; have hc := hE.c1; have hB := hE.B1
  have hc0 : 0 ≤ E.c := by linarith
  have ep0 := (stG_ep_pos hE s).le
  set lk := (E.q.l₀ / E.q.k₀) ^ 2 with hlk
  have lk0 : 0 ≤ lk := sq_nonneg _
  set Λ := 1 + lk + E.c with hΛ
  have Λ1 : 1 ≤ Λ := by linarith
  set M := C * Λ with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC Λ1
  have CM : C ≤ M := le_mul_of_one_le_right hC0.le Λ1
  have ΛM : Λ ≤ M := le_mul_of_one_le_left (by linarith) hC
  have M0 : 0 < M := by linarith
  set P := st_PP E.w E.Γ A with hP
  have ra0 := stG_ra0 E s
  have nP0 := stG_nv0 E s P
  have nU0 := stG_nv0 E s (E.fU A)
  have nA0 := stG_nv0 E s A
  have e12 : E.g ^ (1 / 2 : ℝ) = E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add g0]; norm_num
  have g14 : E.g ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one g0.le g1 (by norm_num)
  have raL : E.ra s ≤ Λ := by
    cases s
    · rw [stG_ra_false hE]; exact Λ1
    · rw [stG_ra_true hE]
      calc _ ≤ lk * 1 := by gcongr; exact Real.rpow_le_one g0.le g1 (by norm_num)
        _ ≤ _ := by linarith
  -- `P`
  have nPf : E.nv false P ≤ C * E.c ^ 2 * ((1 + E.B) * E.g) ^ 2 := by
    have h1 := f2g A A
    have h2 : E.nv false A ≤ E.c * ((1 + E.B) * E.g) := hA.a.nrm
    have h3 := stG_nv0 E false A
    calc _ ≤ C₄ * E.nv false A * E.nv false A := h1
      _ ≤ C * (E.c * ((1 + E.B) * E.g)) * (E.c * ((1 + E.B) * E.g)) := by gcongr
      _ = _ := by ring
  have cL : E.c ≤ Λ := by linarith
  have nP : E.nv s P ≤ M ^ 2 * E.ep s ^ 2 := by
    have h5 : C ^ 2 * E.c ^ 2 ≤ M ^ 2 := by rw [hM, mul_pow]; gcongr
    cases s
    · refine nPf.trans ?_
      simp only [ep, Bool.false_eq_true, ite_false]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h5) (by positivity)
      gcongr; exact le_self_pow₀ hC (by norm_num)
    · have n0 := stG_nv0 E false P
      have e : E.g⁻¹ * ((1 + E.B) * E.g) ^ 2 = (E.g ^ (1 / 4 : ℝ) * (1 + E.B)) ^ 2 * E.g ^ (1 / 4 : ℝ) ^ 1 * E.g ^ (1 / 4 : ℝ) := by
        have : E.g = E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) * (E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ)) := by
          rw [← e12, ← Real.rpow_add g0]; norm_num
        calc _ = (1 + E.B) ^ 2 * E.g := by field_simp
          _ = (1 + E.B) ^ 2 * (E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) * (E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ))) := by rw [← this]
          _ = _ := by simp only [pow_one]; ring
      have h6 : E.g⁻¹ * ((1 + E.B) * E.g) ^ 2 ≤ E.ep true ^ 2 := by
        rw [e]; simp only [ep, ite_true, pow_one]
        calc _ ≤ 1 ^ 2 * E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) := by gcongr
          _ = (E.g ^ (1 / 4 : ℝ) * 1) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      calc _ ≤ C₁ * E.g⁻¹ * E.nv false P := (f2b true P).2.2.1
        _ ≤ C * E.g⁻¹ * (C * E.c ^ 2 * ((1 + E.B) * E.g) ^ 2) := by gcongr
        _ = C ^ 2 * E.c ^ 2 * (E.g⁻¹ * ((1 + E.B) * E.g) ^ 2) := by ring
        _ ≤ _ := by gcongr
  have rU : E.ra s * E.nv s (E.fU A) ≤ M * E.ep s := by
    cases s
    · rw [stG_ra_false hE, one_mul]
      refine LE.le.trans hA.u.nrm ?_
      simp only [ep, Bool.false_eq_true, ite_false]
      gcongr; exact cL.trans ΛM
    · rw [stG_ra_true hE]
      have := ((f2b true (E.fU A)).2.2.2.1 hA.u)
      have h7 : lk * C ≤ C * Λ := by nlinarith
      simp only [ep, ite_true]
      calc _ ≤ lk * E.g ^ (1 / 2 : ℝ) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) := by gcongr; exact this.trans (by gcongr)
        _ = lk * C * E.g ^ (1 / 4 : ℝ) * (E.g ^ (1 / 4 : ℝ) * (1 + E.B * E.g ^ (1 / 2 : ℝ))) := by nth_rewrite 1 [e12]; ring
        _ ≤ (C * Λ) * 1 * (E.g ^ (1 / 4 : ℝ) * (1 + E.B * E.g ^ (1 / 2 : ℝ))) := by gcongr
        _ = _ := by rw [mul_one]
  have rA2 : E.ra s * E.nv s A * E.nv s A ≤ 2 * M ^ 2 * E.ep s ^ 2 := by
    refine (stG_ra_nv hE hC0.le hc0 hA.a (((f2b true A).2.2.2.1 hA.a).trans (by gcongr)) s).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have a1 : lk * C ^ 2 ≤ M ^ 2 := by
      calc _ ≤ Λ ^ 2 * C ^ 2 := by gcongr; nlinarith
        _ = _ := by rw [hM]; ring
    have a2 : E.c ^ 2 ≤ M ^ 2 := by gcongr; exact cL.trans ΛM
    linarith
  exact ⟨raL, nP, rU, rA2⟩

set_option maxHeartbeats 1000000 in
theorem stG_det (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h1g : Spec1g) (h1j : Spec1j) (h2b : Spec2b) (h2c : Spec2c) (h2e : Spec2e)
    (h2f : Spec2f) (h2g : Spec2g) (h2i : Spec2i) :
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (s : Bool) (b : E.Bk) (φ : E.Fld),
      E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤ ENNReal.ofReal (C * E.ep s ^ 2 * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6) ∧
      E.Tp s (stG_DW E A b) φ ≤ ENNReal.ofReal (C * E.ep s ^ 3 * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6) ∧
      E.T' s (st_Vb (st_PP E.w E.Γ A) b) φ ≤ ENNReal.ofReal (C * E.ep s ^ 2 * (1 + E.ph s (st_nb 15 b) φ) ^ 4) ∧
      (∀ T : Finset E.Site, E.Tp s (st_Cv E.Γ (st_Vb A b) (st_VX A T)) φ ≤ ENNReal.ofReal (C * E.ep s ^ 2 * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6)) ∧
      mom_pol 7 (st_WB (E.w + E.Γ) (E.fU A) b) ∧ mom_pol 7 (stG_DW E A b) ∧ ∀ T : Finset E.Site, mom_pol 7 (st_Cv E.Γ (st_Vb A b) (st_VX A T)) := by
  have a0 := stG_ep_small (stG_gB (st_lvl1_and h2b (st_lvl1_and h2c (st_lvl1_and h2f (st_lvl1_and h2g (st_lvl01 (st_lvl0_and h1j (stB_nvEV h1a h1d h2i))))))))
  have pos : ∀ (l₀ : ℝ≥0) (k₀ c C : ℝ), 1 ≤ C → 1 ≤ C * (1 + (l₀ / k₀) ^ 2 + |c|) := fun l₀ k₀ c C h =>
    one_le_mul_of_one_le_of_one_le h (by linarith [show 0 ≤ (l₀ / k₀) ^ 2 + |c| by positivity])
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ c C => 16 * (C * (1 + (l₀ / k₀) ^ 2 + |c|)) ^ 8) (fun _ _ k₀ _ _ l₀ _ c C h => by
    linarith [one_le_pow₀ (n := 8) (pos l₀ k₀ c C h)]) ?_ a0
  rintro E hE C hC ⟨⟨⟨⟨C₁, c1, c1', f2b⟩, D₁, d1, d1', ⟨C₂, c2, c2', f2c⟩, D₂, d2, d2', ⟨C₃, c3, c3', f2f⟩, D₃, d3, d3', ⟨C₄, c4, c4', f2g⟩, D₄, d4, d4', ⟨C₅, c5, c5', f1j⟩, C₆, -, -, -, fEV⟩, hB', -⟩, hep⟩
    γ A hA s b φ
  clear a0
  have m2 : D₂ ≤ C := d2'.trans d1'
  have m3 : D₃ ≤ C := d3'.trans m2
  have m4 : D₄ ≤ C := d4'.trans m3
  have k2 : C₂ ≤ C := c2'.trans d1'
  have k3 : C₃ ≤ C := c3'.trans m2
  have k4 : C₄ ≤ C := c4'.trans m3
  have k5 : C₅ ≤ C := c5'.trans m4
  have hC0 : 0 < C := by linarith
  have g0 := hE.g0; have g1 := hE.g1; have hc := hE.c1; have hB := hE.B1
  have hc0 : 0 ≤ E.c := by linarith
  rw [abs_of_nonneg hc0]
  obtain ⟨-, ep1⟩ := hep s
  have ep0 := (stG_ep_pos hE s).le
  obtain ⟨hΓ, hw, iΓ, iw, RΓ, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  have hj : E.j ≤ E.N := by omega
  set lk := (E.q.l₀ / E.q.k₀) ^ 2 with hlk
  have lk0 : 0 ≤ lk := sq_nonneg _
  set Λ := 1 + lk + E.c with hΛ
  have Λ1 : 1 ≤ Λ := by linarith
  set M := C * Λ with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC Λ1
  have CM : C ≤ M := le_mul_of_one_le_right hC0.le Λ1
  have ΛM : Λ ≤ M := le_mul_of_one_le_left (by linarith) hC
  have M0 : 0 < M := by linarith
  set P := st_PP E.w E.Γ A with hP
  have ra0 := stG_ra0 E s
  have nP0 := stG_nv0 E s P
  have nU0 := stG_nv0 E s (E.fU A)
  have nA0 := stG_nv0 E s A
  have e12 : E.g ^ (1 / 2 : ℝ) = E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add g0]; norm_num
  have g14 : E.g ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one g0.le g1 (by norm_num)
  obtain ⟨raL, nP, rU, rA2⟩ := stG_sizes hE hC c1' k4 hB' f2b f2g.1 hA s
  have Mp : ∀ k ≤ 8, M ^ k ≤ M ^ 8 := fun k h => pow_le_pow_right₀ M1 h
  have php0 := stG_php0 E s (st_nb 15 (st_up b)) φ
  have ph0 := stG_ph0 E s (st_nb 15 b) φ
  have fin : ∀ {x : ℝ} {n k : ℕ} {y : ℝ}, 0 ≤ y → x ≤ 16 * M ^ 8 * E.ep s ^ n → ENNReal.ofReal (x * y ^ k) ≤ ENNReal.ofReal (16 * M ^ 8 * E.ep s ^ n * y ^ k) := fun hy h => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by positivity))
  refine ⟨?_, ?_, ?_, fun T => ?_, stA_pol_sum _ fun x _ => (h2e E hE (E.fU A) (E.fU A) x).2.1, ?_, fun T => ?_⟩
  · refine (stG_Wp hE hC c1' k3 hA f2b (fun s A A' φ b => (f2f s A A' φ).2.1 b) s φ b).trans (fin (add_nonneg zero_le_one (apply_nonneg _ _)) ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change C ^ 3 * (lk * C ^ 2 + E.c ^ 2 + 1) ≤ _
    have a1 : lk * C ^ 2 ≤ M ^ 2 := by
      calc _ ≤ Λ ^ 2 * C ^ 2 := by gcongr; nlinarith
        _ = _ := by rw [hM]; ring
    have a2 : E.c ^ 2 ≤ M ^ 2 := by gcongr; exact (by linarith : E.c ≤ Λ).trans ΛM
    have a3 : 1 ≤ M ^ 2 := one_le_pow₀ M1
    calc _ ≤ M ^ 3 * (M ^ 2 + M ^ 2 + M ^ 2) := by gcongr
      _ = 3 * M ^ 5 := by ring
      _ ≤ _ := by linarith [Mp 5 (by norm_num), pow_nonneg M0.le 8]
  · have hwΓ : (E.w + E.Γ).PosSemidef := hw.add hΓ
    have pw : ∀ A A' : E.Pot, ContDiff ℝ ∞ (∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) A A' x) := fun A A' => stG_sum_smooth _ fun x _ => (h2e E hE A A' x).2.2.2.smooth
    rw [stG_DW_eq h1g hE hwΓ hΓ]
    refine (norm_T_add_le _ (pw _ _) (pw _ _) φ).trans ?_
    refine (add_le_add ((f2f s P (st_EV E.Γ A) φ).2.1 b) ((f2f s (E.fU A) P φ).2.1 b)).trans ?_
    have nEV : E.nv s (st_EV E.Γ A) ≤ E.nv s (E.fU A) + E.nv s P := by
      have : st_EV E.Γ A = E.fU A + P := by rw [fU]; abel
      rw [this]; exact stD_nV_add _ _ _ _
    have p1 : E.nvp s P ≤ C * E.nv s P := (f2b s P).1.trans (by gcongr)
    have p2 : E.nvp s (E.fU A) ≤ C * E.nv s (E.fU A) := (f2b s _).1.trans (by gcongr)
    have p3 : E.nvp s (st_EV E.Γ A) ≤ C * (E.nv s (E.fU A) + E.nv s P) := (f2b s _).1.trans (by have := stG_nv0 E s (st_EV E.Γ A); gcongr)
    have q1 := stG_nvp0 E s P
    have q2 := stG_nvp0 E s (E.fU A)
    have q3 := stG_nvp0 E s (st_EV E.Γ A)
    have ep4 : E.ep s ^ 4 ≤ E.ep s ^ 3 := pow_le_pow_of_le_one ep0 ep1 (by norm_num)
    have t2 : E.ra s * E.nv s (E.fU A) * E.nv s P ≤ M ^ 3 * E.ep s ^ 3 := by
      calc _ ≤ M * E.ep s * (M ^ 2 * E.ep s ^ 2) := by gcongr
        _ = _ := by ring
    have t3 : E.ra s * E.nv s P * E.nv s P ≤ M ^ 5 * E.ep s ^ 3 := by
      calc _ ≤ M * (M ^ 2 * E.ep s ^ 2) * (M ^ 2 * E.ep s ^ 2) := by gcongr; exact raL.trans ΛM
        _ = M ^ 5 * E.ep s ^ 4 := by ring
        _ ≤ _ := by gcongr
    have s1 : C₃ * E.ra s * E.nvp s P * E.nvp s (st_EV E.Γ A) ≤ M ^ 3 * (M ^ 3 * E.ep s ^ 3 + M ^ 5 * E.ep s ^ 3) := by
      calc _ ≤ C * E.ra s * (C * E.nv s P) * (C * (E.nv s (E.fU A) + E.nv s P)) := by gcongr
        _ = C ^ 3 * (E.ra s * E.nv s (E.fU A) * E.nv s P + E.ra s * E.nv s P * E.nv s P) := by ring
        _ ≤ _ := by gcongr
    have s2 : C₃ * E.ra s * E.nvp s (E.fU A) * E.nvp s P ≤ M ^ 3 * (M ^ 3 * E.ep s ^ 3) := by
      calc _ ≤ C * E.ra s * (C * E.nv s (E.fU A)) * (C * E.nv s P) := by gcongr
        _ = C ^ 3 * (E.ra s * E.nv s (E.fU A) * E.nv s P) := by ring
        _ ≤ _ := by gcongr
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    refine fin (by linarith) ((add_le_add s1 s2).trans ?_)
    calc _ = (M ^ 6 + M ^ 8 + M ^ 6) * E.ep s ^ 3 := by ring
      _ ≤ _ := by gcongr; linarith [Mp 6 (by norm_num), pow_nonneg M0.le 8]
  · refine (((f1j s).2 P φ).2.2.1 b).trans (fin (add_nonneg zero_le_one (apply_nonneg _ _)) ?_)
    calc _ ≤ M * (M ^ 2 * E.ep s ^ 2) := by gcongr; exact k5.trans CM
      _ = M ^ 3 * E.ep s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Mp 3 (by norm_num), pow_nonneg M0.le 8]) (sq_nonneg _)
  · let A₁ := st_EV E.Γ A
    let F : E.Site → E.Fn := fun x => ∑ y ∈ T, st_FC E.Γ (st_Vx A₁ x) (st_Vx A₁ y)
    have e : st_Cv E.Γ (st_Vb A b) (st_VX A T) = ∑ x ∈ st_bl b, F x := stB_Cv_sum h1a h1c h1d h1f hE A A _ _
    have p : ∀ x y, mom_pol 7 (st_FC E.Γ (st_Vx A₁ x) (st_Vx A₁ y)) := fun x y => stB_FC_pol hΓ (h1a E hE A₁ x).1 (h1a E hE A₁ y).1
    have rF : ∀ x ∈ st_bl b, st_Reg (F x) (st_nb 15 (st_up b)) := fun x hx => by
      have := stB_reg_sum T (F := fun y => st_FC E.Γ (st_Vx A₁ x) (st_Vx A₁ y)) fun y _ => (stB_FC1_nb h1a h1b h1d hE hΓ hN RΓ A₁ A₁ x y).1
      rwa [← st_up_bk hN, (st_mem_bl hj).1 hx] at this
    rw [e]
    have n3 : E.nv s A₁ ≤ 2 * E.nv s A := fEV s A
    have n1 := stG_nv0 E s A₁
    have L0 := stB_Lpos hE
    refine (stB_sites _ _ _ (st_bl b) (Y := st_nb 15 (st_up b)) (M := C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * (2 * E.nv s A) * (2 * E.nv s A)) (fun x _ => stA_pol_sum _ fun y _ => p x y) rF (by positivity)
      (stB_card hj b).le (fun x _ => ?_) φ).trans (fin (add_nonneg zero_le_one (apply_nonneg _ _)) ?_)
    · refine (stB_Tp_le hE s (F x) 0).trans ((stB_T_sum _ 0 T fun y _ => (p x y).1).trans ?_)
      refine (sum_le_sum_of_subset (subset_univ T)).trans ((f2c s A₁ A₁ x).trans (ENNReal.ofReal_le_ofReal ?_))
      gcongr
    · calc _ = 4 * C * (E.ra s * E.nv s A * E.nv s A) := by field_simp; ring
        _ ≤ 4 * M * (2 * M ^ 2 * E.ep s ^ 2) := by gcongr
        _ = 8 * M ^ 3 * E.ep s ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Mp 3 (by norm_num), pow_nonneg M0.le 8]) (sq_nonneg _)
  · rw [stG_DW_eq h1g hE (hw.add hΓ) hΓ]
    exact stA_pol_add (stA_pol_sum _ fun x _ => (h2e E hE _ _ x).2.1) (stA_pol_sum _ fun x _ => (h2e E hE _ _ x).2.1)
  · have e : st_Cv E.Γ (st_Vb A b) (st_VX A T) = _ := stB_Cv_sum h1a h1c h1d h1f hE A A _ _
    rw [e]
    exact stA_pol_sum _ fun x _ => stA_pol_sum _ fun y _ => stB_FC_pol hΓ (h1a E hE _ x).1 (h1a E hE _ y).1
end Rg
