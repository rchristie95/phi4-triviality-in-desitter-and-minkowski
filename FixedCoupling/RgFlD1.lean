import FixedCoupling.RgFlP2
import FixedCoupling.RgFlP4
import FixedCoupling.RgFlP13
import FixedCoupling.RgLsB13
/-! # Packages F5b, F6, part 1: the counterterm of the background (field `ctr` of `sh_Out`)

`S_i = ν_i + 3 G_J (C - w_i)(0,0)` is almost constant in `i ≥ J`: one step changes it by `O(g_J² (1+i-J) L^{-2i})`. At the scale `N-2` it is `O(g_J L^{-2N})`,
where the covariance above the last scale is bounded by `lsB_rem` (the zero mode needs `a L^{2N} ≥ C_b⁻¹`). -/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem flD_sum {S : ℕ → ℝ} {D Λ r : ℝ} (hD : 0 ≤ D) (hΛ : 0 < Λ) (hr : 4 ≤ r) {n : ℕ} (h : ∀ k < n, |S (k + 1) - S k| ≤ D * (1 + k) / (Λ * r ^ k)) :
    |S n - S 0| ≤ 2 * D / Λ := by
  have hc : 0 ≤ D / Λ := by positivity
  have key : ∀ k ≤ n, |S k - S 0| ≤ 2 * (D / Λ) * (1 - (1 / 2) ^ k) := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := h k (by omega)
      have e : D * (1 + k) / (Λ * r ^ k) ≤ D / Λ * (1 / 2) ^ k := by
        have h1 : (1 + k : ℝ) ≤ 2 ^ k := by
          have := one_add_mul_le_pow (a := (1:ℝ)) (by norm_num) k
          rw [mul_one] at this; norm_num at this; exact this
        have h2 : (4:ℝ) ^ k ≤ r ^ k := pow_le_pow_left₀ (by norm_num) hr k
        have h3 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        calc _ ≤ D * 2 ^ k / (Λ * 4 ^ k) := by gcongr
          _ = _ := by rw [h3, one_div, inv_pow]; field_simp
      have t : |S (k + 1) - S 0| ≤ |S (k + 1) - S k| + |S k - S 0| := by
        have := abs_add_le (S (k + 1) - S k) (S k - S 0); rwa [sub_add_sub_cancel] at this
      rw [pow_succ]; linarith
  refine (key n le_rfl).trans ?_
  have : (0:ℝ) ≤ (1 / 2) ^ n := by positivity
  rw [mul_div_assoc]; nlinarith

/-- The covariance above the scale `N - 2`. -/
theorem flD_tail {Nc : ℕ} (hN : 5 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (P N : ℕ) (σ aD a T Cb : ℝ), ∀ _ : NeZero L, 3 ≤ N →
    mom_Scale P L N (N - 2) (N - 2) σ aD a T 1 → 0 < Cb → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) →
    |cov_C (L ^ N) aD a 0 0 - st_wj Nc L N (N - 2) σ aD a 0 0| ≤ A * (1 + Cb) / (L : ℝ) ^ (2 * N) := by
  obtain ⟨C, hC0, hC⟩ := lsB_rem (cov_cut_f0 (by omega : 2 ≤ Nc)) hN (cov_f0_zero Nc)
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  refine ⟨C * (4 * (L:ℝ) ^ 6), by positivity, fun P N σ aD a T Cb _ hN3 K hCb hab => ?_⟩
  have pN : 0 < (L:ℝ) ^ (2 * N) := by positivity
  have ha : 0 < a := by
    have : 0 < a * (L:ℝ) ^ (2 * N) := (inv_pos.2 hCb).trans_le hab
    exact pos_of_mul_pos_left this pN.le
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have e2 : m + 3 - 2 = m + 1 := by omega
  rw [e2]
  have σL : 1 ≤ σ * L := by
    have := mul_lt_mul_of_pos_right K.hσ hL0
    rw [inv_mul_cancel₀ hL0.ne'] at this; exact this.le
  have pm : (1:ℝ) ≤ (L:ℝ) ^ m := one_le_pow₀ (by linarith)
  have tj : cov_Tj L σ (m + 1) = σ * L ^ (m + 1) / 2 := by simp [cov_Tj]
  have hT : (L:ℝ) ^ m / 2 ≤ cov_Tj L σ (m + 1) := by
    rw [tj]
    have : (L:ℝ) ^ m ≤ σ * L * L ^ m := le_mul_of_one_le_left (by positivity) σL
    have e : σ * (L:ℝ) ^ (m + 1) = σ * L * L ^ m := by ring
    rw [e]; linarith
  have h := hC (L ^ (m + 3)) aD a (cov_Tj L σ (m + 1)) K.hD ha K.ha1 (by linarith) 0 0
  have ew : st_wj Nc L (m + 3) (m + 1) σ aD a 0 0 =
      cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ (m + 3))) aD a 0 (cov_Tj L σ (m + 1)) (0 - 0) := by
    rw [st_wj_eq (by omega : 2 ≤ Nc) L (m + 3) (m + 1) K.σ0.le]
  rw [ew]
  refine h.trans ?_
  have T0 : 0 < (L:ℝ) ^ m / 2 := by positivity
  have h1 : ((cov_Tj L σ (m + 1)) ^ 2)⁻¹ ≤ 4 * (L:ℝ) ^ 6 / (L:ℝ) ^ (2 * (m + 3)) := by
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ T0.le hT 2)).trans (le_of_eq ?_)
    rw [show 2 * (m + 3) = m * 2 + 6 by ring, pow_add, pow_mul]; field_simp; norm_num
  have h2 : ((((L ^ (m + 3) : ℕ) : ℝ)) ^ 4 * a)⁻¹ ≤ Cb / (L:ℝ) ^ (2 * (m + 3)) := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    have e : (((L ^ (m + 3) : ℕ) : ℝ)) ^ 4 * a = a * (L:ℝ) ^ (2 * (m + 3)) * (L:ℝ) ^ (2 * (m + 3)) := by push_cast; ring
    rw [e, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hab pN.le
  have l6 : (1:ℝ) ≤ 4 * (L:ℝ) ^ 6 := (by norm_num : (1:ℝ) ≤ 4 * 1).trans (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by norm_num))
  calc _ ≤ C * (4 * (L:ℝ) ^ 6 / (L:ℝ) ^ (2 * (m + 3)) + Cb / (L:ℝ) ^ (2 * (m + 3))) := by gcongr
    _ ≤ C * (4 * (L:ℝ) ^ 6 / (L:ℝ) ^ (2 * (m + 3)) + 4 * (L:ℝ) ^ 6 * Cb / (L:ℝ) ^ (2 * (m + 3))) := by
        gcongr; exact le_mul_of_one_le_left hCb.le l6
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Package F6.** -/
theorem flD_ctr {Nc L N J : ℕ} [NeZero L] {q : st_Prm} {Cp σ aD a CR Cb C A A1 gs : ℝ} (hNc : 5 ≤ Nc) (hl : 1 ≤ (q.l₀ : ℝ)) (hC : 1 ≤ C) (hA : 1 ≤ A) (hA1 : 0 ≤ A1) (hCb : 1 ≤ Cb)
    (hup : ∀ (P N j : ℕ) (σ aD a : ℝ), ∀ _ : NeZero L, mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 →
      |st_wj Nc L N (j + 1) σ aD a (0 : norm_Site 4 (L ^ N)) 0 - st_wj Nc L N j σ aD a (0 : norm_Site 4 (L ^ N)) 0| * ((L : ℝ) ^ 2) ^ j ≤ A)
    (htail : ∀ (P N : ℕ) (σ aD a T Cb : ℝ), ∀ _ : NeZero L, 3 ≤ N → mom_Scale P L N (N - 2) (N - 2) σ aD a T 1 → 0 < Cb → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) →
      |cov_C (L ^ N) aD a 0 0 - st_wj Nc L N (N - 2) σ aD a 0 0| ≤ A1 * (1 + Cb) / (L : ℝ) ^ (2 * N))
    (hP : ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
      ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
      st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
      flP_Pk q g gp C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb)
    (hg1 : gs ≤ 1) (hg4 : gs * (L : ℝ) ^ 4 < 1) (hJN : J + 2 ≤ N)
    (Ok : (⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ : fl_Par).Ok) (hab : Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N))
    {g : ℕ → ℝ} {Vb : ℕ → st_Pot L N} {Kb : ∀ j, st_Act L N j} {γ : ℕ → ℂ} (hg : g 0 ≤ gs)
    (hb : fl_Bgd ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ CR Cb g Vb Kb γ) (hJ : (L : ℝ) ^ (2 * J) ≤ g J * (L : ℝ) ^ (2 * N)) :
    |(2 * Vb J 0 two).re + 3 * (4 * Vb J 0 four).re * (cov_C (L ^ N) aD a 0 0 - st_wj Nc L N J σ aD a 0 0)| ≤
      (2 * (2 * (C + C ^ 3) + 3 * Cb * A) + Cb * (L : ℝ) ^ 4 + 12 * A1 * (1 + Cb)) * g J ^ 2 / (L : ℝ) ^ (2 * J) := by
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hL0 : (0:ℝ) < L := by linarith
  have sc : ∀ j ≤ N - 2, mom_Scale q.P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 := Ok.sc
  have g0 : ∀ j ≤ N - 2, 0 < g j := hb.g0
  have gr : ∀ j < N - 2, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j := hb.gr
  have mono : ∀ i k, i + k ≤ N - 2 → g (i + k) ≤ g i := fun i k => by
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro h; exact (gr (i + k) (by omega)).2.trans (ih (by omega))
  have ga : ∀ j ≤ N - 2, g j ≤ g 0 := fun j hj => by have := mono 0 j (by omega); rwa [zero_add] at this
  have bg : ∀ j ≤ N - 2, st_Bg q (g j) Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (Vb j) (Kb j) (γ j) := hb.bg
  have re : ∀ j ≤ N - 2, ∀ S, Vb j 0 S = ((Vb j 0 S).re : ℂ) := fun j hj S => Complex.ext (by simp) (by simpa using (bg j hj).dom.real 0 S)
  have eV : ∀ j < N - 2, Vb (j + 1) = st_oV (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (γ j) (Vb j) (Kb j) := hb.Vs
  set w : ℕ → ℝ := fun j => st_wj Nc L N j σ aD a (0 : norm_Site 4 (L ^ N)) 0 with hw
  set c : ℝ := cov_C (L ^ N) aD a 0 0 with hc
  have h2 : ∀ j, (2 * Vb j 0 two).re = 2 * (Vb j 0 two).re := fun j => by simp
  have h4 : ∀ j, (4 * Vb j 0 four).re = 4 * (Vb j 0 four).re := fun j => by simp
  have step : ∀ j < N - 2, |(Vb (j + 1) 0 two).re - ((Vb j 0 two).re + 6 * (w (j + 1) - w j) * (Vb j 0 four).re)| * ((L : ℝ) ^ 2) ^ j ≤ (C + C ^ 3) * g j ^ 2 := fun j hj => by
    obtain ⟨b, hV⟩ := flP_bgV (by omega) (bg j hj.le)
    have pk := hP N j σ aD a _ (sc j hj.le) _ _ (g0 j hj.le) ((ga j hj.le).trans hg) (gr j hj).1 (by linarith [(gr j hj).2, g0 j hj.le]) _ _ _ (bg j hj.le)
    exact (flP_bgst (a4' := (Vb (j + 1) 0 four).re) (a2' := (Vb (j + 1) 0 two).re) hl hC (g0 j hj.le) ((ga j hj.le).trans (hg.trans hg1)) pk
      (flP_Cv_of (Nc := Nc) (by omega) (sc j hj.le)) hV (by rw [← re (j + 1) hj, eV j hj]) (by rw [← re (j + 1) hj, eV j hj])).2
  have gJ := g0 J (by omega)
  set G : ℝ := (4 * Vb J 0 four).re with hG
  have G0 : 0 ≤ G := by have := (bg J (by omega)).dom.g_lo 0; rw [← hG] at this; linarith
  have G1 : G ≤ 4 * g J := (bg J (by omega)).dom.g_hi 0
  set Λ := ((L : ℝ) ^ 2) ^ J with hΛ
  have Λ0 : 0 < Λ := by positivity
  have eΛ : (L : ℝ) ^ (2 * J) = Λ := by rw [hΛ, pow_mul]
  set D := (2 * (C + C ^ 3) + 3 * Cb * A) * g J ^ 2 with hD
  have D0 : 0 ≤ D := by positivity
  set S : ℕ → ℝ := fun k => (2 * Vb (J + k) 0 two).re + 3 * G * (c - w (J + k)) with hS
  have L81 : (81:ℝ) ≤ L := by exact_mod_cast (sc 0 (Nat.zero_le _)).hL
  obtain ⟨n, hn⟩ : ∃ n, N - 2 = J + n := ⟨N - 2 - J, by omega⟩
  have key := flD_sum (S := S) (n := n) (r := (L:ℝ) ^ 2) D0 Λ0 (by nlinarith) fun k hk => by
    have hj : J + k < N - 2 := by omega
    have s := step (J + k) hj
    have t := hup q.P N (J + k) σ aD a inferInstance (sc _ hj.le)
    have l : |(4 * Vb J 0 four).re - (4 * Vb (J + k) 0 four).re| ≤ Cb * (((J + k : ℕ) : ℝ) - J) * g J ^ 2 := hb.gl J (J + k) (by omega) hj.le
    rw [← hG, h4] at l
    push_cast at l; rw [add_sub_cancel_left] at l
    have pk : 0 < ((L : ℝ) ^ 2) ^ (J + k) := by positivity
    have eΛk : Λ * ((L:ℝ) ^ 2) ^ k = ((L : ℝ) ^ 2) ^ (J + k) := by rw [hΛ, pow_add]
    rw [eΛk, le_div_iff₀ pk]
    have gk : g (J + k) ^ 2 ≤ g J ^ 2 := pow_le_pow_left₀ (g0 _ hj.le).le (mono J k (by omega)) 2
    have e : S (k + 1) - S k = 2 * ((Vb (J + k + 1) 0 two).re - ((Vb (J + k) 0 two).re + 6 * (w (J + k + 1) - w (J + k)) * (Vb (J + k) 0 four).re)) +
        -(3 * (G - 4 * (Vb (J + k) 0 four).re) * (w (J + k + 1) - w (J + k))) := by
      simp only [hS, h2, ← add_assoc]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) pk.le).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by norm_num : (0:ℝ) < 3), add_mul]
    have u1 : 2 * |(Vb (J + k + 1) 0 two).re - ((Vb (J + k) 0 two).re + 6 * (w (J + k + 1) - w (J + k)) * (Vb (J + k) 0 four).re)| * ((L : ℝ) ^ 2) ^ (J + k) ≤
        2 * ((C + C ^ 3) * g J ^ 2) := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (s.trans ?_) (by norm_num); gcongr
    have u2 : 3 * |G - 4 * (Vb (J + k) 0 four).re| * |w (J + k + 1) - w (J + k)| * ((L : ℝ) ^ 2) ^ (J + k) ≤ 3 * (Cb * k * g J ^ 2) * A := by
      rw [mul_assoc]; exact mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num)) t (by positivity) (by positivity)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have v1 : 0 ≤ 2 * (C + C ^ 3) * g J ^ 2 * k := by positivity
    have v2 : 0 ≤ 3 * Cb * A * g J ^ 2 := by positivity
    calc _ ≤ 2 * ((C + C ^ 3) * g J ^ 2) + 3 * (Cb * k * g J ^ 2) * A := add_le_add u1 u2
      _ ≤ _ := by rw [hD]; linarith
  -- the last scale
  have N3 : 3 ≤ N := by
    by_contra hc'
    have hN2 : N = 2 := by omega
    have hJ0 : J = 0 := by omega
    subst hN2; subst hJ0
    have : g 0 * (L:ℝ) ^ 4 ≤ gs * (L:ℝ) ^ 4 := by gcongr
    norm_num at hJ; linarith
  have pN : 0 < (L:ℝ) ^ (2 * N) := by positivity
  have inv : 1 / (L:ℝ) ^ (2 * N) ≤ g J / Λ := by
    rw [div_le_div_iff₀ pN Λ0, one_mul, ← eΛ]; exact hJ
  have tl : |c - w (N - 2)| ≤ A1 * (1 + Cb) / (L : ℝ) ^ (2 * N) :=
    htail q.P N σ aD a _ Cb inferInstance N3 (sc _ le_rfl) (by linarith) hab
  have hν : ‖2 * Vb (N - 2) 0 two‖ ≤ Cb * g (N - 2) / (L : ℝ) ^ (2 * (N - 2)) := hb.νV _ le_rfl
  have eN : (L:ℝ) ^ (2 * N) = (L : ℝ) ^ (2 * (N - 2)) * (L:ℝ) ^ 4 := by rw [← pow_add]; congr 1; omega
  have gm : g (N - 2) ≤ g J := by rw [hn]; exact mono J n (by omega)
  have E1 : |(2 * Vb (N - 2) 0 two).re| ≤ Cb * (L:ℝ) ^ 4 * g J * (g J / Λ) := by
    refine (Complex.abs_re_le_norm _).trans (hν.trans ?_)
    calc _ ≤ Cb * g J / (L : ℝ) ^ (2 * (N - 2)) := by gcongr
      _ = Cb * (L:ℝ) ^ 4 * g J * (1 / (L:ℝ) ^ (2 * N)) := by rw [eN]; field_simp
      _ ≤ _ := by gcongr
  have E2 : |3 * G * (c - w (N - 2))| ≤ 12 * A1 * (1 + Cb) * g J * (g J / Λ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * G)]
    calc _ ≤ 3 * (4 * g J) * (A1 * (1 + Cb) / (L : ℝ) ^ (2 * N)) := by gcongr
      _ = 12 * A1 * (1 + Cb) * g J * (1 / (L:ℝ) ^ (2 * N)) := by ring
      _ ≤ _ := by gcongr
  have Sn : |S n| ≤ Cb * (L:ℝ) ^ 4 * g J * (g J / Λ) + 12 * A1 * (1 + Cb) * g J * (g J / Λ) := by
    simp only [hS]; rw [← hn]; exact (abs_add_le _ _).trans (add_le_add E1 E2)
  have S0 : |S 0| ≤ 2 * D / Λ + (Cb * (L:ℝ) ^ 4 * g J * (g J / Λ) + 12 * A1 * (1 + Cb) * g J * (g J / Λ)) := by
    have := abs_sub_abs_le_abs_sub (S 0) (S n)
    rw [abs_sub_comm] at this; linarith
  rw [eΛ]
  refine S0.trans (le_of_eq ?_)
  rw [hD]; field_simp; ring
end Rg
