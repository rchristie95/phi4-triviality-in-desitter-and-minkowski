import FixedCoupling.RgSmbA14
/-!
# P5, part 1: the force on typical fields, with the cubic and the gradient term kept

`smb_force2`: `D(-V₁+Q+E)(χ)[f] = -∑ G(χ³-3c₁χ) f + z̄ ∑ χ Δf + rest`, `|rest| ≤ (u/S) C u^N ∑ (g²/L^{2J} + pω) H`.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
open sY_Idx
section
variable {M : ℕ} [NeZero M]

/-- The coefficient of the gradient term. -/
noncomputable def smb_cz (zb : ℝ) : sY_Idx 4 → ℝ
  | dd p => if p.1.1 = p.1.2 then -zb / 2 else 0
  | _ => 0

lemma smb_cz_sum (zb : ℝ) (χ f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    ∑ S, smb_cz zb S * smb_dm S χ f x = -zb / 2 * ∑ μ : Fin 4, (f x * st_L μ χ x + χ x * st_L μ f x) := by
  classical
  rw [mul_sum]
  symm
  refine Finset.sum_of_injOn (fun μ : Fin 4 => (dd ⟨(μ, μ), le_rfl⟩ : sY_Idx 4)) (fun μ _ ν _ h => ?_) (fun _ _ => mem_coe.2 (mem_univ _)) (fun S _ hS => ?_) fun μ _ => ?_
  · simp only [sY_Idx.dd.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h; exact h.1
  · cases S with
    | dd p =>
      have : p.1.1 ≠ p.1.2 := fun h => hS ⟨p.1.1, mem_coe.2 (mem_univ _), by
        obtain ⟨⟨a, b⟩, hp⟩ := p; simp only at h; subst h; rfl⟩
      simp [smb_cz, this]
    | _ => simp [smb_cz]
  · simp [smb_cz, smb_dm, smb_D2]

lemma smb_L_ap (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : st_L μ f x = f (x + Pi.single μ 1) + f (x - Pi.single μ 1) - 2 * f x := by
  rw [smb_L_eq]
  have e1 : ∀ (g : norm_Site 4 M → ℝ) x, norm_diff (μ, true) g x = g (x + Pi.single μ 1) - g x := fun g x => rfl
  have e2 : ∀ (g : norm_Site 4 M → ℝ) x, norm_diff (μ, false) g x = g (x - Pi.single μ 1) - g x := fun g x => by
    change g (x + Pi.single μ (-1)) - g x = _; rw [Pi.single_neg, ← sub_eq_add_neg]
  rw [e1, e2, e2, add_sub_cancel_right]; ring

lemma smb_L_symm (μ : Fin 4) (f χ : norm_Site 4 M → ℝ) : ∑ x, f x * st_L μ χ x = ∑ x, χ x * st_L μ f x := by
  simp only [smb_L_ap, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ x, f x * χ (x + Pi.single μ 1) = ∑ x, χ x * f (x - Pi.single μ 1) := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 M)) fun x => χ x * f (x - Pi.single μ 1))
    exact sum_congr rfl fun x _ => by simp [mul_comm]
  have h2 : ∑ x, f x * χ (x - Pi.single μ 1) = ∑ x, χ x * f (x + Pi.single μ 1) := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subRight (Pi.single μ 1 : norm_Site 4 M)) fun x => χ x * f (x + Pi.single μ 1))
    exact sum_congr rfl fun x _ => by simp [mul_comm]
  rw [h1, h2]
  have h3 : ∑ x, f x * (2 * χ x) = ∑ x, χ x * (2 * f x) := sum_congr rfl fun x _ => by ring
  rw [h3]; ring
end

variable {E : fl_Par} {m : ℕ} {s C M g G p Cs : ℝ} {c' : ℕ} {t ω : E.Site → ℝ} {V₀ V : E.Pot} {K : E.Act E.J} {QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ} {ωQ : E.Site → ℝ}
  {Ker : ∀ i : Fin 33, E.Site → (Fin (2 * i + 1) → E.Site) → ℝ} {ϖ : E.Site → ℝ} {zb : ℝ}

/-- The constant. -/
noncomputable def smb_c6 (C Cs : ℝ) : ℝ := 1 + 60 * C + C * (1 + Cs) + C

/-- The local terms of `DV₁`, at one place. -/
lemma smb_loc2 (Co : sh_Coef E m s C g G p t ω V ϖ zb) (C0 : 0 ≤ C) (g0 : 0 ≤ g) (g1 : g ≤ 1) (s0 : 0 ≤ s) (sL : s * (E.L : ℝ) ^ E.J ≤ 1) (L1 : 1 ≤ (E.L : ℝ) ^ E.J) (LS : (E.L : ℝ) ^ E.J ≤ sh_S E m)
    {u : ℝ} (u1 : 1 ≤ u) {χ f : E.Site → ℝ} {x : E.Site} {H : ℝ} (hw : 0 ≤ p * ω x) (ht : |p * t x| ≤ p * ω x) (bχ : smb_B3 χ x (u / sh_S E m) (sh_S E m)) (bf : smb_B3 f x H (sh_S E m)) :
    |∑ S', (sh_U E m V x S').re * smb_dm S' χ f x - (G * (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb / 2 * ∑ μ : Fin 4, (f x * st_L μ χ x + χ x * st_L μ f x))| ≤
      u / sh_S E m * (1 + 60 * C) * u ^ 2 * (g ^ 2 / (E.L : ℝ) ^ (2 * E.J) + p * ω x) * H := by
  classical
  set S := sh_S E m with hS
  set LJ := (E.L : ℝ) ^ E.J with hLJ
  set w := p * ω x with hwd
  have p2 : (E.L : ℝ) ^ (2 * E.J) = LJ ^ 2 := by rw [hLJ, ← pow_mul, mul_comm]
  have eq : p * (LJ ^ 2) * ω x = LJ ^ 2 * w := by rw [hwd]; ring
  have S1 : 1 ≤ S := L1.trans LS
  have S0 : 0 < S := by linarith
  have LJ0 : 0 < LJ := by linarith
  have H0 : 0 ≤ H := (abs_nonneg _).trans bf.z
  have A0 : 0 < u / S := by positivity
  have AH : 0 ≤ u / S * H := by positivity
  have re : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  obtain ⟨b2, b4, bd1, bdd, bgg⟩ := smb_dm_le S1 bχ bf
  have q1 : LJ ^ 2 / S ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ LJ0.le LS 2
  have q2 : LJ / S ≤ 1 := (div_le_one S0).2 LS
  have u2 : 1 ≤ u ^ 2 := one_le_pow₀ u1
  have Cw : 0 ≤ C * w := by positivity
  have Cgw : C * g * w ≤ C * w := by nlinarith
  -- the difference as a sum of small coefficients
  set c : sY_Idx 4 → ℝ := fun S' => (sh_U E m V x S').re - smb_cz zb S' with hc
  have oth : ∀ S', S' ≠ two → S' ≠ four → |c S' * smb_dm S' χ f x| ≤ 2 * (C * w) * (u / S * H) := fun S' h2 h4 => by
    rw [abs_mul]
    cases S' with
    | one =>
      have : smb_dm one χ f x = 0 := rfl
      rw [this, abs_zero, mul_zero]; positivity
    | two => exact absurd rfl h2
    | four => exact absurd rfl h4
    | d1 i =>
      have h1 := (re _).trans (Co.done x i)
      rw [p2, eq] at h1
      have e : c (d1 i) = (sh_U E m V x (d1 i)).re := by simp [hc, smb_cz]
      rw [e]
      calc _ ≤ C * g * (LJ ^ 2 * w) / LJ * (2 * (u / S * H) / S) := mul_le_mul h1 (bd1 i) (abs_nonneg _) (by positivity)
        _ = 2 * (C * g * w) * (LJ / S) * (u / S * H) := by field_simp
        _ ≤ 2 * (C * w) * 1 * (u / S * H) := by gcongr
        _ = _ := by ring
    | dd i =>
      have h1 : |c (dd i)| ≤ C * g * (LJ ^ 2 * w) := by
        by_cases hi : i.1.1 = i.1.2
        · have h2 := (re _).trans (Co.ddiag x i hi)
          rw [p2, eq, Complex.sub_re, Complex.ofReal_re] at h2
          simpa [hc, smb_cz, hi] using h2
        · have h2 := (re _).trans (Co.doff x i hi)
          rw [p2, eq] at h2
          simpa [hc, smb_cz, hi] using h2
      calc _ ≤ C * g * (LJ ^ 2 * w) * (2 * (u / S * H) / S ^ 2) := mul_le_mul h1 (bdd i) (abs_nonneg _) (by positivity)
        _ = 2 * (C * g * w) * (LJ ^ 2 / S ^ 2) * (u / S * H) := by field_simp
        _ ≤ 2 * (C * w) * 1 * (u / S * H) := by gcongr
        _ = _ := by ring
    | gg i =>
      have h1 := (re _).trans (Co.dgg x i)
      rw [p2, eq] at h1
      have e : c (gg i) = (sh_U E m V x (gg i)).re := by simp [hc, smb_cz]
      rw [e]
      calc _ ≤ C * g * (LJ ^ 2 * w) * (2 * (u / S * H) / S ^ 2) := mul_le_mul h1 (bgg i) (abs_nonneg _) (by positivity)
        _ = 2 * (C * g * w) * (LJ ^ 2 / S ^ 2) * (u / S * H) := by field_simp
        _ ≤ 2 * (C * w) * 1 * (u / S * H) := by gcongr
        _ = _ := by ring
  have t2 : |c two * smb_dm two χ f x + 3 * G * sh_c1 E m * χ x * f x| ≤ (w + C * g ^ 2 / LJ ^ 2 + 2 * (C * w)) * (u / S * H) := by
    have h := congrArg Complex.re (Co.mass x)
    rw [Complex.ofReal_re] at h
    have e : (2 * sh_U E m V x two).re = 2 * (sh_U E m V x two).re := by simp
    rw [e] at h
    have e2 : c two * smb_dm two χ f x + 3 * G * sh_c1 E m * χ x * f x = (p * t x + ϖ x) * (χ x * f x) := by
      have e3 : c two = (sh_U E m V x two).re := by simp [hc, smb_cz]
      have : smb_dm two χ f x = 2 * χ x * f x := rfl
      rw [this, e3]; linear_combination (χ x * f x) * h
    rw [e2, abs_mul]
    have hϖ := Co.ϖb x
    rw [p2] at hϖ
    have h3 : C * (s * LJ + g) * w ≤ 2 * (C * w) := by
      calc _ = (s * LJ + g) * (C * w) := by ring
        _ ≤ 2 * (C * w) := mul_le_mul_of_nonneg_right (by linarith) Cw
    refine mul_le_mul ((abs_add_le _ _).trans (by linarith)) (by rw [abs_mul]; exact mul_le_mul bχ.z bf.z (abs_nonneg _) A0.le) (abs_nonneg _) (by positivity)
  have t4 : |c four * smb_dm four χ f x - G * χ x ^ 3 * f x| ≤ C * w * u ^ 2 * (u / S * H) := by
    have h2 := (re _).trans (Co.quart x)
    rw [p2, eq, Complex.sub_re, Complex.ofReal_re] at h2
    have e : (4 * sh_U E m V x four).re = 4 * (sh_U E m V x four).re := by simp
    rw [e] at h2
    have e2 : c four * smb_dm four χ f x - G * χ x ^ 3 * f x = (4 * (sh_U E m V x four).re - G) * (χ x ^ 3 * f x) := by
      have e3 : c four = (sh_U E m V x four).re := by simp [hc, smb_cz]
      have : smb_dm four χ f x = 4 * χ x ^ 3 * f x := rfl
      rw [this, e3]; ring
    rw [e2, abs_mul]
    calc _ ≤ C * g * (LJ ^ 2 * w) * ((u / S) ^ 3 * H) := mul_le_mul h2 (by rw [abs_mul, abs_pow]; exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) bχ.z 3) bf.z (abs_nonneg _) (by positivity)) (abs_nonneg _) (by positivity)
      _ = C * g * w * (LJ ^ 2 / S ^ 2) * u ^ 2 * (u / S * H) := by field_simp
      _ ≤ C * w * 1 * u ^ 2 * (u / S * H) := by gcongr
      _ = _ := by ring
  have ex : ∑ S', (sh_U E m V x S').re * smb_dm S' χ f x - (G * (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb / 2 * ∑ μ : Fin 4, (f x * st_L μ χ x + χ x * st_L μ f x)) =
      ∑ S' ∈ (univ.erase two).erase four, c S' * smb_dm S' χ f x + (c two * smb_dm two χ f x + 3 * G * sh_c1 E m * χ x * f x) + (c four * smb_dm four χ f x - G * χ x ^ 3 * f x) := by
    have e1 : ∑ S', c S' * smb_dm S' χ f x = ∑ S', (sh_U E m V x S').re * smb_dm S' χ f x + zb / 2 * ∑ μ : Fin 4, (f x * st_L μ χ x + χ x * st_L μ f x) := by
      have := smb_cz_sum zb χ f x
      simp only [hc, sub_mul, sum_sub_distrib]
      rw [this]; ring
    have e2 : ∑ S', c S' * smb_dm S' χ f x = ∑ S' ∈ (univ.erase two).erase four, c S' * smb_dm S' χ f x + c four * smb_dm four χ f x + c two * smb_dm two χ f x := by
      rw [sum_erase_add _ _ (by decide), sum_erase_add _ _ (mem_univ _)]
    linear_combination e2 - e1
  rw [ex]
  have c26 : ((((univ : Finset (sY_Idx 4)).erase two).erase four).card : ℝ) ≤ 26 := by
    have : (((univ : Finset (sY_Idx 4)).erase two).erase four).card ≤ 26 := by decide
    exact_mod_cast this
  have so : |∑ S' ∈ (univ.erase two).erase four, c S' * smb_dm S' χ f x| ≤ 26 * (2 * (C * w) * (u / S * H)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S' hS' => oth S' (mem_erase.1 (mem_erase.1 hS').2).1 (mem_erase.1 hS').1).trans ?_)
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right c26 (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add so t2)) t4).trans ?_)
  rw [p2]
  have gg : 0 ≤ g ^ 2 / LJ ^ 2 := by positivity
  have cgg : C * g ^ 2 / LJ ^ 2 = C * (g ^ 2 / LJ ^ 2) := by ring
  have key : 52 * (C * w) + (w + C * g ^ 2 / LJ ^ 2 + 2 * (C * w)) + C * w * u ^ 2 ≤ (1 + 60 * C) * u ^ 2 * (g ^ 2 / LJ ^ 2 + w) := by
    rw [cgg]
    have a1 : C * w ≤ C * w * u ^ 2 := le_mul_of_one_le_right Cw u2
    have a2 : w ≤ w * u ^ 2 := le_mul_of_one_le_right hw u2
    have a3 : C * (g ^ 2 / LJ ^ 2) ≤ C * (g ^ 2 / LJ ^ 2) * u ^ 2 := le_mul_of_one_le_right (by positivity) u2
    have a4 : 0 ≤ C * (g ^ 2 / LJ ^ 2) * u ^ 2 := by positivity
    have a5 : 0 ≤ (g ^ 2 / LJ ^ 2) * u ^ 2 := by positivity
    have a6 : 0 ≤ C * w * u ^ 2 := by positivity
    nlinarith
  calc _ = (52 * (C * w) + (w + C * g ^ 2 / LJ ^ 2 + 2 * (C * w)) + C * w * u ^ 2) * (u / S * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key AH
    _ = _ := by ring
end Rg
