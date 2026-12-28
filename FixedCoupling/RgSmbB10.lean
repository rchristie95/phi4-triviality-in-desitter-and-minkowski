import FixedCoupling.RgSmbB9
/-!
# P5, part 10: the reduced cube on atypical fields: `smb_aty`

-/
open MeasureTheory Filter Topology Finset
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- `χ_x³ - 3c₁χ_x - χ(J_x)³` in lattice units. -/
noncomputable def smb_cb (F : sm_Fam) (a : ℝ) (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ℝ := χ x ^ 3 - 3 * F.C1 a 0 0 * χ x - (∑ y, J x y * χ y) ^ 3
lemma smb_cb_pg (J : F.Site a → F.Site a → ℝ) (x : F.Site a) : smb_pg (smb_cb F a J x) :=
  (((smb_pg.coord x).pow 3).sub ((smb_pg.const _).mul (smb_pg.coord x))).sub ((smb_pg.lin (J x)).pow 3)
lemma smb_q3_cb (a0 : 0 < a) (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : sm_q3 J x χ = smb_cb F a J x χ / a ^ 3 := by
  unfold sm_q3 sm_Mx smb_cb sm_Fam.cc; field_simp

lemma smb_three {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (n : ℕ) : (x + y + z) ^ n ≤ 3 ^ n * (x ^ n + y ^ n + z ^ n) := by
  have key : ∀ m, 0 ≤ m → x ≤ m → y ≤ m → z ≤ m → m ^ n ≤ x ^ n + y ^ n + z ^ n → (x + y + z) ^ n ≤ 3 ^ n * (x ^ n + y ^ n + z ^ n) := fun m m0 h1 h2 h3 h => by
    calc _ ≤ (3 * m) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 3 ^ n * m ^ n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hx := pow_nonneg x0 n; have hy := pow_nonneg y0 n; have hz := pow_nonneg z0 n
  rcases le_total x y with h | h <;> rcases le_total y z with h' | h' <;> rcases le_total x z with h'' | h''
  all_goals first
    | exact key z z0 (by linarith) (by linarith) le_rfl (by linarith)
    | exact key y y0 (by linarith) le_rfl (by linarith) (by linarith)
    | exact key x x0 le_rfl (by linarith) (by linarith) (by linarith)

/-- Constants of the moments of the reduced cube. -/
noncomputable def smb_c8 (c C : ℝ) (m : ℕ) : ℝ := (1 + 3 * C) ^ (2 * m) * (3 ^ (2 * m) * (1 + ((2 * (3 * m) - 1)‼ : ℝ) * c ^ (3 * m) + ((2 * (3 * m) - 1)‼ : ℝ) * (4 * c) ^ (3 * m)))

lemma smb_cb_mom (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) {c C : ℝ} (c0 : 0 ≤ c) (C0 : 0 ≤ C) (hb : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ c / (smb_s F a : ℝ) ^ 2)
    (hc : |F.C1 a 0 0| ≤ C / (smb_s F a : ℝ) ^ 2) {J : F.Site a → F.Site a → ℝ} (J0 : ∀ x y, 0 ≤ J x y) (J1 : ∀ x, ∑ y, J x y ≤ 2) (x : F.Site a) (m : ℕ) :
    ∫ χ, (1 + |(smb_s F a : ℝ) ^ 3 * smb_cb F a J x χ|) ^ (2 * m) ∂F.law a t ≤ smb_c8 c C m := by
  have := A.pr
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  set s : ℝ := (smb_s F a : ℝ) with hs
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have m1 : ∫ χ, (s * χ x) ^ (2 * (3 * m)) ∂F.law a t ≤ ((2 * (3 * m) - 1)‼ : ℝ) * c ^ (3 * m) := by
    simp only [mul_pow]; rw [integral_const_mul]
    have h := A.nm (smb_dl x) (3 * m)
    simp only [smb_dl_ap] at h
    calc _ ≤ s ^ (2 * (3 * m)) * (((2 * (3 * m) - 1)‼ : ℝ) * (c / s ^ 2) ^ (3 * m)) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smb_GGk_nn B r0 _ _) (hb x) _) (by positivity)
      _ = _ := by rw [div_pow, ← pow_mul]; field_simp
  have m2 : ∫ χ, (s * ∑ y, J x y * χ y) ^ (2 * (3 * m)) ∂F.law a t ≤ ((2 * (3 * m) - 1)‼ : ℝ) * (4 * c) ^ (3 * m) := by
    simp only [mul_pow s]; rw [integral_const_mul]
    have h := A.nm (J x) (3 * m)
    have h2 : F.GGk a t (J x) (J x) ≤ 4 * c / s ^ 2 := by
      refine (smb_GGk_av B r0 hD hb (J x)).trans ?_
      have : ∑ y, |J x y| = ∑ y, J x y := sum_congr rfl fun y _ => abs_of_nonneg (J0 x y)
      rw [this]
      have j0 : 0 ≤ ∑ y, J x y := sum_nonneg fun y _ => J0 x y
      calc _ ≤ 2 ^ 2 * (c / s ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ j0 (J1 x) 2) (by positivity)
        _ = _ := by ring
    calc _ ≤ s ^ (2 * (3 * m)) * (((2 * (3 * m) - 1)‼ : ℝ) * (4 * c / s ^ 2) ^ (3 * m)) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smb_GGk_nn B r0 _ _) h2 _) (by positivity)
      _ = _ := by rw [div_pow, ← pow_mul]; field_simp
  have pw : ∀ χ : F.Fld a, (1 + |s ^ 3 * smb_cb F a J x χ|) ^ (2 * m) ≤ (1 + 3 * C) ^ (2 * m) * (3 ^ (2 * m) * (1 + (s * χ x) ^ (2 * (3 * m)) + (s * ∑ y, J x y * χ y) ^ (2 * (3 * m)))) := fun χ => by
    set Y := ∑ y, J x y * χ y
    have e : s ^ 3 * smb_cb F a J x χ = (s * χ x) ^ 3 - 3 * (s ^ 2 * F.C1 a 0 0) * (s * χ x) - (s * Y) ^ 3 := by unfold smb_cb; ring
    have hc' : |s ^ 2 * F.C1 a 0 0| ≤ C := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
      calc _ ≤ s ^ 2 * (C / s ^ 2) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = C := by field_simp
    set ξ := s * χ x; set η := s * Y
    have x3 : |ξ| ≤ 1 + |ξ| ^ 3 := by
      rcases le_total |ξ| 1 with h | h
      · linarith [pow_nonneg (abs_nonneg ξ) 3]
      · linarith [le_self_pow₀ h (show 3 ≠ 0 by norm_num)]
    have b1 : 1 + |s ^ 3 * smb_cb F a J x χ| ≤ (1 + 3 * C) * (1 + |ξ| ^ 3 + |η| ^ 3) := by
      rw [e]
      have h1 : |ξ ^ 3 - 3 * (s ^ 2 * F.C1 a 0 0) * ξ - η ^ 3| ≤ |ξ| ^ 3 + 3 * C * |ξ| + |η| ^ 3 := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_pow _ _).le ?_)) (abs_pow _ _).le)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
      have h2 : 3 * C * |ξ| ≤ 3 * C * (1 + |ξ| ^ 3) := mul_le_mul_of_nonneg_left x3 (by positivity)
      have h3 : 0 ≤ C * |η| ^ 3 := by positivity
      linarith
    have ev : ∀ z : ℝ, (|z| ^ 3) ^ (2 * m) = z ^ (2 * (3 * m)) := fun z => by rw [← pow_mul, show 3 * (2 * m) = 2 * (3 * m) by ring, pow_mul, sq_abs, ← pow_mul]
    calc _ ≤ ((1 + 3 * C) * (1 + |ξ| ^ 3 + |η| ^ 3)) ^ (2 * m) := pow_le_pow_left₀ (by positivity) b1 _
      _ = (1 + 3 * C) ^ (2 * m) * (1 + |ξ| ^ 3 + |η| ^ 3) ^ (2 * m) := mul_pow _ _ _
      _ ≤ (1 + 3 * C) ^ (2 * m) * (3 ^ (2 * m) * (1 ^ (2 * m) + (|ξ| ^ 3) ^ (2 * m) + (|η| ^ 3) ^ (2 * m))) := mul_le_mul_of_nonneg_left (smb_three zero_le_one (by positivity) (by positivity) _) (by positivity)
      _ = _ := by rw [one_pow, ev, ev]
  have p1 : smb_pg (F := F) (a := a) fun χ => (s * χ x) ^ (2 * (3 * m)) := ((smb_pg.const s).mul (smb_pg.coord x)).pow _
  have p2 : smb_pg (F := F) (a := a) fun χ => (s * ∑ y, J x y * χ y) ^ (2 * (3 * m)) := ((smb_pg.const s).mul (smb_pg.lin (J x))).pow _
  have i1 := p1.int A; have i2 := p2.int A
  have i3 : Integrable (fun χ : F.Fld a => 1 + (s * χ x) ^ (2 * (3 * m))) (F.law a t) := (integrable_const (1 : ℝ)).add i1
  have p3 : smb_pg (F := F) (a := a) fun χ => (1 + |s ^ 3 * smb_cb F a J x χ|) ^ (2 * m) := ((smb_pg.const 1).add ((smb_pg.const (s ^ 3)).mul (smb_cb_pg J x)).abs).pow _
  refine (integral_mono (p3.int A) (((i3.add i2).const_mul _).const_mul _) pw).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_const_mul, integral_add i3 i2, integral_add (integrable_const _) i1]
  unfold smb_c8
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

/-- `1 + |Λ⁻³ cube|`. -/
noncomputable def smb_gg (F : sm_Fam) (a : ℝ) (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ℝ := 1 + |(smb_s F a : ℝ) ^ 3 * smb_cb F a J x χ|

/-- **The reduced cube on atypical fields**: `∫ |Φ| (1+|Λ⁻³ cube|) 1_{atypical} ≤ K 𝖫^{-j} ‖Φ‖_p`. -/
theorem smb_aty (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (HT : sm_Ty F K) {p : ℝ} (p1 : 1 < p) (j : ℕ) : ∃ M K' : ℝ, 1 ≤ M ∧ 1 ≤ K' ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ J : F.Site a → F.Site a → ℝ, (∀ x y, 0 ≤ J x y) → (∀ x, ∑ y, J x y ≤ 2) → ∀ (x : F.Site a) (Φ : F.Fld a → ℝ), smb_pg Φ →
      let I := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ)
      Integrable (fun χ => |Φ χ| * (|smb_gg F a J x χ| * I χ)) (F.law a t) ∧
        ∫ χ, |Φ χ| * (|smb_gg F a J x χ| * I χ) ∂F.law a t ≤ F.nrm a t p Φ * (K' * (bx_LL a ^ j)⁻¹) := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨c, c1, hal⟩ := smb_al B D HD
  obtain ⟨Cc, hc1⟩ := D.c1
  have hq := Real.HolderConjugate.conjExponent p1
  set q := p.conjExponent with hqd
  have q1 : 1 < q := hq.symm.lt
  set m := ⌈q⌉₊ with hm
  have qm : q ≤ m := Nat.le_ceil q
  obtain ⟨M, M1, hP⟩ := HT (2 * m * j)
  have k0 : 0 ≤ smb_c8 c |Cc| (2 * m) := by unfold smb_c8; positivity
  refine ⟨M, √(smb_c8 c |Cc| (2 * m)) + 1, M1, by linarith [Real.sqrt_nonneg (smb_c8 c |Cc| (2 * m))], ?_⟩
  filter_upwards [hA, hal, hc1, D.pd, hP, smb_sz B] with a A hal c1' pd hP Z t ht J J0 J1 x Φ hΦ
  have A := A t ht.1
  have := A.pr
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have l0 : 0 < bx_LL a := by linarith [Z.l1]
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  have hc : |F.C1 a 0 0| ≤ |Cc| / (smb_s F a : ℝ) ^ 2 := by
    have h := c1'.2.2 0 (by omega) Fin.elim0 0
    simp only [es, norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, add_zero] at h
    refine h.trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity) (pow_le_pow_left₀ s0.le (le_max_left _ _) 2))
  set T := sh_Typ (F.par a) (F.m a) M (F.g a)
  have mT : MeasurableSet Tᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set g : F.Fld a → ℝ := smb_gg F a J x with hg
  have pg : smb_pg g := (smb_pg.const 1).add ((smb_pg.const _).mul (smb_cb_pg J x)).abs
  have g1 : ∀ χ, 1 ≤ g χ := fun χ => by simp only [hg, smb_gg]; linarith [abs_nonneg ((smb_s F a : ℝ) ^ 3 * smb_cb F a J x χ)]
  obtain ⟨h1, h2⟩ := smb_hol A hq hΦ pg mT
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ (smb_nrm_nn _))⟩
  have e2 : ∀ χ, Tᶜ.indicator (1 : F.Fld a → ℝ) χ ^ 2 = Tᶜ.indicator 1 χ := fun χ => by rcases smb_01 Tᶜ χ with c | c <;> rw [c] <;> norm_num
  have mI : AEStronglyMeasurable (Tᶜ.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (measurable_one.indicator mT).aestronglyMeasurable
  have iI : Integrable (Tᶜ.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (integrable_const (1 : ℝ)).indicator mT
  have I0 : ∀ χ, 0 ≤ Tᶜ.indicator (1 : F.Fld a → ℝ) χ := fun χ => Set.indicator_nonneg (fun _ _ => zero_le_one) χ
  have pm := pg.pow (2 * m)
  have cs := smb_cs (f := fun χ => g χ ^ m) (pg.pow m).1.aestronglyMeasurable mI (((pg.pow m).pow 2).int A) (by simp only [e2]; exact iI)
  simp only [e2] at cs
  rw [integral_indicator_one mT] at cs
  have mo := smb_cb_mom B A pd.2 (by linarith : 0 ≤ c) (abs_nonneg Cc) (hal t ht) hc J0 J1 x (2 * m)
  have mo2 : ∫ χ, (g χ ^ m) ^ 2 ∂F.law a t ≤ smb_c8 c |Cc| (2 * m) := by
    refine (integral_mono (((pg.pow m).pow 2).int A) ((pg.pow (2 * (2 * m))).int A) fun χ => ?_).trans mo
    dsimp only; rw [← pow_mul]; exact pow_le_pow_right₀ (g1 χ) (by omega)
  have h3 : ∫ χ, |g χ| ^ q * Tᶜ.indicator 1 χ ∂F.law a t ≤ √(smb_c8 c |Cc| (2 * m)) * √((bx_LL a ^ (2 * m * j))⁻¹) := by
    have i5 : Integrable (fun χ => |g χ ^ m * Tᶜ.indicator 1 χ|) (F.law a t) := by
      refine (((pg.pow m).int A).mono ((pg.pow m).1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => ?_)).abs
      change ‖g χ ^ m * Tᶜ.indicator (1 : F.Fld a → ℝ) χ‖ ≤ _
      rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rcases smb_01 Tᶜ χ with c | c <;> rw [c] <;> norm_num
    refine (integral_mono_of_nonneg (ae_of_all _ fun χ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (I0 χ)) i5 (ae_of_all _ fun χ => ?_)).trans (cs.trans (mul_le_mul (Real.sqrt_le_sqrt mo2) (Real.sqrt_le_sqrt (hP t ht)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    dsimp only
    have g0 : 0 ≤ g χ := by linarith [g1 χ]
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg g0 _) (I0 χ)), abs_of_nonneg g0]
    refine mul_le_mul_of_nonneg_right ?_ (I0 χ)
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (g1 χ) qm
  have e4 : √((bx_LL a ^ (2 * m * j))⁻¹) = ((bx_LL a ^ j)⁻¹) ^ m := by
    rw [show (bx_LL a ^ (2 * m * j))⁻¹ = (((bx_LL a ^ j)⁻¹) ^ m) ^ 2 by rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]; congr 2; ring, Real.sqrt_sq (by positivity)]
  rw [e4] at h3
  set z := (bx_LL a ^ j)⁻¹ with hz
  have z0 : 0 < z := by positivity
  have z1 : z ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Z.l1]))
  set κ := √(smb_c8 c |Cc| (2 * m)) with hκ
  have κ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have q0 : 0 < q := by linarith
  calc _ ≤ ((κ + 1) * z ^ m) ^ (1 / q) := by
        refine Real.rpow_le_rpow (integral_nonneg fun χ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (I0 χ)) (h3.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (κ + 1) ^ (1 / q) * (z ^ m) ^ (1 / q) := Real.mul_rpow (by linarith) (by positivity)
    _ ≤ (κ + 1) ^ (1 : ℝ) * (z ^ q) ^ (1 / q) := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_one q0).2 q1.le)) ?_ (by positivity) (by positivity)
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge z0 z1 qm
    _ = _ := by rw [Real.rpow_one, ← Real.rpow_mul z0.le, mul_one_div_cancel q0.ne', Real.rpow_one]
end Rg
