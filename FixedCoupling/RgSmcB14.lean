import FixedCoupling.RgSmcB13
import FixedCoupling.RgSmcB6
import FixedCoupling.RgSmcB5
import FixedCoupling.RgSmbB9
/-!
# Prop. S, part B14: crude bounds, used on the atypical fields only
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_GGk_add (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (f g : F.Site a → ℝ) : F.GGk a t (fun x => f x + g x) (fun x => f x + g x) ≤ 2 * F.GGk a t f f + 2 * F.GGk a t g g := by
  have s : ∀ h', F.GGk a t (fun x => f x + g x) h' ≤ F.GGk a t f h' + F.GGk a t g h' := fun h' => by
    have := smb_GGk_sup (t := t) B r0 (fun _ : Fin 2 => (1 : ℝ)) ![f, g] h'
    simpa [Fin.sum_univ_two] using this
  have h1 := s (fun x => f x + g x)
  rw [smb_GGk_symm hD f, smb_GGk_symm hD g] at h1
  have h2 := s f
  have h3 := s g
  have h4 := smb_GGk_cs (t := t) B r0 hD f g
  have h5 : F.GGk a t g f = F.GGk a t f g := smb_GGk_symm hD g f
  have n1 := smb_GGk_nn (t := t) B r0 f f
  have n2 := smb_GGk_nn (t := t) B r0 g g
  have h6 : √(F.GGk a t f f) * √(F.GGk a t g g) ≤ (F.GGk a t f f + F.GGk a t g g) / 2 := by
    nlinarith [sq_nonneg (√(F.GGk a t f f) - √(F.GGk a t g g)), Real.sq_sqrt n1, Real.sq_sqrt n2]
  linarith

lemma smc_dl_lin (x : F.Site a) (χ : F.Fld a) : ∑ y, smb_dl x y * χ y = χ x := smb_dl_ap x χ

/-- `∫ (X P_q)²`. -/
theorem smc_mq (B : sm_Base F) (A : smb_At F a t k) {v Gb c1 G : ℝ} (hv : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ v) (hc : |c1| ≤ v) {β : F.Site a → ℝ} (hβ : F.GGk a t β β ≤ Gb) (U : F.Site a → ℝ) :
    ∫ χ, ((∑ x, β x * χ x) * (G * ∑ y, (χ y ^ 3 - 3 * c1 * χ y) * U y)) ^ 2 ∂F.law a t ≤ 600 * G ^ 2 * (∑ y, |U y|) ^ 2 * (Gb * v ^ 3) := by
  have := A.pr
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have v0 : 0 ≤ v := (abs_nonneg _).trans hc
  have b0 := smb_GGk_nn (t := t) B r0 β β
  have Gb0 : 0 ≤ Gb := b0.trans hβ
  set X : F.Fld a → ℝ := fun χ => ∑ x, β x * χ x with hX
  set p : F.Site a → F.Fld a → ℝ := fun y χ => χ y ^ 3 - 3 * c1 * χ y with hp
  have pX : smc_Po X := smc_Po.lin β
  have pp : ∀ y, smc_Po (p y) := fun y => ((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * c1))
  have key : ∀ y, ∫ χ, (X χ * p y χ) ^ 2 ∂F.law a t ≤ 600 * (Gb * v ^ 3) := fun y => by
    have cs := smb_cs (μ := F.law a t) (pX.pow 2).1.aestronglyMeasurable ((pp y).pow 2).1.aestronglyMeasurable (((pX.pow 2).pow 2).int A) ((((pp y).pow 2).pow 2).int A)
    have e : ∀ χ, |X χ ^ 2 * p y χ ^ 2| = (X χ * p y χ) ^ 2 := fun χ => by rw [← mul_pow, abs_of_nonneg (sq_nonneg _)]
    simp only [e] at cs
    have m1 : ∫ χ, (X χ ^ 2) ^ 2 ∂F.law a t ≤ (2 * Gb) ^ 2 := by
      have := A.nm β 2
      norm_num [Nat.doubleFactorial] at this
      have e2 : ∀ χ, (X χ ^ 2) ^ 2 = (∑ x, β x * χ x) ^ 4 := fun χ => by simp only [hX]; ring
      simp only [e2]
      have := pow_le_pow_left₀ b0 hβ 2
      nlinarith [sq_nonneg Gb]
    have m2 : ∫ χ, (p y χ ^ 2) ^ 2 ∂F.law a t ≤ (300 * v ^ 3) ^ 2 := by
      have a1 := A.nm (smb_dl y) 6
      have a2 := A.nm (smb_dl y) 2
      norm_num [Nat.doubleFactorial] at a1 a2
      simp only [smc_dl_lin] at a1 a2
      have g0 := smb_GGk_nn (t := t) B r0 (smb_dl y) (smb_dl y)
      have b1 := pow_le_pow_left₀ g0 (hv y) 6
      have b2 := pow_le_pow_left₀ g0 (hv y) 2
      have i1 : Integrable (fun χ : F.Fld a => χ y ^ 12) (F.law a t) := ((smc_Po.coord y).pow 12).int A
      have i2 : Integrable (fun χ : F.Fld a => χ y ^ 4) (F.law a t) := ((smc_Po.coord y).pow 4).int A
      have c4 : c1 ^ 4 ≤ v ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hc 4
        rwa [show |c1| ^ 4 = c1 ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring] at this
      have h : ∫ χ, (p y χ ^ 2) ^ 2 ∂F.law a t ≤ ∫ χ, (8 * χ y ^ 12 + 648 * c1 ^ 4 * χ y ^ 4) ∂F.law a t :=
        integral_mono ((((pp y).pow 2).pow 2).int A) ((i1.const_mul 8).add (i2.const_mul _)) fun χ => by
          simp only [hp]
          have gen : ∀ s r : ℝ, ((s - r) ^ 2) ^ 2 ≤ 8 * s ^ 4 + 8 * r ^ 4 := fun s r => by
            nlinarith [sq_nonneg (s + r), sq_nonneg (s ^ 2 - r ^ 2), sq_nonneg ((s + r) ^ 2), mul_self_nonneg (s * r), sq_nonneg (s ^ 2 + r ^ 2 + 2 * s * r), sq_nonneg (s ^ 2 + r ^ 2 + 6 * s * r)]
          exact (gen _ _).trans (le_of_eq (by ring))
      rw [integral_add (i1.const_mul 8) (i2.const_mul _), integral_const_mul, integral_const_mul] at h
      have c0 : 0 ≤ c1 ^ 4 := by positivity
      calc _ ≤ _ := h
        _ ≤ 8 * (10395 * v ^ 6) + 648 * v ^ 4 * (3 * v ^ 2) := by gcongr; exacts [a1.trans (by gcongr), a2.trans (by gcongr)]
        _ = 85104 * v ^ 6 := by ring
        _ ≤ 90000 * v ^ 6 := by gcongr; norm_num
        _ = _ := by ring
    calc _ ≤ _ := cs
      _ ≤ (2 * Gb) * (300 * v ^ 3) := mul_le_mul (Real.sqrt_le_iff.2 ⟨by positivity, m1⟩) (Real.sqrt_le_iff.2 ⟨by positivity, m2⟩) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have pt : ∀ χ, (X χ * (G * ∑ y, p y χ * U y)) ^ 2 ≤ ∑ y, G ^ 2 * (∑ z, |U z|) * |U y| * (X χ * p y χ) ^ 2 := fun χ => by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (F.Site a)) (r := fun y => p y χ * U y) (f := fun y => |U y|) (g := fun y => |U y| * p y χ ^ 2) (fun y _ => abs_nonneg _) (fun y _ => by positivity) fun y _ => by
      refine le_of_eq ?_; rw [mul_pow, ← sq_abs (U y)]; ring
    calc _ = X χ ^ 2 * G ^ 2 * (∑ y, p y χ * U y) ^ 2 := by ring
      _ ≤ X χ ^ 2 * G ^ 2 * ((∑ y, |U y|) * ∑ y, |U y| * p y χ ^ 2) := by gcongr
      _ = _ := by generalize (∑ y, |U y|) = S; simp only [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have iy : ∀ y, Integrable (fun χ => G ^ 2 * (∑ z, |U z|) * |U y| * (X χ * p y χ) ^ 2) (F.law a t) := fun y => (((pX.mul (pp y)).pow 2).cmul _).int A
  have pS : smc_Po fun χ => (X χ * (G * ∑ y, p y χ * U y)) ^ 2 := (pX.mul ((smc_Po.sum univ fun y _ => (pp y).mul (smc_Po.const (U y))).cmul G)).pow 2
  calc _ ≤ ∫ χ, ∑ y, G ^ 2 * (∑ z, |U z|) * |U y| * (X χ * p y χ) ^ 2 ∂F.law a t := integral_mono (pS.int A) (integrable_finsetSum _ fun y _ => iy y) pt
    _ = ∑ y, G ^ 2 * (∑ z, |U z|) * |U y| * ∫ χ, (X χ * p y χ) ^ 2 ∂F.law a t := by rw [integral_finsetSum _ fun y _ => iy y]; exact sum_congr rfl fun y _ => integral_const_mul _ _
    _ ≤ ∑ y, G ^ 2 * (∑ z, |U z|) * |U y| * (600 * (Gb * v ^ 3)) := by
        have := sum_nonneg fun z (_ : z ∈ (univ : Finset (F.Site a))) => abs_nonneg (U z)
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (key y) (by positivity)
    _ = _ := by rw [← sum_mul, ← mul_sum]; ring

/-- `β = a³ (b - D Ω³)` for a bump. -/
noncomputable def smc_w (F : sm_Fam) (a : ℝ) (b : F.Site a → ℝ) (y : F.Site a) : ℝ := a ^ 3 * (b y - smc_D a b * F.O3 a y)

/-- All averages together. -/
theorem smc_crude (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (C₀ : ℝ) (C1 : 1 ≤ C₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    (∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ C * a ^ 2 * bx_LL a) ∧ |F.C1 a 0 0| ≤ C * a ^ 2 * bx_LL a ∧
    ∀ (x : F.Site a) (b : F.Site a → ℝ), smc_Bump C₀ (sm_Rb a) a x b → F.GGk a t (smc_w F a b) (smc_w F a b) ≤ C * bx_LL a ∧ a ^ 4 * ∑ y, |b y - smc_D a b * F.O3 a y| ≤ C := by
  obtain ⟨c, c1, hc⟩ := smb_al B D HD
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  obtain ⟨C2, hC2⟩ := D.c1
  set I := 81 * C₀ ^ 5 + 81 * C₀ ^ 5 * 40000 with hI
  have I1 : 1 ≤ I := by rw [hI]; have := one_le_pow₀ C1 (n := 5); linarith
  have cc : 1 ≤ c + |C2| := by linarith [abs_nonneg C2]
  have m1 : 1 ≤ I ^ 2 := one_le_pow₀ I1
  have m2 : 1 ≤ (c + |C2|) * cQ ^ 2 := one_le_mul_of_one_le_of_one_le cc (one_le_pow₀ cQ1)
  have IC : I ≤ I ^ 2 * ((c + |C2|) * cQ ^ 2) := (le_self_pow₀ I1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) m2)
  refine ⟨I ^ 2 * ((c + |C2|) * cQ ^ 2), one_le_mul_of_one_le_of_one_le m1 m2, ?_⟩
  filter_upwards [hc, hQ, hC2, smb_ok B, sma_ok B, smc_len_ev B 1] with a hc Q hC2 O ok l1 t ht
  have O := O t ht.1.1
  have a0 := O.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast Q.s1
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  have s2 : ((smb_s F a : ℝ) ^ 2)⁻¹ ≤ cQ ^ 2 * a ^ 2 * bx_LL a := by
    have h1 : (a * smb_s F a)⁻¹ ^ 2 ≤ cQ ^ 2 * bx_LL a := by
      calc _ ≤ (cQ * bx_LL a ^ (51 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) Q.as2 2
        _ = cQ ^ 2 * bx_LL a ^ (51 / 100 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
        _ ≤ cQ ^ 2 * bx_LL a ^ (1 : ℝ) := by gcongr; norm_num
        _ = _ := by rw [Real.rpow_one]
    calc _ = a ^ 2 * (a * smb_s F a)⁻¹ ^ 2 := by field_simp
      _ ≤ a ^ 2 * (cQ ^ 2 * bx_LL a) := by gcongr
      _ = _ := by ring
  have v1 : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ (c + |C2|) * (cQ ^ 2 * a ^ 2 * bx_LL a) := fun x => (hc t ht x).trans (by
    rw [div_eq_mul_inv]; gcongr; linarith [abs_nonneg C2])
  have fin : (c + |C2|) * (cQ ^ 2 * a ^ 2 * bx_LL a) ≤ I ^ 2 * ((c + |C2|) * cQ ^ 2) * a ^ 2 * bx_LL a := by
    calc _ = 1 * ((c + |C2|) * (cQ ^ 2 * a ^ 2 * bx_LL a)) := (one_mul _).symm
      _ ≤ I ^ 2 * ((c + |C2|) * (cQ ^ 2 * a ^ 2 * bx_LL a)) := by gcongr
      _ = _ := by ring
  refine ⟨fun x => (v1 x).trans fin, ?_, fun x b hb => ?_⟩
  · have h3 := hC2.2.2 0 (Nat.zero_le _) Fin.elim0 0
    simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, add_zero, es] at h3
    refine le_trans (h3.trans ?_) fin
    calc _ ≤ |C2| / (smb_s F a : ℝ) ^ 2 := by gcongr; exacts [le_abs_self _, le_max_left _ _]
      _ ≤ (c + |C2|) * (cQ ^ 2 * a ^ 2 * bx_LL a) := by rw [div_eq_mul_inv]; gcongr; linarith
  have aR : a ≤ sm_Rb a := by
    have : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast Q.s1
    have h := l1.2.1; nlinarith
  have i1 := smc_b1 hb a0 C1 l1.1 aR
  have bn := fun y => (hb y).1
  have D0 : 0 ≤ smc_D a b := by
    unfold smc_D; have := smc_vv24; have : 0 ≤ ∑ y, b y * smc_O a y := sum_nonneg fun y _ => mul_nonneg (bn y) (smc_O_pos y).le
    positivity
  have D1 : smc_D a b ≤ 81 * C₀ ^ 5 := by
    unfold smc_D
    rw [div_le_iff₀ (by linarith [smc_vv24])]
    have : a ^ 4 * ∑ y, b y * smc_O a y ≤ a ^ 4 * ∑ y, b y * 2 := by
      gcongr with y _; exacts [bn y, smc_O_le y]
    rw [← sum_mul] at this
    have p : 0 ≤ C₀ ^ 5 := by positivity
    nlinarith [smc_vv24]
  have i2 := smb_O3_sum (F := F) a0 Q.Z.a1
  have O3p : ∀ y : F.Site a, 0 ≤ F.O3 a y := fun y => pow_nonneg (smb_Om_pos y).le 3
  have i3 : a ^ 4 * ∑ y, |b y - smc_D a b * F.O3 a y| ≤ I := by
    calc _ ≤ a ^ 4 * ∑ y, (b y + smc_D a b * F.O3 a y) := by
          gcongr with y _
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (bn y), abs_of_nonneg (mul_nonneg D0 (O3p y))]
      _ = a ^ 4 * ∑ y, b y + smc_D a b * (a ^ 4 * ∑ y, F.O3 a y) := by rw [sum_add_distrib, ← mul_sum]; ring
      _ ≤ 81 * C₀ ^ 5 + 81 * C₀ ^ 5 * 40000 := by
          have : a ^ 4 * ∑ y, F.O3 a y ≤ 40000 := by rw [le_div_iff₀ (by positivity)] at i2; linarith
          have n3 : 0 ≤ a ^ 4 * ∑ y, F.O3 a y := mul_nonneg (by positivity) (sum_nonneg fun y _ => O3p y)
          gcongr
  refine ⟨?_, i3.trans IC⟩
  have hD := (sma_pd B ok).2
  refine (smb_GGk_av B r0 hD v1 _).trans ?_
  have e : ∑ y, |smc_w F a b y| = a⁻¹ * (a ^ 4 * ∑ y, |b y - smc_D a b * F.O3 a y|) := by
    unfold smc_w; simp only [abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]; rw [← mul_sum]; field_simp
  rw [e]
  have n0 : 0 ≤ a ^ 4 * ∑ y, |b y - smc_D a b * F.O3 a y| := by positivity
  calc _ ≤ (a⁻¹ * I) ^ 2 * ((c + |C2|) * (cQ ^ 2 * a ^ 2 * bx_LL a)) := by gcongr
    _ = _ := by field_simp
end Rg
