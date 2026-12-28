import FixedCoupling.RgBxTor
import FixedCoupling.RgBxMom
import FixedCoupling.RgShDef
import FixedCoupling.RgLat12

/-!
# Package S1, part 4: facts about the torus that hold for every spacing

`sh1_am` : measurability and moments of the averages; `sh1_subG` : Newman's inequality for `X`; `sh1_odd` : odd moments vanish; `sh1_fld_sum` : linearity;
`sh1_sobo_two` : `(2h, (-∇²+M²)⁻¹ 2h) = 4 (h, (-∇²+M²)⁻¹ h)`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg
open DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)

section
variable {n : ℕ} [NeZero n]

/-- The weights of `∫ h φ`. -/
noncomputable def sh1_w (a : ℝ) (h : C(S4, ℝ)) (x : Tor n) : ℝ := a ^ 3 * conf (bx_torY a x) ^ 3 * h (stereo (bx_torY a x))

lemma sh1_lin (a : ℝ) (h : C(S4, ℝ)) (φ : Tor n → ℝ) : bx_tfld a h φ = lin (sh1_w a h) φ := by
  unfold bx_tfld lin sh1_w
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma sh1_tame_int {g : ℝ} (hg : 0 < g) (ν : Tor n → ℝ) {p : (Tor n → ℝ) → ℝ} (hp : Tame p) : Integrable p (bx_torP g ν) := by
  have m : Measurable fun φ : Tor n → ℝ => Real.exp (-bx_torE g ν φ) := by unfold bx_torE; fun_prop
  have Z0 : 0 ≤ ∫ ψ : Tor n → ℝ, Real.exp (-bx_torE g ν ψ) := integral_nonneg fun _ => (Real.exp_pos _).le
  unfold bx_torP
  rw [integrable_withDensity_iff_integrable_smul' (m.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have i := (tame_int (b := fun x => ν x + 8 + (0 : Tor n → ℝ) x) (lam := fun _ => g) (fun _ => hg) (bx_tK n + Matrix.diagonal 0) hp).div_const (∫ ψ : Tor n → ℝ, Real.exp (-bx_torE g ν ψ))
  refine i.congr (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le Z0), smul_eq_mul, ← bx_torE_weight]; ring

lemma sh1_K_nn : EntryNonneg (bx_tK n + Matrix.diagonal (0 : Tor n → ℝ)) := fun x y => by
  rw [show Matrix.diagonal (0 : Tor n → ℝ) = 0 from Matrix.diagonal_zero, add_zero]; exact bx_tK_nn x y
lemma sh1_K_symm : (bx_tK n + Matrix.diagonal (0 : Tor n → ℝ)).IsSymm := by rw [show Matrix.diagonal (0 : Tor n → ℝ) = 0 from Matrix.diagonal_zero, add_zero]; exact bx_tK_symm

omit [NeZero n] in
lemma sh1_w_one {a : ℝ} (a0 : 0 < a) (x : Tor n) : 0 ≤ sh1_w a 1 x := by
  have := bx_conf_pos (bx_torY a x)
  unfold sh1_w; simp only [one_apply]; positivity
end

section
variable (T : bx_Fam) {g : ℝ} (hg : 0 < g) (νc a t : ℝ)
include hg

theorem sh1_prob : IsProbabilityMeasure (T.sys g νc a t).P := bx_torP_prob hg _

omit hg in
theorem sh1_meas (h : C(S4, ℝ)) : Measurable ((T.sys g νc a t).fld h) := by
  change Measurable fun φ => bx_tfld a h φ
  unfold bx_tfld; fun_prop

theorem sh1_am (h : C(S4, ℝ)) (m : ℕ) : Integrable (fun o => |(T.sys g νc a t).fld h o| ^ m) (T.sys g νc a t).P := by
  change Integrable (fun φ => |bx_tfld a h φ| ^ m) (bx_torP g (T.mass νc a t))
  simp only [sh1_lin]
  exact sh1_tame_int hg _ (tame_npow (lam := fun _ => g) (fun _ => hg) (tame_ln _).abs m)

omit hg in
theorem sh1_fld_sum {k : ℕ} (v : Fin k → ℝ) (h : Fin k → C(S4, ℝ)) (o : (T.sys g νc a t).Ω) :
    (T.sys g νc a t).fld (∑ i, v i • h i) o = ∑ i, v i * (T.sys g νc a t).fld (h i) o := by
  change bx_tfld a (∑ i, v i • h i) o = ∑ i, v i * bx_tfld a (h i) o
  unfold bx_tfld
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

omit hg in
theorem sh1_odd (m : ℕ) : ∫ o, (T.sys g νc a t).fld 1 o ^ (2 * m + 1) ∂(T.sys g νc a t).P = 0 := by
  change ∫ φ, bx_tfld a 1 φ ^ (2 * m + 1) ∂bx_torP g (T.mass νc a t) = 0
  rw [bx_tor_avg g _ 0]
  refine avg_odd _ _ _ fun φ => ?_
  have : bx_tfld a 1 (-φ) = -bx_tfld a 1 φ := by simp [bx_tfld]
  rw [this]; exact (Odd.neg_pow ⟨m, rfl⟩ _)

/-- **Newman's inequality for `X`.** -/
theorem sh1_subG (a0 : 0 < a) : lat_subG ((T.sys g νc a t).P.map ((T.sys g νc a t).fld 1)) (T.sys g νc a t).S := by
  have mX := sh1_meas T (g := g) νc a t 1
  have te : ∀ l : ℝ, Tame fun φ : Tor (T.n a) → ℝ => Real.exp (l * bx_tfld a 1 φ) := fun l => by
    simp only [sh1_lin]; exact tame_exps _ l
  have E : ∀ l : ℝ, ∫ φ, Real.exp (l * bx_tfld a 1 φ) ∂bx_torP g (T.mass νc a t) = avg (fun _ => g) (fun x => T.mass νc a t x + 8 + (0 : Tor (T.n a) → ℝ) x) (bx_tK (T.n a) + Matrix.diagonal 0) fun φ => Real.exp (l * bx_tfld a 1 φ) :=
    fun l => bx_tor_avg g _ 0 _
  have S2 : (T.sys g νc a t).S = avg (fun _ => g) (fun x => T.mass νc a t x + 8 + (0 : Tor (T.n a) → ℝ) x) (bx_tK (T.n a) + Matrix.diagonal 0) fun φ => bx_tfld a 1 φ ^ 2 := bx_tor_avg g _ 0 _
  have pos : ∀ l : ℝ, 0 ≤ l → ∫ φ, Real.exp (l * bx_tfld a 1 φ) ∂bx_torP g (T.mass νc a t) ≤ Real.exp (l ^ 2 * (T.sys g νc a t).S / 2) := fun l l0 => by
    have nm := bx_newman (b := fun x => T.mass νc a t x + 8 + (0 : Tor (T.n a) → ℝ) x) (lam := fun _ => g) (fun _ => hg) sh1_K_nn sh1_K_symm (H := l • sh1_w a 1) (fun x => mul_nonneg l0 (sh1_w_one a0 x))
    rw [bx_avg_smul_sq (lam := fun _ => g) (fun _ => hg)] at nm
    rw [E, S2]
    simp only [sh1_lin]
    simp only [Src.lin_smul] at nm
    exact nm
  have sym : ∀ l : ℝ, ∫ φ, Real.exp (-l * bx_tfld a 1 φ) ∂bx_torP g (T.mass νc a t) = ∫ φ, Real.exp (l * bx_tfld a 1 φ) ∂bx_torP g (T.mass νc a t) := fun l => by
    have o : avg (fun _ => g) (fun x => T.mass νc a t x + 8 + (0 : Tor (T.n a) → ℝ) x) (bx_tK (T.n a) + Matrix.diagonal 0) (fun φ => Real.exp (-l * bx_tfld a 1 φ) - Real.exp (l * bx_tfld a 1 φ)) = 0 :=
      avg_odd _ _ _ fun φ => by
        have : bx_tfld a 1 (-φ) = -bx_tfld a 1 φ := by simp [bx_tfld]
        rw [this, neg_mul_neg, mul_neg, neg_mul]; ring
    rw [avg_sub' (fun _ => hg) _ (te _) (te _), ← E, ← E] at o
    linarith
  intro l
  have i : Integrable (fun φ => Real.exp (l * bx_tfld a 1 φ)) (bx_torP g (T.mass νc a t)) := sh1_tame_int hg _ (te l)
  refine ⟨(integrable_map_measure (by fun_prop) mX.aemeasurable).2 i, ?_⟩
  rw [integral_map mX.aemeasurable (by fun_prop)]
  change ∫ φ, Real.exp (l * bx_tfld a 1 φ) ∂bx_torP g (T.mass νc a t) ≤ _
  rcases le_total 0 l with h | h
  · exact pos l h
  · have := pos (-l) (by linarith)
    rwa [sym, neg_sq] at this
end

lemma sh1_subG_mul {P : Measure ℝ} {s : ℝ} (h : lat_subG P s) (d : ℝ) : lat_subG (P.map fun y => d * y) (d ^ 2 * s) := fun l => by
  have m : Measurable fun y : ℝ => d * y := by fun_prop
  have e : ∀ y, Real.exp (l * (d * y)) = Real.exp (l * d * y) := fun y => by rw [mul_assoc]
  refine ⟨(integrable_map_measure (by fun_prop) m.aemeasurable).2 ?_, ?_⟩
  · simp only [Function.comp_def, e]; exact (h _).1
  · rw [integral_map m.aemeasurable (by fun_prop)]
    simp only [e]
    refine (h (l * d)).2.trans (le_of_eq ?_)
    congr 1; ring

/-- `bx_sobo` is homogeneous. -/
theorem sh1_sobo_two (M2 : ℝ) (h : S4 → ℝ) : bx_sobo M2 (fun p => h p + h p) = 4 * bx_sobo M2 h := by
  unfold bx_sobo
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  congr 1
  have q : ∀ (c : ℝ) (F : R5 → ℝ), ContDiff ℝ 2 F → ∫ p : S4, (c * F p) * (-sphLap (fun x => c * F x) p + M2 * (c * F p)) ∂area = c ^ 2 * ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area := fun c F hF => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [lap_smul hF]; ring
  ext v
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨_, ⟨fun x => 1 / 2 * F x, contDiff_const.mul hF, rfl⟩, ?_⟩
    have e1 : ∫ p : S4, h p * (1 / 2 * F p) ∂area = 1 / 2 * ∫ p : S4, h p * F p ∂area := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
    have e2 : ∫ p : S4, (h p + h p) * F p ∂area = 2 * ∫ p : S4, h p * F p ∂area := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
    rw [q _ F hF, e1, e2, smul_eq_mul]; ring
  · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    refine ⟨fun x => 2 * F x, contDiff_const.mul hF, ?_⟩
    have e2 : ∫ p : S4, (h p + h p) * (2 * F p) ∂area = 4 * ∫ p : S4, h p * F p ∂area := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
    dsimp only
    rw [q _ F hF, e2, smul_eq_mul]; ring

theorem sh1_soboB_self (M2 : ℝ) (h : C(S4, ℝ)) : sh_soboB M2 h h = bx_sobo M2 fun p => h p := by
  unfold sh_soboB; rw [sh1_sobo_two]; ring

lemma sh1_smooth_one : bx_Smooth 1 := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩

lemma sh1_smooth_sum {k : ℕ} (v : Fin k → ℝ) {h : Fin k → C(S4, ℝ)} (H : ∀ i, bx_Smooth (h i)) : bx_Smooth (∑ i, v i • h i) := by
  choose F hF e using H
  refine ⟨fun x => ∑ i, v i * F i x, ContDiff.sum fun i _ => contDiff_const.mul (hF i), fun p => ?_⟩
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, e]
end Rg
