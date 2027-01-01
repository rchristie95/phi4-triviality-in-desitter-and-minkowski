import FixedCoupling.RgSmbA6
import FixedCoupling.RgSmbA7
import FixedCoupling.RgSmbA10
import FixedCoupling.RgSmbA11
import FixedCoupling.RgSmbA12
import FixedCoupling.RgSmbB9
import FixedCoupling.RgSmbB14
import FixedCoupling.RgSmcB2
import RealTime.MassNMono
/-!
# Negative `t` (added bare mass): the law of the coarse field and its typical fields

Copies of the statements of `FixedCoupling/RgSmbA6, RgSmbA7, RgSmbA10, RgSmbA11, RgSmbA12, RgSmbB9, RgSmbB14, RgSmcB2` for `-3/2 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Mass.N
open Rg

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}
/-- What is used at one spacing, for `t ≤ 0`: the facts of `t = 0`. -/
structure smb_Ok (F : sm_Fam) (a t : ℝ) : Prop extends Rg.smb_Ok F a 0 where
  tn : t ≤ 0

/-- **Cubes as weights**, with the sum `Q` at `t = 0`. -/
theorem smb_cov (B : sm_Base F) (O : smb_Ok F a t) {f p : F.Site a → ℝ} (p0 : ∀ x, 0 ≤ p x) {r : ℕ} (hf : ∀ y, |f y| ≤ ∑ x, p x * if y ∈ smb_cu x r then 1 else 0) :
    F.GG a t f f ≤ 256 * a ^ 8 * (∑ x, p x) ^ 2 * smb_Q F a 0 r :=
  (GG_le B (by linarith [O.r1]) O.tn f f).trans (Rg.smb_cov B O.tosmb_Ok p0 hf)

theorem smb_ball (B : sm_Base F) (O : smb_Ok F a t) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) {x : F.Site a} {R r : ℕ} (hr : 2 * r < F.L ^ F.N a)
    (hf : ∀ y, |f y| ≤ c) (hs : ∀ y, f y ≠ 0 → y ∈ smb_cu x R) :
    F.GG a t f f ≤ 256 * a ^ 8 * (c * ((2 * (R + r) + 1) / (r + 1)) ^ 4) ^ 2 * smb_Q F a 0 r :=
  (GG_le B (by linarith [O.r1]) O.tn f f).trans (Rg.smb_ball B O.tosmb_Ok c0 hr hf hs)

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}
/-- `r_a ∬ Ω³ G Ω³ ≤ S₀`. -/
lemma smb_S_GG (B : sm_Base F) (O : smb_Ok F a t) : F.ra a * F.GG a t (F.O3 a) (F.O3 a) ≤ F.S a 0 := by
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  rw [Rg.smb_S_GG B O.tosmb_Ok]
  exact mul_le_mul_of_nonneg_left (GG_le B r0 O.tn _ _) r0

lemma smb_Q_le_S (B : sm_Base F) (O : smb_Ok F a t) {r : ℕ} (h2 : a * r ≤ 8) : a ^ 8 * smb_Q F a 0 r ≤ 4 * (2049 / 2) ^ 6 * F.S a 0 :=
  Rg.smb_Q_le_S B O.tosmb_Ok h2

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}
structure smb_At (F : sm_Fam) (a t : ℝ) (k : ℕ) : Prop where
  O : smb_Ok F a t
  K : smb_Kn F a k
  a1 : a ≤ 1
  sd : ∀ r : ℕ, a * r ≤ 8 → 2 * r < F.L ^ F.N a
  pr : IsProbabilityMeasure (F.law a t)
  mi : ∀ n : ℕ, Integrable (fun χ => ‖χ‖ ^ n) (F.law a t)
  nm : ∀ (h : F.Site a → ℝ) (p : ℕ), ∫ χ, (∑ x, h x * χ x) ^ (2 * p) ∂F.law a t ≤ ((2 * p - 1)‼ : ℝ) * F.GGk a t h h ^ p

variable {k : ℕ}
/-- Polynomially bounded functions are integrable. -/
lemma smb_At.pint (A : smb_At F a t k) {f : F.Fld a → ℝ} (hf : Continuous f) {C : ℝ} {n : ℕ} (h : ∀ χ, |f χ| ≤ C * ‖χ‖ ^ n) : Integrable f (F.law a t) :=
  ((A.mi n).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

lemma smb_At.lint (A : smb_At F a t k) (h : F.Site a → ℝ) (n : ℕ) : Integrable (fun χ => (∑ x, h x * χ x) ^ n) (F.law a t) :=
  A.pint ((smb_lin_c h).pow n) (C := (∑ x, |h x|) ^ n) (n := n) fun χ => by rw [abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (smb_lin_le h χ) n

lemma smb_At.cs (A : smb_At F a t k) (h h' : F.Site a → ℝ) : ∫ χ, |(∑ x, h x * χ x) * ∑ x, h' x * χ x| ∂F.law a t ≤ smb_N F a t h * smb_N F a t h' := by
  have := A.pr
  exact smb_cs (smb_lin_c h).aestronglyMeasurable (smb_lin_c h').aestronglyMeasurable (A.lint h 2) (A.lint h' 2)

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}
section
variable {M : ℕ} [NeZero M]
end
variable {k k' : ℕ}
/-- The kernel of a difference. -/
lemma smb_dform (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6)
    {n : ℕ} (hn : n ≤ F.q.P + 4) (w : Fin n → Fin 4 × Bool) (x : F.Site a) :
    ((smb_s F a : ℝ) ^ n) ^ 2 * F.GGk a t (smb_dw w x) (smb_dw w x) ≤ smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2 := by
  have a0 := A.O.a0
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  set s := smb_s F a with hsd
  have Q0 := smb_Q_nn B (t := 0) (by linarith [A.O.r1]) s
  have e1 : ∀ u, F.kf a (smb_dw w x) u = norm_diffs w (fun z => F.kk a z u) x := fun u => (smb_dw_eq w _ x).symm
  have h1 := smb_ball B A.O (f := F.kf a (smb_dw w x)) (c := k' / (s : ℝ) ^ (4 + n)) (by positivity) (x := x) (R := (k + F.q.P + 4) * s) (r := s) (A.sd s (by linarith))
    (fun u => by rw [e1]; exact (Kd n hn w x).1 u) (fun u hu => by
      rw [e1] at hu
      obtain ⟨z, hz, hf⟩ := smb_diffs_loc w _ x hu
      refine smb_cu_mono ?_ (smb_cu_tri hz (A.K.ks z u hf))
      have : 1 ≤ s := A.K.s1
      calc n + k * s ≤ (F.q.P + 4) * s + k * s := by nlinarith
        _ = _ := by ring)
  have h4 : (2 * ((((k + F.q.P + 4) * s : ℕ) : ℝ) + s) + 1) / (s + 1) ≤ 2 * (k + F.q.P + 6) := by
    rw [div_le_iff₀ (by positivity)]; push_cast
    nlinarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
  have a8 : 0 < a ^ 8 := by positivity
  have h5 : a ^ 2 * (∑ u, ∑ v, |F.kf a (smb_dw w x) u| * F.G2 a t u v * |F.kf a (smb_dw w x) v|) ≤ 256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * (C * (s : ℝ) ^ 6) := by
    unfold sm_Fam.GG at h1
    have h6 : (∑ u, ∑ v, |F.kf a (smb_dw w x) u| * F.G2 a t u v * |F.kf a (smb_dw w x) v|) ≤ 256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * smb_Q F a 0 s := by
      refine le_of_mul_le_mul_left (h1.trans ?_) a8
      calc _ = a ^ 8 * (256 * (k' / (s : ℝ) ^ (4 + n) * ((2 * ((((k + F.q.P + 4) * s : ℕ) : ℝ) + s) + 1) / (s + 1)) ^ 4) ^ 2 * smb_Q F a 0 s) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ a ^ 2 * _ := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * (a ^ 2 * smb_Q F a 0 s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h7 : |∑ y, ∑ z, smb_dw w x y * F.DD a y z * smb_dw w x z| ≤ k' / (s : ℝ) ^ (2 + n + n) := by
    refine le_trans (le_of_eq ?_) (Kd n hn w x).2
    congr 1
    rw [smb_dw_eq]
    refine sum_congr rfl fun y _ => ?_
    rw [smb_dw_eq, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  unfold sm_Fam.GGk
  calc _ ≤ ((s : ℝ) ^ n) ^ 2 * (256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * (C * (s : ℝ) ^ 6) + k' / (s : ℝ) ^ (2 + n + n)) := mul_le_mul_of_nonneg_left (add_le_add h5 h7) (by positivity)
    _ = _ := by unfold smb_c2; rw [pow_add, pow_add, pow_add]; field_simp

/-- Moments of the differences. -/
lemma smb_dmom (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6)
    (p : ℕ) {n : ℕ} (hn : n ≤ F.q.P + 4) (w : Fin n → Fin 4 × Bool) (x : F.Site a) : Integrable (fun χ => |norm_diffs w χ x| ^ (2 * p)) (F.law a t) ∧
    ((smb_s F a : ℝ) ^ n) ^ (2 * p) * ∫ χ, |norm_diffs w χ x| ^ (2 * p) ∂F.law a t ≤ ((2 * p - 1)‼ : ℝ) * (smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2) ^ p := by
  have e : ∀ χ : F.Fld a, |norm_diffs w χ x| ^ (2 * p) = (∑ z, smb_dw w x z * χ z) ^ (2 * p) := fun χ => by rw [(even_two_mul p).pow_abs, smb_dw_eq]
  simp only [e]
  refine ⟨A.lint _ _, ?_⟩
  have g0 := smb_GGk_nn B (t := t) (by linarith [A.O.r1] : 0 ≤ F.ra a) (smb_dw w x) (smb_dw w x)
  calc _ ≤ ((smb_s F a : ℝ) ^ n) ^ (2 * p) * (((2 * p - 1)‼ : ℝ) * F.GGk a t (smb_dw w x) (smb_dw w x) ^ p) := mul_le_mul_of_nonneg_left (A.nm _ p) (by positivity)
    _ = ((2 * p - 1)‼ : ℝ) * (((smb_s F a : ℝ) ^ n) ^ 2 * F.GGk a t (smb_dw w x) (smb_dw w x)) ^ p := by rw [pow_mul, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (smb_dform B A Kd hs hQ hn w x) p) (by positivity)

lemma smb_Φ_I (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6) (p : ℕ) :
    Integrable (smb_Φ F.q.P (smb_s F a) p) (F.law a t) ∧ ∫ χ, smb_Φ F.q.P (smb_s F a) p χ ∂F.law a t ≤
      smb_nd F.q.P * ((2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 * (16 * (((2 * p - 1)‼ : ℝ) * (smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2) ^ p))))) := by
  set D := ((2 * p - 1)‼ : ℝ) * (smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2) ^ p with hD
  have mo := fun (i : smb_ix F.q.P) (y : F.Site a) => smb_Gq_I (μ := F.law a t) (S := smb_s F a) (q := 2 * p) (K := F.q.P + 4) (B := D) y (fun n hn w => smb_dmom B A Kd hs hQ p hn w y) [0, 1, 2, 3] i.1
    (by have := i.1.2; simp only [List.length_cons, List.length_nil]; omega) i.2
  have ii := fun i : smb_ix F.q.P => (((integrable_finsetSum univ fun y _ => (mo i y).1).const_mul ((smb_s F a : ℝ) ^ 4)⁻¹).const_mul ((2 ^ (2 * p)) ^ 4)).const_mul (((smb_s F a : ℝ) ^ (i.1 : ℕ)) ^ (2 * p))
  have card : (Fintype.card (F.Site a) : ℝ) = ((F.L ^ F.N a : ℕ) : ℝ) ^ 4 := by
    simp [ZMod.card]
  refine ⟨integrable_finsetSum _ fun i _ => ii i, ?_⟩
  unfold smb_Φ
  rw [integral_finsetSum _ fun i _ => ii i]
  refine (sum_le_card_nsmul _ _ ((2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 * (16 * D)))) fun i _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul]; rfl))
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ fun y _ => (mo i y).1]
  calc _ = (2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ y, ((smb_s F a : ℝ) ^ (i.1 : ℕ)) ^ (2 * p) * ∫ χ, smb_Gq (smb_s F a) (2 * p) [0, 1, 2, 3] (norm_diffs i.2 χ) y ∂F.law a t) := by rw [← mul_sum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        refine (sum_le_card_nsmul _ _ (16 * D) fun y _ => (mo i y).2.trans (le_of_eq (by norm_num))).trans (le_of_eq ?_)
        rw [nsmul_eq_mul, card_univ, card]

/-- **The probability of atypical fields, at one spacing.** -/
theorem smb_typ1 (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6)
    {M : ℝ} (u0 : 0 < sh_u M (F.g a)) {p : ℕ} (p1 : 1 ≤ p) :
    (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ smb_nd F.q.P * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4) * (16 * ((2 * p - 1)‼ : ℝ)) * (1024 * smb_c2 F.q.P k k' C / sh_u M (F.g a) ^ 2) ^ p := by
  have := A.pr
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have SM : smb_s F a ≤ F.L ^ F.N a := by have := A.sd (smb_s F a) (by linarith); omega
  obtain ⟨Φi, ΦI⟩ := smb_Φ_I B A Kd hs hQ p
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun χ => smb_Φ_nn F.q.P (smb_s F a) p χ) Φi ((sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p))
  have h5 : (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (F.law a t).real {χ | (sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p) ≤ smb_Φ F.q.P (smb_s F a) p χ} :=
    measureReal_mono fun χ hχ => smb_Φ_big A.K.s1 SM u0 p1 hχ
  have h6 : (0 : ℝ) < (sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p) := by positivity
  rw [mul_comm] at mk
  exact h5.trans (((le_div_iff₀ h6).2 (mk.trans ΦI)).trans (le_of_eq (smb_alg s0 u0 p)))

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}
/-- **Atypical fields are rare.** -/
theorem smb_typ (B : sm_Base F) (D : sm_Dict F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.RngN a t → smb_At F a t k) {C : ℝ} (C0 : 0 ≤ C) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.RngN a t →
    a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6 → (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ n)⁻¹ := by
  obtain ⟨k', hk'⟩ := smb_kd_ev D
  set c := smb_c2 F.q.P k k' C with hc
  have c0 : 0 ≤ c := by rw [hc]; unfold smb_c2; positivity
  set q : ℕ := 4 * F.pw + 14 + n + 1 with hq
  refine ⟨max 1 (8192 * c * Real.exp q), le_max_left _ _, ?_⟩
  set M := max 1 (8192 * c * Real.exp q) with hM
  have M1 : 1 ≤ M := le_max_left _ _
  filter_upwards [hk', hA, smb_sz B, sm_LL.eventually_ge_atTop (64 * smb_nd F.q.P * (F.L : ℝ) ^ 8)] with a Kd A Z big t ht hQ
  have A := A t ht
  have l := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have a0 := Z.a0
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  set x := Real.log (bx_LL a) with hx
  have x1 : 1 ≤ x := by rw [hx, Real.le_log_iff_exp_le l0]; linarith [Real.exp_one_lt_d9]
  have u2 : M * (x / 2) ≤ sh_u M (F.g a) ^ 2 := by
    unfold sh_u; rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith [Z.logg]))]; exact mul_le_mul_of_nonneg_left Z.logg (by linarith)
  have u0 : 0 < sh_u M (F.g a) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith [Z.logg]))
  have p1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have px : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have p2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le]
  refine (smb_typ1 B A Kd Z.hs hQ u0 p1).trans ?_
  set p := ⌈x⌉₊ with hp
  have h1 : ((2 * p - 1)‼ : ℝ) * (1024 * c / sh_u M (F.g a) ^ 2) ^ p ≤ (bx_LL a ^ q)⁻¹ := by
    calc _ ≤ (2 * p : ℝ) ^ p * (1024 * c / sh_u M (F.g a) ^ 2) ^ p := mul_le_mul_of_nonneg_right (smb_df p) (by positivity)
      _ = (2 * p * (1024 * c / sh_u M (F.g a) ^ 2)) ^ p := (mul_pow _ _ _).symm
      _ ≤ (Real.exp (-q)) ^ p := by
          refine pow_le_pow_left₀ (by positivity) ?_ p
          calc _ ≤ 2 * (2 * x) * (1024 * c / (M * (x / 2))) := by gcongr
            _ = 8192 * c / M := by field_simp; ring
            _ ≤ _ := by
                rw [div_le_iff₀ (by linarith), Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
                exact le_max_right _ _
      _ = Real.exp (-(q * p)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-(q * x)) := Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      _ = _ := by rw [Real.exp_neg, Real.exp_natCast_mul, hx, Real.exp_log l0]
  have h2 : ((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4 ≤ 4 * (F.L : ℝ) ^ 8 * bx_LL a ^ (4 * F.pw + 14) := by
    rw [div_le_iff₀ (by positivity)]
    have e : a * ((F.L ^ F.N a : ℕ) : ℝ) ≤ F.L * bx_LL a ^ (F.pw + 3) := by have := Z.sd; unfold sm_Fam.side at this; push_cast; exact this
    have e2 := pow_le_pow_left₀ (by positivity) e 4
    have e3 := pow_le_pow_left₀ zero_le_one (Z.lam B) 2
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a ^ 4)
    calc _ = (a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 4 * 1 := by ring
      _ ≤ (F.L * bx_LL a ^ (F.pw + 3)) ^ 4 * (2 * F.L ^ 2 * (a * smb_s F a) ^ 2 * bx_LL a) ^ 2 := mul_le_mul e2 (by linarith) zero_le_one (by positivity)
      _ = _ := by ring
  calc _ = smb_nd F.q.P * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4) * 16 * (((2 * p - 1)‼ : ℝ) * (1024 * c / sh_u M (F.g a) ^ 2) ^ p) := by ring
    _ ≤ smb_nd F.q.P * (4 * (F.L : ℝ) ^ 8 * bx_LL a ^ (4 * F.pw + 14)) * 16 * (bx_LL a ^ q)⁻¹ := by gcongr
    _ = (64 * smb_nd F.q.P * (F.L : ℝ) ^ 8) * (bx_LL a ^ (4 * F.pw + 14) * (bx_LL a ^ q)⁻¹) := by ring
    _ ≤ bx_LL a * (bx_LL a ^ (4 * F.pw + 14) * (bx_LL a ^ q)⁻¹) := mul_le_mul_of_nonneg_right big (by positivity)
    _ = _ := by rw [hq]; generalize 4 * F.pw + 14 = A; rw [pow_succ, pow_add]; field_simp

end

section
open MeasureTheory Filter Topology Finset
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
namespace smb_pg
variable {f g : F.Fld a → ℝ}
lemma int (hf : smb_pg f) (A : smb_At F a t k) : Integrable f (F.law a t) := by
  obtain ⟨cf, C, n, C1, hC⟩ := hf
  have := A.pr
  have i : Integrable (fun χ : F.Fld a => C * (2 ^ n * (1 + ‖χ‖ ^ n))) (F.law a t) := (((integrable_const 1).add (A.mi n)).const_mul _).const_mul _
  refine i.mono' cf.aestronglyMeasurable (ae_of_all _ fun χ => ?_)
  rw [Real.norm_eq_abs]
  refine (hC χ).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have n0 := norm_nonneg χ
  rcases le_total ‖χ‖ 1 with h | h
  · calc _ ≤ (2 : ℝ) ^ n * 1 := by rw [mul_one]; exact pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ _ := by gcongr; linarith [pow_nonneg n0 n]
  · calc _ ≤ (2 * ‖χ‖) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith

end smb_pg
lemma _root_.Rg.smb_pg.intN {f : F.Fld a → ℝ} (hf : Rg.smb_pg f) (A : smb_At F a t k) : Integrable f (F.law a t) := smb_pg.int hf A
end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
lemma smb_kf_hX (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) (v : F.Site a) : |F.kf a (smb_hX F a) v| ≤ smb_c10 k * (a ^ 3 * F.O3 a v) := by
  have a0 := A.O.a0
  unfold sm_Fam.kf
  have h : ∀ x, |smb_hX F a x * F.kk a x v| ≤ a ^ 3 * (2049 ^ 3 * F.O3 a v) * |F.kk a x v| := fun x => by
    by_cases h0 : F.kk a x v = 0
    · rw [h0]; simp
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold smb_hX
    rw [abs_of_pos (mul_pos (by positivity) (smb_O3_pos x))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := smb_Om_slow a0 (by push_cast; exact hr) (A.K.ks x v h0)
    unfold sm_Fam.O3; rw [← mul_pow]
    exact pow_le_pow_left₀ (smb_Om_pos x).le this 3
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans ?_)
  rw [← mul_sum]
  have := smb_O3_pos (F := F) (a := a) v
  calc _ ≤ a ^ 3 * (2049 ^ 3 * F.O3 a v) * (81 * k ^ 5) := mul_le_mul_of_nonneg_left ((smb_kk_sum A.K).2 v) (by positivity)
    _ = _ := by unfold smb_c10; ring

end

section
open MeasureTheory Filter Topology Finset
open scoped Matrix
namespace smc_Po
variable {V : Type*} [Fintype V] {f g : (V → ℝ) → ℝ}
end smc_Po
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
lemma smc_Po.int {f : F.Fld a → ℝ} (hf : smc_Po f) (A : smb_At F a t k) : Integrable f (F.law a t) := by
  have := A.pr
  obtain ⟨c, C, n, C0, h⟩ := hf
  refine Integrable.mono' (g := fun χ => C * (2 ^ n * (1 + ‖χ‖ ^ n))) ((((integrable_const (1 : ℝ)).add (A.mi n)).const_mul _).const_mul _) c.aestronglyMeasurable (ae_of_all _ fun χ => (h χ).trans (mul_le_mul_of_nonneg_left ?_ C0))
  have z := norm_nonneg χ
  rcases le_total ‖χ‖ 1 with q | q
  · calc _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg z n])
  · calc _ ≤ (2 * ‖χ‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * ‖χ‖ ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith
lemma _root_.Rg.smc_Po.intN {f : F.Fld a → ℝ} (hf : Rg.smc_Po f) (A : smb_At F a t k) : Integrable f (F.law a t) := smc_Po.int hf A

/-- Leaving out an event. -/
lemma smc_tail (A : smb_At F a t k) {f w : F.Fld a → ℝ} (hf : smc_Po f) (mw : AEStronglyMeasurable w (F.law a t)) {T : Set (F.Fld a)} (hT : MeasurableSet T) (h1 : ∀ χ, |w χ| ≤ 1) (h0 : ∀ χ ∉ T, w χ = 0) :
    |∫ χ, f χ * w χ ∂F.law a t| ≤ √(∫ χ, f χ ^ 2 ∂F.law a t) * √((F.law a t).real T) := by
  have := A.pr
  have m : MemLp f 2 (F.law a t) := (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).2 ((hf.pow 2).intN A)
  simpa using sh1_drop m mw hT zero_le_one h1 h0

end
end RealTime.Mass.N
