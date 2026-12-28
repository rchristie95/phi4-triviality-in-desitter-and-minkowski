import FixedCoupling.RgSmGl1
import FixedCoupling.RgNw4
import FixedCoupling.RgNw9

/-!
# (N), Newman's inequality for the coarse field, from the law of the coarse field

`sm_newk` : for arbitrary linear forms `∑ h_i χ` (lattice weights of any sign, so also differences `∇^βχ(y)`), kernel `|𝔨ᵀh| G |𝔨ᵀh'| + |h 𝔇 h'|`.
`sm_new`  : for `F.lin` with macroscopic weights and `F.GGb`.
Both are consequences of the fields `law`, `pd` of `sm_Dict`.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour
variable {F : sm_Fam} (B : sm_Base F)
include B

/-- The spins satisfy Newman's inequality. -/
lemma sm_mu_new (a t : ℝ) : nw_New (F.mu a t) fun (x : F.Site a) φ => φ x := by
  have hl : ∀ x : Tor ((F.T 0).n a), 0 < (fun _ => F.l : Tor ((F.T 0).n a) → ℝ) x := fun _ => B.l0
  have e : F.mu a t = nw_mu (fun _ => F.l) (fun x => (F.T 0).mass F.νc a t x + 8 + (0 : Tor ((F.T 0).n a) → ℝ) x) (bx_tK ((F.T 0).n a) + Matrix.diagonal 0) := by
    show bx_torP F.l ((F.T 0).mass F.νc a t) = _
    unfold bx_torP nw_mu
    simp only [bx_torE_weight F.l _ 0]
  rw [e]
  have d0 : Matrix.diagonal (0 : Tor ((F.T 0).n a) → ℝ) = 0 := Matrix.diagonal_zero
  refine nw_newman hl _ (fun x y _ => ?_) fun x y => ?_
  · rw [d0, add_zero]; exact bx_tK_nn x y
  · rw [d0, add_zero]; exact (bx_tK_symm.apply y x)

/-- `G ≥ 0`. -/
lemma sm_G2_nn {a t : ℝ} (r : 0 ≤ F.ra a) (x y : F.Site a) : 0 ≤ F.G2 a t x y := div_nonneg ((sm_mu_new B a t).two x y) (by positivity)

/-- **(N) for arbitrary linear forms of the coarse field.** -/
theorem sm_newk (D : sm_Dict F) : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ (n : ℕ) (h : Fin n → F.Site a → ℝ),
    |∫ χ, ∏ i, ∑ x, h i x * χ x ∂F.law a t| ≤ sm_W fun i j => F.GGk a t (h i) (h j) := by
  filter_upwards [sm_ev B, D.pd, D.law] with a ⟨a0, _, r1, _, _, _⟩ ⟨_, hD⟩ hlaw t ht n h
  have r0 : 0 < F.ra a := by linarith
  rw [(hlaw t ht).2, integral_map (by unfold Matrix.mulVec dotProduct; fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  have hW := (nw_wick_gauss (F.DD a)).lin (s := fun _ : Fin n => univ) (w := h)
  have key := nw_local (sm_mu_new B a t) hW (fun _ => univ) (fun i u => (√(F.ra a))⁻¹ * F.kf a (h i) u)
    (G := Sym2.lift ⟨fun i j => max (F.GGk a t (h i) (h j)) (F.GGk a t (h j) (h i)), fun i j => max_comm _ _⟩) (fun i j => ?_) univ
  · refine le_of_eq_of_le ?_ key
    congr 2; ext o
    refine prod_congr rfl fun i _ => ?_
    unfold nw_Y sm_Fam.kf
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
  · have K : F.GGk a t (h i) (h j) ≤ Sym2.lift ⟨fun i j => max (F.GGk a t (h i) (h j)) (F.GGk a t (h j) (h i)), fun i j => max_comm _ _⟩ s(i, j) := le_max_left _ _
    refine le_trans (le_of_eq ?_) K
    rw [nw_two_lin (nw_wick_gauss (F.DD a)).int]
    simp only [nw_cov_gauss hD]
    unfold sm_Fam.GGk sm_Fam.G2
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 r0))]
      have : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
      calc _ = ((√(F.ra a))⁻¹ * (√(F.ra a))⁻¹) * (|F.kf a (h i) u| * |F.kf a (h j) v| * ∫ ω, ω u * ω v ∂F.mu a t) := by ring
        _ = _ := by rw [this]; field_simp
    · congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

omit B in
/-- For macroscopic weights `GGk` is at most `GGb`. -/
lemma sm_GGk_le {a t : ℝ} (a0 : 0 < a) (G0 : ∀ x y, 0 ≤ F.G2 a t x y) (f f' : F.Site a → ℝ) : F.GGk a t (fun x => a ^ 3 * f x) (fun x => a ^ 3 * f' x) ≤ F.GGb a t f f' := by
  have t1 : ∀ (g : F.Site a → ℝ) u, |F.kf a (fun x => a ^ 3 * g x) u| ≤ ∑ x, a ^ 3 * |g x| * |F.kk a x u| := fun g u =>
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)])
  have e : F.GGb a t f f' = a ^ 2 * (∑ u, ∑ v, (∑ x, a ^ 3 * |f x| * |F.kk a x u|) * F.G2 a t u v * (∑ y, a ^ 3 * |f' y| * |F.kk a y v|)) + ∑ x, ∑ y, a ^ 3 * |f x| * |F.DD a x y| * (a ^ 3 * |f' y|) := by
    have e1 : ∀ u v, (∑ x, a ^ 3 * |f x| * |F.kk a x u|) * F.G2 a t u v * (∑ y, a ^ 3 * |f' y| * |F.kk a y v|) =
        ∑ x, ∑ y, a ^ 6 * (|f x| * (|F.kk a x u| * F.G2 a t u v * |F.kk a y v|) * |f' y|) := fun u v => by
      rw [sum_mul, sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    have e2 : ∑ u, ∑ v, ∑ x, ∑ y, a ^ 6 * (|f x| * (|F.kk a x u| * F.G2 a t u v * |F.kk a y v|) * |f' y|) =
        ∑ x, ∑ y, ∑ u, ∑ v, a ^ 6 * (|f x| * (|F.kk a x u| * F.G2 a t u v * |F.kk a y v|) * |f' y|) := by
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    simp only [e1]
    rw [e2]
    unfold sm_Fam.GGb sm_Fam.Gb
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_add, add_mul, mul_add, mul_sum, sum_mul, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, sum_mul, mul_sum, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    · field_simp
  rw [e]
  unfold sm_Fam.GGk
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (t1 f u) (G0 u v)) (t1 f' v) (abs_nonneg _) (mul_nonneg (sum_nonneg fun _ _ => by positivity) (G0 u v))
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]

/-- **(N) for the smeared coarse field.** -/
theorem sm_new (D : sm_Dict F) : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ (n : ℕ) (f : Fin n → F.Site a → ℝ),
    |∫ χ, ∏ i, F.lin a (f i) χ ∂F.law a t| ≤ sm_W fun i j => F.GGb a t (f i) (f j) := by
  filter_upwards [sm_ev B, sm_newk B D] with a ⟨a0, _, r1, _, _, _⟩ H t ht n f
  have G0 := fun x y => sm_G2_nn B (t := t) (show 0 ≤ F.ra a by linarith) x y
  have k := H t ht n fun i x => a ^ 3 * f i x
  have e : ∀ χ : F.Fld a, ∏ i, F.lin a (f i) χ = ∏ i, ∑ x, a ^ 3 * f i x * χ x := fun χ => prod_congr rfl fun i _ => by
    unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [e]
  refine k.trans (nw_W_mono (fun s => ?_) (fun s => ?_) univ)
  · induction s using Sym2.ind with
    | _ i j =>
      refine le_max_of_le_left ?_
      unfold sm_Fam.GGk
      exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G0 u v)) (abs_nonneg _))) (abs_nonneg _)
  · induction s using Sym2.ind with
    | _ i j => exact max_le_max (sm_GGk_le a0 G0 _ _) (sm_GGk_le a0 G0 _ _)
end Rg
