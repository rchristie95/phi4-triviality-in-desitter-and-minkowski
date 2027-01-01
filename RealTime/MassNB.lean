import FixedCoupling.RgSmcC4
import FixedCoupling.RgSmcC5
import FixedCoupling.RgSmcC6
import FixedCoupling.RgSmcC7
import RealTime.MassNA
/-!
# Negative `t` (added bare mass): pairings and the list of sizes

Copies of the statements of `FixedCoupling/RgSmcC4, RgSmcC5, RgSmcC6, RgSmcC7` for `-3/2 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Mass.N
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
/-- Size. -/
theorem smc_Le_sz (B : sm_Base F) (A : smb_At F a t k) (hs : a * smb_s F a ≤ 1) {c C : ℝ} {r : ℕ} (c0 : 0 ≤ c) (C0 : 0 ≤ C) (hQ : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e) (z : F.Site a) :
    F.GGk a t (e z) (e z) ≤ (256 * (c * (2 * (r + 1) + 1) ^ 4) ^ 2 * C + c) / (smb_s F a : ℝ) ^ 2 := by
  have a0 := A.O.a0
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  set s := smb_s F a with hsd
  have Q0 := smb_Q_nn B (t := 0) (by linarith [A.O.r1]) s
  have h1 := smb_ball B A.O (f := F.kf a (e z)) (c := c / (s : ℝ) ^ 4) (by positivity) (x := z) (R := r * s) (r := s) (A.sd s (by linarith)) (H.k1 z) (H.k2 z)
  have h4 : (2 * (((r * s : ℕ) : ℝ) + s) + 1) / (s + 1) ≤ 2 * (r + 1) + 1 := by
    rw [div_le_iff₀ (by positivity)]; push_cast
    have : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith [mul_nonneg this s0.le]
  have h5 : a ^ 2 * (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * |F.kf a (e z) v|) ≤ 256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * (C * (s : ℝ) ^ 6) := by
    have h6 : (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * |F.kf a (e z) v|) ≤ 256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a 0 s := by
      have h7 : F.GG a t (F.kf a (e z)) (F.kf a (e z)) ≤ a ^ 8 * (256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a 0 s) := by
        refine h1.trans ?_
        calc _ ≤ 256 * a ^ 8 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a 0 s := by gcongr
          _ = _ := by ring
      unfold sm_Fam.GG at h7
      exact le_of_mul_le_mul_left h7 (by positivity)
    calc _ ≤ a ^ 2 * (256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a 0 s) := mul_le_mul_of_nonneg_left h6 (sq_nonneg a)
      _ = 256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * (a ^ 2 * smb_Q F a 0 s) := by ring
      _ ≤ _ := by gcongr
  unfold sm_Fam.GGk
  refine (add_le_add h5 (H.d3 z)).trans (le_of_eq ?_)
  rw [← hsd]; field_simp

/-- **Summation against a weight.** -/
theorem smc_Le_sum (B : sm_Base F) (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) (hs : a * smb_s F a ≤ 1) {c : ℝ} {r : ℕ} (c0 : 0 ≤ c) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e)
    {w W : F.Site a → ℝ} {b : ℝ} (b0 : 0 ≤ b) (w0 : ∀ z, 0 ≤ w z) (wb : ∀ z, w z ≤ b) (W0 : ∀ u, 0 ≤ W u) (hw : ∀ z u, u ∈ smb_cu z (r * smb_s F a) → w z ≤ W u) :
    a ^ 3 * ∑ z, w z * F.GGk a t (e z) (smb_hX F a) ≤ 81 * ((r : ℝ) + 1) ^ 4 * c * smb_c10 k * F.GG a t W (F.O3 a) + b * (40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := t) r0
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have c1 : 0 ≤ smb_c10 k := by linarith [smb_c10_1 A.K.k1]
  have hp : ∀ y, 0 ≤ smb_hX F a y := fun y => mul_nonneg (by positivity) (smb_O3_pos y).le
  obtain ⟨_, kc⟩ := smb_ksum (K := fun z u => F.kf a (e z) u) H.k1 H.k2 (A := 81 * ((r : ℝ) + 1) ^ 4 * c) fun x => (mul_le_mul_of_nonneg_right (smc_near2 x A.K.s1 r) (by positivity)).trans (le_of_eq (by field_simp))
  obtain ⟨_, dc⟩ := smb_ksum (K := fun z y => ∑ x, e z x * F.DD a x y) H.d1 H.d2 (A := 81 * ((r : ℝ) + 1) ^ 4 * c * (smb_s F a : ℝ) ^ 2) fun x => (mul_le_mul_of_nonneg_right (smc_near2 x A.K.s1 r) (by positivity)).trans (le_of_eq (by field_simp))
  have col : ∀ u, ∑ z, w z * |F.kf a (e z) u| ≤ 81 * ((r : ℝ) + 1) ^ 4 * c * W u := fun u => by
    calc _ ≤ ∑ z, W u * |F.kf a (e z) u| := sum_le_sum fun z _ => by
          by_cases h0 : F.kf a (e z) u = 0
          · rw [h0]; simp
          · exact mul_le_mul_of_nonneg_right (hw z u (H.k2 z u h0)) (abs_nonneg _)
      _ ≤ W u * (81 * ((r : ℝ) + 1) ^ 4 * c) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (kc u) (W0 u)
      _ = _ := mul_comm _ _
  have e1 : ∀ z, F.GGk a t (e z) (smb_hX F a) ≤ a ^ 2 * (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y := fun z => by
    unfold sm_Fam.GGk
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (smb_kf_hX A hr v) (mul_nonneg (abs_nonneg _) (G0 u v))) (by positivity)) ?_
    have : ∑ x, ∑ y, e z x * F.DD a x y * smb_hX F a y = ∑ y, (∑ x, e z x * F.DD a x y) * smb_hX F a y := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [sum_mul]
    rw [this]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hp y)]))
  have d : a ^ 3 * ∑ z, w z * ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y ≤ b * (40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) := by
    calc _ ≤ a ^ 3 * ∑ z, b * ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y := by
          gcongr with z _
          · exact sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hp y)
          · exact wb z
      _ = a ^ 3 * b * ∑ y, smb_hX F a y * ∑ z, |∑ x, e z x * F.DD a x y| := by
          rw [← mul_sum, sum_comm, mul_assoc]; simp only [mul_sum]
          exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      _ ≤ a ^ 3 * b * ∑ y, smb_hX F a y * (81 * ((r : ℝ) + 1) ^ 4 * c * (smb_s F a : ℝ) ^ 2) := by
          gcongr with y _
          · exact hp y
          · exact dc y
      _ = b * (81 * ((r : ℝ) + 1) ^ 4 * c) * (a * smb_s F a) ^ 2 * (a ^ 4 * ∑ y, F.O3 a y) := by
          rw [← sum_mul]; unfold smb_hX; rw [← mul_sum]; ring
      _ ≤ b * (81 * ((r : ℝ) + 1) ^ 4 * c) * 1 * (a ^ 4 * (40000 / a ^ 4)) := by
          gcongr
          · exact mul_nonneg (by positivity) (sum_nonneg fun y _ => (smb_O3_pos y).le)
          · exact pow_le_one₀ (by positivity) hs
          · exact smb_O3_sum a0 A.a1
      _ = _ := by field_simp
  calc _ ≤ a ^ 3 * ∑ z, w z * (a ^ 2 * (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y) := by
        gcongr with z _
        · exact w0 z
        · exact e1 z
    _ = smb_c10 k * a ^ 8 * (∑ u, ∑ v, (∑ z, w z * |F.kf a (e z) u|) * F.G2 a t u v * F.O3 a v) + a ^ 3 * ∑ z, w z * ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y := by
        have e2 : ∑ u, ∑ v, (∑ z, w z * |F.kf a (e z) u|) * F.G2 a t u v * F.O3 a v = ∑ z, ∑ u, ∑ v, w z * |F.kf a (e z) u| * F.G2 a t u v * F.O3 a v := by
          simp only [sum_mul]
          rw [sum_comm (s := (univ : Finset (F.Site a))) (f := fun z u => ∑ v, w z * |F.kf a (e z) u| * F.G2 a t u v * F.O3 a v)]
          exact sum_congr rfl fun u _ => sum_comm
        rw [e2]
        simp only [mul_add, sum_add_distrib]
        congr 1
        simp only [mul_sum]
        exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ ≤ smb_c10 k * a ^ 8 * (∑ u, ∑ v, (81 * ((r : ℝ) + 1) ^ 4 * c * W u) * F.G2 a t u v * F.O3 a v) + b * (40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)) d
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (col u) (G0 u v)) (smb_O3_pos v).le
    _ = _ := by
        congr 1
        unfold sm_Fam.GG; simp only [mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_of_nonneg (W0 u), abs_of_pos (smb_O3_pos v)]; ring

end

section
open MeasureTheory Filter Topology Finset
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
/-- The second moment of a product of letters, on a small set. -/
lemma smc_new_sm (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : n < 70) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {T : Set (F.Fld a)} (hT : MeasurableSet T) :
    Integrable (fun χ => |(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator 1 χ|) (F.law a t) ∧
    ∫ χ, |(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator 1 χ| ∂F.law a t ≤ smc_c9 D * √((F.law a t).real T) := by
  have := A.pr
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  have mI : AEStronglyMeasurable (T.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (measurable_one.indicator hT).aestronglyMeasurable
  have e2 : ∀ χ, T.indicator (1 : F.Fld a → ℝ) χ ^ 2 = T.indicator 1 χ := fun χ => by rcases smb_01 T χ with c | c <;> rw [c] <;> norm_num
  have cs := smb_cs pf.1.aestronglyMeasurable mI ((pf.pow 2).intN A) (by simp only [e2]; exact (integrable_const (1 : ℝ)).indicator hT)
  simp only [e2] at cs
  rw [integral_indicator_one hT] at cs
  refine ⟨?_, cs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
  · refine ((pf.intN A).mono (pf.1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => ?_)).abs
    change ‖(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator (1 : F.Fld a → ℝ) χ‖ ≤ _
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases smb_01 T χ with c | c <;> rw [c] <;> norm_num
  · refine le_trans (Real.sqrt_le_sqrt ?_) (smc_c9_le hn D).2
    set f : Fin (n + D) → F.Site a → ℝ := Fin.append h fun _ => hX with hf
    have e : ∀ χ : F.Fld a, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D = ∏ i, ∑ x, f i x * χ x := fun χ => by
      rw [Fin.prod_univ_add]; simp only [hf, Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin]
    simp only [e]
    exact smb_new_even B r0 hD H fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf, Fin.append_left]; exact h1 i
      · rw [hf, Fin.append_right]; exact hX1

/-- **The pairing lemma, with the cut-off.** -/
theorem smc_pr (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : n < 70) (on : Odd n) (oD : Odd D) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (h i) hX ≤ κ) {T : Set (F.Fld a)} (hT : MeasurableSet T) {Θ : F.Fld a → ℝ} (cΘ : Continuous Θ) (Θ0 : ∀ χ, 0 ≤ Θ χ) (Θ1 : ∀ χ, Θ χ ≤ 1) (ΘT : ∀ χ ∉ T, Θ χ = 1) :
    |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ ∂F.law a t| ≤ smc_c9 D * (κ + √((F.law a t).real T)) := by
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  have i1 := pf.intN A
  have i2 : Integrable (fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ) (F.law a t) := by
    refine i1.mono (pf.1.mul cΘ).aestronglyMeasurable (ae_of_all _ fun χ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_nonneg (Θ0 χ)]; exact Θ1 χ)
  obtain ⟨i3, b3⟩ := smc_new_sm (D := D) B A hD H hn h1 hX1 hT
  have b1 := smb_new_odd B r0 hD H on oD h1 hX1 κ0 hκ
  have b2 : |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D ∂F.law a t - ∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ ∂F.law a t| ≤ smc_c9 D * √((F.law a t).real T) := by
    rw [← integral_sub i1 i2]
    refine (smb_absint i3 fun χ => ?_).trans b3
    by_cases hχ : χ ∈ T
    · have : T.indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem hχ 1
      rw [this, mul_one, ← mul_one_sub, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith [Θ1 χ], by linarith [Θ0 χ]⟩)
    · rw [ΘT χ hχ, mul_one, sub_self, abs_zero]; exact abs_nonneg _
  have b4 := mul_le_mul_of_nonneg_right (smc_c9_le hn D).1 κ0
  have := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le b2)
  linarith

/-- The basic facts on the moments, at one `(a, t)`: `β² ≥ K(X, X)`. -/
structure smc_Mm (F : sm_Fam) (a t : ℝ) (k : ℕ) (β : ℝ) : Prop where
  B : sm_Base F
  A : smb_At F a t k
  hD : (F.DD a).PosSemidef
  N : smb_New F a t
  β1 : 1 ≤ β
  hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ β ^ 2

section
variable {β : ℝ} (W : smc_Mm F a t k β)
include W
lemma smc_Mm.r0 : 0 ≤ F.ra a := by linarith [W.A.O.r1]

lemma smc_Mm.X1 : F.GGk a t (fun x => β⁻¹ * smb_hX F a x) (fun x => β⁻¹ * smb_hX F a x) ≤ 1 := by
  have b0 : 0 < β := by linarith [W.β1]
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (by positivity)]
  calc _ ≤ β⁻¹ * (β⁻¹ * β ^ 2) := by gcongr; exact W.hX
    _ = 1 := by field_simp

lemma smc_nz {α : ℝ} (α0 : 0 < α) {e : F.Site a → ℝ} (h : F.GGk a t e e ≤ α ^ 2) : F.GGk a t (fun x => α⁻¹ * e x) (fun x => α⁻¹ * e x) ≤ 1 := by
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (by positivity)]
  calc _ ≤ α⁻¹ * (α⁻¹ * α ^ 2) := by gcongr
    _ = 1 := by field_simp

lemma smc_nx {α : ℝ} (α0 : 0 < α) (e : F.Site a → ℝ) : F.GGk a t (fun x => α⁻¹ * e x) (fun x => β⁻¹ * smb_hX F a x) = (α * β)⁻¹ * F.GGk a t e (smb_hX F a) := by
  have b0 : 0 < β := by linarith [W.β1]
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (by positivity), abs_of_pos (by positivity), smb_GGk_symm W.hD, mul_inv]; ring

/-- **The pairing of `n` letters of size `α` against `X^D Θ`.** -/
theorem smc_letters {n D : ℕ} (hn : n < 70) (on : Odd n) (oD : Odd D) {e : Fin n → F.Site a → ℝ} {α κ : ℝ} (α0 : 0 < α) (h1 : ∀ i, F.GGk a t (e i) (e i) ≤ α ^ 2) (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (e i) (smb_hX F a) ≤ κ)
    {T : Set (F.Fld a)} (hT : MeasurableSet T) {Θ : F.Fld a → ℝ} (cΘ : Continuous Θ) (Θ0 : ∀ χ, 0 ≤ Θ χ) (Θ1 : ∀ χ, Θ χ ≤ 1) (ΘT : ∀ χ ∉ T, Θ χ = 1) :
    |∫ χ, (∏ i, ∑ x, e i x * χ x) * (smc_X F a χ ^ D * Θ χ) ∂F.law a t| ≤ α ^ n * β ^ D * (smc_c9 D * ((α * β)⁻¹ * κ + √((F.law a t).real T))) := by
  have b0 : 0 < β := by linarith [W.β1]
  have h := smc_pr W.B W.A W.hD W.N hn on oD (h := fun i x => α⁻¹ * e i x) (hX := fun x => β⁻¹ * smb_hX F a x) (fun i => smc_nz W α0 (h1 i)) W.X1 (κ := (α * β)⁻¹ * κ) (by positivity)
    (fun i => by rw [smc_nx W α0]; gcongr; exact hκ i) hT cΘ Θ0 Θ1 ΘT
  have q : ∀ (c : ℝ) (e : F.Site a → ℝ) (χ : F.Fld a), ∑ x, c * e x * χ x = c * ∑ x, e x * χ x := fun c e χ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have e1 : ∀ χ : F.Fld a, (∏ i, ∑ x, e i x * χ x) * (smc_X F a χ ^ D * Θ χ) = α ^ n * β ^ D * ((∏ i, ∑ x, α⁻¹ * e i x * χ x) * (∑ x, β⁻¹ * smb_hX F a x * χ x) ^ D * Θ χ) := fun χ => by
    simp only [q, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, inv_pow, smc_X]
    field_simp
  simp only [e1]
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity)]
  gcongr

/-- The same without cut-off. -/
theorem smc_letters0 {n m : ℕ} (hn : n + 1 < 70) (on : Odd (n + 1)) {e : Fin (n + 1) → F.Site a → ℝ} {v κ : ℝ} (v0 : 0 ≤ v) (h1 : ∀ i, F.GGk a t (e i) (e i) ≤ v ^ 2) (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (e i) (smb_hX F a) ≤ κ) :
    |∫ χ, (∏ i, ∑ x, e i x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * v ^ n * β ^ (2 * m) * κ := by
  have b0 : 0 < β := by linarith [W.β1]
  have c0 := smc_c9_1 (2 * m + 1)
  have key : ∀ α : ℝ, v < α → |∫ χ, (∏ i, ∑ x, e i x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * α ^ n * β ^ (2 * m) * κ := fun α hα => by
    have α0 : 0 < α := v0.trans_lt hα
    have h := smc_letters W hn on (odd_two_mul_add_one m) α0 (fun i => (h1 i).trans (pow_le_pow_left₀ v0 hα.le 2)) κ0 hκ (T := ∅) MeasurableSet.empty (Θ := fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => le_rfl) fun _ _ => rfl
    simp only [mul_one, measureReal_empty, Real.sqrt_zero, add_zero] at h
    refine h.trans (le_of_eq ?_)
    rw [pow_succ α n, pow_succ β (2 * m)]; field_simp
  have cont : ∀ c : ℝ, Filter.Tendsto (fun α : ℝ => c * α ^ n * β ^ (2 * m) * κ) (𝓝[>] v) (𝓝 (c * v ^ n * β ^ (2 * m) * κ)) := fun c =>
    ((((continuous_const.mul (continuous_id.pow n)).mul continuous_const).mul continuous_const).tendsto v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (cont _) (eventually_nhdsWithin_of_forall fun α hα => key α hα)

/-- **Linear forms.** -/
theorem smc_lin1 (e : F.Site a → ℝ) (m : ℕ) : |∫ χ, (∑ x, e x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * β ^ (2 * m) * ∑ y, |e y| * smb_κ F a t y := by
  have g0 := smb_GGk_nn (t := t) W.B W.r0
  have h := smc_letters0 W (n := 0) (m := m) (by norm_num) (by norm_num) (e := fun _ => e) (v := √(F.GGk a t e e)) (Real.sqrt_nonneg _) (fun _ => by rw [Real.sq_sqrt (g0 e e)]) (g0 e _) fun _ => le_rfl
  simp only [univ_unique, prod_const, card_singleton, pow_one, pow_zero, mul_one, Nat.reduceAdd, card_univ, Fintype.card_fin] at h
  have c0 := smc_c9_1 (2 * m + 1)
  have b0 : 0 < β := by linarith [W.β1]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := smb_GGk_sup (t := t) W.B W.r0 e (fun y => smb_dl y) (smb_hX F a)
  rwa [smb_dl_sup] at this

/-- Moments. -/
theorem smc_mom (e : F.Site a → ℝ) {v : ℝ} (v0 : 0 ≤ v) (hv : F.GGk a t e e ≤ v ^ 2) (p D : ℕ) :
    ∫ χ, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ ((p + D + (p + D) - 1)‼ : ℝ) * (v ^ p * β ^ D) ^ 2 := by
  have b0 : 0 < β := by linarith [W.β1]
  have key : ∀ α : ℝ, v < α → ∫ χ, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ ((p + D + (p + D) - 1)‼ : ℝ) * (α ^ p * β ^ D) ^ 2 := fun α hα => by
    have α0 : 0 < α := v0.trans_lt hα
    set f : Fin (p + D) → F.Site a → ℝ := Fin.append (fun _ x => α⁻¹ * e x) fun _ x => β⁻¹ * smb_hX F a x with hf
    have h := smb_new_even W.B W.r0 W.hD W.N (h := f) fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf, Fin.append_left]; exact smc_nz W α0 (hv.trans (pow_le_pow_left₀ v0 hα.le 2))
      · rw [hf, Fin.append_right]; exact W.X1
    have q : ∀ (c : ℝ) (e : F.Site a → ℝ) (χ : F.Fld a), ∑ x, c * e x * χ x = c * ∑ x, e x * χ x := fun c e χ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    have e1 : ∀ χ : F.Fld a, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 = (α ^ p * β ^ D) ^ 2 * (∏ i, ∑ x, f i x * χ x) ^ 2 := fun χ => by
      rw [Fin.prod_univ_add]; simp only [hf, Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin, q, smc_X]
      rw [← mul_pow]; congr 1; simp only [mul_pow, inv_pow]; field_simp
    simp only [e1]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have cont : Filter.Tendsto (fun α : ℝ => ((p + D + (p + D) - 1)‼ : ℝ) * (α ^ p * β ^ D) ^ 2) (𝓝[>] v) (𝓝 (((p + D + (p + D) - 1)‼ : ℝ) * (v ^ p * β ^ D) ^ 2)) :=
    ((continuous_const.mul (((continuous_id.pow p).mul continuous_const).pow 2)).tendsto v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto cont (eventually_nhdsWithin_of_forall fun α hα => key α hα)

end
end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
/-- The sizes; `Pl` is the power of the logarithm that is absorbed in one factor `y`. -/
structure smc_Y (F : sm_Fam) (K0 : ℝ) (k Pl : ℕ) (a t : ℝ) : Prop where
  B : sm_Base F
  A : smb_At F a t k
  Z : smb_Sz F a
  ok : sma_Ok F a
  hD : (F.DD a).PosSemidef
  N : smb_New F a t
  tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y
  sC : (F.C1 a).IsSymm
  K1 : 1 ≤ K0
  kd : ∀ n ≤ F.q.P + 6, ∀ n' ≤ F.q.P + 6, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
      |norm_diffs w (fun z => F.kk a z y) x| ≤ K0 / (smb_s F a : ℝ) ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ K0 / (smb_s F a : ℝ) ^ (2 + n + n')
  qs : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ K0 * (smb_s F a : ℝ) ^ 6
  al : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ K0 / (smb_s F a : ℝ) ^ 2
  hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ K0 * (1 + F.S a 0)
  S0 : 0 ≤ F.S a 0
  S1 : 1 + F.S a 0 ≤ K0 * smb_y a ^ 100
  c1 : |F.C1 a 0 0| ≤ K0 / (smb_s F a : ℝ) ^ 2
  W : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K0 * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0
  li : (a * smb_s F a : ℝ)⁻¹ ≤ K0 * smb_y a ^ 51
  ls : a * smb_s F a ≤ K0 / smb_y a ^ 51
  hr : 4 * (a * ((k + F.q.P + 6) * smb_s F a)) ≤ 1
  hr' : 200 * (a * smb_s F a) ≤ 1
  a4 : a ≤ 1 / 4
  LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a
  gS : F.g a * smb_s F a ≤ (F.L : ℝ) ^ F.J a
  T0 : 0 ≤ smb_T F a t (4 * √(bx_LL a))
  T : smb_T F a t (4 * √(bx_LL a)) ≤ K0 * smb_y a ^ 168
  sd : bx_LL a ^ (F.pw + 3) ≤ F.side a
  pom : ∀ x, F.p a * F.om a x = F.Ct * a ^ 2 * F.th a x
  tau : -3 ≤ 2 * F.tau a t ∧ 2 * F.tau a t ≤ 0
  tl : ∀ y : F.Site a, F.nr a y ≤ bx_LL a → |F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2)| ≤ a ^ 2 * (K0 * (bx_LL a ^ 3 / F.side a ^ 2))
  z1 : 1 ≤ F.zs a
  z2 : F.zs a ≤ K0 * smb_y a ^ 67
  pl : ∀ n ≤ Pl, sm_pl a n ≤ smb_y a
  yb : K0 ≤ smb_y a

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
/-- The second part of the sizes. -/
structure smc_Yy (F : sm_Fam) (K0 : ℝ) (k Pl : ℕ) (a t : ℝ) : Prop extends smc_Y F K0 k Pl a t where
  P1 : 1 ≤ Pl
  O2 : a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2 ≤ K0 * smb_y a
  O1 : a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ bx_LL a then F.Om a x else 0) ≤ K0 * smb_y a ^ 401
  Gl : F.GG a t (fun u => if F.nr a u ≤ bx_LL a + 1 then F.Om a u else 0) (F.O3 a) ≤ K0 * smb_y a ^ 168

end
end RealTime.Mass.N
