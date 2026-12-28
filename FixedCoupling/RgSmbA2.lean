import FixedCoupling.RgSmbA1
import FixedCoupling.RgSmNew

/-!
# P4, part 2: the folding map to the origin

`smb_Ph x` folds the torus four times; it maps `u` to a point with `|(Φu)_i| ≤ |x_i - u_i|` and is at most 16 to 1. `smb_fold`: for the measure on the torus.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open DSTriviality DSTriviality.PhiFour DSTriviality.Spin
open DSTriviality.GS (nphi nphi_law ev_avg)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

section
variable {n : ℕ} [NeZero n]

/-- One fold: nothing is done if `k = 0`. -/
def smb_f1 (i : Fin 4) (k : ZMod n) (u : Tor n) : Tor n := if k = 0 then u else fo_F (smb_th i k) (smb_A i k) u

lemma smb_f1_ne {i j : Fin 4} (h : j ≠ i) (k : ZMod n) (u : Tor n) : smb_f1 i k u j = u j := by
  unfold smb_f1 fo_F; split_ifs <;> first | rfl | exact smb_th_ne h k u
lemma smb_f1_i (i : Fin 4) (k : ZMod n) (u : Tor n) : smb_ab (smb_f1 i k u i) ≤ smb_ab (k - u i) := by
  unfold smb_f1 fo_F; split_ifs with h h'
  · rw [h, zero_sub, smb_ab_neg]
  · rw [smb_th_i]
  · rw [smb_thA] at h'; omega
lemma smb_f1_two (i : Fin 4) (k : ZMod n) (u : Tor n) : smb_f1 i k u = u ∨ smb_f1 i k u = smb_th i k u := by
  unfold smb_f1 fo_F; split_ifs <;> simp
lemma smb_f1_card (i : Fin 4) (k : ZMod n) (v : Tor n) : #{u | smb_f1 i k u = v} ≤ 2 := by
  have : (univ.filter fun u => smb_f1 i k u = v) ⊆ {v, smb_th i k v} := fun u hu => by
    rw [mem_filter] at hu
    rw [mem_insert, mem_singleton]
    rcases smb_f1_two i k u with h | h
    · left; rw [← hu.2, h]
    · right
      rw [← hu.2, h]
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [smb_th_ne hj, smb_th_ne hj]
  exact (card_le_card this).trans (card_le_two)

/-- The two-point function of the torus. -/
noncomputable def smb_G (g : ℝ) (ν : Tor n → ℝ) (x y : Tor n) : ℝ := ∫ φ, φ x * φ y ∂bx_torP g ν

lemma smb_f1_le {g : ℝ} (hg : 0 < g) {ν : Tor n → ℝ} (hν : smb_Inc ν) (i : Fin 4) (k : ZMod n) (u v : Tor n) : smb_G g ν u v ≤ smb_G g ν (smb_f1 i k u) (smb_f1 i k v) := by
  by_cases hk : k = 0
  · simp [smb_f1, hk]
  have e : ∀ x y, smb_G g ν x y = Spin.G (nphi (g / 4) 8) (bx_tK n + Matrix.diagonal fun x => -ν x) x y := fun x y => by
    unfold smb_G Spin.G
    rw [bx_tor_avg g ν fun x => -ν x, ev_avg (by positivity)]
    congr 1
    · ext x; ring
    · ext x; ring
  rw [e, e]
  have := fo_two (smb_refl i hk) (nphi_law (l := g / 4) (mu := 8) (by positivity)) (smb_folds hν i hk) u v
  simpa only [smb_f1, hk, ite_false] using this

/-- All four folds. -/
def smb_Ph (x u : Tor n) : Tor n := smb_f1 3 (x 3) (smb_f1 2 (x 2) (smb_f1 1 (x 1) (smb_f1 0 (x 0) u)))

lemma smb_Ph_le {g : ℝ} (hg : 0 < g) {ν : Tor n → ℝ} (hν : smb_Inc ν) (x u v : Tor n) : smb_G g ν u v ≤ smb_G g ν (smb_Ph x u) (smb_Ph x v) :=
  (((smb_f1_le hg hν _ _ _ _).trans (smb_f1_le hg hν _ _ _ _)).trans (smb_f1_le hg hν _ _ _ _)).trans (smb_f1_le hg hν _ _ _ _)

lemma smb_Ph_ab (x u : Tor n) (i : Fin 4) : smb_ab (smb_Ph x u i) ≤ smb_ab (x i - u i) := by
  unfold smb_Ph
  fin_cases i
  · show smb_ab (smb_f1 3 _ _ 0) ≤ smb_ab (x 0 - u 0)
    rw [smb_f1_ne (by decide), smb_f1_ne (by decide), smb_f1_ne (by decide)]; exact smb_f1_i _ _ _
  · show smb_ab (smb_f1 3 _ _ 1) ≤ smb_ab (x 1 - u 1)
    rw [smb_f1_ne (by decide), smb_f1_ne (by decide)]; refine (smb_f1_i _ _ _).trans ?_
    rw [smb_f1_ne (by decide)]
  · show smb_ab (smb_f1 3 _ _ 2) ≤ smb_ab (x 2 - u 2)
    rw [smb_f1_ne (by decide)]; refine (smb_f1_i _ _ _).trans ?_
    rw [smb_f1_ne (by decide), smb_f1_ne (by decide)]
  · show smb_ab (smb_f1 3 _ _ 3) ≤ smb_ab (x 3 - u 3)
    refine (smb_f1_i _ _ _).trans ?_
    rw [smb_f1_ne (by decide), smb_f1_ne (by decide), smb_f1_ne (by decide)]

lemma smb_comp_card {α : Type*} [Fintype α] [DecidableEq α] {f g : α → α} {A B : ℕ} (hf : ∀ v, #{u | f u = v} ≤ A) (hg : ∀ v, #{u | g u = v} ≤ B) (v : α) : #{u | f (g u) = v} ≤ B * A := by
  have := card_le_mul_card_image_of_maps_to (s := univ.filter fun u => f (g u) = v) (t := univ.filter fun u => f u = v) (f := g) (fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu) B fun b _ => (card_le_card (by
      intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2)).trans (hg b)
  exact this.trans (Nat.mul_le_mul_left _ (hf v))

lemma smb_Ph_card (x v : Tor n) : #{u | smb_Ph x u = v} ≤ 16 := by
  have h1 := smb_comp_card (smb_f1_card 1 (x 1)) (smb_f1_card 0 (x 0))
  have h2 := smb_comp_card (smb_f1_card 2 (x 2)) h1
  have h3 := smb_comp_card (smb_f1_card 3 (x 3)) h2
  exact h3 v

/-- The cube of radius `r` around `x`. -/
def smb_cu (x : Tor n) (r : ℕ) : Finset (Tor n) := univ.filter fun u => ∀ i, smb_ab (x i - u i) ≤ r
lemma smb_cu_mem {x u : Tor n} {r : ℕ} : u ∈ smb_cu x r ↔ ∀ i, smb_ab (x i - u i) ≤ r := by simp [smb_cu]

/-- **Folding**: the sum over a cube anywhere against the cube at the origin. -/
theorem smb_fold {g : ℝ} (hg : 0 < g) {ν : Tor n → ℝ} (hν : smb_Inc ν) (nn : ∀ x y, 0 ≤ smb_G g ν x y) (x : Tor n) (r : ℕ) :
    ∑ u ∈ smb_cu x r, ∑ v ∈ smb_cu x r, smb_G g ν u v ≤ 256 * ∑ u ∈ smb_cu 0 r, ∑ v ∈ smb_cu 0 r, smb_G g ν u v := by
  have mp : ∀ u ∈ smb_cu x r, smb_Ph x u ∈ smb_cu 0 r := fun u hu => by
    rw [smb_cu_mem] at hu ⊢
    intro i
    rw [Pi.zero_apply, zero_sub, smb_ab_neg]
    exact (smb_Ph_ab x u i).trans (hu i)
  have one : ∀ h : Tor n → ℝ, (∀ v, 0 ≤ h v) → ∑ u ∈ smb_cu x r, h (smb_Ph x u) ≤ 16 * ∑ v ∈ smb_cu 0 r, h v := fun h h0 => by
    rw [← sum_fiberwise_of_maps_to mp, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 v)
    exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ _))).trans (smb_Ph_card x v)
  calc _ ≤ ∑ u ∈ smb_cu x r, ∑ v ∈ smb_cu x r, smb_G g ν (smb_Ph x u) (smb_Ph x v) := sum_le_sum fun u _ => sum_le_sum fun v _ => smb_Ph_le hg hν x u v
    _ ≤ ∑ u ∈ smb_cu x r, 16 * ∑ v ∈ smb_cu 0 r, smb_G g ν (smb_Ph x u) v := sum_le_sum fun u _ => one (fun v => smb_G g ν (smb_Ph x u) v) fun v => nn _ _
    _ ≤ 16 * ∑ u ∈ smb_cu 0 r, 16 * ∑ v ∈ smb_cu 0 r, smb_G g ν u v := one (fun u => 16 * ∑ v ∈ smb_cu 0 r, smb_G g ν u v) fun u => mul_nonneg (by norm_num) (sum_nonneg fun v _ => nn _ _)
    _ = _ := by rw [← mul_sum]; ring
end

/-! ## The torus of the family -/
variable {F : sm_Fam} {a t : ℝ}

lemma smb_nr_mono {n : ℕ} [NeZero n] (a : ℝ) {x y : Tor n} {i : Fin 4} (h : smb_ab (x i) ≤ smb_ab (y i)) (h' : ∀ l, l ≠ i → x l = y l) : bx_nr (bx_torY a x) ≤ bx_nr (bx_torY a y) := by
  unfold bx_nr bx_torY
  refine Real.sqrt_le_sqrt (sum_le_sum fun l _ => ?_)
  by_cases hl : l = i
  · subst hl
    have : (((x l).valMinAbs : ℤ) : ℝ) ^ 2 ≤ (((y l).valMinAbs : ℤ) : ℝ) ^ 2 := by
      have : (x l).valMinAbs ^ 2 ≤ (y l).valMinAbs ^ 2 := by rw [← Int.natAbs_le_iff_sq_le]; exact h
      exact_mod_cast this
    nlinarith [sq_nonneg a]
  · rw [h' l hl]

lemma smb_conf_nr (y : Fin 4 → ℝ) : conf y = 2 / (1 + bx_nr y ^ 2) := by
  unfold conf bx_nr; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-- The site mass increases with `|x_i|`. -/
lemma smb_mass_inc (a0 : 0 < a) (l0 : 0 < bx_LL a) (z0 : 0 ≤ F.zs a) (t0 : 0 ≤ t) : smb_Inc ((F.T 0).mass F.νc a t) := fun i x y h h' => by
  have hn := smb_nr_mono a h h'
  have n0 : 0 ≤ bx_nr (bx_torY a x) := Real.sqrt_nonneg _
  have hc : conf (bx_torY a y) ≤ conf (bx_torY a x) := by
    rw [smb_conf_nr, smb_conf_nr]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have c0 := bx_conf_pos (bx_torY a y)
  have hw : F.w a x ≤ F.w a y := by
    unfold sm_Fam.w sm_Fam.nr
    refine mul_le_mul_of_nonneg_left (min_le_min le_rfl (max_le_max le_rfl ?_)) (mul_nonneg z0 (by positivity))
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (zero_le_two (α := ℝ))) (by positivity : 0 ≤ bx_LL a ^ F.pw)
    exact sub_le_sub_right this 2
  show F.νc - t * a ^ 2 * conf (bx_torY a x) ^ 2 * 1 + a ^ 2 * F.w a x ≤ F.νc - t * a ^ 2 * conf (bx_torY a y) ^ 2 * 1 + a ^ 2 * F.w a y
  have h1 : conf (bx_torY a y) ^ 2 ≤ conf (bx_torY a x) ^ 2 := pow_le_pow_left₀ c0.le hc 2
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t * a ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hw (sq_nonneg a)
  linarith

/-- **Folding for the family**, for the two-point function `G2` in macroscopic units. -/
theorem smb_G2_fold (B : sm_Base F) (a0 : 0 < a) (l0 : 0 < bx_LL a) (z0 : 0 ≤ F.zs a) (r0 : 0 ≤ F.ra a) (t0 : 0 ≤ t) (x : F.Site a) (r : ℕ) :
    ∑ u ∈ smb_cu x r, ∑ v ∈ smb_cu x r, F.G2 a t u v ≤ 256 * ∑ u ∈ smb_cu 0 r, ∑ v ∈ smb_cu 0 r, F.G2 a t u v := by
  have := smb_fold (n := F.L ^ F.N a) B.l0 (smb_mass_inc (t := t) a0 l0 z0 t0) (fun x y => (sm_mu_new B a t).two x y) x r
  have e : ∀ u v, F.G2 a t u v = (F.ra a * a ^ 2)⁻¹ * smb_G (n := F.L ^ F.N a) F.l ((F.T 0).mass F.νc a t) u v := fun u v => by
    unfold sm_Fam.G2 smb_G; rw [div_eq_inv_mul]; rfl
  simp only [e, ← mul_sum]
  rw [← mul_assoc, mul_comm (256 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by positivity)
end Rg
