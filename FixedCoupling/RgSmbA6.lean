import FixedCoupling.RgSmbA5
/-!
# P4, part 6: coverings by cubes

`smb_cov`: `∬ |f|G|f| ≤ 256 a⁸ (∑p)² Q(r)` if `|f| ≤ ∑_x p_x 1_{cube(x,r)}`, `p ≥ 0`. `smb_Qscale`: `Q(R) ≤ C Q(r)` for `R ≤ k r`. `smb_S_le`, `smb_Q_le_S`: `S` against `Q` at unit scale.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

/-- `(∑ h φ)²` integrated: the quadratic form of `G`. -/
lemma smb_quad (B : sm_Base F) (h : F.Site a → ℝ) : (∫ φ, (∑ x, h x * φ x) ^ 2 ∂F.mu a t) = ∑ x, ∑ y, h x * (∫ φ, φ x * φ y ∂F.mu a t) * h y := by
  have i := fun x y => (sm_mu_new B a t).int.two x y
  have e : ∀ φ : F.Fld a, (∑ x, h x * φ x) ^ 2 = ∑ x, ∑ y, h x * h y * (φ x * φ y) := fun φ => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (i x y).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (i x y).const_mul _]
  exact sum_congr rfl fun y _ => by rw [integral_const_mul]; ring

/-- `G2` is positive semidefinite. -/
lemma smb_psd (B : sm_Base F) (r0 : 0 ≤ F.ra a) (h : F.Site a → ℝ) : 0 ≤ ∑ x, ∑ y, h x * F.G2 a t x y * h y := by
  have : ∑ x, ∑ y, h x * F.G2 a t x y * h y = (F.ra a * a ^ 2)⁻¹ * ∫ φ, (∑ x, h x * φ x) ^ 2 ∂F.mu a t := by
    rw [smb_quad B, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by unfold sm_Fam.G2; rw [div_eq_inv_mul]; ring
  rw [this]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- A nonnegative combination of vectors with `q(e_x) ≤ M`. -/
lemma smb_convex {X V : Type*} [Fintype X] [Fintype V] {G : V → V → ℝ} (psd : ∀ h : V → ℝ, 0 ≤ ∑ x, ∑ y, h x * G x y * h y) (sG : ∀ x y, G x y = G y x)
    (e : X → V → ℝ) {M : ℝ} (hM : ∀ i, ∑ x, ∑ y, e i x * G x y * e i y ≤ M) {p : X → ℝ} (p0 : ∀ i, 0 ≤ p i) :
    ∑ x, ∑ y, (∑ i, p i * e i x) * G x y * (∑ i, p i * e i y) ≤ (∑ i, p i) ^ 2 * M := by
  set q : (V → ℝ) → (V → ℝ) → ℝ := fun h h' => ∑ x, ∑ y, h x * G x y * h' y with hq
  have qs : ∀ h h', q h h' = q h' h := fun h h' => by
    rw [hq]; dsimp only; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sG]; ring
  have cr : ∀ i j, q (e i) (e j) ≤ M := fun i j => by
    have h := psd fun x => e i x - e j x
    have : ∑ x, ∑ y, (e i x - e j x) * G x y * (e i y - e j y) = q (e i) (e i) - q (e i) (e j) - q (e j) (e i) + q (e j) (e j) := by
      rw [hq]; dsimp only
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this, qs (e j) (e i)] at h
    have := hM i; have := hM j
    linarith
  have ex : ∑ x, ∑ y, (∑ i, p i * e i x) * G x y * (∑ i, p i * e i y) = ∑ i, ∑ j, p i * p j * q (e i) (e j) := by
    have e1 : ∀ x y, (∑ i, p i * e i x) * G x y * (∑ i, p i * e i y) = ∑ i, ∑ j, p i * p j * (e i x * G x y * e j y) := fun x y => by
      rw [sum_mul, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hq]; dsimp only
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_sum]
  rw [ex, sq, sum_mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cr i j) (mul_nonneg (p0 i) (p0 j))

lemma smb_Q_nn (B : sm_Base F) (r0 : 0 ≤ F.ra a) (r : ℕ) : 0 ≤ smb_Q F a t r := sum_nonneg fun u _ => sum_nonneg fun v _ => sm_G2_nn B r0 u v

lemma smb_ind {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) (G : V → V → ℝ) : ∑ x, ∑ y, (if x ∈ s then (1 : ℝ) else 0) * G x y * (if y ∈ s then 1 else 0) = ∑ x ∈ s, ∑ y ∈ s, G x y := by
  rw [← sum_subset (subset_univ s) fun x _ hx => sum_eq_zero fun y _ => by rw [ite_eq_right hx, zero_mul, zero_mul]]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (subset_univ s) fun y _ hy => by rw [ite_eq_right hy, mul_zero]]
  exact sum_congr rfl fun y hy => by rw [ite_eq_left hx, ite_eq_left hy, one_mul, mul_one]

/-- What is used at one spacing. -/
structure smb_Ok (F : sm_Fam) (a t : ℝ) : Prop where
  a0 : 0 < a
  l0 : 1 ≤ bx_LL a
  z0 : 0 < F.zs a
  r1 : 1 / 4 ≤ F.ra a
  r2 : F.ra a ≤ 4
  t0 : 0 ≤ t
lemma smb_ok (B : sm_Base F) : ∀ᶠ a in 𝓝[>] 0, ∀ t, 0 ≤ t → smb_Ok F a t := by
  filter_upwards [sm_ev B] with a h t ht using ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.1, ht⟩

theorem smb_cov (B : sm_Base F) (O : smb_Ok F a t) {f p : F.Site a → ℝ} (p0 : ∀ x, 0 ≤ p x) {r : ℕ} (hf : ∀ y, |f y| ≤ ∑ x, p x * if y ∈ smb_cu x r then 1 else 0) :
    F.GG a t f f ≤ 256 * a ^ 8 * (∑ x, p x) ^ 2 * smb_Q F a t r := by
  classical
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  have G0 := fun x y => sm_G2_nn B (t := t) r0 x y
  have sG : ∀ x y, F.G2 a t x y = F.G2 a t y x := fun x y => by unfold sm_Fam.G2; simp only [mul_comm]
  have key := smb_convex (V := F.Site a) (G := F.G2 a t) (smb_psd B r0) sG (fun x y => if y ∈ smb_cu x r then (1 : ℝ) else 0) (M := 256 * smb_Q F a t r) (fun x => by
    have h := smb_G2_fold B O.a0 (by linarith [O.l0]) O.z0.le r0 O.t0 x r
    refine le_trans (le_of_eq ?_) h
    exact smb_ind _ _) p0
  unfold sm_Fam.GG
  calc _ ≤ a ^ 8 * ((∑ x, p x) ^ 2 * (256 * smb_Q F a t r)) := by
        refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) key) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hf u) (G0 u v)) (hf v) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hf u)) (G0 u v))
    _ = _ := by ring

/-- The number of points of a cube. -/
lemma smb_cu_card_ge {n : ℕ} [NeZero n] (x : Tor n) {r : ℕ} (h : 2 * r < n) : (r + 1 : ℝ) ^ 4 ≤ (smb_cu x r).card := by
  classical
  have h1 : (zb r).image (fun z => x - pr n z) ⊆ smb_cu x r := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    rw [smb_cu_mem]
    intro i
    have := nrm_le.1 (mem_zb.1 hz) i
    rw [Pi.sub_apply, sub_sub_cancel]
    exact (smb_ab_le _ (z i) rfl).trans this
  have h2 : ((zb r).image fun z => x - pr n z).card = (2 * r + 1) ^ 4 := by
    rw [card_image_of_injOn, zb_card]
    intro u hu v hv e
    have e := sub_right_injective e
    have hu := mem_zb.1 (mem_coe.1 hu); have hv := mem_zb.1 (mem_coe.1 hv)
    rw [← bxS_c_pr (n := n) (v := u) (by omega), e, bxS_c_pr (by omega)]
  have h3 := card_le_card h1
  rw [h2] at h3
  have : ((2 * r + 1 : ℕ) : ℝ) ^ 4 ≤ (smb_cu x r).card := by exact_mod_cast h3
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 4) this
  push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

lemma smb_cu_symm {n : ℕ} [NeZero n] {x y : Tor n} {r : ℕ} : y ∈ smb_cu x r ↔ x ∈ smb_cu y r := by
  rw [smb_cu_mem, smb_cu_mem]
  exact forall_congr' fun i => by rw [← smb_ab_neg, neg_sub]

lemma smb_ab_add {n : ℕ} [NeZero n] (z w : ZMod n) : smb_ab (z + w) ≤ smb_ab z + smb_ab w :=
  (ZMod.natAbs_valMinAbs_add_le z w).trans (Int.natAbs_add_le _ _)

lemma smb_cu_tri {n : ℕ} [NeZero n] {x y z : Tor n} {r s : ℕ} (h : y ∈ smb_cu x r) (h' : z ∈ smb_cu y s) : z ∈ smb_cu x (r + s) := by
  rw [smb_cu_mem] at *
  intro i
  have := smb_ab_add (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at this
  exact this.trans (add_le_add (h i) (h' i))

/-- **A weight supported in a cube of radius `R`, against `Q(r)`.** -/
theorem smb_ball (B : sm_Base F) (O : smb_Ok F a t) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) {x : F.Site a} {R r : ℕ} (hr : 2 * r < F.L ^ F.N a)
    (hf : ∀ y, |f y| ≤ c) (hs : ∀ y, f y ≠ 0 → y ∈ smb_cu x R) :
    F.GG a t f f ≤ 256 * a ^ 8 * (c * ((2 * (R + r) + 1) / (r + 1)) ^ 4) ^ 2 * smb_Q F a t r := by
  classical
  have r0 : (0 : ℝ) < r + 1 := by positivity
  set p : F.Site a → ℝ := fun z => if z ∈ smb_cu x (R + r) then c / (r + 1) ^ 4 else 0 with hp
  have p0 : ∀ z, 0 ≤ p z := fun z => by rw [hp]; dsimp only; split_ifs <;> positivity
  have cx : ((smb_cu x (R + r)).card : ℝ) ≤ (2 * (R + r) + 1) ^ 4 := by
    have h : (smb_cu x (R + r)).card ≤ (smb_cu (0 : F.Site a) (R + r)).card := by
      refine card_le_card_of_injOn (fun u => x - u) (fun u hu => ?_) fun u _ v _ h => sub_right_injective h
      rw [mem_coe, smb_cu_mem] at hu ⊢
      intro i; rw [Pi.zero_apply, zero_sub, smb_ab_neg]; exact hu i
    have h2 := smb_cu_card (n := F.L ^ F.N a) (R + r)
    push_cast at h2
    exact le_trans (by exact_mod_cast h) h2
  refine (smb_cov B O p0 (r := r) fun y => ?_).trans ?_
  · by_cases hy : f y = 0
    · rw [hy, abs_zero]; exact sum_nonneg fun z _ => mul_nonneg (p0 z) (by split_ifs <;> norm_num)
    · refine (hf y).trans ?_
      have h1 : ∑ z ∈ smb_cu y r, c / ((r : ℝ) + 1) ^ 4 ≤ ∑ z, p z * if y ∈ smb_cu z r then 1 else 0 := by
        refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (smb_cu y r)) fun z _ _ => mul_nonneg (p0 z) (by split_ifs <;> norm_num))
        rw [hp]; dsimp only
        rw [ite_eq_left (smb_cu_tri (hs y hy) hz), ite_eq_left (smb_cu_symm.1 hz), mul_one]
      refine le_trans ?_ h1
      rw [sum_const, nsmul_eq_mul]
      have := smb_cu_card_ge y hr
      calc c = (r + 1 : ℝ) ^ 4 * (c / (r + 1) ^ 4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  · have h1 : ∑ z, p z ≤ c * ((2 * (R + r) + 1) / (r + 1)) ^ 4 := by
      rw [hp]; dsimp only
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      calc _ ≤ (2 * (R + r) + 1 : ℝ) ^ 4 * (c / (r + 1) ^ 4) := mul_le_mul_of_nonneg_right cx (by positivity)
        _ = _ := by rw [div_pow]; ring
    have := smb_Q_nn B (t := t) (by linarith [O.r1]) r
    have := sum_nonneg fun z (_ : z ∈ univ) => p0 z
    have a0 := O.a0
    gcongr

/-- `a⁸ Q(r) = ∬ 1 G 1` over the cube. -/
lemma smb_GG_cu (B : sm_Base F) (r : ℕ) : F.GG a t (fun y => if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) (fun y => if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) = a ^ 8 * smb_Q F a t r := by
  classical
  unfold sm_Fam.GG smb_Q
  congr 1
  have e : ∀ y : F.Site a, |if y ∈ smb_cu (0 : F.Site a) r then (1 : ℝ) else 0| = if y ∈ smb_cu (0 : F.Site a) r then 1 else 0 := fun y => by split_ifs <;> simp
  simp only [e]
  exact smb_ind _ _

lemma smb_Qscale (B : sm_Base F) (O : smb_Ok F a t) {R r : ℕ} (hr : 2 * r < F.L ^ F.N a) : smb_Q F a t R ≤ 256 * ((2 * (R + r) + 1) / (r + 1)) ^ 8 * smb_Q F a t r := by
  have := smb_ball B O (f := fun y => if y ∈ smb_cu (0 : F.Site a) R then 1 else 0) zero_le_one (x := 0) (R := R) hr (fun y => by split_ifs <;> simp) (fun y hy => by by_contra h; exact hy (ite_eq_right h))
  rw [smb_GG_cu B] at this
  have a8 : 0 < a ^ 8 := by have := O.a0; positivity
  refine le_of_mul_le_mul_left (this.trans (le_of_eq ?_)) a8
  ring
end Rg
