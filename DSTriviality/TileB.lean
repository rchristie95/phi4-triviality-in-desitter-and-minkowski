module

public import DSTriviality.TileA
public import DSTriviality.BoxGrow

/-!
# The two-point function in infinite volume from boxes of a fixed size

`tile_bound`: let `k = K₀ + u Q`, where `Q` joins the pairs of sites at displacement `v`.  Then `2 u ℓ⁴ ⟨φ_0 φ_v⟩_{K₀}` is at most `u ∑ Q ⟨φ φ⟩_k`, summed over a box of side `ℓ` with free boundary,
plus a term of the order `ℓ³`.  This is convexity of the free energy: a large box is cut into boxes of side `ℓ`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Tile

open PhiFour Spin Flat Current

variable {ρ : Measure ℝ}

lemma sum_G (K D : Z4 → Z4 → ℝ) (V : Finset Z4) : ∑ x : V, ∑ y : V, D x y * G ρ (fun a b : V => K a b) x y = ∑ x ∈ V, ∑ y ∈ V, D x y * gV ρ K V x y := by
  rw [← sum_coe_sort V fun x => ∑ y ∈ V, D x y * gV ρ K V x y]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort V fun y => D x y * gV ρ K V x y]
  refine sum_congr rfl fun y _ => ?_
  unfold gV; rw [dite_eq_left ⟨x.2, y.2⟩]

/-- **Cutting a volume into blocks.** -/
theorem cut (hρ : Law ρ) {α : Type*} [DecidableEq α] (τ : Z4 → α) {K₀ Q : Z4 → Z4 → ℝ} (K0 : ∀ x y, 0 ≤ K₀ x y) (Q0 : ∀ x y, 0 ≤ Q x y) {u : ℝ} (u0 : 0 ≤ u) (V : Finset Z4) :
    u * ∑ x ∈ V, ∑ y ∈ V, Q x y * gV ρ K₀ V x y
      ≤ ∑ x ∈ V, ∑ y ∈ V, (if τ x = τ y then 0 else K₀ x y + u * Q x y) * gV ρ (fun x y => K₀ x y + u * Q x y) V x y
        + u * ∑ x ∈ V, ∑ y ∈ V, (if τ x = τ y then Q x y else 0) * gV ρ (fun x y => if τ x = τ y then K₀ x y + u * Q x y else 0) V x y := by
  let A0 : Matrix V V ℝ := fun x y => K₀ x y
  let At : Matrix V V ℝ := fun x y => if τ x = τ y then K₀ x y else 0
  let D1 : Matrix V V ℝ := fun x y => u * Q x y
  let D2 : Matrix V V ℝ := fun x y => if τ x = τ y then 0 else K₀ x y + u * Q x y
  let D3 : Matrix V V ℝ := fun x y => u * if τ x = τ y then Q x y else 0
  let D4 : Matrix V V ℝ := fun x y => if τ x = τ y then 0 else K₀ x y
  have a := free_low hρ A0 D1
  have b := free_up hρ (At + D3) D2
  have c := free_up hρ At D3
  have d := free_low hρ At D4
  have e1 : At + D3 + D2 = A0 + D1 := by
    ext x y; change (if τ x = τ y then K₀ x y else 0) + u * (if τ x = τ y then Q x y else 0) + (if τ x = τ y then 0 else K₀ x y + u * Q x y) = K₀ x y + u * Q x y; split_ifs <;> ring
  have e2 : At + D4 = A0 := by
    ext x y; change (if τ x = τ y then K₀ x y else 0) + (if τ x = τ y then 0 else K₀ x y) = K₀ x y; split_ifs <;> ring
  have e3 : At + D3 = fun x y : V => if τ x = τ y then K₀ x y + u * Q x y else 0 := by
    ext x y; change (if τ x = τ y then K₀ x y else 0) + u * (if τ x = τ y then Q x y else 0) = _; split_ifs <;> ring
  rw [e1] at b
  rw [e2] at d
  have d0 : 0 ≤ ev ρ At (pair D4) := by
    rw [ev_pair hρ]
    refine mul_nonneg (by norm_num) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg ?_ (G_nonneg hρ (fun x y => ?_) _ _))
    · simp only [D4]; split_ifs; exacts [le_rfl, K0 _ _]
    · simp only [At]; split_ifs; exacts [K0 _ _, le_rfl]
  have f1 : ev ρ A0 (pair D1) = 1 / 2 * (u * ∑ x ∈ V, ∑ y ∈ V, Q x y * gV ρ K₀ V x y) := by
    rw [ev_pair hρ]; congr 1
    rw [← sum_G, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_assoc _ _ _
  have f2 : ev ρ (A0 + D1) (pair D2) = 1 / 2 * ∑ x ∈ V, ∑ y ∈ V, (if τ x = τ y then 0 else K₀ x y + u * Q x y) * gV ρ (fun x y => K₀ x y + u * Q x y) V x y := by
    rw [ev_pair hρ, ← sum_G]; rfl
  have f3 : ev ρ (At + D3) (pair D3) = 1 / 2 * (u * ∑ x ∈ V, ∑ y ∈ V, (if τ x = τ y then Q x y else 0) * gV ρ (fun x y => if τ x = τ y then K₀ x y + u * Q x y else 0) V x y) := by
    rw [ev_pair hρ, e3]; congr 1
    rw [← sum_G, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_assoc _ _ _
  rw [f1] at a; rw [f2] at b; rw [f3] at c
  linarith

/-! ### Boxes -/

/-- The box of side `ℓ` with corner at the origin. -/
def Lm (ℓ : ℕ) : Finset Z4 := Bx 0 fun _ => ℓ

lemma mem_Lm {ℓ : ℕ} {x : Z4} : x ∈ Lm ℓ ↔ ∀ j, 0 ≤ x j ∧ x j < ℓ := by unfold Lm; rw [mem_Bx]; simp

lemma Lm_card (ℓ : ℕ) : #(Lm ℓ) = ℓ ^ 4 := by unfold Lm; rw [Bx_card]; simp

/-- The label of the block. -/
def tau (ℓ : ℕ) (x : Z4) : Z4 := fun j => x j / ℓ

/-- The corner of a block. -/
def cn (ℓ : ℕ) (s : Z4) : Z4 := fun j => ℓ * s j

variable {n ℓ : ℕ}

lemma tau_cn (h : 0 < ℓ) (s : Z4) {x : Z4} (hx : x ∈ Lm ℓ) : tau ℓ (cn ℓ s + x) = s := by
  ext j
  have := mem_Lm.1 hx j
  have l0 : (0 : ℤ) < ℓ := by exact_mod_cast h
  unfold tau cn
  rw [Pi.add_apply, add_comm, Int.add_mul_ediv_left _ _ l0.ne', Int.ediv_eq_zero_of_lt this.1 this.2, zero_add]

lemma mem_big (h : 0 < ℓ) {s x : Z4} (hx : x ∈ Lm ℓ) : cn ℓ s + x ∈ Lm (n * ℓ) ↔ s ∈ Lm n := by
  have l0 : (0 : ℤ) < ℓ := by exact_mod_cast h
  rw [mem_Lm, mem_Lm]
  refine forall_congr' fun j => ?_
  have := mem_Lm.1 hx j
  unfold cn
  rw [Pi.add_apply]
  push_cast
  constructor
  · rintro ⟨a, b⟩
    constructor
    · by_contra c; push Not at c; nlinarith
    · by_contra c; push Not at c; nlinarith
  · rintro ⟨a, b⟩
    constructor
    · nlinarith
    · nlinarith

/-- **Sums over a large box**, block by block. -/
lemma sum_tiles (h : 0 < ℓ) (F : Z4 → ℝ) : ∑ x ∈ Lm (n * ℓ), F x = ∑ s ∈ Lm n, ∑ x ∈ Lm ℓ, F (cn ℓ s + x) := by
  have l0 : (0 : ℤ) < ℓ := by exact_mod_cast h
  rw [← sum_product']
  have e : ∀ x : Z4, cn ℓ (tau ℓ x) + (fun j => x j % ℓ) = x := fun x => by
    ext j; unfold cn tau; rw [Pi.add_apply]; exact Int.mul_ediv_add_emod _ _
  have m : ∀ x : Z4, (fun j => x j % ℓ) ∈ Lm ℓ := fun x => mem_Lm.2 fun j => ⟨Int.emod_nonneg _ l0.ne', Int.emod_lt_of_pos _ l0⟩
  refine sum_nbij' (fun x => (tau ℓ x, fun j => x j % ℓ)) (fun p => cn ℓ p.1 + p.2) (fun x hx => ?_) (fun p hp => ?_) (fun x _ => e x) (fun p hp => ?_) fun x _ => by rw [e]
  · exact mem_product.2 ⟨(mem_big h (m x)).1 (by rw [e]; exact hx), m x⟩
  · exact (mem_big h (mem_product.1 hp).2).2 (mem_product.1 hp).1
  · have hp := mem_product.1 hp
    refine Prod.ext (tau_cn h _ hp.2) (funext fun j => ?_)
    have := mem_Lm.1 hp.2 j
    change (cn ℓ p.1 + p.2) j % ℓ = p.2 j
    unfold cn
    rw [Pi.add_apply, Int.mul_add_emod_self_left, Int.emod_eq_of_lt this.1 this.2]

/-- Sites at distance at least `R` from the boundary. -/
def deep (R N : ℕ) : Finset Z4 := Bx (fun _ => R) fun _ => N - 2 * R

lemma mem_deep {R N : ℕ} {x : Z4} (h : 2 * R ≤ N) : x ∈ deep R N ↔ ∀ j, (R : ℤ) ≤ x j ∧ x j < N - R := by
  unfold deep; rw [mem_Bx]
  refine forall_congr' fun j => and_congr Iff.rfl ?_
  push_cast [Nat.cast_sub h]
  constructor <;> intro <;> linarith

lemma deep_card (R N : ℕ) : #(deep R N) = (N - 2 * R) ^ 4 := by unfold deep; rw [Bx_card]; simp

lemma deep_add {R N : ℕ} {x w : Z4} (h : 2 * R ≤ N) (hx : x ∈ deep R N) (hw : nrm w ≤ R) : x + w ∈ Lm N := mem_Lm.2 fun j => by
  have a := (mem_deep h).1 hx j
  have b : -(R : ℤ) ≤ w j ∧ w j ≤ R := by have := nrm_le.1 hw j; omega
  rw [Pi.add_apply]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ### Pairs at a fixed displacement -/

/-- Pairs at displacement `± v`. -/
noncomputable def Qv (v x y : Z4) : ℝ := (if y = x + v then 1 else 0) + if x = y + v then 1 else 0

lemma Qv_nonneg (v x y : Z4) : 0 ≤ Qv v x y := by unfold Qv; split_ifs <;> norm_num

lemma Qv_symm (v x y : Z4) : Qv v x y = Qv v y x := by unfold Qv; rw [add_comm]

lemma Qv_add (v a x y : Z4) : Qv v (a + x) (a + y) = Qv v x y := by unfold Qv; simp only [add_assoc, add_right_inj]

lemma Qv_sum (v x : Z4) (V : Finset Z4) (F : Z4 → ℝ) (F0 : ∀ y, F y ≠ 0 → y ∈ V) : ∑ y ∈ V, Qv v x y * F y = F (x + v) + F (x - v) := by
  have k : ∀ w, (if w ∈ V then F w else 0) = F w := fun w => by
    split_ifs with h
    · rfl
    · by_contra c; exact h (F0 w (Ne.symm c))
  have e : ∀ y, Qv v x y * F y = (if y = x + v then F y else 0) + if y = x - v then F y else 0 := fun y => by
    unfold Qv
    have : x = y + v ↔ y = x - v := by rw [eq_sub_iff_add_eq, eq_comm]
    simp only [this]
    split_ifs <;> ring
  simp only [e, sum_add_distrib, sum_ite_eq', k]

lemma nrm_neg (w : Z4) : nrm (-w) = nrm w := by unfold nrm; simp

lemma nn_near {x y : Z4} (h : Spin.nn x y) : nrm (y - x) ≤ 1 := nrm_le.2 fun i => by
  obtain ⟨j, a, b⟩ := h
  rw [Pi.sub_apply]
  by_cases e : i = j
  · subst e; omega
  · rw [b i e]; simp

lemma Qv_far {v x y : Z4} (h : Qv v x y ≠ 0) : nrm (y - x) ≤ nrm v := by
  unfold Qv at h
  by_cases a : y = x + v
  · rw [a, add_sub_cancel_left]
  · by_cases b : x = y + v
    · rw [b, sub_add_cancel_left, nrm_neg]
    · simp [a, b] at h

lemma Qv_row (v x : Z4) (V : Finset Z4) : ∑ y ∈ V, Qv v x y ≤ 2 := by
  unfold Qv
  rw [sum_add_distrib]
  have a : ∑ y ∈ V, (if y = x + v then (1 : ℝ) else 0) ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> norm_num
  have b : ∑ y ∈ V, (if x = y + v then (1 : ℝ) else 0) ≤ 1 := by
    have : ∀ y, x = y + v ↔ y = x - v := fun y => by rw [eq_sub_iff_add_eq, eq_comm]
    simp only [this]; rw [sum_ite_eq']; split_ifs <;> norm_num
  linarith

/-- The couplings, with additional ones at displacement `v`. -/
noncomputable def kq (J : ℝ≥0) (u : ℝ) (v x y : Z4) : ℝ := fl J x y + u * Qv v x y

variable {J : ℝ≥0} {u : ℝ} {v : Z4}

lemma kq_nonneg (u0 : 0 ≤ u) (x y : Z4) : 0 ≤ kq J u v x y := add_nonneg (fl_nonneg _ _) (mul_nonneg u0 (Qv_nonneg _ _ _))

lemma kq_symm (x y : Z4) : kq J u v x y = kq J u v y x := by unfold kq; rw [fl_symm, Qv_symm]

lemma fl_add (a x y : Z4) : fl J (a + x) (a + y) = fl J x y := by
  unfold fl
  have : Spin.nn (a + x) (a + y) ↔ Spin.nn x y := by unfold Spin.nn; simp only [Pi.add_apply, add_sub_add_left_eq_sub, add_right_inj]
  by_cases h : Spin.nn x y
  · rw [ite_eq_left h, ite_eq_left (this.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt this.1 h)]

lemma kq_add (a x y : Z4) : kq J u v (a + x) (a + y) = kq J u v x y := by unfold kq; rw [fl_add, Qv_add]

lemma fl_row (x : Z4) (V : Finset Z4) : ∑ y ∈ V, fl J x y ≤ 81 * J := by
  classical
  have J0 : (0 : ℝ) ≤ J := J.2
  have sub : V.filter (fun y => Spin.nn x y) ⊆ (zb 1).image fun w => x + w := fun y hy => by
    refine mem_image.2 ⟨y - x, mem_zb.2 (nn_near (mem_filter.1 hy).2), by abel⟩
  unfold fl
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ J0
  exact_mod_cast (card_le_card sub).trans (card_image_le.trans_eq (zb_card 1))

lemma kq_row (u0 : 0 ≤ u) (x : Z4) (V : Finset Z4) : ∑ y ∈ V, kq J u v x y ≤ 81 * J + 2 * u := by
  unfold kq
  rw [sum_add_distrib, ← mul_sum]
  have := mul_le_mul_of_nonneg_left (Qv_row v x V) u0
  linarith [fl_row (J := J) x V]

lemma kq_far {R : ℕ} (hR : 1 ≤ R) (hv : nrm v ≤ R) {x y : Z4} (h : kq J u v x y ≠ 0) : nrm (y - x) ≤ R := by
  unfold kq at h
  by_cases a : Spin.nn x y
  · exact (nn_near a).trans hR
  · refine (Qv_far (v := v) fun q => h ?_).trans hv
    rw [q]; unfold fl; rw [ite_eq_right a]; ring

lemma gV_add (hρ : Law ρ) {K : Z4 → Z4 → ℝ} (h : ∀ a x y, K (a + x) (a + y) = K x y) (a : Z4) (V : Finset Z4) (x y : Z4) :
    gV ρ K (V.map (Equiv.addLeft a).toEmbedding) (a + x) (a + y) = gV ρ K V x y := gV_equiv hρ (Equiv.addLeft a) (h a) V x y

lemma gV_out {K : Z4 → Z4 → ℝ} {V : Finset Z4} {x y : Z4} (h : gV ρ K V x y ≠ 0) : x ∈ V ∧ y ∈ V := by
  by_contra c; exact h (by unfold gV; rw [dite_eq_right c])

/-- One block of the large box. -/
lemma one_tile (hρ : Law ρ) (l0 : 0 < ℓ) {s : Z4} (hs : s ∈ Lm n) {x y : Z4} (hx : x ∈ Lm ℓ) (hy : y ∈ Lm ℓ) :
    gV ρ (fun x y => if tau ℓ x = tau ℓ y then kq J u v x y else 0) (Lm (n * ℓ)) (cn ℓ s + x) (cn ℓ s + y) = gV ρ (kq J u v) (Lm ℓ) x y := by
  set U := (Lm ℓ).map (Equiv.addLeft (cn ℓ s)).toEmbedding with hU
  have mU : ∀ {z : Z4}, z ∈ U ↔ ∃ w ∈ Lm ℓ, cn ℓ s + w = z := fun {z} => by rw [hU, Finset.mem_map]; rfl
  have UV : U ⊆ Lm (n * ℓ) := fun z hz => by obtain ⟨w, hw, rfl⟩ := mU.1 hz; exact (mem_big l0 hw).2 hs
  have tU : ∀ z ∈ U, tau ℓ z = s := fun z hz => by obtain ⟨w, hw, rfl⟩ := mU.1 hz; exact tau_cn l0 s hw
  have ll : (0 : ℤ) < ℓ := by exact_mod_cast l0
  have tV : ∀ z, z ∉ U → tau ℓ z ≠ s := fun z hz e => hz (mU.2 ⟨fun j => z j % ℓ, mem_Lm.2 fun j => ⟨Int.emod_nonneg _ ll.ne', Int.emod_lt_of_pos _ ll⟩, by
    rw [← e]; ext j; unfold cn tau; rw [Pi.add_apply]; exact Int.mul_ediv_add_emod _ _⟩)
  rw [gV_block hρ UV (fun a ha c _ hc => ite_eq_right (by rw [tU a ha]; exact (tV c hc).symm)) (fun a ha c _ hc => ite_eq_right (by rw [tU a ha]; exact tV c hc)) (mU.2 ⟨x, hx, rfl⟩) (mU.2 ⟨y, hy, rfl⟩),
    ← gV_add hρ (K := kq J u v) kq_add (cn ℓ s) (Lm ℓ) x y]
  unfold gV
  split_ifs with h
  · congr 1
    ext a b
    exact ite_eq_left ((tU a a.2).trans (tU b b.2).symm)
  · rfl

/-- **The two-point function in infinite volume from boxes of side `ℓ`.** -/
theorem tile_bound (hρ : Law ρ) (u0 : 0 ≤ u) {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ V x y, gV ρ (kq J u v) V x y ≤ M) {R : ℕ} (hR : 1 ≤ R) (hv : nrm v ≤ R) (hl : 2 * R < ℓ) (r : ℕ) :
    2 * u * (ℓ : ℝ) ^ 4 * gV ρ (fl J) (zb r) 0 v ≤ M * (81 * J + 2 * u) * ((ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 2 * R) ^ 4) + u * ∑ x ∈ Lm ℓ, ∑ y ∈ Lm ℓ, Qv v x y * gV ρ (kq J u v) (Lm ℓ) x y := by
  have l0 : 0 < ℓ := by omega
  have l0' : (0 : ℝ) < ℓ := by exact_mod_cast l0
  set g := gV ρ (fl J) (zb r) 0 v with hg
  have g0 : 0 ≤ g := Spin.gV_nonneg hρ fl_nonneg _ _ _
  set b := 81 * (J : ℝ) + 2 * u with hb
  have b0 : 0 ≤ b := by have : (0 : ℝ) ≤ J := J.2; positivity
  set E := ∑ x ∈ Lm ℓ, ∑ y ∈ Lm ℓ, Qv v x y * gV ρ (kq J u v) (Lm ℓ) x y with hE
  set c := (ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 2 * R) ^ 4 with hc
  set r' := r + nrm v with hr'
  -- a large box
  have big : ∀ n : ℕ, 2 * r' ≤ n * ℓ → 2 * u * g * ((n : ℝ) * ℓ - 2 * r') ^ 4 ≤ (n : ℝ) ^ 4 * (M * b * c + u * E) := fun n hn => by
    have key := cut hρ (tau ℓ) (K₀ := fl J) (Q := Qv v) fl_nonneg (Qv_nonneg v) u0 (Lm (n * ℓ))
    -- the left side
    have L : 2 * g * ((n : ℝ) * ℓ - 2 * r') ^ 4 ≤ ∑ x ∈ Lm (n * ℓ), ∑ y ∈ Lm (n * ℓ), Qv v x y * gV ρ (fl J) (Lm (n * ℓ)) x y := by
      have sub : deep r' (n * ℓ) ⊆ Lm (n * ℓ) := fun x hx => by
        have := deep_add hn hx (w := 0) (by rw [nrm_zero]; exact Nat.zero_le _)
        rwa [add_zero] at this
      have st : ∀ a : Z4, (∀ w, nrm w ≤ r → a + w ∈ Lm (n * ℓ)) → g ≤ gV ρ (fl J) (Lm (n * ℓ)) a (a + v) := fun a ha => by
        have := gV_add hρ (K := fl J) fl_add a (zb r) 0 v
        rw [add_zero] at this
        rw [hg, ← this]
        refine Spin.gV_mono hρ fl_nonneg (fun z hz => ?_) _ _
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
        exact ha w (mem_zb.1 hw)
      calc _ = ∑ x ∈ deep r' (n * ℓ), 2 * g := by
            rw [sum_const, deep_card, nsmul_eq_mul]; push_cast [Nat.cast_sub hn]; ring
        _ ≤ ∑ x ∈ deep r' (n * ℓ), ∑ y ∈ Lm (n * ℓ), Qv v x y * gV ρ (fl J) (Lm (n * ℓ)) x y := sum_le_sum fun x hx => by
            rw [Qv_sum v x _ _ fun y hy => (gV_out hy).2]
            have a1 := st x fun w hw => deep_add hn hx (hw.trans (Nat.le_add_right _ _))
            have a2 := st (x - v) fun w hw => by
              have := deep_add hn hx (w := -v + w) (nrm_le.2 fun i => by
                have e1 := nrm_le.1 hw i
                have e2 := le_nrm v i
                rw [Pi.add_apply, Pi.neg_apply]; omega)
              rwa [← add_assoc, ← sub_eq_add_neg] at this
            rw [sub_add_cancel, gV_symm] at a2
            linarith
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sum_nonneg fun y _ => mul_nonneg (Qv_nonneg _ _ _) (Spin.gV_nonneg hρ fl_nonneg _ _ _)
    -- the couplings between the blocks
    have B : ∑ x ∈ Lm (n * ℓ), ∑ y ∈ Lm (n * ℓ), (if tau ℓ x = tau ℓ y then 0 else kq J u v x y) * gV ρ (kq J u v) (Lm (n * ℓ)) x y ≤ (n : ℝ) ^ 4 * (M * b * c) := by
      rw [sum_tiles l0]
      have one : ∀ s ∈ Lm n, ∑ x ∈ Lm ℓ, ∑ y ∈ Lm (n * ℓ), (if tau ℓ (cn ℓ s + x) = tau ℓ y then 0 else kq J u v (cn ℓ s + x) y) * gV ρ (kq J u v) (Lm (n * ℓ)) (cn ℓ s + x) y ≤ M * b * c := fun s _ => by
        have dl : deep R ℓ ⊆ Lm ℓ := fun x hx => by
          have := deep_add hl.le hx (w := 0) (by rw [nrm_zero]; exact Nat.zero_le _)
          rwa [add_zero] at this
        rw [← sum_sdiff dl, sum_eq_zero (s := deep R ℓ), add_zero]
        · refine (sum_le_card_nsmul _ _ (M * b) fun x _ => ?_).trans_eq ?_
          · calc _ ≤ ∑ y ∈ Lm (n * ℓ), kq J u v (cn ℓ s + x) y * M := sum_le_sum fun y _ => by
                  have k0 := kq_nonneg (J := J) (v := v) u0 (cn ℓ s + x) y
                  have q0 := Spin.gV_nonneg hρ (kq_nonneg (J := J) (v := v) u0) (Lm (n * ℓ)) (cn ℓ s + x) y
                  split_ifs
                  · rw [zero_mul]; exact mul_nonneg k0 M0
                  · exact mul_le_mul_of_nonneg_left (hM _ _ _) k0
              _ ≤ _ := by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (kq_row u0 _ _) M0
          · rw [card_sdiff_of_subset dl, Lm_card, deep_card, nsmul_eq_mul, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) 4)]
            push_cast [Nat.cast_sub hl.le]; rw [hc]; ring
        · refine fun x hx => sum_eq_zero fun y _ => ?_
          split_ifs with h
          · exact zero_mul _
          · by_cases k : kq J u v (cn ℓ s + x) y = 0
            · rw [k, zero_mul]
            · refine absurd ?_ h
              have w := deep_add hl.le hx (kq_far hR hv k)
              have e : y = cn ℓ s + (x + (y - (cn ℓ s + x))) := by abel
              rw [tau_cn l0 s (dl hx), e, tau_cn l0 s w]
      refine (sum_le_card_nsmul _ _ _ one).trans_eq ?_
      rw [Lm_card, nsmul_eq_mul]; push_cast; ring
    -- inside the blocks
    have T : ∑ x ∈ Lm (n * ℓ), ∑ y ∈ Lm (n * ℓ), (if tau ℓ x = tau ℓ y then Qv v x y else 0) * gV ρ (fun x y => if tau ℓ x = tau ℓ y then kq J u v x y else 0) (Lm (n * ℓ)) x y = (n : ℝ) ^ 4 * E := by
      rw [sum_tiles l0]
      have one : ∀ s ∈ Lm n, ∑ x ∈ Lm ℓ, ∑ y ∈ Lm (n * ℓ), (if tau ℓ (cn ℓ s + x) = tau ℓ y then Qv v (cn ℓ s + x) y else 0)
          * gV ρ (fun x y => if tau ℓ x = tau ℓ y then kq J u v x y else 0) (Lm (n * ℓ)) (cn ℓ s + x) y = E := fun s hs => sum_congr rfl fun x hx => by
        rw [sum_tiles l0, sum_eq_single_of_mem s hs]
        · refine sum_congr rfl fun y hy => ?_
          rw [ite_eq_left ((tau_cn l0 s hx).trans (tau_cn l0 s hy).symm), one_tile hρ l0 hs hx hy, Qv_add]
        · refine fun s' _ hs' => sum_eq_zero fun y hy => ?_
          rw [ite_eq_right (by rw [tau_cn l0 s hx, tau_cn l0 s' hy]; exact hs'.symm), zero_mul]
      rw [sum_congr rfl one, sum_const, Lm_card, nsmul_eq_mul]; push_cast; ring
    have key' : u * ∑ x ∈ Lm (n * ℓ), ∑ y ∈ Lm (n * ℓ), Qv v x y * gV ρ (fl J) (Lm (n * ℓ)) x y ≤ (n : ℝ) ^ 4 * (M * b * c) + u * ((n : ℝ) ^ 4 * E) := by
      rw [← T]; exact key.trans (add_le_add_left B _)
    have := mul_le_mul_of_nonneg_left L u0
    linarith
  -- the limit
  have lim : Tendsto (fun n : ℕ => 2 * u * g * ((ℓ : ℝ) - 2 * r' / n) ^ 4) atTop (𝓝 (2 * u * g * ((ℓ : ℝ) - 0) ^ 4)) :=
    (((tendsto_const_div_atTop_nhds_zero_nat (2 * (r' : ℝ))).const_sub (ℓ : ℝ)).pow 4).const_mul _
  have fin : 2 * u * g * ((ℓ : ℝ) - 0) ^ 4 ≤ M * b * c + u * E := by
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 * r'))] with n hn
    have n1 : 1 ≤ n := (le_max_left _ _).trans hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have h := big n (((le_max_right _ _).trans hn).trans (Nat.le_mul_of_pos_right _ l0))
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) (pow_pos n0 4)
    field_simp
  rw [sub_zero] at fin
  linarith

end DSTriviality.Tile
