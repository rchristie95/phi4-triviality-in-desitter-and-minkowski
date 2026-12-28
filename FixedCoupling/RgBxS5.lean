import FixedCoupling.RgBxS4
import FixedCoupling.RgBxMomF
/-!
# Package B-b, part 5: the chain of finite systems

`I` : a finite set `V` of `ℤ⁴` with the lump.  `M` : the same with an added mass `β`.  `D` : the cube of the torus, cut out of `V`.  `T` : the torus.
`bxS_chain` : the mixed moments of `I` and `T` are close if the errors `BB` and the far parts are small.
-/
open MeasureTheory Finset FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- The relation between the two systems. -/
structure bxS_Set (l b a t : ℝ) (n : ℕ) [NeZero n] (V : Finset Z4) (bT : Tor n → ℝ) (β : Z4 → ℝ) : Prop where
  l0 : 0 < l
  crit : Critical (phiSpin (l / 4) b) 1
  a0 : 0 < a
  a1 : a ≤ 1
  t0 : 0 ≤ t
  emb : ∀ x : Tor n, bxS_c x ∈ V
  β0 : ∀ x, 0 ≤ β x
  eq : ∀ x, bT x = 2 * b + β (bxS_c x) - t * a ^ 2 * cf a (bxS_c x) ^ 2

/-- The site mass of `M`, with the lump. -/
noncomputable def bxS_bM (b a t : ℝ) (β : Z4 → ℝ) (x : Z4) : ℝ := 2 * b + β x - t * a ^ 2 * cf a x ^ 2

open Classical in
/-- The couplings in `V` without those between the cube of the torus and the rest. -/
noncomputable def bxS_KD (n : ℕ) (V : Finset Z4) : Matrix V V ℝ := Matrix.of fun x y => if ((∃ z : Tor n, bxS_c z = x) ↔ ∃ z : Tor n, bxS_c z = y) then fl 1 x y else 0
/-- The couplings of the cube of the torus. -/
noncomputable def bxS_tC (n : ℕ) : Matrix (Tor n) (Tor n) ℝ := Matrix.of fun x y => fl 1 (bxS_c x) (bxS_c y)

section
variable {l b a t : ℝ} {n : ℕ} [NeZero n] {V : Finset Z4} {bT : Tor n → ℝ} {β : Z4 → ℝ}

omit [NeZero n] in
lemma bxS_KD_nn : EntryNonneg (bxS_KD n V) := fun x y => by unfold bxS_KD; rw [Matrix.of_apply]; split_ifs; exacts [bxS_fl_nn _ _, le_rfl]
omit [NeZero n] in
lemma bxS_KD_symm : (bxS_KD n V).IsSymm := Matrix.IsSymm.ext fun x y => by
  unfold bxS_KD; rw [Matrix.of_apply, Matrix.of_apply, bxS_fl_symm]; classical exact if_congr ⟨Iff.symm, Iff.symm⟩ rfl rfl
omit [NeZero n] in
lemma bxS_KD_le (x y : V) : bxS_KD n V x y ≤ bxS_nK V x y := by
  unfold bxS_KD bxS_nK; rw [Matrix.of_apply, Matrix.of_apply]; split_ifs; exacts [le_rfl, bxS_fl_nn _ _]
omit [NeZero n] in
lemma bxS_tC_nn : EntryNonneg (bxS_tC n) := fun _ _ => bxS_fl_nn _ _
omit [NeZero n] in
lemma bxS_tC_symm : (bxS_tC n).IsSymm := Matrix.IsSymm.ext fun _ _ => bxS_fl_symm _ _
lemma bxS_tC_le (x y : Tor n) : bxS_tC n x y ≤ bx_tK n x y := by
  unfold bxS_tC
  rw [Matrix.of_apply, bxS_tK_sum, bxS_fl_sum]
  refine sum_le_sum fun q _ => ?_
  by_cases h : bxS_c y = bxS_c x + bxS_st q
  · have := congrArg (pr n) h
    rw [bxS_pr_add, bxS_pr_c, bxS_pr_c] at this
    rw [ite_eq_left h, ite_eq_left this]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- `M` in two forms. -/
lemma bxS_avM (f : (V → ℝ) → ℝ) : avg (fun _ => l) (fun x : V => 2 * b + β x) (bx_KL a t V) f = avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) f := by
  rw [bxS_KL, bxS_avg_diag]; rfl

/-- `I` as `M` with more couplings. -/
lemma bxS_avI (f : (V → ℝ) → ℝ) : avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) f
    = avg (fun _ => l) (fun x : V => 2 * b + β x) (bx_KL a t V + Matrix.diagonal fun x : V => β x) f := by
  rw [bxS_avg_diag]; congr 1; ext x; ring

/-- The cube of the torus inside `V`. -/
def bxS_e (E : ∀ x : Tor n, bxS_c x ∈ V) : Tor n ↪ V := ⟨fun x => ⟨bxS_c x, E x⟩, fun x y h => bxS_c_inj (congrArg Subtype.val h)⟩

/-- `D` in two forms. -/
lemma bxS_avD (H : bxS_Set l b a t n V bT β) (f : (Tor n → ℝ) → ℝ) :
    avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_KD n V) (fun φ => f fun x => φ (bxS_e H.emb x)) = avg (fun _ => l) bT (bxS_tC n) f := by
  have h := bxS_embed (bxS_e H.emb) (lam := fun _ : V => l) (b := fun x : V => bxS_bM b a t β x) (fun _ => H.l0) (K := bxS_KD n V) (fun x i hi => by
    have h1 : ∃ z : Tor n, bxS_c z = (bxS_e H.emb x : V) := ⟨x, rfl⟩
    have h2 : ¬ ∃ z : Tor n, bxS_c z = i := fun ⟨z, hz⟩ => hi ⟨z, Subtype.ext hz⟩
    unfold bxS_KD
    rw [Matrix.of_apply, Matrix.of_apply, ite_eq_right fun k => h2 (k.1 h1), ite_eq_right fun k => h2 (k.2 h1)]
    exact ⟨rfl, rfl⟩) f
  rw [h]
  have e1 : (fun x : Tor n => bxS_bM b a t β (bxS_e H.emb x : V)) = bT := by ext x; rw [H.eq]; rfl
  have e2 : (Matrix.of fun x y => bxS_KD n V (bxS_e H.emb x) (bxS_e H.emb y)) = bxS_tC n := by
    ext x y
    unfold bxS_KD bxS_tC
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
    exact ite_eq_left (iff_of_true ⟨x, rfl⟩ ⟨y, rfl⟩)
  rw [e1, e2]

/-- Sites outside the cube of the torus. -/
lemma bxS_out {y : Z4} (h : ¬ ∃ z : Tor n, bxS_c z = y) : n ≤ 2 * nrm y := by
  by_contra k
  exact h ⟨pr n y, bxS_c_pr (by omega)⟩

lemma bxS_nrm_st {y : Z4} (q : Fin 4 × Bool) : nrm (y + bxS_st q) ≤ nrm y + 1 ∧ nrm y ≤ nrm (y + bxS_st q) + 1 := by
  have h := bxS_st_nrm q
  have h1 := Current.nrm_sub_le (y + bxS_st q) (bxS_st q)
  have h2 := Current.le_nrm_sub (y + bxS_st q) (bxS_st q)
  rw [add_sub_cancel_right] at h1 h2
  omega

/-- The bonds that are cut in `V`. -/
theorem bxS_BBM (hl : 0 < l) {h : V → ℝ} (h0 : ∀ x, 0 ≤ h x) {ε : ℝ} (ε0 : 0 ≤ ε)
    (hε : ∀ x : V, n ≤ 2 * nrm x.1 + 2 → 2 * nrm x.1 ≤ n + 2 → mf (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) h x ≤ ε) :
    PhiFour.BB (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (bxS_nK V - bxS_KD n V) h ≤ 16 * (n : ℝ) ^ 4 * ε ^ 2 := by
  classical
  set f := mf (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) h with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => mf_nn (fun _ => hl) bxS_nK_nn h0 x
  set P : Z4 → Prop := fun x => ∃ z : Tor n, bxS_c z = x with hP
  have Pn : ∀ x, P x → 2 * nrm x ≤ n := by rintro x ⟨z, rfl⟩; have := bxS_c_le z; omega
  have card : ((V.filter P).card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h1 : V.filter P ⊆ (univ : Finset (Tor n)).image bxS_c := fun x hx => by
      obtain ⟨z, hz⟩ := (mem_filter.1 hx).2; exact mem_image.2 ⟨z, mem_univ _, hz⟩
    have h2 := (card_le_card h1).trans card_image_le
    have h3 : (univ : Finset (Tor n)).card = n ^ 4 := by simp [Tor, ZMod.card]
    rw [h3] at h2
    exact_mod_cast h2
  have ent : ∀ x y : V, (bxS_nK V - bxS_KD n V) x y * (f x * f y) ≤ (if P x then bxS_nK V x y * ε ^ 2 else 0) + if P y then bxS_nK V y x * ε ^ 2 else 0 := fun x y => by
    have a0 : 0 ≤ (if P x then bxS_nK V x y * ε ^ 2 else 0) := by have := bxS_nK_nn x y; split_ifs <;> positivity
    have a1 : 0 ≤ (if P y then bxS_nK V y x * ε ^ 2 else 0) := by have := bxS_nK_nn y x; split_ifs <;> positivity
    rw [Matrix.sub_apply]
    by_cases k : (P x ↔ P y)
    · have : bxS_KD n V x y = bxS_nK V x y := by unfold bxS_KD bxS_nK; rw [Matrix.of_apply, Matrix.of_apply]; exact ite_eq_left k
      rw [this, sub_self, zero_mul]; linarith
    · have : bxS_KD n V x y = 0 := by unfold bxS_KD; rw [Matrix.of_apply]; exact ite_eq_right k
      rw [this, sub_zero]
      by_cases nz : bxS_nK V x y = 0
      · have : bxS_nK V x y * (f x * f y) = 0 := by rw [nz, zero_mul]
        rw [this]; linarith
      have adj : ∃ q, (y : Z4) = x + bxS_st q := by
        by_contra k
        push Not at k
        exact nz (by unfold bxS_nK; rw [Matrix.of_apply, bxS_fl_sum]; exact sum_eq_zero fun q _ => ite_eq_right (k q))
      obtain ⟨q, hq⟩ := adj
      have s := bxS_nrm_st (y := x.1) q
      rw [← hq] at s
      have key : f x ≤ ε ∧ f y ≤ ε ∧ (P x ∨ P y) := by
        by_cases px : P x
        · have py : ¬ P y := fun h => k (iff_of_true px h)
          have o := bxS_out py
          have := Pn _ px
          exact ⟨hε x (by omega) (by omega), hε y (by omega) (by omega), Or.inl px⟩
        · have py : P y := by by_contra h; exact k (iff_of_false px h)
          have o := bxS_out px
          have := Pn _ py
          exact ⟨hε x (by omega) (by omega), hε y (by omega) (by omega), Or.inr py⟩
      have m : bxS_nK V x y * (f x * f y) ≤ bxS_nK V x y * ε ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul key.1 key.2.1 (f0 y) ε0) (bxS_nK_nn x y)
      rcases key.2.2 with p | p
      · rw [ite_eq_left p]; linarith
      · rw [ite_eq_left p, bxS_nK_symm.apply x y]; linarith
  have half : ∑ x : V, ∑ y : V, (if P x then bxS_nK V x y * ε ^ 2 else 0) ≤ 8 * (n : ℝ) ^ 4 * ε ^ 2 := by
    calc _ ≤ ∑ x : V, if P x then 8 * ε ^ 2 else 0 := sum_le_sum fun x _ => by
          split_ifs
          · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (bxS_nK_row x) (sq_nonneg _)
          · simp
      _ = ((V.filter P).card : ℝ) * (8 * ε ^ 2) := by
          rw [sum_coe_sort V fun x => if P x then 8 * ε ^ 2 else 0, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 4 * (8 * ε ^ 2) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by ring
  unfold PhiFour.BB
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => ent x y).trans ?_
  simp only [sum_add_distrib]
  have : ∑ x : V, ∑ y : V, (if P y then bxS_nK V y x * ε ^ 2 else 0) = ∑ x : V, ∑ y : V, (if P x then bxS_nK V x y * ε ^ 2 else 0) := sum_comm
  rw [this]; linarith

/-- The bonds that are cut on the torus. -/
theorem bxS_BBT (hl : 0 < l) {h : Tor n → ℝ} (h0 : ∀ x, 0 ≤ h x) {ε : ℝ} (ε0 : 0 ≤ ε)
    (hε : ∀ x : Tor n, n ≤ 2 * nrm (bxS_c x) + 2 → mf (fun _ => l) bT (bx_tK n) h x ≤ ε) :
    PhiFour.BB (fun _ => l) bT (bx_tK n) (bx_tK n - bxS_tC n) h ≤ 8 * (n : ℝ) ^ 4 * ε ^ 2 := by
  set f := mf (fun _ => l) bT (bx_tK n) h with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => mf_nn (fun _ => hl) bx_tK_nn h0 x
  have far : ∀ x y, (bx_tK n - bxS_tC n) x y ≠ 0 → n ≤ 2 * nrm (bxS_c x) + 2 := fun x y nz => by
    by_contra k
    refine nz ?_
    rw [Matrix.sub_apply, sub_eq_zero]
    unfold bxS_tC
    rw [Matrix.of_apply, bxS_tK_sum, bxS_fl_sum]
    refine sum_congr rfl fun q _ => if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rw [e, show x + pr n (bxS_st q) = pr n (bxS_c x + bxS_st q) by rw [bxS_pr_add, bxS_pr_c]]
      exact bxS_c_pr (by have := (bxS_nrm_st (y := bxS_c x) q).1; omega)
    · have := congrArg (pr n) e
      rwa [bxS_pr_add, bxS_pr_c, bxS_pr_c] at this
  have sB : ∀ x y, (bx_tK n - bxS_tC n) x y = (bx_tK n - bxS_tC n) y x := fun x y => by
    rw [Matrix.sub_apply, Matrix.sub_apply, bx_tK_symm.apply, bxS_tC_symm.apply]
  unfold PhiFour.BB
  calc _ ≤ ∑ x, ∑ y, bx_tK n x y * ε ^ 2 := sum_le_sum fun x _ => sum_le_sum fun y _ => by
        by_cases nz : (bx_tK n - bxS_tC n) x y = 0
        · rw [nz, zero_mul]; exact mul_nonneg (bx_tK_nn x y) (sq_nonneg _)
        · have h1 := hε x (far x y nz)
          have h2 := hε y (far y x (by rwa [sB]))
          have h3 : (bx_tK n - bxS_tC n) x y ≤ bx_tK n x y := by rw [Matrix.sub_apply]; have := bxS_tC_nn x y; linarith
          rw [sq]
          exact mul_le_mul h3 (mul_le_mul h1 h2 (f0 y) ε0) (mul_nonneg (f0 x) (f0 y)) (bx_tK_nn x y)
    _ = _ := by
        simp only [← sum_mul, bxS_tK_row]
        rw [sum_const, nsmul_eq_mul]
        simp only [card_univ, Fintype.card_fun, Tor, ZMod.card, Fintype.card_fin]; push_cast; ring
end
end Rg
