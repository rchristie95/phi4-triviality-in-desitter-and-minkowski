import FixedCoupling.RgAuB2
import FixedCoupling.RgAuStatement
import DSTriviality.BridgeMass
/-! Audit, part 3: the action of the restatement is that of the project; the critical site mass is the same. -/
open MeasureTheory Filter Topology FlatTriviality
namespace RgAu
open Rg DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

lemma box_eq (n : ℕ) : box n = zb n := by
  ext x
  simp only [box, zb, Finset.mem_Icc, Fintype.mem_piFinset, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- `∑ₓ ½|∇φ|²` for a configuration that vanishes outside `zb n`. -/
lemma grad_sum {n : ℕ} {f : Z4 → ℝ} (hf : ∀ x, x ∉ zb n → f x = 0) :
    ∑ x ∈ zb (n + 1), (1 / 2 : ℝ) * ∑ i : Fin 4, (f (x + Pi.single i 1) - f x) ^ 2 = 4 * ∑ x ∈ zb n, f x ^ 2 - 1 / 2 * ∑ x ∈ zb n, ∑ y ∈ zb n, Flat.fl 1 x y * f x * f y := by
  classical
  have sm : ∀ g : Z4 → ℝ, (∀ x, x ∉ zb (n + 1) → g x = 0) → Summable g := fun g h => summable_of_ne_finset_zero (s := zb (n + 1)) fun x hx => h x hx
  have big : ∀ x, x ∉ zb (n + 1) → f x = 0 := fun x hx => hf x fun h => hx (mem_zb.2 ((mem_zb.1 h).trans (Nat.le_succ n)))
  have st : ∀ q : Fin 4 × Bool, ∀ x, x ∉ zb (n + 1) → f (x + bxS_st q) = 0 := fun q x hx => hf _ fun h => hx (mem_zb.2 (by
    have h1 := mem_zb.1 h
    have h2 := bxS_st_nrm q
    have h3 := Current.nrm_sub_le (x + bxS_st q) (bxS_st q)
    rw [add_sub_cancel_right] at h3
    omega))
  have e1 : ∀ i : Fin 4, (Pi.single i 1 : Z4) = bxS_st (i, true) := fun i => by unfold bxS_st; simp
  have e2 : ∀ i : Fin 4, bxS_st (i, false) = -bxS_st (i, true) := fun i => by unfold bxS_st; simp [Pi.single_neg]
  have T : ∀ g : Z4 → ℝ, (∀ x, x ∉ zb (n + 1) → g x = 0) → ∑ x ∈ zb (n + 1), g x = ∑' x, g x := fun g h => (tsum_eq_sum fun x hx => h x hx).symm
  have T' : ∀ g : Z4 → ℝ, (∀ x, x ∉ zb n → g x = 0) → ∑ x ∈ zb n, g x = ∑' x, g x := fun g h => (tsum_eq_sum fun x hx => h x hx).symm
  have sq : ∀ i : Fin 4, ∑ x ∈ zb (n + 1), f (x + Pi.single i 1) ^ 2 = ∑ x ∈ zb n, f x ^ 2 := fun i => by
    rw [T _ fun x hx => by rw [e1, st _ x hx]; ring, T' _ fun x hx => by rw [hf x hx]; ring]
    exact (Equiv.addRight (Pi.single i 1 : Z4)).tsum_eq fun x => f x ^ 2
  have sq0 : ∑ x ∈ zb (n + 1), f x ^ 2 = ∑ x ∈ zb n, f x ^ 2 := by
    rw [T _ fun x hx => by rw [big x hx]; ring, T' _ fun x hx => by rw [hf x hx]; ring]
  have cr : ∀ q : Fin 4 × Bool, ∑ x ∈ zb n, f x * f (x + bxS_st q) = ∑' x, f x * f (x + bxS_st q) := fun q => T' _ fun x hx => by rw [hf x hx, zero_mul]
  have flip : ∀ i : Fin 4, ∑' x, f x * f (x + bxS_st (i, false)) = ∑' x, f x * f (x + bxS_st (i, true)) := fun i => by
    rw [← (Equiv.addRight (bxS_st (i, true))).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [Equiv.coe_addRight, e2, add_neg_cancel_right]; ring
  have cp : ∑ x ∈ zb n, ∑ y ∈ zb n, Flat.fl 1 x y * f x * f y = ∑ q : Fin 4 × Bool, ∑ x ∈ zb n, f x * f (x + bxS_st q) := by
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [bxS_fl_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [hf _ h, mul_zero]
  have cr2 : ∀ i : Fin 4, ∑ x ∈ zb (n + 1), f x * f (x + Pi.single i 1) = ∑' x, f x * f (x + bxS_st (i, true)) := fun i => by
    rw [e1]; exact T _ fun x hx => by rw [big x hx, zero_mul]
  rw [cp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cr, flip]
  have ex : ∀ x i, (f (x + Pi.single i 1) - f x) ^ 2 = f (x + Pi.single i 1) ^ 2 + f x ^ 2 - 2 * (f x * f (x + Pi.single i 1)) := fun x i => by ring
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [ex, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sq, sq0, cr2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The field in a set, continued by zero, and the action in a set. -/
noncomputable def actV (lam : ℝ) (ν : Z4 → ℝ) (n : ℕ) (V : Finset Z4) (φ : V → ℝ) : ℝ :=
  ∑ x ∈ box (n + 1), ((1 / 2) * ∑ i : Fin 4, (Phi4.ext V φ (x + Pi.single i 1) - Phi4.ext V φ x) ^ 2
    + (1 / 2) * ν x * Phi4.ext V φ x ^ 2 + lam / 4 * Phi4.ext V φ x ^ 4)
noncomputable def EV (lam : ℝ) (ν : Z4 → ℝ) (n : ℕ) (V : Finset Z4) (G : (Z4 → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, G (Phi4.ext V φ) * Real.exp (-actV lam ν n V φ)) / ∫ φ : V → ℝ, Real.exp (-actV lam ν n V φ)
lemma boxE_EV (lam : ℝ) (ν : Z4 → ℝ) (n : ℕ) (G : (Z4 → ℝ) → ℝ) : boxE lam ν n G = EV lam ν n (zb n) G := by
  have : boxE lam ν n G = EV lam ν n (box n) G := rfl
  rw [this, box_eq]

variable {l b a t : ℝ}

/-- **The action** of the text is the action of the project: `ν = 2b - 8 - t a² Ω²`. -/
lemma act_eq (n : ℕ) (φ : zb n → ℝ) :
    Real.exp (-actV l (fun x => 2 * b - 8 - t * a ^ 2 * cf a x ^ 2) n (zb n) φ) = weight (fun _ => l) (fun _ => 2 * b) (bx_KL a t (zb n)) φ := by
  classical
  unfold weight
  congr 1
  set f := Phi4.ext (zb n) φ with hf
  have f0 : ∀ x, x ∉ zb n → f x = 0 := fun x hx => Phi4.ext_out φ hx
  have big : zb n ⊆ zb (n + 1) := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans (Nat.le_succ n))
  unfold actV
  rw [box_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, grad_sum f0]
  have s1 : ∑ x ∈ zb (n + 1), 1 / 2 * (2 * b - 8 - t * a ^ 2 * cf a x ^ 2) * f x ^ 2 = ∑ x ∈ zb n, 1 / 2 * (2 * b - 8 - t * a ^ 2 * cf a x ^ 2) * f x ^ 2 :=
    (Finset.sum_subset big fun x _ hx => by rw [f0 x hx]; ring).symm
  have s2 : ∑ x ∈ zb (n + 1), l / 4 * f x ^ 4 = ∑ x ∈ zb n, l / 4 * f x ^ 4 := (Finset.sum_subset big fun x _ hx => by rw [f0 x hx]; ring).symm
  rw [s1, s2]
  have si : site (fun _ : zb n => l) (fun _ => 2 * b) φ = ∑ x ∈ zb n, (l / 4 * f x ^ 4 + b * f x ^ 2) := by
    unfold site
    rw [← Finset.sum_coe_sort (zb n)]
    exact Finset.sum_congr rfl fun x _ => by rw [hf, Phi4.ext_in]; ring
  have pa : PhiFour.pair (bx_KL a t (zb n)) φ = 1 / 2 * ∑ x ∈ zb n, ∑ y ∈ zb n, Flat.fl 1 x y * f x * f y + ∑ x ∈ zb n, 1 / 2 * (t * a ^ 2 * cf a x ^ 2) * f x ^ 2 := by
    unfold PhiFour.pair
    rw [bxS_KL, ← Finset.sum_coe_sort (zb n) fun x => ∑ y ∈ zb n, Flat.fl 1 x y * f x * f y, ← Finset.sum_coe_sort (zb n) fun x => 1 / 2 * (t * a ^ 2 * cf a x ^ 2) * f x ^ 2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort (zb n) fun y => Flat.fl 1 (x : Z4) y * f x * f y]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [hf, Phi4.ext_in]
    unfold bxS_nK
    simp only [Matrix.of_apply]
    ring
  rw [si, pa]
  have h1 : ∑ x ∈ zb n, (l / 4 * f x ^ 4 + b * f x ^ 2) = ∑ x ∈ zb n, l / 4 * f x ^ 4 + b * ∑ x ∈ zb n, f x ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ x ∈ zb n, 1 / 2 * (2 * b - 8 - t * a ^ 2 * cf a x ^ 2) * f x ^ 2 = (b - 4) * ∑ x ∈ zb n, f x ^ 2 - ∑ x ∈ zb n, 1 / 2 * (t * a ^ 2 * cf a x ^ 2) * f x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]; ring

lemma boxE_bE (n : ℕ) (G : (Z4 → ℝ) → ℝ) : boxE l (fun x => 2 * b - 8 - t * a ^ 2 * cf a x ^ 2) n G = bE l b a t n fun φ => G (Phi4.ext (zb n) φ) := by
  rw [boxE_EV]
  unfold EV bE avg
  simp only [act_eq]

/-! ### The critical site mass -/

lemma sus_iff (hl : 0 < l) : Subcrit (phiSpin (l / 4) b) 1 ↔ ∃ K : ℝ, ∀ n, ∑ x ∈ box n, boxE l (fun _ => 2 * b - 8) n (fun φ => φ 0 * φ x) ≤ K := by
  have hl4 : 0 < l / 4 := by positivity
  have e : ∀ n x, boxE l (fun _ => 2 * b - 8) n (fun φ => φ 0 * φ x) = gibbs (phiSpin (l / 4) b) 1 (cube n) fun φ => φ 0 * φ x := fun n x => by
    have q := boxE_bE (l := l) (b := b) (a := 0) (t := 0) n fun φ => φ 0 * φ x
    simp only [zero_mul, sub_zero] at q
    rw [q]
    have g := good_phi hl4 b
    rw [← g.same.2, ← flat_K _ zero_le_one, ← gibbsK_ev, GS.ev_avg hl4, show 4 * (l / 4) = l by ring]
    unfold bE
    change avg _ _ (bx_KL 0 0 (zb n)) _ = avg _ _ (Dom.res (Flat.fl (1 : ℝ).toNNReal) (zb n)) _
    congr 1
    rw [bxS_KL, Real.toNNReal_one]
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    simp only [zero_mul, ite_self, add_zero]
    rfl
  unfold Subcrit
  simp only [e, box_eq]
  rfl

/-- The critical site mass of the project is that of the text, `μ_c = 2b - 8`. -/
theorem crit_iff (hl : 0 < l) (h : Critical (phiSpin (l / 4) b) 1) : IsCritical l (2 * b - 8) := by
  obtain ⟨b', h1, -, h3⟩ := crit_mass (l := l / 4) (J := 1) (by positivity) one_pos
  obtain ⟨b₀, -, u⟩ := sh_crit_unique hl
  have e : b' = b := (u b' h1).trans (u b h).symm
  subst e
  have S : {ν : ℝ | ∃ K : ℝ, ∀ n, ∑ x ∈ box n, boxE l (fun _ => ν) n (fun φ => φ 0 * φ x) ≤ K} = Set.Ioi (2 * b' - 8) := by
    ext ν
    have q := sus_iff (l := l) (b := (ν + 8) / 2) hl
    rw [show 2 * ((ν + 8) / 2) - 8 = ν by ring, h3] at q
    rw [Set.mem_setOf_eq, ← q, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  unfold IsCritical
  rw [S]
  exact isGLB_Ioi
end RgAu
