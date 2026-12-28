import FixedCoupling.RgSmbA5
/-!
# P3, part 1: the two-point function of the torus for `t = 0`, pointwise

`sma_cfar1`: it is tiny between the faces and a point `|x| ≤ n/3`. `sma_cpt`: one step of Simon and Lieb at the faces; inside, the critical infrared bound. No additive constant.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)

variable {l b a : ℝ} {n : ℕ} [NeZero n] {bT : Tor n → ℝ} {β : Z4 → ℝ}

lemma sma_cfar1 {V : Finset Z4} (H : bxS_Set l b a 0 n V bT β) {ρ E s : ℝ} {m r' : ℕ} {S W : Finset Z4} (D : bxS_Dat l b a 0 n β ρ E s m r' S W)
    {x : Tor n} (hx : 3 * nrm (bxS_c x) ≤ n) {κ : ℝ} (κ0 : 0 < κ) (hκ : κ ≤ bxS_w a (bxS_c x)) (z : Tor n) (hz : n ≤ 2 * nrm (bxS_c z) + 2) :
    S2 (fun _ => l) bT (bx_tK n) z x ≤ bxS_ε l b a m / κ := by
  classical
  have n64 := D.n64
  have key := bxS_torD H D (R := n / 3 + 1) (by omega) (h := fun v => if v = x then κ else 0) (fun v => by split_ifs <;> positivity) (fun v => by
      split_ifs with h
      · rw [h]; exact hκ
      · exact bxS_w_nn H.a0 _) (h1 := 0) le_rfl (fun v hv => by
        rw [ite_eq_right fun h => by rw [h] at hv; omega]) z (by omega)
  rw [zero_mul, mul_zero, zero_add] at key
  have e : mf (fun _ => l) bT (bx_tK n) (fun v => if v = x then κ else 0) z = S2 (fun _ => l) bT (bx_tK n) z x * κ := by
    unfold mf
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e] at key
  exact (le_div_iff₀ κ0).2 key

theorem sma_cpt {V : Finset Z4} (H : bxS_Set l b a 0 n V bT β) {ρ E s : ℝ} {m r' : ℕ} {S W : Finset Z4} (D : bxS_Dat l b a 0 n β ρ E s m r' S W)
    {C : ℝ} (hC : ∀ x y, bx_G l b a 0 V x y ≤ C * bx_gr x y) {x : Tor n} (hx : 3 * nrm (bxS_c x) ≤ n) {κ : ℝ} (κ0 : 0 < κ) (hκ : κ ≤ bxS_w a (bxS_c x)) (y : Tor n) :
    S2 (fun _ => l) bT (bx_tK n) x y ≤ C * bx_gr (bxS_c x) (bxS_c y) + 8 * n ^ 4 * (bxS_ε l b a m / κ) * bxS_B l b := by
  classical
  have hl : ∀ _ : Tor n, 0 < l := fun _ => H.l0
  have v0 : EntryNonneg (bx_tK n - bxS_tC n) := fun x y => by rw [Matrix.sub_apply]; have := bxS_tC_le x y; linarith
  have G0 : ∀ x y : Tor n, 0 ≤ S2 (fun _ => l) bT (bxS_tC n) x y := fun x y => S2_nonneg hl bxS_tC_nn x y
  have T0 : ∀ x y : Tor n, 0 ≤ S2 (fun _ => l) bT (bx_tK n) x y := fun x y => S2_nonneg hl bx_tK_nn x y
  have B0 : 0 ≤ bxS_B l b := bxS_B_nn H.l0
  have ε0 : 0 ≤ bxS_ε l b a m / κ := by have := H.a0; unfold bxS_ε; positivity
  have cr : ∀ z z' : Tor n, S2 (fun _ => l) bT (bx_tK n) z z' ≤ bxS_B l b := fun z z' =>
    bxS_S2_le H.l0 (fun x => by rw [bxS_bT H]; exact bxS_bM_ge H D _) bx_tK_nn bx_tK_symm (by norm_num) (fun x => (bxS_tK_row x).le) z z'
  have w := walk_SL (lam := fun _ : Tor n => l) hl bxS_tC_nn bxS_tC_symm v0 (bx_tK_symm.sub bxS_tC_symm) bT x y
  rw [add_sub_cancel] at w
  refine w.trans (add_le_add ((smb_cube H x y).trans (hC _ _)) ?_)
  calc _ ≤ ∑ z : Tor n, ∑ z' : Tor n, (bxS_ε l b a m / κ) * bx_tK n z z' * bxS_B l b := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => by
        by_cases nz : (bx_tK n - bxS_tC n) z z' = 0
        · rw [nz, mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg ε0 (bx_tK_nn _ _)) B0
        · have h1 : S2 (fun _ => l) bT (bxS_tC n) x z ≤ bxS_ε l b a m / κ := by
            refine (S2_mono hl bxS_tC_nn bxS_tC_le x z).trans ?_
            rw [S2_symm]; exact sma_cfar1 H D hx κ0 hκ z (smb_far z z' nz).1
          have h2 : (bx_tK n - bxS_tC n) z z' ≤ bx_tK n z z' := by rw [Matrix.sub_apply]; have := bxS_tC_nn z z'; linarith
          exact mul_le_mul (mul_le_mul h1 h2 (v0 _ _) ε0) (cr _ _) (T0 _ _) (mul_nonneg ε0 (bx_tK_nn _ _))
    _ = _ := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, bxS_tK_row]
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_fun, Tor, ZMod.card, Fintype.card_fin]; push_cast; ring
end Rg
