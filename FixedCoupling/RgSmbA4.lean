import FixedCoupling.RgSmbA2
import FixedCoupling.RgSmbA3
import FixedCoupling.RgSmGl2
/-!
# P4, part 4: the infrared bound near the origin for `t = 0`

`smb_ir0` : `∑_{u,v ∈ cube(0,r)} ⟨φ_u φ_v⟩ ≤ C r⁶` for `1 ≤ r ≤ 8/a`, on the torus of the family.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)

section
variable {l b a : ℝ} {n : ℕ} [NeZero n] {bT : Tor n → ℝ} {β : Z4 → ℝ}

lemma smb_cu_nrm {u : Tor n} {r : ℕ} : u ∈ smb_cu 0 r ↔ nrm (bxS_c u) ≤ r := by
  rw [smb_cu_mem, nrm_le]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, zero_sub, smb_ab_neg]; rfl

lemma smb_cu_sum (r : ℕ) {f : Z4 → ℝ} (f0 : ∀ z, 0 ≤ f z) : ∑ u ∈ smb_cu (0 : Tor n) r, f (bxS_c u) ≤ ∑ z ∈ zb r, f z := by
  classical
  rw [← Finset.sum_image (f := f) (g := bxS_c) fun x _ y _ h => bxS_c_inj h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => f0 z
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
  exact mem_zb.2 (smb_cu_nrm.1 hu)

lemma smb_cu_card (r : ℕ) : ((smb_cu (0 : Tor n) r).card : ℝ) ≤ (2 * r + 1) ^ 4 := by
  have := smb_cu_sum (n := n) r (f := fun _ => 1) fun _ => zero_le_one
  rw [Finset.sum_const, Finset.sum_const, zb_card, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at this
  exact_mod_cast this

lemma smb_gr_sum {r : ℕ} (r1 : 1 ≤ r) (x : Z4) (hx : nrm x ≤ r) : ∑ z ∈ zb r, bx_gr x z ≤ 2500 * (r : ℝ) ^ 2 := by
  classical
  have h := Current.sum_inv (2 * r) (by omega)
  have : ∑ z ∈ zb r, bx_gr x z ≤ ∑ v ∈ zb (2 * r), 1 / (mx v : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun z _ => smb_gr_mx x z).trans ?_
    rw [← Finset.sum_image (f := fun v => 1 / (mx v : ℝ) ^ 2) (g := fun z => x - z) fun a _ b _ h => sub_right_injective h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => by positivity
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    have := mem_zb.1 hu
    have := Current.nrm_sub_le x u
    exact mem_zb.2 (by omega)
  refine this.trans (h.trans (le_of_eq ?_)); push_cast; ring

/-- The estimate at one spacing. `ε` bounds the two-point function between the faces and the cube. -/
lemma smb_ir_one {V : Finset Z4} (H : bxS_Set l b a 0 n V bT β) {C ε : ℝ} (C0 : 0 ≤ C) (ε0 : 0 ≤ ε) (hC : ∀ x y, bx_G l b a 0 V x y ≤ C * bx_gr x y) {r : ℕ} (r1 : 1 ≤ r)
    (hε : ∀ z : Tor n, n ≤ 2 * nrm (bxS_c z) + 2 → ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bx_tK n) z v ≤ ε) :
    ∑ u ∈ smb_cu (0 : Tor n) r, ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bx_tK n) u v ≤ 81 * C * (2500 * r ^ 6 + 8 * n ^ 4 * ε * r ^ 4) := by
  classical
  have hl : ∀ _ : Tor n, 0 < l := fun _ => H.l0
  have v0 : EntryNonneg (bx_tK n - bxS_tC n) := fun x y => by rw [Matrix.sub_apply]; have := bxS_tC_le x y; linarith
  have r0 : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have gr0 : ∀ x y, 0 ≤ bx_gr x y := fun x y => by unfold bx_gr; positivity
  have gr1 : ∀ x y, bx_gr x y ≤ 1 := fun x y => by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((x i : ℝ) - y i)
    unfold bx_gr; rw [div_le_one (by positivity)]; linarith
  have cc : ((smb_cu (0 : Tor n) r).card : ℝ) ≤ 81 * r ^ 4 := (smb_cu_card r).trans (by
    calc (2 * (r : ℝ) + 1) ^ 4 ≤ (3 * r) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring)
  have G : ∀ x y : Tor n, S2 (fun _ => l) bT (bxS_tC n) x y ≤ C * bx_gr (bxS_c x) (bxS_c y) := fun x y => (smb_cube H x y).trans (hC _ _)
  have G0 : ∀ x y : Tor n, 0 ≤ S2 (fun _ => l) bT (bxS_tC n) x y := fun x y => S2_nonneg hl bxS_tC_nn x y
  have T0 : ∀ x y : Tor n, 0 ≤ S2 (fun _ => l) bT (bx_tK n) x y := fun x y => S2_nonneg hl bx_tK_nn x y
  have one : ∀ u ∈ smb_cu (0 : Tor n) r, ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bx_tK n) u v ≤ C * (2500 * r ^ 2 + 8 * n ^ 4 * ε) := fun u hu => by
    have w := fun y => walk_SL (lam := fun _ : Tor n => l) hl bxS_tC_nn bxS_tC_symm v0 (bx_tK_symm.sub bxS_tC_symm) bT u y
    rw [add_sub_cancel] at w
    calc _ ≤ ∑ v ∈ smb_cu (0 : Tor n) r, (S2 (fun _ => l) bT (bxS_tC n) u v + ∑ z, ∑ z', S2 (fun _ => l) bT (bxS_tC n) u z * (bx_tK n - bxS_tC n) z z' * S2 (fun _ => l) bT (bx_tK n) z' v) := Finset.sum_le_sum fun v _ => w v
      _ = ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bxS_tC n) u v + ∑ z, ∑ z', S2 (fun _ => l) bT (bxS_tC n) u z * (bx_tK n - bxS_tC n) z z' * ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bx_tK n) z' v := by
          rw [Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z' _ => by rw [Finset.mul_sum]
      _ ≤ C * (2500 * r ^ 2) + ∑ z : Tor n, ∑ z' : Tor n, C * bx_tK n z z' * ε := by
          refine add_le_add ?_ (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_)
          · calc _ ≤ ∑ v ∈ smb_cu (0 : Tor n) r, C * bx_gr (bxS_c u) (bxS_c v) := Finset.sum_le_sum fun v _ => G u v
              _ = C * ∑ v ∈ smb_cu (0 : Tor n) r, bx_gr (bxS_c u) (bxS_c v) := by rw [Finset.mul_sum]
              _ ≤ _ := mul_le_mul_of_nonneg_left ((smb_cu_sum r (f := bx_gr (bxS_c u)) (gr0 _)).trans (smb_gr_sum r1 _ (smb_cu_nrm.1 hu))) C0
          · by_cases nz : (bx_tK n - bxS_tC n) z z' = 0
            · rw [nz, mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg C0 (bx_tK_nn _ _)) ε0
            · have h1 : S2 (fun _ => l) bT (bxS_tC n) u z ≤ C := (G u z).trans (mul_le_of_le_one_right C0 (gr1 _ _))
              have h2 : (bx_tK n - bxS_tC n) z z' ≤ bx_tK n z z' := by rw [Matrix.sub_apply]; have := bxS_tC_nn z z'; linarith
              exact mul_le_mul (mul_le_mul h1 h2 (v0 _ _) C0) (hε z' (smb_far z z' nz).2) (Finset.sum_nonneg fun v _ => T0 _ _) (mul_nonneg C0 (bx_tK_nn _ _))
      _ = _ := by
          have : ∑ z : Tor n, ∑ z' : Tor n, C * bx_tK n z z' * ε = C * ε * ∑ z : Tor n, ∑ z' : Tor n, bx_tK n z z' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ => by ring
          rw [this]
          simp only [bxS_tK_row]
          rw [Finset.sum_const, nsmul_eq_mul]
          simp only [Finset.card_univ, Fintype.card_fun, Tor, ZMod.card, Fintype.card_fin]; push_cast; ring
  calc _ ≤ ∑ u ∈ smb_cu (0 : Tor n) r, C * (2500 * (r : ℝ) ^ 2 + 8 * n ^ 4 * ε) := Finset.sum_le_sum one
    _ = (smb_cu (0 : Tor n) r).card * (C * (2500 * (r : ℝ) ^ 2 + 8 * n ^ 4 * ε)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 81 * r ^ 4 * (C * (2500 * (r : ℝ) ^ 2 + 8 * n ^ 4 * ε)) := mul_le_mul_of_nonneg_right cc (by positivity)
    _ = _ := by ring

lemma smb_cf_low (a0 : 0 < a) {x : Z4} (h : a * nrm x ≤ 8) : 2 / 257 ≤ cf a x := by
  have e : cf a x = 2 / (1 + ∑ i, (a * (x i : ℝ)) ^ 2) := rfl
  rw [e]
  have : ∑ i, (a * (x i : ℝ)) ^ 2 ≤ ∑ i : Fin 4, (64 : ℝ) := Finset.sum_le_sum fun i _ => by
    have h1 : |(x i : ℝ)| ≤ nrm x := by have := le_nrm x i; rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
    have h2 : |a * (x i : ℝ)| ≤ 8 := by rw [abs_mul, abs_of_pos a0]; exact (mul_le_mul_of_nonneg_left h1 a0.le).trans h
    have := sq_le_sq' (by have := abs_nonneg (a * (x i : ℝ)); linarith [neg_abs_le (a * (x i : ℝ))]) (le_of_abs_le h2)
    linarith
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  simp at this ⊢; linarith

/-- The two-point function between the faces and the cube. -/
lemma smb_ε {V : Finset Z4} (H : bxS_Set l b a 0 n V bT β) {ρ E s : ℝ} {m r' : ℕ} {S W : Finset Z4} (D : bxS_Dat l b a 0 n β ρ E s m r' S W) {r : ℕ} (hr : a * r ≤ 8) (hrn : 32 * r ≤ n)
    (z : Tor n) (hz : n ≤ 2 * nrm (bxS_c z) + 2) : ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bx_tK n) z v ≤ (257 / 2) ^ 3 / a ^ 3 * bxS_ε l b a m := by
  classical
  have a0 := H.a0
  have n64 := D.n64
  set κ : ℝ := (2 / 257) ^ 3 * a ^ 3 with hκ
  have κ0 : 0 < κ := by positivity
  have key := bxS_torD H D (R := n / 32 + 1) le_rfl (h := fun v => if v ∈ smb_cu (0 : Tor n) r then κ else 0) (fun v => by split_ifs <;> positivity) (fun v => by
      split_ifs with h
      · have h1 := smb_cf_low a0 (x := bxS_c v) (by
          have : (nrm (bxS_c v) : ℝ) ≤ r := by exact_mod_cast smb_cu_nrm.1 h
          exact (mul_le_mul_of_nonneg_left this a0.le).trans hr)
        unfold bxS_w
        rw [hκ, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 3) (by positivity)
      · exact bxS_w_nn a0 _) (h1 := 0) le_rfl (fun v hv => by
        rw [ite_eq_right fun h => by have := smb_cu_nrm.1 h; omega]) z (by omega)
  rw [zero_mul, mul_zero, zero_add] at key
  have e : mf (fun _ => l) bT (bx_tK n) (fun v => if v ∈ smb_cu (0 : Tor n) r then κ else 0) z = κ * ∑ v ∈ smb_cu (0 : Tor n) r, S2 (fun _ => l) bT (bx_tK n) z v := by
    unfold mf
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [e] at key
  calc _ ≤ bxS_ε l b a m / κ := by rw [le_div_iff₀ κ0, mul_comm]; exact key
    _ = _ := by rw [hκ]; field_simp
end
end Rg
