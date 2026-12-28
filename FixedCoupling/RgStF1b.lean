import FixedCoupling.RgStF4b
/-! # Package 6: 6s, lattice symmetries act on the blocks -/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section act
variable {M : ℕ} (T : sY_Sym 4)
theorem stF_eps_sq (i : Fin 4) : ((T.ε i : ZMod M)) * (T.ε i : ZMod M) = 1 := by
  rcases T.hε i with h | h <;> rw [h] <;> simp
theorem stF_eps_abs (i : Fin 4) (z : ℤ) : |T.ε i * z| = |z| := by
  rcases T.hε i with h | h <;> rw [h] <;> simp
/-- The inverse of the action. -/
def stF_inv (y : norm_Site 4 M) : norm_Site 4 M := fun i => (T.ε (T.σ i) : ZMod M) * (y (T.σ i) - (T.t (T.σ i) : ZMod M))
theorem stF_act_inv (y : norm_Site 4 M) : st_act T (stF_inv T y) = y := by
  funext i
  simp only [st_act, stF_inv, Equiv.apply_symm_apply]
  rw [← mul_assoc, stF_eps_sq]; ring
theorem stF_inv_act (x : norm_Site 4 M) : stF_inv T (st_act T x) = x := by
  funext i
  simp only [st_act, stF_inv, Equiv.symm_apply_apply]
  rw [add_sub_cancel_right, ← mul_assoc, stF_eps_sq, one_mul]
/-- The action as a permutation of the sites. -/
def stF_perm : Equiv.Perm (norm_Site 4 M) := ⟨st_act T, stF_inv T, stF_inv_act T, stF_act_inv T⟩
@[simp] theorem stF_perm_apply (x : norm_Site 4 M) : stF_perm T x = st_act T x := rfl
end act

section blocks
variable {L N j : ℕ} [NeZero L]
/-- The corner of a block is a site of the block. -/
theorem stF_bk_cor (hj : j ≤ N) (b : st_Blk L N j) : (st_bk j (st_cor b) : st_Blk L N j) = b := by
  funext i; apply ZMod.val_injective
  rw [st_bk_val hj]
  have hR : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have e : st_cor b i = ((L ^ j * (b i).val : ℕ) : ZMod (L ^ N)) := by simp [st_cor, mom_pr, st_co]
  have h1 : L ^ j * (b i).val < L ^ N := by
    calc L ^ j * (b i).val < L ^ j * L ^ (N - j) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hR
      _ = L ^ N := by rw [← pow_add]; congr 1; omega
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mul_div_cancel_left _ hR]
/-- Blocks at distance at most `m`, in terms of sites. -/
theorem stF_box_iff (hj : j ≤ N) (m : ℕ) (a b : st_Blk L N j) : b ∈ bnd_box m a ↔ ∃ x y : norm_Site 4 (L ^ N), st_bk j x = a ∧ st_bk j y = b ∧
    ∃ z : Fin 4 → ℤ, (∀ i, |z i| ≤ (m * L ^ j : ℕ)) ∧ ∀ i, y i = x i + (z i : ZMod (L ^ N)) := by
  constructor
  · intro h
    obtain ⟨z, hz, h⟩ := bnd_mem_box.1 h
    refine ⟨st_cor a, st_cor b, stF_bk_cor hj a, stF_bk_cor hj b, fun i => L ^ j * z i, fun i => ?_, fun i => ?_⟩
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      have := hz i
      push_cast
      rw [mul_comm]; gcongr
    · have h1 : (((b i).val : ℤ) - (a i).val - z i : ℤ) ≡ 0 [ZMOD (L ^ (N - j) : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h i]; ring
      obtain ⟨c, hc⟩ := (Int.modEq_zero_iff_dvd.1 h1)
      have h2 : (((L ^ j * (b i).val : ℕ) : ℤ) : ZMod (L ^ N)) = (((L ^ j * (a i).val : ℕ) : ℤ) + L ^ j * z i : ℤ) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        refine ⟨-c, ?_⟩
        have e : ((L ^ N : ℕ) : ℤ) = L ^ j * (L ^ (N - j) : ℕ) := by
          push_cast; rw [← pow_add]; congr 1; omega
        rw [e]; push_cast at hc ⊢
        linear_combination (-(L : ℤ) ^ j) * hc
      have e1 : ∀ c : st_Blk L N j, st_cor c i = (((L ^ j * (c i).val : ℕ) : ℤ) : ZMod (L ^ N)) := fun c => by simp [st_cor, mom_pr, st_co]
      rw [e1, e1, h2]; push_cast; ring
  · rintro ⟨x, y, rfl, rfl, z, hz, h⟩
    have := stF_nb_add (k := 0) (m := m) (b := (st_bk j x : st_Blk L N j)) (stF_self_nb hj 0 x) z hz h
    rwa [zero_add, st_mem_nb hj] at this

theorem stF_adj_iff (a b : st_Blk L N j) : (st_G L N j).Adj a b ↔ a ≠ b ∧ b ∈ bnd_box 1 a := by
  constructor
  · intro h
    refine ⟨h.1, bnd_mem_box.2 ?_⟩
    choose z hz hz' using bnd_step_torus (L ^ (N - j)) a b h
    exact ⟨z, by simpa using hz, hz'⟩
  · exact fun h => stF_box_one h.2 h.1.symm

/-- What is needed of the permutation of blocks that belongs to a symmetry. -/
structure stF_Tau (T : sY_Sym 4) (τ : Equiv.Perm (st_Blk L N j)) : Prop where
  bk : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x)
theorem stF_tau_box (hj : j ≤ N) {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N j)} (h : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x))
    (m : ℕ) (a b : st_Blk L N j) : τ b ∈ bnd_box m (τ a) ↔ b ∈ bnd_box m a := by
  rw [stF_box_iff hj, stF_box_iff hj]
  constructor
  · rintro ⟨x, y, hx, hy, z, hz, h1⟩
    refine ⟨stF_inv T x, stF_inv T y, τ.injective ?_, τ.injective ?_, fun i => T.ε (T.σ i) * z (T.σ i), fun i => ?_, fun i => ?_⟩
    · rw [← h, stF_act_inv, hx]
    · rw [← h, stF_act_inv, hy]
    · rw [stF_eps_abs]; exact hz _
    · simp only [stF_inv, h1]; push_cast; ring
  · rintro ⟨x, y, rfl, rfl, z, hz, h1⟩
    refine ⟨st_act T x, st_act T y, h x, h y, fun i => T.ε i * z (T.σ.symm i), fun i => ?_, fun i => ?_⟩
    · rw [stF_eps_abs]; exact hz _
    · simp only [st_act, h1]; push_cast; ring
theorem stF_tau_exists (hj : j ≤ N) {T : sY_Sym 4} (hT : st_pres L N j T) :
    ∃ τ : Equiv.Perm (st_Blk L N j), ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x) := by
  let f : st_Blk L N j → st_Blk L N j := fun b => st_bk j (st_act T (st_cor b))
  have hf : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = f (st_bk j x) := fun x => hT _ _ (stF_bk_cor hj _).symm
  have hs : Function.Surjective f := fun b => ⟨st_bk j (stF_inv T (st_cor b)), by rw [← hf, stF_act_inv, stF_bk_cor hj]⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hs), hf⟩
theorem stF_tau_adj (hj : j ≤ N) {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N j)} (h : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x))
    (a b : st_Blk L N j) : (st_G L N j).Adj (τ a) (τ b) ↔ (st_G L N j).Adj a b := by
  rw [stF_adj_iff, stF_adj_iff, stF_tau_box hj h, τ.injective.ne_iff]
theorem stF_tau_X (hj : j ≤ N) {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N j)} (h : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x))
    (X : Finset (st_Blk L N j)) : st_actX T X = X.image τ := by
  ext b; simp only [st_actX, mem_image, st_sites, mem_filter, mem_univ, true_and, h]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨st_cor a, by rwa [stF_bk_cor hj], by rw [stF_bk_cor hj]⟩
theorem stF_tau_nb (hj : j ≤ N) {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N j)} (h : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x))
    (k : ℕ) (b : st_Blk L N j) (x : norm_Site 4 (L ^ N)) : st_act T x ∈ st_nb k (τ b) ↔ x ∈ st_nb k b := by
  rw [st_mem_nb hj, st_mem_nb hj, h, stF_tau_box hj h]
theorem stF_tau_up (hj : j + 1 ≤ N) {T : sY_Sym 4} {τ : Equiv.Perm (st_Blk L N j)} (h : ∀ x : norm_Site 4 (L ^ N), st_bk j (st_act T x) = τ (st_bk j x))
    {τ' : Equiv.Perm (st_Blk L N (j + 1))} (h' : ∀ x : norm_Site 4 (L ^ N), st_bk (j + 1) (st_act T x) = τ' (st_bk (j + 1) x)) (b : st_Blk L N j) :
    st_up (τ b) = τ' (st_up b) := by
  have e := stF_bk_cor (by omega : j ≤ N) b
  rw [← e, ← h, st_up_bk hj, st_up_bk hj, h']
end blocks

theorem st_6s : Spec6s := by
  intro E hE T
  have hj := hE.sc.hj
  refine ⟨fun i hi hT => ?_, fun τ τ' h h' b => stF_tau_up hj.le h h' b⟩
  have hi' : i ≤ E.N := by omega
  obtain ⟨τ, h⟩ := stF_tau_exists hi' hT
  exact ⟨τ, h, stF_tau_adj hi' h, stF_tau_X hi' h, fun k _ b x => stF_tau_nb hi' h k b x⟩
end Rg
