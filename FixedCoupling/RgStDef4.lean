import FixedCoupling.RgStDef3
/-!
# Bridges between the block conventions, and first checks of the definitions
* `st_mem_bl`, `st_mem_nb`: `st_bl b`, `st_nb k b` (cubes, as in the Sobolev files) in terms of `st_bk` and `bnd_box` (T2, T6 files).
* `st_e`: the equivalence with `sob_Blk`, which carries blocks, neighbourhoods, charts, `sob_sub`.
* `st_mom_box`: the same for the corner sites of the moment files.
* `st_wj_succ`, `st_wj_eq`: `w_{j+1} = w_j + Γ_{j+1}`, and `w_j` is one piece `cov_Gam` between `0` and the cut `j`.
* `st_mon_lift`: the monomials on the torus and on `ℤ⁴`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L]

/-- The equivalence of the two index types. -/
def st_e (L N j : ℕ) [NeZero L] : sob_Blk 4 L N j ≃ st_Blk L N j where
  toFun b i := ((b i : ℕ) : ZMod (L ^ (N - j)))
  invFun b i := ⟨(b i).val, ZMod.val_lt _⟩
  left_inv b := by funext i; exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (b i).2])
  right_inv b := by funext i; simp

theorem st_e_symm_val (b : st_Blk L N j) (i : Fin 4) : (((st_e L N j).symm b i : Fin _) : ℕ) = (b i).val := rfl
theorem st_co_eq (b : st_Blk L N j) : st_co b = sob_co ((st_e L N j).symm b) := rfl
theorem st_bl_eq (b : st_Blk L N j) : st_bl b = sob_blk ((st_e L N j).symm b) := rfl
theorem st_nb_eq (k : ℕ) (b : st_Blk L N j) : st_nb k b = sob_nbd k ((st_e L N j).symm b) := rfl
theorem st_cht_eq (b : st_Blk L N j) : st_cht b = sob_cht 16 ((st_e L N j).symm b) := rfl

theorem st_bk_val (hj : j ≤ N) (x : norm_Site 4 (L ^ N)) (i : Fin 4) :
    ((st_bk j x : st_Blk L N j) i).val = (x i).val / L ^ j := by
  have hR : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have h : (x i).val / L ^ j < L ^ (N - j) := by
    rw [Nat.div_lt_iff_lt_mul hR, ← pow_add, show N - j + j = N by omega]; exact ZMod.val_lt _
  simp only [st_bk, sd_blk, ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- The sites of a block. -/
theorem st_mem_bl (hj : j ≤ N) {b : st_Blk L N j} {x : norm_Site 4 (L ^ N)} : x ∈ st_bl b ↔ st_bk j x = b := by
  rw [st_bl_eq, sob_mem_blk hj]
  constructor
  · intro h; funext i; apply ZMod.val_injective; rw [st_bk_val hj, h i]; rfl
  · rintro rfl i; rw [st_e_symm_val, st_bk_val hj]

/-- The neighbourhood `b^□` as the blocks at sup distance at most `k`. -/
theorem st_mem_nb (hj : j ≤ N) (k : ℕ) {b : st_Blk L N j} {x : norm_Site 4 (L ^ N)} :
    x ∈ st_nb k b ↔ st_bk j x ∈ bnd_box k b := by
  rw [st_nb_eq, sob_nbd_iff hj, bnd_mem_box]
  constructor
  · rintro ⟨b', hx, m, hm⟩
    refine ⟨fun i => ((b' i : ℕ) : ℤ) + (L ^ (N - j) : ℕ) * m i - ((b i).val : ℤ), hm, fun i => ?_⟩
    have h1 := (sob_mem_blk hj).1 hx i
    simp only [st_bk, sd_blk, h1]
    push_cast
    rw [show ((L : ZMod (L ^ (N - j))) ^ (N - j)) = 0 by exact_mod_cast ZMod.natCast_self (L ^ (N - j))]
    simp
  · rintro ⟨z, hz, h⟩
    refine ⟨(st_e L N j).symm (st_bk j x), ?_, ?_⟩
    · rw [← st_bl_eq, st_mem_bl hj]
    · have h2 : ∀ i, ∃ m : ℤ, (((st_bk j x : st_Blk L N j) i).val : ℤ) + (L ^ (N - j) : ℕ) * m - ((b i).val : ℤ) = z i := by
        intro i
        have h3 : (((((st_bk j x : st_Blk L N j) i).val : ℤ) - ((b i).val : ℤ) : ℤ) : ZMod (L ^ (N - j))) = (z i : ℤ) := by
          push_cast; rw [ZMod.natCast_val, ZMod.natCast_val]; simp only [ZMod.cast_id', id]; rw [h i]; ring
        obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
        exact ⟨m, by push_cast at hm ⊢; linarith⟩
      choose m hm using h2
      exact ⟨m, fun i => by have := hm i; rw [st_e_symm_val, st_e_symm_val, this]; exact hz i⟩

/-- The blocks of scale `j` in `B`, in both conventions. -/
theorem st_up_iff (hj : j + 1 ≤ N) (b : st_Blk L N j) (B : st_Blk L N (j + 1)) :
    st_up b = B ↔ (st_e L N j).symm b ∈ sob_sub ((st_e L N (j + 1)).symm B) := by
  rw [sob_mem_sub]
  have h : ∀ i, ((st_up b i).val : ℕ) = (b i).val / L := fun i => by
    have h1 : (b i).val / L < L ^ (N - (j + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos L), ← pow_succ, show N - (j + 1) + 1 = N - j by omega]; exact ZMod.val_lt _
    simp only [st_up, st_ifUp, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  constructor
  · rintro rfl i; exact (h i).symm
  · intro h1; funext i; apply ZMod.val_injective; rw [h i]; exact h1 i

/-- The block of the next scale of the block of a site. -/
theorem st_up_bk (hj : j + 1 ≤ N) (x : norm_Site 4 (L ^ N)) : st_up (st_bk j x : st_Blk L N j) = st_bk (j + 1) x := by
  rw [st_up_iff hj, sob_mem_sub]; intro i
  rw [st_e_symm_val, st_e_symm_val, st_bk_val (by omega), st_bk_val hj, Nat.div_div_eq_div_mul, ← pow_succ]

/-- The regulator `𝒢` in the notation of the Sobolev files. -/
theorem st_RcG_eq (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RcG q g γ X φ = norm_cG q.κ (st_h q.k₀ L j g) (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P sob_blk (sob_nbd 16) (sob_cht 16) γ
      (X.map (st_e L N j).symm.toEmbedding) fun _ => φ := by
  simp only [st_RcG, norm_cG, norm_H, norm_Gt, sum_map, Equiv.coe_toEmbedding, st_bl_eq, st_nb_eq, st_cht_eq]
/-- The regulator `G` in the notation of the Sobolev files. -/
theorem st_RG_eq (q : st_Prm) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RG q X φ = norm_G (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (sob_nbd 16) (X.map (st_e L N j).symm.toEmbedding) fun _ => φ := by
  simp only [st_RG, norm_G, sum_map, Equiv.coe_toEmbedding, st_nb_eq]

/-- The corner of a block as a site. -/
def st_cor (b : st_Blk L N j) : norm_Site 4 (L ^ N) := mom_pr (L ^ N) (st_co b)
theorem st_cor_grid (b : st_Blk L N j) : st_cor b ∈ (mom_grid (L ^ j) : Set (norm_Site 4 (L ^ N))) := fun i =>
  ⟨((b i).val : ℤ), by simp [st_cor, mom_pr, st_co]⟩
/-- Cubes in the notation of the moment files: `k = 0` is the block, `k = 16` is `b^(□,1)`. -/
theorem st_mom_box (k : ℕ) (b : st_Blk L N j) (x : norm_Site 4 (L ^ N)) :
    x ∈ mom_box (st_cor b) (-k * (L ^ j : ℕ)) ((k + 1) * (L ^ j : ℕ)) ↔ x ∈ st_nb k b := by
  simp only [mom_box, mem_filter, mem_univ, true_and, st_nb, sob_nb, sob_cube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨st_co b + m, fun i => ?_, ?_⟩
    · have := hm i; simp only [sob_sh, Pi.add_apply]; push_cast at this ⊢; constructor <;> linarith
    · rw [st_cor, ← map_add]; rfl
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n - st_co b, fun i => ?_, ?_⟩
    · have := hn i; simp only [sob_sh] at this; simp only [Pi.sub_apply]; push_cast at this ⊢; constructor <;> linarith
    · rw [st_cor, ← map_add, add_sub_cancel]; rfl

/-! ### The covariances -/
theorem st_wj_succ (Nc L N j : ℕ) (σ aD a : ℝ) :
    st_wj Nc L N (j + 1) σ aD a = st_wj Nc L N j σ aD a + st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1)) := sum_range_succ _ _

theorem st_Tj_mono {L : ℕ} [NeZero L] {σ : ℝ} (hσ : 0 ≤ σ) (i : ℕ) : 0 ≤ cov_Tj L σ i ∧ cov_Tj L σ i ≤ cov_Tj L σ (i + 1) := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  unfold cov_Tj
  constructor
  · split_ifs <;> positivity
  · rw [ite_eq_right (Nat.succ_ne_zero i)]
    split_ifs
    · positivity
    · have : (L : ℝ) ^ i ≤ (L : ℝ) ^ (i + 1) := pow_le_pow_right₀ h1 (Nat.le_succ i)
      gcongr

/-- `w_j` is the single piece between the cuts `0` and `j`. -/
theorem st_wj_eq {Nc : ℕ} (hN : 2 ≤ Nc) (L N j : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 ≤ σ) (aD a : ℝ) :
    st_wj Nc L N j σ aD a = fun x y =>
      cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) aD a 0 (cov_Tj L σ j) (y - x) := by
  induction j with
  | zero => funext x y; simp [st_wj, cov_Tj, cov_Gam]
  | succ j ih =>
    rw [st_wj_succ, ih]
    funext x y
    have h := st_Tj_mono (L := L) hσ j
    rw [st_Gam_add (cov_cut_f0 hN) _ aD a le_rfl h.1 h.2]
    exact congrArg (cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) aD a 0 (cov_Tj L σ j) (y - x) + ·) (one_mul _)

/-! ### Monomials -/
theorem st_mon_lift {M : ℕ} (S : sY_Idx 4) (f : norm_Site 4 M → ℝ) (x : sY_Site 4) :
    st_mon S f (con_pi x) = sY_mon S (con_lift f) x := by
  have a : ∀ (x : sY_Site 4) μ, (con_pi x : norm_Site 4 M) + Pi.single μ 1 = con_pi (x + sY_e μ) := fun x μ => by
    funext i; by_cases h : i = μ
    · subst h; simp [con_pi, sY_e]
    · simp [con_pi, sY_e, h]
  have b : ∀ (x : sY_Site 4) μ, (con_pi x : norm_Site 4 M) - Pi.single μ 1 = con_pi (x - sY_e μ) := fun x μ => by
    funext i; by_cases h : i = μ
    · subst h; simp [con_pi, sY_e]
    · simp [con_pi, sY_e, h]
  cases S <;> simp only [st_mon, sY_mon, st_D, st_L, sY_D, sY_L, sY_DD, a, b, con_lift]
end Rg
