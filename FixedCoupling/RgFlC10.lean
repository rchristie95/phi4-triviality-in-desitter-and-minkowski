import FixedCoupling.RgFlC8
/-!
# Packages F3, F4, part 10: distances of sites in neighbouring blocks and in connected polymers
-/
open Finset
set_option linter.unusedSectionVars false
namespace Rg
variable {L N j : ℕ} [NeZero L]

theorem flC_vma {n : ℕ} [NeZero n] (k : ℤ) : ((k : ZMod n)).valMinAbs.natAbs ≤ k.natAbs := by
  rcases mom_vma (M := n) (k := k) _ rfl with h | h
  · rw [h]
  · have := ZMod.natAbs_valMinAbs_le (k : ZMod n)
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h; omega

theorem flC_len_cor {k : ℕ} {b : st_Blk L N j} {x : norm_Site 4 (L ^ N)} (hx : x ∈ st_nb k b) : cov_len (x - st_cor b) ≤ 4 * ((k + 1) * L ^ j) := by
  obtain ⟨n, hn, rfl⟩ := hx
  have h1 : ∀ i, ((sob_pi (L ^ N) n - st_cor b : norm_Site 4 (L ^ N)) i).valMinAbs.natAbs ≤ (k + 1) * L ^ j := fun i => by
    have e : (sob_pi (L ^ N) n - st_cor b : norm_Site 4 (L ^ N)) i = ((n i - st_co b i : ℤ) : ZMod (L ^ N)) := by
      simp [sob_pi, st_cor, mom_pr]
    rw [e]
    refine (flC_vma _).trans ?_
    have := hn i
    simp only [sob_sh] at this
    have h3 : (((k + 1) * L ^ j : ℕ) : ℤ) = (k + 1) * (L : ℤ) ^ j := by push_cast; ring
    push_cast at this
    zify
    rw [abs_le]
    have h4 : (0 : ℤ) ≤ (L : ℤ) ^ j := by positivity
    have h5 : (0 : ℤ) ≤ k * (L : ℤ) ^ j := by positivity
    constructor <;> nlinarith [this.1, this.2]
  unfold cov_len
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp

theorem flC_len_tri (x y z : norm_Site 4 (L ^ N)) : cov_len (y - x) ≤ cov_len (y - z) + cov_len (z - x) := by
  have := (cov_len_ok (n := L ^ N)).add (y - z) (z - x); simpa using this
theorem flC_len_symm (x y : norm_Site 4 (L ^ N)) : cov_len (y - x) = cov_len (x - y) := by
  have := (cov_len_ok (n := L ^ N)).neg (x - y); rwa [neg_sub] at this

/-- Every site of `flC_N U` is close to a site of `U`. -/
theorem flC_near (hj : j + 1 ≤ N) {U : Finset (st_Blk L N (j + 1))} {y : norm_Site 4 (L ^ N)} (hy : st_bk j y ∈ flC_N U) :
    ∃ z : norm_Site 4 (L ^ N), st_bk (j + 1) z ∈ U ∧ cov_len (y - z) ≤ 24 * L ^ (j + 1) := by
  obtain ⟨B, hB, h⟩ := flC_mem_N.1 hy
  refine ⟨st_cor B, by rwa [stF_bk_cor hj], (flC_len_cor ((flC_nb hj).2 h)).trans ?_⟩
  nlinarith [Nat.zero_le (L ^ (j + 1))]
theorem flC_near1 (hj : j + 1 ≤ N) (x : norm_Site 4 (L ^ N)) {y : norm_Site 4 (L ^ N)} (hy : st_bk j y ∈ flC_N {(st_bk (j + 1) x : st_Blk L N (j + 1))}) :
    cov_len (y - x) ≤ 24 * L ^ (j + 1) := by
  obtain ⟨B, hB, h⟩ := flC_mem_N.1 hy
  rw [mem_singleton] at hB; subst hB
  have h1 := flC_len_cor ((flC_nb hj).2 h)
  have h2 := flC_len_cor (stF_self_nb hj 0 x)
  have h3 := flC_len_tri x y (st_cor (st_bk (j + 1) x : st_Blk L N (j + 1)))
  rw [flC_len_symm x (st_cor _)] at h3
  nlinarith

theorem flC_conn (hj : j ≤ N) {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) {x y : norm_Site 4 (L ^ N)} (hx : st_bk j x ∈ X) (hy : st_bk j y ∈ X) :
    cov_len (y - x) ≤ 8 * (X.card * L ^ j) := by
  have h1 := bnd_conn_box (bnd_step_torus _) hX hx hy
  have h2 := flC_len_cor ((st_mem_nb hj _).2 h1)
  have h4 := flC_len_cor (stF_self_nb hj 0 x)
  have h3 := flC_len_tri x y (st_cor (st_bk j x : st_Blk L N j))
  rw [flC_len_symm x (st_cor _)] at h3
  have hc : 1 ≤ X.card := card_pos.2 ⟨_, hx⟩
  rw [Nat.sub_add_cancel hc] at h2
  have : L ^ j ≤ X.card * L ^ j := Nat.le_mul_of_pos_left _ hc
  omega
end Rg
