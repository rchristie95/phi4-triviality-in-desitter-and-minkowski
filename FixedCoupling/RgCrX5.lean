import FixedCoupling.RgCrDef
import FixedCoupling.RgCrX4
import DSTriviality.BridgeWallCond
import DSTriviality.SphFlat
/-!
# `crit_sus`, and the sharp length with a general set in place of a cube

`crX_sus : crit_sus`.  `crX_len`: the statement `crit_len` with a set `S` that contains the origin and lies in `cube n`, in place of `cube n` itself.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.GS

/-- The lattice averages of `crit_rho` are those of `nphi`. -/
lemma crX_gibbs {lam : ℝ} (h : 0 < lam) (nu : ℝ) (V : Finset FlatTriviality.Site) (a b : FlatTriviality.Site) :
    FlatTriviality.gibbs (crit_rho lam nu) 1 V (fun φ => φ a * φ b) = Spin.gV (nphi (lam / 4) (8 + nu)) (fl 1) V a b := by
  have hl : 0 < lam / 4 := by positivity
  have W : FlatTriviality.WLaw (FlatTriviality.phiSpin (lam / 4) ((8 + nu) / 2)) (nphi (lam / 4) (2 * ((8 + nu) / 2))) :=
    ⟨FlatTriviality.good_phi hl _, lieb_phi hl _, fin_phi hl _, bdd_phi hl _, fun J hJ => FlatTriviality.crit_phi_le hl _ hJ⟩
  have := FlatTriviality.gibbs_gV W (J := 1) zero_le_one V a b
  rw [Real.toNNReal_one, show 2 * ((8 + nu) / 2) = 8 + nu by ring] at this
  exact this

lemma crX_Jc {lam : ℝ} (h : 0 < lam) {nc : ℝ} (hc : FlatTriviality.Critical (crit_rho lam nc) 1) : Jc (nphi (lam / 4) (8 + nc)) = 1 := by
  have := (FlatTriviality.crit_nphi (show 0 < lam / 4 by positivity) _ _).1 hc
  rw [show 2 * ((8 + nc) / 2) = 8 + nc by ring] at this
  exact_mod_cast this.symm

/-- **The susceptibility above the critical point, with one logarithm.** -/
theorem crX_sus : crit_sus := by
  obtain ⟨C, C0, hC⟩ := crX_Xi
  refine ⟨C, 1, C0, one_pos, fun lam h0 h1 nc hc δ d0 d1 n => ?_⟩
  have hl : 0 < lam / 4 := by positivity
  obtain ⟨su, xi⟩ := hC hl (by linarith) (8 + nc) (crX_Jc h0 hc) δ ⟨d0, d1⟩
  refine le_trans ?_ xi
  refine le_trans (sum_le_sum fun x _ => ?_) (Xi_sum su (FlatTriviality.cube n))
  rw [crX_gibbs h0, show 8 + (nc + δ) = 8 + nc + δ by ring]
  exact gV_SS (fun x => ne_top_of_le_ne_top su (_root_.le_tsum _ x)) _ x

open Classical in
/-- The sharp length above the critical point: a set `S` in a cube, with boundary flux at most `½`. -/
def crX_Len : Prop := ∃ C ls : ℝ, 0 < C ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ^ 2 ≤ C / δ * (1 + |Real.log δ|) ^ 2 ∧ ∃ S : Finset FlatTriviality.Site, 0 ∈ S ∧ S ⊆ FlatTriviality.cube n ∧
    ∑ x ∈ S, ∑ y ∈ FlatTriviality.cube (n + 1) \ S,
      (if FlatTriviality.nbr x y then FlatTriviality.gibbs (crit_rho lam (nc + δ)) 1 S (fun φ => φ 0 * φ x) else 0) ≤ 1 / 2

/-- The flux does not depend on the outer set. -/
lemma crX_Ys_eq (ρ : Measure ℝ) (J : ℝ≥0) {S W W' : Finset Z4} (h : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) (h' : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W') :
    Ys ρ J S W = Ys ρ J S W' := by
  classical
  unfold Ys
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨_, b⟩, c⟩ => ⟨⟨h' x hx y c, b⟩, c⟩, fun ⟨⟨_, b⟩, c⟩ => ⟨⟨h x hx y c, b⟩, c⟩⟩

lemma crX_out {n : ℕ} {S : Finset Z4} (h : S ⊆ zb n) : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ zb (n + 1) := fun x hx y k => by
  have := (nn_step k).trans (Nat.succ_le_succ (mem_zb.1 (h hx)))
  exact mem_zb.2 this

open Classical in
/-- The flux of the statement is that of the proofs. -/
lemma crX_flux_eq {lam : ℝ} (h : 0 < lam) (nu : ℝ) (S W : Finset FlatTriviality.Site) :
    ∑ x ∈ S, ∑ y ∈ W \ S, (if FlatTriviality.nbr x y then FlatTriviality.gibbs (crit_rho lam nu) 1 S (fun φ => φ 0 * φ x) else 0) = Ys (nphi (lam / 4) (8 + nu)) 1 S W := by
  unfold Ys
  rw [NNReal.coe_one, one_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun y _ => crX_gibbs h nu S 0 x
  ext y
  simp only [mem_filter, FlatTriviality.nbr_iff]

/-- **The sharp length above the critical point.** -/
theorem crX_len : crX_Len := by
  obtain ⟨C, C0, hC⟩ := crX_set
  refine ⟨C, 1, C0, one_pos, fun lam h0 h1 nc hc δ d0 d1 => ?_⟩
  obtain ⟨n, n1, n2, S, W, S0, Sn, SW, Y⟩ := hC (l := lam / 4) (by positivity) (by linarith) (8 + nc) (crX_Jc h0 hc) δ ⟨d0, d1⟩
  refine ⟨n, n1, n2, S, S0, Sn, ?_⟩
  rw [crX_flux_eq h0, show 8 + (nc + δ) = 8 + nc + δ by ring]
  change Ys _ 1 S (zb (n + 1)) ≤ _
  rw [← crX_Ys_eq _ _ SW (crX_out Sn)]
  exact Y.le

end Rg
