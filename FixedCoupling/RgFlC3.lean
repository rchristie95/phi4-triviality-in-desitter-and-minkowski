import FixedCoupling.RgFlA5
import FixedCoupling.RgFlDef
import FixedCoupling.RgStH7e
/-!
# Packages F3, F4, part 3: the exact facts for `fl_Par`, and truncation to a set of blocks
`flC_Q`: the conditions on the constants. `flC_env`: the environment of the step package with `g = 1`; the exact facts (locality, symmetry, linearity)
need no smallness. `flC_tV W`, `flC_tK W`: potentials and activities cut off outside a set `W` of blocks. `flC_N U`: the blocks of scale `j` that `V₊`, `K₊`
on `U` depend on.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section trunc
variable {L N j : ℕ} [NeZero L]
noncomputable def flC_N (U : Finset (st_Blk L N (j + 1))) : Finset (st_Blk L N j) := by
  classical exact univ.filter fun b => ∃ B ∈ U, st_up b ∈ bnd_box 4 B
noncomputable def flC_tK (W : Finset (st_Blk L N j)) (K : st_Act L N j) : st_Act L N j := by
  classical exact fun X => if X ⊆ W then K X else 0
noncomputable def flC_tV (W : Finset (st_Blk L N j)) (V : st_Pot L N) : st_Pot L N := by
  classical exact fun x => if st_bk j x ∈ W then V x else 0

theorem flC_mem_N {U : Finset (st_Blk L N (j + 1))} {b} : b ∈ flC_N U ↔ ∃ B ∈ U, st_up b ∈ bnd_box 4 B := by classical simp [flC_N]
theorem flC_N_mono {U U' : Finset (st_Blk L N (j + 1))} (h : U ⊆ U') : flC_N U ⊆ flC_N U' := fun b hb => by
  obtain ⟨B, h1, h2⟩ := flC_mem_N.1 hb; exact flC_mem_N.2 ⟨B, h h1, h2⟩
theorem flC_tK_in {W : Finset (st_Blk L N j)} (K : st_Act L N j) {X} (h : X ⊆ W) : flC_tK W K X = K X := by classical simp [flC_tK, h]
theorem flC_tK_out {W : Finset (st_Blk L N j)} (K : st_Act L N j) {X} (h : ¬ X ⊆ W) : flC_tK W K X = 0 := by classical simp [flC_tK, h]
theorem flC_tV_in {W : Finset (st_Blk L N j)} (V : st_Pot L N) {x} (h : st_bk j x ∈ W) : flC_tV W V x = V x := by classical simp [flC_tV, h]
theorem flC_tV_out {W : Finset (st_Blk L N j)} (V : st_Pot L N) {x} (h : st_bk j x ∉ W) : flC_tV W V x = 0 := by classical simp [flC_tV, h]
theorem flC_tV_real {W : Finset (st_Blk L N j)} {V : st_Pot L N} (h : ∀ x S, (V x S).im = 0) (x S) : (flC_tV W V x S).im = 0 := by
  by_cases hx : st_bk j x ∈ W
  · rw [flC_tV_in V hx]; exact h x S
  · rw [flC_tV_out V hx]; rfl
theorem flC_tK_adm {W : Finset (st_Blk L N j)} {K : st_Act L N j} (h : st_Adm K) : st_Adm (flC_tK W K) := by
  constructor <;> intro X hX <;> by_cases hW : X ⊆ W
  · rw [flC_tK_in K hW]; exact h.smooth X hX
  · rw [flC_tK_out K hW]; exact contDiff_const
  · rw [flC_tK_in K hW]; exact h.even X hX
  · rw [flC_tK_out K hW]; exact fun _ => rfl
  · rw [flC_tK_in K hW]; exact h.dep X hX
  · rw [flC_tK_out K hW]; exact stH_adm_zero.dep X hX
theorem flC_tK_le {q : st_Prm} {a g : ℝ} {W : Finset (st_Blk L N j)} (K : st_Act L N j) : st_nK q a g (flC_tK W K) ≤ st_nK q a g K := by
  have h0 : ∀ (p : Seminorm ℝ (st_Fld L N)) X φ, norm_T p (flC_tK W K X) φ ≤ norm_T p (K X) φ := fun p X φ => by
    by_cases hW : X ⊆ W
    · rw [flC_tK_in K hW]
    · rw [flC_tK_out K hW, show norm_T p (0 : st_Fn L N) φ = 0 from (norm_T_const p (0 : ℂ) φ).trans (by simp)]; exact bot_le
  unfold st_nK st_nl st_nh
  gcongr <;> exact h0 _ _ _
theorem flC_tK_mono {q : st_Prm} {a g : ℝ} {W W' : Finset (st_Blk L N j)} (h : W ⊆ W') (K : st_Act L N j) :
    st_nK q a g (flC_tK W K) ≤ st_nK q a g (flC_tK W' K) := by
  have : flC_tK W K = flC_tK W (flC_tK W' K) := by
    funext X; by_cases hW : X ⊆ W
    · rw [flC_tK_in K hW, flC_tK_in _ hW, flC_tK_in K (hW.trans h)]
    · rw [flC_tK_out K hW, flC_tK_out _ hW]
  rw [this]; exact flC_tK_le _
theorem flC_tK_congr {q : st_Prm} {a g : ℝ} {W : Finset (st_Blk L N j)} {K K' : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → X ⊆ W → K X = K' X) :
    st_nK q a g (flC_tK W K) = st_nK q a g (flC_tK W K') := stH_nK_congr fun X hX => by
  by_cases hW : X ⊆ W
  · rw [flC_tK_in K hW, flC_tK_in K' hW, h X hX hW]
  · rw [flC_tK_out K hW, flC_tK_out K' hW]
theorem flC_tK_add (W : Finset (st_Blk L N j)) (K K' : st_Act L N j) : flC_tK W (K + K') = flC_tK W K + flC_tK W K' := by
  funext X; simp only [flC_tK, Pi.add_apply]; split_ifs <;> simp
theorem flC_tK_smul (W : Finset (st_Blk L N j)) (c : ℂ) (K : st_Act L N j) : flC_tK W (c • K) = c • flC_tK W K := by
  funext X; simp only [flC_tK, Pi.smul_apply]; split_ifs <;> simp
theorem flC_tK_sub (W : Finset (st_Blk L N j)) (K K' : st_Act L N j) : flC_tK W (K - K') = flC_tK W K - flC_tK W K' := by
  funext X; simp only [flC_tK, Pi.sub_apply]; split_ifs <;> simp
theorem flC_tV_sub (W : Finset (st_Blk L N j)) (V V' : st_Pot L N) : flC_tV W (V - V') = flC_tV W V - flC_tV W V' := by
  funext x; simp only [flC_tV, Pi.sub_apply]; split_ifs <;> simp
/-- The sites of a neighbourhood. -/
theorem flC_nb (hj : j + 1 ≤ N) {B : st_Blk L N (j + 1)} {x : norm_Site 4 (L ^ N)} : x ∈ st_nb 4 B ↔ st_up (st_bk j x : st_Blk L N j) ∈ bnd_box 4 B := by
  rw [st_mem_nb hj, st_up_bk hj]
theorem flC_nbU (hj : j + 1 ≤ N) {U : Finset (st_Blk L N (j + 1))} {x : norm_Site 4 (L ^ N)} : x ∈ norm_nbU (st_nb 4) U ↔ (st_bk j x : st_Blk L N j) ∈ flC_N U := by
  rw [flC_mem_N]; exact exists_congr fun B => and_congr_right fun _ => flC_nb hj
theorem flC_sites (hj : j + 1 ≤ N) {U : Finset (st_Blk L N (j + 1))} {Z : Finset (st_Blk L N j)} (h : (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) U) : Z ⊆ flC_N U := fun b hb => by
  have e := stF_bk_cor (N := N) (by omega : j ≤ N) b
  rw [← e]; exact (flC_nbU hj).1 (h (by simp [st_sites, e, hb]))
end trunc

/-- The conditions on the constants. -/
structure flC_Q (Nc L : ℕ) (q : st_Prm) (Cp : ℝ) : Prop where
  hP : 3 ≤ q.P
  hNc : 2 * q.P + 15 ≤ 2 * Nc
  k0 : 0 < q.k₀
  k1 : q.k₀ ≤ 1
  κ0 : 0 < q.κ
  l0 : (L : ℝ) ^ (2 * q.P + 9) ≤ q.l₀
  Cp1 : 1 ≤ Cp
  ρ0 : 0 < q.ρ
  ρ1 : q.ρ ≤ 1 / 2

section exact
variable {E : fl_Par} {j : ℕ}
noncomputable def flC_env (E : fl_Par) (j : ℕ) : st_Env := ⟨E.Nc, E.L, E.N, j, E.ne, E.q, E.Cp, 1, 1, 1, 1, 1, 1, E.σ, E.aD, E.a, cov_Tj E.L E.σ (j + 1)⟩
/-- One scale. -/
structure flC_S (E : fl_Par) (j : ℕ) : Prop where
  Q : flC_Q E.Nc E.L E.q E.Cp
  sc : mom_Scale E.q.P E.L E.N j j E.σ E.aD E.a (cov_Tj E.L E.σ (j + 1)) 1
theorem flC_envOk (h : flC_S E j) : (flC_env E j).Ok :=
  ⟨h.Q.hP, h.Q.hNc, h.Q.k0, h.Q.k1, h.Q.κ0, h.sc, h.Q.l0, h.Q.Cp1, le_rfl, h.Q.ρ0, lt_of_le_of_lt h.Q.ρ1 (by norm_num), one_pos, le_rfl, one_pos, le_rfl,
    one_pos, le_rfl, by norm_num [flC_env], by norm_num [flC_env]⟩
theorem flC_S.hj (h : flC_S E j) : j + 1 ≤ E.N := h.sc.hj.le

theorem flC_locV (h : flC_S E j) (γ : ℂ) {V V' : E.Pot} {K K' : E.Act j} {U : Finset (E.Blk (j + 1))} (hV : ∀ x, st_bk j x ∈ flC_N U → V x = V' x)
    (hK : ∀ Z, Conn (st_G E.L E.N j) Z → Z ⊆ flC_N U → K Z = K' Z) {x : E.Site} (hx : st_bk (j + 1) x ∈ U) :
    st_oV (E.w j) (E.Γ j) γ V K x = st_oV (E.w j) (E.Γ j) γ V' K' x := by
  have hs : ∀ y, y ∈ st_nb 4 (st_bk (j + 1) x : E.Blk (j + 1)) → y ∈ norm_nbU (st_nb 4) U := fun y hy => ⟨_, hx, hy⟩
  exact (flA_specs.2.2.1 (flC_env E j) (flC_envOk h) γ V V' K K' (st_bk (j + 1) x) (fun y hy => hV y ((flC_nbU h.hj).1 (hs y hy)))
    (fun Z hZ hZ' => hK Z hZ (flC_sites h.hj fun y hy => hs y (hZ' hy))) x ((st_mem_bl h.hj).2 rfl)).2
theorem flC_locK (h : flC_S E j) (γ : ℂ) {V V' : E.Pot} {K K' : E.Act j} {U : Finset (E.Blk (j + 1))} (hV : ∀ x, st_bk j x ∈ flC_N U → V x = V' x)
    (hK : ∀ Z, Conn (st_G E.L E.N j) Z → Z ⊆ flC_N U → K Z = K' Z) {X : Finset (E.Blk (j + 1))} (hX : Conn (st_G E.L E.N (j + 1)) X) (hXU : X ⊆ U) :
    st_oK (E.w j) (E.Γ j) γ V K X = st_oK (E.w j) (E.Γ j) γ V' K' X := by
  have hs : ∀ y, y ∈ norm_nbU (st_nb 4) X → y ∈ norm_nbU (st_nb 4) U := fun y ⟨b, hb, hy⟩ => ⟨b, hXU hb, hy⟩
  exact flA_specs.2.2.2.1 (flC_env E j) (flC_envOk h) γ V V' K K' X hX (fun y hy => hV y ((flC_nbU h.hj).1 (hs y hy)))
    (fun Z hZ hZ' => hK Z hZ (flC_sites h.hj fun y hy => hs y (hZ' hy)))
end exact
end Rg
