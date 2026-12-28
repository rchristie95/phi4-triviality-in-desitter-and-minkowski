import FixedCoupling.RgStC1
/-!
# Package 3, part 2: the charts of small polymers and of sites; Spec 3a
* `stC_ch_mk`: a chart from distances. `stC_geo`: the chart of a small polymer (`stC_Ge`). `stC_geo_pt`: the chart of a site.
* `st_3a`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

/-- A chart from distances. -/
theorem stC_ch_mk {M : ℕ} {Y X : Finset (sY_Site 4)} (near : ∀ x ∈ X, sY_Near Y x) {ρ : ℝ}
    (hd : ∀ y ∈ Y, ∀ x ∈ X, ∀ i, |(y i : ℝ) - x i| ≤ ρ) (hρ : 2 * ρ < M) {x : sY_Site 4} (hx : x ∈ X) : stC_Ch M Y X (con_pi x) where
  near := near
  ne := ⟨x, hx⟩
  inj := con_inj (fun i => (x i : ℝ)) (fun y hy i => hd y hy x hx i) hρ
  ctr := by
    refine ⟨fun i => x i, fun y hy i => ?_⟩
    have h1 := abs_le.1 (hd y hy x hx i)
    have h2 : ((con_pi y : norm_Site 4 M) i - (con_pi x : norm_Site 4 M) i).valMinAbs = y i - x i := by
      have hM : (0 : ℝ) < M := by have := (abs_nonneg _).trans (hd y hy x hx i); linarith
      have : NeZero M := ⟨by rintro rfl; simp at hM⟩
      rw [ZMod.valMinAbs_spec]
      refine ⟨by simp [con_pi], ?_, ?_⟩
      · have : (-(M : ℝ)) < ((y i - x i : ℤ) : ℝ) * 2 := by push_cast; linarith
        exact_mod_cast this
      · have : ((y i - x i : ℤ) : ℝ) * 2 ≤ M := by push_cast; linarith
        exact_mod_cast this
    simp only [st_ctr, h2]; push_cast; rfl

/-- The data of the chart of a small polymer. -/
structure stC_Ge {M : ℕ} (r : ℕ) (Y X : Finset (sY_Site 4)) (W V : Set (norm_Site 4 M)) : Prop where
  hY : con_pi '' (Y : Set (sY_Site 4)) = W
  hX : con_pi '' (X : Set (sY_Site 4)) = V
  near : ∀ x ∈ X, sY_Near Y x
  ne : X.Nonempty
  bar : ∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ 46 * r
  dist : ∀ y ∈ Y, ∀ x ∈ X, ∀ i, |(y i : ℝ) - x i| ≤ 46 * r

theorem stC_geo0 {M n r : ℕ} [NeZero M] [NeZero n] (e : M = n * r) (hr : 0 < r)
    {X : Finset (Fin 4 → ZMod n)} (hX : Small (clos_torus n) X) :
    ∃ Y X1, stC_Ge r Y X1 {t : norm_Site 4 M | sd_blk n r t ∈ con_sq X} {t | sd_blk n r t ∈ X} := by
  subst e
  obtain ⟨⟨b0, hb⟩⟩ := hX.1.nonempty
  obtain ⟨g1, g2, g3, g4, g5⟩ := con_small_geo hr hX hb
  refine ⟨con_covT r b0 30 (con_sq X), con_covT r b0 15 X, con_covT_image hr g2, con_covT_image hr g1, g3, g4, g5, fun y hy x hx i => ?_⟩
  obtain ⟨y1, y2⟩ := con_covT_bd hy i
  obtain ⟨x1, x2⟩ := con_covT_bd hx i
  push_cast at y1 y2 x1 x2
  rw [abs_le]; constructor <;> linarith

section
variable {L N j : ℕ} [NeZero L]
theorem stC_pow (hj : j ≤ N) : L ^ N = L ^ (N - j) * L ^ j := (pow_sub_mul_pow L hj).symm
theorem stC_sq_eq (hj : j ≤ N) (X : Finset (st_Blk L N j)) : st_sq X = {t | sd_blk (L ^ (N - j)) (L ^ j) t ∈ con_sq X} := by
  ext t
  simp only [st_sq, norm_nbU, con_sq, Set.mem_ofPred_eq, mem_biUnion, st_mem_nb hj]; rfl

/-- **The chart of a small polymer.** -/
theorem stC_geo (hj : j ≤ N) {X : Finset (st_Blk L N j)} (hX : Small (st_G L N j) X) :
    ∃ Y X1, stC_Ge (L ^ j) Y X1 (st_sq X) (st_sites X : Set (norm_Site 4 (L ^ N))) := by
  obtain ⟨Y, X1, h⟩ := stC_geo0 (stC_pow hj) (pow_pos (NeZero.pos L) j) hX
  refine ⟨Y, X1, ?_⟩
  rw [stC_sq_eq hj]
  have : (st_sites X : Set (norm_Site 4 (L ^ N))) = {t | sd_blk (L ^ (N - j)) (L ^ j) t ∈ X} := by
    ext t; simp only [st_sites, coe_filter, mem_univ, true_and]; rfl
  rw [this]; exact h

variable {Y X1 : Finset (sY_Site 4)} {X : Finset (st_Blk L N j)}
theorem stC_Ge.im {r} {W} (h : stC_Ge r Y X1 W (st_sites X : Set (norm_Site 4 (L ^ N)))) : stC_im _ X1 = st_sites X := by
  classical
  apply Finset.coe_injective; rw [← h.hX]; simp [stC_im]
theorem stC_big (hj : j ≤ N) (hn : 194 ≤ L ^ (N - j)) : (4 * 46 + 10 : ℝ) * (L ^ j : ℕ) ≤ (L ^ N : ℕ) := by
  have h1 : (0 : ℝ) ≤ (L ^ j : ℕ) := Nat.cast_nonneg _
  have h2 : (194 : ℝ) ≤ (L ^ (N - j) : ℕ) := by exact_mod_cast hn
  rw [stC_pow hj, Nat.cast_mul]; nlinarith
theorem stC_Ge.ch (hj : j ≤ N) (hn : 194 ≤ L ^ (N - j)) {W} (h : stC_Ge (L ^ j) Y X1 W (st_sites X : Set (norm_Site 4 (L ^ N))))
    {z} (hz : z ∈ st_sites X) : stC_Ch (L ^ N) Y X1 z := by
  have h1 : z ∈ con_pi '' (X1 : Set (sY_Site 4)) := by rw [h.hX]; exact hz
  obtain ⟨x, hx, rfl⟩ := h1
  have h1 : (0 : ℝ) < (L ^ j : ℕ) := by exact_mod_cast pow_pos (NeZero.pos L) j
  exact stC_ch_mk h.near h.dist (by have := stC_big hj hn; linarith) hx
theorem stC_sites_ne {r} {W} (h : stC_Ge r Y X1 W (st_sites X : Set (norm_Site 4 (L ^ N)))) : (st_sites X).Nonempty := by
  obtain ⟨x, hx⟩ := h.ne
  exact ⟨con_pi x, by rw [← mem_coe, ← h.hX]; exact ⟨x, hx, rfl⟩⟩
theorem stC_base_mem (h : (st_sites X).Nonempty) : st_base X ∈ st_sites X := by
  unfold st_base; rw [dite_eq_left h]; exact h.choose_spec

/-- `Loc` does not depend on the chart. -/
theorem stC_loc_chart (hj : j ≤ N) (hn : 194 ≤ L ^ (N - j)) (hX : Small (st_G L N j) X) {z z' : norm_Site 4 (L ^ N)}
    (hz : z ∈ st_sites X) (hz' : z' ∈ st_sites X) {F : st_Fn L N} (hF : st_Germ F (st_sq X)) :
    st_loc z (st_sites X) F = st_loc z' (st_sites X) F := by
  obtain ⟨F', hF', e⟩ := st_Germ_ext hF
  obtain ⟨Y, X1, h⟩ := stC_geo hj hX
  rw [← stC_loc_germ e, ← stC_loc_germ e, ← h.im]
  rw [← h.hY] at hF'
  funext S
  rw [stC_loc_cplx (h.ch hj hn hz) hF', stC_loc_cplx (h.ch hj hn hz') hF']
end

theorem stC_ok {E : st_Env} (hE : E.Ok) : E.j ≤ E.N ∧ 194 ≤ E.L ^ (E.N - E.j) ∧ 81 ≤ E.L := by
  have h1 := hE.sc.hj; have h2 := hE.sc.hL
  refine ⟨by omega, ?_, h2⟩
  calc 194 ≤ 81 ^ 2 := by norm_num
    _ ≤ E.L ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem st_3a : Spec3a := by
  intro E hE X hX z hz
  obtain ⟨hj, hn, -⟩ := stC_ok hE
  obtain ⟨Y, X1, h⟩ := stC_geo hj hX
  refine ⟨fun F hF => stC_loc_chart hj hn hX hz (stC_base_mem ⟨z, hz⟩) hF, fun a F G hF hG => stC_loc_lin a hF hG _ _, fun c => ?_⟩
  have := stC_loc_proj (h.ch hj hn hz) c
  rwa [h.im] at this

/-! ### Sites -/
theorem stC_geo_pt0 {M n r : ℕ} [NeZero M] [NeZero n] (e : M = n * r) (hr : 0 < r) (x : norm_Site 4 M) :
    ∃ (Y : Finset (sY_Site 4)) (x1 : sY_Site 4), con_pi x1 = x ∧ con_pi '' (Y : Set (sY_Site 4)) = {t : norm_Site 4 M | sd_blk n r t ∈ bnd_box 15 (sd_blk n r x)} ∧
      sY_Near Y x1 ∧ ∀ y ∈ Y, ∀ i, |(y i : ℝ) - x1 i| ≤ 16 * r := by
  subst e
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  set b0 : Fin 4 → ZMod n := sd_blk n r x with hb0
  have h0 : ({b0} : Finset (Fin 4 → ZMod n)) ⊆ bnd_box 0 b0 := by
    intro b hb; rw [mem_singleton.1 hb]; exact bnd_mem_box.2 ⟨0, by simp, by simp⟩
  have h1 : x ∈ con_pi '' (con_covT r b0 0 {b0} : Set (sY_Site 4)) := by
    rw [con_covT_image hr h0]; exact mem_singleton_self b0
  obtain ⟨x1, hx1, e1⟩ := h1
  refine ⟨con_covT r b0 15 (bnd_box 15 b0), x1, e1, con_covT_image hr subset_rfl, fun a ha => ?_, fun y hy i => ?_⟩
  · obtain ⟨h1, h2⟩ := (con_mem_covT hr b0 0 _ x1).1 hx1
    have hadd : ∀ k : ℤ, (k + r) / (r : ℤ) = k / (r : ℤ) + 1 := fun k => by
      simpa using Int.add_mul_ediv_left k 1 hr'.ne'
    have h3 : ∀ i, |a i / (r : ℤ) - x1 i / (r : ℤ)| ≤ 1 := fun i => by
      have h := abs_le.1 (ha i)
      have a1 : a i / (r : ℤ) ≤ x1 i / (r : ℤ) + 1 := by
        rw [← hadd]; exact Int.ediv_le_ediv hr' (by linarith)
      have a2 : x1 i / (r : ℤ) ≤ a i / (r : ℤ) + 1 := by
        rw [← hadd]; exact Int.ediv_le_ediv hr' (by linarith)
      rw [abs_le]; constructor <;> linarith
    have h4 : ∀ i, |a i / (r : ℤ) - (b0 i).val| ≤ 1 := fun i => by
      have a1 := h1 i; have a2 := h3 i
      have a1 : x1 i / (r : ℤ) - (b0 i).val = 0 := by simpa using a1
      rwa [show a i / (r : ℤ) - (b0 i).val = a i / (r : ℤ) - x1 i / (r : ℤ) by linarith]
    have h5 : (fun i => ((a i / (r : ℤ) : ℤ) : ZMod n)) ∈ bnd_box 15 b0 := by
      rw [bnd_mem_box]
      refine ⟨fun i => a i / (r : ℤ) - (b0 i).val, fun i => ?_, fun i => ?_⟩
      · have := h4 i; push_cast; linarith
      · push_cast; rw [ZMod.natCast_zmod_val]; ring
    refine (con_mem_covT hr b0 15 _ a).2 ⟨fun i => ?_, h5⟩
    have := h4 i; push_cast; linarith
  · obtain ⟨y1, y2⟩ := con_covT_bd hy i
    obtain ⟨x1, x2⟩ := con_covT_bd hx1 i
    push_cast at y1 y2 x1 x2
    rw [abs_le]; constructor <;> linarith

/-- **The chart of a site**, at any scale `i ≤ N` with at least `33` blocks. -/
theorem stC_geo_pt {L N i : ℕ} [NeZero L] (hi : i ≤ N) (x : norm_Site 4 (L ^ N)) :
    ∃ (Y : Finset (sY_Site 4)) (x1 : sY_Site 4), con_pi x1 = x ∧ con_pi '' (Y : Set (sY_Site 4)) = st_nb 15 (st_bk i x : st_Blk L N i) ∧
      sY_Near Y x1 ∧ ∀ y ∈ Y, ∀ k, |(y k : ℝ) - x1 k| ≤ 16 * (L ^ i : ℕ) := by
  obtain ⟨Y, x1, h1, h2, h3⟩ := stC_geo_pt0 (stC_pow hi) (pow_pos (NeZero.pos L) i) x
  refine ⟨Y, x1, h1, ?_, h3⟩
  rw [h2]; ext t; rw [st_mem_nb hi]; rfl
theorem stC_im_pt {M : ℕ} (x : sY_Site 4) : stC_im M {x} = {con_pi x} := by classical simp [stC_im]
theorem stC_ch_pt {M r : ℕ} {Y : Finset (sY_Site 4)} {x1 : sY_Site 4} (h : sY_Near Y x1) (hd : ∀ y ∈ Y, ∀ k, |(y k : ℝ) - x1 k| ≤ 16 * r)
    (hM : (33 : ℝ) * r ≤ M) (hr : 0 < r) : stC_Ch M Y {x1} (con_pi x1) := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  refine stC_ch_mk (ρ := 16 * r) (fun x hx => by rwa [mem_singleton.1 hx]) (fun y hy x hx i => by rw [mem_singleton.1 hx]; exact hd y hy i) (by linarith) (mem_singleton_self _)
end Rg
