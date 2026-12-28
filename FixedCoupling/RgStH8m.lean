import FixedCoupling.RgStH8l
import FixedCoupling.RgClos3
/-!
# Package 8, file 8m: the number of small polymers with a given closure; the sum over them; the bound of `Lin V k` at a small polymer
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : st_Env}
theorem stH_count1 {L N j : ℕ} [NeZero L] (b : st_Blk L N j) (F : Finset (Finset (st_Blk L N j))) (n : ℕ) (hF : ∀ Y ∈ F, Conn (st_G L N j) Y ∧ b ∈ Y ∧ Y.card = n) :
    F.card ≤ 6400 ^ n := by
  obtain ⟨h1, h2⟩ := clos_count_torus (L ^ (N - j)) b n
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun Y hY => hF Y hY) h1).trans h2
open Classical in
theorem stH_count2 {L N j : ℕ} [NeZero L] (P : Finset (st_Blk L N j)) (T : Finset (Finset (st_Blk L N j))) (hT : ∀ Y ∈ T, Conn (st_G L N j) Y ∧ Y.card ≤ 16 ∧ ∃ b ∈ P, b ∈ Y) :
    T.card ≤ P.card * (17 * 6400 ^ 16) := by
  have h : T ⊆ P.biUnion fun b => (range 17).biUnion fun n => T.filter fun Y => b ∈ Y ∧ Y.card = n := fun Y hY => by
    obtain ⟨-, h2, b, hb, hbY⟩ := hT Y hY
    simp only [mem_biUnion, mem_filter, mem_range]
    exact ⟨b, hb, Y.card, by omega, hY, hbY, rfl⟩
  refine (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ fun b _ => ?_)
  refine (card_biUnion_le_card_mul _ _ (6400 ^ 16) fun n hn => ?_).trans (by rw [card_range])
  refine (stH_count1 b _ n fun Y hY => ?_).trans (Nat.pow_le_pow_right (by norm_num) (by have := mem_range.1 hn; omega))
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hY
  exact ⟨(hT Y h1).1, h2, h3⟩
/-- The constant of the sum over small polymers. -/
noncomputable def stH_K0 : ℝ := 16 * (17 * 6400 ^ 16)
theorem stH_sum_small (hE : E.Ok) {X : Finset E.Bp} (hX : Conn E.Gp X) (T : Finset (Finset E.Bk)) (hT : ∀ Y ∈ T, Conn E.G Y ∧ Y.card ≤ 16 ∧ Y.image st_up = X) {f : Finset E.Bk → E.Fn} {m a : ℝ}
    (hm : 0 ≤ m) (hf : ∀ Y ∈ T, ContDiff ℝ ∞ (f Y)) {s : Bool} (hb : ∀ Y ∈ T, E.Bdp s (m * (E.L : ℝ)⁻¹ ^ 5) (1 / 2) X (f Y)) :
    E.Bdp s (stH_K0 * m * (E.L : ℝ)⁻¹ * st_A E.q a X) (1 / 2) X (∑ Y ∈ T, f Y) := by
  have hL : (0 : ℝ) < E.L := by have := NeZero.pos E.L; exact_mod_cast this
  refine stG_Bdp_mono ?_ (stG_Bdp_sum T hf (fun _ _ => by positivity) hb)
  rw [sum_const, nsmul_eq_mul]
  rcases T.eq_empty_or_nonempty with rfl | ⟨Y₀, h0⟩
  · have := stG_A_pos hE.ρ0 a X
    simp only [card_empty, Nat.cast_zero, zero_mul]; unfold stH_K0; positivity
  · obtain ⟨-, h2, h3⟩ := hT Y₀ h0
    have hc : X.card ≤ 16 := h3 ▸ card_image_le.trans h2
    rw [stG_A_small a hX hc, mul_one]
    have c1 : T.card ≤ (E.L ^ 4 * 16) * (17 * 6400 ^ 16) := by
      refine (stH_count2 (st_pre X) T fun Y hY => ?_).trans (Nat.mul_le_mul_right _ ((stG_card_pre hE X).trans (Nat.mul_le_mul_left _ hc)))
      obtain ⟨h4, h5, h6⟩ := hT Y hY
      obtain ⟨b, hb⟩ := alg_Conn.nonempty h4
      exact ⟨h4, h5, b, stG_mem_pre.2 (h6 ▸ mem_image_of_mem _ hb), hb⟩
    have c2 : (T.card : ℝ) ≤ ((E.L : ℝ) ^ 4 * 16) * (17 * 6400 ^ 16) := by exact_mod_cast c1
    calc (T.card : ℝ) * (m * (E.L : ℝ)⁻¹ ^ 5) ≤ (((E.L : ℝ) ^ 4 * 16) * (17 * 6400 ^ 16)) * (m * (E.L : ℝ)⁻¹ ^ 5) := by gcongr
      _ = _ := by unfold stH_K0; field_simp
/-- 8e, 8f, 8l at one small polymer. -/
theorem stH_FY_Lin (hE : E.Ok) (h1a : Spec1a) (h2e : Spec2e) (h5h : Spec5h) {V : E.Pot} {k : E.Act} {Y : Finset E.Bk} (hY : Small E.G Y) (hA : st_Adm (E.Lin V k)) {C : ℝ} (C0 : 0 ≤ C)
    (hg : E.g ^ (1 / 2 : ℝ) ≤ (E.L : ℝ)⁻¹ ^ 5)
    (h8e : ∀ (s : Bool) (φ : E.Fld), E.Tp s (E.Lin1 V k Y) φ ≤ ENNReal.ofReal (C * (E.L : ℝ)⁻¹ ^ 5 * E.lam s 1 * (1 + E.php s (st_sq Y) φ) ^ 50 * E.R s 2 Y φ))
    (h8f : ∀ (b : E.Bk) (s : Bool), E.Ba s (E.lam s 1 * E.g ^ (1 / 2 : ℝ)) 1 {b} (E.Lin2 V k {b}))
    {c : ℝ} (c0 : 0 ≤ c) (h8l : ∀ φ, E.T' true (E.Lin V k Y) φ ≤ ENNReal.ofReal (c * E.R true 1 Y φ)) :
    stH_FY E (fun s => (C + 1) * E.lam s 1 * (E.L : ℝ)⁻¹ ^ 5) Y (E.Lin V k Y) := by
  have l0 := fun s => stG_lam_nonneg hE s zero_le_one
  refine ⟨hA.smooth Y hY.1, fun s => by have := l0 s; positivity, fun s φ => ?_, c, c0, h8l⟩
  have n0 : 0 ≤ E.php s (st_sq Y) φ := apply_nonneg _ _
  have R0 := (stG_R_pos E s 2 Y φ).le
  have l0 := l0 s
  set Z := (1 + E.php s (st_sq Y) φ) ^ 50 * E.R s 2 Y φ with hZ
  have Z0 : 0 ≤ Z := by positivity
  have b1 : E.Tp s (E.Lin1 V k Y) φ ≤ ENNReal.ofReal (C * E.lam s 1 * (E.L : ℝ)⁻¹ ^ 5 * Z) := (h8e s φ).trans_eq (by rw [hZ]; congr 1; ring)
  by_cases hc : Y.card = 1
  · obtain ⟨b, rfl⟩ := card_eq_one.1 hc
    have s2 : ContDiff ℝ ∞ (E.Lin2 V k {b}) := by
      rw [stH_Lin2_b]; exact (stH_exp_reg h1a hE V b).smooth.mul ((stH_Wsum_reg h2e hE _ _ b).smooth.add (stH_Wsum_reg h2e hE _ _ b).smooth)
    have e : E.Lin1 V k {b} = E.Lin V k {b} - E.Lin2 V k {b} := by simp [st_Env.Lin]
    have s1 : ContDiff ℝ ∞ (E.Lin1 V k {b}) := by rw [e]; exact (hA.smooth _ hY.1).sub s2
    have b2 : E.Tp s (E.Lin2 V k {b}) φ ≤ ENNReal.ofReal (E.lam s 1 * (E.L : ℝ)⁻¹ ^ 5 * Z) := by
      refine ((h5h E hE).2.2.2.2.1 s _ φ).trans ((h8f b s φ).trans (ENNReal.ofReal_le_ofReal ?_))
      have r := (h5h E hE).2.2.1 s 1 2 {b} φ one_pos (by norm_num)
      have r0 := (stG_R_pos E s 1 {b} φ).le
      have z1 : E.R s 1 {b} φ ≤ Z := r.trans (le_mul_of_one_le_left R0 (one_le_pow₀ (by linarith)))
      gcongr
    refine (norm_T_add_le _ s1 s2 φ).trans ((add_le_add b1 b2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · have e : E.Lin V k Y = E.Lin1 V k Y := by funext φ; simp [st_Env.Lin, st_Env.Lin2, hc]
    rw [e]
    refine b1.trans (ENNReal.ofReal_le_ofReal ?_)
    change C * E.lam s 1 * (E.L : ℝ)⁻¹ ^ 5 * Z ≤ (C + 1) * E.lam s 1 * (E.L : ℝ)⁻¹ ^ 5 * Z
    gcongr; linarith
end Rg
