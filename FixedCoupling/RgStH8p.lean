import FixedCoupling.RgStH8o
/-!
# Package 8, file 8p: 8g (the linear part of Map 3)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : st_Env}
noncomputable def stH_dg (C : ℝ) (L : ℕ) : ℝ := min ((2 * (1 + |C|))⁻¹ ^ 50) (((L : ℝ) + 1)⁻¹ ^ 10)
theorem stH_dg_pos (C : ℝ) (L : ℕ) : 0 < stH_dg C L := lt_min (by positivity) (by positivity)
theorem stH_dg_use (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (h : E.g ≤ stH_dg C E.L) : E.g ^ (1 / 50 : ℝ) ≤ (2 * C)⁻¹ ∧ E.g ^ (1 / 2 : ℝ) ≤ (E.L : ℝ)⁻¹ ^ 5 := by
  have g0 := hE.g0.le
  have hL : (0 : ℝ) < E.L := by have := NeZero.pos E.L; exact_mod_cast this
  constructor
  · refine (Real.rpow_le_rpow g0 (h.trans (min_le_left _ _)) (by norm_num)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [abs_of_nonneg (by linarith)]
    gcongr; linarith
  · refine (Real.rpow_le_rpow g0 (h.trans (min_le_right _ _)) (by norm_num)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((10 : ℕ) : ℝ) * (1 / 2) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    gcongr; linarith
open Classical in
/-- The small polymers with closure `X`. -/
noncomputable def stH_S1 (E : st_Env) (X : Finset E.Bp) : Finset (Finset E.Bk) := univ.filter fun Y => Conn E.G Y ∧ Y.card ≤ 16 ∧ Y.image st_up = X
theorem stH_S1_mem {X : Finset E.Bp} {Y : Finset E.Bk} : Y ∈ stH_S1 E X ↔ Conn E.G Y ∧ Y.card ≤ 16 ∧ Y.image st_up = X := by simp [stH_S1]
theorem stH_S_split (V : E.Pot) (F : E.Act) (X : Finset E.Bp) :
    ∑ p ∈ stH_S E X, E.m3 V F X p.1 (p.1 \ p.2) = ∑ Y ∈ stH_S1 E X, E.m3 V F X Y Y + ∑ p ∈ stH_S2 E X, E.m3 V F X p.1 (p.1 \ p.2) := by
  classical
  rw [← sum_filter_add_sum_filter_not (stH_S E X) (fun p => p.2 = ∅ ∧ p.1.card ≤ 16)]
  congr 1
  · refine sum_nbij' (fun p => p.1) (fun Y => (Y, ∅)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨Y, Z⟩ h
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
      obtain ⟨⟨-, h4⟩, h5⟩ := stH_S_mem.1 h1
      have h6 := stH_comps_one h5
      simp only at h2 h3 h4 h6
      rw [h2, sdiff_empty] at h6
      exact mem_filter.2 ⟨mem_univ _, h6, h3, h4⟩
    · intro Y h
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
      refine mem_filter.2 ⟨stH_S_mem.2 ⟨⟨empty_subset _, h3⟩, ?_⟩, rfl, h2⟩
      rw [sdiff_empty, alg_comps_conn h1, card_singleton]
    · rintro ⟨Y, Z⟩ h
      have := (mem_filter.1 h).2.1
      simp only at this; rw [this]
    · intro Y h; rfl
    · rintro ⟨Y, Z⟩ h
      have := (mem_filter.1 h).2.1
      simp only at this; simp only [this, sdiff_empty]
/-- The constant of 8g. -/
noncomputable def stH_K8 (C : ℝ) : ℝ := stH_K0 * (stH_k50 C * C ^ 33 * (C + 1)) + 1
theorem stH_K8_one {C : ℝ} (hC : 1 ≤ C) : 1 ≤ stH_K8 C := by
  have : 0 ≤ stH_K0 * (stH_k50 C * C ^ 33 * (C + 1)) := by unfold stH_K0 stH_k50; positivity
  unfold stH_K8; linarith
theorem st_8g (h1a : Spec1a) (h2e : Spec2e) (h4i : Spec4i) (h5c : Spec5c) (h5f : Spec5f) (h5h : Spec5h) (h6f : Spec6f) (h7b : Spec7b) (h7c : Spec7c) (h8e : Spec8e) (h8f : Spec8f)
    (h8l : Spec8l) : Spec8g := by
  have a := stH_lvl0_g stH_dg stH_dg_pos (st_lvl0_and h4i (st_lvl0_and (h5f 4 (by norm_num)) (st_lvl0_and (h5c 1 0 le_rfl le_rfl) (st_lvl0_and stH_noise (st_lvl0_and h8e
    (st_lvl0_and h8f (st_lvl0_and (st_lvl3_free (stH_big h7b h7c h8l)) (st_lvl0_and stH_hs_lvl (st_lvl3_free stH_hl_lvl)))))))))
  refine st_lvl0_mono stH_K8 (fun C hC => stH_K8_one hC) ?_ a
  rintro E hE C hC ⟨⟨⟨C₁, c1, c1', f4i⟩, D₁, d1, d1', ⟨C₂, c2, c2', f5f⟩, D₂, d2, d2', ⟨_, _, _, f5c⟩, D₃, d3, d3', ⟨C₃, c3, c3', fN⟩, D₄, d4, d4', ⟨C₄, c4, c4', f8e⟩, D₅, d5, d5',
    ⟨_, _, _, f8f⟩, D₆, d6, d6', ⟨_, _, _, fB⟩, D₇, d7, d7', ⟨_, _, _, hs⟩, _, _, _, hh⟩, hg⟩ hj γ V hV hD k hk hn X hX
  clear a
  obtain ⟨g1, g2⟩ := stH_dg_use hE hC hg
  obtain ⟨⟨hA, hT⟩, hB⟩ := fB hj γ V hV hD k hk hn
  obtain ⟨b1, b2, b3⟩ := hB X hX
  have k2 : C₂ ≤ C := c2'.trans d1'
  have k3 : C₃ ≤ C := c3'.trans (d3'.trans (d2'.trans d1'))
  have k4 : C₄ ≤ C := c4'.trans (d4'.trans (d3'.trans (d2'.trans d1')))
  have C0 : 0 < C := by linarith
  have C20 : 0 < C₂ := by linarith
  have l0 := fun s => stG_lam_nonneg hE s zero_le_one
  have one : ∀ s, ∀ Y ∈ stH_S1 E X, ContDiff ℝ ∞ (E.m3 V (E.Lin V k) X Y Y) ∧ E.Bdp s (stH_k50 C * C ^ 33 * ((C + 1) * E.lam s 1 * (E.L : ℝ)⁻¹ ^ 5)) (1 / 2) X (E.m3 V (E.Lin V k) X Y Y) := by
    intro s Y hY
    obtain ⟨y1, y2, y3⟩ := stH_S1_mem.1 hY
    obtain ⟨c, c0, hc⟩ := hT Y ⟨y1, y2⟩
    have FY := stH_FY_Lin hE h1a h2e h5h (V := V) (k := k) (Y := Y) ⟨y1, y2⟩ hA (C := C) C0.le g2
      (fun s φ => (f8e hj V hV.a k hk hn Y ⟨y1, y2⟩ s φ).trans (ENNReal.ofReal_le_ofReal (by
        have := l0 s; have := (stG_R_pos E s 2 Y φ).le; have : 0 ≤ E.php s (st_sq Y) φ := apply_nonneg _ _
        gcongr))) (f8f hj V hD hV.a k hk hn) c0 hc
    obtain ⟨i1, i2⟩ := stH_intY hE hs hh f5c ((fN Y y2).trans (ENNReal.ofReal_le_ofReal k3)) FY
    refine stH_one hE h6f hC g1 y1 y2 y3 (fun B S hS => ?_) (fun φ => ?_) FY.2.1 i1 i2 s
    · obtain ⟨p1, p2, -⟩ := f4i γ V hV B S hS
      exact ⟨fun φ => (p1 φ).trans (ENNReal.ofReal_le_ofReal (by gcongr)), p2.trans (ENNReal.ofReal_le_ofReal c1')⟩
    · refine le_trans ?_ ((f5f X Y (fun b hb => stG_mem_pre.2 (y3 ▸ mem_image_of_mem _ hb)) φ).trans ?_)
      · have := (stG_R_pos E true 4 Y φ).le
        have : 0 ≤ ∑ B ∈ X, E.PB B φ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        gcongr
      · have := (stG_Rp_pos E true (1 / 2) X φ).le
        gcongr
  rw [b1]
  refine ⟨stG_sum_smooth _ b2, fun s => ?_⟩
  have l0 := l0 s
  have A0 := (stG_A_pos hE.ρ0 (1 + 1 / 1250) X).le
  have K0 : 0 ≤ stH_K0 := by unfold stH_K0; positivity
  have K5 : 0 ≤ stH_k50 C := by unfold stH_k50; positivity
  have m0 : 0 ≤ stH_k50 C * C ^ 33 * ((C + 1) * E.lam s 1) := by positivity
  have u1 := stH_sum_small hE (a := 1 + 1 / 1250) (m := stH_k50 C * C ^ 33 * ((C + 1) * E.lam s 1)) hX (stH_S1 E X) (fun Y hY => stH_S1_mem.1 hY) m0 (f := fun Y => E.m3 V (E.Lin V k) X Y Y)
    (fun Y hY => (one s Y hY).1) (s := s) (fun Y hY => stG_Bdp_mono (le_of_eq (by ring)) (one s Y hY).2)
  rw [stH_S_split]
  refine stG_Bdp_mono (le_of_eq ?_) (stG_Bdp_add (stG_sum_smooth _ fun Y hY => (one s Y hY).1) (stG_sum_smooth _ fun p hp => b2 p (mem_filter.1 hp).1) (by positivity) (by positivity) u1 (b3 s))
  unfold stH_K8; ring
end Rg
