import FixedCoupling.RgStB2b
/-!
# Package 2, part 3a: geometry of balls of sites, second moments of the noise on one or two blocks, `ra ≤ 1`
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-! ### Balls of sites -/
section geo
variable {L N : ℕ} [NeZero L]
/-- The sites at sup distance at most `r` from `x`. -/
def stB_ball {M : ℕ} (r : ℝ) (x : norm_Site 4 M) : Set (norm_Site 4 M) := {y | ∀ i, |st_ctr x y i| ≤ r}
theorem stB_ball_iff {M : ℕ} {r : ℝ} {x y : norm_Site 4 M} : y ∈ stB_ball r x ↔ ∀ i, |((y i - x i).valMinAbs : ℝ)| ≤ r := Iff.rfl
theorem stB_ball_tri {M : ℕ} {r r' : ℝ} {x y z : norm_Site 4 M} (h : y ∈ stB_ball r x) (h' : z ∈ stB_ball r' y) : z ∈ stB_ball (r + r') x := fun i => by
  have a := h i; have b := h' i
  simp only [st_ctr] at a b ⊢
  have c := ZMod.natAbs_valMinAbs_add_le (z i - y i) (y i - x i)
  rw [sub_add_sub_cancel] at c
  have d : ∀ t : ZMod M, |(t.valMinAbs : ℝ)| = (t.valMinAbs.natAbs : ℝ) := fun t => by rw [Nat.cast_natAbs]; push_cast; rfl
  have e : |((z i - x i).valMinAbs : ℝ)| ≤ |((z i - y i).valMinAbs : ℝ)| + |((y i - x i).valMinAbs : ℝ)| := by
    have c2 := c.trans (Int.natAbs_add_le _ _)
    simp only [d]; exact_mod_cast c2
  linarith
theorem stB_ball_symm {M : ℕ} {r : ℝ} {x y : norm_Site 4 M} (h : y ∈ stB_ball r x) : x ∈ stB_ball r y := fun i => by
  have a := h i
  simp only [st_ctr] at a ⊢
  have d : ∀ t : ZMod M, |(t.valMinAbs : ℝ)| = (t.valMinAbs.natAbs : ℝ) := fun t => by rw [Nat.cast_natAbs]; push_cast; rfl
  rw [d, ← neg_sub, ZMod.natAbs_valMinAbs_neg, ← d]; exact a
theorem stB_ball_mono {M : ℕ} {r r' : ℝ} (h : r ≤ r') (x : norm_Site 4 M) : stB_ball r x ⊆ stB_ball r' x := fun _ hy i => (hy i).trans h

theorem stB_ball_nb {i : ℕ} (hi : i ≤ N) (k : ℕ) {r : ℝ} (hr : r ≤ k * (L : ℝ) ^ i) (x : norm_Site 4 (L ^ N)) :
    stB_ball r x ⊆ st_nb k (st_bk i x : st_Blk L N i) := fun y hy => by
  have hR : 0 < L ^ i := pow_pos (NeZero.pos L) i
  refine ⟨fun m => ((x m).val : ℤ) + (y m - x m).valMinAbs, fun m => ?_, ?_⟩
  · have a := (hy m).trans hr
    simp only [st_ctr] at a
    have b : |(y m - x m).valMinAbs| ≤ ((k * L ^ i : ℕ) : ℤ) := by exact_mod_cast a
    rw [abs_le] at b
    have c := st_bk_val hi x m
    have d := Nat.div_add_mod (x m).val (L ^ i)
    have e := Nat.mod_lt (x m).val hR
    simp only [sob_sh, st_co, c]
    set q := (x m).val / L ^ i
    set t := (x m).val % L ^ i
    rw [← d]
    push_cast at b ⊢
    have e' : (t : ℤ) < (L : ℤ) ^ i := by exact_mod_cast e
    have t0 : (0 : ℤ) ≤ t := by positivity
    constructor <;> nlinarith
  · funext m
    simp only [sob_pi]
    push_cast
    rw [ZMod.natCast_val]; simp

theorem stB_ball_card {M : ℕ} [NeZero M] (r : ℕ) (x : norm_Site 4 M) (s : Finset (norm_Site 4 M)) (hs : ∀ y ∈ s, y ∈ stB_ball r x) :
    s.card ≤ (2 * r + 1) ^ 4 := by
  classical
  have h := card_le_card_of_injOn (s := s) (t := Fintype.piFinset fun _ : Fin 4 => Icc (-(r : ℤ)) r) (fun y i => (y i - x i).valMinAbs) (fun y hy => by
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have := hs y hy i
    simp only [st_ctr] at this
    have h2 : |(y i - x i).valMinAbs| ≤ (r : ℤ) := by exact_mod_cast this
    exact abs_le.1 h2) (fun y _ z _ h => by
    funext i
    have h2 := congrArg (fun t : ℤ => (t : ZMod M)) (congrFun h i)
    simp only [ZMod.coe_valMinAbs] at h2
    exact sub_left_inj.1 h2)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1; omega
end geo

/-! ### Levels -/
/-- A statement of level 0 from thresholds that depend on `P`, `Nc` only. -/
theorem stB_lvl0_mk {Φ : st_Env → ℝ → Prop} (h : ∀ P Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∃ C : ℝ, 1 ≤ C ∧ ∃ Ls : ℕ, ∀ E : st_Env, E.Ok → E.q.P = P → E.Nc = Nc →
    Ls ≤ E.L → Φ E C) : st_lvl0 Φ := fun P Nc k₀ => by
  by_cases hN : 2 * P + 15 ≤ 2 * Nc
  · obtain ⟨C, hC, Ls, h⟩ := h P Nc hN
    refine ⟨1, one_pos, fun κ _ => ⟨C, hC, Ls, fun L hL l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos, fun E hE => ?_⟩⟩⟩⟩⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := hE
    exact h E a1 (by rw [a2]) a3 (by rw [a4]; exact hL)
  · refine ⟨1, one_pos, fun κ _ => ⟨1, le_rfl, 0, fun L hL l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos, fun E hE => ?_⟩⟩⟩⟩⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := hE
    refine absurd ?_ hN
    have := a1.hNc; rw [a2, a3] at this; exact this
theorem stB_lvl0_imp {Φ Ψ : st_Env → ℝ → Prop} (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E C) (h : st_lvl0 Φ) : st_lvl0 Ψ :=
  st_lvl0_mono id (fun _ h => h) H h
theorem stB_lvl0_ok : st_lvl0 fun E _ => E.Ok := stB_lvl0_mk fun _ _ _ => ⟨1, le_rfl, 0, fun _ h _ _ _ => h⟩

theorem stB_ra_pos {E : st_Env} (hE : E.Ok) (s : Bool) : 0 < E.ra s := by
  have := stB_H_pos hE false; have := stB_H_pos hE s; unfold st_Env.ra; positivity
theorem stB_ra_false {E : st_Env} (hE : E.Ok) : E.ra false = 1 := by
  have := (stB_H_pos hE false).ne'; unfold st_Env.ra; rw [div_self this]; norm_num
theorem stB_ra_true {E : st_Env} (hE : E.Ok) : E.ra true = (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) := by
  have h0 := hE.g0; have := hE.k0; have := stB_Lpos hE
  show (((mom_l E.q.l₀ E.L E.j : ℝ≥0) : ℝ) / (st_h E.q.k₀ E.L E.j E.g : ℝ≥0)) ^ 2 = _
  rw [stB_l hE, stB_h hE _ h0]
  have e : E.g ^ (1 / 2 : ℝ) = (E.g ^ (-1 / 4 : ℝ))⁻¹ ^ 2 := by
    rw [← Real.rpow_neg h0.le, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  rw [e]
  have : E.g ^ (-1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
  field_simp
/-- `ℓ ≤ h`. -/
theorem stB_ra : st_lvl0 fun E _ => E.Ok ∧ ∀ s, E.ra s ≤ 1 := by
  refine st_lvl3_free ?_
  let δ : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ q _ _ _ _ _ _ => if 0 < q.k₀ ∧ 0 < (q.l₀ : ℝ) then (q.k₀ / q.l₀) ^ 4 else 1
  have hδ : ∀ C q L Cp c e r B, 0 < δ C q L Cp c e r B := fun C q L Cp c e r B => by
    simp only [δ]; split_ifs with h
    · obtain ⟨a, b⟩ := h; positivity
    · exact one_pos
  refine st_lvl23 (st_lvl12 (st_lvl1_imp ?_ (st_lvl1_g δ hδ st_lvl1_ok)))
  rintro E hE C - ⟨-, h⟩
  refine ⟨hE, fun s => ?_⟩
  cases s
  · exact (stB_ra_false hE).le
  have k := hE.k0; have l := lt_of_lt_of_le one_pos (stB_l0 hE)
  simp only [δ, k, l, and_self, ite_true] at h
  rw [stB_ra_true hE]
  have a : E.g ^ (1 / 2 : ℝ) ≤ (E.q.k₀ / E.q.l₀) ^ 2 := by
    refine (Real.rpow_le_rpow hE.g0.le h (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * (E.q.k₀ / E.q.l₀) ^ 2 := by gcongr
    _ = 1 := by field_simp

/-! ### Second moments -/
/-- The seminorm `‖·‖_{h,Φ(Y)}` of scale `j`. -/
noncomputable def stB_p (E : st_Env) (s : Bool) (Y : Set E.Site) : Seminorm ℝ E.Fld := norm_PhiY (E.H s) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P Y
theorem stB_T_p (E : st_Env) (s : Bool) {Y : Set E.Site} {F : E.Fn} (hF : ContDiff ℝ ∞ F) (hY : norm_Dep F Y) (φ) :
    norm_T (stB_p E s Y) F φ = E.T' s F φ := norm_T_quot _ hF (norm_Dep_van hY) φ

/-- The second moment of `p` with the law of the noise. -/
def stB_mo (E : st_Env) (s : Bool) (Y : Set E.Site) (θ : ℝ) : Prop :=
  Integrable (fun z => stB_p E s Y z ^ 2) (mom_ga E.Γ) ∧ ∫ z, stB_p E s Y z ^ 2 ∂(mom_ga E.Γ) ≤ θ
theorem stB_mo_of {E : st_Env} (hE : E.Ok) {Y : Set E.Site} {θ : ℝ} (s : Bool)
    (h1 : Integrable (fun ζ => mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2) (st_P E.Γ))
    (h2 : ∫ ζ, mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2 ∂(st_P E.Γ) ≤ θ) : stB_mo E s Y (θ * E.ra s) := by
  have hH := stB_H_pos hE s
  have hl := stB_H_pos hE false
  have hqc : Continuous fun z => stB_p E s Y z ^ 2 := ((stB_p E s Y).convexOn.locallyLipschitz.continuous).pow 2
  have hle : ∀ z : E.Fld, stB_p E s Y z ^ 2 ≤ E.ra s * mom_nrm E.q.P E.q.l₀ E.L E.j Y z ^ 2 := fun z => by
    have := norm_PhiY_le (d := 4) (M := E.L ^ E.N) (h := E.H s) (h' := E.H false) (by exact_mod_cast hH.ne') (by exact_mod_cast hl.ne')
      (le_refl ((E.L ^ E.j : ℕ) : ℝ≥0)) E.q.P Y z
    rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at this
    rw [st_Env.ra, ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) this 2
  have i3 : Integrable (fun ζ : EuclideanSpace ℝ E.Site => stB_p E s Y (WithLp.ofLp ζ) ^ 2) (st_P E.Γ) := by
    refine (h1.const_mul (E.ra s)).mono' ((mom_cont _).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle _
  constructor
  · rw [mom_ga_eq, integrable_map_measure hqc.aestronglyMeasurable (by fun_prop)]; exact i3
  · rw [mom_ga_integral _ hqc]
    refine (integral_mono i3 (h1.const_mul (E.ra s)) fun ζ => hle _).trans ?_
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (stB_ra_pos hE s).le

/-- Near one block the second moment is `≤ C/L`; near two blocks `≤ 1`. -/
theorem stB_moments : st_lvl0 fun E C => ∀ (s : Bool) (b b' : E.Bk) (Y : Set E.Site),
    (Y ⊆ st_nb 16 b → stB_mo E s Y (C / E.L * E.ra s)) ∧ (Y ⊆ st_nb 16 b ∪ st_nb 16 b' → stB_mo E s Y (1 * E.ra s)) := by
  refine stB_lvl0_mk fun P Nc hN => ?_
  have hNc : 2 ≤ Nc := by omega
  obtain ⟨C, hC, H1⟩ := mom_second (cov_cut_f0 hNc) (cov_f0_zero Nc) P hN
  obtain ⟨L₀, H2⟩ := mom_lemma3_large_poly (cov_cut_f0 hNc) (cov_f0_zero Nc) P 2 hN 3
  refine ⟨C + 1, by linarith, L₀, fun E hE eP eN hL s b b' Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · subst eP eN
    have l1 := stB_l0 hE
    have hl0 : E.q.l₀ ≠ 0 := by rintro h; rw [h] at l1; norm_num at l1
    obtain ⟨a, b⟩ := H1 E.L E.N E.j E.j E.σ E.aD E.a E.T 1 hE.sc E.q.l₀ hl0 (st_cor b) (st_cor_grid b) Y (fun y hy => by
      have := (st_mom_box 16 b y).2 (hY hy); push_cast at this ⊢; exact this)
    refine stB_mo_of hE s a (b.trans ?_)
    have hσ := hE.sc.σ0
    have L0 := stB_Lpos hE
    have L1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
    have a1 : (E.σ ^ (2 * E.q.P + 10))⁻¹ ≤ (E.L:ℝ) ^ (2 * E.q.P + 10) := by
      rw [← inv_pow]
      have : E.σ⁻¹ ≤ E.L := by rw [inv_le_comm₀ hσ L0]; exact hE.sc.hσ.le
      exact pow_le_pow_left₀ (inv_nonneg.2 hσ.le) this _
    have a2 : ((E.q.l₀:ℝ) ^ 2)⁻¹ ≤ (((E.L:ℝ) ^ (2 * E.q.P + 9)) ^ 2)⁻¹ := by have := hE.l0; gcongr
    have a3 : (E.L:ℝ) ^ (2 * E.q.P + 10) * E.L ≤ ((E.L:ℝ) ^ (2 * E.q.P + 9)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]; exact pow_le_pow_right₀ L1 (by omega)
    calc _ ≤ C * ((((E.L:ℝ) ^ (2 * E.q.P + 9)) ^ 2)⁻¹ * (E.L:ℝ) ^ (2 * E.q.P + 10)) := by gcongr
      _ = C / E.L * (((E.L:ℝ) ^ (2 * E.q.P + 10) * E.L) / ((E.L:ℝ) ^ (2 * E.q.P + 9)) ^ 2) := by field_simp
      _ ≤ C / E.L * 1 := by gcongr; exact div_le_one_of_le₀ a3 (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr; linarith
  · classical
    subst eP eN
    obtain ⟨a, b⟩ := H2 E.L E.N E.j E.j E.σ E.aD E.a E.T 1 hE.sc hL E.q.l₀ 3 hE.l0 (by norm_num) le_rfl {st_cor b, st_cor b'} card_le_two
      (by intro z hz; simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> exact st_cor_grid _) Y (fun y hy => by
        rcases hY hy with h | h
        · refine ⟨st_cor b, by simp, ?_⟩
          have := (st_mom_box 16 b y).2 h; push_cast at this ⊢; exact this
        · refine ⟨st_cor b', by simp, ?_⟩
          have := (st_mom_box 16 b' y).2 h; push_cast at this ⊢; exact this)
    have b2 := b.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) card_le_two)
    have hle : ∀ ζ : EuclideanSpace ℝ E.Site, mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2 ≤
        3⁻¹ * (Real.exp (3 * mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2) - 1) := fun ζ => by
      have := Real.add_one_le_exp (3 * mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2)
      linarith
    have i2 := (a.sub (integrable_const (1:ℝ))).const_mul 3⁻¹
    have i1 : Integrable (fun ζ => mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2) (st_P E.Γ) := by
      refine i2.mono' ((mom_cont _).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ζ
    refine stB_mo_of hE s i1 ((integral_mono i1 i2 hle).trans ?_)
    have b3 : ∫ ζ, ((fun ζ : EuclideanSpace ℝ E.Site => Real.exp (3 * mom_nrm E.q.P E.q.l₀ E.L E.j Y (WithLp.ofLp ζ) ^ 2)) - (fun _ : EuclideanSpace ℝ E.Site => (1:ℝ))) ζ ∂(st_P E.Γ) ≤ 2 ^ 2 - 1 := by
      refine (integral_sub' a (integrable_const (1:ℝ))).trans_le ?_
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact sub_le_sub_right b2 1
    rw [integral_const_mul]
    linarith
end Rg
