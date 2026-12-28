import FixedCoupling.RgStSpec1
import FixedCoupling.RgStSpec2
import FixedCoupling.RgStSpec3
import FixedCoupling.RgStSpec4
import FixedCoupling.RgStSpec5
import FixedCoupling.RgStSpec6
import FixedCoupling.RgStSpec7
import FixedCoupling.RgStSpec8
import FixedCoupling.RgStShare
import FixedCoupling.RgStShare2
/-!
# PROVED fit checks of the specifications
* `st_small`, `st_Dat_In`: the input of prop:step lies in the complex domain, with `λ = C_RG (1+B)³ g³`.
* `st_Vok_mono`, `st_K2ok_mono`: monotonicity in the constants.
* `st_data`: from 4a, 4b, 7a, one level 1 constant for everything the maps 3 to 6 need. Every package can start from this.
* `st_lvl13_use`: a level 3 statement for `Vok`, `K2ok` applied to the data.
* `st_rough_input`: 7j from 4b, 7a, 7i.  * `st_T_exact`: `SpecT_exact`.  * `st_T_adm`: `SpecT_adm`.  * `st_T_int`: `SpecT_int`.
* `st_7b`: 7b from 5c, 6f, 7p.
* `st_alpha_small`: at level R the output `C(ε³ + λ_h)` of one map is at most `ϱ³²`, as (T6) asks for the next one.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
namespace Rg
open st_Env

theorem st_lvl1_true : st_lvl1 fun _ _ => True := fun _ _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ => ⟨1, le_rfl, 1, one_pos, fun _ _ =>
  ⟨1, one_pos, fun _ _ _ _ => ⟨1, one_pos, fun _ _ => trivial⟩⟩⟩⟩⟩
theorem st_lvl1_ok : st_lvl1 fun E _ => E.Ok := fun _ _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ => ⟨1, le_rfl, 1, one_pos, fun _ _ =>
  ⟨1, one_pos, fun _ _ _ _ => ⟨1, one_pos, fun _ h => h.1⟩⟩⟩⟩⟩
theorem st_lvl3_ok : st_lvl3 fun E _ => E.Ok := st_lvl23 (st_lvl12 st_lvl1_ok)

/-- Weakening at level 1 with the same constant. -/
theorem st_lvl1_imp {Φ Ψ : st_Env → ℝ → Prop} (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E C) (h : st_lvl1 Φ) : st_lvl1 Ψ :=
  st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => C) (fun _ _ _ _ _ _ _ _ _ h => h) H h
theorem st_lvl2_imp {Φ Ψ : st_Env → ℝ → Prop} (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E C) (h : st_lvl2 Φ) : st_lvl2 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he => ?_⟩
  obtain ⟨C, hC, h⟩ := h e he
  refine ⟨C, hC, fun r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h r B
  exact ⟨gs, h4, fun E hE => H E hE.1 C hC (h E hE)⟩
theorem st_lvl3_imp {Φ Ψ : st_Env → ℝ → Prop} (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E C) (h : st_lvl3 Φ) : st_lvl3 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨C, hC, gs, h4, h⟩ := h e he r B
  exact ⟨C, hC, gs, h4, fun E hE => H E hE.1 C hC (h E hE)⟩

/-- `C_RG (1+B)³ g³ ≤ e g^{9/4}` for small `g`. -/
theorem st_small : st_lvl1 fun E _ => E.r * (1 + E.B) ^ 3 * E.g ^ 3 ≤ E.e * E.g ^ (9 / 4 : ℝ) := by
  let δ : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ _ e r B =>
    if 0 < e ∧ 0 < r ∧ 0 < 1 + B then (e / (r * (1 + B) ^ 3)) ^ (4 / 3 : ℝ) else 1
  have hδ : ∀ C q L Cp c e r B, 0 < δ C q L Cp c e r B := fun C q L Cp c e r B => by
    simp only [δ]; split_ifs with h
    · obtain ⟨a, b, c⟩ := h; positivity
    · exact one_pos
  refine st_lvl1_imp ?_ (st_lvl1_g δ hδ st_lvl1_ok)
  rintro E hE C - ⟨-, h⟩
  have hB : 0 < 1 + E.B := by linarith [hE.B1]
  have h0 := hE.g0
  simp only [δ, hE.e0, hE.r0, hB, and_self, ite_true] at h
  set a := E.r * (1 + E.B) ^ 3 with ha
  have ha0 : 0 < a := by have := hE.r0; positivity
  have hb : 0 < E.e / a := div_pos hE.e0 ha0
  have h1 : E.g ^ (3 / 4 : ℝ) ≤ E.e / a := by
    refine (Real.rpow_le_rpow h0.le h (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hb.le]; norm_num
  have h2 : E.g ^ 3 = E.g ^ (3 / 4 : ℝ) * E.g ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast]; norm_num
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_comm]; exact (le_div_iff₀ ha0).1 h1

theorem st_K0_adm {L N j : ℕ} [NeZero L] {K : st_Act L N j} (h : st_Adm K) : st_Adm (st_K0 K) := by
  unfold st_K0; split_ifs
  · exact ⟨fun _ _ => contDiff_const, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · exact h
theorem st_nK_K0 {L N j : ℕ} [NeZero L] (q : st_Prm) (a g : ℝ) (K : st_Act L N j) : st_nK q a g (st_K0 K) ≤ st_nK q a g K := by
  unfold st_K0; split_ifs
  · have h : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => by
      exact (norm_T_const p (0 : ℂ) φ).trans (by simp)
    simp [st_nK, st_nl, st_nh, h]
  · exact le_rfl

/-- The data of prop:step lie in the domain of the complex estimates. -/
theorem st_Dat_In {E : st_Env} (hE : E.Ok) (h : E.r * (1 + E.B) ^ 3 * E.g ^ 3 ≤ E.e * E.g ^ (9 / 4 : ℝ)) {γ : ℂ} {Vb : E.Pot} {Kb : E.Act}
    {V : E.Pot} {K : E.Act} (H : E.Dat γ Vb Kb V K) : E.In (E.r * (1 + E.B) ^ 3 * E.g ^ 3) V (st_K0 K) where
  V := ⟨V, H.V, by
    have := hE.e0; have := hE.g0
    have h0 : st_nV E.j (E.H false) (V - V) = 0 := by
      unfold st_nV; rw [show (fun x S => (st_w E.L E.j (E.H false) S : ℂ) * (V - V) x S) = 0 by funext x S; simp]; exact norm_zero
    rw [h0]; positivity⟩
  adm := st_K0_adm H.adm
  l0 := by have := hE.r0; have := hE.B1; have := hE.g0; positivity
  l1 := h
  bd := (st_nK_K0 _ _ _ _).trans H.bd
  z := fun h => by simp [st_K0, h]

/-- `In`, `Vok` do not depend on the input constant `c` of `E`. -/
theorem st_In_c {E : st_Env} (C : ℝ) {l : ℝ} {V : E.Pot} {K : E.Act} : ({ E with c := C } : st_Env).In l V K ↔ E.In l V K :=
  ⟨fun H => ⟨H.V, H.adm, H.l0, H.l1, H.bd, H.z⟩, fun H => ⟨H.V, H.adm, H.l0, H.l1, H.bd, H.z⟩⟩
theorem st_Vok_c {E : st_Env} (C : ℝ) {C' : ℝ} {γ : ℂ} {A : E.Pot} : ({ E with c := C } : st_Env).Vok C' γ A ↔ E.Vok C' γ A :=
  ⟨fun H => ⟨H.a, H.u, H.up, H.v, H.γ⟩, fun H => ⟨H.a, H.u, H.up, H.v, H.γ⟩⟩

theorem st_Vok_mono {E : st_Env} (hE : E.Ok) {C C' : ℝ} (h : C ≤ C') {γ : ℂ} {A : E.Pot} (H : E.Vok C γ A) : E.Vok C' γ A := by
  have hB : 0 ≤ (1 + E.B) * E.g := by have := hE.B1; have := hE.g0; positivity
  have hB' : 0 ≤ (1 + E.B) * E.gp := by have := hE.B1; have := hE.g0; have := hE.gp0; have : 0 ≤ E.gp := by linarith
                                        positivity
  have k : ∀ V, E.Gd C V → E.Gd C' V := fun V H => ⟨H.re, H.arg, H.up, H.nrm.trans (mul_le_mul_of_nonneg_right h hB)⟩
  have k' : ∀ V, E.Gdp C V → E.Gdp C' V := fun V H => ⟨H.re, H.arg, H.up, H.nrm.trans (mul_le_mul_of_nonneg_right h hB')⟩
  exact ⟨k _ H.a, k _ H.u, k' _ H.up, k' _ H.v, H.γ.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

theorem st_R_nonneg (E : st_Env) (s : Bool) (γ : ℝ) (X : Finset E.Bk) (φ : E.Fld) : 0 ≤ E.R s γ X φ := by
  unfold st_Env.R st_RcG norm_cG norm_H norm_Gt st_RG norm_G; split_ifs <;> positivity
theorem st_K2ok_mono {E : st_Env} (hE : E.Ok) {C C' : ℝ} (h : C ≤ C') {l : ℝ} {k : E.Act} (H : ({ E with c := C } : st_Env).K2ok l k) :
    ({ E with c := C' } : st_Env).K2ok l k := by
  refine ⟨H.adm, H.l0, H.l1, fun X hX s φ => (H.bd X hX s φ).trans (ENNReal.ofReal_le_ofReal ?_), H.z⟩
  have a : 0 ≤ E.lam s l := by have := H.l0; have := hE.g0; unfold st_Env.lam; split_ifs <;> positivity
  have b : 0 ≤ st_A E.q (1 - 1 / 2500) X := Real.rpow_nonneg (by unfold wt; have := hE.ρ0; positivity) _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h a) b) (st_R_nonneg E s 1 X φ)

/-- What the maps 3 to 6 need, for the data of prop:step. -/
structure st_Rdy (E : st_Env) (C : ℝ) (γ : ℂ) (V : E.Pot) (K : E.Act) : Prop where
  inp : E.In (E.r * (1 + E.B) ^ 3 * E.g ^ 3) V (st_K0 K)
  gam : ‖γ‖ ≤ C * E.g ^ 2
  vok : E.Vok C γ (st_Vh E.w V (st_K0 K))
  vok0 : E.Vok C γ V
  k2 : ({ E with c := C } : st_Env).K2ok (E.r * (1 + E.B) ^ 3 * E.g ^ 3) (st_K2 E.w V (st_K0 K))

theorem st_data (h4a : Spec4a) (h4b : Spec4b) (h7a : Spec7a) : st_lvl1 (st_all fun E C γ _ _ V K => st_Rdy E C γ V K) := by
  have a := st_lvl1_and (st_lvl1_chain h4a h4b) (st_lvl1_and h7a st_small)
  refine st_lvl1_imp ?_ a
  rintro E hE C hC ⟨⟨C₁, c1, c1', D₁, d1, d1', F1, D₂, d2, d2', F2⟩, C₂, c2, c2', ⟨D₃, d3, d3', F3⟩, _, _, _, F4⟩ γ Vb Kb V K H
  have hI := st_Dat_In hE F4 H
  have hγ := F1 γ Vb Kb H.bg
  obtain ⟨u, v⟩ := F2 _ V (st_K0 K) ((st_In_c _).2 hI) γ hγ
  exact ⟨hI, hγ.trans (mul_le_mul_of_nonneg_right (d1'.trans c1') (sq_nonneg _)), st_Vok_mono hE (d2'.trans c1') ((st_Vok_c _).1 u), st_Vok_mono hE (d2'.trans c1') ((st_Vok_c _).1 v),
    st_K2ok_mono hE (d3'.trans c2') (F3 _ V _ hI)⟩

/-- A level 3 statement for all `Vok`, `K2ok` can be used on the data. -/
theorem st_lvl13_use {Ψ : (E : st_Env) → ℝ → ℝ → ℂ → E.Pot → E.Act → Prop} (h4a : Spec4a) (h4b : Spec4b) (h7a : Spec7a)
    (h : st_lvl3 fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → Ψ E C l γ A k) :
    st_lvl3 (st_all fun E C γ _ _ V K => ∃ C₁, st_Rdy E C₁ γ V K ∧ Ψ { E with c := C₁ } C (E.r * (1 + E.B) ^ 3 * E.g ^ 3) γ
      (st_Vh E.w V (st_K0 K)) (st_K2 E.w V (st_K0 K))) := by
  refine st_lvl3_imp ?_ (st_lvl13_chain (st_data h4a h4b h7a) h)
  rintro E hE C hC ⟨C₁, c1, F1, F2⟩ γ Vb Kb V K H
  have R := F1 γ Vb Kb V K H
  exact ⟨C₁, R, F2 _ γ _ _ ((st_Vok_c _).2 R.vok) R.k2⟩

/-- 7j from 4b, 7a, 7i. -/
theorem st_rough_input (h4b : Spec4b) (h7a : Spec7a) (h7i : Spec7i) : Spec7j := by
  refine st_lvlR_mono (fun _ _ _ _ C => C) (fun _ _ _ _ _ h => h) ?_ (st_lvl1R_chain (st_lvl1_and h4b h7a) h7i)
  rintro E hE C hC ⟨C₁, c1, c1', ⟨⟨D₁, d1, d1', F1⟩, D₂, d2, d2', F2⟩, C₂, c2, c2', F3⟩ l γ V K hγ hI
  refine (F3 l γ _ _ ((st_Vok_c _).2 (st_Vok_mono hE d1' (F1 l V K hI γ hγ).1)) (st_K2ok_mono hE d2' (F2 l V K hI))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c2' ?_))
  have := hE.B1; have := hE.g0; have := hI.l0
  positivity

/-- At level R the bound of one map is small enough for the hypotheses of (T6) in the next map (`ρ ^ 32 ≤ ρ ^ (16 a)` for `a ≤ 2`). -/
theorem st_alpha_small {Φ : st_Env → ℝ → Prop} (h : st_lvlR Φ) : st_lvlR fun E C => Φ E C ∧
    ∀ (s : Bool) (l : ℝ), 0 ≤ l → l ≤ E.e * E.g ^ (9 / 4 : ℝ) → C * (E.ep s ^ 3 + E.lam s l) ≤ E.q.ρ ^ 32 := by
  let δ : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun C q _ _ _ _ _ B =>
    if 0 < C ∧ 0 < q.ρ ∧ 0 < 1 + B then (q.ρ ^ 32 / (2 * C * (1 + B) ^ 3)) ^ (4 / 3 : ℝ) else 1
  have hδ : ∀ C q L Cp c e r B, 0 < δ C q L Cp c e r B := fun C q L Cp c e r B => by
    simp only [δ]; split_ifs with h
    · obtain ⟨a, b, c⟩ := h; positivity
    · exact one_pos
  let η : ℝ → ℝ → ℕ → ℝ := fun C ρ _ => if 0 < C ∧ 0 < ρ then ρ ^ 32 / (2 * C) else 1
  have hη : ∀ C ρ L, 0 < η C ρ L := fun C ρ L => by
    simp only [η]; split_ifs with h
    · obtain ⟨a, b⟩ := h; positivity
    · exact one_pos
  refine st_lvlR_mono (fun _ _ _ _ C => C) (fun _ _ _ _ _ h => h) ?_ (st_lvlR_g δ hδ (st_lvlR_e η hη h))
  rintro E hE C hC ⟨⟨hΦ, he⟩, hg⟩
  refine ⟨hΦ, fun s l l0 l1 => ?_⟩
  have hC0 : 0 < C := by linarith
  have hB : 0 < 1 + E.B := by linarith [hE.B1]
  have hB1 := hE.B1
  have h0 := hE.g0
  have hρ := hE.ρ0
  have g1 := hE.g1
  simp only [δ, hC0, hρ, hB, and_self, ite_true] at hg
  simp only [η, hC0, hρ, and_self, ite_true] at he
  have hb : 0 < E.q.ρ ^ 32 / (2 * C * (1 + E.B) ^ 3) := by positivity
  have k1 : E.g ^ (3 / 4 : ℝ) ≤ E.q.ρ ^ 32 / (2 * C * (1 + E.B) ^ 3) := by
    refine (Real.rpow_le_rpow h0.le hg (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hb.le]; norm_num
  have k2 : E.ep s ^ 3 ≤ (1 + E.B) ^ 3 * E.g ^ (3 / 4 : ℝ) := by
    have e3 : ∀ x : ℝ, (E.g ^ x) ^ 3 = E.g ^ (x * 3) := fun x => by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    unfold ep; split_ifs
    · rw [mul_pow, e3, mul_comm]
      have : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le g1 (by norm_num)
      have : 1 + E.B * E.g ^ (1 / 2 : ℝ) ≤ 1 + E.B := by nlinarith
      norm_num
      gcongr
    · rw [mul_pow]
      gcongr
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h0 g1 (by norm_num)
  have k3 : E.lam s l ≤ E.e := by
    have e0 := hE.e0
    unfold lam; split_ifs
    · calc E.g ^ (-(9 / 4) : ℝ) * l ≤ E.g ^ (-(9 / 4) : ℝ) * (E.e * E.g ^ (9 / 4 : ℝ)) := by gcongr
        _ = E.e * (E.g ^ (-(9 / 4) : ℝ) * E.g ^ (9 / 4 : ℝ)) := by ring
        _ = E.e := by rw [← Real.rpow_add h0]; norm_num
    · exact l1.trans (mul_le_of_le_one_right e0.le (Real.rpow_le_one h0.le g1 (by norm_num)))
  calc C * (E.ep s ^ 3 + E.lam s l) ≤ C * ((1 + E.B) ^ 3 * (E.q.ρ ^ 32 / (2 * C * (1 + E.B) ^ 3)) + E.q.ρ ^ 32 / (2 * C)) := by
        gcongr
        · exact k2.trans (by gcongr)
        · exact k3.trans he
    _ = E.q.ρ ^ 32 := by field_simp; ring

/-- Values at a field. -/
theorem st_ext_eval {L N j : ℕ} [NeZero L] (k : st_Act L N j) (W) (ψ : st_Fld L N) :
    ext (st_G L N j) (fun Z => k Z ψ) W = ext (st_G L N j) k W ψ := st_ext_map (Pi.evalRingHom _ ψ) k W
theorem st_circ_eval {L N j : ℕ} [NeZero L] (I : st_Blk L N j → st_Fn L N) (k : st_Act L N j) (W) (ψ : st_Fld L N) :
    circ (st_G L N j) (fun b => I b ψ) (fun Z => k Z ψ) W = circ (st_G L N j) I k W ψ := by
  simp only [circ, st_ext_eval, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]

/-- 7b from the pointwise majorant 7p. -/
theorem st_7b (h5c : Spec5c) (h6f : Spec6f) (h7p : Spec7p) : Spec7b := by
  obtain ⟨q, r, hq, hr, h7p⟩ := h7p
  refine st_lvl3_imp ?_ (st_lvl23 (st_lvl12 (st_lvl1_and (st_lvl01 (h5c q r hq hr)) h7p)))
  rintro E hE C hC ⟨⟨_, _, _, F⟩, _, _, _, H⟩ l γ A k hA hk X Y W hY hW
  obtain ⟨⟨M, m1, m2, m3⟩, -⟩ := H l Y W hW
  obtain ⟨u, v⟩ := m3 γ A k hA hk
  obtain ⟨a, b, -⟩ := F Y M _ m1 m2 u v
  refine ⟨ContDiff.mul ?_ b, a⟩
  exact contDiff_prod fun b' _ => ((h6f E hE γ A (st_up b')).1 b' (by simp [st_pre])).smooth

/-- **Exactness**, part (i), from the specifications. -/
theorem st_T_exact (h4a : Spec4a) (h4b : Spec4b) (h7a : Spec7a) (h7b : Spec7b) (h6a : Spec6a) (h6b : Spec6b) (h6d : Spec6d) (h6e : Spec6e)
    (h6f : Spec6f) : SpecT_exact := by
  refine st_lvl3_imp ?_ (st_lvl13_use h4a h4b h7a h7b)
  intro E hE C _ F γ Vb Kb V K H hK φ
  obtain ⟨C₁, R, F⟩ := F γ Vb Kb V K H
  have e0 : st_K0 K = K := by unfold st_K0; split_ifs with h; · exact (hK h).symm
                              · rfl
  rw [e0] at F
  set A := st_Vh E.w V K with hA
  set k := st_K2 E.w V K with hk
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  have s1 : st_Z E.w V K = circ E.G (st_I E.w A) k univ := h6a E hE V K
  have s2 := h6b E hE (E.fIt A) (st_I E.w A) k (fun b => ((h6f E hE γ A 0).2.2.2.2.2 b).1) (h6e E hE V K H.adm).1
    (fun φ Y W hW => (F (Y.image st_up) Y W rfl hW).2 φ)
  have s3 := h6d E hE A k
  have s4 := st_repair hj E.w E.Γ γ V K φ
  show st_E E.Γ (st_Z E.w V K) φ = Complex.exp (-∑ x, st_du E.w E.Γ V (st_K0 K) x) *
    st_Z (E.w + E.Γ) (st_Vp E.w E.Γ γ V (st_K0 K)) (st_Kp E.w E.Γ γ V (st_K0 K)) φ
  rw [e0, ← s4, s1, s2]
  exact congrFun s3 φ

/-- The output is an activity. -/
theorem st_T_adm (h4a : Spec4a) (h4b : Spec4b) (h7a : Spec7a) (h7b : Spec7b) (h6e : Spec6e) (h6g : Spec6g) : SpecT_adm := by
  refine st_lvl3_imp ?_ (st_lvl13_use h4a h4b h7a h7b)
  intro E hE C _ F γ Vb Kb V K H
  obtain ⟨C₁, R, F⟩ := F γ Vb Kb V K H
  exact (h6g E hE γ _ _ (h6e E hE V _ (st_K0_adm H.adm)).1 fun X Y W _ hY hW => F X Y W hY hW).2.2.2.2

/-- The integrals of the step converge. -/
theorem st_T_int (h4a : Spec4a) (h4b : Spec4b) (h7a : Spec7a) (h7b : Spec7b) (h6a : Spec6a) : SpecT_int := by
  refine st_lvl3_imp ?_ (st_lvl13_use h4a h4b h7a h7b)
  intro E hE C _ F γ Vb Kb V K H
  obtain ⟨C₁, R, F⟩ := F γ Vb Kb V K H
  have key : ∀ (Y : Finset E.Bk) (φ : E.Fld), Integrable (fun ζ => circ E.G
      (fun b => st_I E.w (st_Vh E.w V (st_K0 K)) b (φ + WithLp.ofLp ζ) - st_It E.w E.Γ V (st_K0 K) b φ)
      (fun Z => st_K2 E.w V (st_K0 K) Z (φ + WithLp.ofLp ζ)) Y) (st_P E.Γ) := fun Y φ => by
    unfold circ
    refine integrable_finsetSum _ fun W hW => ?_
    simp only [st_ext_eval]
    exact (F _ Y W rfl (mem_powerset.1 hW)).2 φ
  refine ⟨key, fun hK φ => ?_⟩
  have e0 : st_K0 K = K := by unfold st_K0; split_ifs with h; · exact (hK h).symm
                              · rfl
  rw [e0] at key
  have e1 : ∀ ψ, st_Z E.w V K ψ = ∑ Y ∈ (univ : Finset E.Bk).powerset, (∏ b ∈ univ \ Y, st_It E.w E.Γ V K b φ) *
      circ E.G (fun b => st_I E.w (st_Vh E.w V K) b ψ - st_It E.w E.Γ V K b φ) (fun Z => st_K2 E.w V K Z ψ) Y := fun ψ => by
    rw [show st_Z E.w V K = _ from h6a E hE V K, ← st_circ_eval,
      alg_circ_sub (fun b => st_I E.w (st_Vh E.w V K) b ψ) (fun b => st_It E.w E.Γ V K b φ)]
    exact sum_congr rfl fun Y _ => by rw [← alg_circ_eq_ext]
  simp only [e1]
  exact integrable_finsetSum _ fun Y _ => (key Y φ).const_mul _
end Rg
