import FixedCoupling.RgStH8i
import FixedCoupling.RgStG9
/-!
# Package 8, file 8n: the part of the derivative of Map 3 with a factor `δI` or with a large polymer (`stH_big`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : st_Env}
/-- One term: the bound by `bnd_F` gains a factor. -/
theorem stH_F_gain (hE : E.Ok) {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 ≤ l) (hερ : ε ≤ E.q.ρ ^ (33 : ℝ)) (hlρ : l ≤ E.q.ρ ^ (33 : ℝ)) {X : Finset E.Bp} (hX : Conn E.Gp X)
    {p : Finset E.Bk × Finset E.Bk} (hp : p ∈ stH_S E X) (h : ¬ (p.2 = ∅ ∧ p.1.card ≤ 16)) :
    bnd_F E.G E.q.ρ (1 - 1 / 2500) ε l p.1 p.2 ≤
      l * (E.q.ρ ^ (1 / 10000 : ℝ) + E.q.ρ ^ (-(33 : ℝ)) * ε) * wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625)) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := stH_S_mem.1 hp
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have hX' : Conn E.Gp (p.1.image st_up) := by rw [h2]; exact hX
  have w0 := stG_wt_pos (L := E.L) (N := E.N) (j := E.j + 1) ρ0 X
  have w1 := stG_wt_le (L := E.L) (N := E.N) (j := E.j + 1) ρ0 ρ1.le X
  have mono : ∀ {a b : ℝ}, a ≤ b → E.q.ρ ^ b ≤ E.q.ρ ^ a := fun h => Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le h
  have r0 : ∀ a : ℝ, 0 < E.q.ρ ^ a := fun a => Real.rpow_pos_of_pos ρ0 a
  have t0 := r0 (1 / 10000)
  have t1 := r0 (-33)
  have W0 : 0 < wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625)) := Real.rpow_pos_of_pos w0 _
  rcases p.2.eq_empty_or_nonempty with h5 | h5
  · have hc : 17 ≤ p.1.card := by by_contra hh; exact h ⟨h5, by omega⟩
    have hW : Conn E.G p.1 := by have := stH_comps_one h3; rwa [h5, sdiff_empty] at this
    have e : ∀ a : ℝ, bnd_F E.G E.q.ρ a ε l p.1 p.2 = l * wt E.G E.q.ρ p.1 ^ a := fun a => by
      rw [bnd_F, h5, sdiff_empty, alg_comps_conn hW, prod_singleton, card_empty, pow_zero, one_mul]
    have v0 := stG_wt_pos (L := E.L) (N := E.N) (j := E.j) ρ0 p.1
    have key := bnd_lemma6_one (H := E.Gp) (stG_clos hE) (Y := p.1) (Z := p.2) (a := 9995 / 10000) (ε := ε) (l := l) ρ0 ρ1 (by norm_num) hε hl (by norm_num)
      (hερ.trans (mono (by norm_num))) (hlρ.trans (mono (by norm_num))) h1 hX' (by rw [h3])
    rw [h2, e] at key
    rw [e, show (1 - 1 / 2500 : ℝ) = 9995 / 10000 + 1 / 10000 by norm_num, Real.rpow_add v0]
    have g : wt E.G E.q.ρ p.1 ^ (1 / 10000 : ℝ) ≤ E.q.ρ ^ (1 / 10000 : ℝ) := by
      refine Real.rpow_le_rpow v0.le ?_ (by norm_num)
      rw [bnd_wt_conn _ hW]; exact pow_le_of_le_one ρ0.le ρ1.le (by omega)
    calc l * (wt E.G E.q.ρ p.1 ^ (9995 / 10000 : ℝ) * wt E.G E.q.ρ p.1 ^ (1 / 10000 : ℝ)) = (l * wt E.G E.q.ρ p.1 ^ (9995 / 10000 : ℝ)) * wt E.G E.q.ρ p.1 ^ (1 / 10000 : ℝ) := by ring
      _ ≤ (l * wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625))) * E.q.ρ ^ (1 / 10000 : ℝ) := by gcongr
      _ = l * (E.q.ρ ^ (1 / 10000 : ℝ) + 0) * wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625)) := by ring
      _ ≤ _ := by gcongr; positivity
  · have key := bnd_lemma6_one_Z (H := E.Gp) (stG_clos hE) (Y := p.1) (Z := p.2) (a := 1 - 1 / 2500) (ε := ε) (l := l) ρ0 ρ1 (by norm_num) hε hl (by norm_num)
      (hερ.trans (mono (by norm_num))) (hlρ.trans (mono (by norm_num))) h1 hX' (by rw [h3]) (card_pos.2 h5)
    rw [h2] at key
    refine key.trans ?_
    have a1 : E.q.ρ ^ (-((1 - 1 / 2500 : ℝ) * (1 + 1 / 625))) ≤ E.q.ρ ^ (-(33 : ℝ)) := mono (by norm_num)
    have a2 : wt E.Gp E.q.ρ X ^ ((1 - 1 / 2500 : ℝ) * (1 + 1 / 625)) ≤ wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625)) :=
      Real.rpow_le_rpow_of_exponent_ge w0 w1 (by norm_num)
    have := r0 (-((1 - 1 / 2500 : ℝ) * (1 + 1 / 625)))
    calc _ ≤ E.q.ρ ^ (-(33 : ℝ)) * ε * l * wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625)) := by gcongr
      _ = l * (0 + E.q.ρ ^ (-(33 : ℝ)) * ε) * wt E.Gp E.q.ρ X ^ ((9995 / 10000 : ℝ) * (1 + 1 / 625)) := by ring
      _ ≤ _ := by gcongr
/-- The constant to be beaten. -/
noncomputable def stH_KL (C : ℝ) (L : ℕ) : ℝ := 2 * (3 ^ (L ^ 4) * C) ^ 16 * C * (L + 1)
theorem stH_KL_one {C : ℝ} (hC : 1 ≤ C) (L : ℕ) : 1 ≤ stH_KL C L := by
  have : 1 ≤ 3 ^ (L ^ 4) * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC
  have h2 : 1 ≤ (3 ^ (L ^ 4) * C) ^ 16 := one_le_pow₀ this
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  unfold stH_KL
  calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> linarith
/-- The pairs of the second part. -/
noncomputable def stH_S2 (E : st_Env) (X : Finset E.Bp) : Finset (Finset E.Bk × Finset E.Bk) :=
  open Classical in (stH_S E X).filter fun p => ¬ (p.2 = ∅ ∧ p.1.card ≤ 16)
theorem stH_big_sum (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (h1 : 3 ^ (E.L ^ 4) * C ≤ E.q.ρ ^ (-(2992 / 10000000) : ℝ)) (h2 : stH_KL C E.L ≤ E.q.ρ ^ (-(1 / 10000) : ℝ)) {s : Bool}
    (h3 : E.ep s ≤ E.q.ρ ^ (33 : ℝ) / (C * stH_KL C E.L)) {l : ℝ} (l0 : 0 ≤ l) (h4 : E.lam s l ≤ E.q.ρ ^ (33 : ℝ) / (C * stH_KL C E.L)) {X : Finset E.Bp} (hX : Conn E.Gp X)
    {f : Finset E.Bk × Finset E.Bk → E.Fn} (hf : ∀ p ∈ stH_S2 E X, ContDiff ℝ ∞ (f p))
    (hb : ∀ p ∈ stH_S2 E X, E.Bdp s (C ^ X.card * bnd_F E.G E.q.ρ (1 - 1 / 2500) (C * E.ep s) (C * E.lam s l) p.1 p.2) (1 / 2) X (f p)) :
    E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s l * st_A E.q (1 + 1 / 1250) X) (1 / 2) X (∑ p ∈ stH_S2 E X, f p) := by
  classical
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have C0 : 0 < C := by linarith
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s l0
  have K1 := stH_KL_one hC E.L
  have K0 : 0 < stH_KL C E.L := by linarith
  have R0 : 0 < E.q.ρ ^ (33 : ℝ) := Real.rpow_pos_of_pos ρ0 _
  have hL : (0 : ℝ) < E.L := by have := NeZero.pos E.L; exact_mod_cast this
  have up : ∀ x, x ≤ E.q.ρ ^ (33 : ℝ) / (C * stH_KL C E.L) → C * x ≤ E.q.ρ ^ (33 : ℝ) / stH_KL C E.L := fun x hx => by
    calc C * x ≤ C * (E.q.ρ ^ (33 : ℝ) / (C * stH_KL C E.L)) := by gcongr
      _ = _ := by field_simp
  have e1 := up _ h3
  have e2 := up _ h4
  have dv : E.q.ρ ^ (33 : ℝ) / stH_KL C E.L ≤ E.q.ρ ^ (33 : ℝ) := div_le_self R0.le K1
  set ε := C * E.ep s
  set lm := C * E.lam s l with hlm
  have ε0 : 0 ≤ ε := by positivity
  have l0' : 0 ≤ lm := by positivity
  have t0 : 0 < E.q.ρ ^ (1 / 10000 : ℝ) := Real.rpow_pos_of_pos ρ0 _
  have t1 : 0 < E.q.ρ ^ (-(33 : ℝ)) := Real.rpow_pos_of_pos ρ0 _
  have hS : ∀ p ∈ stH_S2 E X, p ∈ stH_S E X ∧ ¬ (p.2 = ∅ ∧ p.1.card ≤ 16) := fun p hp => mem_filter.1 hp
  have F0 : ∀ p : Finset E.Bk × Finset E.Bk, 0 ≤ C ^ X.card * bnd_F E.G E.q.ρ (1 - 1 / 2500) ε lm p.1 p.2 := fun p => mul_nonneg (by positivity) (bnd_F_nonneg ρ0 ε0 l0' _ _)
  refine stG_Bdp_mono ?_ (stG_Bdp_sum (stH_S2 E X) hf (fun p _ => F0 p) hb)
  have key := bnd_lemma6_sum (H := E.Gp) (G := E.G) (ρ := E.q.ρ) (a := 1 - 1 / 2500) (b := (9995 / 10000 : ℝ) * (1 + 1 / 625)) (c := 2992 / 10000000)
    (ε := ε) (l := lm) (C := C) (E := 3 ^ (E.L ^ 4) * C) (M := lm * (E.q.ρ ^ (1 / 10000 : ℝ) + E.q.ρ ^ (-(33 : ℝ)) * ε)) (st_up : E.Bk → E.Bp) (X := X) (P := st_pre X) (n := E.L ^ 4)
    (fun x h => stG_mem_pre.2 h) (stG_card_pre hE X) ρ0 C0.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC) le_rfl h1 (by positivity)
    hX (stH_S2 E X) (fun p hp => (stH_S_mem.1 (hS p hp).1).1) (fun p hp => stH_F_gain hE ε0 l0' (e1.trans dv) (e2.trans dv) hX (hS p hp).1 (hS p hp).2)
  refine key.trans ?_
  rw [show (9995 / 10000 : ℝ) * (1 + 1 / 625) - 2992 / 10000000 = 1 + 1 / 1250 by norm_num]
  change _ * st_A E.q (1 + 1 / 1250) X ≤ _
  refine mul_le_mul_of_nonneg_right ?_ (stG_A_pos ρ0 _ X).le
  have b1 : E.q.ρ ^ (1 / 10000 : ℝ) ≤ (stH_KL C E.L)⁻¹ := by
    rw [Real.rpow_neg ρ0.le] at h2; exact (le_inv_comm₀ K0 t0).1 h2
  have b2 : E.q.ρ ^ (-(33 : ℝ)) * ε ≤ (stH_KL C E.L)⁻¹ := by
    calc _ ≤ E.q.ρ ^ (-(33 : ℝ)) * (E.q.ρ ^ (33 : ℝ) / stH_KL C E.L) := by gcongr
      _ = _ := by rw [Real.rpow_neg ρ0.le]; field_simp
  have Q0 : (0:ℝ) < (3 ^ (E.L ^ 4) * C) ^ 16 := by positivity
  calc _ ≤ (3 ^ (E.L ^ 4) * C) ^ 16 * (lm * ((stH_KL C E.L)⁻¹ + (stH_KL C E.L)⁻¹)) := by gcongr
    _ = ((E.L : ℝ) + 1)⁻¹ * E.lam s l := by rw [hlm, stH_KL]; field_simp; ring
    _ ≤ _ := by gcongr; linarith
end Rg
