import FixedCoupling.RgStG8
/-!
# Package 7: 7d, conclusion
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

section joint
variable {E : st_Env}
theorem stG_joint (h2e : Spec2e) (h6f : Spec6f) (hE : E.Ok) (A : E.Pot) (sD : ∀ b, ContDiff ℝ ∞ (stG_DW E A b)) (sC : ∀ (b : E.Bk) T, ContDiff ℝ ∞ (st_Cv E.Γ (st_Vb A b) (st_VX A T))) (b b' : E.Bk) :
    ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => stG_H1 E A b p.2 p.1) ∧ ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => stG_H2 E A b b' p.2 p.1) := by
  have f1 : ∀ {F : E.Fn}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => F p.1) := fun h => h.comp contDiff_fst
  have f2 : ∀ {F : E.Fn}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => F (p.1 + p.2)) := fun h => h.comp (contDiff_fst.add contDiff_snd)
  have jI : ∀ b : E.Bk, ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => E.dI A b p.1 p.2) := fun b => ((h6f E hE 0 A (st_up b)).2.2.2.2.2 b).2
  have je : ∀ b : E.Bk, ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => stG_e0 E A b p.1) := fun b => f1 (stG_e0_smooth E A b)
  have jd : ∀ b : E.Bk, ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => stG_d E A b p.2 p.1) := fun b => (f2 (stG_Vb_smooth A b)).sub (f1 (stG_Vb_smooth (E.fU A) b))
  have jW : ∀ b : E.Bk, ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => st_WB (E.w + E.Γ) (E.fU A) b p.1) := fun b => f1 (stG_sum_smooth _ fun x _ => (h2e E hE _ _ x).2.2.2.smooth)
  have jP : ∀ b : E.Bk, ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => st_Vb (st_PP E.w E.Γ A) b p.1) := fun b => f1 (stG_Vb_smooth _ b)
  have jr : ∀ b : E.Bk, ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => stG_r E A b p.2 p.1) := fun b => (jI b).add ((je b).mul (jd b))
  constructor
  · unfold stG_H1 stG_R1
    exact ((jI b).sub ((je b).mul ((((jd b).neg.add (contDiff_const.mul ((jd b).pow 2))).add (f2 (stG_WB_smooth h6f hE A b))).sub (jW b)))).add
      ((je b).mul (((contDiff_const.mul ((jW b).mul (f1 (sC b _)))).add (contDiff_const.mul ((jP b).pow 2))).add (f1 (sD b))))
  · unfold stG_H2
    exact ((((je b).mul (jd b)).neg.mul (jr b')).sub ((jr b).mul ((je b').mul (jd b'))) |>.add ((jr b).mul (jr b'))).add
      (((je b).mul (je b')).mul (((jP b).mul (jP b')).sub ((((jW b).add (jW b')).add ((jW b).mul (jW b'))).mul (f1 (sC b _)))))
end joint

/-- The remainder terms with their products of `Ĩ`. -/
noncomputable def stG_T1 (E : st_Env) (A : E.Pot) (X : Finset E.Bp) (b : E.Bk) : E.Fn := fun φ =>
  (∏ c ∈ st_pre X \ {b}, E.fIt A c φ) * ∫ ζ, stG_H1 E A b (WithLp.ofLp ζ) φ ∂(st_P E.Γ)
noncomputable def stG_T2 (E : st_Env) (A : E.Pot) (X : Finset E.Bp) (b b' : E.Bk) : E.Fn := fun φ =>
  (∏ c ∈ st_pre X \ {b, b'}, E.fIt A c φ) * ∫ ζ, stG_H2 E A b b' (WithLp.ofLp ζ) φ ∂(st_P E.Γ)

theorem stG_terms (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h1g : Spec1g) (h1j : Spec1j) (h2b : Spec2b) (h2c : Spec2c) (h2e : Spec2e)
    (h2f : Spec2f) (h2g : Spec2g) (h2i : Spec2i) (h4c : Spec4c) (h4d : Spec4d) (h4g : Spec4g) (h4i : Spec4i) (h5a : Spec5a) (h5b : Spec5b) (h5c : Spec5c) (h5f : Spec5f)
    (h5h : Spec5h) (h6f : Spec6f) :
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ X : Finset E.Bp,
      (∀ b : E.Bk, {st_up b} = X → (∀ φ, Integrable (fun ζ => stG_H1 E A b (WithLp.ofLp ζ) φ) (st_P E.Γ)) ∧ ContDiff ℝ ∞ (stG_T1 E A X b) ∧
        ∀ s, E.Bdp s (C * E.ep s ^ 3) (1 / 2) X (stG_T1 E A X b)) ∧
      ∀ b b' : E.Bk, b ≠ b' → {st_up b, st_up b'} = X → (∀ φ, Integrable (fun ζ => stG_H2 E A b b' (WithLp.ofLp ζ) φ) (st_P E.Γ)) ∧ ContDiff ℝ ∞ (stG_T2 E A X b b') ∧
        ∀ s, E.Bdp s (C * E.ep s ^ 3) (1 / 2) X (stG_T2 E A X b b') := by
  have a0 := st_lvl1_and (stG_H12 h1a h1b h1c h1d h1f h1g h1j h2b h2c h2e h2f h2g h2i h4c h4d h4g h5h h6f)
    (st_lvl1_and (stG_int h4i h5a h5b h5c h5f h6f) (stG_det h1a h1b h1c h1d h1f h1g h1j h2b h2c h2e h2f h2g h2i))
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => C * C) (fun _ _ _ _ _ _ _ _ C h => one_le_mul_of_one_le_of_one_le h h) ?_ a0
  rintro E hE C hC ⟨⟨C₁, c1, c1', f1⟩, D, d, d', ⟨C₂, c2, c2', f2⟩, C₃, c3, c3', f3⟩ γ A hA X
  clear a0
  have sD : ∀ b, ContDiff ℝ ∞ (stG_DW E A b) := fun b => (f3 γ A hA true b 0).2.2.2.2.2.1.1
  have sC : ∀ (b : E.Bk) T, ContDiff ℝ ∞ (st_Cv E.Γ (st_Vb A b) (st_VX A T)) := fun b T => ((f3 γ A hA true b 0).2.2.2.2.2.2 T).1
  have k2 : C₂ ≤ C := c2'.trans d'
  obtain ⟨θ, h1, hθ⟩ := stG_scale_back hE
  have h1' : (1 : ℝ) ≤ θ := by exact_mod_cast h1
  have pol : ∀ (F : E.Fn) φ, mom_pol 7 F → norm_T (st_Ph E.q E.N E.j (E.H true)) F φ ≤ ENNReal.ofReal ((θ : ℝ) ^ 6) * E.Tp true F φ := fun F φ hF => by
    refine (stG_T_pol h1 hθ (k := 6) hF φ).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]; rfl
  have one : ∀ s (F : E.Fn) φ, mom_pol 7 F → norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp s)) F φ ≤ ENNReal.ofReal 1 * E.Tp s F φ := fun s F φ _ => by
    rw [ENNReal.ofReal_one, one_mul]; exact le_rfl
  have fin : ∀ s, C₂ * (C₁ * E.ep s ^ 3) ≤ C * C * E.ep s ^ 3 := fun s => by
    have := (stG_ep_pos hE s).le
    calc _ ≤ C * (C * E.ep s ^ 3) := by gcongr
      _ = _ := by ring
  have M0 : 0 ≤ C₁ * ((θ : ℝ) ^ 6) ^ 3 * E.ep true ^ 3 := by have := (stG_ep_pos hE true).le; positivity
  refine ⟨fun b hb => ?_, fun b b' hbb hb => ?_⟩
  · obtain ⟨i, sm, bd⟩ := f2 γ A hA X {b} (by rw [image_singleton]; exact hb) (by simp) (fun ψ ζ => stG_H1 E A b ζ ψ) _ M0 (stG_joint h2e h6f hE A sD sC b b).1 (fun φ ζ => by
      rw [prod_singleton, prod_singleton]
      exact (f1 γ A hA _ true _ (one_le_pow₀ h1') (fun _ _ => le_rfl) pol b ζ φ (by simp)).1)
    refine ⟨i, sm, fun s => stG_Bdp_mono (fin s) (bd s _ (by have := (stG_ep_pos hE s).le; positivity) fun φ ζ hφ => ?_)⟩
    rw [prod_singleton, prod_singleton]
    have := (f1 γ A hA _ s 1 le_rfl (stG_Tp_le hE h5h s) (one s) b ζ φ hφ).1
    rwa [one_pow, mul_one] at this
  · obtain ⟨i, sm, bd⟩ := f2 γ A hA X {b, b'} (by rw [image_insert, image_singleton]; exact hb) card_le_two (fun ψ ζ => stG_H2 E A b b' ζ ψ) _ M0 (stG_joint h2e h6f hE A sD sC b b').2 (fun φ ζ => by
      rw [prod_pair hbb, prod_pair hbb]
      exact (f1 γ A hA _ true _ (one_le_pow₀ h1') (fun _ _ => le_rfl) pol b ζ φ (by simp)).2 b')
    refine ⟨i, sm, fun s => stG_Bdp_mono (fin s) (bd s _ (by have := (stG_ep_pos hE s).le; positivity) fun φ ζ hφ => ?_)⟩
    rw [prod_pair hbb, prod_pair hbb]
    have := (f1 γ A hA _ s 1 le_rfl (stG_Tp_le hE h5h s) (one s) b ζ φ hφ).2 b'
    rwa [one_pow, mul_one] at this

theorem stG_ext_empty (E : st_Env) (k : E.Act) (φ : E.Fld) : ext E.G k ∅ φ = 1 := by
  have : comps E.G ∅ = ∅ := by
    by_contra h
    obtain ⟨S, hS⟩ := nonempty_iff_ne_empty.2 h
    have h1 := alg_mem_comps.1 hS
    have h2 := ((alg_conn_iff _).1 h1.2.1).1
    exact h2.ne_empty (subset_empty.1 (by
      have := le_sup (f := id) hS
      rw [alg_sup_comps] at this; exact this))
  unfold ext; rw [this, prod_empty]; rfl

open Classical in
/-- **7d.** -/
theorem st_7d (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h1g : Spec1g) (h1i : Spec1i) (h1j : Spec1j) (h2b : Spec2b) (h2c : Spec2c) (h2e : Spec2e)
    (h2f : Spec2f) (h2g : Spec2g) (h2i : Spec2i) (h4c : Spec4c) (h4d : Spec4d) (h4g : Spec4g) (h4i : Spec4i) (h5a : Spec5a) (h5b : Spec5b) (h5c : Spec5c) (h5f : Spec5f)
    (h5h : Spec5h) (h6f : Spec6f) : Spec7d := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => (1 + (L : ℝ) ^ 4 + 4 * (L : ℝ) ^ 8) * C) (fun _ _ _ _ L _ _ _ C h =>
    one_le_mul_of_one_le_of_one_le (by linarith [show 0 ≤ (L : ℝ) ^ 4 + 4 * (L : ℝ) ^ 8 by positivity]) h) ?_
    (stG_terms h1a h1b h1c h1d h1f h1g h1j h2b h2c h2e h2f h2g h2i h4c h4d h4g h4i h5a h5b h5c h5f h5h h6f)
  intro E hE C hC f γ A hA X hX s
  obtain ⟨f1, f2⟩ := f γ A hA X
  have ep0 := (stG_ep_pos hE s).le
  have hne := ((alg_conn_iff _).1 hX).1
  have cX : (univ.filter fun b : E.Bk => ({st_up b} : Finset E.Bp) = X).card ≤ E.L ^ 4 ∧ (univ.filter fun p : E.Bk × E.Bk => p.1 ≠ p.2 ∧ ({st_up p.1, st_up p.2} : Finset E.Bp) = X).card ≤ 4 * E.L ^ 8 := by
    constructor
    · by_cases h : ∃ b : E.Bk, ({st_up b} : Finset E.Bp) = X
      · obtain ⟨b, rfl⟩ := h
        refine (card_le_card fun c hc => ?_).trans ((stG_card_pre hE {st_up b}).trans (by simp))
        rw [stG_mem_pre, mem_singleton]; exact singleton_inj.1 (mem_filter.1 hc).2
      · rw [filter_eq_empty_iff.2 fun b _ hb => h ⟨b, hb⟩]; simp
    · by_cases h : ∃ p : E.Bk × E.Bk, ({st_up p.1, st_up p.2} : Finset E.Bp) = X
      · obtain ⟨p, hp⟩ := h
        have h2 : X.card ≤ 2 := by rw [← hp]; exact card_le_two
        have h3 : (st_pre X : Finset E.Bk).card ≤ 2 * E.L ^ 4 := (stG_card_pre hE X).trans (by rw [mul_comm]; gcongr)
        have h4 : (univ.filter fun p : E.Bk × E.Bk => p.1 ≠ p.2 ∧ ({st_up p.1, st_up p.2} : Finset E.Bp) = X) ⊆ (st_pre X : Finset E.Bk) ×ˢ (st_pre X : Finset E.Bk) := fun c hc => by
          have := (mem_filter.1 hc).2.2
          rw [mem_product, stG_mem_pre, stG_mem_pre, ← this]; simp
        refine (card_le_card h4).trans ?_
        rw [card_product]
        calc _ ≤ (2 * E.L ^ 4) * (2 * E.L ^ 4) := Nat.mul_le_mul h3 h3
          _ = _ := by ring
      · rw [filter_eq_empty_iff.2 fun p _ hp => h ⟨p, hp.2⟩]; simp
  -- the identity
  have key : ∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X ∧ Y.card ≤ 2), E.m3 A (0 : E.Act) X Y ∅ - E.fJ A X =
      ∑ b ∈ univ.filter (fun b : E.Bk => ({st_up b} : Finset E.Bp) = X), stG_T1 E A X b +
      ∑ p ∈ univ.filter (fun p : E.Bk × E.Bk => p.1 ≠ p.2 ∧ ({st_up p.1, st_up p.2} : Finset E.Bp) = X), fun φ => 1 / 2 * stG_T2 E A X p.1 p.2 φ := by
    funext φ
    have m : ∀ Y : Finset E.Bk, E.m3 A (0 : E.Act) X Y ∅ φ = (∏ c ∈ st_pre X \ Y, E.fIt A c φ) * ∫ ζ, ∏ b ∈ Y, E.dI A b φ (WithLp.ofLp ζ) ∂(st_P E.Γ) := fun Y => by
      unfold m3; simp only [sdiff_empty, stG_ext_empty, mul_one]
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
    rw [stG_cov_part h1a hE A φ hX]
    have s12 := stG_sets12 (st_up : E.Bk → E.Bp) hne (fun Y => E.m3 A (0 : E.Act) X Y ∅ φ)
    have cv : ∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X ∧ Y.card ≤ 2), E.m3 A (0 : E.Act) X Y ∅ φ = _ := (sum_congr (by congr) fun _ _ => rfl).trans s12
    rw [cv, sum_filter, sum_filter, ← univ_product_univ, Finset.sum_product, mul_add, mul_sum, mul_sum, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun b _ => ?_
      by_cases h : ({st_up b} : Finset E.Bp) = X
      · have hb : b ∈ (st_pre X : Finset E.Bk) := by rw [stG_mem_pre, ← h]; simp
        rw [ite_eq_left (by convert h), ite_eq_left (by convert h), ite_eq_left (by convert h), m]
        simp only [prod_singleton]
        rw [stG_one h1a h1c h1d h1f h1i h2e hE A b φ ((f1 b h).1 φ), stG_T1, sdiff_singleton_eq_erase, ← mul_prod_erase _ _ hb]
        ring
      · rw [ite_eq_right (by convert h), ite_eq_right (by convert h), ite_eq_right (by convert h)]; simp
    · refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun b' _ => ?_
      by_cases h : b ≠ b' ∧ ({st_up b, st_up b'} : Finset E.Bp) = X
      · have hb : ({b, b'} : Finset E.Bk) ⊆ (st_pre X : Finset E.Bk) := fun c hc => by
          rw [stG_mem_pre, ← h.2]
          rcases mem_insert.1 hc with rfl | hc
          · simp
          · rw [mem_singleton.1 hc]; simp
        rw [ite_eq_left (by convert h), ite_eq_left (by convert h), ite_eq_left (by convert h), m]
        simp only [prod_pair h.1]
        rw [stG_two h1a h1c h1d h1f hE A b b' φ ((f2 b b' h.1 h.2).1 φ), stG_T2, ← prod_sdiff hb, prod_pair h.1, stG_c]
        ring
      · rw [ite_eq_right (by convert h), ite_eq_right (by convert h), ite_eq_right (by convert h)]; simp
  rw [key]
  have b1 := stG_Bdp_sum (s := s) (q := 1 / 2) (X := X) (univ.filter fun b : E.Bk => ({st_up b} : Finset E.Bp) = X) (f := stG_T1 E A X) (m := fun _ => C * E.ep s ^ 3)
    (fun b hb => (f1 b (mem_filter.1 hb).2).2.1) (fun _ _ => by positivity) fun b hb => (f1 b (mem_filter.1 hb).2).2.2 s
  have b2 := stG_Bdp_sum (s := s) (q := 1 / 2) (X := X) (univ.filter fun p : E.Bk × E.Bk => p.1 ≠ p.2 ∧ ({st_up p.1, st_up p.2} : Finset E.Bp) = X)
    (f := fun p φ => 1 / 2 * stG_T2 E A X p.1 p.2 φ) (m := fun _ => C * E.ep s ^ 3)
    (fun p hp => contDiff_const.mul (f2 _ _ (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2).2.1) (fun _ _ => by positivity) fun p hp => by
      have := (f2 _ _ (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2).2
      exact stG_Bdp.2 fun φ hφ => stG_bh _ this.1 (stG_Bdp.1 (this.2 s) φ hφ)
  rw [sum_const, nsmul_eq_mul] at b1 b2
  refine stG_Bdp_mono ?_ (stG_Bdp_add (stG_sum_smooth _ fun b hb => (f1 b (mem_filter.1 hb).2).2.1)
    (stG_sum_smooth _ fun p hp => contDiff_const.mul (f2 _ _ (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2).2.1) (by positivity) (by positivity) b1 b2)
  have n1 : ((univ.filter fun b : E.Bk => ({st_up b} : Finset E.Bp) = X).card : ℝ) ≤ (E.L : ℝ) ^ 4 := by exact_mod_cast cX.1
  have n2 : ((univ.filter fun p : E.Bk × E.Bk => p.1 ≠ p.2 ∧ ({st_up p.1, st_up p.2} : Finset E.Bp) = X).card : ℝ) ≤ 4 * (E.L : ℝ) ^ 8 := by exact_mod_cast cX.2
  have e0 : 0 ≤ C * E.ep s ^ 3 := by positivity
  calc _ ≤ (E.L : ℝ) ^ 4 * (C * E.ep s ^ 3) + 4 * (E.L : ℝ) ^ 8 * (C * E.ep s ^ 3) := by gcongr
    _ ≤ _ := by nlinarith
end Rg
