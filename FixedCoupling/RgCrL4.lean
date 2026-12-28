import FixedCoupling.RgCrL1
import FixedCoupling.RgCrL3
/-!
# Package C14, part 4: uniqueness for two sequences with the start `g₀ = lam (1 + z₀)²`
-/
open Finset Filter Topology
set_option linter.unusedVariables false
namespace Rg

/-- The data of one sequence, with its own reference `g`. -/
structure crL_Seq (c : bbs_Coef) (C M lam : ℝ) (g : ℕ → ℝ) (U : ℕ → ℝ × ℝ × ℝ) : Prop where
  st : (U 0).1 = g 0 ∧ g 0 = lam * (1 + (U 0).2.1) ^ 2 ∧ |(U 0).2.1| ≤ C * lam
  rc : ∀ j, g (j + 1) = g j - c.β j * g j ^ 2
  a1 : ∀ j, |(U j).1 - g j| ≤ C * bbs_w g j
  a2 : ∀ j, |(U j).2.1| ≤ C * g j
  a3 : ∀ j, |(U j).2.2| ≤ C * g j
  r : ∀ j, ‖U (j + 1) - bbs_phi c j (U j)‖ ≤ M * bbs_u ⊤ g (j + 1)

/-- The numbers `k_j` for two sequences. -/
def crL_Kd (c : bbs_Coef) (κ R M : ℝ) (g : ℕ → ℝ) (U U' : ℕ → ℝ × ℝ × ℝ) (k : ℕ → ℝ) : Prop :=
  k 0 = 0 ∧ (∀ j, 0 ≤ k j) ∧ (∀ j, k j ≤ R * bbs_u ⊤ g j) ∧
  (∀ j, k (j + 1) ≤ κ * k j + M * (flow_chi ⊤ (j + 1) * g (j + 1) ^ 2) * ‖U j - U' j‖) ∧
  ∀ j, ‖(U (j + 1) - bbs_phi c j (U j)) - (U' (j + 1) - bbs_phi c j (U' j))‖ ≤ M * k j + M * (flow_chi ⊤ (j + 1) * g (j + 1) ^ 2) * ‖U j - U' j‖

theorem crL_ref_ex {c : bbs_Coef} {B cc T : ℝ} {N : ℕ} (A1 : flow_A1 c.β ⊤ B cc N) (T0 : 0 ≤ T) (hθ : ∀ l, |c.θ l| ≤ T) (hη : ∀ l, |c.η l| ≤ T)
    (hξ : ∀ l, |c.ξ l| ≤ T) (hπ : ∀ l, |c.π l| ≤ T) (hΛ : 4 ≤ c.Λ) (hγ : 0 ≤ c.γ) {g : ℕ → ℝ} (rec : ∀ j, g (j + 1) = g j - c.β j * g j ^ 2)
    (h0 : 0 < g 0) (h1 : g 0 ≤ Real.exp (-4)) (h2 : B * g 0 ≤ 1 / 2) (h3 : c.γ * (B * g 0) ≤ 1 / 2) : ∃ zb mb, bbs_Hyp c ⊤ B cc N T g zb mb := by
  obtain ⟨g1, zb, mb, e0, d⟩ := bbs_Data_exists (J := ⊤) A1 T0 (by simpa [flow_chi_top] using hθ) (by simpa [flow_chi_top] using hη) (by simpa [flow_chi_top] using hξ)
    (by simpa [flow_chi_top] using hπ) hΛ hγ h0 (h1.trans (Real.exp_le_one_iff.2 (by norm_num))) h2 h3
  have e : g1 = g := by
    funext j
    induction j with
    | zero => exact e0
    | succ j ih =>
      have := congrArg Prod.fst (d.recur j)
      change g1 (j + 1) = g1 j - c.β j * g1 j ^ 2 at this
      rw [this, ih, rec]
  subst e
  exact ⟨zb, mb, d.hyp h0 h1 h2 h3⟩

theorem crL_small {C0 C3 B a H R κ M τ θ b x : ℝ} (h0 : 0 ≤ C0) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (s : bbs_Small C0 C3 B a H R κ (M + τ) 1 θ b x) :
    bbs_Small C0 C3 B a H R κ M τ θ b x := by
  have H0 := s.H0; have a0 := s.a0
  have p : 0 ≤ x * |Real.log x| ^ 2 := by positivity
  have k3 := s.k3; have v1 := s.v1; have v2 := s.v2
  refine { s with M0 := hM, k3 := ?_, v1 := ?_, v2 := ?_ }
  · have : 0 ≤ 4 * τ * H * (x * |Real.log x| ^ 2) := by positivity
    linarith
  · have : 0 ≤ C0 * (τ * a + τ * H * (x * |Real.log x| ^ 2)) := by positivity
    linarith
  · linarith

theorem crL_st {lam z : ℝ} (h : 0 < lam) (a : -(1 / 4) ≤ z) (b : z ≤ 1 / 4) : 9 / 16 * lam ≤ lam * (1 + z) ^ 2 ∧ lam * (1 + z) ^ 2 ≤ 2 * lam := by
  have u : 9 / 16 ≤ (1 + z) ^ 2 := by nlinarith
  have v : (1 + z) ^ 2 ≤ 2 := by nlinarith
  constructor <;> nlinarith

set_option maxHeartbeats 3200000 in
theorem crL_uniq {Λ γ B cc T κ R M C e : ℝ} (N : ℕ) (hΛ : 4 ≤ Λ) (hγ : 0 ≤ γ) (hB : 0 < B) (hcc : 0 < cc) (hT : 0 ≤ T) (hκ : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hC : 0 ≤ C) (he : 0 < e) : ∃ ls : ℝ, 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ c : bbs_Coef, c.Λ = Λ → c.γ = γ →
    flow_A1 c.β ⊤ B cc N → (∀ l, |c.θ l| ≤ T) → (∀ l, |c.η l| ≤ T) → (∀ l, |c.ξ l| ≤ T) → (∀ l, |c.π l| ≤ T) → ∀ g g' U U', crL_Seq c C M lam g U →
    crL_Seq c C M lam g' U' → ((∀ j, 0 < g j ∧ |g' j - g j| ≤ e * g j) → ∃ k, crL_Kd c κ R M g U U' k) → U 0 = U' 0 := by
  set Cr := bbs_Cr Λ γ B cc N T with hCr
  have L0 : 0 ≤ Λ := by linarith
  have cs0 : 0 ≤ flow_cs cc N := by unfold flow_cs; positivity
  have Cr0 : 0 ≤ Cr := by rw [hCr]; unfold bbs_Cr bbs_A bbs_Z; positivity
  set τ := 24 * C with hτ
  set M1 := 12 * M with hM1
  have τ0 : 0 ≤ τ := by positivity
  have M10 : 0 ≤ M1 := by positivity
  have q : 0 < 1 - 2 * κ := by linarith
  set a := (R + 1) / (1 - 2 * κ) with ha
  have a0 : 0 < a := by positivity
  have aq : a * (1 - 2 * κ) = R + 1 := div_mul_cancel₀ _ q.ne'
  have Ra : R ≤ a := by rw [ha, le_div_iff₀ q]; nlinarith
  set H1 := C + (2 / cc + N + 2) * (T * (C * (2 + C)) + M) + (Λ * γ * B * C ^ 2 + T * C + T * (C * (2 + C)) +
      T * (C ^ 2 + (2 / cc + N + 2) * (T * (C * (2 + C)) + M)) + M) with hH1
  have H10 : 0 ≤ H1 := by positivity
  set C0 := bbs_C0 Λ γ B cc N T with hC0
  set C3 := bbs_C3 Λ γ B T with hC3
  have p0 : 0 ≤ C0 := by rw [hC0]; unfold bbs_C0 bbs_A bbs_Cy bbs_Cx bbs_Z; positivity
  have p3 : 0 ≤ C3 := by rw [hC3]; unfold bbs_C3; positivity
  set Hs := 1 + 2 * C0 * ((M1 + τ) * a + 1) + C0 * ((M1 + τ) + 2) / 1 with hHs
  have Hs0 : 0 ≤ Hs := by positivity
  set H := Hs + (8 * H1 + Cr * τ) with hH
  have E1 := bbs_small (B := B) (H := H) p0 p3 a0 hκ (add_nonneg M10 τ0) hR (by rw [aq]; linarith) one_pos le_rfl (by rw [hH, hHs]; have : 0 ≤ 8 * H1 + Cr * τ := (by positivity); linarith)
  have E2 := bbs_small2 (C0 := C0) (C3 := C3) (B := B) (cs := flow_cs cc N) (a := a) (H := H) (M := M1) hκ1
  have ide : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have E3 := ide.eventually (gt_mem_nhds (Real.exp_pos (-4)))
  have E4 := (ide.const_mul B).eventually (gt_mem_nhds (show B * 0 < 1 / 2 by norm_num))
  have E5 := ((ide.const_mul B).const_mul γ).eventually (gt_mem_nhds (show γ * (B * 0) < 1 / 2 by norm_num))
  have E6 := (ide.const_mul (Cr * τ)).eventually (gt_mem_nhds (show Cr * τ * 0 < min e (1 / 2) by rw [mul_zero]; exact lt_min he (by norm_num)))
  obtain ⟨xs, xs0, hxs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((((E1.and E2).and (E3.and E4)).and E5).and E6)
  have xs0 : (0 : ℝ) < xs := xs0
  refine ⟨min (xs / 2) (min (1 / (4 * (C + 1))) (1 / (6 * (Cr + 1)))), lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩
  intro lam l0 l1 c cΛ cγ A1 hθ hη hξ hπ g g' U U' s s' hk
  have l2 : lam ≤ xs / 2 := l1.trans (min_le_left _ _)
  have l3 : C * lam ≤ 1 / 4 := by
    have := l1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have l4 : 3 * Cr * lam ≤ 1 / 2 := by
    have := l1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have start : ∀ {g U}, crL_Seq c C M lam g U → 9 / 16 * lam ≤ g 0 ∧ g 0 ≤ 2 * lam := fun {g U} s => by
    have z := abs_le.1 (s.st.2.2.trans l3)
    rw [s.st.2.1]
    exact crL_st l0 z.1 z.2
  have prop : ∀ {g U}, crL_Seq c C M lam g U → g 0 ∈ Set.Ioc 0 xs := fun {g U} s => by
    obtain ⟨u, v⟩ := start s; exact ⟨by linarith, by linarith⟩
  obtain ⟨⟨⟨⟨sm, sm2⟩, s3, s4⟩, s5⟩, s6⟩ := hxs (prop s)
  obtain ⟨⟨⟨-, s3', s4'⟩, s5'⟩, -⟩ := hxs (prop s')
  subst cΛ cγ
  have sm := crL_small p0 M10 τ0 (prop s).1.le sm
  obtain ⟨zb, mb, h⟩ := crL_ref_ex A1 hT hθ hη hξ hπ hΛ hγ s.rc (prop s).1 s3.le s4.le s5.le
  obtain ⟨zb', mb', h'⟩ := crL_ref_ex A1 hT hθ hη hξ hπ hΛ hγ s'.rc (prop s').1 s3'.le s4'.le s5'.le
  have gp := bbs_gp h
  have g01 := (prop s).1
  obtain ⟨b1, b2⟩ := start s
  obtain ⟨b1', b2'⟩ := start s'
  -- the two starts
  set δ := |(U 0).2.1 - (U' 0).2.1| with hδ
  have δ0 : 0 ≤ δ := abs_nonneg _
  have t1 : |g' 0 - g 0| ≤ 3 * lam * δ := by
    have z := abs_le.1 (s.st.2.2.trans l3)
    have z' := abs_le.1 (s'.st.2.2.trans l3)
    rw [s.st.2.1, s'.st.2.1, show lam * (1 + (U' 0).2.1) ^ 2 - lam * (1 + (U 0).2.1) ^ 2 =
      lam * (-(2 + (U 0).2.1 + (U' 0).2.1) * ((U 0).2.1 - (U' 0).2.1)) by ring, abs_mul, abs_mul, abs_of_pos l0, abs_neg]
    have : |2 + (U 0).2.1 + (U' 0).2.1| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ lam * (3 * δ) := by gcongr
      _ = _ := by ring
  set τ' := 3 * lam * δ / g 0 ^ 2 with hτ'
  have τ'0 : 0 ≤ τ' := by positivity
  have t2 : |g' 0 - g 0| ≤ τ' * g 0 ^ 2 := by rw [hτ', div_mul_cancel₀ _ (by positivity)]; exact t1
  have t3 : τ' ≤ τ := by
    rw [hτ', div_le_iff₀ (by positivity)]
    have : δ ≤ 2 * (C * lam) := by
      refine (abs_sub _ _).trans ?_
      linarith [s.st.2.2, s'.st.2.2]
    have g2 : (9 / 16 * lam) ^ 2 ≤ g 0 ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
    calc 3 * lam * δ ≤ 3 * lam * (2 * (C * lam)) := by gcongr
      _ = 6 * C * lam ^ 2 := by ring
      _ ≤ 24 * C * (9 / 16 * lam) ^ 2 := by nlinarith [mul_nonneg hC (sq_nonneg lam)]
      _ ≤ τ * g 0 ^ 2 := by rw [hτ]; gcongr
  have cmp := bbs_ref_cmp h sm hR sm2 h' (τ' := τ') t2 t3
  simp only [flow_chi_top, one_mul] at cmp
  set E := Cr * τ * g 0 with hE
  have E0 : 0 ≤ E := by positivity
  have Ee : E ≤ e := s6.le.trans (min_le_left _ _)
  have Eh : E ≤ 1 / 2 := s6.le.trans (min_le_right _ _)
  have gn : ∀ j, |g' j - g j| ≤ E * g j := fun j => by
    refine (cmp j).1.trans ?_
    have := flow_g_anti h.rc (Nat.zero_le j)
    have p := (gp j).le
    calc _ ≤ Cr * τ * g j ^ 2 := by gcongr
      _ = Cr * τ * g j * g j := by ring
      _ ≤ E * g j := by rw [hE]; gcongr
  obtain ⟨k, k0, kn, kR, kL, rL⟩ := hk fun j => ⟨gp j, (gn j).trans (mul_le_mul_of_nonneg_right Ee (gp j).le)⟩
  -- the domains
  have wp := fun j => (bbs_w_pos h j).le
  have d1 := crL_apri h hC hM s.a1 s.a2 s.a3 s.r
  have d2 := crL_apri h' hC hM s'.a1 s'.a2 s'.a3 s'.r
  have H1H : H1 ≤ H := by
    have : 0 ≤ Cr * τ := by positivity
    rw [hH]; linarith
  have dU : bbs_VDom ⊤ g zb mb H U := fun j => by
    obtain ⟨i1, i2, i3⟩ := d1 j
    simp only [flow_chi_top, one_mul] at i2 i3 ⊢
    exact ⟨i1.trans (mul_le_mul_of_nonneg_right H1H (wp j)), i2.trans (mul_le_mul_of_nonneg_right H1H (wp j)), i3.trans (mul_le_mul_of_nonneg_right H1H (wp j))⟩
  have dU' : bbs_VDom ⊤ g zb mb H U' := fun j => by
    obtain ⟨i1, i2, i3⟩ := d2 j
    obtain ⟨c1, c2, c3⟩ := cmp j
    simp only [flow_chi_top, one_mul] at i2 i3 ⊢
    have wc : bbs_w g' j ≤ (1 + 7 * E) * bbs_w g j := bbs_w_cmp (gp j) (by linarith [bbs_lg h j]) E0 Eh (gn j)
    have gw := bbs_g2_le_w h j
    have tri : ∀ {x y z : ℝ}, |x - y| ≤ H1 * bbs_w g' j → |y - z| ≤ Cr * τ' * g j ^ 2 → |x - z| ≤ H * bbs_w g j := fun {x y z} q1 q2 => by
      have w0 := wp j
      calc |x - z| ≤ |x - y| + |y - z| := abs_sub_le _ _ _
        _ ≤ H1 * ((1 + 7 * E) * bbs_w g j) + Cr * τ * bbs_w g j := add_le_add (q1.trans (by gcongr)) (q2.trans (by gcongr))
        _ ≤ H1 * (8 * bbs_w g j) + Cr * τ * bbs_w g j := by gcongr; linarith
        _ = (8 * H1 + Cr * τ) * bbs_w g j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hH]; linarith) w0
    exact ⟨tri i1 c1, tri i2 c2, tri i3 c3⟩
  have MM : M ≤ M1 := by rw [hM1]; linarith
  have up := bbs_u_pos h
  have res := crL_ref h sm sm2 Ra k0 kn kR
    (fun j => (kL j).trans (by gcongr; exact mul_nonneg (flow_chi_pos ⊤ _).le (sq_nonneg _)))
    (fun j => (s.r j).trans (by have := (up (j + 1)).le; gcongr; rw [hM1]; linarith))
    (fun j => (s'.r j).trans (by
      have p := (gp (j + 1)).le
      have p' := (bbs_gp h' (j + 1)).le
      have a := (abs_le.1 (gn (j + 1))).2
      have b : g' (j + 1) ≤ 3 / 2 * g (j + 1) := by nlinarith
      have : g' (j + 1) ^ 3 ≤ (3 / 2 * g (j + 1)) ^ 3 := pow_le_pow_left₀ p' b 3
      have p3 : 0 ≤ g (j + 1) ^ 3 := by positivity
      simp only [bbs_u, flow_chi_top, one_mul, hM1]
      calc _ ≤ M * (3 / 2 * g (j + 1)) ^ 3 := by gcongr
        _ = M * (27 / 8 * g (j + 1) ^ 3) := by ring
        _ ≤ M * (4 * g (j + 1) ^ 3) := by gcongr; norm_num
        _ = _ := by ring))
    (fun j => (rL j).trans (add_le_add (mul_le_mul_of_nonneg_right MM (kn j)) (by gcongr; exact mul_nonneg (flow_chi_pos ⊤ _).le (sq_nonneg _))))
    dU dU' (t := g' 0 - g 0) (τ' := τ') s.st.1 (by rw [s'.st.1]; ring) t2
  have fin : Cr * τ' * g 0 ^ 2 = 3 * Cr * lam * δ := by rw [hτ']; field_simp
  change _ ≤ Cr * τ' * g 0 ^ 2 ∧ _ ≤ Cr * τ' * g 0 ^ 2 ∧ _ ≤ Cr * τ' * g 0 ^ 2 at res
  rw [fin] at res
  have δz : δ = 0 := by
    have := res.2.1
    change δ ≤ _ at this
    nlinarith
  rw [δz, mul_zero] at res
  have z : ∀ {x y : ℝ}, |x - y| ≤ 0 → x = y := fun h => sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))
  exact Prod.ext (z res.1) (Prod.ext (z res.2.1) (z res.2.2))
end Rg
