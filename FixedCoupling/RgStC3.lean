import FixedCoupling.RgStC2
import FixedCoupling.RgStSane
/-!
# Package 3, part 3: bounds of the coefficients of `Loc`; Specs 3d (from 1j) and 3j
* `stC_lvl0`: a statement with a constant that depends on `P` only is of level 0.
* `stC_coef`, `stC_coef_c`: coefficients of `Loc` on a chart, real and complex functions.
* `stC_nv_le`: `‖V‖_h ≤ K` from bounds of the coefficients. `stC_LocX_nv`: first half of 3d.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

theorem stC_lvl0 {Φ : st_Env → ℝ → Prop} (H : ∀ P, 3 ≤ P → ∃ C : ℝ, 1 ≤ C ∧ ∀ E : st_Env, E.Ok → E.q.P = P → Φ E C) : st_lvl0 Φ := by
  intro P Nc k₀
  by_cases hP : 3 ≤ P
  · obtain ⟨C, hC, H⟩ := H P hP
    exact ⟨1, one_pos, fun κ _ => ⟨C, hC, 0, fun L _ l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos, fun E hE =>
      H E hE.1 (by rw [hE.2.1])⟩⟩⟩⟩⟩
  · exact ⟨1, one_pos, fun κ _ => ⟨1, le_rfl, 0, fun L _ l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos, fun E hE =>
      absurd (by have := hE.1.hP; rwa [hE.2.1] at this) hP⟩⟩⟩⟩⟩

theorem stC_coef {P : ℕ} (_hP : 2 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : ℕ) [NeZero M] (h R : ℝ≥0), h ≠ 0 → 1 ≤ R → (4 * C0 + 10) * R ≤ M →
    ∀ (Y X : Finset (sY_Site 4)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (norm_Site 4 M → ℝ) → ℝ, ContDiff ℝ ∞ F → norm_Dep F (con_pi '' (Y : Set (sY_Site 4))) →
    ∀ (S : sY_Idx 4) (N : ℝ), 0 ≤ N → norm_T (norm_Phi h R P) F 0 ≤ ENNReal.ofReal N →
      |sY_loc X (con_FZ Y F) S| * X.card * (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S ≤ C * N := by
  obtain ⟨C1, hC1, H1⟩ := sY_loc_bound 4 P C0
  obtain ⟨B, hB, H2⟩ := con_ext 4 P hC0
  refine ⟨C1 * B ^ 4, one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hB), ?_⟩
  intro M _ h R hh hR hM Y X hnear h0 hgeo F hF hdep S N hN hT
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hh0 : (0 : ℝ) < h := by positivity
  have hCR : 0 ≤ C0 * R := by positivity
  have hinj := con_inj (M := M) (sY_bar X) hgeo (by nlinarith)
  set n := sY_deg S with hn
  have hA : norm_A (norm_Phi h R P) F n 0 ≤ ENNReal.ofReal N := (ENNReal.le_tsum n).trans hT
  have hD : norm_D (norm_Phi h R P) F n 0 ≠ ⊤ := by
    rw [norm_D_eq]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hA.trans_lt ENNReal.ofReal_lt_top).ne
  have hDN : (norm_D (norm_Phi h R P) F n 0).toReal ≤ n.factorial * N := by
    rw [norm_D_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal hN hA
  have hbd : sY_Bd P h R n (con_FZ Y F) (B ^ n * N) := by
    intro f A hf
    have hA : ∀ i, 0 ≤ A i := fun i => sY_nm_nonneg hh0 (hf i)
    choose g hg eg using fun i => H2 M h R hh hR (by linarith) (sY_bar X) (f i) (A i) (hA i)
      (fun l hl x _ => hf i l hl x)
    rw [con_FZ_diff hF, con_dir hF hdep _ g fun i y hy => by
      rw [con_push_apply hinj _ hy, eg i y (hgeo y hy)]]
    have := norm_apply_le _ F 0 hD g (fun i => B * A i) hg
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at this
    have hf0 : (0 : ℝ) < n.factorial := by positivity
    have hp : 0 ≤ B ^ n * ∏ i, A i := mul_nonneg (by positivity) (prod_nonneg fun i _ => hA i)
    calc _ ≤ (n.factorial : ℝ)⁻¹ * ((B ^ n * ∏ i, A i) * (n.factorial * N)) := by
          gcongr; exact this.trans (mul_le_mul_of_nonneg_left hDN hp)
      _ = _ := by field_simp
  refine (H1 h R hh0 (by linarith) Y X hnear h0 hgeo _ ((con_FZ_contDiff hF).of_le (con_le 4)) S _ (by positivity) hbd).trans ?_
  have : B ^ n ≤ B ^ 4 := pow_le_pow_right₀ hB (by rw [hn]; cases S <;> simp [sY_deg])
  rw [mul_assoc]; gcongr

section
variable {L N j : ℕ} [NeZero L] {Y X : Finset (sY_Site 4)}
/-- The same for complex functions on the torus of side `L^N`. -/
theorem stC_coef_c {P : ℕ} (hP : 2 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (L N : ℕ) [NeZero L] (h R : ℝ≥0), h ≠ 0 → 1 ≤ R → (4 * C0 + 10) * R ≤ (L ^ N : ℕ) →
    ∀ (Y X : Finset (sY_Site 4)) (z : norm_Site 4 (L ^ N)), stC_Ch (L ^ N) Y X z →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : st_Fn L N, st_Reg F (con_pi '' (Y : Set (sY_Site 4))) →
    ∀ (S : sY_Idx 4) (N' : ℝ), 0 ≤ N' → norm_T (norm_Phi h R P) F 0 ≤ ENNReal.ofReal N' →
      ‖st_loc z (stC_im _ X) F S‖ * (X.card * (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S) ≤ C * N' := by
  obtain ⟨C, hC, H⟩ := stC_coef hP hC0
  refine ⟨2 * C, by linarith, ?_⟩
  intro L N _ h R hh hR hM Y X z hc hgeo F hF S N' hN hT
  obtain ⟨a1, -, a3⟩ := stC_re_reg hF
  obtain ⟨b1, -, b3⟩ := stC_im_reg hF
  have h1 := H _ h R hh hR hM Y X hc.near hc.ne hgeo _ a1 a3 S N' hN
    ((con_T_clm _ Complex.reCLM (fun a => by simpa using Complex.abs_re_le_norm a) hF.smooth _).trans hT)
  have h2 := H _ h R hh hR hM Y X hc.near hc.ne hgeo _ b1 b3 S N' hN
    ((con_T_clm _ Complex.imCLM (fun a => by simpa using Complex.abs_im_le_norm a) hF.smooth _).trans hT)
  rw [stC_loc_cplx hc hF]
  have h3 : ‖((sY_loc X (con_FZ Y (stC_re F)) S : ℝ) : ℂ) + (sY_loc X (con_FZ Y (stC_imp F)) S : ℝ) * Complex.I‖ ≤
      |sY_loc X (con_FZ Y (stC_re F)) S| + |sY_loc X (con_FZ Y (stC_imp F)) S| := by
    refine (norm_add_le _ _).trans ?_
    simp
  have h4 : 0 ≤ (X.card * (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S) := by positivity
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h3 h4
    _ = |sY_loc X (con_FZ Y (stC_re F)) S| * X.card * (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S +
        |sY_loc X (con_FZ Y (stC_imp F)) S| * X.card * (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S := by ring
    _ ≤ _ := by linarith

theorem stC_nv_le {h K : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) {V : st_Pot L N} (H : ∀ x S, st_w L j h S * ‖V x S‖ ≤ K) : st_nV j h V ≤ K := by
  unfold st_nV
  refine (pi_norm_le_iff_of_nonneg hK).2 fun x => (pi_norm_le_iff_of_nonneg hK).2 fun S => ?_
  have : 0 ≤ st_w L j h S := by unfold st_w st_fac; cases S <;> simp only <;> positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this]; exact H x S
theorem stC_nv_ge {h : ℝ} (hh : 0 ≤ h) (V : st_Pot L N) (x S) : st_w L j h S * ‖V x S‖ ≤ st_nV j h V := by
  have : 0 ≤ st_w L j h S := by unfold st_w st_fac; cases S <;> simp only <;> positivity
  have h1 := (norm_le_pi_norm (fun S => (st_w L j h S : ℂ) * V x S) S).trans (norm_le_pi_norm (fun x S => (st_w L j h S : ℂ) * V x S) x)
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg this] at h1
theorem stC_nv_nonneg (h : ℝ) (V : st_Pot L N) : 0 ≤ st_nV j h V := norm_nonneg _
theorem stC_fac_le (S : sY_Idx 4) : 1 ≤ st_fac S ∧ st_fac S ≤ 4 := by cases S <;> simp only [st_fac] <;> norm_num

theorem stC_card_ge (hj : j ≤ N) {X : Finset (st_Blk L N j)} (hX : X.Nonempty) : (L ^ j) ^ 4 ≤ (st_sites X).card := by
  obtain ⟨b, hb⟩ := hX
  have h1 := sob_blk_card hj ((st_e L N j).symm b)
  rw [← st_bl_eq] at h1
  rw [← h1]
  refine card_le_card fun x hx => ?_
  rw [st_mem_bl hj] at hx
  simp [st_sites, hx, hb]
end

/-- The first half of 3d: the norm of `Loc_X F` as a potential, for all `h > 0`. -/
theorem stC_LocX_nv {P : ℕ} (hP : 2 ≤ P) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L N j : ℕ) [NeZero L], j ≤ N → 194 ≤ L ^ (N - j) → ∀ h : ℝ≥0, 0 < h →
    ∀ X : Finset (st_Blk L N j), Small (st_G L N j) X → ∀ F : st_Fn L N, st_Germ F (st_sq X) →
    ∀ M : ℝ, 0 ≤ M → norm_T (norm_Phi h ((L ^ j : ℕ) : ℝ≥0) P) F 0 ≤ ENNReal.ofReal M → st_nV j h (st_LocX X F) ≤ C * M := by
  obtain ⟨C, hC, H⟩ := stC_coef_c hP (C0 := 46) (by norm_num)
  refine ⟨4 * C, by linarith, ?_⟩
  intro L N j _ hj hn h hh X hX F hF M hM hT
  have hL : 0 < L ^ j := pow_pos (NeZero.pos L) j
  refine stC_nv_le (by positivity) h.2 fun x S => ?_
  unfold st_LocX
  split_ifs with hx
  swap; · simp; positivity
  obtain ⟨F', hF', e⟩ := st_Germ_ext hF
  obtain ⟨Y, X1, g⟩ := stC_geo hj hX
  have hch := g.ch hj hn (stC_base_mem (stC_sites_ne g))
  rw [← g.hY] at hF'
  rw [← st_T_germ _ e] at hT
  have h1 := H L N h ((L ^ j : ℕ) : ℝ≥0) hh.ne' (by exact_mod_cast hL) (by have := stC_big hj hn; exact_mod_cast this) Y X1 _ hch
    (by have := g.bar; exact_mod_cast this) F' hF' S M hM hT
  rw [g.im, stC_loc_germ e, ← hch.card, g.im] at h1
  have h2 : ((L : ℝ) ^ j) ^ 4 ≤ (st_sites X).card := by exact_mod_cast stC_card_ge hj ⟨_, hx⟩
  have h3 := (stC_fac_le S).2
  have h4 := (stC_fac_le S).1
  have h5 : (L : ℝ) ^ (4 * j) = ((L : ℝ) ^ j) ^ 4 := by rw [← pow_mul, mul_comm]
  push_cast at h1
  set n := ‖st_loc (st_base X) (st_sites X) F S‖
  calc st_w L j h S * n = st_fac S * ((L : ℝ) ^ j) ^ 4 * (n * ((h : ℝ) ^ sY_deg S / ((L : ℝ) ^ j) ^ sY_dif S)) := by
        rw [st_w, h5]; ring
    _ ≤ 4 * (st_sites X).card * (n * ((h : ℝ) ^ sY_deg S / ((L : ℝ) ^ j) ^ sY_dif S)) := by gcongr
    _ = 4 * (n * ((st_sites X).card * (h : ℝ) ^ sY_deg S / ((L : ℝ) ^ j) ^ sY_dif S)) := by ring
    _ ≤ _ := by linarith

theorem st_3d (h1j : Spec1j) : Spec3d := by
  have h0 : st_lvl0 fun E C => ∀ (s : Bool) (X : Finset E.Bk), Small E.G X → ∀ F : E.Fn, st_Germ F (st_sq X) →
      ∀ M : ℝ, 0 ≤ M → E.T' s F 0 ≤ ENNReal.ofReal M → E.nv s (st_LocX X F) ≤ C * M := by
    refine stC_lvl0 fun P hP => ?_
    obtain ⟨C, hC, H⟩ := stC_LocX_nv (by omega : 2 ≤ P)
    refine ⟨C, hC, fun E hE e s X hX F hF M hM hT => ?_⟩
    obtain ⟨hj, hn, -⟩ := stC_ok hE
    exact H E.L E.N E.j hj hn _ (st_H_pos hE s).1 X hX F hF M hM (by rw [← e]; exact hT)
  refine st_lvl0_mono (fun C => C ^ 2) (fun C hC => one_le_pow₀ hC) ?_ (st_lvl0_and h0 h1j)
  rintro E hE C hC ⟨⟨C₁, c1, c1', F1⟩, C₂, c2, c2', F2⟩ s X hX F hF M hM hT
  have h1 := F1 s X hX F hF M hM hT
  have h2 : C₁ * M ≤ C ^ 2 * M := by gcongr; nlinarith
  refine ⟨h1.trans h2, fun b _ φ => (((F2 s).2 (st_LocX X F) φ).2.2.1 b).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h3 : 0 ≤ E.ph s (st_nb 15 b) φ := apply_nonneg _ _
  have h4 : 0 ≤ E.nv s (st_LocX X F) := norm_nonneg _
  calc _ ≤ C * (C₁ * M) * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := by gcongr
    _ ≤ C * (C * M) * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := by gcongr
    _ = _ := by ring
end Rg
