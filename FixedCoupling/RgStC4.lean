import FixedCoupling.RgStC2
/-!
# Package 3, part 4: the kernel of `Loc` is an ideal; Specs 3b, 3c (from 2e)
* `stC_Null F Y`: the lifts of real and imaginary part pair to zero with all test polynomials. `stC_loc_null`: equivalent to `Loc = 0`, on every chart with this `Y`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

section
variable {L N j : ℕ} [NeZero L] {Y X : Finset (sY_Site 4)} {z : norm_Site 4 (L ^ N)}
/-- The lifts of real and imaginary part pair to zero. -/
def stC_Null (Y : Finset (sY_Site 4)) (F : st_Fn L N) : Prop := sY_Null (con_FZ Y (stC_re F)) ∧ sY_Null (con_FZ Y (stC_imp F))

theorem stC_FZ_reg {F : st_Fld L N → ℝ} (h : ContDiff ℝ ∞ F ∧ (∀ φ, F (-φ) = F φ) ∧ norm_Dep F (con_pi '' (Y : Set (sY_Site 4)))) :
    ContDiff ℝ 4 (con_FZ Y F) ∧ ∀ φ, con_FZ Y F (-φ) = con_FZ Y F φ :=
  ⟨(con_FZ_contDiff h.1).of_le (con_le 4), con_FZ_even h.2.1⟩
theorem stC_loc_null (h : stC_Ch (L ^ N) Y X z) {F : st_Fn L N} (hF : st_Reg F (con_pi '' (Y : Set (sY_Site 4)))) :
    st_loc z (stC_im _ X) F = 0 ↔ stC_Null Y F := by
  obtain ⟨a1, a2⟩ := stC_FZ_reg (stC_re_reg hF)
  obtain ⟨b1, b2⟩ := stC_FZ_reg (stC_im_reg hF)
  rw [stC_Null, ← sY_loc_null h.near h.ne a1 a2, ← sY_loc_null h.near h.ne b1 b2]
  constructor
  · intro e
    have : ∀ S, sY_loc X (con_FZ Y (stC_re F)) S = 0 ∧ sY_loc X (con_FZ Y (stC_imp F)) S = 0 := fun S => by
      have := congrFun e S
      rw [stC_loc_cplx h hF] at this
      exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
    exact ⟨funext fun S => (this S).1, funext fun S => (this S).2⟩
  · rintro ⟨e1, e2⟩
    funext S; rw [stC_loc_cplx h hF, e1, e2]; simp

theorem stC_null_mul (h : stC_Ch (L ^ N) Y X z) {F G : st_Fn L N} (hF : st_Reg F (con_pi '' (Y : Set (sY_Site 4))))
    (hG : st_Reg G (con_pi '' (Y : Set (sY_Site 4)))) (h0 : stC_Null Y F) : st_loc z (stC_im _ X) (F * G) = 0 := by
  have hFG : st_Reg (F * G) (con_pi '' (Y : Set (sY_Site 4))) := ⟨hF.smooth.mul hG.smooth, fun φ => by simp [hF.even φ, hG.even φ],
    fun φ ψ h => by simp [hF.dep φ ψ h, hG.dep φ ψ h]⟩
  obtain ⟨a1, a2⟩ := stC_FZ_reg (stC_re_reg hF)
  obtain ⟨b1, b2⟩ := stC_FZ_reg (stC_im_reg hF)
  obtain ⟨c1, c2⟩ := stC_FZ_reg (stC_re_reg hG)
  obtain ⟨d1, d2⟩ := stC_FZ_reg (stC_im_reg hG)
  have key : ∀ (F1 F2 G1 G2 : (Y → ℝ) → ℝ), ContDiff ℝ 4 F1 → ContDiff ℝ 4 F2 → ContDiff ℝ 4 G1 → ContDiff ℝ 4 G2 → sY_Null F1 → sY_Null F2 →
      sY_Null (F1 * G1 + F2 * G2) := by
    intro F1 F2 G1 G2 k1 k2 k3 k4 n1 n2
    have := sY_null_sum (univ : Finset (Fin 2)) ![F1 * G1, F2 * G2] (fun i _ => by fin_cases i; exacts [k1.mul k3, k2.mul k4])
      fun i _ => by fin_cases i; exacts [sY_null_mul k1 k3 n1, sY_null_mul k2 k4 n2]
    simpa [Fin.sum_univ_two] using this
  refine (stC_loc_null h hFG).2 ⟨?_, ?_⟩
  · have := key _ _ _ _ a1 b1 c1 d1.neg h0.1 h0.2
    refine (congrArg sY_Null ?_).mp this
    funext ψ; simp [con_FZ, stC_re, stC_imp, sub_eq_add_neg]
  · have := key _ _ _ _ a1 b1 d1 c1 h0.1 h0.2
    refine (congrArg sY_Null ?_).mp this
    funext ψ; simp [con_FZ, stC_re, stC_imp]

theorem stC_Germ_iff {F G : st_Fn L N} (e : F =ᶠ[𝓝 0] G) (z) (X : Finset (norm_Site 4 (L ^ N))) : st_loc z X F = 0 ↔ st_loc z X G = 0 := by
  rw [stC_loc_germ e]

theorem stC_loc_zero (z) (X : Finset (norm_Site 4 (L ^ N))) : st_loc z X (0 : st_Fn L N) = 0 := by
  have : ContDiffAt ℝ ∞ (0 : st_Fn L N) 0 := contDiffAt_const
  have h := stC_loc_lin (1 : ℂ) this this z X
  simpa using h
theorem stC_loc_smul {F : st_Fn L N} (a : ℂ) (hF : ContDiffAt ℝ ∞ F 0) (z X) : st_loc z X (a • F) = a • st_loc z X F := by
  have h := stC_loc_lin a hF (G := (0 : st_Fn L N)) contDiffAt_const z X
  rwa [stC_loc_zero, add_zero, add_zero] at h

/-- `Loc_x (1 - Loc_x) = 0`. -/
theorem stC_locx_oml (hL : 81 ≤ L) (hN : 0 < N) (x : norm_Site 4 (L ^ N)) {F : st_Fn L N} (hF : ContDiffAt ℝ ∞ F 0) : st_locx x (st_oml x F) = 0 := by
  obtain ⟨Y, x1, e1, -, n1, d1⟩ := stC_geo_pt (Nat.zero_le N) x
  have hb : 81 ≤ L ^ N := hL.trans (Nat.le_self_pow hN.ne' L)
  have hb' : (81 : ℝ) ≤ (L ^ N : ℕ) := by exact_mod_cast hb
  have hch : stC_Ch (L ^ N) Y {x1} x := e1 ▸ stC_ch_pt n1 d1 (by simp only [pow_zero, Nat.cast_one]; linarith) (by simp)
  have h1 := stC_loc_proj hch (st_locx x F)
  rw [stC_im_pt, e1] at h1
  have h2 : st_VX (fun _ => st_locx x F) {x} = st_Vx (fun _ => st_locx x F) x := by simp [st_VX]
  rw [h2] at h1
  have h3 := stC_loc_lin (-1 : ℂ) (stC_Vx_contDiff (fun _ => st_locx x F) x).contDiffAt hF x {x}
  rw [h1] at h3
  have h4 : st_oml x F = (-1 : ℂ) • st_Vx (fun _ => st_locx x F) x + F := by rw [st_oml]; funext φ; simp; ring
  rw [st_locx, h4, h3]; funext S; simp [st_locx]

theorem stC_half {O : st_Fn L N} (h : ContDiff ℝ ∞ ((1 / 2 : ℂ) • O)) : ContDiff ℝ ∞ O := by
  have h2 : ContDiff ℝ ∞ fun φ => (2 : ℂ) * ((1 / 2 : ℂ) • O) φ := contDiff_const.mul h
  have e : (fun φ => (2 : ℂ) * ((1 / 2 : ℂ) • O) φ) = O := by funext φ; simp
  rwa [e] at h2
theorem stC_half_oml (hL : 81 ≤ L) (hN : 0 < N) (x : norm_Site 4 (L ^ N)) (A : st_Fn L N) (h : ContDiff ℝ ∞ ((1 / 2 : ℂ) • st_oml x A)) :
    st_loc x {x} ((1 / 2 : ℂ) • st_oml x A) = 0 := by
  have hO : ContDiff ℝ ∞ (st_oml x A) := stC_half h
  have hA : ContDiff ℝ ∞ A := by
    have e : st_oml x A + st_Vx (fun _ => st_locx x A) x = A := by rw [st_oml, sub_add_cancel]
    rw [← e]; exact hO.add (stC_Vx_contDiff _ _)
  have h0 := stC_locx_oml hL hN x hA.contDiffAt
  rw [stC_loc_smul _ hO.contDiffAt]
  rw [st_locx] at h0; rw [h0, smul_zero]
end

theorem st_3b : Spec3b := by
  intro E hE X hX F G hF hG h0
  obtain ⟨hj, hn, -⟩ := stC_ok hE
  obtain ⟨F', hF', eF⟩ := st_Germ_ext hF
  obtain ⟨G', hG', eG⟩ := st_Germ_ext hG
  obtain ⟨Y, X1, g⟩ := stC_geo hj hX
  have hch := g.ch hj hn (stC_base_mem (stC_sites_ne g))
  rw [← g.hY] at hF' hG'
  rw [← stC_loc_germ (eF.mul eG), ← g.im]
  refine stC_null_mul hch hF' hG' ((stC_loc_null hch hF').1 ?_)
  rw [g.im, stC_loc_germ eF, h0]

theorem st_3c (h2e : Spec2e) : Spec3c := by
  intro E hE X hX
  obtain ⟨hj, hn, h81⟩ := stC_ok hE
  constructor
  · intro A A' x hx
    obtain ⟨-, -, hR, -⟩ := h2e E hE A A' x
    obtain ⟨Y, X1, g⟩ := stC_geo hj hX
    have hch := g.ch hj hn (stC_base_mem (stC_sites_ne g))
    have hR' : st_Reg (st_Wb E.w A A' x) (con_pi '' (Y : Set (sY_Site 4))) := by
      refine ⟨hR.smooth, hR.even, fun φ ψ h => hR.dep φ ψ fun y hy => h y ?_⟩
      rw [g.hY]; exact ⟨st_bk E.j x, (mem_filter.1 hx).2, hy⟩
    rw [← g.im]
    refine (stC_loc_null hch hR').2 ?_
    have h1 : x ∈ con_pi '' (X1 : Set (sY_Site 4)) := by rw [g.hX]; exact hx
    obtain ⟨x1, hx1, e1⟩ := h1
    have hr0 : (0 : ℝ) < (E.L ^ E.j : ℕ) := by exact_mod_cast pow_pos (NeZero.pos E.L) E.j
    have hc1 : stC_Ch (E.L ^ E.N) Y {x1} (con_pi x1) := stC_ch_mk (fun x hx => by rw [mem_singleton.1 hx]; exact g.near _ hx1)
      (fun y hy x hx i => by rw [mem_singleton.1 hx]; exact g.dist y hy _ hx1 i) (by have := stC_big hj hn; linarith) (mem_singleton_self _)
    refine (stC_loc_null hc1 hR').1 ?_
    rw [stC_im_pt, e1]
    exact stC_half_oml (by omega) (by have := hE.sc.hj; omega) x (st_FC E.w (st_Vx A x) (st_VX A' univ)) hR.smooth
  · intro F _ h0
    have h : ∀ k ≤ 4, ∀ f, st_pr k F f = 0 := fun k hk f => by simp [st_pr, h0 k hk]
    have h1 : F 0 = 0 := by
      have := congrArg (fun m => m 0) (h0 0 (by norm_num)); simpa using this
    funext S; cases S <;> simp [st_loc, h, h1]
end Rg
