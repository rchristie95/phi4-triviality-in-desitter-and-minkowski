import FixedCoupling.RgStC3
/-!
# Package 3, part 3b: `1 - Loc` for a site and for a polymer; Specs 3j, 3f, 3e
* `stC_LocC`: `V(X)` with the coefficients of `Loc_X F` is `con_LocC` of the chart. `stC_ratio`: `h₊/h ≤ 2/L`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

section
variable {L N : ℕ} [NeZero L] {Y X : Finset (sY_Site 4)} {z : norm_Site 4 (L ^ N)}
theorem stC_LocC (h : stC_Ch (L ^ N) Y X z) {F : st_Fn L N} (hF : st_Reg F (con_pi '' (Y : Set (sY_Site 4)))) :
    st_VX (fun _ => st_loc z (stC_im _ X) F) (stC_im _ X) = con_LocC Y X F := by
  funext φ
  have e : st_VX (fun _ => st_loc z (stC_im _ X) F) (stC_im _ X) φ = ∑ x ∈ X, ∑ S, st_loc z (stC_im _ X) F S * (sY_mon S (con_lift φ) x : ℂ) := by
    simp only [st_VX, Finset.sum_apply, st_Vx]; exact stC_VX_lift h _ φ
  rw [e, con_LocC, con_Loc, con_Loc]
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => by rw [stC_loc_cplx h hF]; ring

theorem stC_VX_single (V : st_Pot L N) (x) : st_VX V {x} = st_Vx V x := by simp [st_VX]
theorem stC_oml_eq {x1 : sY_Site 4} {x : norm_Site 4 (L ^ N)} (hx : con_pi x1 = x) (h : stC_Ch (L ^ N) Y {x1} x) {F : st_Fn L N}
    (hF : st_Reg F (con_pi '' (Y : Set (sY_Site 4)))) : st_oml x F = fun φ => F φ - con_LocC Y {x1} F φ := by
  have := stC_LocC h hF
  rw [stC_im_pt, hx, stC_VX_single] at this
  rw [← this]; rfl
end

theorem st_3j : Spec3j := by
  refine stC_lvl0 fun P hP => ?_
  obtain ⟨C1, hC1, H1⟩ := stC_coef_c (by omega : 2 ≤ P) (C0 := 16) (by norm_num)
  obtain ⟨C2, hC2, H2⟩ := con_Loc_norm 4 (by omega : 2 ≤ P) (C0 := 16) (by norm_num)
  refine ⟨4 * C1 + (1 + 2 * C2), by have : (0:ℝ) ≤ C2 := C2.2; linarith, fun E hE e i hi x F hF h hh M hM hT => ?_⟩
  have hiN : i + 1 ≤ E.N := by have := hE.sc.hj; omega
  have h81 := hE.sc.hL
  have hC20 : (0:ℝ) ≤ C2 := C2.2
  obtain ⟨Y, x1, e1, e2, n1, d1⟩ := stC_geo_pt (by omega : i ≤ E.N) x
  have hR : 0 < E.L ^ i := pow_pos (NeZero.pos E.L) i
  have hb : (81 : ℝ) * (E.L ^ i : ℕ) ≤ (E.L ^ E.N : ℕ) := by
    have : 81 * E.L ^ i ≤ E.L ^ E.N := (Nat.mul_le_mul_right _ h81).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hiN)
    exact_mod_cast this
  have hR' : (0 : ℝ) < (E.L ^ i : ℕ) := by exact_mod_cast hR
  have hch : stC_Ch (E.L ^ E.N) Y {x1} x := e1 ▸ stC_ch_pt n1 d1 (by linarith) hR
  have hF' := hF; rw [← e2] at hF'
  have hbig : (4 * 16 + 10 : ℝ) * ((E.L ^ i : ℕ) : ℝ≥0) ≤ (E.L ^ E.N : ℕ) := by push_cast at hb hR' ⊢; linarith
  have hgeo : ∀ y ∈ Y, ∀ k, |(y k : ℝ) - sY_bar {x1} k| ≤ 16 * (((E.L ^ i : ℕ) : ℝ≥0) : ℝ) := by
    simpa [sY_bar] using d1
  have hT' : norm_T (norm_Phi h ((E.L ^ i : ℕ) : ℝ≥0) P) F 0 ≤ ENNReal.ofReal M := by rw [← e]; exact hT
  constructor
  · intro S
    have := H1 E.L E.N h _ hh.ne' (by exact_mod_cast hR) hbig Y {x1} x hch hgeo F hF' S M hM hT'
    rw [stC_im_pt, e1] at this
    have h4 := (stC_fac_le S).2
    have h5 := (stC_fac_le S).1
    rw [st_locx]
    push_cast [card_singleton] at this
    calc st_fac S * (h : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ i) ^ sY_dif S * ‖st_loc x {x} F S‖
        = st_fac S * (‖st_loc x {x} F S‖ * (1 * (h : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ i) ^ sY_dif S)) := by ring
      _ ≤ 4 * (C1 * M) := by gcongr
      _ ≤ _ := by nlinarith
  · rw [stC_oml_eq e1 hch hF']
    obtain ⟨a1, -, a3⟩ := stC_re_reg hF'
    obtain ⟨b1, -, b3⟩ := stC_im_reg hF'
    have k1 := H2 (E.L ^ E.N) h _ hh.ne' (by exact_mod_cast hR) hbig Y {x1} hch.near hch.ne hgeo _ a1 a3
    have k2 := H2 (E.L ^ E.N) h _ hh.ne' (by exact_mod_cast hR) hbig Y {x1} hch.near hch.ne hgeo _ b1 b3
    have t1 := con_T_clm (norm_Phi h ((E.L ^ i : ℕ) : ℝ≥0) P) Complex.reCLM (fun a => by simpa using Complex.abs_re_le_norm a) hF.smooth 0
    have t2 := con_T_clm (norm_Phi h ((E.L ^ i : ℕ) : ℝ≥0) P) Complex.imCLM (fun a => by simpa using Complex.abs_im_le_norm a) hF.smooth 0
    have c1 := con_Loc_contDiff (M := E.L ^ E.N) (X := {x1}) hch.near (stC_re F)
    have c2 := con_Loc_contDiff (M := E.L ^ E.N) (X := {x1}) hch.near (stC_imp F)
    have s1 := con_T_clm (norm_Phi h ((E.L ^ i : ℕ) : ℝ≥0) P) Complex.ofRealCLM (fun a => by simp) c1 0
    have s2 := con_T_clm (norm_Phi h ((E.L ^ i : ℕ) : ℝ≥0) P) (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (fun a => by simp) c2 0
    have e3 : con_LocC Y {x1} F = fun φ => Complex.ofRealCLM (con_Loc Y {x1} (stC_re F) φ) +
        (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (con_Loc Y {x1} (stC_imp F) φ) := by
      funext φ; simp [con_LocC]; ring
    have cc1 := (Complex.ofRealCLM.contDiff (n := ∞)).comp c1
    have cc2 := ((Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff (n := ∞)).comp c2
    rw [e3]
    have hP' : st_Ph (L := E.L) E.q E.N i h = norm_Phi h ((E.L ^ i : ℕ) : ℝ≥0) P := by subst e; rfl
    rw [hP']
    refine (norm_sub_T_le _ hF.smooth (cc1.add cc2) 0).trans ((add_le_add hT' ((norm_T_add_le _ cc1 cc2 0).trans
      (add_le_add (s1.trans (k1.trans (mul_le_mul' le_rfl (t1.trans hT')))) (s2.trans (k2.trans (mul_le_mul' le_rfl (t2.trans hT'))))))).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC20, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem st_3f : Spec3f := by
  refine stC_lvl0 fun P hP => ?_
  obtain ⟨C, hC, H⟩ := con_T2_point 4 hP (C0 := 16) (by norm_num)
  refine ⟨max C 1, le_max_right _ _, fun E hE e i hi x F hF h h' hh hh' hθ => ?_⟩
  have hiN : i + 1 ≤ E.N := by have := hE.sc.hj; omega
  have h81 := hE.sc.hL
  have hL81 : (81 : ℝ) ≤ E.L := by exact_mod_cast h81
  obtain ⟨Y, x1, e1, e2, n1, d1⟩ := stC_geo_pt (by omega : i ≤ E.N) x
  have hR : 0 < E.L ^ i := pow_pos (NeZero.pos E.L) i
  have hb : (81 : ℝ) * (E.L ^ i : ℕ) ≤ (E.L ^ E.N : ℕ) := by
    have : 81 * E.L ^ i ≤ E.L ^ E.N := (Nat.mul_le_mul_right _ h81).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hiN)
    exact_mod_cast this
  have hR' : (0 : ℝ) < (E.L ^ i : ℕ) := by exact_mod_cast hR
  have hch : stC_Ch (E.L ^ E.N) Y {x1} x := e1 ▸ stC_ch_pt n1 d1 (by linarith) hR
  have hF' := hF; rw [← e2] at hF'
  have hbig : (4 * 16 + 10 : ℝ) * ((E.L ^ i : ℕ) : ℝ≥0) ≤ (E.L ^ E.N : ℕ) := by push_cast at hb hR' ⊢; linarith
  have := H (E.L ^ E.N) h h' ((E.L ^ i : ℕ) : ℝ≥0) (E.L : ℝ≥0) hh.ne' hh'.ne' (by exact_mod_cast hR) (by exact_mod_cast (by omega : 2 ≤ E.L))
    (by rw [div_le_iff₀ hh]; exact_mod_cast hθ) hbig Y x1 n1 (by simpa using d1) F hF.smooth hF.even hF'.dep 0
  rw [stC_oml_eq e1 hch hF']
  have hP' : ∀ k (a : ℝ≥0), st_Ph E.q E.N k a = norm_Phi a ((E.L ^ k : ℕ) : ℝ≥0) P := fun k a => by subst e; rfl
  have hs : ((E.L ^ (i + 1) : ℕ) : ℝ≥0) = (E.L : ℝ≥0) * ((E.L ^ i : ℕ) : ℝ≥0) := by push_cast; rw [pow_succ']
  rw [hP', hP', hs]
  refine this.trans ?_
  rw [map_zero, ENNReal.ofReal_zero, add_zero, one_pow, mul_one, inv_pow]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by rw [NNReal.coe_natCast]; gcongr; exact le_max_left _ _)) (iSup₂_le fun t _ => by rw [smul_zero])

theorem stC_ratio {E : st_Env} (hE : E.Ok) (s : Bool) : E.Hp s / E.H s ≤ 2 / E.L := by
  obtain ⟨h1, h2⟩ := st_H_pos hE s
  have hL : (0 : ℝ) < E.L := by have := hE.sc.hL; exact_mod_cast (by omega : 0 < E.L)
  have hL' : (0 : ℝ≥0) < E.L := by exact_mod_cast hL
  rw [div_le_iff₀ h1]
  cases s
  · simp only [st_Env.H, st_Env.Hp, mom_l, Bool.false_eq_true, ite_false]
    have : E.q.l₀ / (E.L : ℝ≥0) ^ (E.j + 1) = 1 / E.L * (E.q.l₀ / (E.L : ℝ≥0) ^ E.j) := by rw [pow_succ]; field_simp
    rw [this]; gcongr; norm_num
  · have hg := hE.g0
    have hgp : 0 < E.gp := by linarith [hE.gp0]
    have hk := hE.k0
    have k : E.gp ^ (-1 / 4 : ℝ) ≤ 2 * E.g ^ (-1 / 4 : ℝ) := by
      calc E.gp ^ (-1 / 4 : ℝ) ≤ (E.g / 2) ^ (-1 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hE.gp0 (by norm_num)
        _ = E.g ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow hg.le zero_le_two, show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg zero_le_two, div_inv_eq_mul]
        _ ≤ E.g ^ (-1 / 4 : ℝ) * 2 := by
          gcongr
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        _ = _ := by ring
    rw [← NNReal.coe_le_coe]
    simp only [st_Env.H, st_Env.Hp, st_h, ite_true]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), pow_succ]
    calc _ ≤ E.q.k₀ * (2 * E.g ^ (-1 / 4 : ℝ)) * ((E.L : ℝ) ^ E.j * E.L)⁻¹ := by gcongr
      _ = _ := by field_simp

theorem st_3e : Spec3e := by
  refine stC_lvl0 fun P hP => ?_
  obtain ⟨C, hC, H⟩ := con_T2_complex 4 hP (C0 := 46) (by norm_num)
  refine ⟨max C 1, le_max_right _ _, fun E hE e s X hX F hF φ => ?_⟩
  obtain ⟨hj, hn, h81⟩ := stC_ok hE
  obtain ⟨h1, h2⟩ := st_H_pos hE s
  have hR : 0 < E.L ^ E.j := pow_pos (NeZero.pos E.L) _
  obtain ⟨Y, X1, g⟩ := stC_geo hj hX
  have hch := g.ch hj hn (stC_base_mem (stC_sites_ne g))
  have hF' := hF; rw [← g.hY] at hF'
  have := H (E.L ^ E.N) (E.H s) (E.Hp s) ((E.L ^ E.j : ℕ) : ℝ≥0) (E.L : ℝ≥0) h1.ne' h2.ne' (by exact_mod_cast hR) (by exact_mod_cast (by omega : 2 ≤ E.L))
    (stC_ratio hE s) (by have := stC_big hj hn; exact_mod_cast this) Y X1 hch.near hch.ne (by have := g.bar; exact_mod_cast this) F hF.smooth hF.even hF'.dep φ
  have e1 := stC_LocC hch hF'
  rw [g.im] at e1
  have e2 : st_VX (st_LocX X F) (st_sites X) = con_LocC Y X1 F := by
    rw [← e1]; refine sum_congr rfl fun x hx => ?_
    funext ψ; simp only [st_Vx, st_LocX, (mem_filter.1 hx).2, ite_true]
  have hs : ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) = (E.L : ℝ≥0) * ((E.L ^ E.j : ℕ) : ℝ≥0) := by push_cast; rw [pow_succ']
  rw [← hs, g.hY] at this
  have e3 : E.Tp s (F - st_VX (st_LocX X F) (st_sites X)) φ = norm_T (norm_Phi (E.Hp s) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) P) (fun ψ => F ψ - con_LocC Y X1 F ψ) φ := by
    rw [e2, ← e]; rfl
  have e4 : E.php s (st_sq X) φ = norm_PhiY (E.Hp s) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) P (st_sq X) φ := by rw [← e]; rfl
  have h0 : 0 ≤ E.php s (st_sq X) φ := apply_nonneg _ _
  rw [e3]
  refine this.trans ?_
  rw [← e4]
  refine mul_le_mul' ?_ (iSup₂_le fun t ht => ?_)
  · have : (1 : ℝ≥0∞) + ENNReal.ofReal (E.php s (st_sq X) φ) = ENNReal.ofReal (1 + E.php s (st_sq X) φ) := by
      rw [ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one]
    rw [this, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_pow]
    exact ENNReal.ofReal_le_ofReal (by rw [NNReal.coe_natCast]; gcongr; exact le_max_left _ _)
  · refine le_trans (le_of_eq ?_) (le_iSup (fun t : unitInterval => E.T' s F ((t : ℝ) • φ)) ⟨t, ht⟩)
    rw [← e]; rfl
end Rg
