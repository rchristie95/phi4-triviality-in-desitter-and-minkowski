import FixedCoupling.RgStSpec9
/-!
# Package 2, part 1: the covariances (2a), change of scale in the norm of a potential (2b), the inner scales of an environment
* `st_2a`, `st_2b`.
* `stB_at E i`: the environment at the scale `i ≤ E.j` with the full upper cut and `gp = g`; `stB_lvl1_at`, `stB_lvl0_at`: a statement of
  level 1 or 0 holds with the same constant at all inner scales.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-! ### Inner scales -/
/-- The environment at scale `i`. -/
noncomputable def stB_at (E : st_Env) (i : ℕ) : st_Env := { E with j := i, T := cov_Tj E.L E.σ (i + 1), gp := E.g }

theorem stB_sc {P L N j : ℕ} {σ aD a T : ℝ} (h : mom_Scale P L N j j σ aD a T 1) {i : ℕ} (hi : i ≤ j) :
    mom_Scale P L N i i σ aD a (cov_Tj L σ (i + 1)) 1 where
  hL := h.hL
  hLP := h.hLP
  hj := by have := h.hj; omega
  hσ := h.hσ
  hσ1 := h.hσ1
  hD := h.hD
  ha := h.ha
  ha1 := h.ha1
  hjm := fun h => absurd h (lt_irrefl _)
  hT := by
    rw [cov_Tj, ite_eq_right (Nat.succ_ne_zero i)]
    have : σ * (L : ℝ) ^ (i + 1) ≤ 1 * (L : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_right h.hσ1 (by positivity)
    linarith
  hs0 := zero_le_one
  hs := by simp

theorem stB_at_ok {E : st_Env} (h : E.Ok) {i : ℕ} (hi : i ≤ E.j) : (stB_at E i).Ok where
  hP := h.hP
  hNc := h.hNc
  k0 := h.k0
  k1 := h.k1
  κ0 := h.κ0
  sc := stB_sc h.sc hi
  l0 := h.l0
  Cp1 := h.Cp1
  c1 := h.c1
  ρ0 := h.ρ0
  ρ1 := h.ρ1
  e0 := h.e0
  e1 := h.e1
  r0 := h.r0
  B1 := h.B1
  g0 := h.g0
  g1 := h.g1
  gp0 := by have := h.g0; show E.g / 2 ≤ E.g; linarith
  gp1 := by have := h.g0; show E.g ≤ 2 * E.g; linarith

theorem stB_lvl1_at {Φ : st_Env → ℝ → Prop} (h : st_lvl1 Φ) : st_lvl1 fun E C => Φ E C ∧ ∀ i ≤ E.j, Φ (stB_at E i) C := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨C, hC, ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨gs, h4, fun E hE => ⟨h E hE, fun i hi => h _ ?_⟩⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  exact ⟨stB_at_ok a1 hi, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

theorem stB_lvl0_at {Φ : st_Env → ℝ → Prop} (h : st_lvl0 Φ) : st_lvl0 fun E C => Φ E C ∧ ∀ i ≤ E.j, Φ (stB_at E i) C := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨C, hC, Ls, h⟩ := h κ hκ
  refine ⟨C, hC, Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨gs, h4, fun E hE => ⟨h E hE, fun i hi => h _ ?_⟩⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  exact ⟨stB_at_ok a1 hi, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

/-! ### 2a -/
section cov
variable {L N : ℕ} [NeZero L]

theorem stB_act_sub {M : ℕ} (T : sY_Sym 4) (x y : norm_Site 4 M) (i : Fin 4) :
    (st_act T y - st_act T x) i = (T.ε i : ZMod M) * (y - x) (T.σ.symm i) := by
  simp only [st_act, Pi.sub_apply]; ring

/-- The linear part of a symmetry. -/
def stB_lin (M : ℕ) (T : sY_Sym 4) : norm_Site 4 M ≃+ norm_Site 4 M where
  toFun z i := (T.ε i : ZMod M) * z (T.σ.symm i)
  invFun z i := (T.ε (T.σ i) : ZMod M) * z (T.σ i)
  left_inv z := by
    funext i
    have h : ((T.ε (T.σ i) : ℤ) : ZMod M) * (T.ε (T.σ i) : ZMod M) = 1 := by
      rcases T.hε (T.σ i) with h | h <;> rw [h] <;> simp
    simp only [Equiv.symm_apply_apply]; rw [← mul_assoc, h, one_mul]
  right_inv z := by
    funext i
    have h : ((T.ε i : ℤ) : ZMod M) * (T.ε i : ZMod M) = 1 := by
      rcases T.hε i with h | h <;> rw [h] <;> simp
    simp only [Equiv.apply_symm_apply]; rw [← mul_assoc, h, one_mul]
  map_add' a b := by funext i; simp only [Pi.add_apply, mul_add]

theorem stB_lin_unit (M : ℕ) (T : sY_Sym 4) (i : Fin 4) :
    stB_lin M T (cov_unit M i) = cov_unit M (T.σ i) ∨ stB_lin M T (cov_unit M i) = -cov_unit M (T.σ i) := by
  have h : ∀ k, stB_lin M T (cov_unit M i) k = (T.ε (T.σ i) : ZMod M) * cov_unit M (T.σ i) k := fun k => by
    show (T.ε k : ZMod M) * cov_unit M i (T.σ.symm k) = _
    simp only [cov_unit, Pi.single_apply]
    by_cases hk : k = T.σ i
    · subst hk; simp
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk (by rw [← h]; simp))]; simp
  rcases T.hε (T.σ i) with e | e
  · left; funext k; rw [h, e]; simp
  · right; funext k; rw [h, e]; simp

theorem stB_Gam_inv (Nc j : ℕ) (σ aD a T : ℝ) : st_CovInv (st_Gam Nc L N j σ aD a T) := fun S x y => by
  have h : st_act S y - st_act S x = stB_lin (L ^ N) S (y - x) := funext fun i => stB_act_sub S x y i
  simp only [st_Gam, mom_cov, h]
  rw [cov_Gam_iso (stB_lin (L ^ N) S) _ S.σ (stB_lin_unit _ S)]

theorem stB_len {M : ℕ} (z : norm_Site 4 M) (i : Fin 4) : |((z i).valMinAbs : ℝ)| ≤ (cov_len z : ℝ) := by
  have h : ((z i).valMinAbs).natAbs ≤ cov_len z := single_le_sum (f := fun i => ((z i).valMinAbs).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : |((z i).valMinAbs : ℝ)| = (((z i).valMinAbs).natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
  rw [h2]; exact_mod_cast h

theorem st_2a : Spec2a := fun E hE => by
  have hNc : 2 ≤ E.Nc := by have := hE.hNc; omega
  have hσ := hE.sc.σ0.le
  have hT := fun i => (st_Tj_mono (L := E.L) hσ i).1
  have psd : ∀ i < E.j, (st_Gam E.Nc E.L E.N i E.σ E.aD E.a (cov_Tj E.L E.σ (i + 1))).PosSemidef := fun i hi =>
    (stB_sc hE.sc hi.le).psd (cov_cut_f0 hNc) hNc (cov_f0_zero _)
  refine ⟨hE.sc.psd (cov_cut_f0 hNc) hNc (cov_f0_zero _), ?_, stB_Gam_inv _ _ _ _ _ _, fun S x y => ?_, fun x y h => ?_, fun x y h => ?_, fun h => ?_⟩
  · exact Matrix.posSemidef_sum _ fun i hi => psd i (mem_range.1 hi)
  · simp only [st_wj, Matrix.sum_apply]
    exact sum_congr rfl fun i _ => stB_Gam_inv _ _ _ _ _ _ S x y
  · obtain ⟨i, hi⟩ := h
    exact st_cov_zero (hT _) x y (hE.sc.hT.trans (hi.trans (stB_len (y - x) i)))
  · obtain ⟨i, hi⟩ := h
    have h1 : cov_Tj E.L E.σ E.j ≤ (E.L : ℝ) ^ E.j / 2 := by
      unfold cov_Tj; split_ifs
      · positivity
      · have := mul_le_mul_of_nonneg_right hE.sc.hσ1 (show (0:ℝ) ≤ (E.L : ℝ) ^ E.j by positivity)
        linarith
    show st_wj _ _ _ _ _ _ _ x y = 0
    rw [st_wj_eq hNc E.L E.N E.j hσ]
    exact cov_Gam_range cov_len_ok _ _ le_rfl _ (h1.trans (hi.trans (stB_len (y - x) i)))
  · show st_wj _ _ _ _ _ _ _ = 0
    rw [h]; simp [st_wj]
end cov

/-! ### The norm of a potential -/
section pot
variable {L N : ℕ} [NeZero L]
theorem stB_w_pos (L j : ℕ) [NeZero L] {h : ℝ} (hh : 0 < h) (S : sY_Idx 4) : 0 < st_w L j h S := by
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have : 0 < st_fac S := by cases S <;> simp [st_fac]
  unfold st_w; positivity
theorem stB_nV_nonneg (j : ℕ) (h : ℝ) (V : st_Pot L N) : 0 ≤ st_nV j h V := norm_nonneg _
theorem stB_le_nV (j : ℕ) {h : ℝ} (hh : 0 < h) (V : st_Pot L N) (x S) : st_w L j h S * ‖V x S‖ ≤ st_nV j h V := by
  have h1 := (norm_le_pi_norm (fun S => (st_w L j h S : ℂ) * V x S) S).trans (norm_le_pi_norm (fun x S => (st_w L j h S : ℂ) * V x S) x)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (stB_w_pos L j hh S)] at h1
  exact h1
theorem stB_nV_le (j : ℕ) {h : ℝ} (hh : 0 < h) (V : st_Pot L N) {M : ℝ} (hM : 0 ≤ M) (H : ∀ x S, st_w L j h S * ‖V x S‖ ≤ M) : st_nV j h V ≤ M := by
  refine (pi_norm_le_iff_of_nonneg hM).2 fun x => (pi_norm_le_iff_of_nonneg hM).2 fun S => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (stB_w_pos L j hh S)]
  exact H x S
theorem stB_nV_ratio {j j' : ℕ} {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {C : ℝ} (hC : 0 ≤ C) (H : ∀ S, st_w L j' h' S ≤ C * st_w L j h S)
    (V : st_Pot L N) : st_nV j' h' V ≤ C * st_nV j h V := by
  refine stB_nV_le _ hh' _ (mul_nonneg hC (stB_nV_nonneg _ _ _)) fun x S => ?_
  calc _ ≤ C * st_w L j h S * ‖V x S‖ := mul_le_mul_of_nonneg_right (H S) (norm_nonneg _)
    _ = C * (st_w L j h S * ‖V x S‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (stB_le_nV _ hh _ _ _) hC

theorem stB_w_succ (j : ℕ) {h r : ℝ} (hh : 0 < h) (r1 : 1 / 2 ≤ r) (r2 : r ≤ 2) (S : sY_Idx 4) :
    st_w L (j + 1) (r * h / L) S ≤ 16 * L ^ 4 * st_w L j h S ∧ st_w L j h S ≤ 16 * st_w L (j + 1) (r * h / L) S := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hL0 : (0:ℝ) < L := by linarith
  have r0 : 0 < r := by linarith
  have hp : sY_deg S + sY_dif S ≤ 4 := by cases S <;> simp [sY_deg, sY_dif]
  have key : st_w L (j + 1) (r * h / L) S = (L : ℝ) ^ (4 - (sY_deg S + sY_dif S)) * r ^ sY_deg S * st_w L j h S := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
    have hk2 : 4 - (sY_deg S + sY_dif S) = k := by omega
    rw [hk2]
    unfold st_w
    rw [show 4 * (j + 1) = 4 * j + (sY_deg S + sY_dif S + k) by omega]
    rw [div_pow, mul_pow, pow_succ, mul_pow, pow_add, pow_add, pow_add]
    field_simp
  have w0 := stB_w_pos L j hh S
  have a1 : (L : ℝ) ^ (4 - (sY_deg S + sY_dif S)) ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL (by omega)
  have a2 : (1 : ℝ) ≤ (L : ℝ) ^ (4 - (sY_deg S + sY_dif S)) := one_le_pow₀ hL
  have hd : sY_deg S ≤ 4 := by omega
  have b1 : r ^ sY_deg S ≤ 16 := by
    calc r ^ sY_deg S ≤ 2 ^ sY_deg S := by gcongr
      _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hd
      _ = 16 := by norm_num
  have b2 : 1 / 16 ≤ r ^ sY_deg S := by
    calc (1:ℝ) / 16 = (1 / 2) ^ 4 := by norm_num
      _ ≤ (1 / 2) ^ sY_deg S := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ ≤ _ := by gcongr
  rw [key]
  constructor
  · calc _ ≤ (L : ℝ) ^ 4 * 16 * st_w L j h S := by gcongr
      _ = _ := by ring
  · have : 1 ≤ 16 * ((L : ℝ) ^ (4 - (sY_deg S + sY_dif S)) * r ^ sY_deg S) := by nlinarith
    nlinarith
end pot

/-! ### The field scales -/
section scales
variable {E : st_Env} (hE : E.Ok)
include hE
theorem stB_Lpos : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
theorem stB_gp : 0 < E.gp := by have := hE.g0; have := hE.gp0; linarith
theorem stB_l0 : (1:ℝ) ≤ E.q.l₀ := by
  refine le_trans (one_le_pow₀ ?_) hE.l0
  exact_mod_cast NeZero.pos E.L
theorem stB_l (i : ℕ) : ((mom_l E.q.l₀ E.L i : ℝ≥0) : ℝ) = E.q.l₀ / (E.L : ℝ) ^ i := by simp [mom_l]
theorem stB_h (i : ℕ) {g : ℝ} (hg : 0 < g) : ((st_h E.q.k₀ E.L i g : ℝ≥0) : ℝ) = E.q.k₀ * g ^ (-1 / 4 : ℝ) / (E.L : ℝ) ^ i := by
  have := hE.k0
  rw [st_h, Real.coe_toNNReal _ (by positivity)]; rfl
theorem stB_H_pos (s : Bool) : (0:ℝ) < E.H s := by
  have hL := stB_Lpos hE; have h1 := stB_l0 hE; have h2 := hE.g0; have h3 := hE.k0
  cases s
  · show (0:ℝ) < (mom_l E.q.l₀ E.L E.j : ℝ≥0); rw [stB_l hE]; positivity
  · show (0:ℝ) < (st_h E.q.k₀ E.L E.j E.g : ℝ≥0); rw [stB_h hE _ h2]; positivity
/-- `h₊ = r h / L` with `½ ≤ r ≤ 2`, `r = 1` for `ℓ`, `r⁴ = g/g₊` for `𝔥`. -/
theorem stB_Hp (s : Bool) : ∃ r : ℝ, 1 / 2 ≤ r ∧ r ≤ 2 ∧ (E.Hp s : ℝ) = r * E.H s / E.L := by
  have hL := stB_Lpos hE; have h2 := hE.g0; have h3 := stB_gp hE
  cases s
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    show ((mom_l E.q.l₀ E.L (E.j + 1) : ℝ≥0) : ℝ) = 1 * (mom_l E.q.l₀ E.L E.j : ℝ≥0) / _
    rw [stB_l hE, stB_l hE, pow_succ]; field_simp
  · have e : (E.gp / E.g) ^ (-1 / 4 : ℝ) = (E.g / E.gp) ^ (1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    refine ⟨(E.gp / E.g) ^ (-1 / 4 : ℝ), ?_, ?_, ?_⟩
    · have a : 1 / 2 ≤ E.g / E.gp := by rw [le_div_iff₀ h3]; have := hE.gp1; linarith
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (E.g / E.gp) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) a (by norm_num)
        _ = _ := e.symm
    · have a : E.g / E.gp ≤ 2 := by rw [div_le_iff₀ h3]; have := hE.gp0; linarith
      rw [e]
      calc (E.g / E.gp) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) a (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    · show ((st_h E.q.k₀ E.L (E.j + 1) E.gp : ℝ≥0) : ℝ) = _ * (st_h E.q.k₀ E.L E.j E.g : ℝ≥0) / _
      rw [stB_h hE _ h3, stB_h hE _ h2, Real.div_rpow h3.le h2.le, pow_succ]
      have : E.g ^ (-1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
      field_simp
theorem stB_Hp_pos (s : Bool) : (0:ℝ) < E.Hp s := by
  obtain ⟨r, r1, r2, e⟩ := stB_Hp hE s
  have := stB_Lpos hE; have := stB_H_pos hE s
  rw [e]; have : 0 < r := by linarith
  positivity
theorem stB_nvp (s : Bool) (V : E.Pot) : E.nvp s V ≤ 16 * (E.L : ℝ) ^ 4 * E.nv s V ∧ E.nv s V ≤ 16 * E.nvp s V := by
  obtain ⟨r, r1, r2, e⟩ := stB_Hp hE s
  have h0 := stB_H_pos hE s
  have h0' := stB_Hp_pos hE s
  constructor
  · refine stB_nV_ratio h0 h0' (by positivity) (fun S => ?_) V
    rw [e]; exact (stB_w_succ E.j h0 r1 r2 S).1
  · refine stB_nV_ratio h0' h0 (by positivity) (fun S => ?_) V
    rw [e]; exact (stB_w_succ E.j h0 r1 r2 S).2
/-- `ℓ_i ≤ g^{¼} 𝔥_i / k₀`, in the form `𝔥 ≤ g^{-1/4} ℓ`. -/
theorem stB_h_le (i : ℕ) {g : ℝ} (hg : 0 < g) : ((st_h E.q.k₀ E.L i g : ℝ≥0) : ℝ) ≤ g ^ (-1 / 4 : ℝ) * (mom_l E.q.l₀ E.L i : ℝ≥0) := by
  rw [stB_h hE i hg, stB_l hE]
  have := hE.k1; have := stB_l0 hE; have := stB_Lpos hE; have h4 := Real.rpow_pos_of_pos hg (-1 / 4 : ℝ)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc E.q.k₀ * g ^ (-1 / 4 : ℝ) ≤ E.q.l₀ * g ^ (-1 / 4 : ℝ) := by gcongr; linarith
    _ = _ := mul_comm _ _

theorem stB_h_pow (i : ℕ) {g : ℝ} (hg : 0 < g) (S : sY_Idx 4) : st_w E.L i (st_h E.q.k₀ E.L i g : ℝ≥0) S ≤
    g ^ (-(sY_deg S : ℝ) / 4) * st_w E.L i (mom_l E.q.l₀ E.L i : ℝ≥0) S := by
  have hf : 0 ≤ st_fac S := by cases S <;> simp [st_fac]
  have h1 := pow_le_pow_left₀ (NNReal.coe_nonneg _) (stB_h_le hE i hg) (sY_deg S)
  rw [mul_pow, ← Real.rpow_natCast (g ^ (-1 / 4 : ℝ)), ← Real.rpow_mul hg.le, show (-1 / 4 : ℝ) * (sY_deg S : ℕ) = -(sY_deg S : ℝ) / 4 by ring] at h1
  unfold st_w
  calc _ ≤ (E.L : ℝ) ^ (4 * i) * st_fac S * (g ^ (-(sY_deg S : ℝ) / 4) * ((mom_l E.q.l₀ E.L i : ℝ≥0) : ℝ) ^ sY_deg S) / ((E.L : ℝ) ^ i) ^ sY_dif S := by gcongr
    _ = _ := by ring

/-- The bound of good potentials at `𝔥`. -/
theorem stB_good_h (i : ℕ) {g B c : ℝ} (hg : 0 < g) (hg2 : g ≤ 2) (hB : 0 ≤ B) (hc : 0 ≤ c) {V : E.Pot}
    (H : st_Good i (mom_l E.q.l₀ E.L i : ℝ≥0) g B c V) : st_nV i (st_h E.q.k₀ E.L i g : ℝ≥0) V ≤ 16 + 2 * c * (1 + B) * g ^ (1 / 2 : ℝ) := by
  have hL := stB_Lpos hE
  have l1 := stB_l0 hE
  have hl : (0:ℝ) < (mom_l E.q.l₀ E.L i : ℝ≥0) := by rw [stB_l hE]; positivity
  have hh : (0:ℝ) < (st_h E.q.k₀ E.L i g : ℝ≥0) := by rw [stB_h hE i hg]; have := hE.k0; positivity
  have g2 : 0 < g ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hg _
  have e2 : g ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ) = g := by rw [← Real.rpow_add hg]; norm_num
  have g3 : g ^ (1 / 2 : ℝ) ≤ 2 := by nlinarith [sq_nonneg (g ^ (1 / 2 : ℝ) - 2)]
  refine stB_nV_le _ hh _ (by positivity) fun x S => ?_
  have h1 := (stB_le_nV i hl V x S).trans H.nrm
  have h2 := mul_le_mul_of_nonneg_right (stB_h_pow hE i hg S) (norm_nonneg (V x S))
  have h3 : ∀ t : ℝ, 0 ≤ t → t * g ≤ 2 * g ^ (1 / 2 : ℝ) → g ^ (-(sY_deg S : ℝ) / 4) = t →
      st_w E.L i (st_h E.q.k₀ E.L i g : ℝ≥0) S * ‖V x S‖ ≤ 16 + 2 * c * (1 + B) * g ^ (1 / 2 : ℝ) := fun t t0 ht e => by
    rw [e] at h2
    calc _ ≤ t * (st_w E.L i (mom_l E.q.l₀ E.L i : ℝ≥0) S * ‖V x S‖) := by rw [← mul_assoc]; exact h2
      _ ≤ t * (c * ((1 + B) * g)) := by gcongr
      _ = c * (1 + B) * (t * g) := by ring
      _ ≤ c * (1 + B) * (2 * g ^ (1 / 2 : ℝ)) := by gcongr
      _ ≤ _ := by linarith
  have two : ∀ S', S = S' → sY_deg S' = 2 → st_w E.L i (st_h E.q.k₀ E.L i g : ℝ≥0) S * ‖V x S‖ ≤ 16 + 2 * c * (1 + B) * g ^ (1 / 2 : ℝ) := by
    rintro S' rfl hS
    refine h3 (g ^ (-(1 / 2) : ℝ)) (by positivity) ?_ (by rw [hS]; norm_num)
    have : g ^ (-(1 / 2) : ℝ) * g = g ^ (1 / 2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one g]; rw [← Real.rpow_add hg]; norm_num
    rw [this]; linarith
  rcases S with _ | _ | _ | μ | p | p
  · exact h3 1 zero_le_one (by nlinarith) (by simp [sY_deg])
  · exact two _ rfl rfl
  · have a := H.up x
    rw [norm_mul] at a
    have a' : 4 * ‖V x four‖ ≤ 16 * g := by simpa using a
    have k4 : E.q.k₀ ^ 4 ≤ 1 := pow_le_one₀ hE.k0.le hE.k1
    have k0 := hE.k0
    have e4 : (g ^ (-1 / 4 : ℝ)) ^ 4 = g⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg_one]; norm_num
    have : st_w E.L i (st_h E.q.k₀ E.L i g : ℝ≥0) four = 4 * (E.q.k₀ ^ 4 * g⁻¹) := by
      simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one]
      rw [stB_h hE i hg, div_pow, mul_pow, e4, ← pow_mul, mul_comm i 4]; field_simp
    rw [this]
    calc _ = E.q.k₀ ^ 4 * (g⁻¹ * (4 * ‖V x four‖)) := by ring
      _ ≤ 1 * (g⁻¹ * (16 * g)) := by gcongr
      _ = 16 := by field_simp
      _ ≤ _ := by have : 0 ≤ 2 * c * (1 + B) * g ^ (1 / 2 : ℝ) := by positivity
                  linarith
  · exact two _ rfl rfl
  · exact two _ rfl rfl
  · exact two _ rfl rfl
end scales

theorem st_2b : Spec2b := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ c _ => 16 * (L : ℝ) ^ 4 + 16 + 4 * |c|) (fun _ _ _ _ L _ _ c _ _ => ?_) ?_ st_lvl1_ok
  · have := abs_nonneg c; have : (0:ℝ) ≤ (L : ℝ) ^ 4 := by positivity
    linarith
  intro E hE C _ _ s V
  have hL := stB_Lpos hE
  have h0 := hE.g0; have hg1 := hE.g1; have hB := hE.B1; have hc := hE.c1; have hgp := stB_gp hE; have gp1 := hE.gp1
  rw [abs_of_pos (by linarith : 0 < E.c)]
  have hL1 : (1:ℝ) ≤ (E.L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast NeZero.pos E.L)
  have h12 : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le hg1 (by norm_num)
  have h13 : 0 < E.g ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hD : (16 : ℝ) + 4 * E.c * (1 + E.B) * E.g ^ (1 / 2 : ℝ) ≤ (16 * (E.L : ℝ) ^ 4 + 16 + 4 * E.c) * (1 + E.B * E.g ^ (1 / 2 : ℝ)) := by
    have k1 : 0 ≤ E.B * E.g ^ (1 / 2 : ℝ) := by positivity
    have k2 : 4 * E.c * (1 + E.B) * E.g ^ (1 / 2 : ℝ) ≤ 4 * E.c * (1 + E.B * E.g ^ (1 / 2 : ℝ)) := by
      have : (1 + E.B) * E.g ^ (1 / 2 : ℝ) ≤ 1 + E.B * E.g ^ (1 / 2 : ℝ) := by nlinarith
      calc _ = 4 * E.c * ((1 + E.B) * E.g ^ (1 / 2 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  obtain ⟨a, b⟩ := stB_nvp hE s V
  refine ⟨a.trans (mul_le_mul_of_nonneg_right (by linarith) (stB_nV_nonneg _ _ _)),
    b.trans (mul_le_mul_of_nonneg_right (by linarith) (stB_nV_nonneg _ _ _)), ?_, fun H => ?_, fun H => ?_⟩
  · refine stB_nV_ratio (stB_H_pos hE false) (stB_H_pos hE true) (by positivity) (fun S => ?_) V
    refine (stB_h_pow hE E.j h0 S).trans (mul_le_mul_of_nonneg_right ?_ (stB_w_pos _ _ (stB_H_pos hE false) S).le)
    have hd : (sY_deg S : ℝ) ≤ 4 := by have : sY_deg S ≤ 4 := by cases S <;> simp [sY_deg]
                                       exact_mod_cast this
    calc E.g ^ (-(sY_deg S : ℝ) / 4) ≤ E.g ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 hg1 (by linarith)
      _ = 1 * E.g⁻¹ := by rw [Real.rpow_neg_one, one_mul]
      _ ≤ _ := by gcongr; linarith
  · refine (stB_good_h hE E.j h0 (by linarith) (by linarith) (by linarith) H).trans (le_trans ?_ hD)
    have : 0 ≤ E.c * (1 + E.B) * E.g ^ (1 / 2 : ℝ) := by positivity
    linarith
  · refine (stB_good_h hE (E.j + 1) hgp (by linarith) (by linarith) (by linarith) H).trans (le_trans ?_ hD)
    have : E.gp ^ (1 / 2 : ℝ) ≤ 2 * E.g ^ (1 / 2 : ℝ) := by
      calc E.gp ^ (1 / 2 : ℝ) ≤ (4 * E.g) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hgp.le (by linarith) (by norm_num)
        _ = 2 * E.g ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) h0.le, show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h5 : 0 ≤ E.c * (1 + E.B) := by positivity
    nlinarith
end Rg
