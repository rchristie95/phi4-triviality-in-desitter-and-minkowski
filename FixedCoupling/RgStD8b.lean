import FixedCoupling.RgStD8
import FixedCoupling.RgLat3
/-!
# Package 4, part 12: 4j, 4k
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {E : st_Env}
theorem stD_Rp_zero (s : Bool) (γ : ℝ) (B : E.Bp) : s = false → E.Rp s γ {B} 0 = 1 := by
  rintro rfl
  show st_RG E.q {B} 0 ^ γ = 1
  rw [stD_G1, map_zero]; simp
/-- From a bound at all fields. -/
theorem stD_Bdp_of {s : Bool} {M : ℝ} {B : E.Bp} {F : E.Fn} (h : ∀ φ, E.Tp s F φ ≤ ENNReal.ofReal (M * E.Rp s (1 / 2) {B} φ)) : E.Bdp s M (1 / 2) {B} F := by
  cases s
  · have := h 0
    rw [stD_Rp_zero false _ B rfl, mul_one] at this; exact this
  · exact h

/-- `e^{-A(B)}` with powers and a small exponential, at scale `j+1`. -/
theorem stD_stabp (hE : E.Ok) {K : ℝ} (hK : K * E.g ^ (1 / 100 : ℝ) ≤ 1) (hK1 : 2 * stD_KS E.q (E.c * (1 + E.B)) ≤ K) (hK2 : (stD_e8 E.q.P)⁻¹ + 64 ≤ K)
    {A : E.Pot} (hA : E.Gdp E.c A) (B : E.Bp) (s : Bool) (φ : E.Fld) (k : ℕ) :
    ENNReal.ofReal ((1 + E.php s (st_nb 15 B) φ) ^ k * Real.exp (E.g ^ (1 / 50 : ℝ) * (1 + E.php s (st_nb 15 B) φ) ^ 2)) *
      E.Tp s (fun ψ => Complex.exp (-st_Vb A B ψ)) φ ≤ ENNReal.ofReal (stD_C4 k E.q.P E.q.k₀ E.q.κ * E.Rp s (1 / 2) {B} φ) := by
  have hg := hE.g0
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE (stD_KS_one hcB hE.k0) ((mul_le_mul_of_nonneg_right hK1 g0).trans hK)
  have e8 := stD_e8_pos E.q.P
  have t1 := stD_gpow (a := (stD_e8 E.q.P)⁻¹) (x := 1 / 50) (y := 0) hg hE.g1 hK (by linarith) (by norm_num)
  have t2 := stD_gpow (a := 64) (x := 1 / 50) (y := 0) hg hE.g1 hK (by have := inv_pos.2 e8; linarith) (by norm_num)
  rw [Real.rpow_zero] at t1 t2
  rw [inv_mul_le_iff₀ e8, mul_one] at t1
  have hs := stD_stab (W := fun _ => 0) (stD_sclp hE gp1) hE.κ0 hcB hKS hA B contDiff_const s φ k (θ := E.g ^ (1 / 50 : ℝ)) t1 (by linarith) (v := E.php s (st_nb 15 B) φ) rfl
    (by rw [norm_T_const]; simp)
  refine le_trans (mul_le_mul_right le_add_self _) (hs.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (stD_reg E.gp hE.κ0 le_rfl (by norm_num) B s φ) (by linarith [stD_C4_one k E.q.P E.q.k₀ E.q.κ]))))
/-- What is used about `K`. -/
theorem stD_K_room (hE : E.Ok) {K x : ℝ} (hx : 1 / 100 ≤ x) (hK : K * E.g ^ (1 / 100 : ℝ) ≤ 1) (hK1 : 8 + 16 * stD_C5 E.q.P ^ 2 + 4 * stD_C5 E.q.P ^ 2 / E.q.κ ≤ K) :
    E.g ^ x ≤ 1 / 8 ∧ E.g ^ x * (4 * stD_C5 E.q.P ^ 2) ≤ 1 / 4 ∧ E.g ^ x * (4 * stD_C5 E.q.P ^ 2) ≤ E.q.κ := by
  have hκ := hE.κ0
  have w2 : 0 ≤ 16 * stD_C5 E.q.P ^ 2 := by positivity
  have w3 : 0 ≤ 4 * stD_C5 E.q.P ^ 2 / E.q.κ := by positivity
  have t1 := stD_gpow (a := 8) (x := x) (y := 0) hE.g0 hE.g1 hK (by linarith) (by linarith)
  have t2 := stD_gpow (a := 16 * stD_C5 E.q.P ^ 2) (x := x) (y := 0) hE.g0 hE.g1 hK (by linarith) (by linarith)
  have t3 := stD_gpow (a := 4 * stD_C5 E.q.P ^ 2 / E.q.κ) (x := x) (y := 0) hE.g0 hE.g1 hK (by linarith) (by linarith)
  rw [Real.rpow_zero] at t1 t2 t3
  rw [div_mul_eq_mul_div, div_le_one hκ] at t3
  exact ⟨by linarith, by linarith, by linarith⟩
theorem stD_hlp (hE : E.Ok) {K : ℝ} (hK : K * E.g ^ (1 / 100 : ℝ) ≤ 1) (hK1 : 2 * stD_KS E.q (E.c * (1 + E.B)) ≤ K) : E.Hp false ≤ E.Hp true ∧ E.gp ≤ 1 := by
  have hg := hE.g0
  have hk := hE.k0
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE (stD_KS_one hcB hE.k0) ((mul_le_mul_of_nonneg_right hK1 g0).trans hK)
  have hlk : (E.q.l₀:ℝ) / E.q.k₀ ≤ stD_KS E.q (E.c * (1 + E.B)) := by
    unfold stD_KS
    have e8 := stD_e8_pos E.q.P
    have : 0 ≤ 144 * (E.c * (1 + E.B)) / stD_e8 E.q.P := by positivity
    have : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
    linarith
  exact ⟨(stD_h (L := E.L) (i := E.j + 1) hE.k0 hE.k1 (stD_l0 hE).1 (stD_gp hE) gp1 hKS hlk).2.1, gp1⟩
theorem stD_sites_all (hE : E.Ok) (B : E.Bp) : st_sites (st_pre {B} : Finset E.Bk) = st_bl B := by
  have hj := hE.sc.hj
  ext x; simp only [st_sites, mem_filter, mem_univ, true_and, st_pre, mem_singleton]
  rw [st_mem_bl (by omega), ← st_up_bk (by omega)]

/-- First part of 4j for `Ĩ^B`, from 4i. -/
theorem stD_4j1 (h4i : Spec4i) : st_lvl0 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (s : Bool), E.Bdp s C (1 / 2) {B} (E.fItB A B) := by
  have h2 := stD_lvl10 (Ψ := fun E _ => 2 * stD_KS E.q (E.c * (1 + E.B)) * E.g ^ (1 / 100 : ℝ) ≤ 1 ∧
      (8 + 16 * stD_C5 E.q.P ^ 2 + 4 * stD_C5 E.q.P ^ 2 / E.q.κ) * E.g ^ (1 / 100 : ℝ) ≤ 1) (fun _ _ _ _ => 1) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => 0)
    (fun C q _ _ c _ _ B => 2 * stD_KS q (c * (1 + B)) + (8 + 16 * stD_C5 q.P ^ 2 + 4 * stD_C5 q.P ^ 2 / |q.κ|)) st_lvl1_true (by
      intro E hE _ C _ _ hK
      have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
      have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg hE.g0.le _
      have h1 := stD_KS_one hcB hE.k0
      have hκ := hE.κ0
      rw [abs_of_pos hκ] at hK
      have h2 : 0 ≤ 16 * stD_C5 E.q.P ^ 2 + 4 * stD_C5 E.q.P ^ 2 / E.q.κ := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right (by linarith) g0).trans hK, (mul_le_mul_of_nonneg_right (by linarith) g0).trans hK⟩)
  refine st_lvl0_mono (fun C => 2 * C) (fun C hC => by linarith) ?_ (st_lvl0_and h4i h2)
  rintro E hE C hC ⟨⟨C₁, a1, a1', h⟩, C₂, -, -, k1, k2⟩ γ A hA B s
  obtain ⟨hl, gp1⟩ := stD_hlp hE k1 le_rfl
  obtain ⟨r1, r2, r3⟩ := stD_K_room hE (x := 1 / 50) (by norm_num) k2 le_rfl
  have hg := hE.g0
  obtain ⟨p1, p2, -⟩ := h γ A hA B (st_pre {B}) (Subset.refl _)
  cases s
  · exact p2.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro φ
    refine (p1 φ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hj := hE.sc.hj
    have hu : E.u2 (st_pre {B}) φ = norm_avg (st_bl B) (E.Hp true) φ := by
      unfold st_Env.u2 norm_avg
      rw [stD_sites_all hE, stD_card (by omega)]; push_cast; rw [div_eq_inv_mul]
    have a0 : 0 ≤ norm_avg (st_bl B) (E.Hp true) φ := norm_avg_nonneg _ _ _
    have rm := stD_room hE r1 (by positivity) r2 r3 gp1 hl B φ
    rw [hu, stD_Rp_true, prod_singleton]
    have e : E.PB B φ = 1 + E.php true (st_nb 15 B) φ := rfl
    rw [e]
    set a := norm_avg (st_bl B) (E.Hp true) φ
    set c := norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ
    set X := E.g ^ (1 / 50 : ℝ) * (1 + E.php true (st_nb 15 B) φ) ^ 2
    -- compare with the room between the powers 1/2 and 1
    have key : Real.exp (-3 * E.q.κ * a) * Real.exp X ≤ 2 * Real.exp (-(E.q.κ / (1 / 2)) * a + 1 / 2 / 2 * c ^ 2) := by
      have e1 : Real.exp (-3 * E.q.κ * a) * Real.exp X = Real.exp (-E.q.κ * a - 1 / 4 * c ^ 2) * (Real.exp X * Real.exp (-(E.q.κ / (1 / 2)) * a + 1 / 2 / 2 * c ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e1]
      refine (mul_le_mul_of_nonneg_left rm (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    calc _ = C₁ * (Real.exp (-3 * E.q.κ * a) * Real.exp X) := by ring
      _ ≤ C * (2 * Real.exp (-(E.q.κ / (1 / 2)) * a + 1 / 2 / 2 * c ^ 2)) := by gcongr
      _ = _ := by ring

theorem stD_WB_sum (hE : E.Ok) (w : st_Cov E.L E.N) (V : E.Pot) (B : E.Bp) (φ : E.Fld) : st_WB w V B φ = ∑ b ∈ (st_pre {B} : Finset E.Bk), st_WB w V b φ := by
  have hj := hE.sc.hj
  have h := st_sum_sites (j := E.j) (by omega) (st_pre {B} : Finset E.Bk) (fun x => st_W w V x φ)
  rw [stD_sites_all hE] at h
  simp only [st_WB, Finset.sum_apply]; exact h
theorem stD_Vb_sum (hE : E.Ok) (V : E.Pot) (B : E.Bp) (φ : E.Fld) : st_Vb V B φ = ∑ b ∈ (st_pre {B} : Finset E.Bk), st_Vb V b φ := by
  have hj := hE.sc.hj
  have h := st_VX_sites (j := E.j) (by omega) V (st_pre {B} : Finset E.Bk)
  rw [stD_sites_all hE] at h
  rw [st_Vb, h, Finset.sum_apply]

/-- Second part of 4j. -/
theorem stD_4j2 (h2e : Spec2e) (h2f : Spec2f) : st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (s : Bool),
      E.Bdp s (C * E.ep s ^ 4) (1 / 2) {B} (fun φ => E.fItB A B φ - st_I (E.w + E.Γ) (E.fU A) B φ) := by
  refine st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => 1 + L ^ 8 * (16 * C * (1 + l₀ / |k₀|) * |c| + 1) ^ 4 * stD_C4 12 P k₀ κ) (fun P Nc k₀ κ L l₀ Cp c C hC => by
      have := stD_C4_one 12 P k₀ κ
      have : 0 ≤ (L:ℝ) ^ 8 * (16 * C * (1 + l₀ / |k₀|) * |c| + 1) ^ 4 * stD_C4 12 P k₀ κ := by positivity
      linarith) ?_
    (stD_lvl11 (fun C q L _ c _ _ B => stD_Kd C q L c B + 2 * stD_KS q (c * (1 + B)) + ((stD_e8 q.P)⁻¹ + 64)) h2f)
  rintro E hE C hC ⟨h2, hK⟩ γ A hA B s
  have hg := hE.g0
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  have e8 := inv_pos.2 (stD_e8_pos E.q.P)
  have K0 := stD_KS_one hcB hE.k0
  have Kd0 : 0 ≤ stD_Kd C E.q E.L E.c E.B := by
    have := (stD_K4_le (by linarith : 0 ≤ C) hcB hE.k0).1
    unfold stD_Kd
    have : 0 ≤ 12 * (E.L:ℝ) ^ 4 * ((16 * C * (1 + E.q.l₀ / |E.q.k₀|) * |E.c| + 1) * |1 + E.B|) := by positivity
    linarith
  obtain ⟨δ, hd0, hd1, hd2, hd3, hd4⟩ := stD_dl_ex hE hC (fun s A A' φ b => (h2 s A A' φ).2.1 b) ((mul_le_mul_of_nonneg_right (by linarith) g0).trans hK) hA.up s
  have hep := stD_ep_pos hE s
  set D := 16 * C * (1 + E.q.l₀ / |E.q.k₀|) * |E.c| + 1 with hD
  have hD1 : 0 ≤ D := by positivity
  have hj : E.j + 1 ≤ E.N := by have := hE.sc.hj; omega
  set U := E.fU A with hU
  set W : E.Bk → E.Fn := fun b => st_WB (E.w + E.Γ) U b with hWdef
  have hW : ∀ b, ContDiff ℝ ∞ (W b) := fun b => stD_WB_smooth (fun x => (h2e E hE U U x).2.2.2.smooth) b
  have eq : (fun φ => E.fItB A B φ - st_I (E.w + E.Γ) U B φ) = fun φ => Complex.exp (-st_Vb U B φ) *
      ∑ S ∈ (st_pre {B} : Finset E.Bk).powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, W b φ := by
    funext φ
    have e1 : E.fItB A B φ = ∏ b ∈ (st_pre {B} : Finset E.Bk), Complex.exp (-st_Vb U b φ) * (1 + W b φ) := by rw [st_Env.fItB, Finset.prod_apply]; rfl
    have e2 : Complex.exp (-st_Vb U B φ) = ∏ b ∈ (st_pre {B} : Finset E.Bk), Complex.exp (-st_Vb U b φ) := by
      rw [stD_Vb_sum hE, ← sum_neg_distrib, Complex.exp_sum]
    have e3 : st_I (E.w + E.Γ) U B φ = (∏ b ∈ (st_pre {B} : Finset E.Bk), Complex.exp (-st_Vb U b φ)) * (1 + ∑ b ∈ (st_pre {B} : Finset E.Bk), W b φ) := by
      rw [st_I, e2, stD_WB_sum hE]
    rw [e1, e3, e2, lat_map5]
  refine stD_Bdp_of fun φ => ?_
  rw [eq]
  have sP : ∀ S : Finset E.Bk, ContDiff ℝ ∞ (fun φ => ∏ b ∈ S, W b φ) := fun S => contDiff_prod fun b _ => hW b
  have sS : ContDiff ℝ ∞ (fun φ => ∑ S ∈ (st_pre {B} : Finset E.Bk).powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, W b φ) := ContDiff.sum fun S _ => sP S
  set Q := 1 + E.php s (st_nb 15 B) φ with hQ
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right (apply_nonneg _ _)
  have hQ0 : 0 ≤ Q := by linarith
  set f : E.Bk → ℝ := fun b => (E.Tp s (W b) φ).toReal with hf
  have f0 : ∀ b, 0 ≤ f b := fun b => ENNReal.toReal_nonneg
  have hfw : ∀ b ∈ (st_pre {B} : Finset E.Bk), E.Tp s (W b) φ = ENNReal.ofReal (f b) := fun b hb =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hd4 B φ b hb))).symm
  have hcard : (st_pre {B} : Finset E.Bk).card ≤ E.L ^ 4 := (stD_pre_card hj B).le
  have key := lat_map5_bound (st_pre {B} : Finset E.Bk) hcard hd0 hQ0 f (fun b _ => f0 b)
    (fun b hb => ENNReal.toReal_le_of_le_ofReal (by positivity) (hd4 B φ b hb))
  have TS : E.Tp s (fun φ => ∑ S ∈ (st_pre {B} : Finset E.Bk).powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, W b φ) φ ≤
      ENNReal.ofReal ((E.L:ℝ) ^ 8 * D ^ 4 * E.ep s ^ 4 * (Q ^ 12 * Real.exp (E.g ^ (1 / 50 : ℝ) * Q ^ 2))) := by
    refine (stD_T_sum _ _ (fun S _ => sP S) φ).2.trans ?_
    refine le_trans (b := ENNReal.ofReal (∑ S ∈ (st_pre {B} : Finset E.Bk).powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, f b)) ?_ ?_
    · rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => prod_nonneg fun b _ => f0 b)]
      refine sum_le_sum fun S hS => ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun b _ => f0 b)]
      refine (norm_T_prod_le _ S (fun b _ => hW b) φ).trans (le_of_eq (prod_congr rfl fun b hb => hfw b ?_))
      exact mem_powerset.1 (mem_filter.1 hS).1 hb
    · refine ENNReal.ofReal_le_ofReal (key.trans ?_)
      have d1 : δ ^ 2 ≤ D ^ 4 * E.ep s ^ 4 := by
        calc δ ^ 2 ≤ ((D * E.ep s) ^ 2) ^ 2 := pow_le_pow_left₀ hd0 hd2 2
          _ = _ := by ring
      have d2 : 6 * ((E.L ^ 4 : ℕ) : ℝ) * δ ^ (1 / 6 : ℝ) * Q ≤ E.g ^ (1 / 50 : ℝ) * Q ^ 2 := by
        have d3 : δ ^ (1 / 6 : ℝ) ≤ δ ^ (1 / 12 : ℝ) := by
          rcases eq_or_lt_of_le hd0 with h | h
          · rw [← h]; norm_num
          · exact Real.rpow_le_rpow_of_exponent_ge h hd1 (by norm_num)
        have d4 : 0 ≤ δ ^ (1 / 12 : ℝ) := Real.rpow_nonneg hd0 _
        have d5 : 0 ≤ E.g ^ (1 / 50 : ℝ) := by positivity
        push_cast
        calc _ ≤ 12 * (E.L:ℝ) ^ 4 * δ ^ (1 / 12 : ℝ) * Q := by gcongr; norm_num
          _ ≤ E.g ^ (1 / 50 : ℝ) * Q := by gcongr
          _ ≤ E.g ^ (1 / 50 : ℝ) * Q ^ 2 := by gcongr; nlinarith
      calc _ ≤ ((E.L ^ 4 : ℕ) : ℝ) ^ 2 * (D ^ 4 * E.ep s ^ 4) * Q ^ 12 * Real.exp (E.g ^ (1 / 50 : ℝ) * Q ^ 2) := by gcongr
        _ = _ := by push_cast; ring
  have st := stD_stabp hE hK (by linarith) (by linarith) hA.up B s φ 12
  have hc4 := stD_C4_one 12 E.q.P E.q.k₀ E.q.κ
  have R0 : 0 ≤ E.Rp s (1 / 2) {B} φ := by
    cases s
    · exact Real.rpow_nonneg (by show 0 ≤ st_RG E.q {B} φ; rw [st_RG]; exact (Real.exp_pos _).le) _
    · rw [stD_Rp_true]; exact prod_nonneg fun _ _ => (Real.exp_pos _).le
  refine (norm_T_mul_le _ (stD_exp_smooth (stD_VX_smooth U (st_bl B))) sS φ).trans ((mul_le_mul_right TS _).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), mul_left_comm, mul_comm _ (ENNReal.ofReal (Q ^ 12 * _))]
  refine (mul_le_mul_right st _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ E.ep s ^ 4 * E.Rp s (1 / 2) {B} φ := by positivity
  calc _ = (E.L:ℝ) ^ 8 * D ^ 4 * stD_C4 12 E.q.P E.q.k₀ E.q.κ * (E.ep s ^ 4 * E.Rp s (1 / 2) {B} φ) := by ring
    _ ≤ (1 + (E.L:ℝ) ^ 8 * D ^ 4 * stD_C4 12 E.q.P E.q.k₀ E.q.κ) * (E.ep s ^ 4 * E.Rp s (1 / 2) {B} φ) := by gcongr; linarith
    _ = _ := by ring

theorem st_4j (h2e : Spec2e) (h2f : Spec2f) : Spec4j := by
  refine ⟨?_, stD_4j2 h2e h2f⟩
  refine st_lvl0_mono (fun C => C) (fun C hC => hC) ?_ (st_lvl0_and (stD_4j1 (st_4i h2e h2f)) (st_4n h2e h2f 0))
  rintro E hE C hC ⟨⟨C₁, a1, a1', h1⟩, C₂, a2, a2', h2⟩ γ A hA B s
  have R0 : ∀ φ, 0 ≤ E.Rp s (1 / 2) {B} φ := fun φ => by
    cases s
    · exact Real.rpow_nonneg (by show 0 ≤ st_RG E.q {B} φ; rw [st_RG]; exact (Real.exp_pos _).le) _
    · rw [stD_Rp_true]; exact prod_nonneg fun _ _ => (Real.exp_pos _).le
  have h3 : ∀ A : E.Pot, E.Gdp E.c A → ∀ φ, E.Tp s (st_I (E.w + E.Γ) A B) φ + E.Tp s (fun ψ => Complex.exp (-st_Vb A B ψ)) φ ≤
      ENNReal.ofReal (C * E.Rp s (1 / 2) {B} φ) := fun A hA φ => by
    have := h2 A hA B s φ
    rw [pow_zero, ENNReal.ofReal_one, one_mul] at this
    exact this.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right a2' (R0 φ)))
  refine ⟨?_, stD_Bdp_of fun φ => le_self_add.trans (h3 _ hA.up φ), stD_Bdp_of fun φ => le_add_self.trans (h3 _ hA.v φ)⟩
  have := h1 γ A hA B s
  cases s
  · exact le_trans this (ENNReal.ofReal_le_ofReal a1')
  · exact fun φ => (this φ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right a1' (R0 φ)))
end
end Rg
