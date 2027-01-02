import RealTime.AdsMVg
import RealTime.SoftPj
/-!
# The family of tori, with the constant of the mass renormalisation
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.AdsM.V
open RealTime.Heavy.N RealTime.Mass.N Rg.sY_Idx
open Rg RealTime.Mass
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat

set_option maxHeartbeats 6000000 in
open RealTime.Heavy Rg.sY_Idx in
/-- **The family.**  As `Soft.V.familyA`, and the same tori serve also the potentials `q(y₃)`; the clause says that `z_*(a) / log(1/a)^{1/3}` converges, to a number that is the same for all `pw`. -/
theorem familyA (ha : crit_a) (hc : crit_c) (hl : crit_lim) (hy : crit_asy) :
    ∃ (Nc L : ℕ) (q : st_Prm) (Cp CR Cg Ct ls Kc : ℝ), 6 ≤ Ct ∧ 0 < ls ∧ 0 < Cg ∧ 0 < Kc ∧ ∀ l, 0 < l → l ≤ ls → ∀ νc, Critical (crit_rho l νc) 1 → ∃ r ρ : ℝ, 1 / 2 ≤ r ∧ |r - 1| ≤ 2 * Cg * l ∧ 0 < ρ ∧ |ρ - 1| ≤ Kc * RealTime.Soft.P.eta (2 * l) ∧
      ∀ pw, 10 ≤ pw → ∃ F : sm_Fam, F.Nc = Nc ∧ F.L = L ∧ F.q = q ∧ F.Cp = Cp ∧ F.CR = CR ∧ F.Cg = Cg ∧ F.Ct = Ct ∧ F.l = l ∧ F.νc = νc ∧ F.r = r ∧ F.pw = pw ∧
        Tendsto (fun a => F.zs a / bx_LL a ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 ((l * r ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ)) ∧
        (∀ C₁, Ct ≤ C₁ → sm_Base { F with Ct := C₁ } ∧ RealTime.Heavy.N.sm_BaseH { F with Ct := C₁ }) ∧
        (∀ Pv : Soft.V.Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ Soft.V.BaseV { F with Ct := C₁ } Pv) ∧
        ∀ Pv : Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ BaseV { F with Ct := C₁ } Pv := by
  obtain ⟨L, nL, l₀, κ, ρ₀, Cp, CL, CR, Cc, Mc, hL, -, -, -, -, -, -, -, -, ⟨⟨⟨⟨⟨Ha, Hc⟩, Hl⟩, Hy⟩, Hp⟩, Hf⟩⟩ :=
    fl_ex (flA_use (fl_and (fl_and (fl_and (fl_and (fl_and ha hc) hl) hy) RealTime.Soft.P.P_conv) hflowlast)) (P := 8) (Nc := 44) (by norm_num) (by norm_num) one_pos le_rfl 100
  have hL' : (100 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨Cg, l1, Cg0, l10, Ha⟩ := Ha
  obtain ⟨C', l2, C'0, l20, Hc⟩ := Hc Cg Cg0
  obtain ⟨l3, l30, Hl⟩ := Hl Cg Cg0
  obtain ⟨l4, l40, Hy⟩ := Hy Cg Cg0
  obtain ⟨l5, Kc, l50, Kc0, Hp⟩ := Hp Cg Cg0
  obtain ⟨δ, δ0, Hf⟩ := Hf (by norm_num)
  set Ct0 := 2 * (4 + 32 * C') with hCt0
  obtain ⟨Cz, gs, Cz0, gs0, Hf⟩ := Hf (max 1 Cg) 200 (le_max_left _ _) (by norm_num)
  have L1' : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have L0 : (0 : ℝ) < L := by linarith
  refine ⟨44, L, ⟨8, l₀, 1, κ, ρ₀⟩, Cp, CR, Cg, Ct0, min (min (min l1 l2) (min l3 (min l4 l5))) (min (gs / 2) (min (1 / (8 * Cg)) (1 / 2))), Kc, by linarith, by positivity, Cg0, Kc0, ?_⟩
  intro l l0 hls νc cν
  simp only [le_min_iff] at hls
  obtain ⟨⟨⟨h1, h2⟩, h3, h4, h8⟩, h5, h6, h7⟩ := hls
  have h6 : 8 * Cg * l ≤ 1 := by rw [le_div_iff₀ (by positivity)] at h6; linarith
  obtain ⟨zi, νi, hz, Hl⟩ := Hl l l0 h3
  have Hl := Hl 1 L1'
  obtain ⟨nc, cn, -, Hc⟩ := Hc l l0 h2
  have en : nc = νc := by
    have := (sh_crit_unique l0).unique cn cν
    linarith
  subst en
  have hz' := abs_le.1 hz
  obtain ⟨ρ, ρ0, ρ1, Hp⟩ := Hp l l0 h8
  refine ⟨1 + zi, ρ, by linarith, by rw [add_sub_cancel_left]; linarith, ρ0, ρ1, fun pw hpw => ?_⟩
  have m2p : ∀ N : ℕ, 0 ≤ ((L : ℝ) ^ (2 * N))⁻¹ := fun N => by positivity
  have D : ∀ N : ℕ, ∃ (gb : ℕ → ℝ) (V : ℕ → ℝ × ℝ × ℝ) (K : ∀ j, st_Act L N j), 2 ≤ N → crit_Good 44 L N ⟨8, l₀, 1, κ, ρ₀⟩ Cp CR Cg l 1 ((L : ℝ) ^ (2 * N))⁻¹ gb V K := fun N => by
    by_cases hN : 2 ≤ N
    · obtain ⟨gb, V, K, h⟩ := Ha l l0 h1 N hN 1 _ L1' le_rfl (m2p N) le_rfl
      exact ⟨gb, V, K, fun _ => h⟩
    · exact ⟨0, 0, fun _ => 0, fun h => absurd h hN⟩
  choose GB VV KK good using D
  obtain ⟨N, N2, hN⟩ := sm_N (L := L) (by omega) (pw + 3)
  have Good := fun a => good (N a) (N2 a)
  have N1 : ∀ᶠ a in 𝓝[>] 0, bx_LL a ≤ a * (L : ℝ) ^ N a ∧ (N a : ℝ) ≤ 2 * bx_LL a := by
    filter_upwards [hN, sm_LL.eventually_ge_atTop 1] with a h l1
    exact ⟨(le_self_pow₀ l1 (by omega)).trans h.1, h.2.2⟩
  have g01 : ∀ a, GB (N a) 0 ≤ 2 * l := fun a => (Good a).g0 (by have := N2 a; omega) l0 (by linarith)
  have gdec : ∀ a j, j < N a → GB (N a) j ≤ GB (N a) 0 := fun a j hj => by have := ((Good a).near 0 j (by omega)).1; rwa [zero_add] at this
  obtain ⟨J, hJ, hgL⟩ := sm_J (L := L) (by omega) l0 Cg0 (N := N) (gb := fun a => GB (N a)) N1
    (Eventually.of_forall fun a => ⟨fun j hj => ⟨(Good a).pos j hj, (gdec a j hj).trans ((g01 a).trans (by linarith)), ((Good a).asy j hj).2⟩, fun j hj => ((Good a).ratio j hj).1⟩)
    (fun ε ε0 => by
      obtain ⟨T, hT⟩ := Hy ε ε0
      exact ⟨T, Eventually.of_forall fun a => hT l l0 h4 (N a) (N2 a) 1 _ L1' le_rfl (m2p _) le_rfl _ _ _ (Good a)⟩)
  have gpos : ∀ᶠ a in 𝓝[>] 0, 0 < GB (N a) (J a) := hJ.mono fun a h => (Good a).pos _ (by omega)
  have g0 : Tendsto (fun a => GB (N a) (J a)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, gpos⟩
    have := hgL.mul (tendsto_inv_atTop_zero.comp sm_LL)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [sm_LL.eventually_gt_atTop 0] with a h
    simp only [Function.comp]; field_simp
  obtain ⟨mm, hmm⟩ := sm_mm (L := L) (by omega) (N1.mono fun a h => h.1) g0 (hJ.mono fun a h => h.2.2.1)
  -- the constant of the renormalisation
  have zlim : Tendsto (fun a => (RealTime.Soft.P.pG 44 L (N a) (J a) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 ((L : ℝ) ^ (2 * N a))⁻¹ (VV (N a)) (KK (N a)))⁻¹ / bx_LL a ^ (1 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 ((l * (1 + zi) ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ)) := by
    have c00 : 0 < 8 * Real.pi ^ 2 / 9 := by positivity
    have zb : ∀ a, 1 / 2 ≤ 1 + (VV (N a) 0).2.1 := fun a => by
      have h := (abs_le.1 ((Good a).z_le 0 (by have := N2 a; omega)).1).1
      have : Cg * GB (N a) 0 ≤ Cg * (2 * l) := by have := g01 a; gcongr
      linarith
    have e0 : ∀ a, GB (N a) 0 = l * (1 + (VV (N a) 0).2.1) ^ 2 := fun a => (Good a).start.1.trans (Good a).start.2
    have lo : ∀ a j, j < N a → l / 4 / 2 ^ j ≤ GB (N a) j := fun a j => by
      induction j with
      | zero => intro _; rw [e0, pow_zero, div_one]; nlinarith [zb a, mul_nonneg l0.le (show 0 ≤ (1 + (VV (N a) 0).2.1) ^ 2 - 1 / 4 by nlinarith [zb a])]
      | succ j ih =>
        intro hj
        have := ((Good a).ratio j hj).1
        have q := ih (by omega)
        calc _ = l / 4 / 2 ^ j / 2 := by rw [pow_succ]; field_simp
          _ ≤ GB (N a) j / 2 := by gcongr
          _ ≤ _ := this
    have Jinf : ∀ i : ℕ, ∀ᶠ a in 𝓝[>] 0, i ≤ J a := fun i => by
      filter_upwards [hJ, (g0.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (show 0 < l / 4 / 2 ^ i by positivity))] with a h h'
      by_contra hn
      push Not at hn
      have q := lo a (J a) (by omega)
      have : l / 4 / 2 ^ i ≤ l / 4 / 2 ^ J a := by gcongr; norm_num
      linarith
    have z0 : Tendsto (fun a => (VV (N a) 0).2.1) (𝓝[>] 0) (𝓝 zi) := by
      rw [Metric.tendsto_nhds]
      intro ε ε0
      obtain ⟨N₀, h⟩ := Hl (ε / 2) (by positivity)
      filter_upwards [Jinf N₀, hJ] with a h1 h2
      have := (h (N a) (by omega) 1 _ le_rfl le_rfl (m2p _) le_rfl _ _ _ (Good a)).1
      rw [Real.dist_eq]; linarith
    have gl : Tendsto (fun a => GB (N a) 0) (𝓝[>] 0) (𝓝 (l * (1 + zi) ^ 2)) := (((z0.const_add 1).pow 2).const_mul l).congr fun a => (e0 a).symm
    have pl : Tendsto (fun a => RealTime.Soft.P.pG 44 L (N a) (J a) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 ((L : ℝ) ^ (2 * N a))⁻¹ (VV (N a)) (KK (N a)) / (GB (N a) (J a) / GB (N a) 0) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 ρ) := by
      rw [Metric.tendsto_nhds]
      intro ε ε0
      obtain ⟨N₀, i₀, h⟩ := Hp (ε / 2) (by positivity)
      filter_upwards [Jinf N₀, Jinf i₀, hJ] with a h1 h2 h3
      have := h (N a) (by omega) _ (m2p _) le_rfl _ _ _ (Good a) (J a) h2 h3.2.1
      rw [Real.dist_eq]; linarith
    have ql := ((gl.div hgL c00.ne').rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))).div pl ρ0.ne'
    refine ql.congr' ?_
    filter_upwards [gpos, sm_LL.eventually_gt_atTop 0] with a gp LL0
    have g00 : 0 < GB (N a) 0 := (Good a).pos 0 (by have := N2 a; omega)
    simp only [Pi.div_apply]
    rw [Real.div_rpow g00.le (by positivity), Real.div_rpow gp.le g00.le, Real.mul_rpow gp.le LL0.le]
    have x1 : 0 < GB (N a) 0 ^ (1 / 3 : ℝ) := by positivity
    have x2 : 0 < GB (N a) (J a) ^ (1 / 3 : ℝ) := by positivity
    have x3 : 0 < bx_LL a ^ (1 / 3 : ℝ) := by positivity
    generalize RealTime.Soft.P.pG 44 L (N a) (J a) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 ((L : ℝ) ^ (2 * N a))⁻¹ (VV (N a)) (KK (N a)) = p
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · field_simp
  refine ⟨{ Nc := 44, L := L, ne := nL, q := ⟨8, l₀, 1, κ, ρ₀⟩, Cp := Cp, CR := CR, Cg := Cg, l := l, νc := nc, r := 1 + zi, Ct := Ct0, pw := pw, N := N, J := J, mm := mm, gb := fun a => GB (N a), V := fun a => VV (N a), K := fun a => KK (N a) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, zlim, fun Ct hCt => ?_, fun Pv => ?_, fun Pv => ?_⟩
  · obtain ⟨B, C, B1, C0, Hf⟩ := Hf (6 * Ct) (by linarith)
    have Ctp : 0 < Ct := by linarith
    let F : sm_Fam := { Nc := 44, L := L, ne := nL, q := ⟨8, l₀, 1, κ, ρ₀⟩, Cp := Cp, CR := CR, Cg := Cg, l := l, νc := nc, r := 1 + zi, Ct := Ct, pw := pw, N := N, J := J, mm := mm, gb := fun a => GB (N a), V := fun a => VV (N a), K := fun a => KK (N a) }
    show sm_Base F ∧ sm_BaseH F
    have c00 : 0 < 8 * Real.pi ^ 2 / 9 := by positivity
    have hra : Tendsto F.ra (𝓝[>] 0) (𝓝 (1 + zi)) := by
      rw [Metric.tendsto_nhds]
      intro ε ε0
      obtain ⟨N₀, h⟩ := Hl (ε / 2) (by positivity)
      have : ∀ᶠ a in 𝓝[>] 0, N₀ ≤ N a := by
        filter_upwards [N1, hJ, sm_pos, sm_LL.eventually_ge_atTop 1, sm_inv.eventually_ge_atTop ((L : ℝ) ^ N₀)] with a h1 h2 a0 l1 h3
        rw [← pow_le_pow_iff_right₀ (show 1 < (L : ℝ) by linarith)]
        rw [le_div_iff₀ a0] at h3
        have : a * (L : ℝ) ^ N₀ ≤ a * (L : ℝ) ^ N a := by linarith [h1.1]
        exact le_of_mul_le_mul_left this a0
      filter_upwards [this] with a hN₀
      have := (h (N a) hN₀ 1 _ le_rfl le_rfl (m2p _) le_rfl _ _ _ (Good a)).1
      rw [Real.dist_eq]
      show |1 + (VV (N a) 0).2.1 - (1 + zi)| < ε
      rw [add_sub_add_left_eq_sub]; linarith
    have ra2 : ∀ᶠ a in 𝓝[>] 0, 1 / 2 ≤ F.ra a ∧ F.ra a ≤ 3 / 2 := by
      refine Eventually.of_forall fun a => ?_
      have h := (abs_le.1 ((Good a).z_le 0 (by have := N2 a; omega)).1)
      have g := g01 a
      have : Cg * GB (N a) 0 ≤ Cg * (2 * l) := by gcongr
      show 1 / 2 ≤ 1 + (VV (N a) 0).2.1 ∧ 1 + (VV (N a) 0).2.1 ≤ 3 / 2
      constructor <;> linarith [h.1, h.2]
    have g1l : ∀ a, 0 < GB (N a) 0 ∧ GB (N a) 0 ≤ 1 := fun a => ⟨(Good a).pos 0 (by have := N2 a; omega), (g01 a).trans (by linarith)⟩
    have hg0 : ∀ᶠ a in 𝓝[>] 0, l / 4 ≤ GB (N a) 0 := by
      filter_upwards [ra2] with a h
      have e : GB (N a) 0 = l * (F.ra a) ^ 2 := (Good a).start.1.trans (Good a).start.2
      have q : 1 / 4 ≤ F.ra a ^ 2 := by nlinarith [h.1]
      rw [e]; nlinarith
    have hside : ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ (pw + 3) ≤ F.side a ∧ F.side a ≤ L * bx_LL a ^ (pw + 3) := hN.mono fun a h => ⟨h.1, h.2.1⟩
    have hcr : ∀ a, |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ C' * (N a : ℝ) ^ 3 / (L : ℝ) ^ (2 * N a) := fun a =>
      Hc (N a) (N2 a) 1 _ L1' le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))) le_rfl _ _ _ (Good a)
    have hbg : ∀ a, fl_Bgd (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)) CR (max 1 Cg) (F.gb a) (F.Vb a) (F.K a) (F.γ a) := fun a =>
      crit_bgd (Good a) (by have := N2 a; omega) (le_max_right _ _)
    have hok : ∀ a, (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)).Ok := fun a =>
      crit_ok (by have := N2 a; omega) (by omega) (by show 80 + 2 * 8 < L; omega) L1' le_rfl (m2p _) le_rfl
    have hm2 : ∀ a, F.m2 a * (L : ℝ) ^ (2 * N a) = 1 := fun a => inv_mul_cancel₀ (by positivity)
    have hG : ∀ a, (4 * F.Vb a (F.J a) 0 four).re = F.G a := fun a => congrArg Prod.fst (ct_crd_V (L := L) (N := N a) (F.V a (F.J a)))
    -- the flow and the last step
    have H : ∀ k M : ℝ, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C2 : ℝ) (c2 : ℕ), 0 < C2 ∧ ∀ᶠ a in 𝓝[>] 0,
        (Cz⁻¹ * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ) ≤ F.p a ∧ F.p a ≤ Cz * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ)) ∧
        ∀ t, fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) → (∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a) →
          sh_Out (F.par a) a C B (6 * Ct) δ (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.Vb a 0) (F.Vb a (F.J a)) (F.fl a t).1 (F.K a (F.J a)) (F.fl a t).2 ∧
          sh_LastOut (F.par a) (F.mm k a) a C2 c2 M (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (fl_V0 (F.Vb a 0) (F.tl a t)) (F.fl a t).1 (F.fl a t).2 := fun k M k0 k1 M1 => by
      obtain ⟨C2, g1, c2, C20, g10, Hf⟩ := Hf k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      have g0' : Tendsto (fun a => GB (N a) (J a)) (𝓝[>] 0) (𝓝 0) := g0.mono_right nhdsWithin_le_nhds
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, hmm k k0 k1, g0'.eventually (gt_mem_nhds g10)] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ ⟨m1, m2, m3, m4⟩ gs
      have R := Hf (N a) (J a) (mm k a) 1 0 (F.m2 a) j1 m1 (hok a) (by rw [hm2]; exact inv_le_one_of_one_le₀ (le_max_left _ _)) (by rw [hm2]; exact le_max_left _ _)
        (F.gb a) (F.Vb a) (F.K a) (F.γ a) ((g01 a).trans (by linarith)) gs.le (hbg a) (by
          have s : 1 ≤ (a * (L : ℝ) ^ N a) ^ 2 := one_le_pow₀ (l1.trans n1.1)
          have gp : 0 < GB (N a) (J a) := (Good a).pos _ (by omega)
          have : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ a ^ 2 * (GB (N a) (J a) * (L : ℝ) ^ (2 * N a)) := by
            calc _ ≤ GB (N a) (J a) * 1 := by rw [mul_one]; exact j3
              _ ≤ GB (N a) (J a) * (a * (L : ℝ) ^ N a) ^ 2 := by gcongr
              _ = _ := by ring
          exact le_of_mul_le_mul_left this (by positivity))
      refine ⟨R.1, fun t lu sz => ?_⟩
      have Q := R.2 a (F.tl a t) (F.om a) lu sz m2 m3 m4
      have e := hG a
      rw [← e]
      exact Q
    have hzs : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ F.zs a ∧ F.zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ) := by
      obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
      refine ⟨Cz⁻¹ * (l / (8 * (8 * Real.pi ^ 2 / 9))) ^ (1 / 3 : ℝ), Cz * (2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ), ?_, ?_⟩
      rotate_left
      · filter_upwards [H, gpos, hg0, sm_LL.eventually_gt_atTop 0, hgL.eventually (Icc_mem_nhds (show 8 * Real.pi ^ 2 / 9 / 2 < 8 * Real.pi ^ 2 / 9 by linarith) (show 8 * Real.pi ^ 2 / 9 < 2 * (8 * Real.pi ^ 2 / 9) by linarith))]
          with a h gp g0 l1 hh
        have := sm_zs_bd Cz0 gp (g1l a).1 l1 l0 c00 h.1.1 h.1.2 hh.1 hh.2 g0 (g1l a).2
        exact ⟨this.1, this.2.1⟩
      · positivity
    have zs1 : ∀ᶠ a in 𝓝[>] 0, 1 ≤ F.zs a := by
      obtain ⟨c, _, c0, h⟩ := hzs
      have := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sm_LL).const_mul_atTop c0
      filter_upwards [h, this.eventually_ge_atTop 1] with a h h'
      exact h'.trans h.1
    have hlump : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
      have LL0 : 0 < bx_LL a := by linarith
      have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
      have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
      have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
      have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
      refine ⟨sm_lump F (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' ≤ Ct by linarith) ?_ ?_ ht, fun x => ?_⟩
      · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
        calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
              gcongr
              · linarith
              · exact (hcr a).trans (by gcongr)
          _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
          _ ≤ _ := by gcongr
      · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
        exact (sq_le_one_iff₀ (by positivity)).1 this
      · have th := Rg.sm_th_le F l1 (by
          rw [div_le_one (by positivity)]
          have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
          nlinarith) x
        have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
        have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
        have gp1 : 0 < F.g a := gp
        have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
        have Ct0 : 0 < Ct := by positivity
        calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
          _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
          _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
          _ = _ := by ring
    have hlumpN : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngH F a t → fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
      have LL0 : 0 < bx_LL a := by linarith
      have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
      have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
      have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
      have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
      refine ⟨sm_lumpN F (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 2 * (4 + 32 * C') ≤ Ct by linarith) ?_ ?_ ht, fun x => ?_⟩
      · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
        calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
              gcongr
              · linarith
              · exact (hcr a).trans (by gcongr)
          _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
          _ ≤ _ := by gcongr
      · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
        exact (sq_le_one_iff₀ (by positivity)).1 this
      · have th := Rg.sm_th_le F l1 (by
          rw [div_le_one (by positivity)]
          have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
          nlinarith) x
        have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
        have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
        have gp1 : 0 < F.g a := gp
        have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
        have Ct0 : 0 < Ct := by positivity
        calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
          _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
          _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
          _ = _ := by ring
    refine ⟨?_, { lump := ⟨200, hlumpN.mono fun a h t ht => (h t ht).1⟩, last := fun k M k0 k1 M1 => ?_ }⟩
    rotate_left
    · obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      filter_upwards [H, hlumpN] with a h h' t ht
      exact (h.2 t (h' t ht).1 (h' t ht).2).2
    exact {
      P8 := le_rfl
      Nc := by show 8 * 8 + 24 ≤ 2 * 44; norm_num
      L1 := by show 81 ≤ L; omega
      L2 := by show 80 + 2 * 8 < L; omega
      pw := hpw
      l0 := l0
      l1 := by show l ≤ 1; linarith
      r0 := ⟨by show 1 / 2 ≤ 1 + zi; linarith, by show 1 + zi ≤ 2; linarith⟩
      Ct := by show 0 < Ct; positivity
      crit := cν
      side := hside
      good := Eventually.of_forall Good
      ra := hra
      cr := ⟨C', Eventually.of_forall hcr⟩
      g := hgL
      G := by
        have x0 : Tendsto (fun a => |F.g a * Real.log (F.g a)|) (𝓝[>] 0) (𝓝 0) := by
          have k : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by simpa using Real.continuous_mul_log.abs.tendsto 0
          exact k.comp (g0.mono_right nhdsWithin_le_nhds)
        have y := (hgL.mul x0).const_mul Cg
        rw [mul_zero, mul_zero] at y
        have d : Tendsto (fun a => F.G a * bx_LL a - F.g a * bx_LL a) (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ y
          filter_upwards [hJ, gpos, sm_LL.eventually_gt_atTop 0] with a h gp l1
          have k := (Good a).g_near (J a) (by omega)
          have gp' : 0 < F.g a := gp
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos l1, abs_mul, abs_of_pos gp']
          calc _ ≤ Cg * (F.g a ^ 2 * |Real.log (F.g a)|) * bx_LL a := by gcongr; exact k
            _ = _ := by show _ = Cg * (F.g a * bx_LL a * (F.g a * |Real.log (F.g a)|)); ring
        have := d.add hgL
        rw [zero_add] at this
        refine this.congr fun a => ?_
        show F.G a * bx_LL a - F.g a * bx_LL a + F.g a * bx_LL a = _
        ring
      J := hJ
      mm := hmm
      zs := hzs
      lump := ⟨200, hlump.mono fun a h t ht => (h t ht).1⟩
      out := by
        obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
        refine ⟨δ, B, C, 6 * Ct, δ0, ?_⟩
        filter_upwards [H, hlump] with a h h' t ht
        exact (h.2 t (h' t ht).1 (h' t ht).2).1
      last := fun k M k0 k1 M1 => by
        obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
        refine ⟨C2, c2, C20, ?_⟩
        filter_upwards [H, hlump] with a h h' t ht
        exact (h.2 t (h' t ht).1 (h' t ht).2).2 }
  · obtain ⟨KL, RL, KL1, RL0, hKL⟩ := Soft.V.Wq_lip Pv
    have Λ1 := Pv.Λ1
    set Ct := Ct0 + Pv.Λ * KL with hCt
    refine ⟨Ct, ?_⟩
    have ΛK : 1 ≤ Pv.Λ * KL := one_le_mul_of_one_le_of_one_le Λ1 KL1
    obtain ⟨B, C, B1, C0, Hf⟩ := Hf (6 * Ct) (by linarith)
    have Ctp : 0 < Ct := by linarith
    let F : sm_Fam := { Nc := 44, L := L, ne := nL, q := ⟨8, l₀, 1, κ, ρ₀⟩, Cp := Cp, CR := CR, Cg := Cg, l := l, νc := nc, r := 1 + zi, Ct := Ct, pw := pw, N := N, J := J, mm := mm, gb := fun a => GB (N a), V := fun a => VV (N a), K := fun a => KK (N a) }
    show sm_Base F ∧ Soft.V.BaseV F Pv
    have c00 : 0 < 8 * Real.pi ^ 2 / 9 := by positivity
    have hra : Tendsto F.ra (𝓝[>] 0) (𝓝 (1 + zi)) := by
      rw [Metric.tendsto_nhds]
      intro ε ε0
      obtain ⟨N₀, h⟩ := Hl (ε / 2) (by positivity)
      have : ∀ᶠ a in 𝓝[>] 0, N₀ ≤ N a := by
        filter_upwards [N1, hJ, sm_pos, sm_LL.eventually_ge_atTop 1, sm_inv.eventually_ge_atTop ((L : ℝ) ^ N₀)] with a h1 h2 a0 l1 h3
        rw [← pow_le_pow_iff_right₀ (show 1 < (L : ℝ) by linarith)]
        rw [le_div_iff₀ a0] at h3
        have : a * (L : ℝ) ^ N₀ ≤ a * (L : ℝ) ^ N a := by linarith [h1.1]
        exact le_of_mul_le_mul_left this a0
      filter_upwards [this] with a hN₀
      have := (h (N a) hN₀ 1 _ le_rfl le_rfl (m2p _) le_rfl _ _ _ (Good a)).1
      rw [Real.dist_eq]
      show |1 + (VV (N a) 0).2.1 - (1 + zi)| < ε
      rw [add_sub_add_left_eq_sub]; linarith
    have ra2 : ∀ᶠ a in 𝓝[>] 0, 1 / 2 ≤ F.ra a ∧ F.ra a ≤ 3 / 2 := by
      refine Eventually.of_forall fun a => ?_
      have h := (abs_le.1 ((Good a).z_le 0 (by have := N2 a; omega)).1)
      have g := g01 a
      have : Cg * GB (N a) 0 ≤ Cg * (2 * l) := by gcongr
      show 1 / 2 ≤ 1 + (VV (N a) 0).2.1 ∧ 1 + (VV (N a) 0).2.1 ≤ 3 / 2
      constructor <;> linarith [h.1, h.2]
    have g1l : ∀ a, 0 < GB (N a) 0 ∧ GB (N a) 0 ≤ 1 := fun a => ⟨(Good a).pos 0 (by have := N2 a; omega), (g01 a).trans (by linarith)⟩
    have hg0 : ∀ᶠ a in 𝓝[>] 0, l / 4 ≤ GB (N a) 0 := by
      filter_upwards [ra2] with a h
      have e : GB (N a) 0 = l * (F.ra a) ^ 2 := (Good a).start.1.trans (Good a).start.2
      have q : 1 / 4 ≤ F.ra a ^ 2 := by nlinarith [h.1]
      rw [e]; nlinarith
    have hside : ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ (pw + 3) ≤ F.side a ∧ F.side a ≤ L * bx_LL a ^ (pw + 3) := hN.mono fun a h => ⟨h.1, h.2.1⟩
    have hcr : ∀ a, |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ C' * (N a : ℝ) ^ 3 / (L : ℝ) ^ (2 * N a) := fun a =>
      Hc (N a) (N2 a) 1 _ L1' le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))) le_rfl _ _ _ (Good a)
    have hbg : ∀ a, fl_Bgd (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)) CR (max 1 Cg) (F.gb a) (F.Vb a) (F.K a) (F.γ a) := fun a =>
      crit_bgd (Good a) (by have := N2 a; omega) (le_max_right _ _)
    have hok : ∀ a, (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)).Ok := fun a =>
      crit_ok (by have := N2 a; omega) (by omega) (by show 80 + 2 * 8 < L; omega) L1' le_rfl (m2p _) le_rfl
    have hm2 : ∀ a, F.m2 a * (L : ℝ) ^ (2 * N a) = 1 := fun a => inv_mul_cancel₀ (by positivity)
    have hG : ∀ a, (4 * F.Vb a (F.J a) 0 four).re = F.G a := fun a => congrArg Prod.fst (ct_crd_V (L := L) (N := N a) (F.V a (F.J a)))
    -- the flow and the last step
    have H : ∀ k M : ℝ, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C2 : ℝ) (c2 : ℕ), 0 < C2 ∧ ∀ᶠ a in 𝓝[>] 0,
        (Cz⁻¹ * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ) ≤ F.p a ∧ F.p a ≤ Cz * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ)) ∧
        ∀ tt : F.Site a → ℝ, fl_Lump (F.par a) a 200 tt (F.om a) → (∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a) →
          sh_Out (F.par a) a C B (6 * Ct) δ (F.g a) (F.G a) (F.p a) (tt) (F.om a) (F.Vb a 0) (F.Vb a (F.J a)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).1 (F.K a (F.J a)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).2 ∧
          sh_LastOut (F.par a) (F.mm k a) a C2 c2 M (F.g a) (F.G a) (F.p a) (tt) (F.om a) (fl_V0 (F.Vb a 0) (tt)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).1 (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).2 := fun k M k0 k1 M1 => by
      obtain ⟨C2, g1, c2, C20, g10, Hf⟩ := Hf k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      have g0' : Tendsto (fun a => GB (N a) (J a)) (𝓝[>] 0) (𝓝 0) := g0.mono_right nhdsWithin_le_nhds
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, hmm k k0 k1, g0'.eventually (gt_mem_nhds g10)] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ ⟨m1, m2, m3, m4⟩ gs
      have R := Hf (N a) (J a) (mm k a) 1 0 (F.m2 a) j1 m1 (hok a) (by rw [hm2]; exact inv_le_one_of_one_le₀ (le_max_left _ _)) (by rw [hm2]; exact le_max_left _ _)
        (F.gb a) (F.Vb a) (F.K a) (F.γ a) ((g01 a).trans (by linarith)) gs.le (hbg a) (by
          have s : 1 ≤ (a * (L : ℝ) ^ N a) ^ 2 := one_le_pow₀ (l1.trans n1.1)
          have gp : 0 < GB (N a) (J a) := (Good a).pos _ (by omega)
          have : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ a ^ 2 * (GB (N a) (J a) * (L : ℝ) ^ (2 * N a)) := by
            calc _ ≤ GB (N a) (J a) * 1 := by rw [mul_one]; exact j3
              _ ≤ GB (N a) (J a) * (a * (L : ℝ) ^ N a) ^ 2 := by gcongr
              _ = _ := by ring
          exact le_of_mul_le_mul_left this (by positivity))
      refine ⟨R.1, fun tt lu sz => ?_⟩
      have Q := R.2 a tt (F.om a) lu sz m2 m3 m4
      have e := hG a
      rw [← e]
      exact Q
    have hzs : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ F.zs a ∧ F.zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ) := by
      obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
      refine ⟨Cz⁻¹ * (l / (8 * (8 * Real.pi ^ 2 / 9))) ^ (1 / 3 : ℝ), Cz * (2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ), ?_, ?_⟩
      rotate_left
      · filter_upwards [H, gpos, hg0, sm_LL.eventually_gt_atTop 0, hgL.eventually (Icc_mem_nhds (show 8 * Real.pi ^ 2 / 9 / 2 < 8 * Real.pi ^ 2 / 9 by linarith) (show 8 * Real.pi ^ 2 / 9 < 2 * (8 * Real.pi ^ 2 / 9) by linarith))]
          with a h gp g0 l1 hh
        have := sm_zs_bd Cz0 gp (g1l a).1 l1 l0 c00 h.1.1 h.1.2 hh.1 hh.2 g0 (g1l a).2
        exact ⟨this.1, this.2.1⟩
      · positivity
    have zs1 : ∀ᶠ a in 𝓝[>] 0, 1 ≤ F.zs a := by
      obtain ⟨c, _, c0, h⟩ := hzs
      have := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sm_LL).const_mul_atTop c0
      filter_upwards [h, this.eventually_ge_atTop 1] with a h h'
      exact h'.trans h.1
    have hlump : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
      have LL0 : 0 < bx_LL a := by linarith
      have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
      have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
      have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
      have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
      refine ⟨sm_lump F (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' ≤ Ct by linarith) ?_ ?_ ht, fun x => ?_⟩
      · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
        calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
              gcongr
              · linarith
              · exact (hcr a).trans (by gcongr)
          _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
          _ ≤ _ := by gcongr
      · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
        exact (sq_le_one_iff₀ (by positivity)).1 this
      · have th := Rg.sm_th_le F l1 (by
          rw [div_le_one (by positivity)]
          have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
          nlinarith) x
        have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
        have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
        have gp1 : 0 < F.g a := gp
        have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
        have Ct0 : 0 < Ct := by positivity
        calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
          _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
          _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
          _ = _ := by ring
    have hlumpN : ∀ᶠ a in 𝓝[>] 0, ∀ t, Soft.V.RngV F Pv a t → fl_Lump (F.par a) a 200 (Soft.V.tlV F Pv a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
      filter_upwards [hside.mono fun a h => h.1, sm_LL.eventually_gt_atTop RL, sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a sd0 rl0 a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
      have LL0 : 0 < bx_LL a := by linarith
      have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
      have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
      have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
      have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
      have rl : RL < F.side a := rl0.trans_le ((le_self_pow₀ l1 (by omega)).trans sd0)
      refine ⟨Soft.V.lumpV F Pv KL1 (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' + Pv.Λ * KL ≤ Ct by linarith) (hKL F a a0 rl) ?_ ?_ ht, fun x => ?_⟩
      · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
        calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
              gcongr
              · linarith
              · exact (hcr a).trans (by gcongr)
          _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
          _ ≤ _ := by gcongr
      · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
        exact (sq_le_one_iff₀ (by positivity)).1 this
      · have th := Rg.sm_th_le F l1 (by
          rw [div_le_one (by positivity)]
          have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
          nlinarith) x
        have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
        have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
        have gp1 : 0 < F.g a := gp
        have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
        have Ct0 : 0 < Ct := by positivity
        calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
          _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
          _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
          _ = _ := by ring
    refine ⟨?_, { last := fun k M k0 k1 M1 => ?_ }⟩
    rotate_left
    · obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      filter_upwards [H, hlumpN] with a h h' t ht
      exact (h.2 _ (h' t ht).1 (h' t ht).2).2
    exact {
      P8 := le_rfl
      Nc := by show 8 * 8 + 24 ≤ 2 * 44; norm_num
      L1 := by show 81 ≤ L; omega
      L2 := by show 80 + 2 * 8 < L; omega
      pw := hpw
      l0 := l0
      l1 := by show l ≤ 1; linarith
      r0 := ⟨by show 1 / 2 ≤ 1 + zi; linarith, by show 1 + zi ≤ 2; linarith⟩
      Ct := by show 0 < Ct; positivity
      crit := cν
      side := hside
      good := Eventually.of_forall Good
      ra := hra
      cr := ⟨C', Eventually.of_forall hcr⟩
      g := hgL
      G := by
        have x0 : Tendsto (fun a => |F.g a * Real.log (F.g a)|) (𝓝[>] 0) (𝓝 0) := by
          have k : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by simpa using Real.continuous_mul_log.abs.tendsto 0
          exact k.comp (g0.mono_right nhdsWithin_le_nhds)
        have y := (hgL.mul x0).const_mul Cg
        rw [mul_zero, mul_zero] at y
        have d : Tendsto (fun a => F.G a * bx_LL a - F.g a * bx_LL a) (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ y
          filter_upwards [hJ, gpos, sm_LL.eventually_gt_atTop 0] with a h gp l1
          have k := (Good a).g_near (J a) (by omega)
          have gp' : 0 < F.g a := gp
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos l1, abs_mul, abs_of_pos gp']
          calc _ ≤ Cg * (F.g a ^ 2 * |Real.log (F.g a)|) * bx_LL a := by gcongr; exact k
            _ = _ := by show _ = Cg * (F.g a * bx_LL a * (F.g a * |Real.log (F.g a)|)); ring
        have := d.add hgL
        rw [zero_add] at this
        refine this.congr fun a => ?_
        show F.G a * bx_LL a - F.g a * bx_LL a + F.g a * bx_LL a = _
        ring
      J := hJ
      mm := hmm
      zs := hzs
      lump := ⟨200, hlump.mono fun a h t ht => (h t ht).1⟩
      out := by
        obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
        refine ⟨δ, B, C, 6 * Ct, δ0, ?_⟩
        filter_upwards [H, hlump] with a h h' t ht
        exact (h.2 _ (h' t ht).1 (h' t ht).2).1
      last := fun k M k0 k1 M1 => by
        obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
        refine ⟨C2, c2, C20, ?_⟩
        filter_upwards [H, hlump] with a h h' t ht
        exact (h.2 _ (h' t ht).1 (h' t ht).2).2 }
  · obtain ⟨KL, KL1, hKL⟩ := Wq_lip Pv
    have Λ1 := Pv.Λ1
    set Ct := Ct0 + Pv.Λ * KL with hCt
    refine ⟨Ct, ?_⟩
    have ΛK : 1 ≤ Pv.Λ * KL := one_le_mul_of_one_le_of_one_le Λ1 KL1
    obtain ⟨B, C, B1, C0, Hf⟩ := Hf (6 * Ct) (by linarith)
    have Ctp : 0 < Ct := by linarith
    let F : sm_Fam := { Nc := 44, L := L, ne := nL, q := ⟨8, l₀, 1, κ, ρ₀⟩, Cp := Cp, CR := CR, Cg := Cg, l := l, νc := nc, r := 1 + zi, Ct := Ct, pw := pw, N := N, J := J, mm := mm, gb := fun a => GB (N a), V := fun a => VV (N a), K := fun a => KK (N a) }
    show sm_Base F ∧ BaseV F Pv
    have c00 : 0 < 8 * Real.pi ^ 2 / 9 := by positivity
    have hra : Tendsto F.ra (𝓝[>] 0) (𝓝 (1 + zi)) := by
      rw [Metric.tendsto_nhds]
      intro ε ε0
      obtain ⟨N₀, h⟩ := Hl (ε / 2) (by positivity)
      have : ∀ᶠ a in 𝓝[>] 0, N₀ ≤ N a := by
        filter_upwards [N1, hJ, sm_pos, sm_LL.eventually_ge_atTop 1, sm_inv.eventually_ge_atTop ((L : ℝ) ^ N₀)] with a h1 h2 a0 l1 h3
        rw [← pow_le_pow_iff_right₀ (show 1 < (L : ℝ) by linarith)]
        rw [le_div_iff₀ a0] at h3
        have : a * (L : ℝ) ^ N₀ ≤ a * (L : ℝ) ^ N a := by linarith [h1.1]
        exact le_of_mul_le_mul_left this a0
      filter_upwards [this] with a hN₀
      have := (h (N a) hN₀ 1 _ le_rfl le_rfl (m2p _) le_rfl _ _ _ (Good a)).1
      rw [Real.dist_eq]
      show |1 + (VV (N a) 0).2.1 - (1 + zi)| < ε
      rw [add_sub_add_left_eq_sub]; linarith
    have ra2 : ∀ᶠ a in 𝓝[>] 0, 1 / 2 ≤ F.ra a ∧ F.ra a ≤ 3 / 2 := by
      refine Eventually.of_forall fun a => ?_
      have h := (abs_le.1 ((Good a).z_le 0 (by have := N2 a; omega)).1)
      have g := g01 a
      have : Cg * GB (N a) 0 ≤ Cg * (2 * l) := by gcongr
      show 1 / 2 ≤ 1 + (VV (N a) 0).2.1 ∧ 1 + (VV (N a) 0).2.1 ≤ 3 / 2
      constructor <;> linarith [h.1, h.2]
    have g1l : ∀ a, 0 < GB (N a) 0 ∧ GB (N a) 0 ≤ 1 := fun a => ⟨(Good a).pos 0 (by have := N2 a; omega), (g01 a).trans (by linarith)⟩
    have hg0 : ∀ᶠ a in 𝓝[>] 0, l / 4 ≤ GB (N a) 0 := by
      filter_upwards [ra2] with a h
      have e : GB (N a) 0 = l * (F.ra a) ^ 2 := (Good a).start.1.trans (Good a).start.2
      have q : 1 / 4 ≤ F.ra a ^ 2 := by nlinarith [h.1]
      rw [e]; nlinarith
    have hside : ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ (pw + 3) ≤ F.side a ∧ F.side a ≤ L * bx_LL a ^ (pw + 3) := hN.mono fun a h => ⟨h.1, h.2.1⟩
    have hcr : ∀ a, |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ C' * (N a : ℝ) ^ 3 / (L : ℝ) ^ (2 * N a) := fun a =>
      Hc (N a) (N2 a) 1 _ L1' le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))) le_rfl _ _ _ (Good a)
    have hbg : ∀ a, fl_Bgd (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)) CR (max 1 Cg) (F.gb a) (F.Vb a) (F.K a) (F.γ a) := fun a =>
      crit_bgd (Good a) (by have := N2 a; omega) (le_max_right _ _)
    have hok : ∀ a, (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)).Ok := fun a =>
      crit_ok (by have := N2 a; omega) (by omega) (by show 80 + 2 * 8 < L; omega) L1' le_rfl (m2p _) le_rfl
    have hm2 : ∀ a, F.m2 a * (L : ℝ) ^ (2 * N a) = 1 := fun a => inv_mul_cancel₀ (by positivity)
    have hG : ∀ a, (4 * F.Vb a (F.J a) 0 four).re = F.G a := fun a => congrArg Prod.fst (ct_crd_V (L := L) (N := N a) (F.V a (F.J a)))
    -- the flow and the last step
    have H : ∀ k M : ℝ, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C2 : ℝ) (c2 : ℕ), 0 < C2 ∧ ∀ᶠ a in 𝓝[>] 0,
        (Cz⁻¹ * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ) ≤ F.p a ∧ F.p a ≤ Cz * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ)) ∧
        ∀ tt ω : F.Site a → ℝ, fl_Lump (F.par a) a 200 tt ω → (∀ x, F.p a * (L : ℝ) ^ (2 * J a) * ω x ≤ 6 * Ct * F.g a) →
          sh_Out (F.par a) a C B (6 * Ct) δ (F.g a) (F.G a) (F.p a) (tt) ω (F.Vb a 0) (F.Vb a (F.J a)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).1 (F.K a (F.J a)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).2 ∧
          sh_LastOut (F.par a) (F.mm k a) a C2 c2 M (F.g a) (F.G a) (F.p a) (tt) ω (fl_V0 (F.Vb a 0) (tt)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).1 (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).2 := fun k M k0 k1 M1 => by
      obtain ⟨C2, g1, c2, C20, g10, Hf⟩ := Hf k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      have g0' : Tendsto (fun a => GB (N a) (J a)) (𝓝[>] 0) (𝓝 0) := g0.mono_right nhdsWithin_le_nhds
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, hmm k k0 k1, g0'.eventually (gt_mem_nhds g10)] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ ⟨m1, m2, m3, m4⟩ gs
      have R := Hf (N a) (J a) (mm k a) 1 0 (F.m2 a) j1 m1 (hok a) (by rw [hm2]; exact inv_le_one_of_one_le₀ (le_max_left _ _)) (by rw [hm2]; exact le_max_left _ _)
        (F.gb a) (F.Vb a) (F.K a) (F.γ a) ((g01 a).trans (by linarith)) gs.le (hbg a) (by
          have s : 1 ≤ (a * (L : ℝ) ^ N a) ^ 2 := one_le_pow₀ (l1.trans n1.1)
          have gp : 0 < GB (N a) (J a) := (Good a).pos _ (by omega)
          have : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ a ^ 2 * (GB (N a) (J a) * (L : ℝ) ^ (2 * N a)) := by
            calc _ ≤ GB (N a) (J a) * 1 := by rw [mul_one]; exact j3
              _ ≤ GB (N a) (J a) * (a * (L : ℝ) ^ N a) ^ 2 := by gcongr
              _ = _ := by ring
          exact le_of_mul_le_mul_left this (by positivity))
      refine ⟨R.1, fun tt ω lu sz => ?_⟩
      have Q := R.2 a tt ω lu sz m2 m3 m4
      have e := hG a
      rw [← e]
      exact Q
    have hzs : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ F.zs a ∧ F.zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ) := by
      obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
      refine ⟨Cz⁻¹ * (l / (8 * (8 * Real.pi ^ 2 / 9))) ^ (1 / 3 : ℝ), Cz * (2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ), ?_, ?_⟩
      rotate_left
      · filter_upwards [H, gpos, hg0, sm_LL.eventually_gt_atTop 0, hgL.eventually (Icc_mem_nhds (show 8 * Real.pi ^ 2 / 9 / 2 < 8 * Real.pi ^ 2 / 9 by linarith) (show 8 * Real.pi ^ 2 / 9 < 2 * (8 * Real.pi ^ 2 / 9) by linarith))]
          with a h gp g0 l1 hh
        have := sm_zs_bd Cz0 gp (g1l a).1 l1 l0 c00 h.1.1 h.1.2 hh.1 hh.2 g0 (g1l a).2
        exact ⟨this.1, this.2.1⟩
      · positivity
    have zs1 : ∀ᶠ a in 𝓝[>] 0, 1 ≤ F.zs a := by
      obtain ⟨c, _, c0, h⟩ := hzs
      have := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sm_LL).const_mul_atTop c0
      filter_upwards [h, this.eventually_ge_atTop 1] with a h h'
      exact h'.trans h.1
    have hlump : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
      have LL0 : 0 < bx_LL a := by linarith
      have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
      have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
      have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
      have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
      refine ⟨sm_lump F (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' ≤ Ct by linarith) ?_ ?_ ht, fun x => ?_⟩
      · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
        calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
              gcongr
              · linarith
              · exact (hcr a).trans (by gcongr)
          _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
          _ ≤ _ := by gcongr
      · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
        exact (sq_le_one_iff₀ (by positivity)).1 this
      · have th := Rg.sm_th_le F l1 (by
          rw [div_le_one (by positivity)]
          have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
          nlinarith) x
        have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
        have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
        have gp1 : 0 < F.g a := gp
        have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
        have Ct0 : 0 < Ct := by positivity
        calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
          _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
          _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
          _ = _ := by ring
    have hlumpN : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngV F Pv a t → fl_Lump (F.par a) a 200 (tlV F Pv a t) (oW F a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * oW F a x ≤ 6 * Ct * F.g a := by
      filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
      have LL0 : 0 < bx_LL a := by linarith
      have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
      have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
      have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
      have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
      have kk : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
        nlinarith
      refine ⟨lumpV F Pv KL1 (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' + Pv.Λ * KL ≤ Ct by linarith) (hKL F a a0) kk ?_ ?_ ht, fun x => ?_⟩
      · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
        calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
              gcongr
              · linarith
              · exact (hcr a).trans (by gcongr)
          _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
          _ ≤ _ := by gcongr
      · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
        exact (sq_le_one_iff₀ (by positivity)).1 this
      · have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
        have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
        calc _ = 6 * Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) := by unfold oW; ring
          _ = 6 * Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) := by rw [pz, mul_one]
          _ ≤ _ := by gcongr
    refine ⟨?_, { last := fun k M k0 k1 M1 => ?_ }⟩
    rotate_left
    · obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      filter_upwards [H, hlumpN] with a h h' t ht
      exact (h.2 _ _ (h' t ht).1 (h' t ht).2).2
    exact {
      P8 := le_rfl
      Nc := by show 8 * 8 + 24 ≤ 2 * 44; norm_num
      L1 := by show 81 ≤ L; omega
      L2 := by show 80 + 2 * 8 < L; omega
      pw := hpw
      l0 := l0
      l1 := by show l ≤ 1; linarith
      r0 := ⟨by show 1 / 2 ≤ 1 + zi; linarith, by show 1 + zi ≤ 2; linarith⟩
      Ct := by show 0 < Ct; positivity
      crit := cν
      side := hside
      good := Eventually.of_forall Good
      ra := hra
      cr := ⟨C', Eventually.of_forall hcr⟩
      g := hgL
      G := by
        have x0 : Tendsto (fun a => |F.g a * Real.log (F.g a)|) (𝓝[>] 0) (𝓝 0) := by
          have k : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by simpa using Real.continuous_mul_log.abs.tendsto 0
          exact k.comp (g0.mono_right nhdsWithin_le_nhds)
        have y := (hgL.mul x0).const_mul Cg
        rw [mul_zero, mul_zero] at y
        have d : Tendsto (fun a => F.G a * bx_LL a - F.g a * bx_LL a) (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ y
          filter_upwards [hJ, gpos, sm_LL.eventually_gt_atTop 0] with a h gp l1
          have k := (Good a).g_near (J a) (by omega)
          have gp' : 0 < F.g a := gp
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos l1, abs_mul, abs_of_pos gp']
          calc _ ≤ Cg * (F.g a ^ 2 * |Real.log (F.g a)|) * bx_LL a := by gcongr; exact k
            _ = _ := by show _ = Cg * (F.g a * bx_LL a * (F.g a * |Real.log (F.g a)|)); ring
        have := d.add hgL
        rw [zero_add] at this
        refine this.congr fun a => ?_
        show F.G a * bx_LL a - F.g a * bx_LL a + F.g a * bx_LL a = _
        ring
      J := hJ
      mm := hmm
      zs := hzs
      lump := ⟨200, hlump.mono fun a h t ht => (h t ht).1⟩
      out := by
        obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
        refine ⟨δ, B, C, 6 * Ct, δ0, ?_⟩
        filter_upwards [H, hlump] with a h h' t ht
        exact (h.2 _ _ (h' t ht).1 (h' t ht).2).1
      last := fun k M k0 k1 M1 => by
        obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
        refine ⟨C2, c2, C20, ?_⟩
        filter_upwards [H, hlump] with a h h' t ht
        exact (h.2 _ _ (h' t ht).1 (h' t ht).2).2 }
end RealTime.AdsM.V
