import FixedCoupling.RgFlB11
import FixedCoupling.RgFlB12
import FixedCoupling.RgFlB9
import FixedCoupling.RgStG1b
import FixedCoupling.RgStAu
/-!
# Package F5c, part 4: the theorem

`flB_F5c` (form `fl_Pre2`): for ONE pair `(V, K)` at a scale `1 ≤ j < N-1`, from bounds of the coefficients and of the norm of `K` (no domain),
* `rb`: `|I(b)| + |K({b})| ≤ e^{-𝒱₀(b)} (1 + C r(ξ_b, D_b))`;
* `rbT`: `‖I(b)‖_ℓ + ‖K({b})‖_ℓ ≤ C e^{-𝒱₀(b)} e^{D_b²/2}`;
* `Kt`: `‖K(X)‖_ℓ ≤ C g³ A(X) (1+ξ_X)⁹ exp(½ ∑ D_b²)`;
* `rbX`: `‖K(X)‖_ℓ e^{𝒱₀(X)} ≤ C e^{|X|} A(X) m(ξ_{b*}) exp(½ ∑ D_b²)`.
`C` does not depend on `δ`; the threshold of `g` neither.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- `D_b`. -/
noncomputable def flB_Db {L N j : ℕ} [NeZero L] (q : st_Prm) (b : st_Blk L N j) (φ : st_Fld L N) : ℝ :=
  norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ

/-- The conclusions of F5c. -/
structure flB_Typ {L N j : ℕ} [NeZero L] (q : st_Prm) (g G δ C : ℝ) (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : Prop where
  rb : ∀ (b : st_Blk L N j) φ, ‖st_I w V b φ‖ + ‖K {b} φ‖ ≤ Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) * (1 + C * flB_rr (1 / 2) g (flB_ξ q b φ) (flB_Db q b φ))
  rbT : ∀ (b : st_Blk L N j) φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (st_I w V b) φ + norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K {b}) φ ≤
    ENNReal.ofReal (C * Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) * Real.exp (1 / 2 * flB_Db q b φ ^ 2))
  Kt : ∀ X, Conn (st_G L N j) X → ∀ φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ ≤
    ENNReal.ofReal (C * g ^ 3 * st_A q 1 X * (1 + flB_ξX q X φ) ^ 9 * Real.exp (1 / 2 * flB_DD q X φ))
  rbX : ∀ X, Conn (st_G L N j) X → ∀ φ, ∃ b ∈ X, (∀ b' ∈ X, flB_ξ q b' φ ≤ flB_ξ q b φ) ∧
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, flB_Q G (flB_M0 δ g L j) b φ)) ≤
      ENNReal.ofReal (C * Real.exp X.card * st_A q 1 X * flB_m g (flB_ξ q b φ) * Real.exp (1 / 2 * flB_DD q X φ))

theorem flB_vT {L N j : ℕ} [NeZero L] (q : st_Prm) (l : ℝ≥0) (F : st_Fn L N) (φ : st_Fld L N) {a : ℝ} (ha : 0 ≤ a)
    (h : norm_T (st_Ph q N j l) F φ ≤ ENNReal.ofReal a) : ‖F φ‖ ≤ a := by
  have h2 := norm_enorm_le_T (norm_Phi (d := 4) (M := L ^ N) l ((L ^ j : ℕ) : ℝ≥0) q.P) F φ
  have h1 := le_trans h2 h
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ha).1 h1

set_option maxHeartbeats 1600000 in
/-- The bounds for `I(b)`. -/
theorem flB_Ib (q : st_Prm) (hP : 2 ≤ q.P) (hl : 1 ≤ q.l₀) {C₁ : ℝ} (hC : 1 ≤ C₁) : ∃ C gs : ℝ, 1 ≤ C ∧ 0 < gs ∧ gs ≤ 1 ∧
    ∀ (L N j : ℕ) [NeZero L], 34 ≤ L → 1 ≤ j → j + 1 < N → ∀ (w : st_Cov L N) (V : st_Pot L N) (g G δ : ℝ), 0 < g → g ≤ gs → g / 4 ≤ G → G ≤ 4 * g →
    0 < δ → δ ≤ 1 → flB_VB q j g G C₁ V → ∀ b : st_Blk L N j, ContDiff ℝ ∞ (st_WB w V b) → ∀ φ : st_Fld L N,
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (st_WB w V b) φ ≤ ENNReal.ofReal (C₁ * g ^ 2 * (1 + flB_ξ q b φ) ^ 6) →
    ‖st_I w V b φ‖ ≤ Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) * (1 + C * flB_rr (1 / 2) g (flB_ξ q b φ) (flB_Db q b φ)) ∧
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (st_I w V b) φ ≤
      ENNReal.ofReal (C * Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) * Real.exp (1 / 4 * flB_Db q b φ ^ 2)) := by
  obtain ⟨C₅, c5, S⟩ := flB_sob q.P
  have K0 : (0 : ℝ) ≤ 614660 + 6250 * (q.l₀ : ℝ) ^ 4 := by positivity
  obtain ⟨Ca, ga, a1, a2, a3, R⟩ := flB_R1 hC c5 K0
  obtain ⟨Cb, gb, b1, b2, b3, R'⟩ := flB_R2 hC c5 K0 (by positivity : (0 : ℝ) ≤ (q.l₀ : ℝ) ^ 4)
  refine ⟨max Ca Cb, min (min ga gb) (1 / (44 * C₁)), a1.trans (le_max_left _ _), by positivity, (min_le_left _ _).trans ((min_le_left _ _).trans a3), ?_⟩
  intro L N j _ hL hj hN w V g G δ hg hgs hG hG' hδ hδ1 H b sW φ hW
  have ga' : g ≤ ga := hgs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have gb' : g ≤ gb := hgs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have gc : C₁ * g ≤ 1 / 44 := by
    have := (le_div_iff₀ (by positivity)).1 (hgs.trans (min_le_right _ _)); linarith
  have hjN : j ≤ N := by omega
  obtain ⟨Λ, L0, h4, hξ⟩ := S L N j q rfl hl hL hj hN b φ
  have hξ0 : 0 ≤ flB_ξ q b φ := apply_nonneg _ _
  have hD0 : 0 ≤ flB_Db q b φ := apply_nonneg _ _
  have hs := flB_s4 hjN (by positivity : 0 < q.l₀) b φ
  have T := flB_T hjN hP hl hC hg gc hG hG' hδ hδ1 H b φ
  have N1 := flB_val hjN hP hl hC hg gc hG hG' hδ H b φ
  have a7 : g * ∑ x ∈ st_bl b, φ x ^ 4 / 128 = g * (∑ x ∈ st_bl b, φ x ^ 4) / 128 := by rw [← sum_div, mul_div_assoc]
  rw [a7] at T
  set s := ∑ x ∈ st_bl b, φ x ^ 4
  set ξ := flB_ξ q b φ
  set Q := flB_Q G (flB_M0 δ g L j) b φ
  have w0 : 0 ≤ C₁ * g ^ 2 * (1 + ξ) ^ 6 := by positivity
  have sE : ContDiff ℝ ∞ (fun ψ : st_Fld L N => Complex.exp (-st_Vb V b ψ)) := Complex.contDiff_exp.comp (stG_Vb_smooth V b).neg
  have oneT : norm_T (st_Ph q N j (mom_l q.l₀ L j)) (fun _ : st_Fld L N => (1 : ℂ)) φ ≤ ENNReal.ofReal 1 := by
    rw [norm_T_const]; simp
  have TI := stD_T_mul _ sE (contDiff_const.add sW) (by positivity) T (stD_T_add _ contDiff_const sW zero_le_one w0 oneT hW)
  have W1 : ‖st_WB w V b φ‖ ≤ C₁ * g ^ 2 * (1 + ξ) ^ 6 := flB_vT q _ _ φ w0 hW
  have E1 : ‖Complex.exp (-st_Vb V b φ)‖ ≤ Real.exp (-Q) * Real.exp ((614660 + 6250 * (q.l₀ : ℝ) ^ 4) - g * s / 128 + 150 * C₁ * g * (1 + ξ) ^ 2) :=
    flB_vT q _ (fun ψ : st_Fld L N => Complex.exp (-st_Vb V b ψ)) φ (by positivity) T
  have rr0 : 0 ≤ flB_rr (1 / 2) g ξ (flB_Db q b φ) := by unfold flB_rr flB_m; positivity
  constructor
  · set y := ‖Complex.exp (-st_Vb V b φ)‖ * Real.exp Q with hy
    have ee : Real.exp (-Q) * Real.exp Q = 1 := by rw [← Real.exp_add]; simp
    have hy' : ‖Complex.exp (-st_Vb V b φ)‖ = Real.exp (-Q) * y := by rw [hy]; linear_combination -‖Complex.exp (-st_Vb V b φ)‖ * ee
    have y1 : y ≤ Real.exp (C₁ * g ^ 2 / 4 * s + 26 * C₁ * g * (1 + ξ) ^ 2) := by
      rw [hy'] at N1; exact le_of_mul_le_mul_left N1 (Real.exp_pos _)
    have y2 : y ≤ Real.exp ((614660 + 6250 * (q.l₀ : ℝ) ^ 4) - g * s / 128 + 150 * C₁ * g * (1 + ξ) ^ 2) := by
      rw [hy'] at E1; exact le_of_mul_le_mul_left E1 (Real.exp_pos _)
    have r := R' g Λ (flB_Db q b φ) ξ s y hg gb' L0 hD0 hξ0 hξ h4 hs (by positivity) y1 y2
    have n1 : ‖1 + st_WB w V b φ‖ ≤ 1 + C₁ * g ^ 2 * (1 + ξ) ^ 6 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have r2 : 1 + Cb * flB_rr (1 / 2) g ξ (flB_Db q b φ) ≤ 1 + max Ca Cb * flB_rr (1 / 2) g ξ (flB_Db q b φ) := by
      linarith [mul_le_mul_of_nonneg_right (le_max_right Ca Cb) rr0]
    calc ‖st_I w V b φ‖ = Real.exp (-Q) * y * ‖1 + st_WB w V b φ‖ := by rw [st_I, norm_mul, hy']
      _ ≤ Real.exp (-Q) * y * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6) := mul_le_mul_of_nonneg_left n1 (by positivity)
      _ = Real.exp (-Q) * (y * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (r.trans r2) (Real.exp_pos _).le
  · refine le_trans TI (ENNReal.ofReal_le_ofReal ?_)
    have r := R g Λ (flB_Db q b φ) ξ s hg ga' L0 hD0 hξ0 hξ h4
    have r3 : Ca * Real.exp (-(g * Λ ^ 4) / 512) ≤ max Ca Cb := by
      have : Real.exp (-(g * Λ ^ 4) / 512) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [show 0 ≤ g * Λ ^ 4 by positivity])
      exact (mul_le_of_le_one_right (by linarith) this).trans (le_max_left _ _)
    have e4 : flB_Db q b φ ^ 2 / 4 = 1 / 4 * flB_Db q b φ ^ 2 := by ring
    rw [e4] at r
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_right r3 (Real.exp_pos _).le)) (Real.exp_pos _).le).trans (le_of_eq (by ring))

theorem flB_lh {L j : ℕ} [NeZero L] {q : st_Prm} (hk : 0 < q.k₀) {g : ℝ} (hg : 0 < g) (h : g ≤ (q.k₀ / (q.l₀ + 1)) ^ 4) : mom_l q.l₀ L j ≤ st_h q.k₀ L j g := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [← NNReal.coe_le_coe, flB_l_eq, flB_h_eq hk hg]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hl0 : (0 : ℝ) ≤ q.l₀ := q.l₀.2
  have x0 : 0 < g ^ (-1 / 4 : ℝ) := by positivity
  have h1 : ((q.l₀ + 1) / q.k₀) ^ 4 ≤ (g ^ (-1 / 4 : ℝ)) ^ 4 := by
    rw [flB_g4 hg, le_inv_comm₀ (by positivity) hg, ← inv_pow, inv_div]; exact h
  have h2 := (pow_le_pow_iff_left₀ (by positivity) x0.le (by norm_num)).1 h1
  rw [div_le_iff₀ hk] at h2; linarith

/-- One block has the weight 1. -/
theorem flB_A_one {L N j : ℕ} [NeZero L] (q : st_Prm) (b : st_Blk L N j) : st_A q 1 {b} = 1 := by
  classical
  rw [st_A, Real.rpow_one, wt]
  refine prod_eq_one fun Y hY => ?_
  have h1 : Y ⊆ {b} := by unfold comps at hY; exact mem_powerset.1 (mem_filter.1 hY).1
  have h2 := card_le_card h1
  rw [card_singleton] at h2
  rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]

set_option maxHeartbeats 1600000 in
/-- **F5c for one pair `(V, K)`, from the bound of `W`.** -/
theorem flB_typ (q : st_Prm) (hP : 2 ≤ q.P) (hl : 1 ≤ q.l₀) (hk : 0 < q.k₀) (hρ : 0 < q.ρ) {C₁ : ℝ} (hC : 1 ≤ C₁) : ∃ C gs : ℝ, 1 ≤ C ∧ 0 < gs ∧ gs ≤ 1 ∧
    ∀ (L N j : ℕ) [NeZero L], 34 ≤ L → 1 ≤ j → j + 1 < N → ∀ (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (g G δ : ℝ), 0 < g → g ≤ gs →
    g / 4 ≤ G → G ≤ 4 * g → 0 < δ → δ ≤ 1 → 6 * δ ^ 2 * q.k₀ ^ 2 ≤ q.κ → flB_VB q j g G C₁ V → st_Adm K → st_nK q 1 g K ≤ ENNReal.ofReal (C₁ * g ^ 3) →
    (∀ b : st_Blk L N j, ContDiff ℝ ∞ (st_WB w V b) ∧ ∀ φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (st_WB w V b) φ ≤ ENNReal.ofReal (C₁ * g ^ 2 * (1 + flB_ξ q b φ) ^ 6)) →
    flB_Typ q g G δ C w V K := by
  obtain ⟨C, gs, c1, g0, g1, H⟩ := flB_Ib q hP hl hC
  have hl0 : (0 : ℝ) ≤ q.l₀ := q.l₀.2
  have hSob := (sob_C_pos q.P).le
  have cX : 0 ≤ flB_CX q C₁ := by unfold flB_CX; positivity
  have cT : 0 ≤ C₁ * (1 + (q.l₀ / q.k₀) ^ 9) := by positivity
  set M := flB_CX q C₁ * Real.exp 1 with hM
  have M0 : 0 ≤ M := by positivity
  refine ⟨C + M + flB_CX q C₁ + C₁ * (1 + (q.l₀ / q.k₀) ^ 9), min gs ((q.k₀ / (q.l₀ + 1)) ^ 4), by linarith, by positivity, (min_le_left _ _).trans g1, ?_⟩
  intro L N j _ hL hj hN w V K g G δ hg hgs hG hG' hδ hδ1 hκ hV hK hKn hW
  have hgs' : g ≤ gs := hgs.trans (min_le_left _ _)
  have hg1 : g ≤ 1 := hgs'.trans g1
  have hlh : mom_l q.l₀ L j ≤ st_h q.k₀ L j g := flB_lh hk hg (hgs.trans (min_le_right _ _))
  have hκ0 : 0 ≤ q.κ := le_trans (by positivity) hκ
  have hl' : 0 < q.l₀ := by positivity
  have hB : ∀ X, Conn (st_G L N j) X → flB_Bd q g (C₁ * g ^ 3) X (K X) := fun X hX => flB_Bd_of hρ hg (by positivity) hKn hX
  have rX : ∀ X, Conn (st_G L N j) X → ∀ φ, _ := fun X hX φ => flB_rbX (δ := δ) (G := G) (q := q) (g := g) (X := X) (by omega) hk hκ hl' hρ hδ.le hg (by linarith) hG' hlh
    (Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 hX.nonempty)) (hK.smooth X hX) (hK.dep X hX) (by linarith) (hB X hX) φ
  -- the single block
  have r1 : ∀ (b : st_Blk L N j) φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K {b}) φ ≤
      ENNReal.ofReal (Real.exp (-flB_Q G (flB_M0 δ g L j) b φ) * (M * (flB_m g (flB_ξ q b φ) * Real.exp (1 / 2 * flB_Db q b φ ^ 2)))) := fun b φ => by
    obtain ⟨b', hb', -, h⟩ := rX {b} (stAu_conn_single _ b) φ
    obtain rfl := mem_singleton.1 hb'
    rw [sum_singleton, card_singleton, flB_A_one] at h
    have hD : flB_DD q {b'} φ = flB_Db q b' φ ^ 2 := by simp [flB_DD, flB_Db]
    rw [hD] at h
    set Q := flB_Q G (flB_M0 δ g L j) b' φ
    have e : ENNReal.ofReal (Real.exp Q) * ENNReal.ofReal (Real.exp (-Q)) = 1 := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    calc _ = norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K {b'}) φ * ENNReal.ofReal (Real.exp Q) * ENNReal.ofReal (Real.exp (-Q)) := by rw [mul_assoc, e, mul_one]
      _ ≤ _ := mul_le_mul_left h _
      _ = _ := by rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]; congr 1; rw [hM]; push_cast; ring
  refine ⟨fun b φ => ?_, fun b φ => ?_, fun X hX φ => ?_, fun X hX φ => ?_⟩
  · obtain ⟨h1, -⟩ := H L N j hL hj hN w V g G δ hg hgs' hG hG' hδ hδ1 hV b (hW b).1 φ ((hW b).2 φ)
    have ξ0 : 0 ≤ flB_ξ q b φ := apply_nonneg _ _
    have m0 : 0 ≤ flB_m g (flB_ξ q b φ) := by unfold flB_m; positivity
    have h2 := flB_vT q _ (K {b}) φ (by positivity) (r1 b φ)
    have h3 : flB_m g (flB_ξ q b φ) * Real.exp (1 / 2 * flB_Db q b φ ^ 2) ≤ flB_rr (1 / 2) g (flB_ξ q b φ) (flB_Db q b φ) := by
      have D0 : 0 ≤ flB_Db q b φ := apply_nonneg _ _
      have n1 : 0 ≤ min (g ^ 2 * (1 + flB_ξ q b φ) ^ 6) (g ^ (1 / 2 : ℝ)) := by positivity
      have n2 : 0 ≤ min (g * (1 + flB_ξ q b φ ^ 2)) (g ^ (1 / 2 : ℝ)) := by positivity
      have n3 : 0 ≤ g ^ 2 * flB_Db q b φ ^ 6 := by positivity
      unfold flB_rr; linarith
    have rr0 := le_trans (by positivity) h3
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h3 M0
    have h5 := mul_nonneg cX rr0
    have h6 := mul_nonneg cT rr0
    linarith
  · obtain ⟨-, h1⟩ := H L N j hL hj hN w V g G δ hg hgs' hG hG' hδ hδ1 hV b (hW b).1 φ ((hW b).2 φ)
    have ξ0 : 0 ≤ flB_ξ q b φ := apply_nonneg _ _
    have m0 : 0 ≤ flB_m g (flB_ξ q b φ) := by unfold flB_m; positivity
    have m1 : flB_m g (flB_ξ q b φ) ≤ 1 := (min_le_right _ _).trans (Real.rpow_le_one hg.le hg1 (by norm_num))
    refine (add_le_add h1 (r1 b φ)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set e := Real.exp (-flB_Q G (flB_M0 δ g L j) b φ)
    set f := Real.exp (1 / 2 * flB_Db q b φ ^ 2) with hf
    have e0 : 0 < e := Real.exp_pos _
    have f0 : 0 < f := Real.exp_pos _
    have k1 : Real.exp (1 / 4 * flB_Db q b φ ^ 2) ≤ f := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (flB_Db q b φ)])
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ C * e)
    have k3 : e * (M * (flB_m g (flB_ξ q b φ) * f)) ≤ e * (M * (1 * f)) := by gcongr
    have k4 : 0 ≤ (flB_CX q C₁ + C₁ * (1 + (q.l₀ / q.k₀) ^ 9)) * (e * f) := by positivity
    linarith
  · refine (flB_Kt hk hκ0 hl' hρ hg hlh (hK.smooth X hX) (hK.dep X hX) (by linarith) (hB X hX) φ).trans (ENNReal.ofReal_le_ofReal ?_)
    have a := (stH_A_pos hρ 1 X).le
    have ξ0 : 0 ≤ flB_ξX q X φ := apply_nonneg _ _
    gcongr; linarith
  · obtain ⟨b, hb, hm, h⟩ := rX X hX φ
    refine ⟨b, hb, hm, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have a := (stH_A_pos hρ 1 X).le
    have ξ0 : 0 ≤ flB_ξ q b φ := apply_nonneg _ _
    have m0 : 0 ≤ flB_m g (flB_ξ q b φ) := by unfold flB_m; positivity
    gcongr; linarith
end Rg
