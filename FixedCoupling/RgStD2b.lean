import FixedCoupling.RgStD2
/-!
# Package 4, part 5: 4d; stability of `e^{-A(b)}` and `e^{-A(b)}(1+W)` at any scale `i ≥ 1`, at `𝔥_i` and at `ℓ_i`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

theorem st_4d : Spec4d := by
  refine stD_lvl10 (fun P Nc k₀ κ => Real.exp 6) (fun P Nc k₀ κ => Real.one_le_exp (by norm_num)) (fun _ _ _ _ => 0)
    (fun _ q _ _ c _ _ B => 148 * (c * (1 + B)) + 20000 * q.l₀ ^ 4) st_lvl1_true ?_
  intro E hE _ C₁ _ _ hK A A' hA hA' b ζ t
  obtain ⟨l1, l2, l3, -⟩ := stD_l0 hE
  have hg := hE.g0
  have hg1 := hE.g1
  have hc := hE.c1
  have hB := hE.B1
  set cB := E.c * (1 + E.B) with hcB
  have cB1 : 1 ≤ cB := by nlinarith
  have hl4 : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  have hm := stD_gpow (a := 148 * cB) (x := 1) (y := 1 / 2) hg hg1 hK (by linarith) (by norm_num)
  have hl := stD_gpow (a := 20000 * (E.q.l₀:ℝ) ^ 4) (x := 1) (y := 0) hg hg1 hK (by linarith) (by norm_num)
  rw [Real.rpow_one] at hm hl
  rw [Real.rpow_zero] at hl
  have g12 : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have hs : ((st_bl b).card : ℝ) ≤ ((E.L ^ E.j : ℕ) : ℝ) ^ 4 := by rw [stD_card hj]; push_cast; exact le_rfl
  have hne : E.H false ≠ 0 := by intro h; rw [h] at l2; simp at l2
  obtain ⟨m0, key⟩ := stD_expA (L := E.L) (N := E.N) (i := E.j) (l := E.H false) (h := E.H false) hne le_rfl hg.le
    (P := E.q.P) (m := cB * E.g) (by have := hE.hP; omega) hA hA' (by linarith) (by
      rw [div_self l2.ne', one_pow, one_mul, hcB]; exact le_of_eq (by ring)) (Y := st_nb 16 b)
      (fun x hx => stD_near_nb hx (by norm_num)) hs 0 ζ t.2.1 t.2.2
  have hR : (0:ℝ) < ((E.L ^ E.j : ℕ) : ℝ) := by have := NeZero.pos E.L; positivity
  have e4 : E.g * ((E.L ^ E.j : ℕ) : ℝ) ^ 4 * (E.H false : ℝ) ^ 4 = E.g * E.q.l₀ ^ 4 := by rw [← l3]; push_cast; ring
  have hnz : norm_PhiY (E.H false) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) ζ = E.nz E.j b ζ := rfl
  have hq : (((E.L ^ E.j : ℕ) : ℝ) ^ 4 * (E.H false : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_bl b, (0 + (t : ℝ) • ζ) x ^ 2 ≤ E.nz E.j b ζ ^ 2 := by
    rw [← hnz, inv_mul_le_iff₀ (by positivity)]
    refine (sum_le_card_nsmul _ _ ((E.H false : ℝ) ^ 2 * norm_PhiY (E.H false) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) ζ ^ 2) fun x hx => ?_).trans ?_
    · have h1 := norm_abs_le_PhiY (R := ((E.L ^ E.j : ℕ) : ℝ≥0)) hne E.q.P ζ (stD_bl_nb b (k := 16) (by norm_num) hx)
      have h2 : (0 + (t : ℝ) • ζ) x ^ 2 ≤ |ζ x| ^ 2 := by
        have : (t:ℝ) ^ 2 ≤ 1 := pow_le_one₀ t.2.1 t.2.2
        simp only [zero_add, Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) this
      rw [← mul_pow]; exact h2.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    · rw [nsmul_eq_mul, mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)
  have h4 : 0 ≤ E.g / 128 * ∑ x ∈ st_bl b, (0 + (t : ℝ) • ζ) x ^ 4 := by positivity
  have hT : E.T' false (fun ψ => Complex.exp (-((1 - (t : ℝ) : ℝ) * st_Vb A b ψ + ((t : ℝ) : ℂ) * st_Vb A' b (ψ + ζ)))) 0 ≤ _ := key
  refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [e4, map_zero, hnz]
  have e5 : 2 * (cB * E.g) * ((((E.L ^ E.j : ℕ) : ℝ) ^ 4 * (E.H false : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_bl b, (0 + (t : ℝ) • ζ) x ^ 2) ≤
    2 * (cB * E.g) * E.nz E.j b ζ ^ 2 := mul_le_mul_of_nonneg_left hq (by positivity)
  have nz0 : 0 ≤ E.nz E.j b ζ ^ 2 := sq_nonneg _
  have e6 := mul_le_mul_of_nonneg_right hm nz0
  have e7 : (1 + 0 : ℝ) ^ 2 = 1 := by norm_num
  rw [e7]
  nlinarith

section stab
variable {L N : ℕ} [NeZero L]
/-- The size of a good potential at `𝔥`. -/
theorem stD_nV_h {i : ℕ} {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) {g B c m : ℝ} {A : st_Pot L N} (hA : st_Good i l g B c A) (hm1 : m ≤ 1)
    (hm : (h / l) ^ 2 * (c * ((1 + B) * g)) ≤ m) (h4 : g * ((L ^ i : ℕ) : ℝ) ^ 4 * h ^ 4 ≤ 1) : st_nV i h A ≤ 16 := by
  refine stD_nV_le (hl.le.trans hlh) (by norm_num) fun x S => ?_
  by_cases hS : S = four
  · subst hS
    have e : st_w L i h four * ‖A x four‖ = ((L ^ i : ℕ) : ℝ) ^ 4 * h ^ 4 * ‖4 * A x four‖ := by
      rw [norm_mul]; simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one]; push_cast; norm_num; ring
    rw [e]
    have : 0 ≤ ((L ^ i : ℕ) : ℝ) ^ 4 * h ^ 4 := by positivity
    calc _ ≤ ((L ^ i : ℕ) : ℝ) ^ 4 * h ^ 4 * (16 * g) := mul_le_mul_of_nonneg_left (hA.up x) this
      _ ≤ 16 := by linarith
  · exact (stD_coef_h hl hlh A x S hS).trans (((mul_le_mul_of_nonneg_left hA.nrm (sq_nonneg _)).trans hm).trans (by linarith))

/-- The constant of Lemma 5 for blocks. -/
noncomputable def stD_C5 (P : ℕ) : ℝ := (sob_lemma5 4 P 16).choose
theorem stD_C5_pos (P : ℕ) : 0 < stD_C5 P := (sob_lemma5 4 P 16).choose_spec.1
theorem stD_lem5 {i : ℕ} (hL : 81 ≤ L) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (P : ℕ) (b : st_Blk L N i) {h : ℝ≥0} (hh : h ≠ 0) (φ : st_Fld L N) :
    norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 16 b) φ ≤
      stD_C5 P * (lat_avg4 (st_bl b) h φ ^ (1 / 4 : ℝ) + norm_PhiA h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 16 b) (st_cht b) φ) := by
  have h1 : 81 ≤ L ^ i := hL.trans (Nat.le_self_pow (by omega) L)
  have h2 : (2 * 16 + 2) * L ^ i ≤ L ^ N := by
    calc (2 * 16 + 2) * L ^ i ≤ L * L ^ i := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (i + 1) := by ring
      _ ≤ L ^ N := Nat.pow_le_pow_right (by omega) hiN
  refine ((sob_lemma5 4 P 16).choose_spec.2 (L ^ N) (L ^ i) (by omega) h2 (st_co b) h hh 2 (by norm_num) φ).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (stD_C5_pos P).le
  have a : 0 ≤ lat_avg4 (st_bl b) h φ ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by unfold lat_avg4; positivity) _
  refine le_of_sq_le_sq ?_ a
  exact (sob_Lq_two (st_bl b) h φ).trans_le (lat_avg_sq _ _ _)

/-- The parameters of one scale. -/
structure stD_Scl (q : st_Prm) (L N i : ℕ) (g : ℝ) : Prop where
  hL : 81 ≤ L
  i1 : 1 ≤ i
  iN : i + 1 ≤ N
  P2 : 2 ≤ q.P
  k0 : 0 < q.k₀
  k1 : q.k₀ ≤ 1
  l1 : 1 ≤ (q.l₀ : ℝ)
  g0 : 0 < g
  g1 : g ≤ 1

noncomputable def stD_e8 (P : ℕ) : ℝ := stD_eta (1 / 8) (stD_C5 P) / 2
theorem stD_e8_pos (P : ℕ) : 0 < stD_e8 P := by unfold stD_e8 stD_eta; have := stD_C5_pos P; positivity
/-- The smallness of `g` needed for stability, `cB = c (1+B)`. -/
noncomputable def stD_KS (q : st_Prm) (cB : ℝ) : ℝ :=
  2 + q.l₀ / q.k₀ + 144 * cB + 144 * cB / stD_e8 q.P + 20000 * q.l₀ ^ 4 + 64 * 146 * cB

theorem stD_sT {q : st_Prm} {i : ℕ} {g : ℝ} (S : stD_Scl q L N i g) {c B : ℝ} (hc : 0 ≤ c * (1 + B)) (hK : stD_KS q (c * (1 + B)) * g ^ (1 / 100 : ℝ) ≤ 1)
    {A : st_Pot L N} (hA : st_Good i (mom_l q.l₀ L i) g B c A) (b : st_Blk L N i) (φ : st_Fld L N) (k : ℕ) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : θ ≤ stD_e8 q.P) :
    ENNReal.ofReal ((1 + norm_PhiY (st_h q.k₀ L i g) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ) ^ k *
      Real.exp (θ * (1 + norm_PhiY (st_h q.k₀ L i g) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ) ^ 2)) *
      norm_T (st_Ph q N i (st_h q.k₀ L i g)) (fun ψ => Complex.exp (-st_Vb A b ψ)) φ ≤
    ENNReal.ofReal (stD_CA k (q.k₀ ^ 4) κ (1 / 8) (stD_C5 q.P) * Real.exp (-κ * norm_avg (st_bl b) (st_h q.k₀ L i g) φ +
      1 / 8 * norm_PhiA (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2)) := by
  obtain ⟨hL, i1, iN, P2, hk, hk1, l1, hg, hg1⟩ := S
  set cB := c * (1 + B) with hcB
  have e8 := stD_e8_pos q.P
  have t1 : 0 ≤ (q.l₀:ℝ) / q.k₀ := by positivity
  have t2 : 0 ≤ 144 * cB / stD_e8 q.P := by positivity
  have t3 : (0:ℝ) ≤ 20000 * q.l₀ ^ 4 := by positivity
  have hKe : stD_KS q cB = 2 + q.l₀ / q.k₀ + 144 * cB + 144 * cB / stD_e8 q.P + 20000 * q.l₀ ^ 4 + 64 * 146 * cB := rfl
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := stD_h (L := L) (i := i) hk hk1 l1 hg hg1 hK (by linarith)
  set h := st_h q.k₀ L i g with hh
  set l := mom_l q.l₀ L i with hl
  set m := cB * g ^ (1 / 2 : ℝ) with hm
  have m1 : m ≤ 1 := by
    have := stD_gpow (a := cB) (x := 1 / 2) (y := 0) hg hg1 hK (by linarith) (by norm_num)
    rwa [Real.rpow_zero] at this
  have m2 : 144 * m ≤ stD_e8 q.P := by
    have := stD_gpow (a := 144 * cB / stD_e8 q.P) (x := 1 / 2) (y := 0) hg hg1 hK (by linarith) (by norm_num)
    rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one e8] at this
    rw [hm]; linarith
  have hs : ((st_bl b).card : ℝ) ≤ ((L ^ i : ℕ) : ℝ) ^ 4 := by rw [stD_card (by omega)]; push_cast; exact le_rfl
  obtain ⟨m0, key⟩ := stD_expA (L := L) (N := N) (i := i) (l := l) (h := h) (by intro h; rw [h] at p1; simp at p1) p2 hg.le
    (P := q.P) P2 hA hA m1 (by
      calc ((h:ℝ) / l) ^ 2 * (c * ((1 + B) * g)) = cB * (((h:ℝ) / l) ^ 2 * g) := by rw [hcB]; ring
        _ ≤ m := by rw [hm]; gcongr) (fun x hx => stD_near_nb hx (k := 16) (by norm_num)) hs φ 0 le_rfl zero_le_one
  have hhne : h ≠ 0 := by intro h; rw [h] at p3; simp at p3
  have hlne : l ≠ 0 := by intro h; rw [h] at p1; simp at p1
  have hy : φ + (0:ℝ) • (0 : st_Fld L N) = φ := by simp
  rw [hy, map_zero] at key
  obtain ⟨a2, a4⟩ := stD_avg (by omega) b hhne φ
  rw [a2] at key
  set w := lat_avg4 (st_bl b) h φ ^ (1 / 4 : ℝ) with hw
  have hA4 : 0 ≤ lat_avg4 (st_bl b) h φ := by unfold lat_avg4; positivity
  have hw4 : lat_avg4 (st_bl b) h φ = w ^ 4 := by rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hA4]; norm_num
  have e4 : g / 128 * ∑ x ∈ st_bl b, φ x ^ 4 = q.k₀ ^ 4 / 128 * w ^ 4 := by
    rw [← hw4, ← a4, ← p4]
    have : (0:ℝ) < ((L ^ i : ℕ) : ℝ) := by have := NeZero.pos L; positivity
    field_simp
  rw [p4, e4] at key
  set V := norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ with hV
  have V0 : 0 ≤ V := apply_nonneg _ _
  have q0 : 0 ≤ norm_avg (st_bl b) h φ := by unfold norm_avg; positivity
  have lh1 : (l:ℝ) / h ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast p2) p3.le
  have hVA : V ≤ stD_C5 q.P * (w + norm_PhiA l ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ) :=
    (stD_lem5 hL i1 iN q.P b hhne φ).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((stD_PhiA_scale hhne hlne _ _ _ _ _).trans (mul_le_of_le_one_left (apply_nonneg _ _) lh1))) (stD_C5_pos _).le)
  have key2 := stD_abs k (k₄ := q.k₀ ^ 4) (κ := κ) (a := 1 / 8) (C5 := stD_C5 q.P) (w := w) (by positivity) hκ (by norm_num) V0 q0 (lat_avg_sq _ _ _) hVA m1
    (θ := θ + 144 * m) (by unfold stD_e8 at m2 hθ; linarith)
  have hfun : (fun ψ : st_Fld L N => Complex.exp (-((1 - 0 : ℝ) * st_VX A (st_bl b) ψ + (0 : ℝ) * st_VX A (st_bl b) (ψ + 0)))) = fun ψ => Complex.exp (-st_Vb A b ψ) := by
    funext ψ; simp [st_Vb]
  rw [hfun] at key
  have hT : norm_T (st_Ph q N i h) (fun ψ => Complex.exp (-st_Vb A b ψ)) φ ≤ _ := key
  refine (mul_le_mul_right hT _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) key2)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The same at `ℓ`. -/
theorem stD_sF {q : st_Prm} {i : ℕ} {g : ℝ} (S : stD_Scl q L N i g) {c B : ℝ} (hc : 0 ≤ c * (1 + B)) (hK : stD_KS q (c * (1 + B)) * g ^ (1 / 100 : ℝ) ≤ 1)
    {A : st_Pot L N} (hA : st_Good i (mom_l q.l₀ L i) g B c A) (b : st_Blk L N i) (φ : st_Fld L N) (k : ℕ) {θ : ℝ} (hθ : θ ≤ 1 / 64) :
    ENNReal.ofReal ((1 + norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ) ^ k *
      Real.exp (θ * (1 + norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ) ^ 2)) *
      norm_T (st_Ph q N i (mom_l q.l₀ L i)) (fun ψ => Complex.exp (-st_Vb A b ψ)) φ ≤
    ENNReal.ofReal (k.factorial * Real.exp 11 * Real.exp (1 / 8 * norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ ^ 2)) := by
  obtain ⟨hL, i1, iN, P2, hk, hk1, l1, hg, hg1⟩ := S
  set cB := c * (1 + B) with hcB
  have e8 := stD_e8_pos q.P
  have t1 : 0 ≤ (q.l₀:ℝ) / q.k₀ := by positivity
  have t2 : 0 ≤ 144 * cB / stD_e8 q.P := by positivity
  have t3 : (0:ℝ) ≤ 20000 * q.l₀ ^ 4 := by positivity
  have hKe : stD_KS q cB = 2 + q.l₀ / q.k₀ + 144 * cB + 144 * cB / stD_e8 q.P + 20000 * q.l₀ ^ 4 + 64 * 146 * cB := rfl
  obtain ⟨p1, -⟩ := stD_h (L := L) (i := i) hk hk1 l1 hg hg1 hK (by linarith)
  have hll : (mom_l q.l₀ L i : ℝ) * (L:ℝ) ^ i = q.l₀ := by
    have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    simp [mom_l]
  set l := mom_l q.l₀ L i with hl
  have hm := stD_gpow (a := 64 * 146 * cB) (x := 1) (y := 0) hg hg1 hK (by linarith) (by norm_num)
  have hq4 := stD_gpow (a := 20000 * (q.l₀:ℝ) ^ 4) (x := 1) (y := 0) hg hg1 hK (by linarith) (by norm_num)
  rw [Real.rpow_one, Real.rpow_zero] at hm hq4
  have hlne : l ≠ 0 := by intro h; rw [h] at p1; simp at p1
  have hs : ((st_bl b).card : ℝ) ≤ ((L ^ i : ℕ) : ℝ) ^ 4 := by rw [stD_card (by omega)]; push_cast; exact le_rfl
  have hcg : 0 ≤ cB * g := by positivity
  obtain ⟨m0, key⟩ := stD_expA (L := L) (N := N) (i := i) (l := l) (h := l) hlne le_rfl hg.le
    (P := q.P) P2 hA hA (m := cB * g) (by linarith) (by rw [div_self p1.ne', one_pow, one_mul, hcB]; exact le_of_eq (by ring))
      (fun x hx => stD_near_nb hx (k := 16) (by norm_num)) hs φ 0 le_rfl zero_le_one
  have hy : φ + (0:ℝ) • (0 : st_Fld L N) = φ := by simp
  rw [hy, map_zero] at key
  obtain ⟨a2, a4⟩ := stD_avg (by omega) b hlne φ
  rw [a2] at key
  set V := norm_PhiY l ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ with hV
  have V0 : 0 ≤ V := apply_nonneg _ _
  have hR : (0:ℝ) < ((L ^ i : ℕ) : ℝ) := by have := NeZero.pos L; positivity
  have q1 : norm_avg (st_bl b) l φ ≤ V ^ 2 := by
    rw [← a2, inv_mul_le_iff₀ (by positivity)]
    refine (sum_le_card_nsmul _ _ ((l : ℝ) ^ 2 * V ^ 2) fun x hx => ?_).trans ?_
    · have h1 := norm_abs_le_PhiY (R := ((L ^ i : ℕ) : ℝ≥0)) hlne q.P φ (stD_bl_nb b (k := 16) (by norm_num) hx)
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [nsmul_eq_mul, mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)
  have e4 : g * ((L ^ i : ℕ) : ℝ) ^ 4 * (l : ℝ) ^ 4 = g * q.l₀ ^ 4 := by rw [← hll]; push_cast; ring
  rw [e4] at key
  have hfun : (fun ψ : st_Fld L N => Complex.exp (-((1 - 0 : ℝ) * st_VX A (st_bl b) ψ + (0 : ℝ) * st_VX A (st_bl b) (ψ + 0)))) = fun ψ => Complex.exp (-st_Vb A b ψ) := by
    funext ψ; simp [st_Vb]
  rw [hfun] at key
  have hT : norm_T (st_Ph q N i l) (fun ψ => Complex.exp (-st_Vb A b ψ)) φ ≤ _ := key
  refine (mul_le_mul_right hT _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set X := 4 + 20000 * (g * (q.l₀:ℝ) ^ 4) - g / 128 * ∑ x ∈ st_bl b, φ x ^ 4 + 2 * (cB * g) * norm_avg (st_bl b) l φ + 146 * (cB * g) * 0 ^ 2 +
          144 * (cB * g) * (1 + V) ^ 2 with hX
  calc _ ≤ k.factorial * Real.exp (1 + V) * Real.exp (θ * (1 + V) ^ 2) * Real.exp X := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lat_pow_exp k V0) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = k.factorial * Real.exp (1 + V + θ * (1 + V) ^ 2 + X) := by rw [Real.exp_add (1 + V + _) X, Real.exp_add (1 + V)]; ring
    _ ≤ k.factorial * Real.exp (11 + 1 / 8 * V ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h4 : 0 ≤ g / 128 * ∑ x ∈ st_bl b, φ x ^ 4 := by positivity
        have h5 : 2 * (cB * g) * norm_avg (st_bl b) l φ ≤ 2 * (cB * g) * V ^ 2 := mul_le_mul_of_nonneg_left q1 (by positivity)
        have h6 : θ * (1 + V) ^ 2 ≤ 1 / 64 * (1 + V) ^ 2 := mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
        have h7 : 2 * (cB * g) * V ^ 2 + 144 * (cB * g) * (1 + V) ^ 2 ≤ 1 / 64 * (1 + V) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (V - 8), sq_nonneg (1 - V)]
    _ = _ := by rw [Real.exp_add]; ring
end stab
end Rg
