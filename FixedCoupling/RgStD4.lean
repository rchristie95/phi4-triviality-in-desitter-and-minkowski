import FixedCoupling.RgStD3
/-!
# Package 4, part 7: 4h, 4i
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {L N : ℕ} [NeZero L]
/-- `e^{-A(s)}` for a part `s` of a block, with quadratic decay `κ`. -/
theorem stD_expST {q : st_Prm} {i : ℕ} {g : ℝ} (S : stD_Scl q L N i g) {c B : ℝ} (hc : 0 ≤ c * (1 + B)) (hK : stD_KS q (c * (1 + B)) * g ^ (1 / 100 : ℝ) ≤ 1)
    {A : st_Pot L N} (hA : st_Good i (mom_l q.l₀ L i) g B c A) (b : st_Blk L N i) {s : Finset (norm_Site 4 (L ^ N))} (hs : s ⊆ st_bl b)
    (φ : st_Fld L N) {κ : ℝ} :
    norm_T (st_Ph q N i (st_h q.k₀ L i g)) (fun ψ => Complex.exp (-st_VX A s ψ)) φ ≤
    ENNReal.ofReal (Real.exp (20004 + 32 * (2 + κ) ^ 2 / q.k₀ ^ 4 - κ * ((((L ^ i : ℕ) : ℝ) ^ 4 * (st_h q.k₀ L i g : ℝ) ^ 2)⁻¹ * ∑ x ∈ s, φ x ^ 2) +
      144 * (c * (1 + B)) * g ^ (1 / 2 : ℝ) * (1 + norm_PhiY (st_h q.k₀ L i g) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 15 b) φ) ^ 2)) := by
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
  have hs' : (s.card : ℝ) ≤ ((L ^ i : ℕ) : ℝ) ^ 4 := by
    have := card_le_card hs
    rw [stD_card (by omega)] at this; exact_mod_cast this
  obtain ⟨m0, key⟩ := stD_expA (L := L) (N := N) (i := i) (l := l) (h := h) (by intro h; rw [h] at p1; simp at p1) p2 hg.le
    (P := q.P) P2 hA hA m1 (by
      calc ((h:ℝ) / l) ^ 2 * (c * ((1 + B) * g)) = cB * (((h:ℝ) / l) ^ 2 * g) := by rw [hcB]; ring
        _ ≤ m := by rw [hm]; gcongr) (fun x hx => stD_near_nb (hs hx) (k := 15) (by norm_num)) hs' φ 0 le_rfl zero_le_one
  have hy : φ + (0:ℝ) • (0 : st_Fld L N) = φ := by simp
  have hfun : (fun ψ : st_Fld L N => Complex.exp (-((1 - 0 : ℝ) * st_VX A s ψ + (0 : ℝ) * st_VX A s (ψ + 0)))) = fun ψ => Complex.exp (-st_VX A s ψ) := by
    funext ψ; simp
  rw [hy, map_zero, hfun, p4] at key
  refine le_trans key (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hR : (0:ℝ) < ((L ^ i : ℕ) : ℝ) := by have := NeZero.pos L; positivity
  set n := ((L ^ i : ℕ) : ℝ) ^ 4 with hn
  have hn0 : 0 < n := by positivity
  set a := (n * (h:ℝ) ^ 2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have hga : g = q.k₀ ^ 4 * n * a ^ 2 := by rw [ha, ← p4]; field_simp
  have k41 : q.k₀ ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
  have site : ∀ x ∈ s, (2 + κ) * (a * φ x ^ 2) - g / 128 * φ x ^ 4 ≤ 32 * (2 + κ) ^ 2 / q.k₀ ^ 4 * n⁻¹ := fun x _ => by
    have : 32 * (2 + κ) ^ 2 / q.k₀ ^ 4 * n⁻¹ - ((2 + κ) * (a * φ x ^ 2) - g / 128 * φ x ^ 4) = (q.k₀ ^ 4 * n * (a * φ x ^ 2) - 64 * (2 + κ)) ^ 2 / (128 * q.k₀ ^ 4 * n) := by
      rw [hga]; field_simp; ring
    have : 0 ≤ (q.k₀ ^ 4 * n * (a * φ x ^ 2) - 64 * (2 + κ)) ^ 2 / (128 * q.k₀ ^ 4 * n) := by positivity
    linarith
  have h1 := sum_le_card_nsmul _ _ _ site
  rw [nsmul_eq_mul, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h1
  have h2 : (s.card : ℝ) * (32 * (2 + κ) ^ 2 / q.k₀ ^ 4 * n⁻¹) ≤ 32 * (2 + κ) ^ 2 / q.k₀ ^ 4 := by
    calc _ ≤ n * (32 * (2 + κ) ^ 2 / q.k₀ ^ 4 * n⁻¹) := by gcongr
      _ = _ := by field_simp
  have h3 : 0 ≤ a * ∑ x ∈ s, φ x ^ 2 := by positivity
  have h4 : 2 * m * (a * ∑ x ∈ s, φ x ^ 2) ≤ 2 * (a * ∑ x ∈ s, φ x ^ 2) := by nlinarith
  have h5 : 144 * cB * g ^ (1 / 2 : ℝ) = 144 * m := by rw [hm]; ring
  rw [h5]
  linarith

theorem stD_expSF {q : st_Prm} {i : ℕ} {g : ℝ} (S : stD_Scl q L N i g) {c B : ℝ} (hc : 0 ≤ c * (1 + B)) (hK : stD_KS q (c * (1 + B)) * g ^ (1 / 100 : ℝ) ≤ 1)
    {A : st_Pot L N} (hA : st_Good i (mom_l q.l₀ L i) g B c A) (b : st_Blk L N i) {s : Finset (norm_Site 4 (L ^ N))} (hs : s ⊆ st_bl b) :
    norm_T (st_Ph q N i (mom_l q.l₀ L i)) (fun ψ => Complex.exp (-st_VX A s ψ)) 0 ≤ ENNReal.ofReal (Real.exp 6) := by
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
  have hs' : (s.card : ℝ) ≤ ((L ^ i : ℕ) : ℝ) ^ 4 := by
    have := card_le_card hs
    rw [stD_card (by omega)] at this; exact_mod_cast this
  have hcg : 0 ≤ cB * g := by positivity
  obtain ⟨m0, key⟩ := stD_expA (L := L) (N := N) (i := i) (l := l) (h := l) (by intro h; rw [h] at p1; simp at p1) le_rfl hg.le
    (P := q.P) P2 hA hA (m := cB * g) (by linarith) (by rw [div_self p1.ne', one_pow, one_mul, hcB]; exact le_of_eq (by ring))
      (fun x hx => stD_near_nb (hs hx) (k := 15) (by norm_num)) hs' 0 0 le_rfl zero_le_one
  have hfun : (fun ψ : st_Fld L N => Complex.exp (-((1 - 0 : ℝ) * st_VX A s ψ + (0 : ℝ) * st_VX A s (ψ + 0)))) = fun ψ => Complex.exp (-st_VX A s ψ) := by
    funext ψ; simp
  have e4 : g * ((L ^ i : ℕ) : ℝ) ^ 4 * (l : ℝ) ^ 4 = g * q.l₀ ^ 4 := by rw [← hll]; push_cast; ring
  rw [hfun, e4, map_zero] at key
  refine key.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  simp only [smul_zero, add_zero, Pi.zero_apply]
  norm_num
  linarith
/-- The number of blocks of scale `j` in a block of scale `j+1`. -/
theorem stD_pre_card {j : ℕ} (hj : j + 1 ≤ N) (B : st_Blk L N (j + 1)) : (st_pre {B} : Finset (st_Blk L N j)).card = L ^ 4 := by
  rw [← sob_sub_card hj ((st_e L N (j + 1)).symm B)]
  refine card_bij (fun b _ => (st_e L N j).symm b) (fun b hb => ?_) (fun a _ b _ h => (st_e L N j).symm.injective h) (fun b hb => ⟨st_e L N j b, ?_, by simp⟩)
  · simp only [st_pre, mem_filter, mem_univ, true_and, mem_singleton] at hb; exact (st_up_iff hj b B).1 hb
  · simp only [st_pre, mem_filter, mem_univ, true_and, mem_singleton]; exact (st_up_iff hj _ B).2 (by simpa using hb)
theorem stD_sites_pre {j : ℕ} (hj : j + 1 ≤ N) (B : st_Blk L N (j + 1)) {S : Finset (st_Blk L N j)} (hS : S ⊆ st_pre {B}) : st_sites S ⊆ st_bl B := by
  intro x hx
  simp only [st_sites, mem_filter, mem_univ, true_and] at hx
  rw [st_mem_bl hj, ← st_up_bk hj]
  simpa [st_pre] using hS hx
end

theorem stD_ep_pos {E : st_Env} (hE : E.Ok) (s : Bool) : 0 < E.ep s := by
  have := hE.g0; have := hE.B1
  cases s <;> simp only [st_Env.ep, Bool.false_eq_true, ite_true, ite_false] <;> positivity
/-- `C₀`: the constant of 2f. -/
noncomputable def stD_D4 (C : ℝ) (q : st_Prm) (c : ℝ) : ℝ := 16 * C * (1 + q.l₀ / |q.k₀|) * |c| + 1
/-- The constants for many factors `W₊[A](b)`. -/
structure stD_dl (E : st_Env) (D : ℝ) (s : Bool) (A : E.Pot) (δ : ℝ) : Prop where
  h0 : 0 ≤ δ
  h1 : δ ≤ 1
  ep : δ ≤ (D * E.ep s) ^ 2
  gg : 12 * (E.L:ℝ) ^ 4 * δ ^ (1 / 12 : ℝ) ≤ E.g ^ (1 / 50 : ℝ)
  W : ∀ (B : E.Bp) φ, ∀ b ∈ st_pre {B}, E.Tp s (st_WB (E.w + E.Γ) A b) φ ≤ ENNReal.ofReal (δ * (1 + E.php s (st_nb 15 B) φ) ^ 6)
noncomputable def stD_Kd (C : ℝ) (q : st_Prm) (L : ℕ) (c B : ℝ) : ℝ :=
  stD_K4 C q (c * (1 + B)) + 12 * L ^ 4 * ((16 * C * (1 + q.l₀ / |q.k₀|) * |c| + 1) * |1 + B|)
set_option maxHeartbeats 1600000 in
theorem stD_dl_ex {E : st_Env} (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (h2 : ∀ (s : Bool) (A A' : E.Pot) (φ : E.Fld), ∀ b : E.Bk, E.Tp s (∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) A A' x) φ ≤
      ENNReal.ofReal (C * E.ra s * E.nvp s A * E.nvp s A' * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6))
    (hK : stD_Kd C E.q E.L E.c E.B * E.g ^ (1 / 100 : ℝ) ≤ 1) {A : E.Pot} (hA : E.Gdp E.c A) (s : Bool) :
    ∃ δ, stD_dl E (16 * C * (1 + E.q.l₀ / |E.q.k₀|) * |E.c| + 1) s A δ := by
  unfold stD_Kd at hK
  have hc := hE.c1
  have hB := hE.B1
  have hg := hE.g0
  have hg1 := hE.g1
  have hC0 : 0 ≤ C := by linarith
  rw [abs_of_nonneg hE.k0.le, abs_of_nonneg (by linarith : 0 ≤ E.c)] at hK ⊢
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + E.B)] at hK
  have hcB : 0 ≤ E.c * (1 + E.B) := by positivity
  have lk0 : 0 ≤ (E.q.l₀:ℝ) / E.q.k₀ := by have := hE.k0; positivity
  set lk := (E.q.l₀:ℝ) / E.q.k₀ with hlk
  set D := 16 * C * (1 + lk) * E.c + 1 with hD
  have hD1 : 1 ≤ D := by have : 0 ≤ 16 * C * (1 + lk) * E.c := by positivity
                         linarith
  have hL1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have w0 : 0 ≤ 12 * (E.L:ℝ) ^ 4 * (D * (1 + E.B)) := by positivity
  obtain ⟨k1, k2, k3, k4, k5⟩ := stD_K4_le hC0 hcB hE.k0
  rw [← hlk] at k2 k3
  have K0 := stD_KS_one hcB hE.k0
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg hE.g0.le _
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE (stD_KS_one hcB hE.k0) ((mul_le_mul_of_nonneg_right (by linarith) g0).trans hK)
  have S := stD_sclp hE gp1
  have r := stD_ranv hE hcB hC0 hK (by linarith) (by linarith) (by linarith) (n := fun s => E.nvp s (A)) (fun s => stD_nV_nonneg _ _ _)
    (stD_nv_T S hcB hKS hA) (hA.nrm.trans (by have := hE.gp1; nlinarith)) s
  set δ := C * E.ra s * E.nvp s (A) * E.nvp s (A) with hδ
  have hep := stD_ep_pos hE s
  -- the size of `δ`
  have hδ2 : δ ≤ (D * E.ep s) ^ 2 ∧ δ ≤ (D * (1 + E.B)) ^ 2 * E.g ^ (1 / 2 : ℝ) := by
    obtain ⟨l1, l2, -⟩ := stD_l0 hE
    cases s
    · have hr : E.ra false = 1 := by unfold st_Env.ra; rw [div_self l2.ne', one_pow]
      have hn0 : 0 ≤ E.nvp false (A) := stD_nV_nonneg _ _ _
      have hn : E.nvp false (A) ≤ 2 * E.c * ((1 + E.B) * E.g) := hA.nrm.trans (by
        have := hE.gp1
        calc E.c * ((1 + E.B) * E.gp) ≤ E.c * ((1 + E.B) * (2 * E.g)) := by gcongr
          _ = _ := by ring)
      have e : δ ≤ (D * ((1 + E.B) * E.g)) ^ 2 := by
        calc δ ≤ C * 1 * (2 * E.c * ((1 + E.B) * E.g)) * (2 * E.c * ((1 + E.B) * E.g)) := by rw [hδ, hr]; gcongr
          _ = 4 * C * E.c ^ 2 * ((1 + E.B) * E.g) ^ 2 := by ring
          _ ≤ D ^ 2 * ((1 + E.B) * E.g) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have : 4 * C * E.c ≤ D := by rw [hD]; nlinarith [mul_nonneg (mul_nonneg hC0 lk0) (by linarith : 0 ≤ E.c), mul_nonneg hC0 (by linarith : 0 ≤ E.c)]
              have h' : E.c ≤ D := by rw [hD]; nlinarith [mul_nonneg (mul_nonneg hC0 lk0) (by linarith : 0 ≤ E.c), mul_nonneg hC0 (by linarith : 0 ≤ E.c)]
              calc 4 * C * E.c ^ 2 = 4 * C * E.c * E.c := by ring
                _ ≤ D * D := by gcongr
                _ = _ := by ring
          _ = _ := by ring
      refine ⟨by simpa [st_Env.ep] using e, e.trans ?_⟩
      have g2 : E.g ^ 2 ≤ E.g ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
      calc _ = (D * (1 + E.B)) ^ 2 * E.g ^ 2 := by ring
        _ ≤ _ := by gcongr
    · obtain ⟨-, -, -, -, p5, -⟩ := stD_h (L := E.L) (i := E.j) hE.k0 hE.k1 l1 hE.g0 hE.g1 hK (by linarith)
      have hr : E.ra true = lk ^ 2 * E.g ^ (1 / 2 : ℝ) := p5
      have hn0 : 0 ≤ E.nvp true (A) := stD_nV_nonneg _ _ _
      have hn : E.nvp true (A) ≤ 16 := stD_nv_T S hcB hKS hA
      have gg : 0 ≤ E.g ^ (1 / 2 : ℝ) := by positivity
      have e : δ ≤ D ^ 2 * E.g ^ (1 / 2 : ℝ) := by
        calc δ ≤ C * (lk ^ 2 * E.g ^ (1 / 2 : ℝ)) * 16 * 16 := by rw [hδ, hr]; gcongr
          _ = (16 ^ 2 * C * lk ^ 2) * E.g ^ (1 / 2 : ℝ) := by ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ gg
              have h1 : 16 * C * lk ≤ D := by rw [hD]; nlinarith [mul_nonneg (mul_nonneg hC0 lk0) (by linarith : 0 ≤ E.c - 1), mul_nonneg hC0 (by linarith : 0 ≤ E.c)]
              have h2 : 16 * lk ≤ D := by rw [hD]; nlinarith [mul_nonneg (mul_nonneg hC0 lk0) (by linarith : 0 ≤ E.c - 1), mul_nonneg hC0 (by linarith : 0 ≤ E.c), mul_nonneg lk0 (by linarith : 0 ≤ C - 1)]
              calc _ = 16 * C * lk * (16 * lk) := by ring
                _ ≤ D * D := by gcongr
                _ = _ := by ring
      refine ⟨e.trans ?_, e.trans ?_⟩
      · have h1 : E.g ^ (1 / 2 : ℝ) = (E.g ^ (1 / 4 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
        rw [h1, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by linarith)) 2
        simp only [st_Env.ep, ite_true]
        have : 0 ≤ E.B * E.g ^ (1 / 2 : ℝ) := by positivity
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by nlinarith) 2) gg
  refine ⟨δ, r.1, r.2, hδ2.1, ?_, fun B φ b hb => ?_⟩
  · have hDB : 1 ≤ D * (1 + E.B) := by nlinarith
    have h1 : δ ^ (1 / 12 : ℝ) ≤ D * (1 + E.B) * E.g ^ (1 / 24 : ℝ) := by
      calc δ ^ (1 / 12 : ℝ) ≤ ((D * (1 + E.B)) ^ 2 * E.g ^ (1 / 2 : ℝ)) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow r.1 hδ2.2 (by norm_num)
        _ = (D * (1 + E.B)) ^ (1 / 6 : ℝ) * E.g ^ (1 / 24 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hg.le]; norm_num
        _ ≤ _ := by
          gcongr
          calc _ ≤ (D * (1 + E.B)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hDB (by norm_num)
            _ = _ := Real.rpow_one _
    have h2 := stD_gpow (a := 12 * (E.L:ℝ) ^ 4 * (D * (1 + E.B))) (x := 1 / 24) (y := 1 / 50) hg hg1 hK (by linarith) (by norm_num)
    calc _ ≤ 12 * (E.L:ℝ) ^ 4 * (D * (1 + E.B) * E.g ^ (1 / 24 : ℝ)) := by gcongr
      _ = 12 * (E.L:ℝ) ^ 4 * (D * (1 + E.B)) * E.g ^ (1 / 24 : ℝ) := by ring
      _ ≤ _ := h2
  · have hb' : st_up b = B := by simpa [st_pre] using hb
    have := h2 s A A φ b
    rw [hb'] at this; exact this

/-- 4h with a factor `1/2` in the exponent. -/
def stD_4h' : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (S₁ S₂ : Finset E.Bk),
    S₁ ⊆ st_pre {B} → S₂ ⊆ st_pre {B} → Disjoint S₁ S₂ → ∀ (s : Bool) (φ : E.Fld),
    (∏ b ∈ S₁, (1 + E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ)) * ∏ b ∈ S₂, E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤
      ENNReal.ofReal ((C * E.ep s) ^ S₂.card * Real.exp (1 / 2 * E.g ^ (1 / 50 : ℝ) * (1 + E.php s (st_nb 15 B) φ)))
theorem st_4h' (h2f : Spec2f) : stD_4h' := by
  refine st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => 16 * C * (1 + l₀ / |k₀|) * |c| + 1) (fun P Nc k₀ κ L l₀ Cp c C hC => by
    have : 0 ≤ 16 * C * (1 + (l₀:ℝ) / |k₀|) * |c| := by positivity
    linarith) ?_ (stD_lvl11 (fun C q L _ c _ _ B => stD_Kd C q L c B) h2f)
  rintro E hE C hC ⟨h2, hK⟩ γ A hA B S₁ S₂ h1 h2' hd s φ
  obtain ⟨δ, hd0, hd1, hd2, hd3, hd4⟩ := stD_dl_ex hE hC (fun s A A' φ b => (h2 s A A' φ).2.1 b) hK hA.up s
  have hep := stD_ep_pos hE s
  set D := 16 * C * (1 + E.q.l₀ / |E.q.k₀|) * |E.c| + 1 with hD
  have hD1 : 0 ≤ D := by have : 0 ≤ 16 * C * (1 + E.q.l₀ / |E.q.k₀|) * |E.c| := by positivity
                         linarith
  set Q := 1 + E.php s (st_nb 15 B) φ with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; unfold st_Env.php; positivity
  have hj : E.j + 1 ≤ E.N := by have := hE.sc.hj; omega
  have hw : ∀ b ∈ S₁ ∪ S₂, E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤ ENNReal.ofReal (δ * Q ^ 6) := fun b hb => hd4 B φ b (union_subset h1 h2' hb)
  set f : E.Bk → ℝ := fun b => (E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ).toReal with hf
  have hfw : ∀ b ∈ S₁ ∪ S₂, E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ = ENNReal.ofReal (f b) := fun b hb =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hw b hb))).symm
  have f0 : ∀ b, 0 ≤ f b := fun b => ENNReal.toReal_nonneg
  have hcard : (S₁ ∪ S₂).card ≤ E.L ^ 4 := by rw [← stD_pre_card hj B]; exact card_le_card (union_subset h1 h2')
  have key := norm_manyW hd hcard hd0 hd1 hQ0 (fun b _ => f0 b) (fun b hb => ENNReal.toReal_le_of_le_ofReal (by have := hd0; positivity) (hw b hb))
  have e : (∏ b ∈ S₁, (1 + E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ)) * ∏ b ∈ S₂, E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ =
      ENNReal.ofReal ((∏ b ∈ S₁, (1 + f b)) * ∏ b ∈ S₂, f b) := by
    rw [ENNReal.ofReal_mul (prod_nonneg fun b _ => by have := f0 b; linarith), ENNReal.ofReal_prod_of_nonneg (fun b _ => by have := f0 b; linarith),
      ENNReal.ofReal_prod_of_nonneg (fun b _ => f0 b)]
    congr 1
    · refine prod_congr rfl fun b hb => ?_
      rw [ENNReal.ofReal_add zero_le_one (f0 b), ENNReal.ofReal_one, hfw b (mem_union_left _ hb)]
    · exact prod_congr rfl fun b hb => hfw b (mem_union_right _ hb)
  rw [e]
  refine ENNReal.ofReal_le_ofReal (key.trans ?_)
  have hde : 0 ≤ D * E.ep s := by positivity
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hQ0)) (Real.exp_pos _).le (by positivity)
  · calc δ ^ ((S₂.card : ℝ) / 2) ≤ ((D * E.ep s) ^ 2) ^ ((S₂.card : ℝ) / 2) := Real.rpow_le_rpow hd0 hd2 (by positivity)
      _ = (D * E.ep s) ^ S₂.card := by
        rw [← Real.rpow_natCast (D * E.ep s) 2, ← Real.rpow_mul hde, ← Real.rpow_natCast]; congr 1; push_cast; ring
  · linarith
theorem st_4h (h2f : Spec2f) : Spec4h := by
  refine st_lvl1_imp ?_ (st_4h' h2f)
  intro E hE C _ h γ A hA B S₁ S₂ h1 h2 hd s φ
  have hg := hE.g0
  have := stD_ep_pos hE s
  refine (h γ A hA B S₁ S₂ h1 h2 hd s φ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)))
  have : 0 ≤ E.g ^ (1 / 50 : ℝ) * (1 + E.php s (st_nb 15 B) φ) := by unfold st_Env.php; positivity
  linarith
end Rg
