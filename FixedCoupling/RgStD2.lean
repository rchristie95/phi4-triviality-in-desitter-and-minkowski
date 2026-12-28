import FixedCoupling.RgStD1c
/-!
# Package 4, part 4: `e^{-V(s)}` for good potentials; numbers at the scales `ℓ_i`, `𝔥_i`; absorption of powers; 4c, 4d
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section exp
variable {L N : ℕ} [NeZero L]
/-- The exponential of good potentials on a set of sites, at any field scale `h ≥ ℓ_i`. -/
theorem stD_expA {i : ℕ} {l h : ℝ≥0} (hl : l ≠ 0) (hlh : l ≤ h) {g B c m : ℝ} (hg : 0 ≤ g) {P : ℕ} (hP : 2 ≤ P) {A A' : st_Pot L N}
    (hA : st_Good i l g B c A) (hA' : st_Good i l g B c A') (hm1 : m ≤ 1) (hm : ((h : ℝ) / l) ^ 2 * (c * ((1 + B) * g)) ≤ m)
    {s : Finset (norm_Site 4 (L ^ N))} {Y : Set (norm_Site 4 (L ^ N))} (hY : ∀ x ∈ s, stD_near x ⊆ Y) (hs : (s.card : ℝ) ≤ ((L ^ i : ℕ) : ℝ) ^ 4)
    (φ ζ : st_Fld L N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ m ∧ norm_T (norm_Phi h ((L ^ i : ℕ) : ℝ≥0) P) (fun ψ => Complex.exp (-((1 - t : ℝ) * st_VX A s ψ + (t : ℝ) * st_VX A' s (ψ + ζ)))) φ
      ≤ ENNReal.ofReal (Real.exp (4 + 20000 * (g * ((L ^ i : ℕ) : ℝ) ^ 4 * (h : ℝ) ^ 4) - g / 128 * ∑ x ∈ s, (φ + t • ζ) x ^ 4
        + 2 * m * (((((L ^ i : ℕ) : ℝ) ^ 4) * (h : ℝ) ^ 2)⁻¹ * ∑ x ∈ s, (φ + t • ζ) x ^ 2) + 146 * m * norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) P Y ζ ^ 2
        + 144 * m * (1 + norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) P Y φ) ^ 2)) := by
  obtain ⟨m0, k1⟩ := stD_good_co hl hlh hP hA hm1 hm hY hs
  obtain ⟨-, k2⟩ := stD_good_co hl hlh hP hA' hm1 hm hY hs
  have hh : h ≠ 0 := by intro h0; rw [h0] at hlh; exact hl (le_antisymm hlh zero_le)
  have hR : (0:ℝ) < ((L ^ i : ℕ) : ℝ) := by have := NeZero.pos L; positivity
  refine ⟨m0, ?_⟩
  simp only [stD_VX_eq]
  refine (stD_raw (fun x hx => hY x hx (stD_near_self x)) hh (by positivity) hs m0 hm1 (by positivity) (by positivity) (by positivity) k1 k2 φ ζ ht0 ht1).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  ring

/-- The numbers at `𝔥_i`. -/
theorem stD_h {i : ℕ} {l₀ : ℝ≥0} {k₀ g K : ℝ} (hk : 0 < k₀) (hk1 : k₀ ≤ 1) (hl : 1 ≤ (l₀ : ℝ)) (hg : 0 < g) (hg1 : g ≤ 1)
    (hK : K * g ^ (1 / 100 : ℝ) ≤ 1) (hK1 : l₀ / k₀ ≤ K) :
    0 < (mom_l l₀ L i : ℝ) ∧ mom_l l₀ L i ≤ st_h k₀ L i g ∧ 0 < (st_h k₀ L i g : ℝ) ∧
    g * ((L ^ i : ℕ) : ℝ) ^ 4 * (st_h k₀ L i g : ℝ) ^ 4 = k₀ ^ 4 ∧
    ((mom_l l₀ L i : ℝ) / st_h k₀ L i g) ^ 2 = (l₀ / k₀) ^ 2 * g ^ (1 / 2 : ℝ) ∧
    ((st_h k₀ L i g : ℝ) / mom_l l₀ L i) ^ 2 * g ≤ g ^ (1 / 2 : ℝ) := by
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have e1 : (mom_l l₀ L i : ℝ) = l₀ * ((L:ℝ) ^ i)⁻¹ := by simp [mom_l, div_eq_mul_inv]
  have e2 : (st_h k₀ L i g : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * ((L:ℝ) ^ i)⁻¹ := by
    rw [st_h, Real.coe_toNNReal _ (by positivity)]
  have h0 : (0:ℝ) < l₀ := by linarith
  have p1 : 0 < (mom_l l₀ L i : ℝ) := by rw [e1]; positivity
  have p2 : 0 < (st_h k₀ L i g : ℝ) := by rw [e2]; positivity
  have g4 : (g ^ (-1 / 4 : ℝ)) ^ 4 = g⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num [Real.rpow_neg_one]
  have g2 : (g ^ (-1 / 4 : ℝ)) ^ 2 = g ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  refine ⟨p1, ?_, p2, ?_, ?_, ?_⟩
  · have h1 := stD_gpow (x := 1 / 4) (y := 0) hg hg1 hK hK1 (by norm_num)
    rw [Real.rpow_zero] at h1
    have h2 : (l₀ : ℝ) ≤ k₀ * g ^ (-1 / 4 : ℝ) := by
      have h3 : g ^ (1 / 4 : ℝ) * g ^ (-1 / 4 : ℝ) = 1 := by rw [← Real.rpow_add hg]; norm_num
      have h4 : (l₀:ℝ) * g ^ (1 / 4 : ℝ) ≤ k₀ := by
        rw [div_mul_eq_mul_div, div_le_one hk] at h1; exact h1
      calc (l₀:ℝ) = l₀ * g ^ (1 / 4 : ℝ) * g ^ (-1 / 4 : ℝ) := by rw [mul_assoc, h3, mul_one]
        _ ≤ _ := by gcongr
    rw [← NNReal.coe_le_coe, e1, e2]; gcongr
  · rw [e2, mul_pow, mul_pow, g4]; push_cast; field_simp
  · rw [e1, e2]; exact norm_scale_ratio hg (by positivity)
  · have h3 : ((st_h k₀ L i g : ℝ) / mom_l l₀ L i) ^ 2 = (k₀ / l₀) ^ 2 * g ^ (-1 / 2 : ℝ) := by
      rw [e1, e2, div_pow, mul_pow, mul_pow, mul_pow, g2]; field_simp
    rw [h3]
    have h4 : (k₀ / l₀) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one h0]; linarith)
    have h5 : g ^ (-1 / 2 : ℝ) * g = g ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one g]; rw [← Real.rpow_add hg]; norm_num
    rw [mul_assoc, h5]; exact mul_le_of_le_one_left (by positivity) h4
end exp

/-! ### Absorption of powers of the field -/
noncomputable def stD_CA (K : ℕ) (k₄ κ a C5 : ℝ) : ℝ :=
  K.factorial * Real.exp (5 + 20000 * k₄ + C5 ^ 2 / (2 * a) + C5 ^ 2 + a / 4 + 32 * (3 + κ + a / 2) ^ 2 / k₄)
/-- The size of the coefficient of `(1+V)²` that can be absorbed. -/
noncomputable def stD_eta (a C5 : ℝ) : ℝ := a / (8 * (1 + C5 ^ 2))
theorem stD_abs (K : ℕ) {k₄ κ a C5 : ℝ} (hk : 0 < k₄) (hκ : 0 ≤ κ) (ha : 0 < a) {w A V q m θ : ℝ} (hV : 0 ≤ V)
    (hq0 : 0 ≤ q) (hq : q ≤ w ^ 2) (hVA : V ≤ C5 * (w + A)) (hm : m ≤ 1) (hθ : θ ≤ stD_eta a C5) :
    (1 + V) ^ K * Real.exp (4 + 20000 * k₄ - k₄ / 128 * w ^ 4 + 2 * m * q + θ * (1 + V) ^ 2) ≤ stD_CA K k₄ κ a C5 * Real.exp (-κ * q + a * A ^ 2) := by
  calc _ ≤ K.factorial * Real.exp (1 + V) * Real.exp (4 + 20000 * k₄ - k₄ / 128 * w ^ 4 + 2 * m * q + θ * (1 + V) ^ 2) :=
        mul_le_mul_of_nonneg_right (lat_pow_exp K hV) (Real.exp_pos _).le
    _ = K.factorial * Real.exp (1 + V + (4 + 20000 * k₄ - k₄ / 128 * w ^ 4 + 2 * m * q + θ * (1 + V) ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ K.factorial * Real.exp (5 + 20000 * k₄ + C5 ^ 2 / (2 * a) + C5 ^ 2 + a / 4 + 32 * (3 + κ + a / 2) ^ 2 / k₄ + (-κ * q + a * A ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : V ≤ C5 ^ 2 / (2 * a) + a / 2 * A ^ 2 + C5 ^ 2 + w ^ 2 := by
          have e1 : C5 * A ≤ C5 ^ 2 / (2 * a) + a / 2 * A ^ 2 := by
            have : C5 ^ 2 / (2 * a) + a / 2 * A ^ 2 - C5 * A = (C5 - a * A) ^ 2 / (2 * a) := by field_simp; ring
            have : 0 ≤ (C5 - a * A) ^ 2 / (2 * a) := by positivity
            linarith
          nlinarith [sq_nonneg (C5 - w), sq_nonneg C5, sq_nonneg w]
        have h2 : θ * (1 + V) ^ 2 ≤ a / 4 + a / 2 * w ^ 2 + a / 2 * A ^ 2 := by
          have hη : 0 ≤ stD_eta a C5 := by unfold stD_eta; positivity
          have e1 : (1 + V) ^ 2 ≤ 2 + 4 * C5 ^ 2 * (w ^ 2 + A ^ 2) := by
            have e2 : V ^ 2 ≤ (C5 * (w + A)) ^ 2 := pow_le_pow_left₀ hV hVA 2
            have e3 : (C5 * (w + A)) ^ 2 ≤ C5 ^ 2 * (2 * (w ^ 2 + A ^ 2)) := by
              rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _); nlinarith [sq_nonneg (w - A)]
            nlinarith [sq_nonneg (1 - V)]
          have e2 : 2 + 4 * C5 ^ 2 * (w ^ 2 + A ^ 2) ≤ 4 * (1 + C5 ^ 2) * (1 / 2 + (w ^ 2 + A ^ 2)) := by
            nlinarith [sq_nonneg C5, sq_nonneg w, sq_nonneg A]
          calc θ * (1 + V) ^ 2 ≤ stD_eta a C5 * (1 + V) ^ 2 := mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
            _ ≤ stD_eta a C5 * (4 * (1 + C5 ^ 2) * (1 / 2 + (w ^ 2 + A ^ 2))) := mul_le_mul_of_nonneg_left (e1.trans e2) hη
            _ = a / 4 + a / 2 * w ^ 2 + a / 2 * A ^ 2 := by unfold stD_eta; field_simp; ring
        have h3 : 2 * m * q ≤ 2 * q := by nlinarith
        have h4 : (3 + κ + a / 2) * w ^ 2 ≤ k₄ / 128 * w ^ 4 + 32 * (3 + κ + a / 2) ^ 2 / k₄ := by
          have : k₄ / 128 * w ^ 4 + 32 * (3 + κ + a / 2) ^ 2 / k₄ - (3 + κ + a / 2) * w ^ 2 = (k₄ * w ^ 2 - 64 * (3 + κ + a / 2)) ^ 2 / (128 * k₄) := by
            field_simp; ring
          have : 0 ≤ (k₄ * w ^ 2 - 64 * (3 + κ + a / 2)) ^ 2 / (128 * k₄) := by positivity
          linarith
        have h5 : κ * q ≤ κ * w ^ 2 := by gcongr
        linarith
    _ = _ := by rw [stD_CA, Real.exp_add]; ring
theorem stD_CA_one (K : ℕ) {k₄ κ a C5 : ℝ} (hk : 0 < k₄) (ha : 0 < a) : 1 ≤ stD_CA K k₄ κ a C5 := by
  unfold stD_CA
  have h1 : (1:ℝ) ≤ K.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero K)
  have h2 : (1:ℝ) ≤ Real.exp (5 + 20000 * k₄ + C5 ^ 2 / (2 * a) + C5 ^ 2 + a / 4 + 32 * (3 + κ + a / 2) ^ 2 / k₄) := Real.one_le_exp (by positivity)
  nlinarith

/-- The regulator of one block. -/
theorem stD_R1 {L N i : ℕ} [NeZero L] (q : st_Prm) (g γ : ℝ) (b : st_Blk L N i) (φ : st_Fld L N) : st_RcG q g γ {b} φ =
    Real.exp (-(q.κ / γ) * norm_avg (st_bl b) (st_h q.k₀ L i g) φ +
      γ / 2 * norm_PhiA (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2) := by
  rw [st_RcG, norm_cG_eq]; simp only [sum_singleton]; ring_nf
theorem stD_G1 {L N i : ℕ} [NeZero L] (q : st_Prm) (γ : ℝ) (b : st_Blk L N i) (φ : st_Fld L N) : st_RG q {b} φ ^ γ =
    Real.exp (γ * norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ ^ 2) := by
  rw [st_RG, norm_G_rpow]; simp only [sum_singleton]

/-- Averages over a block and sums over its sites. -/
theorem stD_avg {L N i : ℕ} [NeZero L] (hi : i ≤ N) (b : st_Blk L N i) {h : ℝ≥0} (hh : h ≠ 0) (φ : st_Fld L N) :
    ((((L ^ i : ℕ) : ℝ) ^ 4) * (h : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_bl b, φ x ^ 2 = norm_avg (st_bl b) h φ ∧
    (((L ^ i : ℕ) : ℝ) ^ 4 * (h : ℝ) ^ 4)⁻¹ * ∑ x ∈ st_bl b, φ x ^ 4 = lat_avg4 (st_bl b) h φ := by
  have hh' : (0:ℝ) < h := by positivity
  have hR : (0:ℝ) < ((L ^ i : ℕ) : ℝ) := by have := NeZero.pos L; positivity
  have hc : ((st_bl b).card : ℝ) = ((L ^ i : ℕ) : ℝ) ^ 4 := by rw [stD_card hi]; push_cast; rfl
  unfold norm_avg lat_avg4
  rw [hc]; simp only [div_pow, ← sum_div]
  constructor <;> field_simp

set_option maxHeartbeats 1600000 in
theorem st_4c : Spec4c := by
  intro k
  have hκ0 : ∀ κ : ℝ, 0 ≤ max κ 0 := fun κ => le_max_right _ _
  refine stD_lvl10 (fun P Nc k₀ κ => stD_CA k (if 0 < k₀ then k₀ ^ 4 else 1) (max κ 0) (1 / 2) 1)
    (fun P Nc k₀ κ => stD_CA_one k (by split_ifs with h; exacts [by positivity, one_pos]) (by norm_num)) (fun _ _ _ _ => 0)
    (fun _ q _ _ c _ _ B => 1 + q.l₀ / q.k₀ + 146 * (c * (1 + B)) * (1 + (q.l₀ / q.k₀) ^ 2)) st_lvl1_true ?_
  intro E hE _ C₁ _ _ hK A A' hA hA' b φ ζ t
  obtain ⟨l1, -⟩ := stD_l0 hE
  have hk := hE.k0
  have hg := hE.g0
  have hg1 := hE.g1
  have hκ := hE.κ0
  have hc := hE.c1
  have hB := hE.B1
  simp only [hk, ite_true, max_eq_left hκ.le]
  have hlk : 0 < (E.q.l₀ : ℝ) / E.q.k₀ := by positivity
  set lk := (E.q.l₀ : ℝ) / E.q.k₀ with hlk'
  set cB := E.c * (1 + E.B) with hcB
  have cB1 : 1 ≤ cB := by nlinarith
  set K := 1 + lk + 146 * cB * (1 + lk ^ 2) with hKd
  have K0 : 0 ≤ 146 * cB * (1 + lk ^ 2) := by positivity
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := stD_h (L := E.L) (i := E.j) hk hE.k1 l1 hg hg1 hK (by linarith)
  set h := st_h E.q.k₀ E.L E.j E.g with hh
  set l := mom_l E.q.l₀ E.L E.j with hl
  have hhH : E.H true = h := rfl
  have hj : E.j ≤ E.N := by have := hE.sc.hj; omega
  set m := cB * E.g ^ (1 / 2 : ℝ) with hm
  have m1 : m ≤ 1 := by
    have := stD_gpow (a := cB) (x := 1 / 2) (y := 0) hg hg1 hK (by nlinarith [sq_nonneg lk]) (by norm_num)
    rwa [Real.rpow_zero] at this
  have hY : ∀ x ∈ st_bl b, stD_near x ⊆ st_nb 15 b := fun x hx => stD_near_nb hx (by norm_num)
  have hs : ((st_bl b).card : ℝ) ≤ ((E.L ^ E.j : ℕ) : ℝ) ^ 4 := by rw [stD_card hj]; push_cast; exact le_rfl
  obtain ⟨m0, key⟩ := stD_expA (L := E.L) (N := E.N) (i := E.j) (l := l) (h := h) (by intro h; rw [h] at p1; simp at p1) p2 hg.le
    (P := E.q.P) (by have := hE.hP; omega) hA hA' m1 (by
      calc ((h:ℝ) / l) ^ 2 * (E.c * ((1 + E.B) * E.g)) = cB * (((h:ℝ) / l) ^ 2 * E.g) := by rw [hcB]; ring
        _ ≤ m := by rw [hm]; gcongr) hY hs φ ζ t.2.1 t.2.2
  set y := φ + (t:ℝ) • ζ with hy
  have hhne : h ≠ 0 := by intro h; rw [h] at p3; simp at p3
  obtain ⟨a2, a4⟩ := stD_avg hj b hhne y
  rw [a2] at key
  set w := lat_avg4 (st_bl b) h y ^ (1 / 4 : ℝ) with hw
  have hA4 : 0 ≤ lat_avg4 (st_bl b) h y := by unfold lat_avg4; positivity
  have w0 : 0 ≤ w := Real.rpow_nonneg hA4 _
  have hw4 : lat_avg4 (st_bl b) h y = w ^ 4 := by rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hA4]; norm_num
  have e4 : E.g / 128 * ∑ x ∈ st_bl b, y x ^ 4 = E.q.k₀ ^ 4 / 128 * w ^ 4 := by
    rw [← hw4, ← a4, ← p4]
    have : (0:ℝ) < ((E.L ^ E.j : ℕ) : ℝ) := by have := NeZero.pos E.L; positivity
    field_simp
  rw [p4, e4] at key
  set v := norm_PhiA h ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) (st_cht b) y with hv
  set V := norm_PhiA l ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) y with hV
  have hlne : l ≠ 0 := by intro h; rw [h] at p1; simp at p1
  have V0 : 0 ≤ V := apply_nonneg _ _
  have v0 : 0 ≤ v := apply_nonneg _ _
  have lh1 : (l:ℝ) / h ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast p2) p3.le
  have vV : v ≤ V := (stD_PhiA_mono _ _ _ (stD_nb_mono b (by norm_num)) _ _).trans
    ((stD_PhiA_scale hhne hlne _ _ _ _ _).trans (mul_le_of_le_one_left V0 lh1))
  have hpb : E.pb b y = 1 + w + v := rfl
  have q0 : 0 ≤ norm_avg (st_bl b) h y := by unfold norm_avg; positivity
  have key2 := stD_abs k (A := V) (w := w) (k₄ := E.q.k₀ ^ 4) (κ := E.q.κ) (a := 1 / 2) (C5 := 1) (by positivity) hκ.le (by norm_num)
    (V := w + v) (by positivity) q0 (lat_avg_sq _ _ _) (by linarith) m1 (θ := 0) (by unfold stD_eta; norm_num)
  have hZ : norm_PhiY h ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) ζ ^ 2 ≤ lk ^ 2 * E.g ^ (1 / 2 : ℝ) * E.nz E.j b ζ ^ 2 := by
    rw [← p5, ← mul_pow]
    refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ 2
    refine (stD_PhiY_scale hhne hlne _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) ζ
  have g14 : (0:ℝ) < E.g ^ (1 / 4 : ℝ) := by positivity
  have g12 : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have f1 : 146 * m * norm_PhiY h ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) ζ ^ 2 ≤ E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := stD_gpow (a := 146 * cB * lk ^ 2) (x := 1 / 2) (y := 1 / 4) hg hg1 hK (by nlinarith) (by norm_num)
    refine le_trans ?_ this
    calc 146 * m * (lk ^ 2 * E.g ^ (1 / 2 : ℝ)) = (146 * cB * lk ^ 2 * E.g ^ (1 / 2 : ℝ)) * E.g ^ (1 / 2 : ℝ) := by rw [hm]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) g12
  have f2 : 144 * m * (1 + norm_PhiY h ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) φ) ^ 2 ≤ E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := stD_gpow (a := 144 * cB) (x := 1 / 2) (y := 1 / 4) hg hg1 hK (by nlinarith [sq_nonneg lk]) (by norm_num)
    rw [hm]; linarith
  have hT : E.T' true (fun ψ => Complex.exp (-((1 - (t : ℝ) : ℝ) * st_Vb A b ψ + ((t : ℝ) : ℂ) * st_Vb A' b (ψ + ζ)))) φ ≤ _ := key
  refine (mul_le_mul_right hT _).trans ?_
  rw [← ENNReal.ofReal_mul (by rw [hpb]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hR : E.R true 1 {b} y = Real.exp (-E.q.κ * norm_avg (st_bl b) h y + 1 / 2 * V ^ 2) := by
    show st_RcG E.q E.g 1 {b} y = _
    rw [stD_R1]; simp only [div_one]; rfl
  rw [hR, hpb, show 1 + w + v = 1 + (w + v) by ring]
  calc _ ≤ (1 + (w + v)) ^ k * (Real.exp (4 + 20000 * E.q.k₀ ^ 4 - E.q.k₀ ^ 4 / 128 * w ^ 4 + 2 * m * norm_avg (st_bl b) h y + 0 * (1 + (w + v)) ^ 2) *
        Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ = ((1 + (w + v)) ^ k * Real.exp (4 + 20000 * E.q.k₀ ^ 4 - E.q.k₀ ^ 4 / 128 * w ^ 4 + 2 * m * norm_avg (st_bl b) h y + 0 * (1 + (w + v)) ^ 2)) *
        Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key2 (Real.exp_pos _).le) (Real.exp_pos _).le
end Rg
