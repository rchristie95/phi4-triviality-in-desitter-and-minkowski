import DSTriviality.SphereCrit

/-!
# `W/S² → 0` (the final section)

`w_small`: along a sequence of spacings `a_n → 0`, with (R), the citations (C1) to (C6) for the flat critical models with constants that do
not depend on `n`, convergence to the flat model at every fixed number of lattice steps, Griffiths' inequality, and the monotonicity of the
response.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos)

/-- `W = ∫ Ω³Ω³Ω³Ω³ |U₄|` in physical units. -/
noncomputable def WP (J : ℝ≥0) (U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ 12 * J ^ 2) * WI U a

/-- What is assumed at one spacing `a`: `G₀` is the critical two-point function of the flat model with coupling `J`, and `G`, `U = -U₄` are
the correlations on the sphere, in lattice units. -/
structure Inp (C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ) (Sig : ℝ≥0) (a : ℝ) (J : ℝ≥0) (G₀ : Z4 → ℝ) (G : Z4 → Z4 → ℝ≥0∞) (U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞) : Prop where
  pos : 0 < a
  /-- (C1) -/
  C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2
  C1' : J * G₀ 0 ≤ C₁
  /-- (C2) -/
  C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v
  C3 : Mono4 G₀
  C4 : Slide G₀ c₄
  /-- (C5), (C6), and the lower bound in (C1) -/
  crit : Crit G₀ J P c₀ c₅ c₆
  G0 : ∀ v, 0 < G₀ v
  /-- the infinite system is a limit of finite ones, and these of block spins -/
  approx : Approx J G U
  /-- Griffiths' inequality, for `t ≥ 0` -/
  griff : ∀ x y, flat G₀ x y ≤ G x y
  /-- `lem:mono` -/
  mono : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → HI G a y ≤ HI G a x
  /-- (R): `⟨Φ(x) X⟩ ≤ Σ S₀` for all `x` -/
  R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI G a x ≤ Sig * SP J (flat G₀) a * ENNReal.ofReal (Om a x)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0} {a : ℝ} {J : ℝ≥0} {G₀ : Z4 → ℝ} {G : Z4 → Z4 → ℝ≥0∞} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞}

/-- The constant in the lower bound of the response. -/
noncomputable def kap (c₂ ρ : ℝ) : ℝ := 8 / 125 * min c₂ (1 / 8) / (ρ + 1) ^ 3

lemma kap_pos (h : 0 < c₂) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < kap c₂ ρ := by
  have : 0 < min c₂ (1 / 8) := lt_min h (by norm_num)
  unfold kap; positivity

/-- **The response is at least `c_R a`**, from (C2). -/
lemma resp_low (h : Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J G₀ G U) (h1 : a ≤ 1) (c0 : 0 < c₂) {x : Z4} (fin : HI G a x ≠ ∞) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : a * nrm x ≤ ρ) : kap c₂ ρ * a ≤ a ^ 2 * J * (HI G a x).toReal := by
  have ha := h.pos
  have J0 : (0 : ℝ) ≤ J := J.2
  set c := min c₂ (1 / 8) with hc
  have cp : 0 < c := lt_min c0 (by norm_num)
  set m := ⌊1 / a⌋₊ with hm
  have m1 : a * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 1 / a)) ha.le
    rwa [mul_one_div_cancel ha.ne'] at this
  have m2 : 1 ≤ a * (2 * m + 1) := by
    have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (1 / a)).le ha.le
    rw [mul_one_div_cancel ha.ne'] at this
    have p : 0 ≤ a * (m : ℝ) := by positivity
    nlinarith
  have low : ∀ y ∈ zb m, 8 / 125 * (c * a ^ 3 / (ρ + 1) ^ 3) ≤ Om a y ^ 3 * (J * G₀ (x - y)) := fun y hy => by
    have ym := mem_zb.1 hy
    have o : 2 / 5 ≤ Om a y := by
      unfold Om
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have e : ∀ l, a ^ 2 * (y l : ℝ) ^ 2 ≤ 1 := fun l => by
        have h2 : |((y l : ℤ) : ℝ)| ≤ m := by
          have h3 : ((y l).natAbs : ℝ) ≤ m := by exact_mod_cast (le_nrm y l).trans ym
          rwa [Nat.cast_natAbs, Int.cast_abs] at h3
        rw [← sq_abs (y l : ℝ), ← mul_pow]
        exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left h2 ha.le).trans m1)
      rw [mul_sum]
      have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin 4))) => e l
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this; linarith
    have g : c * a ^ 3 / (ρ + 1) ^ 3 ≤ J * G₀ (x - y) := by
      have r1 : 1 ≤ ρ + 1 := by linarith
      by_cases z : x - y = 0
      · rw [z]
        refine le_trans ?_ ((min_le_right c₂ (1 / 8)).trans h.crit.C10)
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left ((pow_le_one₀ ha.le h1).trans (one_le_pow₀ r1)) cp.le
      · refine le_trans ?_ (h.C2 _ z)
        have n0 : (0 : ℝ) < nrm (x - y) := by exact_mod_cast nrm_pos z
        have n1 : a * nrm (x - y) ≤ ρ + 1 := by
          have h3 : (nrm (x - y) : ℝ) ≤ nrm x + m := by exact_mod_cast (nrm_sub_le x y).trans (Nat.add_le_add_left ym _)
          have := mul_le_mul_of_nonneg_left h3 ha.le
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc c * a ^ 3 * (nrm (x - y) : ℝ) ^ 3 = c * (a * nrm (x - y)) ^ 3 := by ring
          _ ≤ c₂ * (ρ + 1) ^ 3 := mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (by positivity) n1 3) (by positivity) c0.le
    calc _ ≤ (2 / 5) ^ 3 * (c * a ^ 3 / (ρ + 1) ^ 3) := by norm_num
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) o 3) g (by positivity) (by have := Om_pos a y; positivity)
  have s1 : ∑ y ∈ zb m, Om a y ^ 3 * G₀ (x - y) ≤ (HI G a x).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal fin, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (pow_pos (Om_pos a y) 3).le (h.G0 _).le]
    refine (sum_le_sum fun y _ => ?_).trans (_root_.sum_le_tsum (zb m))
    rw [mul_comm, ENNReal.ofReal_mul (h.G0 _).le, ← omw_enn]
    exact mul_le_mul_left (h.griff x y) _
  have s2 : (2 * (m : ℝ) + 1) ^ 4 * (8 / 125 * (c * a ^ 3 / (ρ + 1) ^ 3)) ≤ J * (HI G a x).toReal := by
    have := card_nsmul_le_sum _ _ _ low
    rw [zb_card, nsmul_eq_mul] at this
    push_cast at this
    refine this.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s1 J0)
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have s3 := one_le_pow₀ m2 (n := 4)
  have q : 0 ≤ kap c₂ ρ * a := (mul_pos (kap_pos c0 hρ) ha).le
  calc kap c₂ ρ * a ≤ (a * (2 * m + 1)) ^ 4 * (kap c₂ ρ * a) := le_mul_of_one_le_left q s3
    _ = a ^ 2 * ((2 * (m : ℝ) + 1) ^ 4 * (8 / 125 * (c * a ^ 3 / (ρ + 1) ^ 3))) := by unfold kap; rw [← hc]; ring
    _ ≤ a ^ 2 * (J * (HI G a x).toReal) := mul_le_mul_of_nonneg_left s2 (by positivity)
    _ = _ := by ring

/-- The bound of the bad set, times `16 a⁴`. -/
noncomputable def badF (R B lam : ℝ) (L : ℕ) (a : ℝ) : ℝ := 128 * L * (2 * R + 3) ^ 3 * (a + 16 * (a * Real.log B - a * Real.log a) / lam)

lemma bad_bound {f : Z4 → ℝ} (hf : Fall f) {L N : ℕ} {lo hi θ R B : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hθ : 0 < θ) (hlo : 0 < lo) (hR : 0 ≤ R)
    (h : ∀ x, nrm x ≤ N + L → lo ≤ f x ∧ f x ≤ hi) (hN : a * N ≤ R + 1) (B0 : 0 < B) (hB : hi / lo = B / a) :
    16 * a ^ 4 * ((Bad f θ L N).card : ℝ) ≤ badF R B (Real.log (1 + θ)) L a := by
  have s := slow_card hf hθ hlo h
  have lam : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
  have lh : lo ≤ hi := (h 0 (by rw [nrm_zero]; omega)).1.trans (h 0 (by rw [nrm_zero]; omega)).2
  have l0 : 0 ≤ Real.log (hi / lo) := Real.log_nonneg ((one_le_div hlo).2 lh)
  have e : Real.log (hi / lo) = Real.log B - Real.log a := by rw [hB, Real.log_div B0.ne' ha.ne']
  have p1 : (a * (2 * N + 1)) ^ 3 ≤ (2 * R + 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have p2 : (a * (N + 1)) ^ 3 ≤ (2 * R + 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have q : 0 ≤ 16 * (a * Real.log (hi / lo)) / Real.log (1 + θ) := by positivity
  calc _ ≤ 16 * a ^ 4 * (8 * L * (2 * N + 1) ^ 3 + 16 * (8 * L * ((N : ℝ) + 1) ^ 3 * Real.log (hi / lo) / Real.log (1 + θ))) :=
        mul_le_mul_of_nonneg_left s (by positivity)
    _ = 128 * L * a * (a * (2 * N + 1)) ^ 3 + 128 * L * (16 * (a * Real.log (hi / lo)) / Real.log (1 + θ)) * (a * (N + 1)) ^ 3 := by ring
    _ ≤ 128 * L * a * (2 * R + 3) ^ 3 + 128 * L * (16 * (a * Real.log (hi / lo)) / Real.log (1 + θ)) * (2 * R + 3) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left p1 (by positivity)) (mul_le_mul_of_nonneg_left p2 (by positivity))
    _ = _ := by rw [e]; unfold badF; ring

lemma badF_lim (R B lam : ℝ) (L : ℕ) : Tendsto (badF R B lam L) (𝓝 0) (𝓝 0) := by
  have c : Continuous (badF R B lam L) := by
    unfold badF
    exact continuous_const.mul (continuous_id.add ((continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)).div_const _))
  have := c.tendsto 0
  rwa [show badF R B lam L 0 = 0 by simp [badF]] at this

/-- `S₀² (B₀/B_L)^c` is small for large `L`, whatever `S₀` is. -/
lemma gain {σ D Q ℓ r c : ℝ} (hσ : 0 ≤ σ) (hD : σ ≤ D) (hℓ : 0 < ℓ) (hr : 0 ≤ r) (r1 : r ≤ 1) (hc : 0 < c) (h : σ ^ 2 * ℓ * r ≤ Q) :
    σ ^ 2 * r ^ c ≤ (1 + D ^ 2) * (Q / ℓ) ^ min c 1 := by
  set c' := min c 1 with hc'
  have c0 : 0 < c' := lt_min hc one_pos
  have c1 : c' ≤ 1 := min_le_right _ _
  have s0 : 0 ≤ σ ^ 2 := sq_nonneg _
  have a1 : r ^ c ≤ r ^ c' := by
    rcases hr.eq_or_lt with z | z
    · rw [← z, Real.zero_rpow hc.ne', Real.zero_rpow c0.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge z r1 (min_le_left _ _)
  have a2 : σ ^ 2 = (σ ^ 2) ^ (1 - c') * (σ ^ 2) ^ c' := by
    rw [← Real.rpow_add_of_nonneg s0 (by linarith) c0.le]; simp
  have a3 : (σ ^ 2) ^ (1 - c') ≤ 1 + D ^ 2 := by
    have b : σ ^ 2 ≤ 1 + D ^ 2 := by have := pow_le_pow_left₀ hσ hD 2; linarith
    refine (Real.rpow_le_rpow s0 b (by linarith)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg D]) (by linarith : 1 - c' ≤ 1)).trans_eq (Real.rpow_one _)
  have a4 : σ ^ 2 * r ≤ Q / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  calc σ ^ 2 * r ^ c ≤ σ ^ 2 * r ^ c' := mul_le_mul_of_nonneg_left a1 s0
    _ = (σ ^ 2) ^ (1 - c') * (σ ^ 2 * r) ^ c' := by rw [Real.mul_rpow s0 hr, ← mul_assoc, ← a2]
    _ ≤ _ := mul_le_mul a3 (Real.rpow_le_rpow (mul_nonneg s0 hr) a4 c0.le) (Real.rpow_nonneg (mul_nonneg s0 hr) _) (by positivity)

/-- `S₀ ≤ S`, by Griffiths' inequality. -/
lemma S0_le_S (h : Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J G₀ G U) : SP J (flat G₀) a ≤ SP J G a := by
  have k : ∀ q : Z4 × Z4, (omw a q.1 : ℝ≥0∞) * omw a q.2 * flat G₀ q.1 q.2 ≤ (omw a q.1 : ℝ≥0∞) * omw a q.2 * G q.1 q.2 :=
    fun q => mul_le_mul_right (h.griff q.1 q.2) _
  have k2 : SI (flat G₀) a ≤ SI G a := _root_.tsum_le_tsum k
  unfold SP
  exact mul_le_mul_right k2 _

/-- The three error terms: `R` large, `L` large, `a` small. -/
noncomputable def errR (S D R : ℝ) : ℝ := 1296 * S ^ 4 * D ^ 2 * 256000 / √R
noncomputable def errL (S D Q c : ℝ) (L : ℕ) : ℝ :=
  1296 * S ^ 4 * 80000 * (D ^ 2 * (1 / Real.log L) + (1 + D ^ 2) * (Q / Real.log L) ^ min c 1)
noncomputable def errA (S D R B lam : ℝ) (L : ℕ) (a : ℝ) : ℝ :=
  1296 * S ^ 4 * D ^ 2 * badF R B lam L a + 69120000 * S ^ 3 * D * a ^ 2 + 5120000 * S ^ 2 * a ^ 4

/-- **The bound (final)**: `W ≤ C S₀² (errR + errL + errA)`. -/
theorem final_bound (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) : ∃ C c Q : ℝ, 0 < C ∧ 0 < c ∧ ∀ {Sig : ℝ≥0} {a : ℝ} {J : ℝ≥0} {G₀ : Z4 → ℝ}
    {G : Z4 → Z4 → ℝ≥0∞} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {R : ℝ} {L : ℕ} (_ : Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J G₀ G U) (_ : a ≤ 1) (_ : 1 ≤ R)
    (_ : 32 ≤ L) (_ : 2 ≤ Real.log L) (_ : L * a ≤ 1) (_ : a * (16 * C₁ * (2 * L + 1) ^ 4) ≤ 1 / Real.log L / 16 * kap c₂ (R + 2))
    (_ : ∀ x y, nrm (x - y) ≤ 2 * L → |(G x y).toReal / G₀ (x - y) - 1| ≤ 1 / Real.log L / 2),
    WP J U a ≤ ENNReal.ofReal (C * (errR Sig (2400000000 * C₁) R + errL Sig (2400000000 * C₁) Q c L
      + errA Sig (2400000000 * C₁) R ((2 * Sig * (2400000000 * C₁) + 1) / kap c₂ (R + 2)) (Real.log (1 + 1 / Real.log L / 8)) L a))
      * SP J (flat G₀) a ^ 2 := by
  obtain ⟨C, c, hC, hc, one⟩ := one_spacing (C₁ := C₁) (c₂ := c₂) (P := P) (c₀ := c₀) (c₅ := c₅) h6
  refine ⟨C, c, C₁ ^ 2 * (144 * (500000000000 * c₄) ^ 2), hC, hc, ?_⟩
  intro Sig a J G₀ G U R L h h1 hR hL lg La small flt
  set D := 2400000000 * C₁ with hD
  set Q := C₁ ^ 2 * (144 * (500000000000 * c₄) ^ 2) with hQ
  set η := 1 / Real.log L with hη
  set κ := kap c₂ (R + 2) with hκ
  set S : ℝ := ((Sig : ℝ≥0) : ℝ)
  have ha := h.pos
  have D0 : 0 < D := by positivity
  have S0 : 0 ≤ S := Sig.2
  have κ0 : 0 < κ := kap_pos c0 (by linarith)
  have l0 : 0 < Real.log L := by linarith
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) lg
  have J0 : 0 < J := pos_iff_ne_zero.2 fun e => by have := h.crit.C10; rw [e] at this; norm_num at this
  have J0' : (0 : ℝ) < J := J0
  have sD := S0_le (J := J) ha h1 h.G0 C0.le h.C1 h.C1'
  have st : SP J (flat G₀) a ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sD
  set σ := (SP J (flat G₀) a).toReal with hσ
  have σ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have σD : σ ≤ D := ENNReal.toReal_le_of_le_ofReal D0.le sD
  have aJ : 0 < a ^ 2 * (J : ℝ) := by positivity
  have fin : ∀ x, HI G a x ≠ ∞ := fun x e => by
    have r := h.R x
    rw [e, ENNReal.mul_top (ENNReal.ofReal_pos.2 aJ).ne', top_le_iff] at r
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top st) ENNReal.ofReal_ne_top r
  have Rr : ∀ x, a ^ 2 * J * (HI G a x).toReal ≤ S * σ * Om a x := fun x => by
    have r := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top st) ENNReal.ofReal_ne_top) (h.R x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal aJ.le, ENNReal.toReal_ofReal (Om_pos a x).le] at r
  have low : ∀ x, 0 < (HI G a x).toReal := fun x => by
    have r := resp_low h h1 c0 (fin x) (ρ := a * nrm x) (by positivity) le_rfl
    have k := mul_pos (kap_pos c0 (ρ := a * nrm x) (by positivity)) ha
    exact pos_of_mul_pos_right (k.trans_le r) aJ.le
  set N := ⌈R / a⌉₊ with hN
  have N1 : R ≤ a * N := by
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (R / a)) ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have N2 : a * N ≤ R + 1 := by
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ R / a)).le ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this
    linarith
  have lo : ∀ x, nrm x ≤ N + L → κ * a ≤ a ^ 2 * J * (HI G a x).toReal := fun x hx => by
    refine resp_low h h1 c0 (fin x) (by linarith) ?_
    have h3 : (nrm x : ℝ) ≤ N + L := by exact_mod_cast hx
    have := mul_le_mul_of_nonneg_left h3 ha.le
    linarith
  set f : Z4 → ℝ := fun x => (HI G a x).toReal with hf
  have fall : Fall f := fun x y hxy => ENNReal.toReal_mono (fin x) (h.mono x y hxy)
  set T' := 2 * S * D + 1 with hT'
  have T0 : 0 < T' := by positivity
  have bad := bad_bound (f := f) (L := L) (N := N) (lo := κ * a / (a ^ 2 * J)) (hi := T' / (a ^ 2 * J)) (θ := η / 8) (R := R) (B := T' / κ) fall ha h1 (by positivity) (by positivity) (by linarith)
    (fun x hx => ⟨by rw [div_le_iff₀ aJ, mul_comm (f x)]; exact lo x hx, by
      rw [le_div_iff₀ aJ, mul_comm]
      refine (Rr x).trans ?_
      have o := Om_two a x
      have o' := Om_pos a x
      have b1 : S * σ ≤ S * D := mul_le_mul_of_nonneg_left σD S0
      have b2 : S * σ * Om a x ≤ S * D * 2 := mul_le_mul b1 o o'.le (by positivity)
      rw [hT']; linarith⟩) N2 (by positivity) (by field_simp)
  have hB := one (T := S * σ) (lo := κ * a) (R := R) (N := N) h.approx h.crit C0.le c0 h.G0 h.C1 h.C1' h.C2 ha h1 hL η0 η1 le_rfl flt fin low (by positivity) Rr lo
    (by
      calc a ^ 2 * (16 * C₁ * (2 * (L : ℝ) + 1) ^ 4) = a * (a * (16 * C₁ * (2 * L + 1) ^ 4)) := by ring
        _ ≤ a * (η / 16 * κ) := mul_le_mul_of_nonneg_left small ha.le
        _ = _ := by ring) hR (by rw [mul_add]; linarith)
  refine hB.trans ?_
  have es : SP J (flat G₀) a = ENNReal.ofReal σ := (ENNReal.ofReal_toReal st).symm
  rw [es, ← ENNReal.ofReal_pow σ0]
  have b0 : 1 / 64 ≤ (J : ℝ) ^ 2 * bub G₀ 0 := by
    have z : bub G₀ 0 = G₀ 0 ^ 2 := by
      have : zb 0 = {0} := by ext v; rw [mem_zb, mem_singleton]; exact ⟨fun k => by by_contra n; have := nrm_pos n; omega, fun k => by rw [k, nrm_zero]⟩
      rw [bub, this, sum_singleton]
    rw [z, ← mul_pow]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) h.crit.C10 2)
  have b1 : (J : ℝ) ^ 2 * bub G₀ 0 ≤ C₁ ^ 2 := by
    have z : bub G₀ 0 = G₀ 0 ^ 2 := by
      have : zb 0 = {0} := by ext v; rw [mem_zb, mem_singleton]; exact ⟨fun k => by by_contra n; have := nrm_pos n; omega, fun k => by rw [k, nrm_zero]⟩
      rw [bub, this, sum_singleton]
    rw [z, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg J0'.le (h.G0 0).le) h.C1' 2
  have bm := bub_mono (G₀ := G₀) (Nat.zero_le L)
  have J2 : (0 : ℝ) < (J : ℝ) ^ 2 := by positivity
  have p0 : 0 < bub G₀ 0 := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) b0) J2.le
  have pL : 0 < bub G₀ L := p0.trans_le bm
  set r := bub G₀ 0 / bub G₀ L with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 := (div_le_one pL).2 bm
  have g := gain (σ := σ) (D := D) (Q := Q) (ℓ := Real.log L) (r := r) (c := c) σ0 σD l0 r0 r1 hc (by
    have k := S0_bub (J := J) ha h1 h.G0 h4 h.C3 h.C4 (by omega : 1 ≤ L) La
    calc σ ^ 2 * Real.log L * r ≤ 144 * (500000000000 * c₄) ^ 2 * (J ^ 2 * bub G₀ L) * r := mul_le_mul_of_nonneg_right k r0
      _ = 144 * (500000000000 * c₄) ^ 2 * (J ^ 2 * bub G₀ 0) := by rw [hr]; field_simp
      _ ≤ 144 * (500000000000 * c₄) ^ 2 * C₁ ^ 2 := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = Q := by rw [hQ]; ring)
  have q1 : 0 ≤ errR S D R + errL S D Q c L + errA S D R (T' / κ) (Real.log (1 + η / 8)) L a := by
    have x1 : 0 ≤ errR S D R := by unfold errR; positivity
    have x2 : 0 ≤ errL S D Q c L := by unfold errL; positivity
    have x3 : 0 ≤ badF R (T' / κ) (Real.log (1 + η / 8)) L a := le_trans (by positivity) bad
    have x4 : 0 ≤ errA S D R (T' / κ) (Real.log (1 + η / 8)) L a := by unfold errA; positivity
    linarith
  rw [← ENNReal.ofReal_mul (mul_nonneg hC.le q1)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc C (errR S D R + _ + _)]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  -- the real inequality
  set X := 256000 / √R with hX
  have X0 : 0 ≤ X := by positivity
  set Y := 16 * a ^ 4 * ((Bad f (η / 8) L N).card : ℝ) with hY
  have Y0 : 0 ≤ Y := by positivity
  set F := badF R (T' / κ) (Real.log (1 + η / 8)) L a with hF
  set m := (1 + D ^ 2) * (Q / Real.log L) ^ min c 1 with hm
  have s2 : σ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ σ0 σD 2
  have t1 : σ ^ 2 * (X + Y + η * 80000) ≤ D ^ 2 * (X + F + η * 80000) :=
    mul_le_mul s2 (by linarith) (by positivity) (by positivity)
  have t2 : σ ^ 3 ≤ D * σ ^ 2 := by
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right σD (sq_nonneg _)
  have w1 : 81 * (2 * (S * σ)) ^ 4 * (X + Y + (r ^ c + η) * 80000) ≤ 1296 * S ^ 4 * σ ^ 2 * (D ^ 2 * (X + F + η * 80000) + 80000 * m) := by
    calc _ = 1296 * S ^ 4 * σ ^ 2 * (σ ^ 2 * (X + Y + η * 80000) + 80000 * (σ ^ 2 * r ^ c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w2 : 8640000 * a ^ 2 * (2 * (S * σ)) ^ 3 ≤ 69120000 * S ^ 3 * a ^ 2 * (D * σ ^ 2) := by
    calc _ = 69120000 * S ^ 3 * a ^ 2 * σ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t2 (by positivity)
  calc _ ≤ 1296 * S ^ 4 * σ ^ 2 * (D ^ 2 * (X + F + η * 80000) + 80000 * m) + 69120000 * S ^ 3 * a ^ 2 * (D * σ ^ 2)
          + 1280000 * a ^ 4 * (2 * (S * σ)) ^ 2 := add_le_add (add_le_add w1 w2) le_rfl
    _ = _ := by unfold errR errL errA; rw [← hF, ← hm, ← hη, hX]; ring

/-- **`W/S² → 0`** along every sequence that satisfies the assumptions with the same constants. -/
theorem w_small (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {Sig : ℝ≥0} {a : ℕ → ℝ} {J : ℕ → ℝ≥0} {G₀ : ℕ → Z4 → ℝ}
    {G : ℕ → Z4 → Z4 → ℝ≥0∞} {U : ℕ → Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (a n) (J n) (G₀ n) (G n) (U n))
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ → |(G n x y).toReal / G₀ n (x - y) - 1| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, WP (J n) (U n) (a n) ≤ ENNReal.ofReal ε * SP (J n) (G n) (a n) ^ 2 := by
  obtain ⟨C, c, Q, hC, hc, fb⟩ := final_bound (C₁ := C₁) (c₂ := c₂) (c₄ := c₄) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) C0 c0 h4 h6
  set D := 2400000000 * C₁ with hD
  set δ := ε / (3 * C) with hδ
  have δ0 : 0 < δ := by positivity
  -- R
  have lR : Tendsto (errR Sig D) atTop (𝓝 0) := Tendsto.const_div_atTop Real.tendsto_sqrt_atTop _
  obtain ⟨R, R1, R2⟩ := ((lR.eventually_lt_const δ0).and (eventually_ge_atTop 1)).exists
  -- L
  have lgL : Tendsto (fun L : ℕ => Real.log L) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lL : Tendsto (errL Sig D Q c) atTop (𝓝 0) := by
    have m0 : 0 < min c 1 := lt_min hc one_pos
    have k1 : Tendsto (fun L : ℕ => 1 / Real.log L) atTop (𝓝 0) := Tendsto.const_div_atTop lgL _
    have k2 : Tendsto (fun L : ℕ => (Q / Real.log L) ^ min c 1) atTop (𝓝 0) := by
      have := (Tendsto.const_div_atTop lgL Q).rpow_const (p := min c 1) (Or.inr m0.le)
      rwa [Real.zero_rpow m0.ne'] at this
    have := ((k1.const_mul (D ^ 2)).add (k2.const_mul (1 + D ^ 2))).const_mul (1296 * (Sig : ℝ) ^ 4 * 80000)
    rw [mul_zero, mul_zero, add_zero, mul_zero] at this
    exact this
  obtain ⟨L, L1, L2, L3⟩ := ((lL.eventually_lt_const δ0).and ((eventually_ge_atTop 32).and (lgL.eventually_ge_atTop 2))).exists
  have η0 : 0 < 1 / Real.log L := by positivity
  -- a
  have lA : ∀ B lam, Tendsto (fun n => errA Sig D R B lam L (a n)) atTop (𝓝 0) := fun B lam => by
    have := (((badF_lim R B lam L).comp ha).const_mul (1296 * (Sig : ℝ) ^ 4 * D ^ 2)).add ((ha.pow 2).const_mul (69120000 * (Sig : ℝ) ^ 3 * D)) |>.add
      ((ha.pow 4).const_mul (5120000 * (Sig : ℝ) ^ 2))
    simpa [errA] using this
  have e1 : ∀ᶠ n in atTop, a n < 1 := ha.eventually_lt_const one_pos
  have e2 : ∀ᶠ n in atTop, L * a n < 1 := by
    have := ha.const_mul (L : ℝ); rw [mul_zero] at this
    exact this.eventually_lt_const one_pos
  have e3 : ∀ᶠ n in atTop, a n * (16 * C₁ * (2 * L + 1) ^ 4) < 1 / Real.log L / 16 * kap c₂ (R + 2) := by
    have := ha.mul_const (16 * C₁ * (2 * (L : ℝ) + 1) ^ 4); rw [zero_mul] at this
    exact this.eventually_lt_const (mul_pos (by positivity) (kap_pos c0 (by linarith)))
  filter_upwards [e1, e2, e3, flt (2 * L) (1 / Real.log L / 2) (by positivity),
    (lA ((2 * Sig * D + 1) / kap c₂ (R + 2)) (Real.log (1 + 1 / Real.log L / 8))).eventually_lt_const δ0] with n f1 f2 f3 f4 f5
  refine (fb (h n) f1.le R2 L2 L3 f2.le f3.le f4).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (pow_le_pow_left (S0_le_S (h n)) 2))
  calc _ ≤ C * (δ + δ + δ) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = ε := by rw [hδ]; field_simp; ring

/-- The same as a limit. -/
theorem w_tendsto (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {Sig : ℝ≥0} {a : ℕ → ℝ} {J : ℕ → ℝ≥0} {G₀ : ℕ → Z4 → ℝ}
    {G : ℕ → Z4 → Z4 → ℝ≥0∞} {U : ℕ → Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (a n) (J n) (G₀ n) (G n) (U n))
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ → |(G n x y).toReal / G₀ n (x - y) - 1| ≤ δ) :
    Tendsto (fun n => WP (J n) (U n) (a n) / SP (J n) (G n) (a n) ^ 2) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases t : ε = ∞
  · exact Eventually.of_forall fun n => by rw [t]; exact le_top
  · filter_upwards [w_small C0 c0 h4 h6 ha h flt (ENNReal.toReal_pos hε.ne' t)] with n hn
    rw [ENNReal.ofReal_toReal t] at hn
    exact ENNReal.div_le_of_le_mul hn

end DSTriviality.Current
