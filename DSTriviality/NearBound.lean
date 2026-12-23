import DSTriviality.NearExt
import DSTriviality.FlatResp

/-!
# `W/S²` is small near the critical coupling

`near_w`: for every `ε > 0` there are `m₀` and `a₀` with `W ≤ ε S²` for all spacings `a ≤ a₀` and all couplings for which (C2) holds up to the distance `m₀`.
The scale of observation `1/a` may be smaller or larger than the correlation length.
`far_w`: at every coupling `W ≤ C S⁴ + …`, the tree bound without improvement.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Om Om_pos)

lemma approx_up {J J' : ℝ≥0} (h : J ≤ J') {G : Z4 → Z4 → ℝ≥0∞} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} (A : Approx J G U) : Approx J' G U := by
  obtain ⟨V, g, u, h1, h2, h3⟩ := A
  refine ⟨V, g, u, h1, fun m => ?_, h3⟩
  obtain ⟨b, K, Q, k1, k2, k3⟩ := h2 m
  exact ⟨b, K, Q, k1, fun k x y i j hxy => ⟨fun n => ((k2 k x y i j hxy).1 n).trans (by gcongr), (k2 k x y i j hxy).2⟩, k3⟩

/-- What is known at one coupling, for the bound on `W`. -/
structure NInp (C₁ c₄ : ℝ) (J : ℝ≥0) (G₀ : Z4 → ℝ) (U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞) : Prop where
  J0 : 0 < J
  pos : ∀ v, 0 < G₀ v
  C3 : Mono4 G₀
  C4 : Slide G₀ c₄
  up : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2
  up0 : J * G₀ 0 ≤ C₁
  approx : Approx J (flat G₀) U
  fall : ∀ (a : ℝ) (x y : Z4), (∀ i, |x i| ≤ |y i|) → HI (flat G₀) a y ≤ HI (flat G₀) a x

/-- The constant in (R). -/
noncomputable def cS (c₄ : ℝ) : ℝ≥0 := (500000000000000 * c₄).toNNReal

variable {C₁ c₂ c₄ : ℝ} {J : ℝ≥0} {G₀ : Z4 → ℝ} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {a : ℝ}

/-- The response in terms of `S₀`. -/
lemma NInp.resp (h : NInp C₁ c₄ J G₀ U) (C0 : 0 < C₁) (h4 : 0 < c₄) (ha : 0 < a) (h1 : a ≤ 1) :
    (SP J (flat G₀) a).toReal ≤ 2400000000 * C₁ ∧ SP J (flat G₀) a ≠ ∞ ∧ (∀ x, HI (flat G₀) a x ≠ ∞) ∧ (∀ x, 0 < (HI (flat G₀) a x).toReal) ∧
      ∀ x, a ^ 2 * J * (HI (flat G₀) a x).toReal ≤ cS c₄ * (SP J (flat G₀) a).toReal * Om a x := by
  have J0' : (0 : ℝ) < J := h.J0
  have sD := S0_le (J := J) ha h1 h.pos C0.le h.up h.up0
  have st : SP J (flat G₀) a ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sD
  have aJ : 0 < a ^ 2 * (J : ℝ) := by positivity
  have R := fun x => resp_flat (J := J) ha h1 h.pos h4.le h.C3 h.C4 x
  have fin : ∀ x, HI (flat G₀) a x ≠ ∞ := fun x e => by
    have r := R x
    rw [e, ENNReal.mul_top (ENNReal.ofReal_pos.2 aJ).ne', top_le_iff] at r
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top st) ENNReal.ofReal_ne_top r
  refine ⟨ENNReal.toReal_le_of_le_ofReal (by positivity) sD, st, fin, fun x => ENNReal.toReal_pos (fun e => ?_) (fin x), fun x => ?_⟩
  · have := ENNReal.tsum_eq_zero.1 e x
    rcases mul_eq_zero.1 this with k | k
    · exact absurd k (ENNReal.ofReal_pos.2 (h.pos _)).ne'
    · have o := pow_pos (Om_pos a x) 3
      rw [omw_enn] at k
      exact absurd k (ENNReal.ofReal_pos.2 o).ne'
  · have r := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top st) ENNReal.ofReal_ne_top) (R x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal aJ.le, ENNReal.toReal_ofReal (Om_pos a x).le] at r

/-- The constant in the lower bound of the response. -/
noncomputable def kp (c₂ ρ : ℝ) : ℝ := 16 * c₂ * (2 / (1 + 4 * (ρ + 1) ^ 2)) ^ 3

lemma kp_pos (h : 0 < c₂) (ρ : ℝ) : 0 < kp c₂ ρ := by unfold kp; positivity

/-- **The response is at least `c a² m`**, if (C2) holds up to the distance `m`. -/
lemma low_resp (h : NInp C₁ c₄ J G₀ U) (mo : Mon G₀) (c0 : 0 < c₂) (ha : 0 < a) {m : ℕ} (m1 : 1 ≤ m) (am : a * m ≤ 1)
    (lo : ∀ v, v ≠ 0 → nrm v ≤ m → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v) {x : Z4} (fin : HI (flat G₀) a x ≠ ∞) {ρ : ℝ} (hx : a * nrm x ≤ ρ) :
    kp c₂ ρ * m ≤ J * (HI (flat G₀) a x).toReal := by
  classical
  have J0 : (0 : ℝ) ≤ J := J.2
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  set ω := 2 / (1 + 4 * (ρ + 1) ^ 2) with hω
  have ω0 : 0 < ω := by positivity
  have pt : ∀ w ∈ zb m, ω ^ 3 * (c₂ / (m : ℝ) ^ 3) ≤ J * (G₀ (-w) * Om a (x + w) ^ 3) := fun w hw => by
    have wm := mem_zb.1 hw
    have o : ω ≤ Om a (x + w) := by
      refine Om_ge a _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num))
      have t : nrm (x + w) ≤ nrm x + nrm w := nrm_le.2 fun i => by
        have := le_nrm x i; have := le_nrm w i; rw [Pi.add_apply]; omega
      have t' : (nrm (x + w) : ℝ) ≤ nrm x + m := by exact_mod_cast t.trans (Nat.add_le_add_left wm _)
      have := mul_le_mul_of_nonneg_left t' ha.le
      linarith
    have g : ∀ v : Z4, v ≠ 0 → nrm v ≤ m → c₂ / (m : ℝ) ^ 3 ≤ J * G₀ v := fun v k1 k2 => by
      refine le_trans ?_ (lo v k1 k2)
      have n1 : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos k1
      exact div_le_div_of_nonneg_left c0.le (by positivity) (pow_le_pow_left₀ n1.le (by exact_mod_cast k2) 3)
    have g' : c₂ / (m : ℝ) ^ 3 ≤ J * G₀ (-w) := by
      by_cases z : -w = 0
      · rw [z]
        refine (g (fun _ => 1) (fun h => by have := congrFun h 0; simp at this) (nrm_le.2 fun i => by simp; omega)).trans ?_
        exact mul_le_mul_of_nonneg_left (mo.mono _ _ fun i => by simp) J0
      · exact g _ z (nrm_le.2 fun i => by have := nrm_le.1 wm i; rw [Pi.neg_apply]; omega)
    calc _ ≤ Om a (x + w) ^ 3 * (J * G₀ (-w)) := mul_le_mul (pow_le_pow_left₀ ω0.le o 3) g' (by positivity) (pow_pos (Om_pos _ _) 3).le
      _ = _ := by ring
  have s1 : ∑ w ∈ zb m, G₀ (-w) * Om a (x + w) ^ 3 ≤ (HI (flat G₀) a x).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal fin, ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (h.pos _).le (pow_pos (Om_pos _ _) 3).le]
    have e : ∑ w ∈ zb m, ENNReal.ofReal (G₀ (-w) * Om a (x + w) ^ 3) = ∑ y ∈ (zb m).image fun w => x + w, flat G₀ x y * omw a y := by
      rw [sum_image fun u _ v _ k => add_left_cancel k]
      refine sum_congr rfl fun w _ => ?_
      rw [ENNReal.ofReal_mul (h.pos _).le, omw_enn, flat, sub_add_cancel_left]
    rw [e]
    exact _root_.sum_le_tsum _
  have s2 := card_nsmul_le_sum _ _ _ pt
  rw [← mul_sum, zb_card, nsmul_eq_mul] at s2
  push_cast at s2
  refine le_trans ?_ (s2.trans (mul_le_mul_of_nonneg_left s1 J0))
  calc kp c₂ ρ * m = (2 * (m : ℝ)) ^ 4 * (ω ^ 3 * (c₂ / (m : ℝ) ^ 3)) := by unfold kp; rw [← hω]; field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity)

/-- The bound of the bad set if the response varies between `lo` and `B lo/a²`. -/
lemma bad_bound2 {f : Z4 → ℝ} (hf : Fall f) {L N : ℕ} {lo hi θ R B : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hθ : 0 < θ) (hlo : 0 < lo) (hR : 0 ≤ R)
    (h : ∀ x, nrm x ≤ N + L → lo ≤ f x ∧ f x ≤ hi) (hN : a * N ≤ R + 1) (B0 : 0 < B) (hB : hi / lo = B / a ^ 2) :
    16 * a ^ 4 * ((Bad f θ L N).card : ℝ) ≤ 2 * badF R √B (Real.log (1 + θ)) L a := by
  have s := slow_card hf hθ hlo h
  have lam : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
  have lh : lo ≤ hi := (h 0 (by rw [nrm_zero]; omega)).1.trans (h 0 (by rw [nrm_zero]; omega)).2
  have l0 : 0 ≤ Real.log (hi / lo) := Real.log_nonneg ((one_le_div hlo).2 lh)
  have e : Real.log (hi / lo) = 2 * (Real.log √B - Real.log a) := by
    rw [hB, Real.log_div B0.ne' (by positivity), Real.log_pow, Real.log_sqrt B0.le]; push_cast; ring
  have p1 : (a * (2 * N + 1)) ^ 3 ≤ (2 * R + 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have p2 : (a * (N + 1)) ^ 3 ≤ (2 * R + 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have q : 0 ≤ 16 * (a * Real.log (hi / lo)) / Real.log (1 + θ) := by positivity
  have z : 0 ≤ 128 * L * a * (2 * R + 3) ^ 3 := by positivity
  calc _ ≤ 16 * a ^ 4 * (8 * L * (2 * N + 1) ^ 3 + 16 * (8 * L * ((N : ℝ) + 1) ^ 3 * Real.log (hi / lo) / Real.log (1 + θ))) :=
        mul_le_mul_of_nonneg_left s (by positivity)
    _ = 128 * L * a * (a * (2 * N + 1)) ^ 3 + 128 * L * (16 * (a * Real.log (hi / lo)) / Real.log (1 + θ)) * (a * (N + 1)) ^ 3 := by ring
    _ ≤ 128 * L * a * (2 * R + 3) ^ 3 + 128 * L * (16 * (a * Real.log (hi / lo)) / Real.log (1 + θ)) * (2 * R + 3) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left p1 (by positivity)) (mul_le_mul_of_nonneg_left p2 (by positivity))
    _ ≤ 2 * (128 * L * a * (2 * R + 3) ^ 3) + 128 * L * (16 * (a * Real.log (hi / lo)) / Real.log (1 + θ)) * (2 * R + 3) ^ 3 := by linarith
    _ = _ := by rw [e]; unfold badF; ring

/-- The error terms. -/
noncomputable def errN (S D R B lam : ℝ) (L : ℕ) (a : ℝ) : ℝ :=
  1296 * S ^ 4 * D ^ 2 * (2 * badF R B lam L a) + 69120000 * S ^ 3 * D * a ^ 2 + 5120000 * S ^ 2 * a ^ 4

set_option maxHeartbeats 1000000 in
/-- **The bound near the critical coupling.** -/
theorem near_bound (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 1 ≤ c₄) : ∃ C c Q : ℝ, 0 < C ∧ 0 < c ∧ ∀ {J : ℝ≥0} {G₀ : Z4 → ℝ}
    {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {a R : ℝ} {L m : ℕ} (_ : NInp C₁ c₄ J G₀ U) (_ : Upto G₀ J C₁ c₂ c₄ m) (_ : 1 / 16 ≤ J * G₀ 0) (_ : 0 < a) (_ : a ≤ 1) (_ : 1 ≤ R)
    (_ : 32 ≤ L) (_ : 2 ≤ Real.log L) (_ : L * a ≤ 1) (_ : a * m ≤ 1) (_ : 2 * L ≤ m) (_ : 2 * (L : ℝ) / m ≤ 1 / Real.log L / 2)
    (_ : 16 * (2 * (C₁ + c₂)) * (2 * L + 1) ^ 4 ≤ 1 / Real.log L / 16 * (kp c₂ (R + 2) * m)),
    WP J U a ≤ ENNReal.ofReal (C * (errR (2 * cS c₄) (2400000000 * C₁) R + errL (2 * cS c₄) (2400000000 * C₁) Q c L
      + errN (2 * cS c₄) (2400000000 * C₁) R √((4 * cS c₄ * (2400000000 * C₁) + 1) / (kp c₂ (R + 2) * m)) (Real.log (1 + 1 / Real.log L / 8)) L a))
      * SP J (flat G₀) a ^ 2 := by
  have C0' : 0 < 2 * (C₁ + c₂) := by positivity
  have c0' : 0 < c₂ / 125 := by positivity
  obtain ⟨P, c₀, c₅, c₆, h6, crit⟩ := crit_unif (c₄ := c₄ + 1700) (by linarith) C0' c0'
  obtain ⟨C, c, hC, hc, one⟩ := one_spacing (C₁ := 2 * (C₁ + c₂)) (c₂ := c₂ / 125) (P := P) (c₀ := c₀) (c₅ := c₅) h6
  have c40 : 0 < c₄ := by linarith
  refine ⟨C, c, (C₁ + c₂) ^ 2 * (144 * (500000000000 * c₄) ^ 2), hC, hc, ?_⟩
  intro J G₀ U a R L m h u lo0 ha h1 hR hL lg La am Lm small1 small
  set D := 2400000000 * C₁ with hD
  set Q := (C₁ + c₂) ^ 2 * (144 * (500000000000 * c₄) ^ 2) with hQ
  set η := 1 / Real.log L with hη
  set κ := kp c₂ (R + 2) with hκ
  set S : ℝ := 2 * ((cS c₄ : ℝ≥0) : ℝ) with hS
  set G₁ := Ex G₀ J c₂ m with hG₁
  have D0 : 0 < D := by positivity
  have S0 : 0 ≤ S := mul_nonneg (by norm_num) (cS c₄).2
  have κ0 : 0 < κ := kp_pos c0 _
  have m1 : 1 ≤ m := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  have l0 : 0 < Real.log L := by linarith
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) lg
  have J0' : (0 : ℝ) < J := h.J0
  obtain ⟨σD, st, fin, low, Rr⟩ := h.resp C0 c40 ha h1
  set σ := (SP J (flat G₀) a).toReal with hσ
  have σ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have J2c : ((2 * J : ℝ≥0) : ℝ) = 2 * J := by push_cast; rfl
  have aJ : 0 < a ^ 2 * ((2 * J : ℝ≥0) : ℝ) := by rw [J2c]; positivity
  have Rr' : ∀ x, a ^ 2 * ((2 * J : ℝ≥0) : ℝ) * (HI (flat G₀) a x).toReal ≤ S * σ * Om a x := fun x => by
    rw [J2c, hS]
    calc _ = 2 * (a ^ 2 * J * (HI (flat G₀) a x).toReal) := by ring
      _ ≤ 2 * (cS c₄ * σ * Om a x) := mul_le_mul_of_nonneg_left (Rr x) (by norm_num)
      _ = _ := by ring
  set N := ⌈R / a⌉₊ with hN
  have N1 : R ≤ a * N := by
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (R / a)) ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have N2 : a * N ≤ R + 1 := by
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ R / a)).le ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this
    linarith
  have lo : ∀ x, nrm x ≤ N + L → a ^ 2 * (κ * m) ≤ a ^ 2 * ((2 * J : ℝ≥0) : ℝ) * (HI (flat G₀) a x).toReal := fun x hx => by
    have k := low_resp h u.mon c0 ha m1 am u.lo (fin x) (ρ := R + 2) (by
      have h3 : (nrm x : ℝ) ≤ N + L := by exact_mod_cast hx
      have := mul_le_mul_of_nonneg_left h3 ha.le
      linarith)
    rw [mul_assoc, J2c]
    refine mul_le_mul_of_nonneg_left (k.trans ?_) (by positivity)
    have := low x
    exact mul_le_mul_of_nonneg_right (by linarith) this.le
  set f : Z4 → ℝ := fun x => (HI (flat G₀) a x).toReal with hf
  have fall : Fall f := fun x y hxy => ENNReal.toReal_mono (fin x) (h.fall a x y hxy)
  set T' := 4 * (cS c₄ : ℝ) * D + 1 with hT'
  have T0 : 0 < T' := by have : (0 : ℝ) ≤ cS c₄ := (cS c₄).2; positivity
  have bad := bad_bound2 (a := a) (f := f) (L := L) (N := N) (lo := a ^ 2 * (κ * m) / (a ^ 2 * ((2 * J : ℝ≥0) : ℝ))) (hi := T' / (a ^ 2 * ((2 * J : ℝ≥0) : ℝ))) (θ := η / 8)
    (R := R) (B := T' / (κ * m)) fall ha h1 (by positivity) (by positivity) (by linarith)
    (fun x hx => ⟨by rw [div_le_iff₀ aJ, mul_comm (f x)]; exact lo x hx, by
      rw [le_div_iff₀ aJ, mul_comm]
      refine (Rr' x).trans ?_
      have o := Om_two a x
      have o' := Om_pos a x
      have b1 : S * σ ≤ S * D := mul_le_mul_of_nonneg_left σD S0
      have b2 : S * σ * Om a x ≤ S * D * 2 := mul_le_mul b1 o o'.le (by positivity)
      rw [hT']; rw [hS] at b2 ⊢; linarith⟩) N2 (by positivity) (by field_simp)
  -- the extension
  have em := ex_mon u c0
  have e4 := ex_mono4 u c0
  have es := ex_slide u c0 c40.le
  have eb := ex_bds u c0
  have eb' : Bds G₁ ((2 * J : ℝ≥0) : ℝ) (2 * (C₁ + c₂)) (c₂ / 125) := by
    refine ⟨by rw [J2c]; positivity, c0', fun v hv => ?_, ?_, fun v hv => ?_⟩
    · have := eb.up v hv
      rw [J2c, mul_assoc, mul_div_assoc]
      linarith
    · have := eb.up0
      rw [J2c, mul_assoc]
      linarith
    · have := eb.lo v hv
      have := mul_nonneg J0'.le (em.nonneg v)
      rw [J2c, mul_assoc]
      linarith
  have epos : ∀ v, 0 < G₁ v := fun v => (h.pos v).trans_le (ex_ge u c0 v)
  have ten : 1 / 8 ≤ ((2 * J : ℝ≥0) : ℝ) * G₁ 0 := by
    have a1 := lo0
    have a2 := mul_le_mul_of_nonneg_left (ex_ge u c0 0) J0'.le
    rw [J2c, mul_assoc]; linarith
  have cr := crit em e4 es eb' ten
  have hB := one (J := 2 * J) (G₀ := G₁) (T := S * σ) (lo := a ^ 2 * (κ * m)) (R := R) (N := N) (approx_up (le_mul_of_one_le_left zero_le one_le_two) h.approx) cr C0'.le c0' epos eb'.up eb'.up0 eb'.lo ha h1 hL η0 η1 le_rfl
    (fun x y k => by
      unfold flat
      rw [ENNReal.toReal_ofReal (h.pos _).le]
      exact (ex_close u c0 (by omega) Lm _ k).trans small1) fin low (by positivity) Rr' lo
    (by
      calc a ^ 2 * (16 * (2 * (C₁ + c₂)) * (2 * (L : ℝ) + 1) ^ 4) ≤ a ^ 2 * (η / 16 * (κ * m)) := mul_le_mul_of_nonneg_left small (by positivity)
        _ = _ := by ring) hR (by rw [mul_add]; linarith)
  have hW : WP J U a ≤ ENNReal.ofReal (a ^ 12 * ((2 * J : ℝ≥0) : ℝ) ^ 2) * WI U a := by
    unfold WP
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [J2c]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ J0'.le (by linarith) 2) (by positivity)
  refine (hW.trans hB).trans ?_
  have ee : SP J (flat G₀) a = ENNReal.ofReal σ := (ENNReal.ofReal_toReal st).symm
  rw [ee, ← ENNReal.ofReal_pow σ0]
  have z : bub G₁ 0 = G₁ 0 ^ 2 := by
    have : zb 0 = {0} := by ext v; rw [mem_zb, mem_singleton]; exact ⟨fun k => by by_contra n; have := nrm_pos n; omega, fun k => by rw [k, nrm_zero]⟩
    rw [bub, this, sum_singleton]
  have b1 : (J : ℝ) ^ 2 * bub G₁ 0 ≤ (C₁ + c₂) ^ 2 := by
    rw [z, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg J0'.le (epos 0).le) eb.up0 2
  have bm := bub_mono (G₀ := G₁) (Nat.zero_le L)
  have J2 : (0 : ℝ) < (J : ℝ) ^ 2 := by positivity
  have p0 : 0 < bub G₁ 0 := by rw [z]; exact pow_pos (epos 0) 2
  have pL : 0 < bub G₁ L := p0.trans_le bm
  have b01 : bub G₀ L ≤ bub G₁ L := sum_le_sum fun v _ => pow_le_pow_left₀ (h.pos v).le (ex_ge u c0 v) 2
  set r := bub G₁ 0 / bub G₁ L with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 := (div_le_one pL).2 bm
  have g := gain (σ := σ) (D := D) (Q := Q) (ℓ := Real.log L) (r := r) (c := c) σ0 σD l0 r0 r1 hc (by
    have k := S0_bub (J := J) ha h1 h.pos c40 h.C3 h.C4 (by omega : 1 ≤ L) La
    calc σ ^ 2 * Real.log L * r ≤ 144 * (500000000000 * c₄) ^ 2 * (J ^ 2 * bub G₀ L) * r := mul_le_mul_of_nonneg_right k r0
      _ ≤ 144 * (500000000000 * c₄) ^ 2 * (J ^ 2 * bub G₁ L) * r := by gcongr
      _ = 144 * (500000000000 * c₄) ^ 2 * (J ^ 2 * bub G₁ 0) := by rw [hr]; field_simp
      _ ≤ 144 * (500000000000 * c₄) ^ 2 * (C₁ + c₂) ^ 2 := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = Q := by rw [hQ]; ring)
  have Q0 : 0 ≤ Q := by positivity
  have q1 : 0 ≤ errR S D R + errL S D Q c L + errN S D R √(T' / (κ * m)) (Real.log (1 + η / 8)) L a := by
    have x1 : 0 ≤ errR S D R := by unfold errR; positivity
    have x2 : 0 ≤ errL S D Q c L := by unfold errL; positivity
    have x3 : 0 ≤ 2 * badF R √(T' / (κ * m)) (Real.log (1 + η / 8)) L a := le_trans (by positivity) bad
    have x4 : 0 ≤ errN S D R √(T' / (κ * m)) (Real.log (1 + η / 8)) L a := by unfold errN; positivity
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
  set F := 2 * badF R √(T' / (κ * m)) (Real.log (1 + η / 8)) L a with hF
  set b := (1 + D ^ 2) * (Q / Real.log L) ^ min c 1 with hm
  have s2 : σ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ σ0 σD 2
  have t1 : σ ^ 2 * (X + Y + η * 80000) ≤ D ^ 2 * (X + F + η * 80000) :=
    mul_le_mul s2 (by linarith) (by positivity) (by positivity)
  have t2 : σ ^ 3 ≤ D * σ ^ 2 := by
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right σD (sq_nonneg _)
  have w1 : 81 * (2 * (S * σ)) ^ 4 * (X + Y + (r ^ c + η) * 80000) ≤ 1296 * S ^ 4 * σ ^ 2 * (D ^ 2 * (X + F + η * 80000) + 80000 * b) := by
    calc _ = 1296 * S ^ 4 * σ ^ 2 * (σ ^ 2 * (X + Y + η * 80000) + 80000 * (σ ^ 2 * r ^ c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w2 : 8640000 * a ^ 2 * (2 * (S * σ)) ^ 3 ≤ 69120000 * S ^ 3 * a ^ 2 * (D * σ ^ 2) := by
    calc _ = 69120000 * S ^ 3 * a ^ 2 * σ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t2 (by positivity)
  calc _ ≤ 1296 * S ^ 4 * σ ^ 2 * (D ^ 2 * (X + F + η * 80000) + 80000 * b) + 69120000 * S ^ 3 * a ^ 2 * (D * σ ^ 2)
          + 1280000 * a ^ 4 * (2 * (S * σ)) ^ 2 := add_le_add (add_le_add w1 w2) le_rfl
    _ = _ := by unfold errR errL errN; rw [← hF, ← hm, ← hη, hX]; ring

/-- **`W ≤ ε S²` near the critical coupling**, uniformly. -/
theorem near_w (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 1 ≤ c₄) {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ {J : ℝ≥0} {G₀ : Z4 → ℝ}
    {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {a : ℝ}, NInp C₁ c₄ J G₀ U → Upto G₀ J C₁ c₂ c₄ m → 1 / 16 ≤ J * G₀ 0 → 0 < a → a < a₀ →
      WP J U a ≤ ENNReal.ofReal ε * SP J (flat G₀) a ^ 2 := by
  obtain ⟨C, c, Q, hC, hc, nb⟩ := near_bound C0 c0 h4
  set D := 2400000000 * C₁ with hD
  set S : ℝ := 2 * ((cS c₄ : ℝ≥0) : ℝ) with hS
  set δ := ε / (3 * C) with hδ
  have δ0 : 0 < δ := by positivity
  have lR : Tendsto (errR S D) atTop (𝓝 0) := Tendsto.const_div_atTop Real.tendsto_sqrt_atTop _
  obtain ⟨R, R1, R2⟩ := ((lR.eventually_lt_const δ0).and (eventually_ge_atTop 1)).exists
  have lgL : Tendsto (fun L : ℕ => Real.log L) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lL : Tendsto (errL S D Q c) atTop (𝓝 0) := by
    have m0 : 0 < min c 1 := lt_min hc one_pos
    have k1 : Tendsto (fun L : ℕ => 1 / Real.log L) atTop (𝓝 0) := Tendsto.const_div_atTop lgL _
    have k2 : Tendsto (fun L : ℕ => (Q / Real.log L) ^ min c 1) atTop (𝓝 0) := by
      have := (Tendsto.const_div_atTop lgL Q).rpow_const (p := min c 1) (Or.inr m0.le)
      rwa [Real.zero_rpow m0.ne'] at this
    have := ((k1.const_mul (D ^ 2)).add (k2.const_mul (1 + D ^ 2))).const_mul (1296 * S ^ 4 * 80000)
    rw [mul_zero, mul_zero, add_zero, mul_zero] at this
    exact this
  obtain ⟨L, L1, L2, L3⟩ := ((lL.eventually_lt_const δ0).and ((eventually_ge_atTop 32).and (lgL.eventually_ge_atTop 2))).exists
  have η0 : 0 < 1 / Real.log L := by positivity
  have κ0 := kp_pos c0 (R + 2)
  -- `m`
  have T := tendsto_natCast_atTop_atTop (R := ℝ)
  have m1 : ∀ᶠ m : ℕ in atTop, 2 * (L : ℝ) / m ≤ 1 / Real.log L / 2 := (Tendsto.const_div_atTop T _).eventually_le_const (by positivity)
  have m2 : ∀ᶠ m : ℕ in atTop, 16 * (2 * (C₁ + c₂)) * (2 * (L : ℝ) + 1) ^ 4 ≤ 1 / Real.log L / 16 * (kp c₂ (R + 2) * m) :=
    ((T.const_mul_atTop κ0).const_mul_atTop (by positivity : 0 < 1 / Real.log L / 16)).eventually_ge_atTop _
  obtain ⟨m, M1, M2, M3⟩ := (m1.and (m2.and (eventually_ge_atTop (2 * L)))).exists
  -- `a`
  set B := √((4 * cS c₄ * D + 1) / (kp c₂ (R + 2) * m))
  set lam := Real.log (1 + 1 / Real.log L / 8)
  have lA : Tendsto (errN S D R B lam L) (𝓝 0) (𝓝 0) := by
    have i : Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) := tendsto_id
    have := ((((badF_lim R B lam L)).const_mul 2).const_mul (1296 * S ^ 4 * D ^ 2)).add ((i.pow 2).const_mul (69120000 * S ^ 3 * D)) |>.add
      ((i.pow 4).const_mul (5120000 * S ^ 2))
    simp only [mul_zero, zero_pow two_ne_zero, zero_pow four_ne_zero, add_zero] at this
    exact this
  have mul0 : ∀ k : ℕ, ∀ᶠ a : ℝ in 𝓝 0, k * a < 1 := fun k => by
    have : Tendsto (fun a : ℝ => (k : ℝ) * a) (𝓝 0) (𝓝 0) := by
      have i : Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) := tendsto_id
      simpa using i.const_mul (k : ℝ)
    exact this.eventually_lt_const one_pos
  obtain ⟨a₀, a00, ha₀⟩ := Metric.eventually_nhds_iff.1 ((lA.eventually_lt_const δ0).and ((mul0 1).and ((mul0 L).and (mul0 m))))
  refine ⟨m, a₀, a00, fun {J G₀ U a} h u lo0 ha h1 => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := ha₀ (y := a) (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact h1)
  refine (nb h u lo0 ha (by push_cast at f2; linarith) R2 L2 L3 f3.le (by rw [mul_comm]; exact f4.le) M3 M1 M2).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  calc _ ≤ C * (δ + δ + δ) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = ε := by rw [hδ]; field_simp; ring

/-! ### Far from the critical coupling -/

/-- **The tree bound without improvement**, in infinite volume, with an absolute constant. -/
theorem plain : ∃ K : ℝ, 0 < K ∧ ∀ {J : ℝ≥0} {G : Z4 → Z4 → ℝ≥0∞} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {a T : ℝ} (_ : 0 < J) (_ : Approx J G U) (_ : 0 < a) (_ : a ≤ 1)
    (_ : ∀ x, HI G a x ≠ ∞) (_ : ∀ x, 0 < (HI G a x).toReal) (_ : 0 ≤ T) (_ : ∀ x, a ^ 2 * J * (HI G a x).toReal ≤ T * Om a x),
    WP J U a ≤ ENNReal.ofReal (K * (T ^ 4 + a ^ 2 * T ^ 3 + a ^ 4 * T ^ 2)) := by
  classical
  obtain ⟨P, c₀, c₅, c₆, h6, crit⟩ := crit_unif (c₄ := 1 + 1700) (C₁ := 1 + 1) (c₂ := 1 / 125) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C, c, hC, hc, tb⟩ := tree_bound (C₁ := 1) (c₂ := 1) (P := P) (c₀ := c₀) (c₅ := c₅) h6
  refine ⟨C * 500000000, by positivity, ?_⟩
  intro J G U a T J0 hA ha ha1 fin pos hT hR
  have J0' : (0 : ℝ) < J := J0
  -- some function with (C5) and (C6)
  have u : Upto (fun _ => 0) J 1 1 1 0 := by
    refine ⟨J0', ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => le_rfl, fun _ _ => by simp⟩, fun _ _ _ => le_rfl,
      fun ℓ ℓ' _ _ => by simp [chiB], fun v _ => by rw [mul_zero]; positivity, by simp, fun v hv h => absurd (nrm_pos hv) (by omega)⟩
  set G₁ := Ex (fun _ => 0) (J : ℝ) 1 0 with hG₁
  have cr : Crit G₁ J P c₀ c₅ c₆ := crit (ex_mon u one_pos) (ex_mono4 u one_pos) (ex_slide u one_pos zero_le_one) (ex_bds u one_pos) (by
    rw [ex_mul u]; simp [Hn]; norm_num)
  obtain ⟨V, g, v, V1, V2, V3, V4, V5⟩ := hA
  set f : Z4 → ℝ := fun x => (HI G a x).toReal with hf
  set E := (bub G₁ 0 / bub G₁ 32) ^ c + 0 with hE
  have bL : 0 ≤ bub G₁ 0 / bub G₁ 32 := div_nonneg (bub_nonneg _) (bub_nonneg _)
  have E0 : 0 ≤ E := by positivity
  have E1 : E ≤ 1 := by
    rw [hE, add_zero]
    exact Real.rpow_le_one bL (div_le_one_of_le₀ (bub_mono (by omega)) (bub_nonneg _)) hc.le
  set B := C * 500000000 * (T ^ 4 + a ^ 2 * T ^ 3 + a ^ 4 * T ^ 2) with hB
  have Gt : ∀ x y, G x y ≠ ∞ := fun x y => HI_top (fin x) y
  have gt : ∀ m x y, g m x y ≠ ∞ := fun m x y => ne_top_of_le_ne_top (Gt x y) (V3 m x y)
  set hm : ℕ → Z4 → ℝ≥0∞ := fun m x => ∑ y ∈ V m, g m x y * omw a y with hhm
  have hm_le : ∀ m x, hm m x ≤ HI G a x := fun m x => (sum_le_sum fun y _ => mul_le_mul_left (V3 m x y) _).trans (_root_.sum_le_tsum _)
  have hm_t : ∀ m x, hm m x ≠ ∞ := fun m x => ne_top_of_le_ne_top (fin x) (hm_le m x)
  have p0 : ENNReal.ofReal (a ^ 12 * J ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  suffices h : WI U a ≤ (ENNReal.ofReal (a ^ 12 * J ^ 2))⁻¹ * ENNReal.ofReal B by
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel p0 ENNReal.ofReal_ne_top, one_mul]
  refine WI_le V1 V5 (Eventually.of_forall fun m => ?_)
  obtain ⟨b, K, Q, k1, k2, k3, k4⟩ := V2 m
  have w4 : Tendsto (fun k => W4 (K k) (Q k) fun y : V m => omw a y) atTop (𝓝 (∑ x : V m, ∑ y : V m, ∑ z : V m, ∑ t : V m,
      ((omw a x : ℝ≥0) : ℝ≥0∞) * omw a y * omw a z * omw a t * v m x y z t)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun t _ =>
      ENNReal.Tendsto.const_mul (k4 x y z t) (Or.inr (by finiteness))
  have hh_lim : ∀ x : V m, Tendsto (fun k => hV (K k) (Q k) a x) atTop (𝓝 (hm m x).toReal) := fun x => by
    refine (ENNReal.tendsto_toReal (hm_t m x)).comp ?_
    have : hm m x = ∑ y : V m, g m x y * omw a y := (sum_coe_sort (V m) fun y => g m x y * omw a y).symm
    rw [this]
    exact tendsto_finsetSum _ fun y _ => ENNReal.Tendsto.mul_const (k3 x y) (Or.inr ENNReal.coe_ne_top)
  have hmf : ∀ x, (hm m x).toReal ≤ f x := fun x => ENNReal.toReal_mono (fin x) (hm_le m x)
  have f2 : ∀ᶠ k in atTop, ∀ x : V m, hV (K k) (Q k) a x < 2 * f x := eventually_all.2 fun x =>
    (hh_lim x).eventually_lt_const ((hmf x).trans_lt (by have := pos x; change f x < _; linarith [show 0 < f x from this]))
  refine le_of_tendsto w4 ?_
  filter_upwards [f2] with k g2
  -- all sites are counted as bad
  set N := ⌈1 / a⌉₊ with hN
  have N1 : 1 ≤ a * N := by
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / a)) ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have N2 : a * N ≤ 1 + 1 := by
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / a)).le ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this
    linarith
  have Uc := bad_sum ha ha1 le_rfl (by rw [mul_add]; linarith) (zb N) (V := V m) (U := ∅) fun u a b => absurd (mem_zb.2 a) b
  have cd : 16 * a ^ 4 * ((zb N).card : ℝ) ≤ 10000 := by
    rw [zb_card]; push_cast
    calc 16 * a ^ 4 * (2 * (N : ℝ) + 1) ^ 4 = 16 * (a * (2 * N + 1)) ^ 4 := by ring
      _ ≤ 16 * 5 ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by norm_num)
      _ = _ := by norm_num
  rw [Real.sqrt_one, div_one] at Uc
  have tr := tree_R (K := K k) (Q := Q k) (J := J) ha ha1 J0 hC.le E0 (by linarith : (0 : ℝ) ≤ 2 * T) ∅ (fun x => by
    have h2 := hR x
    calc a ^ 2 * J * hV (K k) (Q k) a x ≤ a ^ 2 * J * (2 * f x) := mul_le_mul_of_nonneg_left (g2 x).le (by positivity)
      _ = 2 * (a ^ 2 * J * f x) := by ring
      _ ≤ 2 * (T * Om a (x : Z4)) := by linarith
      _ = _ := by ring) (tb (k1 k) (by convert k2 k) Subtype.val_injective cr le_rfl (by positivity) (fun y : V m => omw a y) ∅ (by simp))
  have tr2 := tr.trans (ENNReal.ofReal_le_ofReal (q := B) (by
    rw [hB, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h1 : 81 * (2 * T) ^ 4 * (a ^ 4 * ∑ u ∈ (∅ : Finset (V m))ᶜ, Om a (u : Z4) ^ 4 + E * 80000) ≤ 81 * (2 * T) ^ 4 * 346000 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t3 : 0 ≤ a ^ 2 * T ^ 3 := by positivity
    have t2 : 0 ≤ a ^ 4 * T ^ 2 := by positivity
    have t4 : 0 ≤ T ^ 4 := by positivity
    have e1 : 81 * (2 * T) ^ 4 * 346000 = 448416000 * T ^ 4 := by ring
    have e2 : 8640000 * a ^ 2 * (2 * T) ^ 3 = 69120000 * (a ^ 2 * T ^ 3) := by ring
    have e3 : 1280000 * a ^ 4 * (2 * T) ^ 2 = 5120000 * (a ^ 4 * T ^ 2) := by ring
    rw [e1] at h1
    rw [e2, e3]
    linarith))
  calc _ = (ENNReal.ofReal (a ^ 12 * J ^ 2))⁻¹ * (ENNReal.ofReal (a ^ 12 * J ^ 2) * W4 (K k) (Q k) fun y : V m => omw a y) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel p0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right tr2 _

/-- **`W ≤ ε S²` far from the critical coupling**: uniformly for all couplings with `J χ ≤ X`. -/
theorem far_w (C0 : 0 < C₁) (h4 : 1 ≤ c₄) (X : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {J : ℝ≥0} {G₀ : Z4 → ℝ}
    {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {a : ℝ}, NInp C₁ c₄ J G₀ U → (∀ r, J * chiB G₀ r ≤ X) → 0 < a → a < a₀ →
      WP J U a ≤ ENNReal.ofReal ε * SP J (flat G₀) a ^ 2 := by
  obtain ⟨K, K0, pl⟩ := plain
  set S : ℝ := ((cS c₄ : ℝ≥0) : ℝ) with hS
  have S0 : 0 ≤ S := (cS c₄).2
  set Y := 500000000000 * c₄ * (4 * |X|) with hY
  have Y0 : 0 ≤ Y := by positivity
  have lA : Tendsto (fun a : ℝ => K * (S ^ 4 * (Y * a ^ 2) ^ 2 + a ^ 2 * (S ^ 3 * (Y * a ^ 2)) + a ^ 4 * S ^ 2)) (𝓝 0) (𝓝 0) := by
    have c : Continuous fun a : ℝ => K * (S ^ 4 * (Y * a ^ 2) ^ 2 + a ^ 2 * (S ^ 3 * (Y * a ^ 2)) + a ^ 4 * S ^ 2) := by fun_prop
    simpa using c.tendsto 0
  obtain ⟨a₀, a00, ha₀⟩ := Metric.eventually_nhds_iff.1 (lA.eventually_lt_const hε)
  refine ⟨min a₀ 1, lt_min a00 one_pos, fun {J G₀ U a} h hX ha h1 => ?_⟩
  have a1 : a ≤ 1 := (h1.trans_le (min_le_right _ _)).le
  have f1 := ha₀ (y := a) (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact h1.trans_le (min_le_left _ _))
  obtain ⟨-, st, fin, low, Rr⟩ := h.resp C0 (by linarith) ha a1
  set σ := (SP J (flat G₀) a).toReal with hσ
  have σ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have c40 : 0 < c₄ := by linarith
  have σY : σ ≤ Y * a ^ 2 := by
    obtain ⟨l1, l2, l3⟩ := step_in ha a1
    have k := S0_le_chi (J := J) ha a1 h.pos c40.le h.C3 h.C4 l1 (by rw [mul_comm]; exact l2)
    set ℓ := ⌊1 / a⌋₊
    have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast l1
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (k.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hY, mul_assoc _ (4 * |X|)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have q : 1 ≤ 4 * a ^ 2 * (ℓ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) l3 2
      rw [mul_pow] at this; linarith
    calc _ ≤ |X| := (hX ℓ).trans (le_abs_self X)
      _ ≤ |X| * (4 * a ^ 2 * (ℓ : ℝ) ^ 2) := le_mul_of_one_le_right (abs_nonneg _) q
      _ = _ := by ring
  refine (pl h.J0 h.approx ha a1 fin low (by positivity : 0 ≤ S * σ) Rr).trans ?_
  have ee : SP J (flat G₀) a = ENNReal.ofReal σ := (ENNReal.ofReal_toReal st).symm
  rw [ee, ← ENNReal.ofReal_pow σ0, ← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = K * (S ^ 4 * σ ^ 2 + a ^ 2 * (S ^ 3 * σ) + a ^ 4 * S ^ 2) * σ ^ 2 := by ring
    _ ≤ K * (S ^ 4 * (Y * a ^ 2) ^ 2 + a ^ 2 * (S ^ 3 * (Y * a ^ 2)) + a ^ 4 * S ^ 2) * σ ^ 2 := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right f1.le (sq_nonneg _)

end DSTriviality.Flat
