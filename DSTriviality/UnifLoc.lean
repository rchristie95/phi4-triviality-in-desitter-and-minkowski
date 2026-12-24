module

public import DSTriviality.UnifFacts
public import DSTriviality.CritSmall

/-!
# The critical `φ⁴` models on the sphere with parameters that change with the spacing

`loc_one`: the comparison of the two-point functions on the sphere and on flat space at fixed distances, with bounds that depend only on the constants in (C1), (C2)
and (R).  With `facts_phi_unif` the theorems of `CritSmall.lean` hold for all sequences `l_n > 0`, `μ_n`, at the critical coupling of each.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (gInf gV Om Om_pos)
open GS (nphi nphi_law cp MB)

/-- The two-point function is at most its largest value on the diagonal. -/
lemma gInf_diag {ρ : Measure ℝ} (hρ : Spin.Law ρ) {K : Z4 → Z4 → ℝ} {M : ℝ} (M0 : 0 ≤ M) (h : ∀ x, gInf ρ K x x ≤ ENNReal.ofReal M) (x y : Z4) :
    gInf ρ K x y ≤ ENNReal.ofReal M := by
  refine iSup_le fun V => ENNReal.ofReal_le_ofReal ?_
  have d : ∀ z, gV ρ K V z z ≤ M := fun z =>
    (ENNReal.ofReal_le_ofReal_iff M0).1 ((le_iSup (fun V => ENNReal.ofReal (gV ρ K V z z)) V).trans (h z))
  by_cases k : x ∈ V ∧ y ∈ V
  · have dx := d x
    have dy := d y
    unfold gV at dx dy ⊢
    rw [dite_eq_left ⟨k.1, k.1⟩] at dx
    rw [dite_eq_left ⟨k.2, k.2⟩] at dy
    rw [dite_eq_left k]
    set KV : Matrix V V ℝ := fun a b => K a b
    set u : V := ⟨x, k.1⟩
    set v : V := ⟨y, k.2⟩
    have T : ∀ a b : V, Spin.Tm (PhiFour.nsq (ι := V)) fun φ => φ a * φ b := fun a b => (Spin.tm_coord a).mul (Spin.tm_coord b)
    have i : ∀ a b : V, Integrable (fun φ : V → ℝ => φ a * φ b * Real.exp (PhiFour.pair KV φ)) (Spin.free V ρ) := fun a b => Spin.ev_int hρ KV (T a b)
    have i2 : Integrable (fun φ : V → ℝ => φ u * φ u * Real.exp (PhiFour.pair KV φ) + φ v * φ v * Real.exp (PhiFour.pair KV φ)) (Spin.free V ρ) := (i u u).add (i v v)
    have p : 0 ≤ Spin.ev ρ KV fun φ => (φ u - φ v) ^ 2 := div_nonneg (integral_nonneg fun φ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Spin.Z_pos hρ KV).le
    have e : Spin.ev ρ KV (fun φ => (φ u - φ v) ^ 2) = Spin.G ρ KV u u + Spin.G ρ KV v v - 2 * Spin.G ρ KV u v := by
      unfold Spin.G Spin.ev
      rw [← add_div, ← mul_div_assoc, ← sub_div, ← integral_add (i u u) (i v v), ← integral_const_mul, ← integral_sub i2 ((i u v).const_mul 2)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      ring
    rw [e] at p
    linarith
  · unfold gV; rw [dite_eq_right k]; exact M0

section one
variable {J : ℝ≥0} {G₀ : Z4 → ℝ} {G : Z4 → Z4 → ℝ≥0∞} {a s C₁ : ℝ} {Sig : ℝ≥0}

/-- What `loc_one` assumes about the two-point functions. -/
structure Loc (C₁ : ℝ) (Sig : ℝ≥0) (J : ℝ≥0) (G₀ : Z4 → ℝ) (G : Z4 → Z4 → ℝ≥0∞) (a s : ℝ) : Prop where
  Jp : 0 < J
  ha : 0 < a
  h1 : a ≤ 1
  s0 : 0 ≤ s
  G0 : ∀ v, 0 < G₀ v
  C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2
  C1' : J * G₀ 0 ≤ C₁
  sym : ∀ x y, G x y = G y x
  diag : ∀ M : ℝ, 0 ≤ M → (∀ x, G x x ≤ ENNReal.ofReal M) → ∀ x y, G x y ≤ ENNReal.ofReal M
  bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, G x y ≤ ENNReal.ofReal B
  add : Added G₀ J s a G
  griff : ∀ x y, flat G₀ x y ≤ G x y
  R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI G a x ≤ Sig * SP J (flat G₀) a * ENNReal.ofReal (Om a x)

/-- One step of the comparison. -/
lemma Loc.step (H : Loc C₁ Sig J G₀ G a s) (C0 : 0 ≤ C₁) {B : ℝ} (B0 : 0 ≤ B) (bd : ∀ x y, G x y ≤ ENNReal.ofReal B) {ε : ℝ} (ε0 : 0 < ε) (q1 : s * a ^ 2 / ε + a ^ 2 ≤ 1)
    {ℓ : ℕ} {x y : Z4} (hxy : nrm (x - y) ≤ ℓ) :
    J * (G x y).toReal ≤ J * G₀ (x - y) + 202500 * C₁ * ε * (J * B)
      + 1327104 * (1 + (ℓ : ℝ) ^ 2) * C₁ * 5 * Sig * ((s * a) ^ 2 * (SP J (flat G₀) a).toReal / ε + s * a ^ 2 * (2400000000 * C₁)) := by
  obtain ⟨Jp, an, a1, sn, G0, C1, C1', sym, -, -, add, -, R⟩ := H
  have J0 : (0 : ℝ) < J := Jp
  set c := 202500 * B * C₁ with hc
  have c0 : 0 ≤ c := by positivity
  set D := 2400000000 * C₁
  set K := 1327104 * (1 + (ℓ : ℝ) ^ 2) * C₁ / J with hK
  have K0 : 0 ≤ K := by positivity
  set q := s * a ^ 2 / ε + a ^ 2 with hq
  have q0 : 0 < q := by positivity
  have r0 : 0 < √q := Real.sqrt_pos.2 q0
  have r1 : √q ≤ 1 := Real.sqrt_le_one.2 q1
  obtain ⟨N1, N2, N3⟩ := step_in r0 r1
  set N := ⌊1 / √q⌋₊
  have N0 : (0 : ℝ) < N := by exact_mod_cast N1
  have rr : √q ^ 2 = q := Real.sq_sqrt q0.le
  have u1 : q * (N : ℝ) ^ 2 ≤ 1 := by
    rw [← rr, ← mul_pow]; exact pow_le_one₀ (by positivity) N2
  have u2 : 1 / (N : ℝ) ^ 2 ≤ 4 * q := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ^ 2 ≤ (√q * N) ^ 2 := pow_le_pow_left₀ (by norm_num) N3 2
    rw [mul_pow, rr] at this
    linarith
  have sa0 : 0 ≤ s * a ^ 2 := by positivity
  have n1 : s * a ^ 2 * (N : ℝ) ^ 2 ≤ ε := by
    have : s * a ^ 2 / ε * (N : ℝ) ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by rw [hq]; linarith [sq_nonneg a]) (by positivity)) u1
    rw [div_mul_eq_mul_div, div_le_iff₀ ε0] at this
    linarith
  have sD := S0_le (J := J) an a1 G0 C0 C1 C1'
  have st := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sD
  set σ := (SP J (flat G₀) a).toReal with hσ
  have σ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have σD : σ ≤ D := ENNReal.toReal_le_of_le_ofReal (by positivity) sD
  have es : SP J (flat G₀) a = ENNReal.ofReal σ := (ENNReal.ofReal_toReal st).symm
  have b := loc_bound an a1 Jp sn G0 sym B0 bd add C0 C1 C1' R N1 hxy
  have E1 : c * (s * a ^ 2 * (N : ℝ) ^ 2) ≤ c * ε := mul_le_mul_of_nonneg_left n1 c0
  have E2 : K * (s * (1 / (N : ℝ) ^ 2 + a ^ 2)) * (Sig * σ) ≤ K * Sig * (5 * ((s * a) ^ 2 * σ / ε + s * a ^ 2 * D)) := by
    have a5 : 1 / (N : ℝ) ^ 2 + a ^ 2 ≤ 5 * q := by
      have : a ^ 2 ≤ q := le_add_of_nonneg_left (by positivity)
      linarith
    have : s * (1 / (N : ℝ) ^ 2 + a ^ 2) * σ ≤ 5 * ((s * a) ^ 2 * σ / ε + s * a ^ 2 * D) := by
      calc _ ≤ s * (5 * q) * σ := by gcongr
        _ = 5 * ((s * a) ^ 2 * σ / ε + s * a ^ 2 * σ) := by rw [hq]; ring
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left this (mul_nonneg K0 (NNReal.coe_nonneg Sig))
    calc _ = K * Sig * (s * (1 / (N : ℝ) ^ 2 + a ^ 2) * σ) := by ring
      _ ≤ _ := this
  have g := G0 (x - y)
  have Q0 : 0 ≤ K * (s * (1 / (N : ℝ) ^ 2 + a ^ 2)) := by positivity
  have up : (G x y).toReal ≤ G₀ (x - y) + (c * (s * a ^ 2 * (N : ℝ) ^ 2) + K * (s * (1 / (N : ℝ) ^ 2 + a ^ 2)) * (Sig * σ)) := by
    have z := mul_nonneg Q0 (mul_nonneg (NNReal.coe_nonneg Sig) σ0)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (b.trans ?_)
    rw [es, ← ENNReal.ofReal_coe_nnreal (p := Sig), ← ENNReal.ofReal_mul (NNReal.coe_nonneg Sig), ← ENNReal.ofReal_mul Q0, flat,
      ← ENNReal.ofReal_add (by positivity) z, ← ENNReal.ofReal_add g.le (by positivity)]
  have w := mul_le_mul_of_nonneg_left (up.trans (add_le_add le_rfl (add_le_add E1 E2))) J0.le
  refine w.trans_eq ?_
  rw [hc, hK]; field_simp; ring

/-- **The comparison with flat space at fixed distances**, with bounds that depend only on the constants. -/
theorem loc_one (C0 : 0 < C₁) {m δ : ℝ} (m0 : 0 < m) (δ0 : 0 < δ) (Sig : ℝ≥0) (ℓ : ℕ) : ∃ τ : ℝ, 0 < τ ∧ ∀ {J : ℝ≥0} {G₀ : Z4 → ℝ} {G : Z4 → Z4 → ℝ≥0∞} {a s : ℝ},
    Loc C₁ Sig J G₀ G a s → a ^ 2 ≤ τ → s * a ^ 2 ≤ τ → (s * a) ^ 2 * (SP J (flat G₀) a).toReal ≤ τ → (∀ v, nrm v ≤ ℓ → m ≤ J * G₀ v) →
    ∀ x y, nrm (x - y) ≤ ℓ → |(G x y).toReal / G₀ (x - y) - 1| ≤ δ := by
  set A := 2 * (C₁ + 1) with hA
  have A0 : 0 < A := by positivity
  set ε := min (1 / (405000 * C₁)) (δ * m / (405000 * C₁ * A)) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : 202500 * C₁ * ε ≤ 1 / 2 := by
    calc _ ≤ 202500 * C₁ * (1 / (405000 * C₁)) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp; norm_num
  have ε2 : 202500 * C₁ * ε * A ≤ δ * m / 2 := by
    calc _ ≤ 202500 * C₁ * (δ * m / (405000 * C₁ * A)) * A := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  set K := 1327104 * (1 + (ℓ : ℝ) ^ 2) * C₁ * 5 * Sig with hK
  have K0 : 0 ≤ K := by positivity
  set D := 2400000000 * C₁ with hD
  set u := min 1 (δ * m / 2) with hu
  have u0 : 0 < u := by positivity
  refine ⟨min (1 / (1 / ε + 1)) (u / (K * (1 / ε + D) + 1)), by positivity, fun {J G₀ G a s} H t1 t2 t3 low x y hxy => ?_⟩
  set τ := min (1 / (1 / ε + 1)) (u / (K * (1 / ε + D) + 1)) with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ * (1 / ε + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have τ2 : K * (τ / ε + τ * D) ≤ u := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / (1 / ε + 1)) (u / (K * (1 / ε + D) + 1)))
    rw [← hτ] at this
    calc _ = τ * (K * (1 / ε + D) + 1) - τ := by ring
      _ ≤ u := by linarith
  have q1 : s * a ^ 2 / ε + a ^ 2 ≤ 1 := by
    calc _ ≤ τ / ε + τ := by gcongr
      _ = τ * (1 / ε + 1) := by ring
      _ ≤ 1 := τ1
  have J0 : (0 : ℝ) < J := H.Jp
  have rest : K * ((s * a) ^ 2 * (SP J (flat G₀) a).toReal / ε + s * a ^ 2 * D) ≤ u := le_trans (by gcongr) τ2
  have rest0 : 1327104 * (1 + ((0 : ℕ) : ℝ) ^ 2) * C₁ * 5 * Sig * ((s * a) ^ 2 * (SP J (flat G₀) a).toReal / ε + s * a ^ 2 * D) ≤ 1 := by
    have s0 := H.s0
    refine le_trans ?_ (rest.trans (min_le_left _ _))
    rw [hK]; gcongr; positivity
  -- the largest value on the diagonal
  obtain ⟨B, B0, hB⟩ := H.bd
  set Me := ⨆ x, G x x with hMe
  have Mt : Me ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun x => hB x x)
  set M := Me.toReal with hM
  have M0 : 0 ≤ M := ENNReal.toReal_nonneg
  have Mb := H.diag M M0 fun x => by rw [hM, ENNReal.ofReal_toReal Mt]; exact le_iSup (fun x => G x x) x
  have JM : J * M ≤ A := by
    have k : ∀ x, G x x ≤ ENNReal.ofReal ((C₁ + 1 / 2 * (J * M) + 1) / J) := fun x => by
      have a := H.step C0.le M0 Mb ε0 q1 (ℓ := 0) (x := x) (y := x) (by rw [sub_self, nrm_zero])
      rw [sub_self] at a
      have c1 := H.C1'
      have e := mul_le_mul_of_nonneg_right ε1 (mul_nonneg J0.le M0)
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB x x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀' J0]; linarith
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le k)
    rw [← hMe, ← hM, le_div_iff₀' J0] at this
    rw [hA]; linarith
  have g := H.G0 (x - y)
  have a1 := H.step C0.le M0 Mb ε0 q1 hxy
  have a2 : 202500 * C₁ * ε * (J * M) ≤ δ * m / 2 := le_trans (by gcongr) ε2
  have a3 := rest.trans (min_le_right _ _)
  have a4 := mul_le_mul_of_nonneg_left (low _ hxy) δ0.le
  have T : G x y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB x y)
  have up : (G x y).toReal ≤ (1 + δ) * G₀ (x - y) := by
    refine le_of_mul_le_mul_left (a := (J : ℝ)) ?_ J0
    linarith
  have lo : G₀ (x - y) ≤ (G x y).toReal := by
    have k := ENNReal.toReal_mono T (H.griff x y)
    unfold flat at k
    rwa [ENNReal.toReal_ofReal g.le] at k
  have h1 : 1 ≤ (G x y).toReal / G₀ (x - y) := (one_le_div g).2 lo
  have h2 : (G x y).toReal / G₀ (x - y) ≤ 1 + δ := (div_le_iff₀ g).2 up
  rw [abs_le]; constructor <;> linarith

end one

end DSTriviality.Flat
