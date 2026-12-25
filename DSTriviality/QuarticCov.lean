module

public import DSTriviality.QuarticFluct
public import DSTriviality.PropagatorIter

/-!
# Step (3) of Theorem 6, first half: the covariances

`step_three_a`: `Cov(X, Y²) ≥ -o(1)` and `Var X ≤ Cov(X, U) + o(1)`, assuming the monotonicity of `|U₄|` (`CJN`).
-/

@[expose] public section

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

namespace Model

variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

/-- (L) with two arguments averaged. -/
lemma om_rec (B0 : 0 ≤ B) (cjn : CJN (fun x => D.lam * D.m x) D.b D.K) (x y : D.ι) :
    D.om x y ≤ D.A * Propagator.cmp D.m D.G0 D.om x y
      + 6 * D.lam * gam B (tot D.m D.G) ^ 2 * Propagator.cmp D.m D.G0 D.G x y := by
  have P := D.data B0
  have m0 : ∀ x, 0 ≤ D.m x := fun x => (D.hm x).le
  have nv : EntryNonneg (Matrix.diagonal fun x => D.A * D.m x) := fun i j => by
    rw [Matrix.diagonal_apply]; split_ifs
    · exact mul_nonneg D.A0 (m0 i)
    · exact le_rfl
  have g0 := P.gam0
  set lm := fun x => D.lam * D.m x with hlm
  have L : ∀ k l, -U4 lm D.b D.K x y k l ≤ ∑ z, D.A * D.m z * D.G0 x z * -U4 lm D.b D.K z y k l
      + 6 * ∑ w, D.lam * D.m w * D.G0 x w * (D.G w y * D.G w k * D.G w l) := fun k l => by
    have h := walk_L D.hl' D.hJ D.sJ nv (Matrix.isSymm_diagonal _) D.b cjn x y k l
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single z (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]
    unfold G0 K; ring
  calc D.om x y ≤ ∑ k, ∑ l, D.m k * D.m l * (∑ z, D.A * D.m z * D.G0 x z * -U4 lm D.b D.K z y k l
        + 6 * ∑ w, D.lam * D.m w * D.G0 x w * (D.G w y * D.G w k * D.G w l)) :=
        sum_le_sum fun k _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (L k l) (mul_nonneg (m0 k) (m0 l))
    _ = D.A * Propagator.cmp D.m D.G0 D.om x y
        + 6 * D.lam * ∑ w, D.m w * (D.G0 x w * D.G w y) * (∑ k, D.m k * D.G w k) ^ 2 := by
        have e1 : ∑ k, ∑ l, D.m k * D.m l * ∑ z, D.A * D.m z * D.G0 x z * -U4 lm D.b D.K z y k l
            = D.A * Propagator.cmp D.m D.G0 D.om x y := by
          unfold Propagator.cmp om
          simp only [mul_sum]
          have c1 : ∀ k, ∑ l, ∑ z, D.m k * D.m l * (D.A * D.m z * D.G0 x z * -U4 lm D.b D.K z y k l)
              = ∑ z, ∑ l, D.m k * D.m l * (D.A * D.m z * D.G0 x z * -U4 lm D.b D.K z y k l) := fun k => sum_comm
          simp only [c1]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        have e2 : ∑ k, ∑ l, D.m k * D.m l * (6 * ∑ w, D.lam * D.m w * D.G0 x w * (D.G w y * D.G w k * D.G w l))
            = 6 * D.lam * ∑ w, D.m w * (D.G0 x w * D.G w y) * (∑ k, D.m k * D.G w k) ^ 2 := by
          simp only [sq, sum_mul_sum]
          simp only [mul_sum]
          have c1 : ∀ k, ∑ l, ∑ w, D.m k * D.m l * (6 * (D.lam * D.m w * D.G0 x w * (D.G w y * D.G w k * D.G w l)))
              = ∑ w, ∑ l, D.m k * D.m l * (6 * (D.lam * D.m w * D.G0 x w * (D.G w y * D.G w k * D.G w l))) := fun k => sum_comm
          simp only [c1]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        rw [← e1, ← e2]
        simp only [mul_add, sum_add_distrib]
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have : ∑ w, D.m w * (D.G0 x w * D.G w y) * (∑ k, D.m k * D.G w k) ^ 2
            ≤ gam B (tot D.m D.G) ^ 2 * Propagator.cmp D.m D.G0 D.G x y := by
          unfold Propagator.cmp; rw [mul_sum]
          refine sum_le_sum fun w _ => ?_
          rw [P.bar_symm w, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (P.bar0 w) (P.bar_le w) 2) (mul_nonneg (m0 w) (mul_nonneg (P.p0 x w) (P.p w y)))
        have := mul_le_mul_of_nonneg_left this (by have := D.hl; positivity : 0 ≤ 6 * D.lam)
        linarith

/-- `V β = λ V⁻² ∑ m |U₄(x, x, ·, ·)|`. -/
noncomputable def bt : ℝ := D.lam / D.V ^ 2 * ∑ x, D.m x * D.om x x

/-- Error of `om_smear` for one point. -/
noncomputable def es (B V2 s2 l1 : ℝ) : ℝ :=
  2 * (27 * B) * √(48 * ((27 * B) ^ 2 * l1) * (s2 * V2 ^ 2) ^ 3) + 3 * ((27 * B) ^ 2 * l1) * (s2 * V2 ^ 2)
/-- Total error in `V β ≤ V u`. -/
noncomputable def eb (B V1 V2 s2 r q e a l1 : ℝ) : ℝ :=
  ((1 + a) ^ 6 * (1 + 63 * (1 + B) * e) - 1) * (3 * s2 ^ 2) * V2 + es B V2 s2 l1 / V1 + 27 * B * (78 * r * cg B V2 s2 ^ 3) / V1
    + 6 * cg B V2 s2 ^ 2 * (q + V2 * (13 * B * (13 * r ^ 2 + 27 * r * cg B V2 s2))) / V1 ^ 2

/-- Basic facts, collected. -/
lemma basic (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1) : 0 < D.V ∧ V1 ≤ D.V ∧ D.V ≤ V2 ∧ 0 < √D.lam ∧ s1 ≤ D.s ∧ D.s ≤ s2
    ∧ √D.lam * D.T = D.s * D.V ^ 2 ∧ √D.lam * D.T ≤ s2 * V2 ^ 2 ∧ 0 ≤ D.T := by
  have vV1 : V1 ≤ D.V := D.vol1
  have V0 : 0 < D.V := hV1.trans_le vV1
  have se := D.s_eq
  have sl : s1 ≤ D.s := by rw [se]; exact D.s1'
  have sr : D.s ≤ s2 := by rw [se]; exact D.s2'
  have e : √D.lam * D.T = D.s * D.V ^ 2 := by rw [se]; unfold T; field_simp
  have vV2 : D.V ≤ V2 := D.vol2
  refine ⟨V0, vV1, vV2, Real.sqrt_pos.2 D.hl, sl, sr, e, ?_, (D.data B0).tot0⟩
  rw [e]
  exact mul_le_mul sr (pow_le_pow_left₀ V0.le vV2 2) (by positivity) ((hs1.le.trans sl).trans sr)

lemma u_nonneg (hV1 : 0 < V1) : 0 ≤ D.u := by
  have V0 : 0 < D.V := hV1.trans_le D.vol1
  rw [D.u_eq]
  exact mul_nonneg (div_nonneg D.hl.le (by positivity)) (W4_nonneg D.hl' D.nK D.sK fun x => (D.hm x).le)

lemma u_le : D.u ≤ 3 * D.s ^ 2 := by
  have : 0 ≤ D.ev fun χ => D.Y χ ^ 4 := avg_nonneg' D.hl' _ fun χ => by positivity
  unfold u; linarith

/-- **The threefold product has total mass close to `1/8` in the mean square**, although single rows need not be close to `1/2`. -/
lemma mass_sq (B0 : 0 ≤ B) : ∑ x, D.m x * (8 * ∑ z, D.m z * Propagator.cmp D.m D.G0 (Propagator.cmp D.m D.G0 D.G0) x z) ^ 2 ≤ D.V * (1 + 63 * (1 + B) * D.e) := by
  have P := D.data B0
  have m0 := P.m0
  have k1 := D.k1
  have k0 : 0 ≤ D.k := by linarith
  have ρ0 := P.rho0
  set ap : (D.ι → ℝ) → D.ι → ℝ := fun f x => ∑ z, D.m z * (D.G0 x z * f z) with hap
  have apm : ∀ {f g : D.ι → ℝ}, (∀ x, f x ≤ g x) → ∀ x, ap f x ≤ ap g x := fun h x =>
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (P.p0 x z)) (m0 z)
  have ap0 : ∀ {f : D.ι → ℝ}, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ ap f x := fun h x =>
    sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (P.p0 x z) (h z))
  have apl : ∀ (f g : D.ι → ℝ) (c d : ℝ) x, ap (fun z => c * f z + d * g z) x = c * ap f x + d * ap g x := fun f g c d x => by
    simp only [hap, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have aps : ∀ {f : D.ι → ℝ}, (∀ x, 0 ≤ f x) → ∑ x, D.m x * ap f x ≤ D.k * ∑ x, D.m x * f x := fun {f} h => by
    have e : ∑ x, D.m x * ap f x = ∑ z, D.m z * ((∑ x, D.m x * D.G0 z x) * f z) := by
      simp only [hap, mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [P.s0 x z]; ring
    rw [e, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.up z) (h z)) (m0 z)
    change D.m z * ((∑ x, D.m x * D.G0 z x) * f z) ≤ _ at this
    linarith
  have row : ∀ {F : D.ι → D.ι → ℝ} x, ∑ y, D.m y * Propagator.cmp D.m D.G0 F x y = ap (fun z => ∑ y, D.m y * F z y) x := fun {F} x => by
    simp only [hap, Propagator.cmp, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  set one : D.ι → ℝ := fun _ => 1 with hone
  have r1 : ∀ x, ap one x = ∑ z, D.m z * D.G0 x z := fun x => sum_congr rfl fun _ _ => by simp only [hone]; ring
  have r1' : ∀ x, ap one x ≤ 1 / 2 * one x + 1 / 2 * D.ρ x := fun x => by
    have := (abs_le.1 (P.row x)).2
    rw [r1]; simp only [hone]; linarith
  have r2 : ∀ x, ap (ap one) x ≤ 1 / 4 * one x + 1 / 4 * D.ρ x + 1 / 2 * ap D.ρ x := fun x => by
    have h := apm r1' x
    rw [apl] at h
    have := r1' x; linarith
  have r3 : ∀ x, ap (ap (ap one)) x ≤ 1 / 8 + 1 / 8 * D.ρ x + 1 / 4 * ap D.ρ x + 1 / 2 * ap (ap D.ρ) x := fun x => by
    have h1 : ∀ x, ap (ap one) x ≤ 1 / 4 * one x + 1 * (1 / 4 * D.ρ x + 1 / 2 * ap D.ρ x) := fun x => by linarith [r2 x]
    have h := apm h1 x
    rw [apl, apl] at h
    have := r1' x; simp only [hone] at this h; linarith
  set p : D.ι → ℝ := fun x => ∑ z, D.m z * Propagator.cmp D.m D.G0 (Propagator.cmp D.m D.G0 D.G0) x z with hp
  have pe : ∀ x, p x = ap (ap (ap one)) x := fun x => by
    simp only [hp]; rw [row]
    congr 1; ext z; rw [row]
    congr 1; ext z; exact (r1 z).symm
  have p0 : ∀ x, 0 ≤ p x := fun x => sum_nonneg fun z _ => mul_nonneg (m0 z) (P.P3 x z)
  have pk : ∀ x, p x ≤ D.k * (D.k * D.k) := P.rowsum' (by positivity) D.up (P.rowsum' k0 D.up D.up)
  set q : D.ι → ℝ := fun x => D.ρ x + 2 * ap D.ρ x + 4 * ap (ap D.ρ) x with hq
  have a1 := ap0 ρ0
  have a2 := ap0 a1
  have q0 : ∀ x, 0 ≤ q x := fun x => by have := ρ0 x; have := a1 x; have := a2 x; simp only [hq]; positivity
  have pq : ∀ x, 8 * p x ≤ 1 + q x := fun x => by rw [pe]; simp only [hq]; linarith [r3 x]
  have K3 : 1 ≤ D.k ^ 3 := one_le_pow₀ k1
  have sq1 : ∀ x, (8 * p x) ^ 2 ≤ 1 + 9 * D.k ^ 3 * q x := fun x => by
    have b1 : (8 * p x - 1) * (8 * p x + 1) ≤ q x * (8 * p x + 1) := mul_le_mul_of_nonneg_right (by linarith [pq x]) (by linarith [p0 x])
    have b2 : q x * (8 * p x + 1) ≤ q x * (9 * D.k ^ 3) := mul_le_mul_of_nonneg_left (by have := pk x; linarith [(by ring : D.k * (D.k * D.k) = D.k ^ 3)]) (q0 x)
    nlinarith
  have sρ : ∑ x, D.m x * D.ρ x ≤ D.e * D.V := P.small
  have sρ0 : 0 ≤ ∑ x, D.m x * D.ρ x := sum_nonneg fun x _ => mul_nonneg (m0 x) (ρ0 x)
  have eV := sρ0.trans sρ
  have sq : ∑ x, D.m x * q x ≤ 7 * D.k ^ 2 * (D.e * D.V) := by
    have e : ∑ x, D.m x * q x = ∑ x, D.m x * D.ρ x + 2 * ∑ x, D.m x * ap D.ρ x + 4 * ∑ x, D.m x * ap (ap D.ρ) x := by
      simp only [hq, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have s1 := (aps ρ0).trans (mul_le_mul_of_nonneg_left sρ k0)
    have s2 := (aps a1).trans (mul_le_mul_of_nonneg_left s1 k0)
    have k2 : D.k ≤ D.k ^ 2 := by simpa using pow_le_pow_right₀ k1 (by norm_num : 1 ≤ 2)
    have k3 : 1 ≤ D.k ^ 2 := one_le_pow₀ k1
    have t1 := mul_le_mul_of_nonneg_right k2 eV
    have t2 := mul_le_mul_of_nonneg_right k3 eV
    rw [e]; linarith
  have K5 : D.k ^ 5 ≤ 1 + B := by
    have h5 : D.k ^ 5 ≤ D.k ^ 6 := pow_le_pow_right₀ k1 (by norm_num)
    have := D.kB; linarith
  calc _ ≤ ∑ x, D.m x * (1 + 9 * D.k ^ 3 * q x) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sq1 x) (m0 x)
    _ = D.V + 9 * D.k ^ 3 * ∑ x, D.m x * q x := by unfold V; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ D.V + 9 * D.k ^ 3 * (7 * D.k ^ 2 * (D.e * D.V)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left sq (by positivity))
    _ = D.V + 63 * D.k ^ 5 * (D.e * D.V) := by ring
    _ ≤ D.V + 63 * (1 + B) * (D.e * D.V) := by gcongr
    _ = _ := by ring

/-- **`V β ≤ V u + o(1)`.** -/
theorem beta_le (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1) (cjn : CJN (fun x => D.lam * D.m x) D.b D.K) {a : ℝ}
    (ha : |2 - D.A| ≤ a) : D.bt ≤ D.V * D.u + eb B V1 V2 s2 (√D.lam) (D.lam * Qq D.m D.G0) D.e a D.l1 := by
  have P := D.data B0
  obtain ⟨V0, vV1, vV2, r0, sl, sr, -, rT, T0⟩ := D.basic B0 hV1 hs1
  have m0 : ∀ x, 0 ≤ D.m x := fun x => (D.hm x).le
  have rr := D.r2
  have V20 : 0 ≤ V2 := V0.le.trans vV2
  have s20 : 0 ≤ s2 := (hs1.le.trans sl).trans sr
  have g0 := P.gam0
  set g := gam B (tot D.m D.G) with hg
  have g0' : 0 ≤ g := by linarith
  set r := √D.lam with hr
  have cg0 : 0 ≤ cg B V2 s2 := by unfold cg; positivity
  have r1 : r ≤ 1 := by have := D.hl1; nlinarith
  have rg : r * g ≤ cg B V2 s2 := by
    have : r * tot D.m D.G ≤ s2 * V2 ^ 2 := rT
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num : (0:ℝ) ≤ 27) B0)
    simp only [hg]; unfold gam cg
    have h2 := mul_le_mul_of_nonneg_right r1 (by linarith : 0 ≤ 13 + B)
    have e : D.V * D.V = D.V * D.V := rfl
    linarith
  have rg0 : 0 ≤ r * g := by positivity
  have l10 : 0 ≤ D.l1 := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (abs_nonneg _))
  have a0 : 0 ≤ a := (abs_nonneg _).trans ha
  have e0 := D.e0
  have u0 := D.u_nonneg hV1
  have ul : D.u ≤ 3 * s2 ^ 2 := D.u_le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs1.le.trans sl) sr 2) (by norm_num))
  set c := 6 * D.lam * g ^ 2 with hc
  have lc : D.lam * c = 6 * r ^ 2 * (r * g) ^ 2 := by rw [hc, ← rr]; ring
  have c0 : 0 ≤ c := by have := D.hl; positivity
  have Q0 : ∀ x, 0 ≤ Propagator.cmp D.m D.G0 D.G0 x x := fun x => P.P2 x x
  have Q0' : 0 ≤ Qq D.m D.G0 := sum_nonneg fun w _ => mul_nonneg (m0 w) (Q0 w)
  have uW : D.lam / D.V ^ 2 * W4 (fun x => D.lam * D.m x) D.b D.m D.K = D.V ^ 2 * D.u := by rw [D.u_eq]; field_simp
  -- mass of the kernel
  set M3 : D.ι → ℝ := fun x => ∑ z, D.m z * (D.A ^ 3 * Propagator.cmp D.m D.G0 (Propagator.cmp D.m D.G0 D.G0) x z) with hM3
  have M30 : ∀ x, 0 ≤ M3 x := fun x => sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (pow_nonneg D.A0 3) (P.P3 x z))
  have mass : ∑ x, D.m x * M3 x ^ 2 ≤ (1 + a) ^ 6 * (D.V * (1 + 63 * (1 + B) * D.e)) := by
    have e : ∀ x, M3 x = (D.A / 2) ^ 3 * (8 * ∑ z, D.m z * Propagator.cmp D.m D.G0 (Propagator.cmp D.m D.G0 D.G0) x z) := fun x => by
      simp only [hM3, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h1 : D.A / 2 ≤ 1 + a := by have := (abs_le.1 ha).1; linarith
    have h2 : (D.A / 2) ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by have := D.A0; linarith) h1 6
    have h3 := D.mass_sq B0
    calc _ = (D.A / 2) ^ 6 * ∑ x, D.m x * (8 * ∑ z, D.m z * Propagator.cmp D.m D.G0 (Propagator.cmp D.m D.G0 D.G0) x z) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [e x]; ring
      _ ≤ _ := mul_le_mul h2 h3 (sum_nonneg fun x _ => mul_nonneg (m0 x) (sq_nonneg _)) (by positivity)
  have pt : ∀ x, D.lam * D.om x x ≤ M3 x ^ 2 * (D.V ^ 2 * D.u) + es B V2 s2 D.l1
      + 27 * B * (78 * r * cg B V2 s2 ^ 3) + D.lam * c * (Propagator.cmp D.m D.G0 D.G0 x x + 13 * B * (13 + 27 * g)) := fun x => by
    have h := P.iterL D.om_symm c0 (fun x y => D.om_rec B0 cjn x y) x
    set f : D.ι → ℝ := fun z => D.A ^ 3 * Propagator.cmp D.m D.G0 (Propagator.cmp D.m D.G0 D.G0) x z with hf
    have f0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (pow_nonneg D.A0 3) (P.P3 x z)
    have f1 : ∀ z, f z ≤ 27 * B := fun z => mul_le_mul P.pow_bounds.2.1 (P.three x z) (P.P3 x z) (by norm_num)
    have sm := D.om_smear B0 f0 f1 V0
    have h' := mul_le_mul_of_nonneg_left h D.hl.le
    rw [uW] at sm
    have b1 : (∑ x, D.m x * f x) ^ 2 * (D.V ^ 2 * D.u) ≤ M3 x ^ 2 * (D.V ^ 2 * D.u) := le_rfl
    have rT0 : 0 ≤ r * D.T := mul_nonneg r0.le T0
    have b2 : 2 * (27 * B) * √(48 * ((27 * B) ^ 2 * D.l1) * (r * D.T) ^ 3) + 3 * ((27 * B) ^ 2 * D.l1) * (r * D.T) ≤ es B V2 s2 D.l1 := by
      unfold es; gcongr
    have b3 : D.lam * (27 * B * (13 * c * g)) ≤ 27 * B * (78 * r * cg B V2 s2 ^ 3) := by
      calc _ = 27 * B * (13 * (D.lam * c) * g) := by ring
        _ = 27 * B * (78 * r * (r * g) ^ 3) := by rw [lc]; ring
        _ ≤ _ := by gcongr
    rw [mul_add, mul_add] at h'
    linarith
  have tot1 : D.lam * ∑ x, D.m x * D.om x x ≤ (1 + a) ^ 6 * (D.V * (1 + 63 * (1 + B) * D.e)) * (D.V ^ 2 * D.u) + D.V * (es B V2 s2 D.l1
      + 27 * B * (78 * r * cg B V2 s2 ^ 3)) + D.lam * c * (Qq D.m D.G0 + D.V * (13 * B * (13 + 27 * g))) := by
    calc _ = ∑ x, D.m x * (D.lam * D.om x x) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ x, D.m x * (M3 x ^ 2 * (D.V ^ 2 * D.u) + es B V2 s2 D.l1
          + 27 * B * (78 * r * cg B V2 s2 ^ 3) + D.lam * c * (Propagator.cmp D.m D.G0 D.G0 x x + 13 * B * (13 + 27 * g))) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pt x) (m0 x)
      _ = (∑ x, D.m x * M3 x ^ 2) * (D.V ^ 2 * D.u) + D.V * (es B V2 s2 D.l1 + 27 * B * (78 * r * cg B V2 s2 ^ 3))
            + D.lam * c * (Qq D.m D.G0 + D.V * (13 * B * (13 + 27 * g))) := by
          generalize D.V ^ 2 * D.u = t0
          generalize es B V2 s2 D.l1 = t1'
          generalize 27 * B * (78 * r * cg B V2 s2 ^ 3) = t1
          generalize 13 * B * (13 + 27 * g) = t2
          generalize D.lam * c = t3
          unfold V Qq
          rw [mul_add t3, mul_sum, sum_mul, sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ D.V ^ 2 * D.u)
          linarith
  have last : D.lam * c * (Qq D.m D.G0 + D.V * (13 * B * (13 + 27 * g)))
      ≤ 6 * cg B V2 s2 ^ 2 * (D.lam * Qq D.m D.G0 + V2 * (13 * B * (13 * r ^ 2 + 27 * r * cg B V2 s2))) := by
    have hl0 := D.hl.le
    calc _ = 6 * (r * g) ^ 2 * (r ^ 2 * Qq D.m D.G0 + D.V * (13 * B * (13 * r ^ 2 + 27 * r * (r * g)))) := by rw [lc]; ring
      _ = 6 * (r * g) ^ 2 * (D.lam * Qq D.m D.G0 + D.V * (13 * B * (13 * r ^ 2 + 27 * r * (r * g)))) := by rw [rr]
      _ ≤ _ := by gcongr
  set t := (1 + a) ^ 6 * (1 + 63 * (1 + B) * D.e) with ht
  have t1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (le_add_of_nonneg_right (by positivity))
  set E2 := 27 * B * (78 * r * cg B V2 s2 ^ 3) with hE2
  set E3 := 6 * cg B V2 s2 ^ 2 * (D.lam * Qq D.m D.G0 + V2 * (13 * B * (13 * r ^ 2 + 27 * r * cg B V2 s2))) with hE3
  have es0 : 0 ≤ es B V2 s2 D.l1 := by unfold es; positivity
  have E20 : 0 ≤ E2 := by positivity
  have E30 : 0 ≤ E3 := by have := D.hl.le; positivity
  have f1 : D.bt ≤ t * D.V * D.u + es B V2 s2 D.l1 / D.V + E2 / D.V + E3 / D.V ^ 2 := by
    have e1 : D.bt = (D.lam * ∑ x, D.m x * D.om x x) / D.V ^ 2 := by unfold bt; ring
    rw [e1, div_le_iff₀ (by positivity)]
    refine (tot1.trans (add_le_add le_rfl last)).trans (le_of_eq ?_)
    have et : (1 + a) ^ 6 * (D.V * (1 + 63 * (1 + B) * D.e)) = D.V * t := by rw [ht]; ring
    rw [et]
    field_simp
    ring
  have f2 : es B V2 s2 D.l1 / D.V ≤ es B V2 s2 D.l1 / V1 := div_le_div_of_nonneg_left es0 hV1 vV1
  have f3 : E2 / D.V ≤ E2 / V1 := div_le_div_of_nonneg_left E20 hV1 vV1
  have f4 : E3 / D.V ^ 2 ≤ E3 / V1 ^ 2 := div_le_div_of_nonneg_left E30 (by positivity) (pow_le_pow_left₀ hV1.le vV1 2)
  have f5 : (t - 1) * (D.V * D.u) ≤ (t - 1) * (3 * s2 ^ 2) * V2 := by
    have : D.V * D.u ≤ V2 * (3 * s2 ^ 2) := mul_le_mul vV2 ul u0 V20
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ t - 1)
    linarith
  unfold eb
  rw [← ht, ← hE2, ← hE3]
  linarith

/-! ### Covariances -/

/-- Covariance. -/
noncomputable def cov (p q : (D.ι → ℝ) → ℝ) : ℝ := D.ev (fun χ => p χ * q χ) - D.ev p * D.ev q
/-- `U = √λ ∑ m χ²`. -/
noncomputable def U (χ : D.ι → ℝ) : ℝ := √D.lam * ∑ x, D.m x * χ x ^ 2
/-- `X = U - V Y²`. -/
noncomputable def X (χ : D.ι → ℝ) : ℝ := D.U χ - D.V * D.Y χ ^ 2

lemma tame_Y : Tame D.Y := by
  have h : Tame D.S := tame_lin D.hl' D.m
  have e : D.Y = fun χ => (√(√D.lam) / D.V) * D.S χ := by ext χ; unfold Y S; ring
  rw [e]; exact (Tame.const _).mul h

lemma tame_U : Tame D.U := by
  have h : ∀ s : Finset D.ι, Tame (fun χ : D.ι → ℝ => ∑ x ∈ s, D.m x * χ x ^ 2) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using (Tame.const 0 : Tame fun _ : D.ι → ℝ => (0:ℝ))
    | insert i s hi ih => simp only [sum_insert hi]; exact ((Tame.const _).mul (tame_npow D.hl' (.coord i) 2)).add ih
  exact (Tame.const _).mul (h univ)

lemma tame_Y2 : Tame fun χ => D.Y χ ^ 2 := tame_npow D.hl' D.tame_Y 2

lemma ev_sub {p q : (D.ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) : D.ev (fun χ => p χ - q χ) = D.ev p - D.ev q := avg_sub' D.hl' _ hp hq

/-- `X` against a function. -/
lemma cov_X {p : (D.ι → ℝ) → ℝ} (hp : Tame p) : D.cov D.X p = D.cov D.U p - D.V * D.cov (fun χ => D.Y χ ^ 2) p := by
  have e1 : D.ev (fun χ => D.X χ * p χ) = D.ev (fun χ => D.U χ * p χ) - D.V * D.ev (fun χ => D.Y χ ^ 2 * p χ) := by
    rw [← D.ev_mul, ← D.ev_sub (D.tame_U.mul hp) ((Tame.const _).mul (D.tame_Y2.mul hp))]
    congr 1; ext χ; unfold X; ring
  have e2 : D.ev D.X = D.ev D.U - D.V * D.ev (fun χ => D.Y χ ^ 2) := by
    rw [← D.ev_mul, ← D.ev_sub D.tame_U ((Tame.const _).mul D.tame_Y2)]; rfl
  unfold cov; rw [e1, e2]; ring

lemma cov_symm (p q : (D.ι → ℝ) → ℝ) : D.cov p q = D.cov q p := by
  have : D.ev (fun χ => p χ * q χ) = D.ev (fun χ => q χ * p χ) := by congr 1; ext χ; ring
  unfold cov; rw [this]; ring

lemma tame_X : Tame D.X := by
  have e : D.X = fun χ => D.U χ + (-D.V) * D.Y χ ^ 2 := by ext χ; unfold X; ring
  rw [e]; exact D.tame_U.add ((Tame.const _).mul D.tame_Y2)

/-- `Var X = Cov(X, U) - V Cov(X, Y²)`. -/
lemma var_X : D.cov D.X D.X = D.cov D.X D.U - D.V * D.cov D.X (fun χ => D.Y χ ^ 2) := by
  rw [D.cov_X D.tame_X, D.cov_symm D.U, D.cov_symm (fun χ => D.Y χ ^ 2)]

lemma cov_YY : D.cov (fun χ => D.Y χ ^ 2) (fun χ => D.Y χ ^ 2) = 2 * D.s ^ 2 - D.u := by
  have : D.ev (fun χ => D.Y χ ^ 2 * D.Y χ ^ 2) = D.ev fun χ => D.Y χ ^ 4 := by congr 1; ext χ; ring
  unfold cov u; rw [this]; unfold s; ring

/-- `Cov(U, Y²) = 2 ∑ m a² - V β`, `a = √λ V⁻¹ ∑ m G`. -/
lemma cov_UY : D.cov D.U (fun χ => D.Y χ ^ 2) = 2 * ∑ x, D.m x * (√D.lam * bar D.m D.G x / D.V) ^ 2 - D.bt := by
  have rr := D.r2
  have tS : Tame D.S := tame_lin D.hl' D.m
  have y2 : ∀ χ, D.Y χ ^ 2 = √D.lam / D.V ^ 2 * D.S χ ^ 2 := fun χ => by
    unfold Y S; rw [mul_pow, D.r4, div_pow]; ring
  have rl : √D.lam * √D.lam = D.lam := by rw [← sq]; exact rr
  have e1 : D.ev (fun χ => D.U χ * D.Y χ ^ 2)
      = ∑ x, (D.lam / D.V ^ 2 * D.m x) * (2 * bar D.m D.G x ^ 2 + D.G x x * D.T - D.om x x) := by
    have h : (fun χ => D.U χ * D.Y χ ^ 2) = fun χ => ∑ x, (D.lam / D.V ^ 2 * D.m x) * (χ x ^ 2 * D.S χ ^ 2) := by
      ext χ
      rw [y2]; unfold U
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      calc _ = (√D.lam * √D.lam) / D.V ^ 2 * D.m x * (χ x ^ 2 * D.S χ ^ 2) := by ring
        _ = _ := by rw [rl]
    rw [h, ev, avg_lin _ D.hl' _ _ (p := fun x χ => χ x ^ 2 * D.S χ ^ 2) fun x => (tame_npow D.hl' (.coord x) 2).mul (tame_npow D.hl' tS 2)]
    refine sum_congr rfl fun x _ => ?_
    have := D.om_eq x
    unfold ev at this
    rw [this]; ring
  have e2 : D.ev D.U = √D.lam * ∑ x, D.m x * D.G x x := by
    have h : D.U = fun χ => √D.lam * ∑ x, D.m x * χ x ^ 2 := rfl
    rw [h, D.ev_mul, ev, avg_lin _ D.hl' _ _ (p := fun x χ => χ x ^ 2) fun x => tame_npow D.hl' (.coord x) 2]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold G S2; congr 1; ext χ; ring
  have e3 : D.ev (fun χ => D.Y χ ^ 2) = √D.lam * (D.T / D.V ^ 2) := D.s_eq
  unfold cov bt
  rw [e1, e2, e3]
  have e4 : √D.lam * (∑ x, D.m x * D.G x x) * (√D.lam * (D.T / D.V ^ 2)) = ∑ x, D.lam / D.V ^ 2 * D.m x * (D.G x x * D.T) := by
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun x _ => ?_
    calc _ = (√D.lam * √D.lam) / D.V ^ 2 * D.m x * (D.G x x * D.T) := by ring
      _ = _ := by rw [rl]
  rw [e4, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [div_pow, mul_pow, rr]; ring

/-- Error in `Cov(X, Y²) ≥ -o(1)`. -/
noncomputable def ec (B V1 V2 s2 r q e a l1 : ℝ) : ℝ := eb B V1 V2 s2 r q e a l1 + 4 * (cg B V2 s2 / V1 + s2) * (l1 / V1)

/-- **`Cov(X, Y²) ≥ -o(1)`.** -/
theorem cov_ge (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1) (cjn : CJN (fun x => D.lam * D.m x) D.b D.K) {a : ℝ}
    (ha : |2 - D.A| ≤ a) : -ec B V1 V2 s2 (√D.lam) (D.lam * Qq D.m D.G0) D.e a D.l1 ≤ D.cov D.X fun χ => D.Y χ ^ 2 := by
  have P := D.data B0
  obtain ⟨V0, vV1, vV2, r0, sl, sr, -, -, -⟩ := D.basic B0 hV1 hs1
  obtain ⟨-, -, -, bb⟩ := D.bounds B0 k0 hV1 hs1
  have bl := D.beta_le B0 hV1 hs1 cjn ha
  have m0 : ∀ x, 0 ≤ D.m x := fun x => (D.hm x).le
  have s0 := hs1.le.trans sl
  rw [D.cov_X D.tame_Y2, D.cov_UY, D.cov_YY]
  set w : D.ι → ℝ := fun x => √D.lam * bar D.m D.G x / D.V with hw
  set M := cg B V2 s2 / V1 + s2 with hM
  have w0 : ∀ x, 0 ≤ w x := fun x => div_nonneg (mul_nonneg r0.le (P.bar0 x)) V0.le
  have s20 := s0.trans sr
  have V20 := V0.le.trans vV2
  have cg0 : 0 ≤ cg B V2 s2 := by unfold cg; positivity
  have cV : 0 ≤ cg B V2 s2 / V1 := by positivity
  have M0 : 0 ≤ M := by positivity
  have la : ∑ x, D.m x * |w x - D.s| ≤ D.l1 / D.V := by
    unfold l1; rw [sum_div]
    refine sum_le_sum fun y _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (m0 y)
    rw [le_div_iff₀ V0]
    have e : (w y - D.s) * D.V = ∑ x, D.m x * (√D.lam * D.G x y - D.s) := by
      simp only [hw, mul_sub, sum_sub_distrib, ← sum_mul]
      have e1 : ∑ x, D.m x * (√D.lam * D.G x y) = √D.lam * bar D.m D.G y := by
        unfold bar; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [e1, sub_mul, div_mul_cancel₀ _ V0.ne']; unfold V; ring
    calc |w y - D.s| * D.V = |(w y - D.s) * D.V| := by rw [abs_mul, abs_of_pos V0]
      _ ≤ _ := by
          rw [e]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
          rw [abs_mul, abs_of_nonneg (m0 x)]
  have l10 : 0 ≤ D.l1 := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (abs_nonneg _))
  have la1 : D.l1 / D.V ≤ D.l1 / V1 := div_le_div_of_nonneg_left l10 hV1 vV1
  have sqb : D.V * D.s ^ 2 - 2 * M * (D.l1 / V1) ≤ ∑ x, D.m x * w x ^ 2 := by
    have h : D.V * D.s ^ 2 - ∑ x, D.m x * w x ^ 2 ≤ 2 * M * ∑ x, D.m x * |w x - D.s| := by
      unfold V; rw [sum_mul, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have b1 : w x ≤ M := by
        have : w x ≤ cg B V2 s2 / V1 := div_le_div₀ cg0 (bb x) hV1 vV1
        linarith
      have b2 : D.s ≤ M := by linarith
      have b3 : D.s - w x ≤ |w x - D.s| := by rw [abs_sub_comm]; exact le_abs_self _
      have b4 : (D.s + w x) * (D.s - w x) ≤ (2 * M) * |w x - D.s| :=
        (mul_le_mul_of_nonneg_left b3 (add_nonneg s0 (w0 x))).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      have := mul_le_mul_of_nonneg_left b4 (m0 x)
      linarith
    have := mul_le_mul_of_nonneg_left (la.trans la1) (by positivity : 0 ≤ 2 * M)
    linarith
  unfold ec
  rw [← hM]
  linarith

end Model

/-- **Step (3) of Theorem 6, first half.**  Under the hypotheses of `steps_one_two` and the monotonicity of `|U₄|`:
`Cov(X, Y²) ≥ -ε n` and `Var X ≤ Cov(X, U) + ε n` with `ε n → 0`.  As the weight contains `exp(-κ U/2)`, `Cov(X, U) = -2 d⟨X⟩/dκ`. -/
theorem step_three_a {B κ V1 V2 s1 s2 : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1)
    (D : ℕ → Model.{u} B κ V1 V2 s1 s2) (cjn : ∀ n, CJN (fun x => (D n).lam * (D n).m x) (D n).b (D n).K)
    (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, -ε n ≤ (D n).cov (D n).X (fun χ => (D n).Y χ ^ 2)
      ∧ (D n).cov (D n).X (D n).X ≤ (D n).cov (D n).X (D n).U + ε n := by
  have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have hp := hr.prodMk_nhds (h2.prodMk_nhds h3)
  have lim : ∀ F : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) → F 0 0 0 = 0 →
      Tendsto (fun n => F (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e) atTop (𝓝 0) := fun F hF h0 => by
    have := (hF.tendsto (0, 0, 0)).comp hp
    simpa [h0, Function.comp_def] using this
  have ta := lim (fun r q e => Model.ea B V1 V2 s1 s2 r q e) (by unfold Model.ea Model.ed; fun_prop) (by simp [Model.ea, Model.ed])
  have t1 := lim (fun r q e => Model.e1' B κ V1 V2 s1 s2 r q e) (by unfold Model.e1' Model.ea Model.ed; fun_prop)
    (by simp [Model.e1', Model.ea, Model.ed])
  have bd := fun n => (D n).bounds B0 k0 hV1 hs1
  have n1 : ∀ n, 0 ≤ (D n).l1 := fun n =>
    sum_nonneg fun y _ => mul_nonneg ((D n).hm y).le (sum_nonneg fun x _ => mul_nonneg ((D n).hm x).le (abs_nonneg _))
  have L1 : Tendsto (fun n => (D n).l1) atTop (𝓝 0) := squeeze_zero n1 (fun n => (bd n).2.1) t1
  set E : ℕ → ℝ := fun n => Model.ec B V1 V2 s2 (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e
    (Model.ea B V1 V2 s1 s2 (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e) (D n).l1 with hE
  have tE : Tendsto E atTop (𝓝 0) := by
    have c : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => Model.ec B V1 V2 s2 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
      unfold Model.ec Model.eb Model.es; fun_prop
    have := (c.tendsto ((0, 0, 0), 0, 0)).comp (hp.prodMk_nhds (ta.prodMk_nhds L1))
    simpa [Function.comp_def, hE, Model.ec, Model.eb, Model.es] using this
  have key : ∀ n, -E n ≤ (D n).cov (D n).X (fun χ => (D n).Y χ ^ 2) := fun n => (D n).cov_ge B0 k0 hV1 hs1 (cjn n) (bd n).1
  refine ⟨fun n => (1 + V2) * |E n|, by simpa using (tE.abs.const_mul (1 + V2)), fun n => ?_⟩
  obtain ⟨V0, -, vV2, -⟩ := (D n).basic B0 hV1 hs1
  have k := key n
  have a1 := le_abs_self (E n)
  have a0 := abs_nonneg (E n)
  have V20 := V0.le.trans vV2
  constructor
  · nlinarith
  · rw [(D n).var_X]
    have : -(|E n|) ≤ (D n).cov (D n).X (fun χ => (D n).Y χ ^ 2) := by linarith
    have h1 := mul_le_mul_of_nonneg_left this V0.le
    have h2 := mul_le_mul_of_nonneg_right vV2 a0
    nlinarith

end DSTriviality.PhiFour
