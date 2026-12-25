module

public import DSTriviality.RowZ
public import DSTriviality.RefSph
public import DSTriviality.BridgeLight

/-!
# The reference models on the sphere, with one logarithm

The critical flat `φ⁴` model in the variables of the sphere, with the field divided by `√ζ`, `ζ` the constant of the two-point function at the scale `1/a`, satisfies all hypotheses `Ref` of the quartic law if `(l/J²) log(1/a)` is small and the
region contains a fixed ball of the chart (`ok_evZ`).  Far out the row sums are only bounded, not close to `1/2`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open DSTriviality.Spin (gV)
open GS (nphi nphi_law)

set_option maxHeartbeats 4000000

namespace FlatTriviality

/-- The unit of the field, with the constant `ζ`. -/
noncomputable def cZ (ζ : ℝ) (J : ℝ≥0) (a : ℝ) (x : Z4) : ℝ := √ζ * cS J a x

lemma cZ_pos {ζ : ℝ} (ζ0 : 0 < ζ) {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) (x : Z4) : 0 < cZ ζ J a x := mul_pos (Real.sqrt_pos.2 ζ0) (cS_pos J0 a0 x)

lemma cZ_mul {ζ : ℝ} (ζ0 : 0 < ζ) {J : ℝ≥0} (a : ℝ) (x y : Z4) : cZ ζ J a x * cZ ζ J a y = ζ * (a ^ 2 * (W (pt a x) * W (pt a y)) / J) := by
  unfold cZ
  rw [← cS_mul]
  calc _ = √ζ * √ζ * (cS J a x * cS J a y) := by ring
    _ = _ := by rw [Real.mul_self_sqrt ζ0.le]

noncomputable def JZ (ζ : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) : Matrix V V ℝ := KK (fun x y : V => fl J x.1 y.1) fun x => cZ ζ J a x.1

noncomputable def bZ (ζ mu : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) (x : V) : ℝ := mu * cZ ζ J a x.1 ^ 2

noncomputable def lZ (ζ l : ℝ) (J : ℝ≥0) : ℝ := lS l J * ζ ^ 2

lemma lZ_c {ζ : ℝ} (ζ0 : 0 < ζ) {l : ℝ} {J : ℝ≥0} (J0 : 0 < J) (a : ℝ) (x : Z4) : 4 * l * cZ ζ J a x ^ 4 = lZ ζ l J * ms a x := by
  unfold cZ lZ
  have h := lS_c (l := l) J0 a x
  have : √ζ ^ 4 = ζ ^ 2 := by
    calc √ζ ^ 4 = (√ζ ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt ζ0.le]
  rw [mul_pow, this]
  linear_combination ζ ^ 2 * h

/-- The propagator with the constant. -/
lemma S2Z {ζ : ℝ} (ζ0 : 0 < ζ) {l mu : ℝ} (hl : 0 < l) {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) (V : Finset Z4) (x y : V) :
    S2 (fun x : V => lZ ζ l J * ms a x.1) (bZ ζ mu J a V) (JZ ζ J a V) x y = Gs l mu J a V x.1 y.1 / ζ := by
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  have h := S2_V (mu := mu) (J := J) hl V x y
  unfold S2 at h
  rw [avg_rs (fun _ : V => 4 * l) (fun _ => mu) (fun x y : V => fl J x.1 y.1) (c := fun x : V => cZ ζ J a x.1) (fun x => cZ_pos ζ0 J0 a0 x.1)] at h
  have e1 : (fun x : V => 4 * l * cZ ζ J a x.1 ^ 4) = fun x : V => lZ ζ l J * ms a x.1 := by ext x; exact lZ_c ζ0 J0 a x.1
  have e : (fun χ : V → ℝ => cZ ζ J a x.1 * χ x * (cZ ζ J a y.1 * χ y)) = fun χ => (cZ ζ J a x.1 * cZ ζ J a y.1) * (χ x * χ y) := by ext χ; ring
  rw [e1, e, avg_const_mul, cZ_mul ζ0] at h
  change _ * S2 (fun x : V => lZ ζ l J * ms a x.1) (bZ ζ mu J a V) (JZ ζ J a V) x y = _ at h
  have wx := W_pos (pt a x.1); have wy := W_pos (pt a y.1)
  unfold Gs gg
  rw [← h]; field_simp

lemma JZ_nn (ζ : ℝ) (J : ℝ≥0) {a : ℝ} (a0 : 0 ≤ a) (V : Finset Z4) : EntryNonneg (JZ ζ J a V) := fun x y => by
  unfold JZ KK
  have : ∀ x : Z4, 0 ≤ cZ ζ J a x := fun x => mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg a0 (W_pos _).le) (Real.sqrt_nonneg _))
  exact mul_nonneg (fl_nonneg _ _) (mul_nonneg (this _) (this _))

lemma JZ_symm (ζ : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) : (JZ ζ J a V).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply]
  change fl J y.1 x.1 * (cZ ζ J a y.1 * cZ ζ J a x.1) = fl J x.1 y.1 * (cZ ζ J a x.1 * cZ ζ J a y.1)
  rw [show fl J y.1 x.1 = fl J x.1 y.1 from fl_symm _ _, mul_comm (cZ ζ J a y.1)]

/-- The propagator divided by its constant. -/
noncomputable def Gz (ζ l mu : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) (x y : V) : ℝ := Gs l mu J a V x.1 y.1 / ζ

/-- What `Ref` asks of the propagator, with the constant `ζ`. -/
structure OkZ (B κ V1 V2 l mu : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) (e ζ : ℝ) (ρ : V → ℝ) : Prop where
  z0 : 0 < ζ
  e0 : 0 ≤ e
  e1 : e ≤ 1
  l1 : lZ ζ l J ≤ 1
  kk : ∃ k : ℝ, 1 ≤ k ∧ 13 * k ^ 6 ≤ 13 + B ∧ (∀ x : V, ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z ≤ k) ∧
    ∀ x y : V, k ^ 4 * Propagator.cmp (fun x : V => ms a x.1) (Gz ζ l mu J a V) (Propagator.cmp (fun x : V => ms a x.1) (Gz ζ l mu J a V) (Gz ζ l mu J a V)) x y ≤ B
  row : ∀ x : V, |2 * ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z - 1| ≤ ρ x
  small : ∑ x : V, ms a x.1 * ρ x ≤ e * ∑ x : V, ms a x.1
  gap : ∀ f : V → ℝ, ∑ x : V, ms a x.1 * |f x - (∑ z : V, ms a z.1 * f z) / ∑ z : V, ms a z.1|
    ≤ κ * (∑ x : V, ms a x.1 * |f x - 2 * ∑ z : V, ms a z.1 * (Gz ζ l mu J a V x z * f z)| + ∑ x : V, ms a x.1 * (ρ x * |f x|))
  vol1 : V1 ≤ ∑ x : V, ms a x.1
  vol2 : ∑ x : V, ms a x.1 ≤ V2

/-- The reference model on the sphere, with the constant `ζ`. -/
noncomputable def mkZ {B κ V1 V2 l mu : ℝ} {J : ℝ≥0} {a : ℝ} {V : Finset Z4} {e ζ : ℝ} {ρ : V → ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (H : OkZ B κ V1 V2 l mu J a V e ζ ρ) : Ref.{0} B κ V1 V2 where
  ι := V
  m := fun x => ms a x.1
  J := JZ ζ J a V
  b := bZ ζ mu J a V
  lam := lZ ζ l J
  e := e
  hm := fun x => ms_pos a0 x.1
  hJ := JZ_nn ζ J a0.le V
  sJ := JZ_symm ζ J a V
  hl := by have : (0 : ℝ) < J := by exact_mod_cast J0
           have := H.z0
           unfold lZ lS; positivity
  hl1 := H.l1
  ρ := ρ
  e0 := H.e0
  e1 := H.e1
  k := H.kk.choose
  k1 := H.kk.choose_spec.1
  kB := H.kk.choose_spec.2.1
  up := fun x => by simp only [S2Z H.z0 hl J0 a0]; exact H.kk.choose_spec.2.2.1 x
  row := fun x => by simp only [S2Z H.z0 hl J0 a0]; exact H.row x
  small := H.small
  three := fun x y => by
    have : S2 (fun x : V => lZ ζ l J * ms a x.1) (bZ ζ mu J a V) (JZ ζ J a V) = Gz ζ l mu J a V := by ext x y; exact S2Z H.z0 hl J0 a0 V x y
    rw [this]; exact H.kk.choose_spec.2.2.2 x y
  gap := fun f => by simp only [S2Z H.z0 hl J0 a0]; exact H.gap f
  vol1 := H.vol1
  vol2 := H.vol2

/-- The law of the average in the language of the reference model: the offset is multiplied by `ζ`. -/
lemma avg_lightZ {B κ V1 V2 l b J : ℝ} (hl : 0 < l) (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) {V : Finset Z4} {e ζ : ℝ} {ρ : V → ℝ} (hJ : 0 < J.toNNReal) (H : OkZ B κ V1 V2 l (2 * b) J.toNNReal a V e ζ ρ) (A : ℝ) (f : ℝ → ℝ) :
    gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => f (avgL l J a V φ)) = (mkZ hl hJ a0 H).evY (ζ * A) f := by
  classical
  have ζ0 := H.z0
  have JJ : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
  rw [← (good_phi hl b).same.1, ← gibbsK_ev, GS.ev_avg hl, avg_rs _ _ _ (c := fun x : V => cZ ζ J.toNNReal a x.1) fun x => cZ_pos ζ0 hJ a0 x.1]
  have e1 : (fun x : V => 4 * l * cZ ζ J.toNNReal a x.1 ^ 4) = fun x : V => lZ ζ l J.toNNReal * ms a x.1 := by ext x; exact lZ_c ζ0 hJ a x.1
  have e2 : KK (Dom.res (siteK J a (2 - A)) V) (fun x : V => cZ ζ J.toNNReal a x.1) = JZ ζ J.toNNReal a V + Matrix.diagonal fun x : V => ζ * A * ms a x.1 := by
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    change siteK J a (2 - A) x.1 y.1 * (cZ ζ J.toNNReal a x.1 * cZ ζ J.toNNReal a y.1) = fl J.toNNReal x.1 y.1 * (cZ ζ J.toNNReal a x.1 * cZ ζ J.toNNReal a y.1) + _
    have nn : fl J.toNNReal x.1 y.1 = if nbr x.1 y.1 then J else 0 := by unfold fl; rw [JJ]; exact if_congr (nbr_iff _ _).symm rfl rfl
    rw [nn]
    unfold siteK
    by_cases h : x = y
    · subst h
      have : ¬ nbr x.1 x.1 := by unfold nbr; simp
      rw [ite_eq_right this, ite_eq_left rfl, ite_eq_right this, ite_eq_left rfl, cZ_mul ζ0, JJ, cf_W]
      unfold ms; field_simp; ring
    · have h' : x.1 ≠ y.1 := fun k => h (Subtype.ext k)
      rw [ite_eq_right h', ite_eq_right h, add_zero]
  rw [e1, e2]
  have e3 : ∀ χ : V → ℝ, avgL l J a V (Phi4.ext V fun x => cZ ζ J.toNNReal a x.1 * χ x) = (mkZ hl hJ a0 H).base.Y χ := fun χ => by
    have l1 : √√(lZ ζ l J.toNNReal) = √√(lamL l J) * √ζ := by
      have : lZ ζ l J.toNNReal = lamL l J * ζ ^ 2 := by unfold lZ lamL lS; rw [JJ]
      have q0 : 0 ≤ lamL l J := by unfold lamL; positivity
      rw [this, Real.sqrt_mul q0, Real.sqrt_sq ζ0.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
    have v1 : volL a V = ∑ x : V, ms a x.1 := by
      unfold volL; simp only [ms_cf]; exact (Finset.sum_coe_sort V fun x => ms a x).symm
    have s1 : ∑ x ∈ V, (a * cf a x) ^ 4 * (√J * Phi4.ext V (fun x => cZ ζ J.toNNReal a x.1 * χ x) x / (a * cf a x)) = √ζ * ∑ x : V, ms a x.1 * χ x := by
      rw [← Finset.sum_coe_sort V, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Phi4.ext_in, ms_cf]
      have := W_pos (pt a x.1)
      have := Real.sqrt_pos.2 J0
      unfold cZ cS; rw [JJ, cf_W]; field_simp
    change _ = √√(lZ ζ l J.toNNReal) * ((∑ x : V, ms a x.1 * χ x) / ∑ x : V, ms a x.1)
    unfold avgL
    rw [l1, v1, s1]; ring
  simp only [e3]
  rfl

set_option maxHeartbeats 8000000 in
/-- **All hypotheses on the reference propagator**, with an error that tends to zero, for all regions that contain a ball.  The constant `ζ` does not depend on the region. -/
theorem ok_evZ {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ B κ e₀ D S : ℝ, 0 ≤ B ∧ 0 ≤ κ ∧ 0 < e₀ ∧ 1 ≤ D ∧ 0 ≤ S ∧ ∀ η, 0 < η → η ≤ e₀ → ∃ K κ0 a₀ : ℝ, 0 < κ0 ∧ 0 < a₀ ∧ ∀ {l mu a : ℝ}, 0 < l → 0 < a → a ≤ a₀ →
      l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + 1 / a)) ≤ κ0 →
      ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ D ∧ (∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(Gs l mu (Jc (nphi l mu)) a V x z / ζ) ^ 3 ≤ S) ∧
        ∀ V : Finset Z4, (∀ x : Z4, a * nrm x ≤ K → x ∈ V) → ∃ ρ : V → ℝ, OkZ B κ (I4 / 2) (I4 + 1) l mu (Jc (nphi l mu)) a V (2 * η) ζ ρ := by
  have I0 := I4_pos
  obtain ⟨D, D1, hprof⟩ := prof one_pos I
  obtain ⟨S, aS, S0, aS0, aS1, hS⟩ := pow_sumZ D1
  obtain ⟨c, c0, hlow⟩ := lowZ D1
  set v := I4 / 2 with hv
  have v0 : 0 < v := half_pos I0
  -- far out, the rows are bounded
  set k := S + I4 + 1 with hk
  have k1 : 1 ≤ k := by linarith
  refine ⟨13 * k ^ 6 + k ^ 4 * S ^ 2, 2 * (2 + 6 * c * (I4 + 1) + 3 * (2 * k)) / (c * v), min (1 / 4) (c * v / 4), D, S, by positivity, by positivity, by positivity, D1, S0, fun η η0 hη => ?_⟩
  have η4 : η ≤ 1 / 4 := hη.trans (min_le_left _ _)
  have ηc : η ≤ c * v / 4 := hη.trans (min_le_right _ _)
  set η2 := min (η * I4 / (8 * k)) (min 1 (I4 / 2)) with hη2
  have η20 : 0 < η2 := by positivity
  have e1 : k * η2 ≤ η * I4 / 8 := by
    have := mul_le_mul_of_nonneg_left (min_le_left _ _ : η2 ≤ η * I4 / (8 * k)) (by linarith : 0 ≤ k)
    refine this.trans (le_of_eq ?_); field_simp
  have e2 : η2 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η2 ≤ I4 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R, a1, R0, a10, a11, hvol⟩ := vol_ev η20
  have wW : ∀ T : ℝ, ∀ a : ℝ, 0 < a → ∀ x : Z4, a * nrm x ≤ T → 2 / (1 + 4 * T ^ 2) ≤ W (pt a x) := fun T a a0 x hx => by
    rw [W_sq2]
    refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg a) (sq2_nn x); linarith) ?_
    have : a ^ 2 * sq2 x ≤ 4 * T ^ 2 := by
      calc _ ≤ a ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg a)
        _ = 4 * (a * nrm x) ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  obtain ⟨K1, ρ1, RK1, ρ10, ρ11, hc1⟩ := cmpZ D1 R0.le (mul_pos η0 (by positivity : 0 < 2 / (1 + 4 * R ^ 2)))
  obtain ⟨K2, K28, hl2⟩ := hlow R R0.le
  set ρ := min ρ1 1 with hρ
  have ρ0 : 0 < ρ := lt_min ρ10 one_pos
  have ρ1' : ρ ≤ 1 := min_le_right _ _
  obtain ⟨θ1, b1, θ10, b10, b11, hc1⟩ := hc1 ρ ρ0 (min_le_left _ _)
  obtain ⟨θ2, θ20, hl2⟩ := hl2 ρ ρ0 ρ1'
  set θ := min 1 (min θ1 θ2) with hθ
  have θ0 : 0 < θ := by positivity
  have t1 : θ ≤ θ1 := (min_le_right _ _).trans (min_le_left _ _)
  have t2 : θ ≤ θ2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κF, κF0, hF⟩ := fac_uni I θ0 (min_le_left _ _) (by linarith : 1 ≤ K2)
  have Q1 : 1 ≤ 2 / ρ := by rw [le_div_iff₀ ρ0]; linarith
  obtain ⟨κP, κP0, hP⟩ := hprof (2 / ρ) Q1
  refine ⟨max R (max K1 K2), min κF (min κP (1 / (4 * D ^ 2))), min (min aS a1) (min (ρ / 2) b1), by positivity, by positivity, ?_⟩
  intro l mu a hl a0 ha hκ
  have ha1 := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha2 := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha3 := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha4 := (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
  have a1' : a ≤ 1 := ha1.trans aS1
  have hkF := hκ.trans (min_le_left _ _)
  have hkP := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hkD := (hκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  -- the scales
  set j := ⌊1 / a⌋₊ with hj
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊ρ / a⌋₊ := ⟨_, rfl⟩
  have jl : (j : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have aj : a * j ≤ 1 := by rw [le_div_iff₀ a0] at jl; linarith
  have aρ : 2 ≤ ρ / a := by rw [le_div_iff₀ a0]; linarith
  have rl : (r : ℝ) ≤ ρ / a := by rw [hr]; exact Nat.floor_le (by positivity)
  have ru : ρ / a / 2 ≤ r := by have := Nat.lt_floor_add_one (ρ / a); rw [← hr] at this; linarith
  have r0' : (0 : ℝ) < r := by linarith
  have r0 : 0 < r := by exact_mod_cast r0'
  have ar : a * r ≤ ρ := by rw [le_div_iff₀ a0] at rl; linarith
  have rj : r ≤ j := by rw [hr, hj]; exact Nat.floor_le_floor (by gcongr)
  have jQ : (j : ℝ) ≤ 2 / ρ * r := by
    calc _ ≤ 1 / a := jl
      _ = 2 / ρ * (ρ / a / 2) := by field_simp
      _ ≤ _ := by gcongr
  have q0 : 0 < l / (J : ℝ) ^ 2 := by positivity
  have hsm : l / (J : ℝ) ^ 2 * (1 + Real.log (1 + j)) ≤ κP := by
    refine le_trans ?_ hkP
    have : Real.log (1 + (j : ℝ)) ≤ Real.log (1 + 1 / a) := Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) q0.le
  obtain ⟨ζ0, ζD, P⟩ := hP hl r0 rj jQ hsm
  have Fa := hF hl a0 hkF
  rw [← hJ] at ζ0 ζD P Fa
  set ζ := zt l mu J r with hζ
  have Fr := Fa r r0 (by linarith)
  have pw := fun (V : Finset Z4) (x : Z4) => hS hl ζ0 a0 ha1 aj P V x
  refine ⟨ζ, ζ0, ζD, pw, fun V reg => ?_⟩
  have regR : ∀ x : Z4, a * nrm x ≤ R → x ∈ V := fun x hx => reg x (hx.trans (le_max_left _ _))
  have reg1 : ∀ x : Z4, a * nrm x ≤ K1 → x ∈ V := fun x hx => reg x (hx.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have reg2 : ∀ x : Z4, a * nrm x ≤ K2 → x ∈ V := fun x hx => reg x (hx.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have up1 := hc1 hl J0 a0 ha4 hr aj (Fc_mono t1 Fr) ζ0 P reg1
  have low := hl2 hl a0 ha3 hr aj (fun n n0 hn => Fc_mono t2 (Fa n n0 hn)) P reg2
  classical
  -- the rows
  have rows : ∀ x : V, 2 * ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z = Ug l mu J V (hW a) x.1 / ζ / W (pt a x.1) := fun x => by
    have h := row_eq (l := l) (mu := mu) (J := J) a0 V x.1
    have : ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z = (∑ z ∈ V, ms a z * Gs l mu J a V x.1 z) / ζ := by
      rw [← Finset.sum_coe_sort V, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by unfold Gz; ring
    rw [this, ← mul_div_assoc, h]; ring
  have inn : ∀ x : V, a * nrm x.1 ≤ R → |2 * ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z - 1| ≤ η := fun x hx => by
    have h := up1 x.1 hx
    have Wx := W_pos (pt a x.1)
    rw [rows, div_sub_one Wx.ne', abs_div, abs_of_pos Wx, div_le_iff₀ Wx]
    exact h.trans (mul_le_mul_of_nonneg_left (wW R a a0 x.1 hx) η0.le)
  have g0' : ∀ x y : V, 0 ≤ Gz ζ l mu J a V x y := fun x y => div_nonneg (Gs_nn hl a V _ _) ζ0.le
  have gs' : ∀ x y : V, Gz ζ l mu J a V x y = Gz ζ l mu J a V y x := fun x y => by unfold Gz; rw [Gs_symm a V]
  have nnr : ∀ x : V, 0 ≤ ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z := fun x => Finset.sum_nonneg fun z _ => mul_nonneg (ms_pos a0 _).le (g0' x z)
  -- the volumes
  have M : ∑ x : V, ms a x.1 = ∑ x ∈ V, ms a x := Finset.sum_coe_sort V fun x => ms a x
  have M1 : ∑ x : V, ms a x.1 ≤ I4 + η2 := M ▸ (hvol a a0 ha2 V).1
  have M2 : I4 - η2 ≤ ∑ x : V, ms a x.1 := M ▸ (hvol a a0 ha2 V).2 regR
  have upk : ∀ x : V, ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z ≤ k := fun x => by
    have h : ∑ z : V, ms a z.1 * √(Gz ζ l mu J a V x z) ^ 3 ≤ S := by
      unfold Gz; rw [Finset.sum_coe_sort V fun z => ms a z * √(Gs l mu J a V x.1 z / ζ) ^ 3]; exact pw V x.1
    calc _ ≤ ∑ z : V, (ms a z.1 * √(Gz ζ l mu J a V x z) ^ 3 + ms a z.1) := Finset.sum_le_sum fun z _ => by
          have q0 := Real.sqrt_nonneg (Gz ζ l mu J a V x z)
          have qq := Real.sq_sqrt (g0' x z)
          set q := √(Gz ζ l mu J a V x z)
          have : q ^ 2 ≤ q ^ 3 + 1 := by nlinarith [mul_nonneg (add_nonneg q0 zero_le_one) (sq_nonneg (q - 1)), sq_nonneg (q - 1)]
          rw [← qq]
          have := mul_le_mul_of_nonneg_left this (ms_pos a0 z.1).le
          linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  set A : Finset V := Finset.univ.filter fun x : V => a * nrm x.1 ≤ R with hA
  have MA : I4 - η2 ≤ ∑ x ∈ A, ms a x.1 := by
    have h := (hvol a a0 ha2 (V.filter fun x => a * nrm x ≤ R)).2 fun x hx => Finset.mem_filter.2 ⟨regR x hx, hx⟩
    refine h.trans (le_of_eq ?_)
    rw [hA, Finset.sum_filter, Finset.sum_filter, Finset.sum_coe_sort V fun x => if a * nrm x ≤ R then ms a x else 0]
  have out : ∑ x ∈ Finset.univ.filter (fun x : V => ¬ a * nrm x.1 ≤ R), ms a x.1 ≤ 2 * η2 := by
    have s := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun x : V => a * nrm x.1 ≤ R) fun x => ms a x.1
    rw [← hA] at s
    linarith
  set σ : V → ℝ := fun x => if a * nrm x.1 ≤ R then η else 2 * k with hσ
  have row : ∀ x : V, |2 * ∑ z : V, ms a z.1 * Gz ζ l mu J a V x z - 1| ≤ σ x := fun x => by
    simp only [hσ]
    split_ifs with h
    · exact inn x h
    · have := upk x; have := nnr x
      rw [abs_le]; constructor <;> linarith
  have sm : ∑ x : V, ms a x.1 * σ x ≤ 2 * η * ∑ x : V, ms a x.1 := by
    have : ∑ x : V, ms a x.1 * σ x ≤ ∑ x : V, (η * ms a x.1 + 2 * k * if ¬ a * nrm x.1 ≤ R then ms a x.1 else 0) := Finset.sum_le_sum fun x _ => by
      have p := (ms_pos a0 x.1).le
      simp only [hσ]
      by_cases h : a * nrm x.1 ≤ R
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]; linarith
      · rw [ite_eq_right h, ite_eq_left h]; have := mul_nonneg η0.le p; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter] at this
    have o := mul_le_mul_of_nonneg_left out (by linarith : 0 ≤ 2 * k)
    have m : η * (I4 / 2) ≤ η * ∑ x : V, ms a x.1 := mul_le_mul_of_nonneg_left (by linarith) η0.le
    linarith
  refine ⟨σ, ζ0, by positivity, by linarith, ?_, ⟨k, k1, ?_, upk, fun x y => ?_⟩, row, sm, ?_, by linarith, by linarith⟩
  · have L0 : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have k1 : l / (J : ℝ) ^ 2 ≤ 1 / (4 * D ^ 2) := (le_mul_of_one_le_right q0.le (by linarith)).trans hkD
    unfold lZ lS
    calc _ = 4 * (l / (J : ℝ) ^ 2 * ζ ^ 2) := by ring
      _ ≤ 4 * (1 / (4 * D ^ 2) * D ^ 2) := by gcongr
      _ = _ := by field_simp
  · have : 0 ≤ k ^ 4 * S ^ 2 := by positivity
    linarith
  · refine (mul_le_mul_of_nonneg_left (three_fin (m := fun x : V => ms a x.1) (G := Gz ζ l mu J a V) (fun x => (ms_pos a0 x.1).le) g0' gs' S0 (fun x => ?_) x y) (by positivity : 0 ≤ k ^ 4)).trans (le_add_of_nonneg_left (by positivity))
    unfold Gz
    rw [Finset.sum_coe_sort V fun z => ms a z * √(Gs l mu J a V x.1 z / ζ) ^ 3]
    exact pw V x.1
  · refine gap_finQ (q := 2 * k) (by linarith) (m := fun x : V => ms a x.1) (G := Gz ζ l mu J a V) (ρ := σ) (A := A) (e := 2 * η) (c := c) (v := v) (V2 := I4 + 1) (fun x => ms_pos a0 x.1) g0' gs' c0 v0 (by positivity : 0 ≤ 2 * η) (fun x => ?_) row sm (fun x => ?_) (fun x hx => ?_) (fun x hx z hz => ?_) (by linarith) (by linarith) (by linarith)
    · split_ifs with h
      · have := (abs_le.1 (inn x (Finset.mem_filter.1 h).2)).2; linarith
      · have := upk x; linarith
    · simp only [hσ]; split_ifs <;> linarith
    · have : ¬ a * nrm x.1 ≤ R := fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp only [hσ]; rw [ite_eq_right this]; linarith
    · have h := low x.1 z.1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hz).2
      have := g0' x z
      change c ≤ Gz ζ l mu J a V x z at h
      linarith

/-- The diagonal sums of the bubble for the reference model: the constant cancels against the coupling. -/
lemma Qq_leZ {B κ V1 V2 l mu C : ℝ} {J : ℝ≥0} {a : ℝ} {V : Finset Z4} {N : ℕ} {e ζ : ℝ} {ρ : V → ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (a1 : a ≤ 1) (H : OkZ B κ V1 V2 l mu J a V e ζ ρ) (I : IR l mu J C) (hN : 1 ≤ N) (hV : V ⊆ zb N) :
    0 ≤ Qq (mkZ hl J0 a0 H).m (mkZ hl J0 a0 H).G0 ∧ (mkZ hl J0 a0 H).lam * Qq (mkZ hl J0 a0 H).m (mkZ hl J0 a0 H).G0 ≤ lS l J * (V2 * (2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N)))) ∧
    0 ≤ Q2 (mkZ hl J0 a0 H).m (mkZ hl J0 a0 H).G0 ∧ (mkZ hl J0 a0 H).lam ^ 2 * Q2 (mkZ hl J0 a0 H).m (mkZ hl J0 a0 H).G0 ≤ lS l J ^ 2 * (V2 * (2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N))) ^ 2) := by
  have ζ0 := H.z0
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  have e : (mkZ hl J0 a0 H).G0 = Gz ζ l mu J a V := by ext x y; exact S2Z ζ0 hl J0 a0 V x y
  rw [e]
  set X := 2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N)) with hX
  have L0 : 0 ≤ Real.log (1 + 2 * N) := Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                                            linarith)
  have X0 : 0 ≤ X := by positivity
  have l0 : 0 ≤ lS l J := by unfold lS; positivity
  have m0 : ∀ w : V, 0 ≤ ms a w.1 := fun w => (ms_pos a0 _).le
  have g0 : ∀ x y : V, 0 ≤ Gz ζ l mu J a V x y := fun x y => div_nonneg (Gs_nn hl a V _ _) ζ0.le
  have b0 : ∀ w : V, 0 ≤ Propagator.cmp (fun x : V => ms a x.1) (Gz ζ l mu J a V) (Gz ζ l mu J a V) w w := fun w =>
    Finset.sum_nonneg fun z _ => mul_nonneg (m0 _) (mul_nonneg (g0 _ _) (g0 _ _))
  have b1 : ∀ w : V, Propagator.cmp (fun x : V => ms a x.1) (Gz ζ l mu J a V) (Gz ζ l mu J a V) w w ≤ X / ζ ^ 2 := fun w => by
    have : Propagator.cmp (fun x : V => ms a x.1) (Gz ζ l mu J a V) (Gz ζ l mu J a V) w w = (∑ z ∈ V, ms a z * (Gs l mu J a V w.1 z * Gs l mu J a V z w.1)) / ζ ^ 2 := by
      unfold Propagator.cmp Gz
      rw [← Finset.sum_coe_sort V, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (bub_sum hl I a0 a1 hN hV w.2) (by positivity)
  have v := H.vol2
  have Xz : 0 ≤ X / ζ ^ 2 := by positivity
  have n1 : 0 ≤ Qq (mkZ hl J0 a0 H).m (Gz ζ l mu J a V) := Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (b0 w)
  have n2 : 0 ≤ Q2 (mkZ hl J0 a0 H).m (Gz ζ l mu J a V) := Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (sq_nonneg _)
  have q1 : Qq (mkZ hl J0 a0 H).m (Gz ζ l mu J a V) ≤ V2 * (X / ζ ^ 2) := by
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (b1 w) (m0 w)).trans ?_
    exact (le_of_eq (Finset.sum_mul (Finset.univ : Finset V) (fun w => ms a w.1) (X / ζ ^ 2)).symm).trans (mul_le_mul_of_nonneg_right v Xz)
  have q2 : Q2 (mkZ hl J0 a0 H).m (Gz ζ l mu J a V) ≤ V2 * (X / ζ ^ 2) ^ 2 := by
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b0 w) (b1 w) 2) (m0 w)).trans ?_
    exact (le_of_eq (Finset.sum_mul (Finset.univ : Finset V) (fun w => ms a w.1) ((X / ζ ^ 2) ^ 2)).symm).trans (mul_le_mul_of_nonneg_right v (sq_nonneg _))
  have le : (mkZ hl J0 a0 H).lam = lS l J * ζ ^ 2 := rfl
  have l0' : 0 ≤ lS l J * ζ ^ 2 := by positivity
  refine ⟨n1, ?_, n2, ?_⟩
  · rw [le]
    calc _ ≤ lS l J * ζ ^ 2 * (V2 * (X / ζ ^ 2)) := mul_le_mul_of_nonneg_left q1 l0'
      _ = _ := by field_simp
  · rw [le]
    calc _ ≤ (lS l J * ζ ^ 2) ^ 2 * (V2 * (X / ζ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left q2 (sq_nonneg _)
      _ = _ := by field_simp

end FlatTriviality
