module

public import DSTriviality.Cjn
public import DSTriviality.GapFin
public import DSTriviality.SphRow
public import DSTriviality.QuarticBare

/-!
# The reference models on the sphere

The critical flat `φ⁴` model at a small coupling, in the variables of the sphere, satisfies all hypotheses `Ref` of the quartic law (`ok_ev`).  The constants do not depend on the model, and the error tends to zero.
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

local notation "E4" => Fin 4 → ℝ

/-- The unit of the field at a site: `φ = aW χ/√J`. -/
noncomputable def cS (J : ℝ≥0) (a : ℝ) (x : Z4) : ℝ := a * W (pt a x) / √(J : ℝ)

lemma cS_pos {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) (x : Z4) : 0 < cS J a x := div_pos (mul_pos a0 (W_pos _)) (Real.sqrt_pos.2 (by exact_mod_cast J0))

lemma cS_mul {J : ℝ≥0} (a : ℝ) (x y : Z4) : cS J a x * cS J a y = a ^ 2 * (W (pt a x) * W (pt a y)) / J := by
  unfold cS
  rw [div_mul_div_comm, Real.mul_self_sqrt (NNReal.coe_nonneg J)]; ring

/-- The couplings on the sphere. -/
noncomputable def JS (J : ℝ≥0) (a : ℝ) (V : Finset Z4) : Matrix V V ℝ := KK (fun x y : V => fl J x.1 y.1) fun x => cS J a x.1

/-- The masses on the sphere. -/
noncomputable def bS (mu : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) (x : V) : ℝ := mu * cS J a x.1 ^ 2

/-- The coupling on the sphere. -/
noncomputable def lS (l : ℝ) (J : ℝ≥0) : ℝ := 4 * l / (J : ℝ) ^ 2

lemma lS_c {l : ℝ} {J : ℝ≥0} (J0 : 0 < J) (a : ℝ) (x : Z4) : 4 * l * cS J a x ^ 4 = lS l J * ms a x := by
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  have : cS J a x ^ 4 = (cS J a x * cS J a x) ^ 2 := by ring
  rw [this, cS_mul]; unfold lS ms; field_simp

lemma avgS {l mu : ℝ} {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) (V : Finset Z4) (f : (V → ℝ) → ℝ) :
    avg (fun _ => 4 * l) (fun _ => mu) (fun x y : V => fl J x.1 y.1) f = avg (fun x : V => lS l J * ms a x.1) (bS mu J a V) (JS J a V) fun χ => f fun x => cS J a x.1 * χ x := by
  have h := avg_rs (fun _ : V => 4 * l) (fun _ => mu) (fun x y : V => fl J x.1 y.1) (c := fun x : V => cS J a x.1) (fun x => cS_pos J0 a0 x.1) f
  have e : (fun x : V => 4 * l * cS J a x.1 ^ 4) = fun x : V => lS l J * ms a x.1 := by ext x; exact lS_c J0 a x.1
  rw [e] at h
  exact h

/-- The propagator of the model on the sphere. -/
lemma S2S {l mu : ℝ} (hl : 0 < l) {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) (V : Finset Z4) (x y : V) :
    S2 (fun x : V => lS l J * ms a x.1) (bS mu J a V) (JS J a V) x y = Gs l mu J a V x.1 y.1 := by
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  have h := S2_V (mu := mu) (J := J) hl V x y
  unfold S2 at h
  rw [avgS J0 a0] at h
  have e : (fun χ : V → ℝ => cS J a x.1 * χ x * (cS J a y.1 * χ y)) = fun χ => (cS J a x.1 * cS J a y.1) * (χ x * χ y) := by ext χ; ring
  rw [e, avg_const_mul, cS_mul] at h
  have wx := W_pos (pt a x.1); have wy := W_pos (pt a y.1)
  unfold S2 Gs gg
  rw [← h]; field_simp

lemma JS_nn (J : ℝ≥0) {a : ℝ} (a0 : 0 ≤ a) (V : Finset Z4) : EntryNonneg (JS J a V) := fun x y => by
  unfold JS KK
  have : ∀ x : Z4, 0 ≤ cS J a x := fun x => div_nonneg (mul_nonneg a0 (W_pos _).le) (Real.sqrt_nonneg _)
  exact mul_nonneg (fl_nonneg _ _) (mul_nonneg (this _) (this _))

lemma JS_symm (J : ℝ≥0) (a : ℝ) (V : Finset Z4) : (JS J a V).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply]
  change fl J y.1 x.1 * (cS J a y.1 * cS J a x.1) = fl J x.1 y.1 * (cS J a x.1 * cS J a y.1)
  rw [show fl J y.1 x.1 = fl J x.1 y.1 from fl_symm _ _, mul_comm (cS J a y.1)]

/-- What `Ref` asks of the propagator. -/
structure Ok (B κ V1 V2 l mu : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) (e : ℝ) (ρ : V → ℝ) : Prop where
  e0 : 0 ≤ e
  e1 : e ≤ 1
  l1 : lS l J ≤ 1
  b0 : 0 ≤ B
  up : ∀ x : V, ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 ≤ (1 + e) / 2
  row : ∀ x : V, |2 * ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 - 1| ≤ ρ x
  small : ∑ x : V, ms a x.1 * ρ x ≤ e * ∑ x : V, ms a x.1
  three : ∀ x y : V, Propagator.cmp (fun x : V => ms a x.1) (fun x y => Gs l mu J a V x.1 y.1) (Propagator.cmp (fun x : V => ms a x.1) (fun x y => Gs l mu J a V x.1 y.1) (fun x y => Gs l mu J a V x.1 y.1)) x y ≤ B
  gap : ∀ f : V → ℝ, ∑ x : V, ms a x.1 * |f x - (∑ z : V, ms a z.1 * f z) / ∑ z : V, ms a z.1|
    ≤ κ * (∑ x : V, ms a x.1 * |f x - 2 * ∑ z : V, ms a z.1 * (Gs l mu J a V x.1 z.1 * f z)| + ∑ x : V, ms a x.1 * (ρ x * |f x|))
  vol1 : V1 ≤ ∑ x : V, ms a x.1
  vol2 : ∑ x : V, ms a x.1 ≤ V2

/-- The reference model on the sphere. -/
noncomputable def mkRef {B κ V1 V2 l mu : ℝ} {J : ℝ≥0} {a : ℝ} {V : Finset Z4} {e : ℝ} {ρ : V → ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (H : Ok B κ V1 V2 l mu J a V e ρ) : Ref.{0} B κ V1 V2 where
  ι := V
  m := fun x => ms a x.1
  J := JS J a V
  b := bS mu J a V
  lam := lS l J
  e := e
  hm := fun x => ms_pos a0 x.1
  hJ := JS_nn J a0.le V
  sJ := JS_symm J a V
  hl := by have : (0 : ℝ) < J := by exact_mod_cast J0
           unfold lS; positivity
  hl1 := H.l1
  ρ := ρ
  e0 := H.e0
  e1 := H.e1
  k := 1
  k1 := le_rfl
  kB := by have := H.b0; linarith
  up := fun x => by simp only [S2S hl J0 a0]; exact (H.up x).trans (by linarith [H.e1])
  row := fun x => by simp only [S2S hl J0 a0]; exact H.row x
  small := H.small
  three := fun x y => by
    rw [one_pow, one_mul]
    have : S2 (fun x : V => lS l J * ms a x.1) (bS mu J a V) (JS J a V) = fun x y => Gs l mu J a V x.1 y.1 := by ext x y; exact S2S hl J0 a0 V x y
    rw [this]; exact H.three x y
  gap := fun f => by simp only [S2S hl J0 a0]; exact H.gap f
  vol1 := H.vol1
  vol2 := H.vol2

/-- The threefold product from the sums of the powers `3/2`. -/
lemma three_fin {ι : Type} [Fintype ι] {m : ι → ℝ} (m0 : ∀ x, 0 ≤ m x) {G : ι → ι → ℝ} (g0 : ∀ x y, 0 ≤ G x y) (gs : ∀ x y, G x y = G y x) {S : ℝ} (S0 : 0 ≤ S) (h : ∀ x, ∑ z, m z * √(G x z) ^ 3 ≤ S) (x y : ι) :
    Propagator.cmp m G (Propagator.cmp m G G) x y ≤ S ^ 2 := by
  set q : ι → ι → ℝ := fun x y => √(G x y) with hq
  have q0 : ∀ x y, 0 ≤ q x y := fun x y => Real.sqrt_nonneg _
  have qq : ∀ x y, G x y = q x y ^ 2 := fun x y => (Real.sq_sqrt (g0 x y)).symm
  have h' : ∀ y, ∑ w, m w * q w y ^ 3 ≤ S := fun y => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (h y)
    simp only [hq]; rw [gs]
  have am : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u ^ 2 * (v ^ 2 * w ^ 2) ≤ (u ^ 3 * v ^ 3 + v ^ 3 * w ^ 3 + u ^ 3 * w ^ 3) / 3 := fun u v w hu hv hw => by
    have k : ∀ A B C : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C → A * B * C ≤ (A ^ 3 + B ^ 3 + C ^ 3) / 3 := fun A B C hA hB hC => by
      nlinarith [mul_nonneg (add_nonneg (add_nonneg hA hB) hC) (add_nonneg (add_nonneg (sq_nonneg (A - B)) (sq_nonneg (B - C))) (sq_nonneg (A - C)))]
    have := k (u * v) (v * w) (u * w) (mul_nonneg hu hv) (mul_nonneg hv hw) (mul_nonneg hu hw)
    calc _ = u * v * (v * w) * (u * w) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have s1 : ∑ z, ∑ w, m z * m w * (q x z ^ 3 * q z w ^ 3) ≤ S ^ 2 := by
    calc _ = ∑ z, m z * q x z ^ 3 * ∑ w, m w * q z w ^ 3 := Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ z, m z * q x z ^ 3 * S := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (mul_nonneg (m0 z) (pow_nonneg (q0 _ _) 3))
      _ = (∑ z, m z * q x z ^ 3) * S := by rw [Finset.sum_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right (h x) S0
      _ = _ := by ring
  have s2 : ∑ z, ∑ w, m z * m w * (q z w ^ 3 * q w y ^ 3) ≤ S ^ 2 := by
    rw [Finset.sum_comm]
    calc _ = ∑ w, m w * q w y ^ 3 * ∑ z, m z * q z w ^ 3 := Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ w, m w * q w y ^ 3 * S := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h' z) (mul_nonneg (m0 z) (pow_nonneg (q0 _ _) 3))
      _ = (∑ w, m w * q w y ^ 3) * S := by rw [Finset.sum_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right (h' y) S0
      _ = _ := by ring
  have s3 : ∑ z, ∑ w, m z * m w * (q x z ^ 3 * q w y ^ 3) ≤ S ^ 2 := by
    calc _ = (∑ z, m z * q x z ^ 3) * ∑ w, m w * q w y ^ 3 := by
          rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
      _ ≤ S * S := mul_le_mul (h x) (h' y) (Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (pow_nonneg (q0 _ _) 3)) S0
      _ = _ := by ring
  calc Propagator.cmp m G (Propagator.cmp m G G) x y = ∑ z, ∑ w, m z * m w * (q x z ^ 2 * (q z w ^ 2 * q w y ^ 2)) := by
        unfold Propagator.cmp
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [← qq, ← qq, ← qq]; ring
    _ ≤ ∑ z, ∑ w, m z * m w * ((q x z ^ 3 * q z w ^ 3 + q z w ^ 3 * q w y ^ 3 + q x z ^ 3 * q w y ^ 3) / 3) := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (am _ _ _ (q0 _ _) (q0 _ _) (q0 _ _)) (mul_nonneg (m0 z) (m0 w))
    _ = (∑ z, ∑ w, m z * m w * (q x z ^ 3 * q z w ^ 3) + ∑ z, ∑ w, m z * m w * (q z w ^ 3 * q w y ^ 3) + ∑ z, ∑ w, m z * m w * (q x z ^ 3 * q w y ^ 3)) / 3 := by
        simp only [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
    _ ≤ _ := by linarith

/-- The volume of the sphere. -/
noncomputable def I4 : ℝ := ∫ x : E4, W x ^ 4

lemma I4_pos : 0 < I4 := by
  have i : Integrable fun x : E4 => W x ^ 4 := g_int (W_cont.pow 4) (by norm_num) (W_dec' 4)
  refine (integral_pos_iff_support_of_nonneg (fun x => (pow_pos (W_pos x) 4).le) i).2 ?_
  have : Function.support (fun x : E4 => W x ^ 4) = Set.univ := Set.eq_univ_of_forall fun x => (pow_pos (W_pos x) 4).ne'
  rw [this]; simp

/-- The volume of the lattice tends to the volume of the sphere. -/
lemma vol_ev {η : ℝ} (η0 : 0 < η) : ∃ R a₀ : ℝ, 0 < R ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ s : Finset Z4, ∑ x ∈ s, ms a x ≤ I4 + η ∧ ((∀ x : Z4, a * nrm x ≤ R → x ∈ s) → I4 - η ≤ ∑ x ∈ s, ms a x) := by
  obtain ⟨a1, a10, a11, h1⟩ := sum_up (g := fun x => W x ^ 4) (W_cont.pow 4) (by norm_num) (W_dec' 4) (fun x => (pow_pos (W_pos x) 4).le) η0
  obtain ⟨a2, R, a20, a21, R0, h2⟩ := ball_riem (g := fun x => W x ^ 4) (W_cont.pow 4) (by norm_num) (W_dec' 4) (fun x => (pow_pos (W_pos x) 4).le) η0
  refine ⟨R, min a1 a2, R0, lt_min a10 a20, (min_le_left _ _).trans a11, fun a a0 ha s => ?_⟩
  have e : ∑ x ∈ s, ms a x = a ^ 4 * ∑ x ∈ s, W (pt a x) ^ 4 := by rw [Finset.mul_sum]; rfl
  rw [e]
  exact ⟨h1 a a0 (ha.trans (min_le_left _ _)) s, h2 a a0 (ha.trans (min_le_right _ _)) s⟩

/-- **All hypotheses on the reference propagator**, with an error that tends to zero. -/
theorem ok_ev1 {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ B κ e₀ : ℝ, 0 ≤ B ∧ 0 ≤ κ ∧ 0 < e₀ ∧ ∀ η, 0 < η → η ≤ e₀ → ∃ K κ0 a₀ : ℝ, 0 < κ0 ∧ 0 < a₀ ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {N : ℕ}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 2 * N)) ^ 3 ≤ κ0 → V ⊆ zb N → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) → ∃ ρ : V → ℝ, (∀ x, ρ x ≤ 1) ∧ Ok B κ (I4 / 2) (I4 + 1) l mu (Jc (nphi l mu)) a V (2 * η) ρ := by
  have I0 := I4_pos
  obtain ⟨S, aS, S0, aS0, aS1, hS⟩ := pow_sum (C := C)
  set v := I4 / 2 with hv
  have v0 : 0 < v := half_pos I0
  set c : ℝ := 1 / 512 with hc
  have c0 : 0 < c := by norm_num
  refine ⟨S ^ 2, 2 * (2 + 6 * c * (I4 + 1)) / (c * v), min (1 / 4) (c * v / 4), by positivity, by positivity, by positivity, fun η η0 hη => ?_⟩
  have η4 : η ≤ 1 / 4 := hη.trans (min_le_left _ _)
  have ηc : η ≤ c * v / 4 := hη.trans (min_le_right _ _)
  set η2 := min (η * I4 / 4) (min 1 (I4 / 2)) with hη2
  have η20 : 0 < η2 := by positivity
  have e1 : η2 ≤ η * I4 / 4 := min_le_left _ _
  have e2 : η2 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η2 ≤ I4 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R1, a1, R10, a10, a11, hvol⟩ := vol_ev η20
  obtain ⟨R2, κ2, a2, R21, κ20, a20, a21, hup⟩ := up_far I η0 (by linarith)
  set R := max R1 R2 with hR
  have R0 : 0 < R := lt_max_of_lt_left R10
  set w := 2 / (1 + 4 * R ^ 2) with hw
  have w0 : 0 < w := by positivity
  obtain ⟨K3, κ3, a3, RK3, κ30, a30, a31, hcmp⟩ := flat_cmp3 I R0.le (mul_pos η0 w0)
  obtain ⟨K4, κ4, a4, K40, κ40, a40, a41, hlow⟩ := low_far I R0.le
  refine ⟨max (max R 2) (max K3 K4), min (min κ2 κ3) (min κ4 ((1 / 4) ^ 2)), min (min aS a1) (min a2 (min a3 a4)), by positivity, by positivity, ?_⟩
  intro l mu a V N hl a0 ha hκ hV reg
  have ha1 := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha2 := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha3 := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha4 := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha5 := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have a1' : a ≤ 1 := ha1.trans aS1
  have hk2 := (hκ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hk3 := (hκ.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hk4 := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hk5 := (hκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have regR : ∀ x : Z4, a * nrm x ≤ R → x ∈ V := fun x hx => reg x (hx.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have reg2 : ∀ x : Z4, a * nrm x ≤ 2 → x ∈ V := fun x hx => reg x (hx.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have reg3 : ∀ x : Z4, a * nrm x ≤ K3 → x ∈ V := fun x hx => reg x (hx.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have reg4 : ∀ x : Z4, a * nrm x ≤ K4 → x ∈ V := fun x hx => reg x (hx.trans ((le_max_right _ _).trans (le_max_right _ _)))
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  -- the range
  have aN : 1 / a ≤ 2 * N := by
    set k := ⌊2 / a⌋₊ with hk
    set u : Z4 := fun _ => (k : ℤ) with hu
    have nu : nrm u = k := le_antisymm (nrm_le.2 fun i => by simp [hu]) (by have := le_nrm u 0; simpa [hu] using this)
    have h1 : (k : ℝ) ≤ 2 / a := Nat.floor_le (by positivity)
    have h2 := mem_zb.1 (hV (reg2 u (by rw [nu, mul_comm]; rwa [le_div_iff₀ a0] at h1)))
    rw [nu] at h2
    have h2' : (k : ℝ) ≤ N := by exact_mod_cast h2
    have h3 := Nat.lt_floor_add_one (2 / a)
    rw [← hk] at h3
    have h4 : 1 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
    have h5 : 2 / a = 2 * (1 / a) := by ring
    rw [h5] at h3
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk3' : (l / (J : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ3 := by
    refine le_trans ?_ hk3
    have : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    gcongr
  -- the rows
  have rows : ∀ x : V, 2 * ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 = Ug l mu J V (hW a) x.1 / W (pt a x.1) := fun x => by
    rw [← row_eq a0 V x.1, Finset.sum_coe_sort V fun z => ms a z * Gs l mu J a V x.1 z]
  have inn : ∀ x : V, a * nrm x.1 ≤ R → |2 * ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 - 1| ≤ η := fun x hx => by
    have h := hcmp hl a0 ha4 hk3' reg3 x.1 hx
    have Wx := W_pos (pt a x.1)
    have wl : w ≤ W (pt a x.1) := by
      rw [W_sq2, hw]
      refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg a) (sq2_nn x.1); linarith) ?_
      have : a ^ 2 * sq2 x.1 ≤ 4 * R ^ 2 := by
        calc _ ≤ a ^ 2 * (4 * (nrm x.1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x.1) (sq_nonneg a)
          _ = 4 * (a * nrm x.1) ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
    rw [rows, div_sub_one Wx.ne', abs_div, abs_of_pos Wx, div_le_iff₀ Wx]
    exact h.trans (mul_le_mul_of_nonneg_left wl η0.le)
  have upp : ∀ x : V, 2 * ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 ≤ 1 + η := fun x => by
    rcases le_or_gt (a * nrm x.1) R with h | h
    · have := (abs_le.1 (inn x h)).2; linarith
    · rw [rows, div_le_iff₀ (W_pos _)]
      exact hup hl a0 ha3 hk2 hV x.1 x.2 ((le_max_right _ _).trans h.le)
  have g0' : ∀ x y : V, 0 ≤ Gs l mu J a V x.1 y.1 := fun x y => Gs_nn hl a V _ _
  have nnr : ∀ x : V, 0 ≤ ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 := fun x => Finset.sum_nonneg fun z _ => mul_nonneg (ms_pos a0 _).le (g0' x z)
  -- the volumes
  have M : ∑ x : V, ms a x.1 = ∑ x ∈ V, ms a x := Finset.sum_coe_sort V fun x => ms a x
  have M1 : ∑ x : V, ms a x.1 ≤ I4 + η2 := M ▸ (hvol a a0 ha2 V).1
  have M2 : I4 - η2 ≤ ∑ x : V, ms a x.1 := M ▸ (hvol a a0 ha2 V).2 fun x hx => regR x (hx.trans (le_max_left _ _))
  classical
  set A : Finset V := Finset.univ.filter fun x : V => a * nrm x.1 ≤ R with hA
  have MA : I4 - η2 ≤ ∑ x ∈ A, ms a x.1 := by
    have h := (hvol a a0 ha2 (V.filter fun x => a * nrm x ≤ R)).2 fun x hx => Finset.mem_filter.2 ⟨regR x (hx.trans (le_max_left _ _)), hx.trans (le_max_left _ _)⟩
    refine h.trans (le_of_eq ?_)
    rw [hA, Finset.sum_filter, Finset.sum_filter, Finset.sum_coe_sort V fun x => if a * nrm x ≤ R then ms a x else 0]
  have out : ∑ x ∈ Finset.univ.filter (fun x : V => ¬ a * nrm x.1 ≤ R), ms a x.1 ≤ η * ∑ x : V, ms a x.1 := by
    have s := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun x : V => a * nrm x.1 ≤ R) fun x => ms a x.1
    rw [← hA] at s
    have : η * (I4 / 2) ≤ η * ∑ x : V, ms a x.1 := mul_le_mul_of_nonneg_left (by linarith) η0.le
    linarith
  set ρ : V → ℝ := fun x => if a * nrm x.1 ≤ R then η else 1 with hρ
  have row : ∀ x : V, |2 * ∑ z : V, ms a z.1 * Gs l mu J a V x.1 z.1 - 1| ≤ ρ x := fun x => by
    simp only [hρ]
    split_ifs with h
    · exact inn x h
    · have := upp x; have := nnr x
      rw [abs_le]; constructor <;> linarith
  have sm : ∑ x : V, ms a x.1 * ρ x ≤ 2 * η * ∑ x : V, ms a x.1 := by
    have : ∑ x : V, ms a x.1 * ρ x ≤ ∑ x : V, (η * ms a x.1 + if ¬ a * nrm x.1 ≤ R then ms a x.1 else 0) := Finset.sum_le_sum fun x _ => by
      have p := (ms_pos a0 x.1).le
      simp only [hρ]
      by_cases h : a * nrm x.1 ≤ R
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]; linarith
      · rw [ite_eq_right h, ite_eq_left h]; have := mul_nonneg η0.le p; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at this
    linarith
  refine ⟨ρ, fun x => by simp only [hρ]; split_ifs <;> linarith, ⟨by positivity, by linarith, ?_, by positivity, fun x => by have := upp x; linarith, row, sm, ?_, ?_, by linarith, by linarith⟩⟩
  · have L0 : 0 ≤ Real.log (1 + 2 * N) := Real.log_nonneg (by linarith)
    have h := one_log (div_nonneg hl.le (sq_nonneg _)) (by linarith) (by norm_num) hk5
    have : l / (J : ℝ) ^ 2 * 1 ≤ l / (J : ℝ) ^ 2 * (1 + Real.log (1 + 2 * N)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    unfold lS
    rw [mul_div_assoc]; linarith
  · refine three_fin (m := fun x : V => ms a x.1) (G := fun x y : V => Gs l mu J a V x.1 y.1) (fun x => (ms_pos a0 x.1).le) g0' (fun x y => Gs_symm a V _ _) S0 fun x => ?_
    rw [Finset.sum_coe_sort V fun z => ms a z * √(Gs l mu J a V x.1 z) ^ 3]
    exact hS hl (I hl mu) a0 ha1 V x.1
  · refine gap_fin (m := fun x : V => ms a x.1) (G := fun x y : V => Gs l mu J a V x.1 y.1) (ρ := ρ) (A := A) (e := 2 * η) (c := c) (v := v) (V2 := I4 + 1) (fun x => ms_pos a0 x.1) g0' (fun x y => Gs_symm a V _ _) c0 v0 (by positivity : 0 ≤ 2 * η) (fun x => (upp x).trans (by linarith)) row sm (fun x => ?_) (fun x hx => ?_) (fun x hx z hz => ?_) (by linarith) (by linarith) (by linarith)
    · simp only [hρ]; split_ifs <;> linarith
    · have : ¬ a * nrm x.1 ≤ R := fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp only [hρ]; rw [ite_eq_right this]
    · have := hlow hl a0 ha5 hk4 hV reg4 x.1 z.1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hz).2
      rw [hc]; linarith

theorem ok_ev {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ B κ e₀ : ℝ, 0 ≤ B ∧ 0 ≤ κ ∧ 0 < e₀ ∧ ∀ η, 0 < η → η ≤ e₀ → ∃ K κ0 a₀ : ℝ, 0 < κ0 ∧ 0 < a₀ ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {N : ℕ}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 2 * N)) ^ 3 ≤ κ0 → V ⊆ zb N → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) → ∃ ρ : V → ℝ, Ok B κ (I4 / 2) (I4 + 1) l mu (Jc (nphi l mu)) a V (2 * η) ρ := by
  obtain ⟨B, κ, e₀, h1, h2, h3, h⟩ := ok_ev1 I
  refine ⟨B, κ, e₀, h1, h2, h3, fun η η0 hη => ?_⟩
  obtain ⟨K, κ0, a₀, k1, k2, H⟩ := h η η0 hη
  refine ⟨K, κ0, a₀, k1, k2, fun {l mu a V N} hl a0 ha hκ hV reg => ?_⟩
  obtain ⟨ρ, -, hρ⟩ := H hl a0 ha hκ hV reg
  exact ⟨ρ, hρ⟩

end FlatTriviality
