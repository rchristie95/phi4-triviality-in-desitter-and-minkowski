module

public import DSTriviality.StatementLightGap
public import DSTriviality.HalfGreen
public import DSTriviality.UrsSkel
public import DSTriviality.SphSum
public import DSTriviality.WalkFacts
public import DSTriviality.MomFlat
public import DSTriviality.PhiBound
public import DSTriviality.MassCont
public import DSTriviality.BridgeRight
public import DSTriviality.BridgeSmall

/-!
# The critical two-point function at bounded distances, as the coupling tends to zero

In a finite region the field equation says that `(μ/J) g(x) - ∑_{y ∼ x} g(y) = δ_{x0}` up to `(4l/J²) J²⟨φ_x³ φ_0⟩`, which by Lebowitz' inequality is at most `12 (l/J²) g(0) g(x)` (`fe_fin`).  So each limit `h` of critical two-point
functions for `l/J² → 0` satisfies `m h - ∑ h = δ` with one number `m` (`free_core`).  By `flat_pt3` it behaves like `1/(4π²|x|²)`, so `m = 8`.  The maximum principle shows that there is only one such function (`free_unique`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Flat hiding nbs
open DSTriviality.Spin (gV)
open DSTriviality.Current (mx)

set_option maxHeartbeats 1000000
open DSTriviality.Weak4 (nbs)
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

namespace FlatTriviality

local notation "up" => DSTriviality.Weak4.up

/-! ### The free propagator -/

lemma up_single (x : Z4) (i : Fin 4) : up x i 1 = x + Pi.single i 1 ∧ up x i (-1) = x - Pi.single i 1 := by
  constructor <;> (ext j; unfold Weak4.up; by_cases h : j = i)
  · subst h; simp
  · simp [h]
  · subst h; simp; ring
  · simp [h]

lemma free_iff {h : Site → ℝ} : IsFree h ↔ (∀ x, 8 * h x - nbs h x = if x = 0 then 1 else 0) ∧ Tendsto h cofinite (𝓝 0) := by
  unfold IsFree nbs; simp only [up_single]

lemma up0 (x : Z4) (i : Fin 4) (e : ℤ) : up x i e 0 = x 0 + if i = 0 then e else 0 := by
  unfold Weak4.up
  by_cases h : i = 0
  · subst h; simp
  · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h, add_zero]

/-- If all neighbours are at most `M`, and the mean over them is at least `M`, then all are equal to `M`. -/
lemma nbs_eq {u : Z4 → ℝ} {x : Z4} {M : ℝ} (h : ∀ i, u (up x i 1) ≤ M ∧ u (up x i (-1)) ≤ M) (hM : 8 * M ≤ nbs u x) : u (up x 0 1) = M := by
  unfold nbs at hM
  rw [Fin.sum_univ_four] at hM
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  linarith

lemma harm_nonpos {d : Site → ℝ} (hd : ∀ x, 8 * d x = nbs d x) (d0 : Tendsto d cofinite (𝓝 0)) (x : Site) : d x ≤ 0 := by
  by_contra hx
  push Not at hx
  have fin : {y | d x ≤ d y}.Finite := by
    have := d0.eventually_lt_const hx
    rw [eventually_cofinite] at this
    exact this.subset fun y hy => not_lt.2 hy
  obtain ⟨y, hy, my⟩ := fin.toFinset.exists_max_image d ⟨x, by simp⟩
  have hy' : d x ≤ d y := by simpa using hy
  have mx : ∀ z, d z ≤ d y := fun z => by
    by_cases h : d x ≤ d z
    · exact my z (by simpa using h)
    · linarith
  have fin2 : {z | d z = d y}.Finite := fin.subset fun z (hz : d z = d y) => by change d x ≤ d z; rw [hz]; exact hy'
  obtain ⟨z, hz, mz⟩ := fin2.toFinset.exists_max_image (fun z => z 0) ⟨y, by simp⟩
  have hz' : d z = d y := by simpa using hz
  have e := nbs_eq (u := d) (x := z) (M := d y) (fun i => ⟨mx _, mx _⟩) (by rw [← hd z, hz'])
  have := mz (up z 0 1) (by simpa using e)
  rw [up0, ite_eq_left rfl] at this
  omega

theorem free_unique {h k : Site → ℝ} (hh : IsFree h) (hk : IsFree k) : h = k := by
  obtain ⟨h1, h2⟩ := free_iff.1 hh
  obtain ⟨k1, k2⟩ := free_iff.1 hk
  have sub : ∀ (u v : Site → ℝ) x, nbs (fun x => u x - v x) x = nbs u x - nbs v x := fun u v x => by
    unfold nbs; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  ext x
  have a := harm_nonpos (d := fun x => h x - k x) (fun x => by rw [sub]; linarith [h1 x, k1 x]) (by simpa using h2.sub k2) x
  have b := harm_nonpos (d := fun x => k x - h x) (fun x => by rw [sub]; linarith [h1 x, k1 x]) (by simpa using k2.sub h2) x
  linarith

/-! ### The field equation -/

lemma fl_sum {J : ℝ≥0} {V : Finset Z4} {x : Z4} (h : ∀ i, up x i 1 ∈ V ∧ up x i (-1) ∈ V) (u : Z4 → ℝ) : ∑ z : V, Flat.fl J x z * u z = J * nbs u x := by
  classical
  have ne : ∀ i j (e e' : ℤ), e ≠ 0 → up x i e = up x j e' → i = j ∧ e = e' := fun i j e e' he h => by
    by_cases k : i = j
    · subst k; refine ⟨rfl, ?_⟩; have := congrFun h i; simpa [Weak4.up] using this
    · exfalso; have := congrFun h i; simp only [Weak4.up, Function.update_self, Function.update_of_ne k] at this; omega
  have t : ∀ y : Z4, Flat.fl J x y * u y = J * ∑ i, ((if y = up x i 1 then u y else 0) + if y = up x i (-1) then u y else 0) := fun y => by
    unfold Flat.fl
    split_ifs with h
    · obtain ⟨j, hj, hl⟩ := h
      have eq : ∀ e : ℤ, y j = x j + e → y = up x j e := fun e he => by
        funext l; unfold Weak4.up
        by_cases k : l = j
        · subst k; rw [Function.update_self, he]
        · rw [Function.update_of_ne k, hl l k]
      congr 1
      rw [Finset.sum_eq_single j]
      · rcases hj with hj | hj
        · have e := eq (-1) (by omega)
          rw [ite_eq_left e, ite_eq_right fun k => by have := (ne j j 1 (-1) (by norm_num) (k.symm.trans e)).2; omega, zero_add]
        · have e := eq 1 (by omega)
          rw [ite_eq_left e, ite_eq_right fun k => by have := (ne j j 1 (-1) (by norm_num) (e.symm.trans k)).2; omega, add_zero]
      · intro i _ hi
        have no : ∀ e : ℤ, e ≠ 0 → y ≠ up x i e := fun e he k => by
          rcases hj with hj | hj
          · exact hi (ne i j e (-1) he (k.symm.trans (eq (-1) (by omega)))).1
          · exact hi (ne i j e 1 he (k.symm.trans (eq 1 (by omega)))).1
        rw [ite_eq_right (no 1 (by norm_num)), ite_eq_right (no (-1) (by norm_num)), add_zero]
      · simp
    · rw [zero_mul, Finset.sum_eq_zero, mul_zero]
      intro i _
      have no : ∀ e : ℤ, e = 1 ∨ e = -1 → y ≠ up x i e := fun e he k => h ⟨i, by
        rw [k]; unfold Weak4.up; rw [Function.update_self]; omega, fun l hl => by rw [k]; unfold Weak4.up; rw [Function.update_of_ne hl]⟩
      rw [ite_eq_right (no 1 (.inl rfl)), ite_eq_right (no (-1) (.inr rfl)), add_zero]
  rw [Finset.sum_coe_sort V fun z => Flat.fl J x z * u z]
  simp only [t]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  unfold nbs
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' V, Finset.sum_ite_eq' V, ite_eq_left (h i).1, ite_eq_left (h i).2]

/-- **The field equation in a finite region.** -/
lemma fe_fin {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l) (J0 : 0 < J) {V : Finset Z4} {x : Z4} (h0 : (0 : Z4) ∈ V) (hx : x ∈ V) (hn : ∀ i, up x i 1 ∈ V ∧ up x i (-1) ∈ V) :
    |mu / J * gg l mu J V x 0 - nbs (fun z => gg l mu J V z 0) x - (if x = 0 then 1 else 0)| ≤ 12 * (l / (J : ℝ) ^ 2) * (gg l mu J V x x * gg l mu J V x 0) := by
  classical
  have j0 : (0 : ℝ) < J := J0
  have hl' : ∀ _ : V, 0 < 4 * l := fun _ => by positivity
  set K : Matrix V V ℝ := fun a b : V => Flat.fl J a b with hK
  have K0 : EntryNonneg K := fun a b => fl_nonneg _ _
  have Ks : K.IsSymm := Matrix.IsSymm.ext fun a b => fl_symm _ _
  set o : V := ⟨0, h0⟩ with ho
  set X : V := ⟨x, hx⟩ with hX
  have sd := schwinger (lam := fun _ : V => 4 * l) hl' Ks (fun _ => mu) X (p := fun φ => φ o) (p' := fun _ => if x = 0 then 1 else 0) (Tame.coord o) (Tame.const _) fun φ => by
    unfold HasLineDerivAt
    have e : ∀ t : ℝ, (φ + t • (Pi.single X 1 : V → ℝ)) o = φ o + t * (if x = 0 then 1 else 0) := fun t => by
      have : (o = X) = (x = 0) := by rw [ho, hX, Subtype.mk.injEq]; exact propext eq_comm
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, this]
    simp only [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if x = 0 then (1 : ℝ) else 0)).const_add (φ o)
  set Z := wI (fun _ : V => 4 * l) (fun _ => mu) K fun _ => 1 with hZ
  have Z0 : 0 < Z := wI_one_pos hl' _ _
  have e1 : ∀ z : V, wI (fun _ : V => 4 * l) (fun _ => mu) K (fun φ => φ z * φ o) = gV (nphi l mu) (Flat.fl J) V z 0 * Z := fun z => by
    have h : S2 (fun _ : V => 4 * l) (fun _ => mu) K z o = gV (nphi l mu) (Flat.fl J) V z 0 := S2_V hl V z o
    rw [← h]; unfold S2; rw [avg_eq, div_mul_cancel₀ _ Z0.ne']
  have e2 : wI (fun _ : V => 4 * l) (fun _ => mu) K (fun φ => φ X ^ 2 * (φ X * φ o)) = PhiFour.S4 (fun _ => 4 * l) (fun _ => mu) K X X X o * Z := by
    unfold PhiFour.S4; rw [avg_eq, div_mul_cancel₀ _ Z0.ne']; congr 1; ext φ; ring
  have e3 : wI (fun _ : V => 4 * l) (fun _ => mu) K (fun _ => if x = 0 then (1 : ℝ) else 0) = (if x = 0 then 1 else 0) * Z := by
    simp only [hZ]; unfold wI; rw [← integral_const_mul]; congr 1; ext φ; ring
  simp only [e1, e2, e3] at sd
  have e4 : ∑ z : V, K X z * (gV (nphi l mu) (Flat.fl J) V z 0 * Z) = nbs (fun z => gg l mu J V z 0) x * Z := by
    have := fl_sum (J := J) hn fun z => gV (nphi l mu) (Flat.fl J) V z 0
    rw [show nbs (fun z => gg l mu J V z 0) x = J * nbs (fun z => gV (nphi l mu) (Flat.fl J) V z 0) x by
      unfold nbs gg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, ← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [hK]; ring
  rw [e4] at sd
  set S := PhiFour.S4 (fun _ : V => 4 * l) (fun _ => mu) K X X X o with hS
  have eq : 4 * l * S + mu * gV (nphi l mu) (Flat.fl J) V x 0 = (if x = 0 then 1 else 0) + nbs (fun z => gg l mu J V z 0) x := by
    refine mul_right_cancel₀ Z0.ne' ?_
    linear_combination sd
  have q : ∀ a b : V, 0 ≤ S2 (fun _ : V => 4 * l) (fun _ => mu) K a b := fun a b => S2_nonneg hl' K0 a b
  have lo : 0 ≤ S := (mul_nonneg (q _ _) (q _ _)).trans (griffiths_two hl' K0 X X X o)
  have hi : S ≤ 3 * (gV (nphi l mu) (Flat.fl J) V x x * gV (nphi l mu) (Flat.fl J) V x 0) := by
    have := lebowitz (b := fun _ => mu) hl' K0 X X X o
    unfold PhiFour.U4 at this
    rw [show S2 (fun _ : V => 4 * l) (fun _ => mu) K X X = gV (nphi l mu) (Flat.fl J) V x x from S2_V hl V X X, show S2 (fun _ : V => 4 * l) (fun _ => mu) K X o = gV (nphi l mu) (Flat.fl J) V x 0 from S2_V hl V X o] at this
    simp only [hS]; linarith
  have e5 : mu / J * gg l mu J V x 0 - nbs (fun z => gg l mu J V z 0) x - (if x = 0 then 1 else 0) = -(4 * l * S) := by
    have : mu / J * gg l mu J V x 0 = mu * gV (nphi l mu) (Flat.fl J) V x 0 := by unfold gg; field_simp
    rw [this]; linarith
  rw [e5, abs_neg, abs_of_nonneg (by positivity)]
  calc 4 * l * S ≤ 4 * l * (3 * (gV (nphi l mu) (Flat.fl J) V x x * gV (nphi l mu) (Flat.fl J) V x 0)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by unfold gg; field_simp; ring

/-- **The field equation on the lattice.** -/
lemma g0_fe {l mu C : ℝ} {J : ℝ≥0} (hl : 0 < l) (J0 : 0 < J) (hC : ∀ v, g0 l mu J v ≤ C) (x : Z4) :
    |mu / J * g0 l mu J x - nbs (g0 l mu J) x - (if x = 0 then 1 else 0)| ≤ 12 * (l / (J : ℝ) ^ 2) * (C * C) := by
  have t : ∀ z, Tendsto (fun m => gg l mu J (zb m) z 0) atTop (𝓝 (g0 l mu J z)) := fun z => by simpa using gg_lim (mu := mu) (J := J) hl z 0
  have T : Tendsto (fun m => |mu / J * gg l mu J (zb m) x 0 - nbs (fun z => gg l mu J (zb m) z 0) x - (if x = 0 then 1 else 0)|) atTop
      (𝓝 |mu / J * g0 l mu J x - nbs (g0 l mu J) x - (if x = 0 then 1 else 0)|) := by
    refine ((((t x).const_mul _).sub ?_).sub_const _).abs
    unfold nbs
    exact tendsto_finsetSum _ fun i _ => (t _).add (t _)
  have ex := fun z => (zb_exh.eventually (eventually_ge_atTop {z})).mono fun m (h : {z} ≤ zb m) => h (Finset.mem_singleton_self z)
  refine le_of_tendsto T ?_
  filter_upwards [ex 0, ex x, eventually_all.2 fun i : Fin 4 => (ex (up x i 1)).and (ex (up x i (-1)))] with m h1 h2 h3
  refine (fe_fin hl J0 h1 h2 h3).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul ((gg_le hl _ _ _).trans (hC _)) ((gg_le hl _ _ _).trans (hC _)) (gg_nn hl _ _ _) ((gg_nn hl (zb m) x x).trans ((gg_le hl _ _ _).trans (hC _)))

/-! ### Limits -/

lemma cof {P : Z4 → Prop} (r : ℝ) (h : ∀ v, r ≤ nrm v → P v) : ∀ᶠ v in cofinite, P v := by
  rw [eventually_cofinite]
  refine (zb ⌈r⌉₊).finite_toSet.subset fun v hv => ?_
  have : (nrm v : ℝ) < r := not_le.1 fun k => hv (h v k)
  exact mem_zb.2 (by exact_mod_cast this.le.trans (Nat.le_ceil r))

lemma sq2_up1 (v : Z4) (i : Fin 4) (e : ℤ) : sq2 (up v i e) = sq2 v + 2 * e * v i + (e : ℝ) ^ 2 := Weak4.sqv_up v i e

/-- A solution of `m h - ∑ h = δ` that behaves like the free propagator has `m = 8`. -/
lemma mass_eight {h : Z4 → ℝ} {m : ℝ} (eq : ∀ x, m * h x - nbs h x = if x = 0 then 1 else 0) (as : Tendsto (fun v => 4 * Real.pi ^ 2 * (h v * sq2 v)) cofinite (𝓝 1)) : m = 8 := by
  set v : ℕ → Z4 := fun k => Pi.single 0 (k : ℤ) with hv
  have v0 : ∀ k, v k 0 = k := fun k => by simp [hv]
  have vi : ∀ k i, i ≠ 0 → v k i = 0 := fun k i hi => by simp [hv, hi]
  have sv : ∀ k, sq2 (v k) = (k : ℝ) ^ 2 := fun k => by
    unfold sq2; rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [vi k i hi]; simp) (by simp), v0]; simp
  have ik : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have key : ∀ (i : Fin 4) (e : ℤ), (e : ℝ) ^ 2 = 1 → Tendsto (fun k : ℕ => 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * h (up (v k) i e)) atTop (𝓝 1) := fun i e he => by
    have inj : Function.Injective fun k => up (v k) i e := fun a b hab => by
      have := congrFun hab 0
      simp only [up0, v0] at this; omega
    have t1 : Tendsto (fun k => 4 * Real.pi ^ 2 * (h (up (v k) i e) * sq2 (up (v k) i e))) atTop (𝓝 1) := by
      have := as.comp inj.tendsto_cofinite
      rwa [Nat.cofinite_eq_atTop] at this
    set c : ℝ := if i = 0 then 2 * e else 0 with hc
    have t2 : Tendsto (fun k : ℕ => 1 + c * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2) atTop (𝓝 1) := by
      simpa using ((ik.const_mul c).const_add 1).add (ik.pow 2)
    have t3 := t1.div t2 one_ne_zero
    rw [div_one] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_ge_atTop 1, t2.eventually_ne one_ne_zero] with k hk hne
    have k0 : (k : ℝ) ≠ 0 := by positivity
    have s : sq2 (up (v k) i e) = (k : ℝ) ^ 2 * (1 + c * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2) := by
      rw [sq2_up1, sv, he]
      by_cases hi : i = 0
      · subst hi; rw [v0, hc, ite_eq_left rfl]; push_cast; field_simp
      · rw [vi k i hi, hc, ite_eq_right hi]; push_cast; field_simp; ring
    simp only [Pi.div_apply]
    rw [s, div_eq_iff hne]; ring
  have inj : Function.Injective v := fun a b hab => by have := congrFun hab 0; simp only [v0] at this; omega
  have k1 : Tendsto (fun k : ℕ => 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * h (v k)) atTop (𝓝 1) := by
    have := as.comp inj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    exact this.congr fun k => by simp only [Function.comp, sv]; ring
  have k2 : Tendsto (fun k : ℕ => m * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * h (v k)) - ∑ i : Fin 4, (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * h (up (v k) i 1) + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * h (up (v k) i (-1)))) atTop (𝓝 (m * 1 - ∑ _i : Fin 4, (1 + 1))) :=
    (k1.const_mul m).sub (tendsto_finsetSum _ fun i _ => (key i 1 (by norm_num)).add (key i (-1) (by norm_num)))
  have k3 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (m * 1 - ∑ _i : Fin 4, (1 + 1))) := by
    refine k2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have n0 : v k ≠ 0 := fun h => by have := congrFun h 0; rw [v0] at this; simp at this; omega
    have := eq (v k)
    rw [ite_eq_right n0] at this
    unfold nbs at this
    simp only [← mul_add, ← Finset.mul_sum]
    linear_combination (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) * this
  have := tendsto_nhds_unique tendsto_const_nhds k3
  norm_num at this; linarith

/-- **Limits of critical two-point functions for vanishing couplings.** -/
theorem free_core {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) (q0 : Tendsto (fun n => l n / (Jc (nphi (l n) (mu n)) : ℝ) ^ 2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : Z4 → ℝ, IsFree h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, Tendsto (fun n => g0 (l (φ n)) (mu (φ n)) (Jc (nphi (l (φ n)) (mu (φ n)))) x) atTop (𝓝 (h x))) ∧
      Tendsto (fun v => 4 * Real.pi ^ 2 * (h v * sq2 v)) cofinite (𝓝 1) := by
  obtain ⟨C, I⟩ := ir_unif
  have C1 : 1 ≤ C := (I (hl 0) (mu 0)).one
  set g : ℕ → Z4 → ℝ := fun n => g0 (l n) (mu n) (Jc (nphi (l n) (mu n))) with hg
  have mxb : ∀ n v, g n v ≤ C / (mx v : ℝ) ^ 2 := fun n v => g0_mx (I (hl n) (mu n)) v
  have bd : ∀ n v, g n v ≤ C := fun n v => (mxb n v).trans (div_le_self (by linarith) (one_le_pow₀ (mx1 v)))
  obtain ⟨h, -, φ, φm, hφ⟩ := (isCompact_univ_pi fun _ : Z4 => isCompact_Icc (a := (0 : ℝ)) (b := C)).tendsto_subseq (x := g) fun n v _ => ⟨g0_nn (hl n) v, bd n v⟩
  have hh := tendsto_pi_nhds.1 hφ
  have h0 : ∀ x, 0 ≤ h x := fun x => ge_of_tendsto' (hh x) fun n => g0_nn (hl _) x
  have q1 := q0.comp φm.tendsto_atTop
  have J0 : ∀ n, 0 < Jc (nphi (l n) (mu n)) := fun n => Jc_pos (nphi_law (hl n)) (GS.lieb_phi (hl n) _) (fin_phi (hl n) _) (bdd_phi (hl n) _)
  have as : Tendsto (fun v => 4 * Real.pi ^ 2 * (h v * sq2 v)) cofinite (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    obtain ⟨r₀, κ0, r0, k0, H⟩ := Mom.flat_pt3 I (half_pos ε0)
    refine cof r₀ fun v hv => ?_
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (le_of_tendsto (((((hh v).mul_const (sq2 v)).const_mul (4 * Real.pi ^ 2)).sub_const 1).abs) ?_) (half_lt_self ε0)
    have c : Tendsto (fun n => (l (φ n) / (Jc (nphi (l (φ n)) (mu (φ n))) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + (nrm v : ℝ))) ^ 3) atTop (𝓝 0) := by
      simpa using (q1.pow 2).mul_const ((1 + Real.log (1 + (nrm v : ℝ))) ^ 3)
    filter_upwards [c.eventually_le_const k0] with n hn
    exact H (hl (φ n)) hn v hv le_rfl
  -- the mass converges
  have E : ∀ x, Tendsto (fun n => mu (φ n) / (Jc (nphi (l (φ n)) (mu (φ n))) : ℝ) * g (φ n) x) atTop (𝓝 (nbs h x + if x = 0 then 1 else 0)) := fun x => by
    have t1 : Tendsto (fun n => nbs (g (φ n)) x) atTop (𝓝 (nbs h x)) := by
      unfold nbs; exact tendsto_finsetSum _ fun i _ => (hh _).add (hh _)
    have t2 : Tendsto (fun n => mu (φ n) / (Jc (nphi (l (φ n)) (mu (φ n))) : ℝ) * g (φ n) x - nbs (g (φ n)) x - (if x = 0 then 1 else 0)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using (q1.const_mul 12).mul_const (C * C))
      rw [Real.norm_eq_abs]
      exact g0_fe (hl _) (J0 _) (bd _) x
    have := (t2.add t1).add_const (if x = 0 then (1 : ℝ) else 0)
    rw [zero_add] at this
    exact this.congr fun n => by ring
  obtain ⟨v0, hv0⟩ := (as.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).exists
  have p0 : 0 < h v0 := (h0 v0).lt_of_ne fun e => by rw [← e] at hv0; norm_num at hv0
  set m := (nbs h v0 + if v0 = 0 then 1 else 0) / h v0 with hm
  have mt : Tendsto (fun n => mu (φ n) / (Jc (nphi (l (φ n)) (mu (φ n))) : ℝ)) atTop (𝓝 m) := by
    refine ((E v0).div (hh v0) p0.ne').congr' ?_
    filter_upwards [(hh v0).eventually_ne p0.ne'] with n hn
    exact mul_div_cancel_right₀ _ hn
  have eq : ∀ x, m * h x - nbs h x = if x = 0 then 1 else 0 := fun x => by
    have := tendsto_nhds_unique (E x) (mt.mul (hh x))
    linarith
  have m8 := mass_eight eq as
  rw [m8] at eq
  refine ⟨φ, φm, h, free_iff.2 ⟨eq, Metric.tendsto_nhds.2 fun ε ε0 => cof (C / ε + 1) fun v hv => ?_⟩, h0, hh, as⟩
  have n1 : 0 < C / ε := by positivity
  have mv : C / ε + 1 ≤ mx v := hv.trans (by unfold mx; exact_mod_cast le_max_right _ _)
  have m1 := mx1 v
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 v)]
  refine lt_of_le_of_lt (le_of_tendsto' (hh v) fun n => mxb _ v : h v ≤ C / (mx v : ℝ) ^ 2) ?_
  rw [div_lt_iff₀ (by positivity)]
  have : C < ε * mx v := by have := mul_le_mul_of_nonneg_left mv ε0.le; rw [mul_add, mul_div_cancel₀ _ ε0.ne'] at this; linarith
  nlinarith [mul_le_mul_of_nonneg_left m1 ε0.le]

/-- The free propagator is positive. -/
theorem free_pos {h : Site → ℝ} (hh : IsFree h) (h0 : ∀ x, 0 ≤ h x) (as : Tendsto (fun v => 4 * Real.pi ^ 2 * (h v * sq2 v)) cofinite (𝓝 1)) (x : Site) : 0 < h x := by
  obtain ⟨eq, -⟩ := free_iff.1 hh
  refine (h0 x).lt_of_ne fun e => ?_
  have z : ∀ k : ℕ, h (up x 0 k) = 0 := fun k => by
    induction k with
    | zero => have : up x 0 ((0 : ℕ) : ℤ) = x := by unfold Weak4.up; simp
              rw [this, ← e]
    | succ k ih =>
      have e1 := eq (up x 0 k)
      rw [ih, mul_zero, zero_sub] at e1
      have n : nbs (fun z => -h z) (up x 0 k) = -nbs h (up x 0 k) := by unfold nbs; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have d : (0 : ℝ) ≤ if up x 0 k = 0 then 1 else 0 := by split_ifs <;> norm_num
      have := nbs_eq (u := fun z => -h z) (x := up x 0 k) (M := 0) (fun i => ⟨neg_nonpos.2 (h0 _), neg_nonpos.2 (h0 _)⟩) (by rw [n]; linarith)
      have u : up (up x 0 k) 0 1 = up x 0 ((k + 1 : ℕ) : ℤ) := by unfold Weak4.up; simp [add_assoc]
      rw [u] at this
      linarith
  have inj : Function.Injective fun k : ℕ => up x 0 k := fun a b hab => by
    have := congrFun hab 0
    simp only [up0, ite_true] at this; omega
  have t := as.comp inj.tendsto_cofinite
  have : (fun v => 4 * Real.pi ^ 2 * (h v * sq2 v)) ∘ (fun k : ℕ => up x 0 k) = fun _ => 0 := by ext k; simp only [Function.comp, z k]; ring
  rw [this] at t
  have : (1 : ℝ) = 0 := tendsto_nhds_unique t tendsto_const_nhds
  exact one_ne_zero this

/-- The free propagator exists, is unique, positive, and of size `1/(4π²|x|²)`. -/
theorem free_ex : ∃ h : Site → ℝ, IsFree h ∧ (∀ x, 0 < h x) ∧ Tendsto (fun v => 4 * Real.pi ^ 2 * (h v * sq2 v)) cofinite (𝓝 1) := by
  have l0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose mu hmu _ using fun n : ℕ => mass_ex (l0 n) one_pos
  obtain ⟨-, -, h, hh, h0, -, as⟩ := free_core (l := fun n => 1 / ((n : ℝ) + 1)) (mu := mu) l0 (by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    have := hmu n
    dsimp only at this
    rw [this]; simp)
  exact ⟨h, hh, free_pos hh h0 as, as⟩

/-- At a fixed site. -/
theorem free_at {h : Site → ℝ} (hh : IsFree h) (hp : ∀ x, 0 < h x) (x : Site) {η : ℝ} (η0 : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∀ l mu : ℝ, 0 < l → l / (Jc (nphi l mu) : ℝ) ^ 2 ≤ κ →
    |g0 l mu (Jc (nphi l mu)) x / h x - 1| ≤ η := by
  by_contra hc
  push Not at hc
  choose l mu hl hk bad using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨φ, -, k, hk', -, t, -⟩ := free_core hl (squeeze_zero (fun n => div_nonneg (hl n).le (sq_nonneg _)) hk tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [← free_unique hh hk'] at t
  have := (((t x).div_const (h x)).sub_const 1).abs
  rw [div_self (hp x).ne', sub_self, abs_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const η0).exists
  exact absurd hn (not_lt.2 (bad _).le)

/-- **Part (a) of the theorem.** -/
theorem gap_flat : GapFlat := by
  obtain ⟨h, hh, hp, as⟩ := free_ex
  refine ⟨⟨h, hh, fun k hk => free_unique hk hh⟩, fun k hk => ?_⟩
  obtain rfl := free_unique hk hh
  refine ⟨hp, fun η η0 => ?_⟩
  obtain ⟨C, I⟩ := ir_unif
  set δ := min (η / 4) (1 / 4) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ η / 4 := min_le_left _ _
  have δ2 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r₀, κ1, r0, k1, H⟩ := Mom.flat_pt3 I δ0
  -- the sites where the asymptotic form is not good enough
  have fin : {v : Z4 | ¬ (r₀ ≤ nrm v ∧ |4 * Real.pi ^ 2 * (k v * sq2 v) - 1| ≤ δ)}.Finite :=
    eventually_cofinite.1 ((cof r₀ fun _ h => h).and ((Metric.tendsto_nhds.1 as δ δ0).mono fun v hv => by rw [Real.dist_eq] at hv; exact hv.le))
  choose κ κ0 hκ using fun x => free_at hh hp x η0
  obtain ⟨κ2, k2, hκ2⟩ : ∃ κ2 : ℝ, 0 < κ2 ∧ ∀ x ∈ fin.toFinset, κ2 ≤ κ x := by
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ fin.toFinset, t ≤ κ x := (Finset.eventually_all _).2 fun x _ => (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (κ0 x)))
    obtain ⟨t, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨t, h2, h1⟩
  refine ⟨min κ1 (κ2 ^ 2), by positivity, fun l b J T hl hc hs g hg x hx => ?_⟩
  obtain ⟨e1, e2⟩ := crit_eq hl hc
  have G : J * g x = g0 l (2 * b) (Jc (nphi l (2 * b))) x := by
    unfold g0
    rw [← e1]; congr 1
    refine tendsto_nhds_unique (hg x) ((two_point (nphi_law (mu := 2 * b) hl) (fin_phi hl _) (Jc (nphi l (2 * b))) x).congr fun n => ?_)
    rw [gibbs_phi hl b, ← e1]
  have up' : (nrm x : ℝ) ≤ T := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => (x j).natAbs
    have : nrm x = (x j).natAbs := hj
    rw [this, Nat.cast_natAbs, Int.cast_abs]; exact hx j
  rw [G]
  have T0 : 0 ≤ T := (Nat.cast_nonneg _).trans up'
  by_cases hf : x ∈ fin.toFinset
  · refine hκ x l (2 * b) hl (le_trans ?_ (hκ2 x hf))
    rw [← e1]
    have q0 : 0 ≤ l / J ^ 2 := div_nonneg hl.le (sq_nonneg _)
    have L1 : 1 ≤ (1 + Real.log (1 + T)) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (by linarith)))
    exact (pow_le_pow_iff_left₀ q0 k2.le two_ne_zero).1 ((le_mul_of_one_le_right (sq_nonneg _) L1).trans (hs.trans (min_le_right _ _)))
  · have hf' : r₀ ≤ nrm x ∧ |4 * Real.pi ^ 2 * (k x * sq2 x) - 1| ≤ δ := by simpa using hf
    have A := H (l := l) (mu := 2 * b) (H := T) hl (by rw [← e1]; exact hs.trans (min_le_left _ _)) x hf'.1 up'
    obtain ⟨a1, a2⟩ := abs_le.1 A
    obtain ⟨b1, b2⟩ := abs_le.1 hf'.2
    have kp := hp x
    set P := g0 l (2 * b) (Jc (nphi l (2 * b))) x
    set S := 4 * Real.pi ^ 2 * sq2 x with hS
    have x1 : S * P ≤ 1 + δ ∧ 1 - δ ≤ S * P := by constructor <;> (simp only [hS]; linarith)
    have x2 : S * k x ≤ 1 + δ ∧ 1 - δ ≤ S * k x := by constructor <;> (simp only [hS]; linarith)
    have S0 : 0 < S := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) kp.le
      linarith [x2.2]
    rw [div_sub_one kp.ne', abs_div, abs_of_pos kp, div_le_iff₀ kp]
    refine le_of_mul_le_mul_left ?_ S0
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, abs_le]
    have x3 := mul_le_mul_of_nonneg_left x2.2 η0.le
    have x4 := mul_le_mul_of_nonneg_left δ2 η0.le
    constructor <;> linarith

end FlatTriviality
