module

public import DSTriviality.SphOffset
public import DSTriviality.StatementTune

/-!
# The response takes every large enough value

`Fam`: what is used of a family of two-point functions `G t`, `t ≥ 0`.  `Fam.tune`: the least `c` with `⟨Φ(x)Φ(1)⟩ ≤ c` for all `x` takes every value above its value at `t = 0`.
It is left continuous because `G t` is a supremum of continuous increasing functions, right continuous where it is finite because `G (t+s) ≤ G t + G t v G (t+s)` (`resp_step`), and unbounded.
`big`: with couplings `A + t B`, `B` acting on `φ_x φ_y`, `⟨φ_x φ_y⟩` tends to its largest possible value.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Tune

open Current Flat
open Spin (Om Om_pos ising ising_law Law gInf gV free ev Tm)
open GS (nphi nphi_law cp)
open PhiFour (nsq pair)

variable {J : ℝ≥0} {a s : ℝ}

/-- **One step to the right.** -/
theorem resp_step {G₁ G : Z4 → Z4 → ℝ≥0∞} {c : ℝ≥0∞} (ha : 0 < a) (h1 : a ≤ 1) (s0 : 0 ≤ s) (sym₁ : ∀ x y, G₁ x y = G₁ y x) (sym : ∀ x y, G x y = G y x)
    (add : ∀ x y, G x y ≤ G₁ x y + ∑' u, ∑' w, G₁ x u * vv J s a u w * G w y)
    (R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI G₁ a x ≤ c * ENNReal.ofReal (Om a x)) (x : Z4) :
    HI G a x ≤ HI G₁ a x + 20736 * (ENNReal.ofReal s * c) * HI G a x := by
  have J0 : (0 : ℝ) ≤ J := J.2
  set A := ENNReal.ofReal (a ^ 2 * J) with hA
  set q := ENNReal.ofReal s * c with hq
  have col : ∀ w, ∑' u, HI G₁ a u * vv J s a u w ≤ 20736 * q * omw a w := fun w => by
    refine (near_sum w (256 * q * omw a w) fun u => ?_).trans_eq (by ring)
    unfold vv
    split_ifs with k
    · have o := Om_near ha h1 k
      have pu := Om_pos a u
      have pw := Om_pos a w
      have c' : Om a u * Om a w * Om a u ≤ 256 * Om a w ^ 3 := by
        calc _ ≤ (16 * Om a w) * Om a w * (16 * Om a w) := by gcongr
          _ = _ := by ring
      calc _ = ENNReal.ofReal s * ENNReal.ofReal (Om a u * Om a w) * (A * HI G₁ a u) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul s0]; ring
        _ ≤ ENNReal.ofReal s * ENNReal.ofReal (Om a u * Om a w) * (c * ENNReal.ofReal (Om a u)) := mul_le_mul_right (R u) _
        _ = q * ENNReal.ofReal (Om a u * Om a w * Om a u) := by rw [ENNReal.ofReal_mul (by positivity) (q := Om a u), hq]; ring
        _ ≤ q * ENNReal.ofReal (256 * Om a w ^ 3) := mul_le_mul_right (ENNReal.ofReal_le_ofReal c') _
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), omw_enn, ENNReal.ofReal_ofNat]; ring
    · simp
  calc HI G a x = ∑' y, G y x * omw a y := tsum_congr fun y => by rw [sym]
    _ ≤ ∑' y, (G₁ x y * omw a y + ∑' u, ∑' w, G₁ u y * omw a y * (vv J s a u w * G x w)) := by
        refine _root_.tsum_le_tsum fun y => ?_
        refine (mul_le_mul_left (add y x) _).trans_eq ?_
        rw [add_mul, sym₁ y x, ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun u => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun w => by rw [sym₁ y u, sym w x]; ring
    _ = HI G₁ a x + ∑' w, (∑' u, HI G₁ a u * vv J s a u w) * G x w := by
        rw [_root_.tsum_add]
        congr 1
        rw [_root_.tsum_comm]
        have : ∀ u, ∑' y, ∑' w, G₁ u y * omw a y * (vv J s a u w * G x w) = ∑' w, HI G₁ a u * vv J s a u w * G x w := fun u => by
          rw [_root_.tsum_comm]
          refine tsum_congr fun w => ?_
          rw [ENNReal.tsum_mul_right, mul_assoc]; rfl
        simp only [this]
        rw [_root_.tsum_comm]
        exact tsum_congr fun w => ENNReal.tsum_mul_right
    _ ≤ HI G₁ a x + ∑' w, 20736 * q * (G x w * omw a w) := by
        refine add_le_add le_rfl (_root_.tsum_le_tsum fun w => (mul_le_mul_left (col w) _).trans_eq (by ring))
    _ = _ := by rw [ENNReal.tsum_mul_left]; rfl

/-- What is used of the two-point functions. -/
structure Fam (J : ℝ≥0) (a : ℝ) (G : ℝ → Z4 → Z4 → ℝ≥0∞) : Prop where
  sym : ∀ t x y, G t x y = G t y x
  bd : ∀ t, 0 ≤ t → ∃ B : ℝ, ∀ x y, G t x y ≤ ENNReal.ofReal B
  add : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x y, G (t + s) x y ≤ G t x y + ∑' u, ∑' w, G t x u * vv J s a u w * G (t + s) w y
  left : ∀ (T : ℝ) (u : ℕ → ℝ), (∀ n, 0 ≤ u n) → (∀ n, u n ≤ T) → Tendsto u atTop (𝓝 T) → ∀ x y, Tendsto (fun n => G (u n) x y) atTop (𝓝 (G T x y))
  div : ∀ c : ℝ, ∃ T, ∀ t, T ≤ t → 0 ≤ t → ∃ x, ENNReal.ofReal c * ENNReal.ofReal (Om a x) < ENNReal.ofReal (a ^ 2 * J) * HI (G t) a x

/-- The response is at most `c`. -/
def Bd (J : ℝ≥0) (a : ℝ) (G : ℝ → Z4 → Z4 → ℝ≥0∞) (t c : ℝ) : Prop := ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (G t) a x ≤ ENNReal.ofReal c * ENNReal.ofReal (Om a x)

/-- **Every value above that at `t = 0` is reached.** -/
theorem Fam.tune {G : ℝ → Z4 → Z4 → ℝ≥0∞} (F : Fam J a G) (ha : 0 < a) (h1 : a ≤ 1) {c : ℝ} (h0 : Bd J a G 0 c) :
    ∃ t, 0 ≤ t ∧ Bd J a G t c ∧ ∀ c', 0 ≤ c' → c' < c → ¬ Bd J a G t c' := by
  set S := {t : ℝ | 0 ≤ t ∧ Bd J a G t c} with hS
  have ne : S.Nonempty := ⟨0, le_rfl, h0⟩
  obtain ⟨T₀, hT₀⟩ := F.div c
  have bdd : BddAbove S := ⟨max T₀ 0, fun t ht => by
    by_contra! h
    obtain ⟨x, hx⟩ := hT₀ t ((le_max_left _ _).trans h.le) ht.1
    exact (hx.trans_le (ht.2 x)).false⟩
  set T := sSup S with hT
  obtain ⟨u, -, ut, uS⟩ := exists_seq_tendsto_sSup ne bdd
  have T0 : 0 ≤ T := le_csSup bdd ⟨le_rfl, h0⟩
  have bT : Bd J a G T c := fun x => by
    unfold HI
    rw [← ENNReal.tsum_mul_left, _root_.tsum_eq_iSup_sum]
    refine iSup_le fun W => ?_
    have l : Tendsto (fun n => ∑ y ∈ W, ENNReal.ofReal (a ^ 2 * J) * (G (u n) x y * omw a y)) atTop (𝓝 (∑ y ∈ W, ENNReal.ofReal (a ^ 2 * J) * (G T x y * omw a y))) :=
      tendsto_finsetSum _ fun y _ => ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const (F.left T u (fun n => (uS n).1) (fun n => le_csSup bdd (uS n)) ut x y) (Or.inr ENNReal.coe_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
    refine le_of_tendsto' l fun n => ?_
    refine (_root_.sum_le_tsum W).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact (uS n).2 x
  refine ⟨T, T0, bT, fun c' c0 hc hb => ?_⟩
  have cp : 0 < c := c0.trans_lt hc
  set δ := (c - c') / (c * (20736 * (c' + 1))) with hδ
  have δ0 : 0 < δ := div_pos (sub_pos.2 hc) (by positivity)
  have q1 : 20736 * (δ * c') ≤ (c - c') / c := by
    rw [hδ, le_div_iff₀ cp]
    have : 20736 * ((c - c') / (c * (20736 * (c' + 1))) * c') * c = (c - c') * (c' / (c' + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (sub_nonneg.2 hc.le) ((div_le_one (by positivity)).2 (by linarith))
  have mem : T + δ ∈ S := by
    refine ⟨by positivity, fun x => ?_⟩
    obtain ⟨B, hB⟩ := F.bd (T + δ) (by positivity)
    have st := resp_step ha h1 δ0.le (F.sym T) (F.sym (T + δ)) (F.add T δ T0 δ0.le) hb x
    have f2 := HI_fin ha h1 hB x
    have f1 : HI (G T) a x ≠ ∞ := by
      obtain ⟨B', hB'⟩ := F.bd T T0
      exact HI_fin ha h1 hB' x
    have o := Om_pos a x
    have J0 : (0 : ℝ) ≤ J := J.2
    set A := a ^ 2 * (J : ℝ) with hA
    have A0 : 0 ≤ A := by positivity
    have r1 : A * (HI (G T) a x).toReal ≤ c' * Om a x := by
      have := ENNReal.toReal_mono (by finiteness) (hb x)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal A0, ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal o.le] at this
    have r2 : (HI (G (T + δ)) a x).toReal ≤ (HI (G T) a x).toReal + 20736 * (δ * c') * (HI (G (T + δ)) a x).toReal := by
      have := ENNReal.toReal_mono (by finiteness) st
      rwa [ENNReal.toReal_add f1 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal δ0.le, ENNReal.toReal_ofReal c0, ENNReal.toReal_ofNat] at this
    set h := (HI (G (T + δ)) a x).toReal with hh
    have hp : 0 ≤ h := ENNReal.toReal_nonneg
    have r3 : A * h ≤ c * Om a x := by
      have e1 : 20736 * (δ * c') * h ≤ (c - c') / c * h := mul_le_mul_of_nonneg_right q1 hp
      have e2 : c' / c * h ≤ (HI (G T) a x).toReal := by
        have : (c - c') / c * h = h - c' / c * h := by field_simp
        linarith
      rcases c0.eq_or_lt with z | z
      · -- the response vanishes at `T`
        subst z
        have e3 : h ≤ (HI (G T) a x).toReal := by simpa using r2
        have : A * h ≤ A * (HI (G T) a x).toReal := by gcongr
        have : 0 ≤ c * Om a x := by positivity
        linarith
      · have e4 : A * (c' / c * h) ≤ c' * Om a x := (mul_le_mul_of_nonneg_left e2 A0).trans r1
        have e5 : A * h = c / c' * (A * (c' / c * h)) := by field_simp
        rw [e5]
        calc _ ≤ c / c' * (c' * Om a x) := by gcongr
          _ = _ := by field_simp
    rw [← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_mul A0, ← ENNReal.ofReal_mul cp.le]
    exact ENNReal.ofReal_le_ofReal r3
  have := le_csSup bdd mem
  linarith

/-! ### A strong coupling -/

section big
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-- **`⟨φ_x φ_y⟩` tends to its largest value**, if the coupling between `x` and `y` tends to infinity. -/
theorem big (A : Matrix ι ι ℝ) (K : ℝ → Matrix ι ι ℝ) {c : ℝ} (c0 : 0 < c) (x y : ι) (hK : ∀ t φ, pair (K t) φ = pair A φ + t * (c * (φ x * φ y))) {r : ℝ} (r0 : 0 ≤ r) (hr : ρ (Set.Ici r) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ T, 0 < T ∧ ∀ t, T ≤ t → r ^ 2 - ε ≤ Spin.G ρ (K t) x y := by
  have := hρ.fin
  set m := free ι ρ
  set E := {φ : ι → ℝ | r ^ 2 ≤ φ x * φ y} with hE
  have mE : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have pE : m E ≠ 0 := by
    have : Set.pi Set.univ (fun _ : ι => Set.Ici r) ⊆ E := fun φ h => by
      have a1 : r ≤ φ x := h x trivial
      have a2 : r ≤ φ y := h y trivial
      change r ^ 2 ≤ φ x * φ y
      rw [sq]; exact mul_le_mul a1 a2 r0 (r0.trans a1)
    refine fun h => ?_
    have := measure_mono_null this h
    rw [Measure.pi_pi, Finset.prod_eq_zero_iff] at this
    obtain ⟨_, _, k⟩ := this
    exact hr k
  have iA : Integrable (fun φ => Real.exp (pair A φ)) m := Tm.int (Spin.nsq_int hρ) (Spin.tm_exp A)
  set ZA := ∫ φ, Real.exp (pair A φ) ∂m with hZA
  set d := ∫ φ in E, Real.exp (pair A φ) ∂m with hd
  have ZA0 : 0 < ZA := Spin.Z_pos hρ A
  have d0 : 0 < d := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun φ => (Real.exp_pos _).le) iA.integrableOn).2 ?_
    have : Function.support (fun φ => Real.exp (pair A φ)) = Set.univ := by ext φ; simp [(Real.exp_pos _).ne']
    rw [this, Set.univ_inter]; exact pos_iff_ne_zero.2 pE
  refine ⟨ZA / (c * d * ε), by positivity, fun t ht => ?_⟩
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have iK : Integrable (fun φ => Real.exp (pair (K t) φ)) m := Tm.int (Spin.nsq_int hρ) (Spin.tm_exp (K t))
  have iX : Integrable (fun φ => φ x * φ y * Real.exp (pair (K t) φ)) m := Spin.ev_int hρ (K t) ((Spin.tm_coord x).mul (Spin.tm_coord y))
  have Z0 := Spin.Z_pos hρ (K t)
  set Z := ∫ φ, Real.exp (pair (K t) φ) ∂m with hZ
  have up : r ^ 2 * Z - ∫ φ, φ x * φ y * Real.exp (pair (K t) φ) ∂m ≤ Real.exp (t * c * r ^ 2) / (t * c) * ZA := by
    rw [hZ, ← integral_const_mul, ← integral_sub (iK.const_mul _) iX, hZA, ← integral_const_mul]
    refine integral_mono ((iK.const_mul _).sub iX) (iA.const_mul _) fun φ => ?_
    dsimp only
    rw [hK, Real.exp_add, show t * (c * (φ x * φ y)) = t * c * r ^ 2 - t * c * (r ^ 2 - φ x * φ y) by ring, Real.exp_sub]
    set u := r ^ 2 - φ x * φ y
    have tc : 0 < t * c := by positivity
    have k : u ≤ Real.exp (t * c * u) / (t * c) := by
      rw [le_div_iff₀ tc]
      have := Real.add_one_le_exp (t * c * u); linarith
    have k2 : u * (Real.exp (t * c * r ^ 2) / Real.exp (t * c * u)) ≤ Real.exp (t * c * r ^ 2) / (t * c) := by
      rw [mul_div_assoc', div_le_div_iff₀ (Real.exp_pos _) tc]
      rw [le_div_iff₀ tc] at k
      nlinarith [Real.exp_pos (t * c * r ^ 2)]
    calc _ = Real.exp (pair A φ) * (u * (Real.exp (t * c * r ^ 2) / Real.exp (t * c * u))) := by ring
      _ ≤ Real.exp (pair A φ) * (Real.exp (t * c * r ^ 2) / (t * c)) := by gcongr
      _ = _ := by ring
  have lo : Real.exp (t * c * r ^ 2) * d ≤ Z := by
    rw [hd, ← integral_const_mul]
    refine le_trans (setIntegral_mono_on (iA.integrableOn.const_mul _) iK.integrableOn mE fun φ h => ?_) (setIntegral_le_integral iK (ae_of_all _ fun φ => (Real.exp_pos _).le))
    rw [hK, Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have : r ^ 2 ≤ φ x * φ y := h
    calc _ = t * (c * r ^ 2) := by ring
      _ ≤ _ := by gcongr
  unfold Spin.G Spin.ev
  rw [le_div_iff₀ Z0]
  have key : Real.exp (t * c * r ^ 2) / (t * c) * ZA ≤ ε * Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo ε0.le)
    rw [div_le_iff₀ (by positivity)] at ht
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ Real.exp (t * c * r ^ 2) * (t * (c * d * ε)) := by gcongr
      _ = _ := by ring
  linarith

/-- Continuity in `t` of finite systems with couplings `A + t B`. -/
lemma ev_contA (A B : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : Continuous fun t : ℝ => ev ρ (fun x y => A x y + t * B x y) f := by
  have := hρ.fin
  have p : ∀ (t : ℝ) φ, pair (fun x y => A x y + t * B x y) φ = pair A φ + t * pair B φ := fun t φ => by
    unfold pair; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  set K := ∑ i, ∑ j, |B i j| with hK
  have K0 : 0 ≤ K := by positivity
  have c : ∀ {g : (ι → ℝ) → ℝ}, Tm nsq g → Continuous fun t : ℝ => ∫ φ, g φ * Real.exp (t * pair B φ) ∂free ι ρ := fun {g} hg => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have T : Tm (nsq (ι := ι)) fun φ => |g φ| * Real.exp ((|t| + 1) * K * nsq φ) :=
      hg.abs.mul (.exp (by unfold nsq; fun_prop) (by positivity : 0 ≤ (|t| + 1) * K) fun φ => le_rfl)
    refine continuousAt_of_dominated (bound := fun φ => |g φ| * Real.exp ((|t| + 1) * K * nsq φ)) (Eventually.of_forall fun s => ?_) ?_ (Tm.int (Spin.nsq_int hρ) T) (ae_of_all _ fun φ => by fun_prop)
    · exact (hg.1.mul (((PhiFour.measurable_pair B).const_mul s).exp)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
      refine ae_of_all _ fun φ => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
      have s1 : |s| ≤ |t| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have := abs_sub_abs_le_abs_sub s t; linarith
      calc s * pair B φ ≤ |s| * |pair B φ| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (|t| + 1) * (K * nsq φ) := mul_le_mul s1 (PhiFour.pair_bound B φ) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  unfold Spin.ev
  simp only [p, Real.exp_add, ← mul_assoc]
  refine (c (hf.mul (Spin.tm_exp A))).div ?_ fun t => ?_
  · exact c (Spin.tm_exp A)
  · have := Spin.Z_pos hρ fun x y => A x y + t * B x y
    simp only [p, Real.exp_add] at this
    exact this.ne'

lemma gV_contA {K : ℝ → Z4 → Z4 → ℝ} {A B : Z4 → Z4 → ℝ} (hK : ∀ t x y, K t x y = A x y + t * B x y) (V : Finset Z4) (x y : Z4) : Continuous fun t => gV ρ (K t) V x y := by
  unfold gV
  by_cases h : x ∈ V ∧ y ∈ V
  · simp only [h, and_self, dite_true]
    refine (ev_contA (ι := V) hρ (fun a b => A a b) (fun a b => B a b) (f := fun φ => φ ⟨x, h.1⟩ * φ ⟨y, h.2⟩) ((Spin.tm_coord _).mul (Spin.tm_coord _))).congr fun t => ?_
    simp only [Spin.G]
    congr 1; ext a b; exact (hK t _ _).symm
  · simp only [h, dite_false]; exact continuous_const

/-- Left continuity in infinite volume. -/
lemma gInf_left {K : ℝ → Z4 → Z4 → ℝ} {A B : Z4 → Z4 → ℝ} (hK : ∀ t x y, K t x y = A x y + t * B x y) (A0 : ∀ x y, 0 ≤ A x y) (B0 : ∀ x y, 0 ≤ B x y) {T : ℝ} {u : ℕ → ℝ} (u0 : ∀ n, 0 ≤ u n) (uT : ∀ n, u n ≤ T)
    (ut : Tendsto u atTop (𝓝 T)) (x y : Z4) : Tendsto (fun n => gInf ρ (K (u n)) x y) atTop (𝓝 (gInf ρ (K T) x y)) := by
  have up : ∀ n, gInf ρ (K (u n)) x y ≤ gInf ρ (K T) x y := fun n =>
    Spin.gInf_le hρ (fun x y => by rw [hK]; have := A0 x y; have := B0 x y; have := u0 n; positivity) (fun x y => by rw [hK, hK]; have := B0 x y; have := uT n; gcongr) x y
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (up n).trans_lt hb⟩
  obtain ⟨V, hV⟩ := lt_iSup_iff.1 hb
  have l := (ENNReal.continuous_ofReal.tendsto _).comp (((gV_contA hρ hK V x y).tendsto T).comp ut)
  filter_upwards [(tendsto_order.1 l).1 b hV] with n h
  exact h.trans_le (le_iSup (fun V => ENNReal.ofReal (gV ρ (K (u n)) V x y)) V)

end big

/-! ### The two families -/

/-- The offset in the bonds, or in the site term. -/
def dr (b : Bool) (t : ℝ) : ℝ × ℝ := if b then (t, 0) else (0, t)

lemma dr_nonneg (b : Bool) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dr b t := by cases b; exacts [⟨le_rfl, ht⟩, ⟨ht, le_rfl⟩]

lemma dr_sum (b : Bool) (t : ℝ) : (dr b t).1 + (dr b t).2 = t := by cases b <;> simp [dr]

/-- The change of the couplings per unit of `t`. -/
noncomputable def dB (J : ℝ≥0) (b : Bool) (a : ℝ) (x y : Z4) : ℝ := cp J (dr b 1) a x y - cp J 0 a x y

lemma cp_lin (J : ℝ≥0) (b : Bool) (t a : ℝ) (x y : Z4) : cp J (dr b t) a x y = cp J 0 a x y + t * dB J b a x y := by
  unfold dB cp Spin.cpl
  cases b <;> simp only [dr, Prod.fst_zero, Prod.snd_zero] <;> split_ifs <;> simp <;> ring

lemma dB_nonneg (J : ℝ≥0) (b : Bool) (a : ℝ) (x y : Z4) : 0 ≤ dB J b a x y := (cp_sub (dr_nonneg b zero_le_one) x y).1

lemma dB_vv (J : ℝ≥0) (b : Bool) {s : ℝ} (s0 : 0 ≤ s) (a : ℝ) (x y : Z4) : ENNReal.ofReal (s * dB J b a x y) ≤ vv J s a x y := by
  have := (cp_sub (J := J) (a := a) (dr_nonneg b s0) x y).2
  rwa [cp_lin, add_sub_cancel_left, dr_sum] at this

lemma dB_symm (J : ℝ≥0) (b : Bool) (a : ℝ) (x y : Z4) : dB J b a x y = dB J b a y x := by unfold dB; rw [GS.cp_symm, GS.cp_symm (t := 0)]

/-- The strongest coupling: a system of one or two sites. -/
lemma pr {ρ : Measure ℝ} (hρ : Law ρ) (b : Bool) (J0 : 0 < J) (ha : 0 < a) {x y : Z4} (hxy : if b then Spin.nn x y else x = y) {r : ℝ} (r0 : 0 ≤ r) (hr : ρ (Set.Ici r) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ T, 0 < T ∧ ∀ t, T ≤ t → ENNReal.ofReal (r ^ 2 - ε) ≤ gInf ρ (cp J (dr b t) a) x y := by
  classical
  have Jp : (0 : ℝ) < J := J0
  have ox := Om_pos a x
  have oy := Om_pos a y
  set V : Finset Z4 := {x, y} with hV
  have hx : x ∈ V := by simp [V]
  have hy : y ∈ V := by simp [V]
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ φ : V → ℝ, pair (fun p q : V => dB J b a p q) φ = c * (φ ⟨x, hx⟩ * φ ⟨y, hy⟩) := by
    cases b
    · have hxy : x = y := by simpa using hxy
      subst hxy
      refine ⟨1 / 2 * (J * a ^ 2 * (Om a x * Om a x)), by positivity, fun φ => ?_⟩
      have u : ∀ p : V, p = ⟨x, hx⟩ := fun p => Subtype.ext (by have := p.2; simpa [V] using this)
      have : Unique V := ⟨⟨⟨x, hx⟩⟩, u⟩
      unfold pair
      rw [Fintype.sum_unique, Fintype.sum_unique, u default]
      have n : ¬ Spin.nn x x := Spin.nn_ne
      simp [dB, cp, Spin.cpl, dr, n]; ring
    · have hxy : Spin.nn x y := by simpa using hxy
      have ne : x ≠ y := fun h => Spin.nn_ne (h ▸ hxy)
      refine ⟨J * (a ^ 2 / 8 * (Om a x * Om a y)), by positivity, fun φ => ?_⟩
      have ne' : (⟨x, hx⟩ : V) ≠ ⟨y, hy⟩ := fun h => ne (Subtype.ext_iff.1 h)
      have two : ∀ f : V → ℝ, ∑ p, f p = f ⟨x, hx⟩ + f ⟨y, hy⟩ := fun f => by
        refine Fintype.sum_eq_add _ _ ne' fun p hp => ?_
        have := p.2
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at this
        exact (this.elim (fun h => hp.1 (Subtype.ext h)) fun h => hp.2 (Subtype.ext h)).elim
      unfold pair
      rw [two, two, two]
      have n : ∀ z : Z4, ¬ Spin.nn z z := fun z => Spin.nn_ne
      have n' : Spin.nn y x := Spin.nn_symm.1 hxy
      simp [dB, cp, Spin.cpl, dr, n, hxy, n', ne, ne.symm]; ring
  obtain ⟨T, T0, h⟩ := big hρ (fun p q : V => cp J 0 a p q) (fun t => fun p q : V => cp J (dr b t) a p q) c0 ⟨x, hx⟩ ⟨y, hy⟩ (fun t φ => by
    rw [← hc]
    unfold pair
    simp only [cp_lin J b t, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) r0 hr ε0
  refine ⟨T, T0, fun t ht => (ENNReal.ofReal_le_ofReal (h t ht)).trans ?_⟩
  refine le_trans (le_of_eq ?_) (le_iSup (fun V => ENNReal.ofReal (gV ρ (cp J (dr b t) a) V x y)) V)
  unfold gV
  rw [dite_eq_left ⟨hx, hy⟩]

/-- `G ≤ G₁ + G₁ v G` between two offsets. -/
lemma added_gen {ρ : Measure ℝ} (hρ : Law ρ) (b : Bool) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (fin : ∀ (A D : Z4 → Z4 → ℝ≥0), (∀ u w, A u w = A w u) → (∀ u w, D u w = D w u) → (∀ u w, (A u w : ℝ) = cp J (dr b t) a u w) → (∀ u w, (D u w : ℝ) = s * dB J b a u w) → ∀ (V : Finset Z4) (x y : V),
      Spin.G ρ (fun u v : V => ((A u v + D u v : ℝ≥0) : ℝ)) x y ≤ Spin.G ρ (fun u v : V => (A u v : ℝ)) x y
        + ∑ u : V, ∑ v : V, Spin.G ρ (fun u v : V => (A u v : ℝ)) x u * D u v * Spin.G ρ (fun u v : V => ((A u v + D u v : ℝ≥0) : ℝ)) v y) (x y : Z4) :
    gInf ρ (cp J (dr b (t + s)) a) x y ≤ gInf ρ (cp J (dr b t) a) x y + ∑' u, ∑' w, gInf ρ (cp J (dr b t) a) x u * vv J s a u w * gInf ρ (cp J (dr b (t + s)) a) w y := by
  have c0 := fun x y => GS.cp_nonneg (J := J) (a := a) (dr_nonneg b ht) x y
  have e : ∀ u w, cp J (dr b (t + s)) a u w = cp J (dr b t) a u w + s * dB J b a u w := fun u w => by rw [cp_lin, cp_lin J b t]; ring
  have d0 : ∀ u w, 0 ≤ s * dB J b a u w := fun u w => mul_nonneg hs (dB_nonneg J b a u w)
  have h := GS.add_inf (K₀ := cp J (dr b t) a) (K := cp J (dr b (t + s)) a) hρ c0 (fun u w => by rw [e]; linarith [d0 u w]) (fun V x y => by
    have k := fin (fun u w => ⟨_, c0 u w⟩) (fun u w => ⟨_, d0 u w⟩) (fun u w => NNReal.eq (GS.cp_symm u w)) (fun u w => NNReal.eq (by change s * _ = s * _; rw [dB_symm])) (fun _ _ => rfl) (fun _ _ => rfl) V x y
    have e1 : (fun u v : V => cp J (dr b (t + s)) a u v) = fun u v : V => cp J (dr b t) a u v + s * dB J b a u v := by ext u v; exact e _ _
    have e2 : ∀ u v : V, cp J (dr b (t + s)) a u v - cp J (dr b t) a u v = s * dB J b a u v := fun u v => by rw [e, add_sub_cancel_left]
    simp only [e2]
    rw [e1]; exact k) x y
  refine h.trans (add_le_add le_rfl (_root_.tsum_le_tsum fun u => _root_.tsum_le_tsum fun w => mul_le_mul_left (mul_le_mul_right ?_ _) _))
  rw [e, add_sub_cancel_left]; exact dB_vv J b hs a u w

/-- A lower bound for the response by one term. -/
lemma HI_one (G : Z4 → Z4 → ℝ≥0∞) (a : ℝ) (x y : Z4) : G x y * omw a y ≤ HI G a x := _root_.le_tsum (f := fun y => G x y * omw a y) y

lemma phi_ici {l : ℝ} (hl : 0 < l) (mu r : ℝ) : nphi l mu (Set.Ici r) ≠ 0 := fun h => by
  have ac : volume ≪ nphi l mu := by
    unfold nphi
    refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun s => ?_)
    · unfold GS.dens; fun_prop
    · have := GS.nrmz_pos (mu := mu) hl
      refine (ENNReal.ofReal_pos.2 (div_pos ?_ this)).ne'
      unfold GS.dens; positivity
  have := ac h
  simp at this

theorem phi_fam {l : ℝ} (hl : 0 < l) (mu : ℝ) (b : Bool) (J0 : 0 < J) (ha : 0 < a) : Fam J a fun t => Phi4.phG l mu J (dr b t) a where
  sym t := gInf_symm' _ _
  bd t ht := ⟨_, Phi4.phG_le hl (dr_nonneg b ht)⟩
  add t s ht hs := added_gen (nphi_law hl) b ht hs fun A D sA sD _ _ V x y => GS.add_phi hl mu (fun u v : V => A u v) (fun u v : V => D u v) (fun u v => sA _ _) (fun u v => sD _ _) x y
  left T u u0 uT ut x y := gInf_left (nphi_law hl) (cp_lin J b · a) (fun x y => GS.cp_nonneg (le_refl (0 : ℝ × ℝ)) x y) (dB_nonneg J b a) u0 uT ut x y
  div c := by
    have Jp : (0 : ℝ) < J := J0
    obtain ⟨y, hy⟩ : ∃ y : Z4, if b then Spin.nn 0 y else 0 = y := by
      cases b
      · exact ⟨0, by simp⟩
      · exact ⟨Pi.single 0 1, by rw [ite_eq_left rfl]; exact ⟨0, by simp, fun l hl => by simp [hl]⟩⟩
    have o0 := Om_pos a (0 : Z4)
    have oy := Om_pos a y
    set M := |c| * Om a 0 / (a ^ 2 * J * Om a y ^ 3) + 1 with hM
    have M0 : 0 < M := by positivity
    obtain ⟨T, T0, h⟩ := pr (nphi_law (mu := mu) hl) b J0 ha hy (Real.sqrt_nonneg (M + 1)) (phi_ici hl mu _) one_pos
    refine ⟨T, fun t ht _ => ⟨0, ?_⟩⟩
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_right] at h
    calc _ ≤ ENNReal.ofReal (|c| * Om a 0) := by
          rw [ENNReal.ofReal_mul (abs_nonneg c)]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self c)) _
      _ < ENNReal.ofReal (a ^ 2 * J * (M * Om a y ^ 3)) := by
          have pp : 0 < a ^ 2 * J * (M * Om a y ^ 3) := by positivity
          refine (ENNReal.ofReal_lt_ofReal_iff pp).2 ?_
          have : a ^ 2 * J * (M * Om a y ^ 3) = |c| * Om a (0 : Z4) + a ^ 2 * J * Om a y ^ 3 := by rw [hM]; field_simp
          rw [this]; exact lt_add_of_pos_right _ (by positivity)
      _ = ENNReal.ofReal (a ^ 2 * J) * (ENNReal.ofReal M * omw a y) := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul M0.le, omw_enn]
      _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (h t ht) _).trans (HI_one _ a 0 y)) _

/-! ### Ising spins: distant spins align -/

lemma isG_tri {t : ℝ} (ht : 0 ≤ t) (x y z : Z4) : (isG J t a x y).toReal + (isG J t a y z).toReal - 1 ≤ (isG J t a x z).toReal := by
  obtain ⟨σ, h⟩ := Current.exists_state (J := J) (t := t) (a := a)
  rw [← state_two ht h, ← state_two ht h, ← state_two ht h]
  have i : ∀ x y, Integrable (fun s : Conf => (s x : ℝ) * s y) (σ : Measure Conf) := fun x y => cont_int _ (by fun_prop) _
  have : (1 : ℝ) = ∫ _ : Conf, (1 : ℝ) ∂(σ : Measure Conf) := by simp
  refine (congrArg _ this).trans_le ?_
  have e : ∫ s : Conf, ((s x : ℝ) * s y + (s y : ℝ) * s z - 1) ∂(σ : Measure Conf) = ∫ s : Conf, (s x : ℝ) * s y ∂(σ : Measure Conf) + ∫ s : Conf, (s y : ℝ) * s z ∂(σ : Measure Conf) - ∫ _ : Conf, (1 : ℝ) ∂(σ : Measure Conf) := by
    exact (integral_sub ((i x y).add (i y z)) (integrable_const _)).trans (congrArg (· - _) (integral_add (i x y) (i y z)))
  rw [← e]
  refine integral_mono (((i x y).add (i y z)).sub (integrable_const _)) (i x z) fun s => ?_
  obtain ⟨p1, p2⟩ := (s x).2
  obtain ⟨q1, q2⟩ := (s y).2
  obtain ⟨r1, r2⟩ := (s z).2
  dsimp only
  have k1 : 0 ≤ (1 - (s y : ℝ)) * ((1 + s x) * (1 + s z)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have k2 : 0 ≤ (1 + (s y : ℝ)) * ((1 - s x) * (1 - s z)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

lemma isG_dr (J : ℝ≥0) (t a : ℝ) : isG J t a = gInf (ising 1) (cp J (dr true t) a) := by unfold isG; rw [← GS.cp_bond]; rfl

lemma ising_ici : ising 1 (Set.Ici 1) ≠ 0 := by
  have : ising 1 = Measure.dirac 1 + Measure.dirac (-1) := rfl
  rw [this]; simp

/-- The sites on a line. -/
def ln (n : ℕ) : Z4 := Pi.single 0 (n : ℤ)

lemma ising_far (J0 : 0 < J) (ha : 0 < a) (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ T, 0 < T ∧ ∀ t, T ≤ t → 1 - ε ≤ (isG J t a (ln n) (ln 0)).toReal := by
  have top : ∀ t x y, 0 ≤ t → isG J t a x y ≠ ∞ := fun t x y ht => ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one ht x y)
  have step : ∀ x y : Z4, Spin.nn x y → ∀ ε : ℝ, 0 < ε → ∃ T, 0 < T ∧ ∀ t, T ≤ t → 1 - ε ≤ (isG J t a x y).toReal := fun x y h ε ε0 => by
    obtain ⟨T, T0, k⟩ := pr (ising_law 1) true J0 ha (by simpa using h) zero_le_one ising_ici ε0
    refine ⟨T, T0, fun t ht => ?_⟩
    have := k t ht
    rw [← isG_dr, one_pow] at this
    exact (ENNReal.ofReal_le_iff_le_toReal (top t x y (T0.le.trans ht))).1 this
  induction n generalizing ε with
  | zero =>
    obtain ⟨T₁, p1, h1⟩ := step (ln 1) (ln 0) ⟨0, by simp [ln], fun l hl => by simp [ln, hl]⟩ (ε / 2) (by positivity)
    refine ⟨T₁, p1, fun t ht => ?_⟩
    have := isG_tri (J := J) (a := a) (p1.le.trans ht) (ln 0) (ln 1) (ln 0)
    have s : isG J t a (ln 0) (ln 1) = isG J t a (ln 1) (ln 0) := gInf_symm' _ _ _ _
    rw [s] at this
    linarith [h1 t ht]
  | succ n ih =>
    obtain ⟨T₁, p1, h1⟩ := ih (ε := ε / 2) (by positivity)
    obtain ⟨T₂, p2, h2⟩ := step (ln (n + 1)) (ln n) ⟨0, by simp [ln], fun l hl => by simp [ln, hl]⟩ (ε / 2) (by positivity)
    refine ⟨max T₁ T₂, lt_max_of_lt_left p1, fun t ht => ?_⟩
    have := isG_tri (J := J) (a := a) (p1.le.trans ((le_max_left _ _).trans ht)) (ln (n + 1)) (ln n) (ln 0)
    linarith [h1 t ((le_max_left _ _).trans ht), h2 t ((le_max_right _ _).trans ht)]

theorem ising_fam (J0 : 0 < J) (ha : 0 < a) : Fam J a fun t => isG J t a where
  sym t := gInf_symm' _ _
  bd t ht := ⟨1, fun x y => by simpa using isG_le_one ht x y⟩
  add t s ht hs := by
    simp only [isG_dr]
    refine added_gen (ising_law 1) true ht hs fun A D sA sD eA eD V x y => ?_
    have z : ∀ (t : ℝ) (p : Z4), cp J (dr true t) a p p = 0 := fun t p => by change cp J (t, 0) a p p = 0; rw [GS.cp_bond]; exact bond_diag _
    have zD : ∀ p : Z4, dB J true a p p = 0 := fun p => by unfold dB; rw [z]; have := z 0 p; change cp J 0 a p p = 0 at this; rw [this, sub_zero]
    have k := GS.add_ising (Sym2.lift ⟨fun u v : V => A u v, fun u v => sA _ _⟩) (Sym2.lift ⟨fun u v : V => D u v, fun u v => sD _ _⟩)
      (fun p => NNReal.eq (by rw [Sym2.lift_mk, eA, z]; rfl)) (fun p => NNReal.eq (by rw [Sym2.lift_mk, eD, zD, mul_zero]; rfl)) x y
    simpa only [Sym2.lift_mk, NNReal.coe_add] using k
  left T u u0 uT ut x y := by
    simp only [isG_dr]
    exact gInf_left (ising_law 1) (cp_lin J true · a) (fun x y => GS.cp_nonneg (le_refl (0 : ℝ × ℝ)) x y) (dB_nonneg J true a) u0 uT ut x y
  div c := by
    have Jp : (0 : ℝ) < J := J0
    have o0 := Om_pos a (ln 0)
    set A := a ^ 2 * J * (1 / 2 * Om a (ln 0) ^ 3) with hA
    have A0 : 0 < A := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (A * a ^ 2))
    obtain ⟨T, T0, h⟩ := ising_far J0 ha n (ε := 1 / 2) (by norm_num)
    refine ⟨T, fun t ht t0 => ⟨ln n, ?_⟩⟩
    have on := Om_pos a (ln n)
    have g : ENNReal.ofReal (1 / 2) ≤ isG J t a (ln n) (ln 0) :=
      (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one t0 _ _))).2 (by have := h t ht; norm_num at this ⊢; exact this)
    calc _ ≤ ENNReal.ofReal (|c| * Om a (ln n)) := by
          rw [ENNReal.ofReal_mul (abs_nonneg c)]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self c)) _
      _ < ENNReal.ofReal A := by
          refine (ENNReal.ofReal_lt_ofReal_iff A0).2 ?_
          have e : Om a (ln n) = 2 / (1 + a ^ 2 * (n : ℝ) ^ 2) := by
            unfold Spin.Om ln
            rw [Finset.sum_eq_single 0 (fun l _ hl => by simp [hl]) (by simp)]; simp
          rw [div_lt_iff₀ (by positivity)] at hn
          rw [e, mul_div_assoc', div_lt_iff₀ (by positivity)]
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
          have : A * a ^ 2 * n ≤ A * a ^ 2 * (n : ℝ) ^ 2 := by gcongr
          nlinarith
      _ = ENNReal.ofReal (a ^ 2 * J) * (ENNReal.ofReal (1 / 2) * omw a (ln 0)) := by rw [hA, ENNReal.ofReal_mul (p := a ^ 2 * J) (by positivity), ENNReal.ofReal_mul (p := 1 / 2) (by norm_num), omw_enn]
      _ ≤ _ := mul_le_mul_right ((mul_le_mul_left g _).trans (HI_one _ a (ln n) (ln 0))) _

/-! ### The response as an average in a state -/

/-- For every state with two-point function `G`. -/
lemma resp_int {G : Z4 → Z4 → ℝ≥0∞} (ha : 0 < a) (h1 : a ≤ 1) {B : ℝ} (B0 : 0 ≤ B) (bd : ∀ x y, G x y ≤ ENNReal.ofReal B) {σ : ProbabilityMeasure (FlatTriviality.Site → ℝ)}
    (h : ∀ x y, Integrable (fun φ : FlatTriviality.Site → ℝ => φ x * φ y) (σ : Measure (FlatTriviality.Site → ℝ)) ∧ ∫ φ, φ x * φ y ∂(σ : Measure (FlatTriviality.Site → ℝ)) = (G x y).toReal) (x : Z4) :
    ∫ φ, φ x * FlatTriviality.sphField a 1 φ ∂(σ : Measure (FlatTriviality.Site → ℝ)) = (HI G a x).toReal := by
  have ft : ∀ x y, G x y ≠ ∞ := fun x y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bd x y)
  have gB : ∀ x y, (G x y).toReal ≤ B := fun x y => (ENNReal.toReal_mono ENNReal.ofReal_ne_top (bd x y)).trans_eq (ENNReal.toReal_ofReal B0)
  have so : Summable fun y : Z4 => Om a y ^ 3 := by
    have := ENNReal.tsum_coe_ne_top_iff_summable.1 (om_top ha h1)
    exact (NNReal.summable_coe.2 this).congr fun y => omw_coe a y
  have ab : ∀ y, ∫ φ, |φ x * φ y| ∂(σ : Measure (FlatTriviality.Site → ℝ)) ≤ B := fun y => by
    calc _ ≤ ∫ φ, (φ x * φ x + φ y * φ y) / 2 ∂(σ : Measure (FlatTriviality.Site → ℝ)) := by
          refine integral_mono (h x y).1.abs (((h x x).1.add (h y y).1).div_const 2) fun φ => ?_
          dsimp only
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (φ x - φ y), sq_nonneg (φ x + φ y)]
      _ = ((G x x).toReal + (G y y).toReal) / 2 := by rw [integral_div, integral_add (h x x).1 (h y y).1, (h x x).2, (h y y).2]
      _ ≤ B := by linarith [gB x x, gB y y]
  have e1 : ∀ φ : FlatTriviality.Site → ℝ, φ x * FlatTriviality.sphField a 1 φ = ∑' y, Om a y ^ 3 * (φ x * φ y) := fun φ => by
    unfold FlatTriviality.sphField
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    have : FlatTriviality.conf (fun i => a * y i) = Om a y := FlatTriviality.cf_Om a y
    rw [this, _root_.one_apply]; ring
  simp only [e1]
  have nn : ∀ y : Z4, 0 ≤ Om a y ^ 3 := fun y => by have := Om_pos a y; positivity
  have H := hasSum_integral_of_summable_integral_norm (μ := (σ : Measure (FlatTriviality.Site → ℝ))) (F := fun (y : Z4) φ => Om a y ^ 3 * (φ x * φ y)) (fun y => (h x y).1.const_mul _)
    (Summable.of_nonneg_of_le (fun y => integral_nonneg fun _ => norm_nonneg _) (fun y => by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (nn y)]
      simp only [← abs_mul]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ab y) (nn y)) (so.mul_right B))
  rw [← H.tsum_eq]
  unfold HI
  rw [ENNReal.tsum_toReal_eq fun y => ENNReal.mul_ne_top (ft x y) ENNReal.coe_ne_top]
  refine tsum_congr fun y => ?_
  rw [integral_const_mul, (h x y).2, ENNReal.toReal_mul, ENNReal.coe_toReal, omw_coe, mul_comm]

/-- The least bound is the supremum. -/
lemma lub {G : ℝ → Z4 → Z4 → ℝ≥0∞} {t : ℝ} (ha : 0 < a) (h1 : a ≤ 1) {B : ℝ} (bd : ∀ x y, G t x y ≤ ENNReal.ofReal B) {c : ℝ} (c0 : 0 ≤ c) (b : Bd J a G t c) (low : ∀ c', 0 ≤ c' → c' < c → ¬ Bd J a G t c')
    {r : Z4 → ℝ} (hr : ∀ x, r x = J * a ^ 2 * (HI (G t) a x).toReal / Om a x) : IsLUB (Set.range r) c := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have key : ∀ c, 0 ≤ c → ∀ x, (ENNReal.ofReal (a ^ 2 * J) * HI (G t) a x ≤ ENNReal.ofReal c * ENNReal.ofReal (Om a x) ↔ r x ≤ c) := fun c c0 x => by
    have o := Om_pos a x
    rw [hr, div_le_iff₀ o, ← ENNReal.ofReal_toReal (HI_fin ha h1 bd x), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul c0, ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_comm (a ^ 2)]
  refine ⟨?_, fun d hd => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (key c c0 x).1 (b x)
  · by_contra! k
    have d0 : 0 ≤ d := by
      refine le_trans ?_ (hd ⟨0, rfl⟩)
      rw [hr]; have := Om_pos a (0 : Z4); positivity
    exact low d d0 k fun x => (key d d0 x).2 (hd ⟨x, rfl⟩)

end DSTriviality.Tune

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS DSTriviality.Tune
open Spin (Om Om_pos)

/-- **Every large enough response is reached: Ising spins with the mass in the bonds.** -/
theorem tune_ising : Tunable isingSpin bondK := by
  have ci := crit_iff (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  have J0 : 0 < Jc (Spin.ising 1) := Jc_pos (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  refine ⟨cR c₄ + 1, by positivity, fun J a hJ a0 a1 Sig hS => ?_⟩
  obtain rfl := (ci J).1 hJ
  set J := Jc (Spin.ising 1)
  have S0 : 0 < Sr J 0 a := S_pos a0 a1 le_rfl J0
  have eS : SP J (flat (isG0 J)) a = ENNReal.ofReal (Sr J 0 a) := by
    have f0 : SP J (flat (isG0 J)) a ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S0_le (J := J) a0 a1 (F.pos h2) h1.le F.C1 F.C1')
    rw [← ENNReal.ofReal_toReal f0, flat_fun, ← isG_zero a]; rfl
  have b0 : Bd J a (fun t => isG J t a) 0 (Sig * Sr J 0 a) := fun x => by
    have := resp_flat (J := J) a0 a1 (F.pos h2) h4.le F.C3 F.C4 x
    rw [eS, flat_fun, ← isG_zero a] at this
    refine this.trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_mul (by have := (cR c₄).2; linarith)]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_trans (le_add_of_nonneg_right zero_le_one) hS)
  obtain ⟨t, t0, b, low⟩ := (ising_fam J0 a0).tune a0 a1 b0
  have eK : bondK J a (2 - t) = bond J t a := by ext x y; rw [bondK_cp _ t0, cp_bond]
  refine ⟨t, t0, by rw [eK]; exact ising_existsK _ _ _, fun μ σ hμ hσ => ?_⟩
  obtain ⟨μ', s, e⟩ := ising_state (J := J) hμ
  obtain ⟨σ', s', e'⟩ := ising_stateK (J := J) (t := t) (a := a) (fun x y => by rw [eK]) hσ
  have u : unitS J a μ = Sr J 0 a := by
    unfold unitS
    rw [e, inc_emb.measurableEmbedding.integral_map, S4.ising_S a0 a1 le_rfl (is_state a s), S4.sq_unit]
  have bd : ∀ x y, isG J t a x y ≤ ENNReal.ofReal 1 := fun x y => by simpa using isG_le_one t0 x y
  rw [u]
  refine lub (G := fun t => isG J t a) a0 a1 bd (mul_nonneg (by have := (cR c₄).2; linarith) S0.le) b low fun x => ?_
  unfold respS
  rw [cf_Om, resp_int a0 a1 zero_le_one bd (fun x y => ?_) x]
  rw [e']
  exact ⟨(inc_emb.measurableEmbedding.integrable_map_iff).2 (show Integrable (fun s : Conf => (s x : ℝ) * s y) (σ' : Measure Conf) from cont_int _ (by fun_prop) _), by
    rw [inc_emb.measurableEmbedding.integral_map]; exact state_two t0 s' x y⟩

lemma tune_phi_from {l : ℝ} (hl : 0 < l) (m : ℝ) (b : Bool) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr b t) a x y)
    {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} (h1 : 0 < C₁) (h2 : 0 < c₂) (h4 : 0 < c₄) (F : Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (GS.nphi l (2 * m))) (Phi4.phG0 l (2 * m) (Jc (GS.nphi l (2 * m))))) :
    ∀ J a, Critical (phiSpin l m) J → 0 < a → a ≤ 1 → ∀ Sig, (cR c₄ : ℝ) + 1 ≤ Sig → ∃ t, 0 ≤ t ∧ (∃ σ, StateK (phiSpin l m) (K J a (2 - t)) σ) ∧
      ∀ μ σ, State (phiSpin l m) J μ → StateK (phiSpin l m) (K J a (2 - t)) σ → IsLUB (Set.range (respS J a σ)) (Sig * unitS J a μ) := by
  have g : ∀ J V F, gibbs (GS.nphi l (2 * m)) J V F = gibbs (phiSpin l m) J V F := gibbs_phi hl m
  have cc : ∀ J, Critical (phiSpin l m) J ↔ J = Jc (GS.nphi l (2 * m)) := fun J => by
    rw [← crit_iff (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)]
    unfold Critical AtMostCritical Subcrit
    simp only [g]
  have st : ∀ {μ}, State (phiSpin l m) (Jc (GS.nphi l (2 * m))) μ → Phi4.IsState l (2 * m) (Jc (GS.nphi l (2 * m))) 0 1 μ := fun {μ} hμ => by
    obtain ⟨m', hm, st⟩ := hμ
    refine ⟨hl, m', hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m' k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m' k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g]
    rfl
  have J0 : 0 < Jc (GS.nphi l (2 * m)) := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  intro J a hJ a0 a1 Sig hS
  obtain rfl := (cc J).1 hJ
  set J := Jc (GS.nphi l (2 * m))
  have z : dr b 0 = 0 := by cases b <;> rfl
  have S0 : 0 < Phi4.Sr l (2 * m) J 0 a := Phi4.S_pos hl a0 a1 le_rfl J0
  have eS : SP J (flat (Phi4.phG0 l (2 * m) J)) a = ENNReal.ofReal (Phi4.Sr l (2 * m) J 0 a) := by
    have f0 : SP J (flat (Phi4.phG0 l (2 * m) J)) a ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S0_le (J := J) a0 a1 (F.pos h2) h1.le F.C1 F.C1')
    rw [← ENNReal.ofReal_toReal f0, Phi4.flat_fun hl, ← Phi4.phG_zero a]; rfl
  have b0 : Bd J a (fun t => Phi4.phG l (2 * m) J (dr b t) a) 0 (Sig * Phi4.Sr l (2 * m) J 0 a) := fun x => by
    have := resp_flat (J := J) a0 a1 (F.pos h2) h4.le F.C3 F.C4 x
    rw [eS, Phi4.flat_fun hl, ← Phi4.phG_zero a] at this
    dsimp only
    rw [z]
    refine this.trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_mul (by have := (cR c₄).2; linarith)]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_trans (le_add_of_nonneg_right zero_le_one) hS)
  obtain ⟨t, t0, bb, low⟩ := (phi_fam hl (2 * m) b J0 a0).tune a0 a1 b0
  have d0 := dr_nonneg b t0
  refine ⟨t, t0, ?_, fun μ σ hμ hσ => ?_⟩
  · obtain ⟨σ, h⟩ := Phi4.exists_state (mu := 2 * m) (J := J) (t := dr b t) (a := a) hl d0
    exact ⟨σ, (phi_stateK hl fun x y => hK J t a x y t0).2 h⟩
  have s' := (phi_stateK hl fun x y => hK J t a x y t0).1 hσ
  have u : unitS J a μ = Phi4.Sr l (2 * m) J 0 a := by
    unfold unitS
    rw [S4.phi_S hl (2 * m) a0 a1 le_rfl (ph_state a (st hμ)), S4.sq_unit]
  have bd := Phi4.phG_le (mu := 2 * m) (J := J) (a := a) hl d0
  rw [u]
  refine lub (G := fun t => Phi4.phG l (2 * m) J (dr b t) a) a0 a1 bd (mul_nonneg (by have := (cR c₄).2; linarith) S0.le) bb low fun x => ?_
  unfold respS
  rw [cf_Om, resp_int a0 a1 (zero_le_one.trans (GS.MB_pos hl d0)) bd (fun x y => ⟨?_, Phi4.state_two d0 s' x y⟩) x]
  obtain ⟨_, _, _, L⟩ := Phi4.state_lim s' d0
  exact (L (((Phi4.loc_coord x).mono (u := {x, y}) (by simp)).mul ((Phi4.loc_coord y).mono (by simp)))).1

lemma tune_phi {l : ℝ} (hl : 0 < l) (m : ℝ) (b : Bool) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr b t) a x y) : Tunable (phiSpin l m) K := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl (2 * m)
  exact ⟨cR c₄ + 1, by positivity, tune_phi_from hl m b hK h1 h2 h4 F⟩

/-- **Every large enough response is reached: `φ⁴` with the mass in a site term.** -/
theorem tune_phi_site {l : ℝ} (hl : 0 < l) (b : ℝ) : Tunable (phiSpin l b) siteK := tune_phi hl b false fun J t a x y _ => siteK_cp J t a x y

/-- **Every large enough response is reached: `φ⁴` with the mass in the bonds.** -/
theorem tune_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : Tunable (phiSpin l b) bondK := tune_phi hl b true fun J _ a x y ht => bondK_cp J ht a x y

end FlatTriviality
