module

public import DSTriviality.StatementAdS2
public import DSTriviality.BridgeAdS
public import DSTriviality.DomLow
public import DSTriviality.LowEst

/-!
# Anti-de Sitter space: the limits are not zero

`ads2_phi`, `ads2_ising`: the statements of `StatementAdS2.lean` hold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb zb_mono nrm nrm_le le_nrm Conf chiB zb_card)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

/-- What is needed in addition to `Good`. -/
structure Good2 (ρ ρ' : Measure ℝ) : Prop where
  add : Nadd ρ'
  refl : ReflLaw ρ'
  fin : ∀ J x, SS ρ' J x ≠ ∞
  low : ∃ c C : ℝ, 1 ≤ c ∧ ∀ J, AtMostCritical ρ J → Low (GJ ρ' J.toNNReal) J.toNNReal c C
  pos : ∀ J L μ, AtMostCritical ρ J → State ρ J μ → 8 ≤ L → 0 < Sig μ L

/-- The mass term is at most `J (B + 2)/(u₃ v₃)`, for `u = v` and neighbours. -/
def MassLe (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 B, 0 ≤ J → -2 ≤ M2 → M2 ≤ B → ∀ u v : Z4, HS u → HS v →
  fl J.toNNReal u v - K J M2 u v ≤ if nrm (u - v) ≤ 1 then J * (B + 2) / ((u 3 : ℝ) * v 3) else 0

lemma one_cSl : 1 ≤ cSl := by unfold cSl; nlinarith [Real.pi_gt_three]

/-- The constants depend only on a bound for `J_c ⟨φ_0²⟩`. -/
lemma low_from {ρ : Measure ℝ} (hρ : Spin.Law ρ) (hL : GS.LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {C₁ : ℝ} (hC : (Jc ρ : ℝ) * (SS ρ (Jc ρ) 0).toReal ≤ C₁) {J : ℝ≥0} (hJ : J ≤ Jc ρ) :
    Low (GJ ρ J) J cSl (cSl * (81 * C₁)) := by
  have c1 := one_cSl
  have mo : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → GJ ρ J y ≤ GJ ρ J x := fun x y h => ENNReal.toReal_mono (fin _ _) (S_mono hρ x y h)
  have sl := slide_le hρ hL fin bd hJ
  refine ⟨fun _ => ENNReal.toReal_nonneg, mo, fun v w h => ENNReal.toReal_mono (fin _ _) (S_four hρ h), sl, J.2, fun r hr => ?_⟩
  have z : (J : ℝ) * GJ ρ J 0 ≤ C₁ := (mul_le_mul (by exact_mod_cast hJ) (ENNReal.toReal_mono (fin _ _) (SS_le hρ hJ 0)) ENNReal.toReal_nonneg (NNReal.coe_nonneg _)).trans hC
  have o : chiB (GJ ρ J) 1 ≤ 81 * GJ ρ J 0 := by
    refine (Finset.sum_le_card_nsmul _ _ (GJ ρ J 0) fun v _ => mo 0 v fun i => by simp).trans (le_of_eq ?_)
    rw [zb_card, nsmul_eq_mul]; norm_num
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have s := sl 1 r le_rfl hr
  rw [Nat.cast_one, one_pow, div_one, div_le_iff₀ (by positivity)] at s
  have c0 : 0 ≤ cSl := by linarith
  have J0 : (0 : ℝ) ≤ J := J.2
  calc (J : ℝ) * chiB (GJ ρ J) r ≤ J * (cSl * (81 * GJ ρ J 0) * (r : ℝ) ^ 2) := by gcongr; exact s.trans (by gcongr)
    _ = cSl * (81 * (J * GJ ρ J 0)) * (r : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

lemma low_sl {ρ : Measure ℝ} (hρ : Spin.Law ρ) (hL : GS.LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) :
    ∃ C : ℝ, Low (GJ ρ (Jc ρ)) (Jc ρ) cSl C := ⟨_, low_from hρ hL fin bd le_rfl le_rfl⟩

lemma low_of {ρ : Measure ℝ} (hρ : Spin.Law ρ) (hL : GS.LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) :
    ∃ c C : ℝ, 1 ≤ c ∧ ∀ J : ℝ≥0, J ≤ Jc ρ → Low (GJ ρ J) J c C :=
  ⟨cSl, _, one_cSl, fun _ hJ => low_from hρ hL fin bd le_rfl hJ⟩

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K) (hM : MassLe K)

include g g2 in
/-- The size of the flat field. -/
lemma sig_up {J : ℝ} (hJ : AtMostCritical ρ J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State ρ J μ) {L : ℕ} (hL : 1 ≤ L) : Sig μ L ≤ 81 * (L : ℝ) ^ 4 * chiB (GJ ρ' J.toNNReal) (2 * L) := by
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  obtain ⟨m, hm, st⟩ := h
  have l := (lim_iff N g.same (K := fl J.toNNReal) (V := fun i => cube (m i)) (μ := μ)).2 fun F => by simpa only [flat_K ρ hJ.1.le] using st F
  have t := (lim_loc N (below_fl J.toNNReal) hM (exh_cube hm) l ((Phi4.loc_lin (cube L) fun _ => 1).pow 2)).2
  have e : Sig μ L = ∫ σ, (∑ x ∈ cube L, 1 * σ x) ^ 2 ∂(μ : Measure Cfg) := by unfold Sig; simp only [one_mul]
  rw [e]
  refine le_of_tendsto t (((exh_cube hm).sub (s := cube L) fun _ _ => trivial).mono fun i hi => ?_)
  rw [law_two N.law _ _ hi]
  have row : ∀ x ∈ cube L, ∑ y ∈ cube L, (1 : ℝ) * 1 * Spin.gV ρ' (fl J.toNNReal) (cube (m i)) x y ≤ chiB (GJ ρ' J.toNNReal) (2 * L) := fun x hx => by
    calc _ ≤ ∑ y ∈ cube L, GJ ρ' J.toNNReal (x - y) := Finset.sum_le_sum fun y _ => by rw [one_mul, one_mul]; exact gV_le_lim N.law (g2.fin _) _ x y
      _ = ∑ z ∈ (cube L).image fun y => x - y, GJ ρ' J.toNNReal z := (Finset.sum_image fun a _ b _ h => by simpa using h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
          have a := Current.nrm_sub_le x y
          have b : nrm x ≤ L := mem_zb.1 hx
          have c : nrm y ≤ L := mem_zb.1 hy
          exact mem_zb.2 (by omega)) fun _ _ _ => ENNReal.toReal_nonneg
  refine (Finset.sum_le_card_nsmul _ _ _ row).trans ?_
  have c : (cube L).card = (2 * L + 1) ^ 4 := zb_card L
  rw [c, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  push_cast
  calc (2 * L + 1 : ℝ) ^ 4 ≤ (3 * L) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = _ := by ring

include hK hM in
/-- **The variance does not go to zero**, uniformly in the law: the constants depend on `c`, `C`, `B` and `f`. -/
theorem low_coreH {c C : ℝ} (c1 : 1 ≤ c) {B : ℝ} (hB : -2 ≤ B) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f)
    (f0 : ∀ y, 0 ≤ f y) (fn : ∃ y, f y ≠ 0) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ L₀ : ℕ, ∀ {ρ ρ' : Measure ℝ}, Good ρ ρ' → Good2 ρ ρ' → ∀ {J M2 L μ σ}, Low (GJ ρ' J.toNNReal) J.toNNReal c C → AtMostCritical ρ J → -2 ≤ M2 → M2 ≤ B → L₀ ≤ L → State ρ J μ → AdsState ρ (K J M2) σ →
      c₀ ≤ ∫ φ, TT (Sig μ L) L (ww f) φ ^ 2 ∂(σ : Measure Cfg) := by
  classical
  obtain ⟨p, hp⟩ := fn
  have p3 : 0 < p 3 := hf.2.2 (subset_tsupport f hp)
  -- the function is positive near `p`
  have w0 : ∀ y, 0 ≤ ww f y := fun y => by
    by_cases k : f y = 0
    · simp [ww, k]
    · have : 0 < y 3 := hf.2.2 (subset_tsupport f k)
      unfold ww; have := f0 y; positivity
  have wp : 0 < ww f p := mul_pos (by positivity) (lt_of_le_of_ne (f0 p) (Ne.symm hp))
  set a := ww f p / 2 with ha
  have a0 : 0 < a := half_pos wp
  obtain ⟨ε, ε0, hε⟩ := Metric.continuousAt_iff.1 (ww_cont hf).continuousAt a a0
  have near : ∀ y : Fin 4 → ℝ, (∀ i, |y i - p i| < ε) → a ≤ ww f y := fun y hy => by
    have := hε ((dist_pi_lt_iff ε0).2 fun i => by rw [Real.dist_eq]; exact hy i)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith
  obtain ⟨R, hR⟩ := supp_cube (ww_supp hf)
  -- constants
  have B2 : 0 ≤ B + 2 := by linarith
  obtain ⟨Q, Q8, est⟩ := est (C := C) c1 B2
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  set δ := min 1 (min (ε / 4) (p 3 / (4 * Q))) with hδ
  have δ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have δ1 : 2 * δ ≤ ε / 2 := by linarith [(min_le_right 1 _).trans (min_le_left (ε / 4) (p 3 / (4 * Q)))]
  have δ2 : Q * δ ≤ p 3 / 4 := by
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) Q0.le).trans (le_of_eq ?_); field_simp
  refine ⟨a ^ 2 * δ ^ 6 / (20736 * c), by positivity, ?_⟩
  have LR := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 8).and ((LR.eventually_ge_atTop (2 / δ)).and ((LR.eventually_gt_atTop (2 / ε)).and (LR.eventually_ge_atTop (12 / p 3)))))
  refine ⟨L₀, fun {ρ ρ'} g g2 {J M2 L μ σ} H crit M2l M2u LL sμ sσ => ?_⟩
  have N := g.nice
  obtain ⟨L8, L1, L2, L3⟩ := hL₀ L LL
  set l : ℝ := (L : ℝ) with hl
  have l0 : 0 < l := by have : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast L8
                        linarith
  rw [div_le_iff₀ δ0] at L1
  rw [div_lt_iff₀ ε0] at L2
  rw [div_le_iff₀ p3] at L3
  -- the cube
  set m := ⌊δ * l⌋₊ with hm
  have m1 : (m : ℝ) ≤ δ * l := Nat.floor_le (by positivity)
  have m2 : δ * l < m + 1 := Nat.lt_floor_add_one _
  have m3 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have m4 : δ * l ≤ 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast m3
    linarith
  set q : Z4 := fun i => ⌊p i * l⌋ with hq
  have q1 : ∀ i, (q i : ℝ) ≤ p i * l := fun i => Int.floor_le _
  have q2 : ∀ i, p i * l < q i + 1 := fun i => Int.lt_floor_add_one _
  have q3 : 0 ≤ q 3 := Int.floor_nonneg.2 (by positivity)
  set h := (q 3 / 2).toNat with hh
  have h1 : 2 * (h : ℤ) ≤ q 3 := by omega
  have h2 : q 3 ≤ 2 * (h : ℤ) + 1 := by omega
  have h3 : Q * m ≤ h := by
    have a1 : (q 3 : ℝ) ≤ 2 * h + 1 := by exact_mod_cast h2
    have a2 := q2 3
    have a3 : (Q : ℝ) * m ≤ p 3 / 4 * l := calc
      (Q : ℝ) * m ≤ Q * (δ * l) := by gcongr
      _ = Q * δ * l := by ring
      _ ≤ _ := by gcongr
    have : (Q : ℝ) * m ≤ h := by nlinarith
    exact_mod_cast this
  have inQ : ∀ x ∈ QQ q m, a ≤ ww f fun i => x i / L := fun x hx => near _ fun i => by
    have a1 := (le_nrm (x - q) i).trans (mem_QQ.1 hx)
    rw [Pi.sub_apply] at a1
    have a2 : |x i - q i| ≤ 2 * (m : ℤ) := by rw [Int.abs_eq_natAbs]; omega
    have a3 : |(x i : ℝ) - q i| ≤ 2 * m := by exact_mod_cast a2
    have a4 : |(x i : ℝ) - p i * l| ≤ 2 * m + 1 := by
      obtain ⟨b1, b2⟩ := abs_le.1 a3
      exact abs_le.2 ⟨by linarith [q1 i, q2 i], by linarith [q1 i, q2 i]⟩
    have e : (x i : ℝ) / l - p i = (x i - p i * l) / l := by field_simp
    change |(x i : ℝ) / l - p i| < ε
    rw [e, abs_div, abs_of_pos l0, div_lt_iff₀ l0]
    nlinarith
  -- the models
  set b := chiB (GJ ρ' J.toNNReal) m with hb
  have Jr : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ crit.1.le
  obtain ⟨e1, e2, e3⟩ := est H m3 h3 h1
  have Sp := g2.pos J L μ crit sμ L8
  have Su := sig_up g g2 crit sμ (by omega : 1 ≤ L)
  set S := Sig μ L with hS
  have mL : m ≤ 2 * L := by
    have : δ * l ≤ 1 * l := mul_le_mul_of_nonneg_right (min_le_left _ _) l0.le
    have : (m : ℝ) ≤ 2 * L := by linarith
    exact_mod_cast this
  have up := H.up m3 mL
  push_cast at up
  have m0 : (0 : ℝ) < m := by exact_mod_cast m3
  have Sb : S ≤ 1296 * c * l ^ 4 / δ ^ 2 * b := by
    have a1 : chiB (GJ ρ' J.toNNReal) (2 * L) ≤ 4 * c * l ^ 2 / (m : ℝ) ^ 2 * b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have b0 : 0 ≤ b := H.chi0 m
    have a2 : 4 * c * l ^ 2 / (m : ℝ) ^ 2 ≤ 16 * c / δ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) m4 2
      have c0 : 0 ≤ 4 * c := by linarith
      have := mul_le_mul_of_nonneg_left this c0
      nlinarith
    calc S ≤ 81 * l ^ 4 * chiB (GJ ρ' J.toNNReal) (2 * L) := Su
      _ ≤ 81 * l ^ 4 * (16 * c / δ ^ 2 * b) := by gcongr; exact a1.trans (by gcongr)
      _ = _ := by ring
  -- the lower bound
  obtain ⟨M, hMb⟩ := g.bdd J.toNNReal
  have lσ : IsLim N.law (K J M2) HS (σ) := by
    obtain ⟨m, hm, st⟩ := sσ
    exact ⟨_, exh_half hm, (lim_iff N g.same).2 st⟩
  have htp : ∀ x : Z4, 0 < ht (-(h : ℤ)) (3, false) x ↔ (h : ℤ) < x 3 := fun x => by simp [ht, sgq]
  have dom := fun x hx => ww_dom hf (by omega : 0 < L) x hx
  have key := low_state (J := J.toNNReal) (M := M) N g2.add g2.refl (g2.fin _) (hK J M2 crit.1.le M2l) hMb lσ (n := -(h : ℤ)) (q := (3, false))
    (fun x hx => by have := (htp x).1 hx; change 0 < x 3; omega) (Q := QQ q m) (s := {x ∈ zb (R * L) | HS x}) (fun x hx => (htp x).2 (by
      have := (le_nrm (x - q) 3).trans (mem_QQ.1 hx)
      rw [Pi.sub_apply] at this
      have := (Nat.mul_le_mul_right m Q8).trans h3
      omega)) (fun x hx => by
      have k : ww f (fun i => x i / L) ≠ 0 := by have := inQ x hx; linarith
      refine Finset.mem_filter.2 ⟨mem_zb.2 (nrm_le.2 fun i => ?_), dom x k⟩
      have := hR _ k i
      rw [abs_div, abs_of_pos l0, div_le_iff₀ l0] at this
      have t : |(x i : ℝ)| ≤ ((R * L : ℕ) : ℝ) := by rw [Nat.cast_mul]; exact this
      have t' : |x i| ≤ ((R * L : ℕ) : ℤ) := by exact_mod_cast t
      rw [Int.abs_eq_natAbs] at t'
      exact_mod_cast t') (fun x hx => (Finset.mem_filter.1 hx).2) (w := fun x => 1 / √S * ww f fun i => x i / L) (fun x => mul_nonneg (by positivity) (w0 _)) (c := 1 / √S * a) (by positivity)
    (fun x hx => mul_le_mul_of_nonneg_left (inQ x hx) (by positivity)) (E := 4 * (m : ℝ) ^ 4 * b) fun W hW => e3 (fun u hu => (htp u).1 (hW u hu)) fun u hu v hv => by
      have a1 := (htp u).1 (hW u hu)
      have a2 := (htp v).1 (hW v hv)
      rw [Jr]
      exact hM J M2 B crit.1.le M2l M2u u v (by change 0 < u 3; omega) (by change 0 < v 3; omega)
  have TL := TT_lin hR (by omega : 0 < L) dom S
  rw [TL]
  refine le_trans ?_ key
  have b1 : 8 * (m : ℝ) ^ 4 * b ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, (SS ρ' J.toNNReal (x - y)).toReal - ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, (SS ρ' J.toNNReal (x - rth (-(h : ℤ)) (3, false) y)).toReal - 4 * (m : ℝ) ^ 4 * b := by
    change _ ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, GJ ρ' J.toNNReal (x - y) - ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, GJ ρ' J.toNNReal (x - rth (-(h : ℤ)) (3, false) y) - _
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (sq_nonneg _))
  have sS : (1 / √S * a) ^ 2 = a ^ 2 / S := by rw [mul_pow, div_pow, one_pow, Real.sq_sqrt Sp.le]; ring
  rw [sS, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) Sp]
  have m5 : (δ * l) ^ 4 ≤ 16 * (m : ℝ) ^ 4 := (pow_le_pow_left₀ (by positivity) m4 4).trans (le_of_eq (by ring))
  have b0 : 0 ≤ b := H.chi0 m
  calc a ^ 2 * δ ^ 6 * S ≤ a ^ 2 * δ ^ 6 * (1296 * c * l ^ 4 / δ ^ 2 * b) := by gcongr
    _ = 1296 * c * a ^ 2 * b * (δ * l) ^ 4 := by field_simp
    _ ≤ 1296 * c * a ^ 2 * b * (16 * (m : ℝ) ^ 4) := by gcongr
    _ ≤ a ^ 2 * (8 * (m : ℝ) ^ 4 * b) * (20736 * c) := by
      have : 0 ≤ c * a ^ 2 * b * (m : ℝ) ^ 4 := by positivity
      nlinarith

include g g2 hK hM in
theorem low_core {B : ℝ} (hB : -2 ≤ B) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f)
    (f0 : ∀ y, 0 ≤ f y) (fn : ∃ y, f y ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ J M2 L μ σ, AtMostCritical ρ J → -2 ≤ M2 → M2 ≤ B → L₀ ≤ L → State ρ J μ → AdsState ρ (K J M2) σ →
      c ≤ ∫ φ, TT (Sig μ L) L (ww f) φ ^ 2 ∂(σ : Measure Cfg) := by
  obtain ⟨c, C, c1, low⟩ := g2.low
  obtain ⟨c₀, p, L₀, H⟩ := low_coreH (C := C) hK hM c1 hB hf f0 fn
  exact ⟨c₀, p, L₀, fun J M2 L μ σ crit h1 h2 h3 h4 h5 => H g g2 (low J crit) crit h1 h2 h3 h4 h5⟩

include g g2 hK hM in
/-- The bound along a sequence. -/
lemma low_seq {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : Seq ρ K J M2 L μ σ) {B : ℝ} (hB : ∀ n, M2 n ≤ B) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f)
    (f0 : ∀ y, 0 ≤ f y) (fn : ∃ y, f y ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ∫ φ, TT (Sig (μ n) (L n)) (L n) (ww f) φ ^ 2 ∂(σ n : Measure Cfg) := by
  obtain ⟨c, c0, L₀, h⟩ := low_core g g2 hK hM ((s.mass 0).trans (hB 0)) hf f0 fn
  exact ⟨c, c0, (s.scale.eventually_ge_atTop L₀).mono fun n hn => h _ _ _ _ _ (s.crit n) (s.mass n) (hB n) hn (s.flat n) (s.ads n)⟩

end main

/-- Characteristic functions of a variable divided by its standard deviation, along a sequence. -/
lemma std_lim {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)] {X : ℕ → Ω → ℝ} (hX : ∀ᶠ n in atTop, MemLp (X n) 2 (P n)) {c C : ℝ} (c0 : 0 < c)
    (lo : ∀ᶠ n in atTop, c ≤ ∫ ω, X n ω ^ 2 ∂P n) (up : ∀ᶠ n in atTop, ∫ ω, X n ω ^ 2 ∂P n ≤ C)
    (h : ∀ u : ℝ, Tendsto (fun n => ∫ ω, Complex.exp ((u * X n ω : ℝ) * Complex.I) ∂P n - (Real.exp (-(∫ ω, X n ω ^ 2 ∂P n) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (u * (X n ω / √(∫ ω, X n ω ^ 2 ∂P n)) : ℝ)) ∂P n) atTop (𝓝 (Real.exp (-u ^ 2 / 2))) := by
  set V : ℕ → ℝ := fun n => ∫ ω, X n ω ^ 2 ∂P n with hV
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have mem : ∀ᶠ m in atTop, V (ns m) ∈ Set.Icc c C := hns.eventually (lo.and up)
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' (x := fun m => V (ns m)) mem.frequently
  refine ⟨φ, ?_⟩
  have v0 : 0 < v := c0.trans_le hv.1
  have sub : Tendsto (fun m => ns (φ m)) atTop atTop := hns.comp hφ.tendsto_atTop
  set w := u / √v with hw
  -- the fixed argument `w`
  have l1 := (h w).comp sub
  have l2 : Tendsto (fun m => (Real.exp (-V (ns (φ m)) * w ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * w ^ 2 / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((Lv.neg.mul_const _).div_const 2))
  have l3 := l1.add l2
  have e1 : -v * w ^ 2 / 2 = -u ^ 2 / 2 := by rw [hw, div_pow, Real.sq_sqrt v0.le]; field_simp
  rw [zero_add, e1] at l3
  -- the difference
  have ls : Tendsto (fun m => |u / √(V (ns (φ m))) - w| * √C) atTop (𝓝 0) := by
    have a : Tendsto (fun m => u / √(V (ns (φ m)))) atTop (𝓝 (u / √v)) := tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp Lv) (Real.sqrt_pos.2 v0).ne'
    have := ((a.sub_const w).abs).mul_const √C
    rwa [← hw, sub_self, abs_zero, zero_mul] at this
  have l4 : Tendsto (fun m => ∫ ω, Complex.exp (Complex.I * (u * (X (ns (φ m)) ω / √(V (ns (φ m)))) : ℝ)) ∂P (ns (φ m)) - ∫ ω, Complex.exp ((w * X (ns (φ m)) ω : ℝ) * Complex.I) ∂P (ns (φ m))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ls
    filter_upwards [sub.eventually hX, sub.eventually up] with m hm hu
    set n := ns (φ m)
    have aX : AEStronglyMeasurable (X n) (P n) := hm.aestronglyMeasurable
    have i1 : ∀ t : ℝ, Integrable (fun ω => Complex.exp ((t * X n ω : ℝ) * Complex.I)) (P n) := fun t => by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
      have ct : Continuous fun x : ℝ => Complex.exp ((t * x : ℝ) * Complex.I) := by fun_prop
      exact ct.comp_aestronglyMeasurable aX
    have e : ∀ ω, Complex.exp (Complex.I * (u * (X n ω / √(V n)) : ℝ)) = Complex.exp ((u / √(V n) * X n ω : ℝ) * Complex.I) := fun ω => by rw [mul_comm]; congr 3; ring
    simp only [e]
    rw [← integral_sub (i1 _) (i1 _)]
    have iX : Integrable (X n) (P n) := hm.integrable one_le_two
    have iX2 : Integrable (fun ω => X n ω ^ 2) (P n) := hm.integrable_sq
    have pt : ∀ ω, ‖Complex.exp ((u / √(V n) * X n ω : ℝ) * Complex.I) - Complex.exp ((w * X n ω : ℝ) * Complex.I)‖ ≤ |u / √(V n) - w| * |X n ω| := fun ω => by
      have : Complex.exp ((u / √(V n) * X n ω : ℝ) * Complex.I) - Complex.exp ((w * X n ω : ℝ) * Complex.I)
          = Complex.exp ((w * X n ω : ℝ) * Complex.I) * (Complex.exp (Complex.I * ((u / √(V n) - w) * X n ω : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (norm_integral_le_of_norm_le (iX.abs.const_mul _) (ae_of_all _ pt)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hu)
    -- `(E|X|)² ≤ E X²`
    have nn := integral_nonneg (μ := P n) (f := fun ω => (|X n ω| - ∫ ω, |X n ω| ∂P n) ^ 2) fun _ => sq_nonneg _
    set E := ∫ ω, |X n ω| ∂P n with hE
    have ex : ∀ ω, (|X n ω| - E) ^ 2 = X n ω ^ 2 - 2 * E * |X n ω| + E ^ 2 := fun ω => by rw [sub_sq, sq_abs]; ring
    simp only [ex] at nn
    rw [integral_add (f := fun ω => X n ω ^ 2 - 2 * E * |X n ω|) (iX2.sub (iX.abs.const_mul _)) (integrable_const _), integral_sub iX2 (iX.abs.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul, ← hE] at nn
    linarith
  have l5 := l4.add l3
  rw [zero_add] at l5
  refine l5.congr fun m => ?_
  simp only [Function.comp_apply]
  change _ + (_ - (Real.exp (-V (ns (φ m)) * w ^ 2 / 2) : ℂ) + _) = _
  ring

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K) (hM : MassLe K)

include g g2 in
theorem refl_ineq : ReflIneq ρ := by
  intro J V J0 hV x hx y hy x0 y0
  have fe : ∀ z : Z4, rth 0 (3, false) z = flip z := fun z => by unfold rth sgq Spin.refl flip; simp
  have hp : ∀ z : Z4, 0 < ht 0 (3, false) z ↔ 0 < z 3 := fun z => by simp [ht, sgq]
  have se : side 0 (3, false) V = V.filter fun x => 0 < x 3 := Finset.filter_congr fun z _ => hp z
  have G : ∀ (W : Finset Site) (a b : Site), a ∈ W → b ∈ W → Spin.gV ρ' (fl J.toNNReal) W a b = gibbs ρ J W fun φ => φ a * φ b := fun W a b ha hb => by
    rw [gV_in ha hb, ← flat_K ρ J0, ← g.same.1, ← gibbsK_ev]
    unfold Spin.G; congr 1; ext φ
    rw [Phi4.ext_in φ ⟨a, ha⟩, Phi4.ext_in φ ⟨b, hb⟩]
  have k := g2.refl 0 (3, false) J.toNNReal V (fun z hz => by rw [fe]; exact hV z hz) x (Finset.mem_filter.2 ⟨hx, (hp x).2 x0⟩) y (Finset.mem_filter.2 ⟨hy, (hp y).2 y0⟩)
  rw [se, fe, G V x y hx hy, G V x _ hx (hV y hy), G _ x y (Finset.mem_filter.2 ⟨hx, x0⟩) (Finset.mem_filter.2 ⟨hy, y0⟩)] at k
  exact k

include hK in
/-- Normal limits after division by the standard deviation, from a lower bound. -/
theorem normal_allH {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) {c : ℝ} (c0 : 0 < c)
    (lo : ∀ᶠ n in atTop, c ≤ ∫ φ, TT (Sig (μ n) (L n)) (L n) (ww f) φ ^ 2 ∂(σ n : Measure Cfg)) (u : ℝ) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * (TA (Sig (μ n) (L n)) (L n) f φ / √(∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) : ℝ))
      ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-u ^ 2 / 2))) := by
  simp only [TA_TT hf]
  obtain ⟨⟨C, hC⟩, b⟩ := near_core hK s (ww_cont hf) (ww_supp hf) fun L hL => ww_dom hf hL
  refine std_lim (P := fun n => (σ n : Measure Cfg)) (X := fun n => TT (Sig (μ n) (L n)) (L n) (ww f)) ?_ c0 lo hC b u
  filter_upwards [s.scale.eventually_gt_atTop 0] with n hn
  obtain ⟨t, w, h⟩ := TT_meas (ww_supp hf) hn (Sig (μ n) (L n))
  obtain ⟨M, hMb⟩ := (s.good n).bdd (J n).toNNReal
  obtain ⟨m, hm, st⟩ := s.ads n
  have := lim_int (s.good n).nice (hK _ _ (s.J0 n) (s.mass n)) hMb ⟨_, exh_half hm, (lim_iff (s.good n).nice (s.good n).same).2 st⟩ ((lin_loc t w).pow 2)
  rw [h]
  exact (memLp_two_iff_integrable_sq (lin_loc t w).1.measurable.aestronglyMeasurable).2 this

/-- Linear combinations of test functions inside. -/
lemma comb_inside {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, Inside (f i)) (c : Fin k → ℝ) : Inside fun y => ∑ i, c i * f i y := by
  have t : tsupport (fun y => ∑ i, c i * f i y) ⊆ ⋃ i, tsupport (f i) := by
    refine closure_minimal (fun y hy => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  exact ⟨continuous_finsetSum _ fun i _ => (hf i).1.const_mul _, (isCompact_iUnion fun i => (hf i).2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) t,
    t.trans (Set.iUnion_subset fun i => (hf i).2.2)⟩

include hK in
/-- Limits that are not zero, from a lower bound. -/
theorem nonzero_allH {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, Inside (f i))
    {ν : ProbabilityMeasure (Fin k → ℝ)} (lim : ToLaw L μ σ f ν) (c : Fin k → ℝ) {d : ℝ} (d0 : 0 < d)
    (hd : ∀ᶠ n in atTop, d ≤ ∫ φ, TT (Sig (μ n) (L n)) (L n) (ww fun y => ∑ i, c i * f i y) φ ^ 2 ∂(σ n : Measure Cfg)) :
    ∃ v : ℝ≥0, 0 < v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨v, e, h⟩ := gauss_var hK s hf lim c
  have w : ww (fun y => ∑ i, c i * f i y) = fun y => ∑ i, c i * ww (f i) y := by
    ext y; unfold ww; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [w] at hd
  exact ⟨v, by exact_mod_cast d0.trans_le (h d hd), e⟩

include g g2 hK hM in
theorem ads2_all : Ads2 ρ K := by
  refine ⟨refl_ineq g g2, fun B f hf f0 fn => ?_, fun J M2 L μ σ s B hB f hf f0 fn u => ?_, fun J M2 L μ σ s B hB k f hf ν lim c c0 cn => ?_⟩
  · simp only [TA_TT hf]
    rcases lt_or_ge B (-2) with h | h
    · exact ⟨1, one_pos, 0, fun J M2 L μ σ _ h1 h2 => by linarith⟩
    · exact low_core g g2 hK hM h hf f0 fn
  · obtain ⟨c, c0, lo⟩ := low_seq g g2 hK hM s hB hf f0 fn
    exact normal_allH hK (seq_fixH g s) hf c0 lo u
  · obtain ⟨d, d0, hd⟩ := low_seq g g2 hK hM s hB (comb_inside hf c) c0 cn
    exact nonzero_allH hK (seq_fixH g s) hf lim c d0 hd

end main

/-! ### The two models -/

lemma nbr_near {u v : Site} (h : nbr u v) : nrm (u - v) ≤ 1 := nrm_le.2 fun i => by
  have := Finset.single_le_sum (f := fun i => (u i - v i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Pi.sub_apply]; exact this.trans (le_of_eq h)

lemma mass_phi : MassLe phiK := by
  intro J M2 B J0 h1 h2 u v hu hv
  have a : (0 : ℝ) < u 3 := by exact_mod_cast (show 0 < u 3 from hu)
  have b : (0 : ℝ) < v 3 := by exact_mod_cast (show 0 < v 3 from hv)
  have p : 0 ≤ if nrm (u - v) ≤ 1 then J * (B + 2) / ((u 3 : ℝ) * v 3) else 0 := by
    split_ifs
    · exact div_nonneg (mul_nonneg J0 (by linarith)) (by positivity)
    · exact le_rfl
  unfold phiK fl
  rw [Real.coe_toNNReal _ J0]
  by_cases k : nbr u v
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff u v).1 k), sub_self]; exact p
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff u v).2 h)]
    by_cases e : u = v
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (by rw [sub_self, Current.nrm_zero]; exact zero_le_one), zero_sub, neg_neg, sq]
      gcongr
    · rw [ite_eq_right e, sub_zero]; exact p

lemma mass_ising : MassLe isingK := by
  intro J M2 B J0 h1 h2 u v hu hv
  have a : (0 : ℝ) < u 3 := by exact_mod_cast (show 0 < u 3 from hu)
  have b : (0 : ℝ) < v 3 := by exact_mod_cast (show 0 < v 3 from hv)
  unfold isingK fl
  rw [Real.coe_toNNReal _ J0]
  by_cases k : nbr u v
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff u v).1 k), ite_eq_left (nbr_near k)]
    have m := le_max_right 0 (1 - (M2 + 2) / (8 * (u 3 : ℝ) * (v 3 : ℝ)))
    have t : (M2 + 2) / (8 * (u 3 : ℝ) * (v 3 : ℝ)) ≤ (B + 2) / ((u 3 : ℝ) * v 3) := by
      refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
      have : 0 < (u 3 : ℝ) * v 3 := by positivity
      nlinarith
    rw [mul_div_assoc]
    nlinarith
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff u v).2 h), sub_zero]
    split_ifs
    · exact div_nonneg (mul_nonneg J0 (by linarith)) (by positivity)
    · exact le_rfl

lemma good2_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : Good2 (phiSpin l b) (GS.nphi l (2 * b)) := by
  obtain ⟨c, C, c1, h⟩ := low_of (GS.nphi_law hl) (GS.lieb_phi hl (2 * b)) (fin_phi hl _) (Flat.bdd_phi hl _)
  refine ⟨nadd_phi hl _, refl_phi hl _, fin_phi hl _, ⟨c, C, c1, fun J hJ => h _ (crit_phi_le hl b hJ)⟩, fun J L μ hJ hμ hL => ?_⟩
  obtain ⟨d, d0, lw⟩ := phi_low' hl (2 * b)
  have J0 : 0 < J.toNNReal := Real.toNNReal_pos.2 hJ.1
  have k := lw J0 (crit_phi_le hl b hJ) (state_phi hl b hJ.1 hμ) hL
  have L1 : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have S0 := Phi4.S_pos (mu := 2 * b) (t := 0) hl (a := 1 / (L : ℝ)) (by positivity) ((div_le_one (by linarith)).2 (by linarith)) le_rfl J0
  by_contra q
  exact absurd ((mul_pos d0 S0).trans_le k) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 q)))

lemma good2_ising : Good2 isingSpin (Spin.ising 1) := by
  obtain ⟨c, C, c1, h⟩ := low_of (Spin.ising_law 1) GS.lieb_ising fin_ising Flat.bdd_ising
  refine ⟨nadd_ising, refl_ising, fin_ising, ⟨c, C, c1, fun J hJ => h _ (le_Jc (Spin.ising_law 1) Flat.bdd_ising hJ)⟩, fun J L μ hJ hμ hL => ?_⟩
  obtain ⟨d, d0, lw⟩ := ising_low'
  have J0 : 0 < J.toNNReal := Real.toNNReal_pos.2 hJ.1
  obtain ⟨μ', st, em⟩ := ising_state (J := J.toNNReal) (μ := μ) (by rw [Real.coe_toNNReal _ hJ.1.le]; exact hμ)
  have k := lw J0 (le_Jc (Spin.ising_law 1) Flat.bdd_ising hJ) st hL
  have L1 : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have S0 := Current.S_pos (t := 0) (a := 1 / (L : ℝ)) (by positivity) ((div_le_one (by linarith)).2 (by linarith)) le_rfl J0
  have es : isSig μ' L = Sig μ L := by unfold isSig Sig; rw [em, inc_emb.measurableEmbedding.integral_map]; rfl
  rw [es] at k
  by_contra q
  exact absurd ((mul_pos d0 S0).trans_le k) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 q)))

/-- **Anti-de Sitter space, `φ⁴` spins: the limits are not zero.** -/
theorem ads2_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : Ads2 (phiSpin l b) phiK := ads2_all (good_phi hl b) (good2_phi hl b) le_phi mass_phi

/-- **Anti-de Sitter space, Ising spins: the limits are not zero.** -/
theorem ads2_ising : Ads2 isingSpin isingK := ads2_all good_ising good2_ising le_ising mass_ising

end FlatTriviality
