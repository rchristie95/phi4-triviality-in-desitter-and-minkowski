module

public import DSTriviality.BoxLim
public import DSTriviality.FlatCov

/-!
# The measure `dx dy/(4π²|x - y|²)` on pairs of points

Cells of side `1/m`: the measure of a pair of cells is `m⁻⁶ IK (k - l)` (`cell_mass`); bounded sets have finite measure; integrals of continuous functions with
compact support are limits of sums over cells (`cell_sum`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace DSTriviality.Flat

open Current Hankel

/-- Pairs of points of `ℝ⁴`. -/
abbrev PP := (Fin 4 → ℝ) × (Fin 4 → ℝ)

/-- Lebesgue measure on pairs of points. -/
noncomputable abbrev vp : Measure PP := (volume : Measure (Fin 4 → ℝ)).prod volume

/-- The kernel `1/(4π²|x - y|²)`. -/
noncomputable def kf (z : PP) : ℝ := 1 / (4 * Real.pi ^ 2 * ∑ j, (z.1 j - z.2 j) ^ 2)

lemma kf_meas : Measurable kf := by unfold kf; fun_prop

lemma kf_nonneg (z : PP) : 0 ≤ kf z := by unfold kf; positivity

/-- The measure `dx dy/(4π²|x - y|²)`. -/
noncomputable def kmu : Measure PP := vp.withDensity fun z => ENNReal.ofReal (kf z)

/-- The cell of side `1/m` with corner `k/m`. -/
noncomputable def cell (m : ℕ) (k : Fin 4 → ℤ) : Set (Fin 4 → ℝ) := Set.univ.pi fun i => Set.Ioc ((k i : ℝ) / m) ((k i + 1) / m)

lemma cell_meas (m : ℕ) (k : Fin 4 → ℤ) : MeasurableSet (cell m k) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma mem_cell {m : ℕ} (hm : 1 ≤ m) {k : Fin 4 → ℤ} {x : Fin 4 → ℝ} : x ∈ cell m k ↔ ∀ i, ⌈(m : ℝ) * x i⌉ = k i + 1 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cell
  rw [Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [Int.ceil_eq_iff, Set.mem_Ioc, div_lt_iff₀' m0, le_div_iff₀' m0]
  push_cast; ring_nf

lemma U4_eq : U4 = volume.restrict (cell 1 0) := by
  unfold cell
  rw [volume_pi, Measure.restrict_pi_pi]; simp

lemma cell_mass {m : ℕ} (hm : 1 ≤ m) (k l : Fin 4 → ℤ) : kmu (cell m k ×ˢ cell m l) = ENNReal.ofReal (((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ)) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ms : MeasurableSet (cell m k ×ˢ cell m l) := (cell_meas m k).prod (cell_meas m l)
  have mk := kf_meas
  set c : PP := (fun j => (k j : ℝ), fun j => (l j : ℝ)) with hc
  have t : vp.map (fun z => z + c) = vp := map_add_right_eq_self _ _
  have sc := Measure.map_addHaar_smul vp (inv_ne_zero m0.ne')
  set F : PP → ℝ≥0∞ := (cell m k ×ˢ cell m l).indicator fun z => ENNReal.ofReal (kf z) with hF
  have mF : Measurable F := mk.ennreal_ofReal.indicator ms
  have a : ∫⁻ z, F ((m : ℝ)⁻¹ • (z + c)) ∂vp = ENNReal.ofReal ((m : ℝ) ^ 8) * ∫⁻ z, F z ∂vp := by
    have mF2 : Measurable fun z : PP => F ((m : ℝ)⁻¹ • z) := mF.comp (measurable_const_smul _)
    rw [← lintegral_map mF2 (measurable_add_const c), t, ← lintegral_map mF (measurable_const_smul _), sc, lintegral_smul_measure, smul_eq_mul]
    congr 2
    rw [Module.finrank_prod, Module.finrank_fin_fun, abs_of_pos (by positivity), inv_pow, inv_inv]
  have b : ∀ z : PP, F ((m : ℝ)⁻¹ • (z + c)) = (cell 1 0 ×ˢ cell 1 0).indicator (fun z => ENNReal.ofReal ((m : ℝ) ^ 2) * ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * ∑ j, (z.1 j - z.2 j + ((k - l) j : ℤ)) ^ 2))) z := fun z => by
    have mem : (m : ℝ)⁻¹ • (z + c) ∈ cell m k ×ˢ cell m l ↔ z ∈ cell 1 0 ×ˢ cell 1 0 := by
      rw [Set.mem_prod, Set.mem_prod, mem_cell hm, mem_cell hm, mem_cell le_rfl, mem_cell le_rfl]
      have e1 : ∀ i, (m : ℝ) * ((m : ℝ)⁻¹ • (z + c)).1 i = z.1 i + (k i : ℤ) := fun i => by
        change (m : ℝ) * ((m : ℝ)⁻¹ * (z.1 i + k i)) = _
        rw [mul_inv_cancel_left₀ m0.ne']
      have e2 : ∀ i, (m : ℝ) * ((m : ℝ)⁻¹ • (z + c)).2 i = z.2 i + (l i : ℤ) := fun i => by
        change (m : ℝ) * ((m : ℝ)⁻¹ * (z.2 i + l i)) = _
        rw [mul_inv_cancel_left₀ m0.ne']
      simp only [e1, e2, Int.ceil_add_intCast, Nat.cast_one, one_mul, Pi.zero_apply]
      refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_) <;> constructor <;> intro h <;> linarith
    by_cases h : z ∈ cell 1 0 ×ˢ cell 1 0
    · rw [hF, Set.indicator_of_mem (mem.2 h), Set.indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e : ∀ j, ((m : ℝ)⁻¹ • (z + c)).1 j - ((m : ℝ)⁻¹ • (z + c)).2 j = (m : ℝ)⁻¹ * (z.1 j - z.2 j + ((k - l) j : ℤ)) := fun j => by
        change (m : ℝ)⁻¹ * (z.1 j + k j) - (m : ℝ)⁻¹ * (z.2 j + l j) = _
        rw [Pi.sub_apply]; push_cast; ring
      unfold kf
      simp only [e, mul_pow]
      rw [← mul_sum]
      generalize ∑ j, (z.1 j - z.2 j + ((k - l) j : ℤ)) ^ 2 = s
      by_cases s0 : s = 0
      · simp [s0]
      · field_simp
    · rw [hF, Set.indicator_of_notMem fun k => h (mem.1 k), Set.indicator_of_notMem h]
  simp only [b] at a
  have mm : MeasurableSet (cell 1 0 ×ˢ cell 1 0) := (cell_meas 1 0).prod (cell_meas 1 0)
  rw [lintegral_indicator mm, lintegral_const_mul _ (by fun_prop), ← Measure.prod_restrict, ← U4_eq, ← kern_eq, hF, lintegral_indicator ms] at a
  unfold kmu
  rw [withDensity_apply _ ms]
  have m8 : ENNReal.ofReal ((m : ℝ) ^ 8) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_right_inj m8 ENNReal.ofReal_ne_top).1 ?_
  rw [← a, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp


/-- The box of pairs of points with coordinates at most `R`. -/
def bx (R : ℝ) : Set PP := {z | ∀ i, |z.1 i| ≤ R ∧ |z.2 i| ≤ R}

lemma cell_in {m A : ℕ} (hm : 1 ≤ m) {k : Z4} (hk : k ∈ zb A) {x : Fin 4 → ℝ} (hx : x ∈ cell m k) (i : Fin 4) : |x i| ≤ (A + 1) / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := hx i (Set.mem_univ i)
  have a := (le_nrm k i).trans (mem_zb.1 hk)
  have a1 : (k i : ℝ) ≤ A := by exact_mod_cast (by omega : k i ≤ A)
  have a2 : -(A : ℝ) ≤ k i := by exact_mod_cast (by omega : -(A : ℤ) ≤ k i)
  rw [abs_le, ← neg_div]
  exact ⟨(div_le_div_of_nonneg_right (by linarith) m0.le).trans h.1.le, h.2.trans (div_le_div_of_nonneg_right (by linarith) m0.le)⟩

lemma in_cell {m A : ℕ} (hm : 1 ≤ m) {R : ℝ} (hA : m * R + 1 ≤ A) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ R) : ∃ k ∈ zb A, x ∈ cell m k := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => ⌈(m : ℝ) * x i⌉ - 1, mem_zb.2 (nrm_le.2 fun i => ?_), (mem_cell hm).2 fun i => by simp⟩
  have a := abs_le.1 (hx i)
  have b1 := Int.ceil_lt_add_one ((m : ℝ) * x i)
  have b2 := Int.le_ceil ((m : ℝ) * x i)
  have c1 : (⌈(m : ℝ) * x i⌉ : ℝ) - 1 ≤ A := by nlinarith
  have c2 : -(A : ℝ) ≤ (⌈(m : ℝ) * x i⌉ : ℝ) - 1 := by nlinarith
  have c1' : ⌈(m : ℝ) * x i⌉ - 1 ≤ (A : ℤ) := by exact_mod_cast c1
  have c2' : -(A : ℤ) ≤ ⌈(m : ℝ) * x i⌉ - 1 := by exact_mod_cast c2
  omega

lemma cell_disj {m : ℕ} (hm : 1 ≤ m) {k l : Z4} (h : k ≠ l) : Disjoint (cell m k) (cell m l) := by
  rw [Set.disjoint_left]
  intro x a b
  refine h (funext fun i => ?_)
  have := ((mem_cell hm).1 a i).symm.trans ((mem_cell hm).1 b i)
  omega

lemma kmu_bx (R : ℝ) : kmu (bx R) < ∞ := by
  obtain ⟨A, hA⟩ := exists_nat_ge (((1 : ℕ) : ℝ) * R + 1)
  have : bx R ⊆ ⋃ q ∈ zb A ×ˢ zb A, cell 1 q.1 ×ˢ cell 1 q.2 := fun z hz => by
    obtain ⟨k, hk, a⟩ := in_cell le_rfl hA fun i => (hz i).1
    obtain ⟨l, hl, b⟩ := in_cell le_rfl hA fun i => (hz i).2
    exact Set.mem_biUnion (x := (k, l)) (mem_coe.2 (mem_product.2 ⟨hk, hl⟩)) ⟨a, b⟩
  refine (measure_mono this).trans_lt ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun q _ => ?_))
  rw [cell_mass le_rfl]; exact ENNReal.ofReal_lt_top

/-- Integrals and sums over cells. -/
lemma cell_sum {h : PP → ℝ} (hc : Continuous h) {R : ℕ} (hR : ∀ z, h z ≠ 0 → z ∈ bx R) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : ∀ k l : Z4, ∀ z ∈ cell m k ×ˢ cell m l, |h z - h (pt m k, pt m l)| ≤ ε) :
    |∫ z, h z ∂kmu - ∑ k ∈ zb (2 * m * R + 1), ∑ l ∈ zb (2 * m * R + 1), h (pt m k, pt m l) * (((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ))| ≤ ε * (kmu (bx (2 * R + 2))).toReal := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set A := 2 * m * R + 1 with hA
  set s : Z4 × Z4 → Set PP := fun q => cell m q.1 ×ˢ cell m q.2 with hs
  have ms : ∀ q, MeasurableSet (s q) := fun q => (cell_meas m _).prod (cell_meas m _)
  have dj : Set.Pairwise (↑(zb A ×ˢ zb A)) (Function.onFun Disjoint s) := fun p _ q _ hpq => by
    refine Set.disjoint_prod.2 ?_
    by_cases h1 : p.1 = q.1
    · exact Or.inr (cell_disj hm fun h2 => hpq (Prod.ext h1 h2))
    · exact Or.inl (cell_disj hm h1)
  have sub : (⋃ q ∈ zb A ×ˢ zb A, s q) ⊆ bx (2 * R + 2) := fun z hz => by
    obtain ⟨q, hq, a, b⟩ := Set.mem_iUnion₂.1 hz
    have k : ((A : ℝ) + 1) / m ≤ 2 * R + 2 := by
      rw [div_le_iff₀ m0, hA]; push_cast; nlinarith
    exact fun i => ⟨(cell_in hm (mem_product.1 hq).1 a i).trans k, (cell_in hm (mem_product.1 hq).2 b i).trans k⟩
  have val : ∀ q, (kmu (s q)).toReal = ((m : ℝ) ^ 6)⁻¹ * IK fun j => ((q.1 - q.2) j : ℤ) := fun q => by
    rw [hs, cell_mass hm, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (IK_nonneg _))]
  have fin : ∀ q, kmu (s q) ≠ ∞ := fun q => by rw [hs, cell_mass hm]; exact ENNReal.ofReal_ne_top
  have I : ∀ q, IntegrableOn h (s q) kmu := fun q => by
    refine Measure.integrableOn_of_bounded (fin q) hc.aestronglyMeasurable (M := |h (pt m q.1, pt m q.2)| + ε) ((ae_restrict_iff' (ms q)).2 (ae_of_all _ fun z hz => ?_))
    have := hε q.1 q.2 z hz
    have := abs_sub_abs_le_abs_sub (h z) (h (pt m q.1, pt m q.2))
    rw [Real.norm_eq_abs]; linarith
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0 (pt m 1, pt m 1) (by
    constructor <;> refine (mem_cell hm).2 fun i => ?_ <;> simp [pt, mul_inv_cancel₀ m0.ne']))
  have a : ∫ z, h z ∂kmu = ∑ q ∈ zb A ×ˢ zb A, ∫ z in s q, h z ∂kmu := by
    rw [← integral_biUnion_finset _ (fun q _ => ms q) dj fun q _ => I q]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by_contra fun k => hz ?_).symm
    have b := hR z k
    have A1 : (m : ℝ) * R + 1 ≤ (A : ℕ) := by rw [hA]; push_cast; nlinarith [mul_nonneg m0.le (Nat.cast_nonneg (α := ℝ) R)]
    obtain ⟨k, hk, a⟩ := in_cell hm A1 fun i => (b i).1
    obtain ⟨l, hl, b⟩ := in_cell hm A1 fun i => (b i).2
    exact Set.mem_biUnion (x := (k, l)) (mem_coe.2 (mem_product.2 ⟨hk, hl⟩)) ⟨a, b⟩
  rw [a, ← sum_product' (f := fun k l => h (pt m k, pt m l) * (((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ))), ← sum_sub_distrib]
  calc _ ≤ ∑ q ∈ zb A ×ˢ zb A, ε * (kmu (s q)).toReal := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
        rw [← val q]
        have : ∫ z in s q, h z ∂kmu - h (pt m q.1, pt m q.2) * (kmu (s q)).toReal = ∫ z in s q, (h z - h (pt m q.1, pt m q.2)) ∂kmu := by
          rw [integral_sub (I q) (integrableOn_const (fin q)), setIntegral_const, smul_eq_mul, mul_comm]; rfl
        rw [this, ← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 (fin q)) fun z hz => hε q.1 q.2 z hz
    _ = ε * (kmu (⋃ q ∈ zb A ×ˢ zb A, s q)).toReal := by
        rw [measure_biUnion_finset dj fun q _ => ms q, ENNReal.toReal_sum fun q _ => fin q, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (kmu_bx _).ne (measure_mono sub)) e0

/-- Sums over the lattice and over blocks. -/
lemma block_sum (F : Z4 → ℝ) {M A : ℕ} (hM : 1 ≤ M) (hF : ∀ x, F x ≠ 0 → (fun i => x i / (M : ℤ)) ∈ zb A) :
    ∑' x, F x = ∑ k ∈ zb A, ∑ r ∈ cube 4 M, F ((M : ℤ) • k + r) := by
  classical
  have M0 : (0 : ℤ) < M := by exact_mod_cast hM
  have dm : ∀ (k r : Z4), r ∈ cube 4 M → ∀ i, ((M : ℤ) • k + r) i / (M : ℤ) = k i := fun k r hr i => by
    have h := mem_Ico.1 (Fintype.mem_piFinset.1 hr i)
    change ((M : ℤ) * k i + r i) / M = _
    rw [Int.mul_add_ediv_left _ _ M0.ne', Int.ediv_eq_zero_of_lt h.1 h.2, add_zero]
  have inj : Set.InjOn (fun q : Z4 × Z4 => (M : ℤ) • q.1 + q.2) (zb A ×ˢ cube 4 M : Finset _) := fun p hp q hq e => by
    have h1 : p.1 = q.1 := funext fun i => by
      rw [← dm p.1 p.2 (mem_product.1 hp).2 i, ← dm q.1 q.2 (mem_product.1 hq).2 i]; exact congrArg (fun x : Z4 => x i / (M : ℤ)) e
    refine Prod.ext h1 ?_
    simp only [h1] at e
    exact add_left_cancel e
  rw [← sum_product' (f := fun k r => F ((M : ℤ) • k + r)), ← sum_image (f := F) inj]
  refine tsum_eq_sum fun x hx => by_contra fun k => hx (mem_image.2 ⟨(fun i => x i / (M : ℤ), fun i => x i % (M : ℤ)), mem_product.2 ⟨hF x k, Fintype.mem_piFinset.2 fun i => mem_Ico.2 ⟨Int.emod_nonneg _ M0.ne', Int.emod_lt_of_pos _ M0⟩⟩, ?_⟩)
  ext i
  exact Int.mul_ediv_add_emod (x i) M

end DSTriviality.Flat
