module

public import DSTriviality.BoxSuper
public import DSTriviality.BridgeRight
public import DSTriviality.Strict

/-!
# Regularity on the sphere implies `t a² → 0`

For a fixed law at its critical coupling, the regularity assumption (R) bounds `∑_{x,y ∈ Λ} ⟨φ_x φ_y⟩_Λ`, for the box `Λ` of radius `r ≈ 1/(2a)`, by a multiple of `r⁶` (`box_R`).  If `t a²` did not tend to
zero, then along a subsequence the couplings in `Λ` would be at least `(1 + ε/8) J_c` (bond model), or the mass in `Λ` at most `μ - ε J_c` (site model), and `free_super` contradicts this bound.

So the hypothesis `t a² → 0` in the theorems on the sphere follows from (R): `ising_sphere_R`, `bond_sphere_R`, `site_sphere_R` and the versions `_gauss_R` assume (R) only.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current GS
open Spin (Law gV gInf G ising ising_law Om)

variable {ρ : Measure ℝ}

/-- (R) bounds the free box of radius about `1/(2a)`. -/
lemma box_R (hρ : Law ρ) {K : Z4 → Z4 → ℝ} (K0 : ∀ x y, 0 ≤ K x y) {J : ℝ≥0} {a B : ℝ} {Sig : ℝ≥0} {S : ℝ≥0∞} (B0 : 0 ≤ B)
    (h : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (gInf ρ K) a x ≤ Sig * S * ENNReal.ofReal (Om a x)) (hS : S ≤ ENNReal.ofReal B) {r : ℕ} (r1 : 1 ≤ r)
    (ha : 0 < a) (h2 : 2 * (a * r) ≤ 1) (h4 : 1 ≤ 4 * (a * r)) : J * ∑ x ∈ zb r, ∑ y ∈ zb r, gV ρ K (zb r) x y ≤ 2592 * (Sig * B) * (r : ℝ) ^ 6 := by
  have g0 := fun x y => Spin.gV_nonneg hρ K0 (zb r) x y
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have SB : (0 : ℝ) ≤ Sig * B := mul_nonneg Sig.2 B0
  have O1 : ∀ y ∈ zb r, 1 ≤ Om a y := fun y hy => by
    have n : (nrm y : ℝ) ≤ r := by exact_mod_cast mem_zb.1 hy
    have n0 : (0 : ℝ) ≤ nrm y := Nat.cast_nonneg _
    have : 4 * (a * nrm y) ^ 2 ≤ 1 := by
      have p : a * nrm y ≤ 1 / 2 := (mul_le_mul_of_nonneg_left n ha.le).trans (by linarith)
      have q : 0 ≤ a * nrm y := by positivity
      nlinarith
    exact le_trans (by norm_num) (Om_ge a y this)
  have row : ∀ x ∈ zb r, a ^ 2 * J * ∑ y ∈ zb r, gV ρ K (zb r) x y ≤ 2 * (Sig * B) := fun x _ => by
    have e : ENNReal.ofReal (∑ y ∈ zb r, gV ρ K (zb r) x y) ≤ HI (gInf ρ K) a x := by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => g0 x y]
      refine le_trans (sum_le_sum fun y hy => ?_) (ENNReal.sum_le_tsum _)
      have w : (1 : ℝ≥0∞) ≤ omw a y := by
        rw [omw_enn, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (O1 y hy))
      calc ENNReal.ofReal (gV ρ K (zb r) x y) = ENNReal.ofReal (gV ρ K (zb r) x y) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' (le_iSup (fun V => ENNReal.ofReal (gV ρ K V x y)) (zb r)) w
    have k := (mul_le_mul_right e (ENNReal.ofReal (a ^ 2 * J))).trans ((h x).trans (mul_le_mul' (mul_le_mul_right hS _) (ENNReal.ofReal_le_ofReal (Om_two a x))))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Sig.coe_nonneg, ← ENNReal.ofReal_mul SB, ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
    linarith
  have s := sum_le_sum row
  rw [← mul_sum, sum_const, zb_card, nsmul_eq_mul] at s
  set T := ∑ x ∈ zb r, ∑ y ∈ zb r, gV ρ K (zb r) x y with hT
  have T0 : 0 ≤ T := sum_nonneg fun x _ => sum_nonneg fun y _ => g0 x y
  have c : (((2 * r + 1) ^ 4 : ℕ) : ℝ) ≤ 81 * (r : ℝ) ^ 4 := by
    push_cast
    calc (2 * (r : ℝ) + 1) ^ 4 ≤ (3 * r) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  have a2 : 1 ≤ 16 * (r : ℝ) ^ 2 * a ^ 2 := by nlinarith
  have JT : 0 ≤ (J : ℝ) * T := mul_nonneg J.2 T0
  calc (J : ℝ) * T ≤ 16 * (r : ℝ) ^ 2 * a ^ 2 * (J * T) := le_mul_of_one_le_left JT a2
    _ = 16 * (r : ℝ) ^ 2 * (a ^ 2 * J * T) := by ring
    _ ≤ 16 * (r : ℝ) ^ 2 * (81 * (r : ℝ) ^ 4 * (2 * (Sig * B))) := mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_right c (by positivity))) (by positivity)
    _ = _ := by ring

/-- The conformal factor is at least one in this box. -/
lemma Om_one {a : ℝ} (ha : 0 < a) {r : ℕ} (h2 : 2 * (a * r) ≤ 1) {y : Z4} (hy : y ∈ zb r) : 1 ≤ Om a y := by
  have n : (nrm y : ℝ) ≤ r := by exact_mod_cast mem_zb.1 hy
  have : 4 * (a * nrm y) ^ 2 ≤ 1 := by
    have p : a * nrm y ≤ 1 / 2 := (mul_le_mul_of_nonneg_left n ha.le).trans (by linarith)
    have q : 0 ≤ a * nrm y := by positivity
    nlinarith
  exact le_trans (by norm_num) (Om_ge a y this)

lemma rad {a : ℝ} (ha : 0 < a) (h : a ≤ 1 / 4) : 1 ≤ ⌊1 / (2 * a)⌋₊ ∧ 2 * (a * ⌊1 / (2 * a)⌋₊) ≤ 1 ∧ 1 ≤ 4 * (a * ⌊1 / (2 * a)⌋₊) := by
  have p : 2 ≤ 1 / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have f1 := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * a))
  have f2 := Nat.lt_floor_add_one (1 / (2 * a))
  have f3 : 1 ≤ ⌊1 / (2 * a)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have f3' : (1 : ℝ) ≤ ⌊1 / (2 * a)⌋₊ := by exact_mod_cast f3
  rw [le_div_iff₀ (by positivity)] at f1
  rw [div_lt_iff₀ (by positivity)] at f2
  exact ⟨f3, by linarith, by nlinarith⟩

/-- The general step: if along the sequence the two-point function in the free box dominates that of a supercritical flat model whenever `ε ≤ s_n`, then `s_n → 0`. -/
lemma to_zero {a s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ᶠ n in atTop, 0 < a n) (s0 : ∀ᶠ n in atTop, 0 ≤ s n) {J : ℝ≥0} (J0 : 0 < J) {D : ℝ} {T : ℕ → ℕ → ℝ}
    (up : ∀ᶠ n in atTop, ∀ r : ℕ, 1 ≤ r → 2 * (a n * r) ≤ 1 → 1 ≤ 4 * (a n * r) → J * T n r ≤ D * (r : ℝ) ^ 6)
    (lo : ∀ ε > 0, ∃ U : ℕ → ℝ, (∀ K : ℝ, ∀ᶠ r : ℕ in atTop, K * (r : ℝ) ^ 6 ≤ U r) ∧ ∀ᶠ n in atTop, ε ≤ s n → ∀ r : ℕ, 2 * (a n * r) ≤ 1 → U r ≤ T n r) :
    Tendsto s atTop (𝓝 0) := by
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  refine tendsto_order.2 ⟨fun b hb => s0.mono fun n h => hb.trans_le h, fun ε hε => ?_⟩
  obtain ⟨U, g, l⟩ := lo ε hε
  have rt : Tendsto (fun n => ⌊1 / (2 * a n)⌋₊) atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    have : Tendsto (fun n => 2 * a n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using ha.const_mul 2, a0.mono fun n h => by simpa using h⟩
    exact this.inv_tendsto_nhdsGT_zero.congr fun n => (one_div _).symm
  filter_upwards [up, l, rt.eventually (g ((D + 1) / J)), a0, ha.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n h1 h2 h3 h4 h5
  by_contra k
  obtain ⟨r1, r2, r4⟩ := rad h4 h5
  set r := ⌊1 / (2 * a n)⌋₊
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have x := h1 r r1 r2 r4
  have y := mul_le_mul_of_nonneg_left (h3.trans (h2 (not_lt.1 k) r r2)) J0'.le
  have z : (J : ℝ) * ((D + 1) / J * (r : ℝ) ^ 6) = (D + 1) * (r : ℝ) ^ 6 := by field_simp
  have : (0 : ℝ) < (r : ℝ) ^ 6 := by positivity
  linarith

/-- Comparison of two models in a finite volume. -/
lemma sum_comp (hρ : Law ρ) {K K' : Z4 → Z4 → ℝ} (V : Finset Z4) (h0 : ∀ x y, 0 ≤ K x y) (h : ∀ x ∈ V, ∀ y ∈ V, K x y ≤ K' x y) :
    ∑ x ∈ V, ∑ y ∈ V, gV ρ K V x y ≤ ∑ x ∈ V, ∑ y ∈ V, gV ρ K' V x y := sum_le_sum fun x hx => sum_le_sum fun y hy => by
  unfold gV
  rw [dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hy⟩]
  exact Spin.griffiths2 hρ (fun a b => h0 _ _) (fun a b => h _ a.2 _ b.2) _ _

/-- Couplings of the bond model in the box. -/
lemma bond_big {J : ℝ≥0} {t a ε : ℝ} (e0 : 0 ≤ ε) (h : ε ≤ t * a ^ 2) {r : ℕ} (ha : 0 < a) (h2 : 2 * (a * r) ≤ 1) {x y : Z4} (hx : x ∈ zb r) (hy : y ∈ zb r) :
    fl (J + J * (ε / 8).toNNReal) x y ≤ bond J t a x y := by
  unfold fl bond Spin.cpl
  by_cases q : x = y
  · subst q
    rw [ite_eq_right Spin.nn_ne, ite_eq_right Spin.nn_ne, ite_eq_left rfl, add_zero]
  rw [ite_eq_right q, add_zero]
  by_cases k : Spin.nn x y
  swap
  · rw [ite_eq_right k, ite_eq_right k]
  · rw [ite_eq_left k, ite_eq_left k]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), mul_add, mul_one]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ J.2) _
    have := one_le_mul_of_one_le_of_one_le (Om_one ha h2 hx) (Om_one ha h2 hy)
    nlinarith

/-! ### The Ising bond model -/

section sphere
variable {Sig : ℝ≥0} {a : ℕ → ℝ}

/-- **(R) implies `t a² → 0`**, for the critical Ising bond model. -/
theorem ising_ta {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n)) : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  set J := Jc (ising 1) with hJ
  have J0 : 0 < J := Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
  refine to_zero ha (hR.mono fun n h => h.1) (hR.mono fun n h => mul_nonneg h.2.1 (sq_nonneg _)) J0 (D := 2592 * (Sig * (2400000000 * C₁)))
    (T := fun n r => ∑ x ∈ zb r, ∑ y ∈ zb r, gV (ising 1) (bond J (t n) (a n)) (zb r) x y) ?_ fun ε hε => ?_
  · filter_upwards [hR, ha.eventually_le_const zero_lt_one] with n h a1 r r1 r2 r4
    exact box_R (ising_law 1) (bond_nonneg h.2.1) (by positivity) h.2.2 (by rw [← flat_fun]; exact S0_le (J := J) h.1 a1 (F.pos h2) h1.le F.C1 F.C1') r1 h.1 r2 r4
  · refine ⟨fun r => SM (ising 1) (J + J * (ε / 8).toNNReal) (zb r), fun K => free_super (ising_law 1) lieb_ising dcp_ising refl_ising wick_ising fin_ising bdd_ising
      (lt_add_of_pos_right _ (mul_pos J0 (Real.toNNReal_pos.2 (by positivity)))) K, ?_⟩
    filter_upwards [hR] with n h e r r2
    exact sum_comp (ising_law 1) _ fl_nonneg fun x hx y hy => bond_big hε.le e h.1 r2 hx hy

/-- **`W/S² → 0` for the critical Ising bond model on the sphere**, from (R) alone. -/
theorem ising_sphere_R {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n)) : Triv a t fun _ => Jc (ising 1) := ising_sphere ha hR (ising_ta ha hR)

/-- **Averages of the field against `h ≥ 0` are Gaussian in the limit**, from (R) alone. -/
theorem ising_sphere_gauss_R {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n))
    {μ : ℕ → ProbabilityMeasure Conf} (hμ : ∀ᶠ n in atTop, IsState (Jc (ising 1)) (t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Current.Phi (Jc (ising 1)) (a n) (h n) σ / √(∫ τ, Current.Phi (Jc (ising 1)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Conf))) ∂(μ n : Measure Conf)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := ising_sphere_gauss ha hR (ising_ta ha hR) hμ h0 hh hδ hρ low F

/-! ### The `φ⁴` models -/

variable {l mu : ℝ} (hl : 0 < l) (ha : Tendsto a atTop (𝓝 0))

/-- `φ⁴` with a coupling above the critical one. -/
lemma phi_super (hl : 0 < l) (mu : ℝ) {J : ℝ≥0} (h : Jc (nphi l mu) < J) (K : ℝ) : ∀ᶠ r : ℕ in atTop, K * (r : ℝ) ^ 6 ≤ SM (nphi l mu) J (zb r) :=
  free_super (nphi_law hl) (lieb_phi hl mu) (dcp_phi hl mu) (refl_phi hl mu) (wick_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) h K

/-- The mass as a term on the diagonal. -/
lemma gV_diag (hl : 0 < l) (mu s : ℝ) (J : ℝ≥0) (V : Finset Z4) (x y : Z4) : gV (nphi l (mu - s)) (fl J) V x y = gV (nphi l mu) (fun x y => fl J x y + if x = y then s else 0) V x y := by
  unfold gV
  split_ifs with k
  · have g := G_mass (V := V) hl mu (fun a b => fl J a b) (-s) ⟨x, k.1⟩ ⟨y, k.2⟩
    rw [← sub_eq_add_neg] at g
    rw [← g]
    congr 1
    ext a b
    change fl J a b + -(-s) * (1 : Matrix _ _ ℝ) a b = fl J a b + if (a : Z4) = b then s else 0
    rw [Matrix.one_apply]
    simp only [Subtype.ext_iff, neg_neg, mul_ite, mul_one, mul_zero]
  · rfl

include hl ha

/-- **(R) implies `(t₁ + t₂) a² → 0`**, for the critical `φ⁴` models with the offset `t₁` in the couplings and `t₂` in the site term. -/
theorem phi_ta {t : ℕ → ℝ × ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n)) : Tendsto (fun n => (t n).1 * a n ^ 2) atTop (𝓝 0) ∧ Tendsto (fun n => (t n).2 * a n ^ 2) atTop (𝓝 0) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  set J := Jc (nphi l mu) with hJ
  have L := nphi_law (mu := mu) hl
  have J0 : 0 < J := Jc_pos L (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have up : ∀ᶠ n in atTop, ∀ r : ℕ, 1 ≤ r → 2 * (a n * r) ≤ 1 → 1 ≤ 4 * (a n * r) →
      J * ∑ x ∈ zb r, ∑ y ∈ zb r, gV (nphi l mu) (cp J (t n) (a n)) (zb r) x y ≤ 2592 * (Sig * (2400000000 * C₁)) * (r : ℝ) ^ 6 := by
    filter_upwards [hR, ha.eventually_le_const zero_lt_one] with n h a1 r r1 r2 r4
    exact box_R L (cp_nonneg h.2.1) (by positivity) h.2.2 (by rw [← Phi4.flat_fun hl]; exact S0_le (J := J) h.1 a1 (F.pos h2) h1.le F.C1 F.C1') r1 h.1 r2 r4
  have a0 : ∀ᶠ n in atTop, 0 < a n := hR.mono fun n h => h.1
  constructor
  · refine to_zero ha a0 (hR.mono fun n h => mul_nonneg h.2.1.1 (sq_nonneg _)) J0 up fun ε hε => ⟨fun r => SM (nphi l mu) (J + J * (ε / 8).toNNReal) (zb r), fun K => phi_super hl mu
      (lt_add_of_pos_right _ (mul_pos J0 (Real.toNNReal_pos.2 (by positivity)))) K, ?_⟩
    filter_upwards [hR] with n h e r r2
    refine sum_comp L _ fl_nonneg fun x hx y hy => (bond_big hε.le e h.1 r2 hx hy).trans ?_
    unfold bond cp Spin.cpl
    refine add_le_add_right ?_ _
    have := h.2.1.2
    split_ifs with q
    · subst q; have := mul_self_nonneg (Om (a n) x); have := J.2; exact mul_nonneg (mul_nonneg (mul_nonneg ‹_› ‹_›) (sq_nonneg _)) ‹_›
    · exact le_rfl
  · refine to_zero ha a0 (hR.mono fun n h => mul_nonneg h.2.1.2 (sq_nonneg _)) J0 up fun ε hε => ⟨fun r => SM (nphi l (mu - ε * J)) J (zb r), fun K => phi_super hl _
      (Jc_strict hl (sub_lt_self mu (mul_pos hε (by exact_mod_cast J0)))) K, ?_⟩
    filter_upwards [hR] with n h e r r2
    unfold SM
    simp only [gV_diag hl mu]
    have eJ : 0 ≤ ε * J := mul_nonneg hε.le J.2
    refine sum_comp L _ (fun x y => add_nonneg (fl_nonneg x y) (by split_ifs; exacts [eJ, le_rfl])) fun x hx y hy => ?_
    unfold fl cp Spin.cpl
    refine add_le_add ?_ ?_
    · split_ifs
      · refine le_mul_of_one_le_right J.2 (le_add_of_nonneg_right ?_)
        have := h.2.1.1
        exact mul_nonneg (div_nonneg (mul_nonneg this (sq_nonneg _)) (by norm_num)) (mul_nonneg (Spin.Om_pos _ _).le (Spin.Om_pos _ _).le)
      · exact le_rfl
    · split_ifs with q
      · have o := one_le_mul_of_one_le_of_one_le (Om_one h.1 r2 hx) (Om_one h.1 r2 hx)
        calc ε * J ≤ ((t n).2 * a n ^ 2) * J := mul_le_mul_of_nonneg_right e J.2
          _ ≤ ((t n).2 * a n ^ 2) * J * (Om (a n) x * Om (a n) x) := le_mul_of_one_le_right (mul_nonneg (hε.le.trans e) J.2) o
          _ = _ := by ring
      · exact le_rfl

/-- **`W/S² → 0` for the critical `φ⁴` bond model on the sphere**, from (R) alone. -/
theorem bond_sphere_R {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n, 0)) :
    Phi4.Triv (fun _ => l) (fun _ => mu) a (fun n => (t n, 0)) fun _ => Jc (nphi l mu) := bond_sphere hl ha hR (phi_ta hl ha hR).1

/-- **`W/S² → 0` for the critical `φ⁴` site model on the sphere**, from (R) alone. -/
theorem site_sphere_R {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (0, t n)) :
    Phi4.Triv (fun _ => l) (fun _ => mu) a (fun n => (0, t n)) fun _ => Jc (nphi l mu) := site_sphere hl ha hR (phi_ta hl ha hR).2

/-- **Averages of the field against `h ≥ 0` are Gaussian in the limit**, bond model, from (R) alone. -/
theorem bond_sphere_gauss_R {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n, 0))
    {μ : ℕ → ProbabilityMeasure Phi4.Cfg} (hμ : ∀ᶠ n in atTop, Phi4.IsState l mu (Jc (nphi l mu)) (t n, 0) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi4.Phi (Jc (nphi l mu)) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi l mu)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := bond_sphere_gauss hl ha hR (phi_ta hl ha hR).1 hμ h0 hh hδ hρ low F

/-- **Averages of the field against `h ≥ 0` are Gaussian in the limit**, site model, from (R) alone. -/
theorem site_sphere_gauss_R {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (0, t n))
    {μ : ℕ → ProbabilityMeasure Phi4.Cfg} (hμ : ∀ᶠ n in atTop, Phi4.IsState l mu (Jc (nphi l mu)) (0, t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi4.Phi (Jc (nphi l mu)) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi l mu)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := site_sphere_gauss hl ha hR (phi_ta hl ha hR).2 hμ h0 hh hδ hρ low F

end sphere

end DSTriviality.Flat
