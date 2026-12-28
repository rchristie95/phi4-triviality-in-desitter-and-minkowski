import FixedCoupling.RgBxDef
import DSTriviality.RegionStep

/-!
# The torus as a finite `φ⁴` model; `S` is continuous and increasing in `t`

`bx_tor_avg` : expectations under `bx_torP` are the averages `avg` of `PhiFour.lean`; the coupling matrix `bx_tK` has non-negative entries, for every side `n`.
`bx_S_cont` : for all small `a`, `S` is a continuous and increasing function of `t`.
-/

open MeasureTheory Filter Topology FlatTriviality

namespace Rg

open DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)

section
variable {n : ℕ} [NeZero n]

/-- The nearest-neighbour couplings of the torus; for `n ≤ 2` bonds are counted with their multiplicity. -/
def bx_tK (n : ℕ) [NeZero n] : Matrix (Tor n) (Tor n) ℝ := Matrix.of fun x y => ∑ i, ((if y = x + Pi.single i 1 then (1 : ℝ) else 0) + if y = x - Pi.single i 1 then 1 else 0)

lemma bx_tK_nn : EntryNonneg (bx_tK n) := fun x y => by
  unfold bx_tK; rw [Matrix.of_apply]
  exact Finset.sum_nonneg fun i _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

lemma bx_tK_symm : (bx_tK n).IsSymm := Matrix.IsSymm.ext fun x y => by
  unfold bx_tK; simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm]
  congr 1
  · exact if_congr ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩ rfl rfl
  · exact if_congr ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩ rfl rfl

lemma bx_tK_sum (x : Tor n) (φ : Tor n → ℝ) : ∑ y, bx_tK n x y * φ x * φ y = φ x * ∑ i, (φ (x + Pi.single i 1) + φ (x - Pi.single i 1)) := by
  unfold bx_tK
  simp only [Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The energy of the torus, with any diagonal part `d` moved into the coupling matrix. -/
lemma bx_torE_weight (g : ℝ) (ν d : Tor n → ℝ) (φ : Tor n → ℝ) :
    Real.exp (-bx_torE g ν φ) = weight (fun _ => g) (fun x => ν x + 8 + d x) (bx_tK n + Matrix.diagonal d) φ := by
  unfold weight site pair bx_torE
  congr 1
  have h : ∀ x, ∑ y, (bx_tK n + Matrix.diagonal d) x y * φ x * φ y = φ x * ∑ i, (φ (x + Pi.single i 1) + φ (x - Pi.single i 1)) + d x * φ x ^ 2 := fun x => by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, bx_tK_sum]
    congr 1
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp only [h]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.sum_univ_four]
  ring

/-- **Expectations on the torus** in the notation of `PhiFour.lean`. -/
theorem bx_tor_avg (g : ℝ) (ν d : Tor n → ℝ) (f : (Tor n → ℝ) → ℝ) :
    ∫ φ, f φ ∂bx_torP g ν = avg (fun _ => g) (fun x => ν x + 8 + d x) (bx_tK n + Matrix.diagonal d) f := by
  have m : Measurable fun φ : Tor n → ℝ => Real.exp (-bx_torE g ν φ) := by unfold bx_torE; fun_prop
  have Z0 : 0 ≤ ∫ ψ : Tor n → ℝ, Real.exp (-bx_torE g ν ψ) := integral_nonneg fun _ => (Real.exp_pos _).le
  unfold bx_torP
  rw [integral_withDensity_eq_integral_toReal_smul (m.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold avg
  simp only [← bx_torE_weight]
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le Z0), smul_eq_mul]; ring

theorem bx_torP_prob {g : ℝ} (hg : 0 < g) (ν : Tor n → ℝ) : IsProbabilityMeasure (bx_torP g ν) := by
  have e := bx_torE_weight g ν 0
  have i : Integrable fun φ : Tor n → ℝ => Real.exp (-bx_torE g ν φ) := by
    simp only [e]
    have := tame_int (b := fun x => ν x + 8 + (0 : Tor n → ℝ) x) (lam := fun _ => g) (fun _ => hg) (bx_tK n + Matrix.diagonal 0) (.const 1)
    simpa only [one_mul] using this
  have Z : 0 < ∫ ψ : Tor n → ℝ, Real.exp (-bx_torE g ν ψ) := by
    simp only [e]; exact part_pos (fun _ => hg) _
  refine ⟨?_⟩
  unfold bx_torP
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (i.div_const _) (ae_of_all _ fun φ => div_nonneg (Real.exp_pos _).le Z.le),
    integral_div, div_self Z.ne', ENNReal.ofReal_one]

/-- The weights of `X = ∫ φ`. -/
noncomputable def bx_tw (n : ℕ) (a : ℝ) (x : Tor n) : ℝ := a ^ 3 * conf (bx_torY a x) ^ 3

lemma bx_conf_pos (y : Fin 4 → ℝ) : 0 < conf y := by unfold conf; positivity

lemma bx_tfld_one (a : ℝ) (φ : Tor n → ℝ) : bx_tfld a 1 φ = lin (bx_tw n a) φ := by
  unfold bx_tfld lin bx_tw
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp; ring

/-- `S` on the torus. -/
lemma bx_S_avg (T : bx_Fam) (g νc a t : ℝ) (d : Tor (T.n a) → ℝ) :
    (T.sys g νc a t).S = avg (fun _ => g) (fun x => T.mass νc a t x + 8 + d x) (bx_tK (T.n a) + Matrix.diagonal d) fun φ => lin (bx_tw (T.n a) a) φ ^ 2 := by
  rw [← bx_tor_avg]
  change ∫ φ, bx_tfld a 1 φ ^ 2 ∂bx_torP g (T.mass νc a t) = _
  simp only [bx_tfld_one]

/-- The lump, as a function on the torus. -/
noncomputable def bx_Fam.lump (T : bx_Fam) (a : ℝ) (x : Tor (T.n a)) : ℝ := a ^ 2 * conf (bx_torY a x) ^ 2 * T.u a x

/-- `S` at `t₀ + s` with the part `s` of the lump as a coupling. -/
lemma bx_S_line (T : bx_Fam) (g νc a t₀ s : ℝ) :
    (T.sys g νc a (t₀ + s)).S = avg (fun _ => g) (fun x => T.mass νc a t₀ x + 8) (bx_tK (T.n a) + s • Matrix.diagonal (T.lump a)) fun φ => lin (bx_tw (T.n a) a) φ ^ 2 := by
  rw [bx_S_avg T g νc a (t₀ + s) (s • T.lump a), Matrix.diagonal_smul]
  congr 1
  ext x
  unfold bx_Fam.mass bx_Fam.lump
  rw [Pi.smul_apply, smul_eq_mul]; ring

theorem bx_S_continuous (T : bx_Fam) {g : ℝ} (hg : 0 < g) (νc a : ℝ) : Continuous fun t => (T.sys g νc a t).S := by
  have e : (fun t => (T.sys g νc a t).S) = fun t => avg (fun _ => g) (fun x => T.mass νc a 0 x + 8) (bx_tK (T.n a) + t • Matrix.diagonal (T.lump a)) fun φ => lin (bx_tw (T.n a) a) φ ^ 2 :=
    funext fun t => by rw [← bx_S_line, zero_add]
  rw [e]
  have ts : Tame fun φ : Tor (T.n a) → ℝ => lin (bx_tw (T.n a) a) φ ^ 2 := tame_npow (lam := fun _ => g) (fun _ => hg) (tame_ln _) 2
  exact continuous_iff_continuousAt.2 fun t => (avg_line (fun _ => hg) _ _ ts t).continuousAt

theorem bx_S_mono (T : bx_Fam) {g : ℝ} (hg : 0 < g) (νc a : ℝ) (hu : ∀ x, 0 ≤ T.u a x) : Monotone fun t => (T.sys g νc a t).S := fun t t' h => by
  have ts : Tame fun φ : Tor (T.n a) → ℝ => lin (bx_tw (T.n a) a) φ ^ 2 := tame_npow (lam := fun _ => g) (fun _ => hg) (tame_ln _) 2
  have L : EntryNonneg (Matrix.diagonal (T.lump a)) := fun x y => by
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact mul_nonneg (by have := bx_conf_pos (bx_torY a x); positivity) (hu x)
    · exact le_rfl
  have w0 : 0 ≤ a ∨ a ≤ 0 := le_total 0 a
  have e0 := bx_S_line T g νc a t 0
  have e1 := bx_S_line T g νc a t (t' - t)
  rw [add_zero, zero_smul, add_zero] at e0
  rw [add_sub_cancel] at e1
  change (T.sys g νc a t).S ≤ (T.sys g νc a t').S
  rw [e0, e1]
  have le : ∀ x y, bx_tK (T.n a) x y ≤ (bx_tK (T.n a) + (t' - t) • Matrix.diagonal (T.lump a)) x y := fun x y => by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h) (L x y))
  -- the sign of `a` does not matter for the square
  have sq : (fun φ : Tor (T.n a) → ℝ => lin (bx_tw (T.n a) a) φ ^ 2) = fun φ => lin (fun x => |bx_tw (T.n a) a x|) φ ^ 2 := by
    ext φ
    rcases w0 with h | h
    · have : (fun x => |bx_tw (T.n a) a x|) = bx_tw (T.n a) a := funext fun x => abs_of_nonneg (by unfold bx_tw; have := bx_conf_pos (bx_torY a x); positivity)
      rw [this]
    · have : (fun x => |bx_tw (T.n a) a x|) = (-1 : ℝ) • bx_tw (T.n a) a := funext fun x => by
        rw [Pi.smul_apply, smul_eq_mul, neg_one_mul]
        exact abs_of_nonpos (by unfold bx_tw; exact mul_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) h) (pow_nonneg (bx_conf_pos _).le _))
      rw [this, Src.lin_smul]; ring
  rw [sq] at ts ⊢
  exact gks_mono (fun _ => hg) bx_tK_nn le ((pos_lin' fun x => abs_nonneg _).pow 2) ts

end

/-- `S` is continuous and increasing in `t` on the torus. -/
theorem bx_S_cont {T : bx_Fam} {g νc : ℝ} {q : ℕ} (hg : 0 < g) (G : bx_Geo T q) :
    ∀ᶠ a in 𝓝[>] 0, Continuous (fun t => (T.sys g νc a t).S) ∧ Monotone fun t => (T.sys g νc a t).S := by
  filter_upwards [G.u] with a ha
  exact ⟨bx_S_continuous T hg νc a, bx_S_mono T hg νc a fun x => (ha x).1⟩

end Rg
