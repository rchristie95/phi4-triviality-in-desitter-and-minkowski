import RealTime.AdsTTwo
import RealTime.LatAds

/-!
# The two-point function on the half-space: comparison and diagonal reflections

For a state `σ` on the half-space: `half_le`, its two-point function is at most that of the whole lattice (Griffiths), and `half_fold`, the inequality of Messager and Miracle-Solé for reflections that
preserve the half-space.  `half_diag`: the case of the reflections that exchange time with a direction parallel to the boundary.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg ext ext_in ext_out loc_lin)
open DSTriviality.Spin (Law G gV gV_mono gV_nonneg gInf griffiths2)
open RealTime.AdsT (pad HD SymK)

variable {ρ : Measure ℝ} {J : ℝ≥0} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop}

/-- The two-point function as a supremum over finite volumes, for a changed single-spin law `ρ'` which depends on `ρ` and `U` only. -/
lemma vol_two {ρ' : Measure ℝ} (N : Dom.Nice ρ) {U : ℝ} (hρ : Law ρ')
    (sh : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ}, Measurable f → Spin.ev ρ A f = Spin.ev ρ' (A + U • (1 : Matrix ι ι ℝ)) f)
    (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) (hU : ∀ x, D x → -U ≤ k x x) {σ : ProbabilityMeasure Cfg} (hσ : IsLim N.law k D σ) {x y : Z4} (hx : D x) (hy : D y) :
    (∀ x y, 0 ≤ pad k D U x y) ∧ (∀ W : Finset Z4, (∀ x ∈ W, D x) → gV ρ' (pad k D U) W x y ≤ ∫ φ, φ x * φ y ∂(σ : Measure Cfg)) ∧
      ∀ c : ℝ, (∀ W : Finset Z4, (∀ x ∈ W, D x) → gV ρ' (pad k D U) W x y ≤ c) → ∫ φ, φ x * φ y ∂(σ : Measure Cfg) ≤ c := by
  classical
  obtain ⟨V, hV, l⟩ := hσ
  set K := pad k D U with hK
  have K0 : ∀ x y, 0 ≤ K x y := fun x y => by
    unfold K pad
    split_ifs with h e
    · subst e; linarith [hU x h.1]
    · rw [add_zero]; exact H.off x y h.1 h.2 e
    · exact le_rfl
  have fin : ∀ W : Finset Z4, (∀ x ∈ W, D x) → ∀ x ∈ W, ∀ y ∈ W, ∫ φ, φ x * φ y ∂(law N.law k W : Measure Cfg) = gV ρ' K W x y := fun W hW x hx y hy => by
    rw [law_ev N.law W (by fun_prop : Measurable fun φ : Cfg => φ x * φ y), sh _ (by
      have := Phi4.ext_meas W
      have m1 := (measurable_pi_apply x).comp this
      have m2 := (measurable_pi_apply y).comp this
      exact m1.mul m2)]
    unfold gV
    rw [dite_eq_left ⟨hx, hy⟩]
    unfold G
    have e : (res k W + U • (1 : Matrix W W ℝ)) = fun a b : W => K a b := by
      ext a b
      change k a b + U * (1 : Matrix W W ℝ) a b = K a b
      unfold K pad
      rw [ite_eq_left ⟨hW a a.2, hW b b.2⟩, Matrix.one_apply]
      simp only [Subtype.ext_iff]; split_ifs <;> simp
    rw [e]
    congr 1
    ext φ
    exact congrArg₂ (· * ·) (ext_in φ ⟨x, hx⟩) (ext_in φ ⟨y, hy⟩)
  have lim : Tendsto (fun i => gV ρ' K (V i) x y) atTop (𝓝 (∫ φ, φ x * φ y ∂(σ : Measure Cfg))) := by
    have t := (lim_loc N H hM hV l (s := {x, y}) (F := fun φ => φ x * φ y) ?_).2
    · refine t.congr' ?_
      filter_upwards [hV.2 x hx, hV.2 y hy] with i h1 h2
      exact fin (V i) (hV.1 i) x h1 y h2
    · have a := loc_lin {x, y} fun z => if z = x then 1 else 0
      have b := loc_lin {x, y} fun z => if z = y then 1 else 0
      have := a.mul b
      simpa using this
  refine ⟨K0, fun W hW => ge_of_tendsto lim ?_, fun c hc => le_of_tendsto' lim fun i => hc _ (hV.1 i)⟩
  filter_upwards [hV.sub hW] with i hi
  exact gV_mono hρ K0 hi x y

/-- **Comparison with the whole lattice.** -/
theorem half_le (N : Dom.Nice ρ) (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, D x → -U ≤ k x x) {σ μ : ProbabilityMeasure Cfg} (hσ : IsLim N.law k D σ)
    (hμ : IsLim N.law (fl J) (fun _ => True) μ) {x y : Z4} (hx : D x) (hy : D y) : ∫ φ, φ x * φ y ∂(σ : Measure Cfg) ≤ ∫ φ, φ x * φ y ∂(μ : Measure Cfg) := by
  classical
  obtain ⟨ρ', hρ, -, -, sh⟩ := N.shift U U0
  obtain ⟨K0, -, s⟩ := vol_two N hρ sh H hM hU hσ hx hy
  obtain ⟨K0', t, -⟩ := vol_two N hρ sh (below_fl J) hM (fun x _ => (neg_nonpos.2 U0).trans (fl_nonneg x x)) hμ (x := x) (y := y) trivial trivial
  refine s _ fun W hW => le_trans ?_ (t W fun _ _ => trivial)
  unfold gV
  split_ifs with h
  · refine griffiths2 hρ (fun a b => K0 _ _) (fun a b => ?_) _ _
    unfold pad
    rw [ite_eq_left ⟨hW a a.2, hW b b.2⟩, ite_eq_left (show True ∧ True from ⟨trivial, trivial⟩)]
    exact add_le_add (H.le _ _ (hW a a.2) (hW b b.2)) le_rfl
  · exact le_rfl

/-- **Reflections that preserve the domain.** -/
theorem half_fold (N : Dom.Nice ρ) (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, D x → -U ≤ k x x) {σ : ProbabilityMeasure Cfg} (hσ : IsLim N.law k D σ)
    {θ : Z4 → Z4} {N' : Z4 → Prop} (inv : ∀ x, θ (θ x) = x) (θD : ∀ x, D (θ x) ↔ D x) (dis : ∀ x, N' x → ¬ N' (θ x)) (fix : ∀ x, ¬ N' x → ¬ N' (θ x) → θ x = x)
    (Ki : ∀ x y, k (θ x) (θ y) = k x y) (cr : ∀ x y, N' x → N' y → k x (θ y) = 0 ∧ k (θ x) y = 0) {z x : Z4} (zD : D z) (xD : D x) (hz : N' z) (hx : N' x ∨ θ x = x) :
    ∫ φ, φ (θ z) * φ x ∂(σ : Measure Cfg) ≤ ∫ φ, φ z * φ x ∂(σ : Measure Cfg) := by
  classical
  obtain ⟨ρ', hρ, -, -, sh⟩ := N.shift U U0
  obtain ⟨K0, up, -⟩ := vol_two N hρ sh H hM hU hσ zD xD
  obtain ⟨-, -, lb⟩ := vol_two N hρ sh H hM hU hσ ((θD z).2 zD) xD
  have inj : Function.Injective θ := fun a b h => by rw [← inv a, h, inv]
  have R := Spin.refl_le hρ K0 inv dis fix (fun x y => by unfold pad; simp only [θD, Ki, inj.eq_iff]) (fun x y a b => by
    have n1 : x ≠ θ y := fun h => dis y b (h ▸ a)
    have n2 : θ x ≠ y := fun h => dis x a (h ▸ b)
    unfold pad
    rw [(cr x y a b).1, (cr x y a b).2, ite_eq_right n1, ite_eq_right n2]; simp) hz hx
  -- finite volumes outside the domain do not matter
  have cut : ∀ W : Finset Z4, ∀ a b, D a → D b → gV ρ' (pad k D U) W a b ≤ gV ρ' (pad k D U) {x ∈ W | D x} a b := fun W a b ha hb => by
    by_cases h : a ∈ W ∧ b ∈ W
    · have h' : a ∈ ({x ∈ W | D x} : Finset Z4) ∧ b ∈ ({x ∈ W | D x} : Finset Z4) := ⟨mem_filter.2 ⟨h.1, ha⟩, mem_filter.2 ⟨h.2, hb⟩⟩
      unfold gV
      rw [dite_eq_left h, dite_eq_left h']
      let e : ({x ∈ W | D x} : Finset Z4) ↪ W := ⟨fun z => ⟨z, (mem_filter.1 z.2).1⟩, fun z w h => Subtype.ext (congrArg (fun u : W => (u : Z4)) h)⟩
      have g := Spin.G_ext0 hρ e (fun a b : W => pad k D U a b) ⟨a, h'.1⟩ ⟨b, h'.2⟩
      refine le_of_eq (Eq.trans ?_ g)
      have : Spin.ext0 e (fun a b : W => pad k D U a b) = fun a b : W => pad k D U a b := by
        ext u w
        unfold Spin.ext0
        split_ifs with q
        · rfl
        · unfold pad
          rw [ite_eq_right fun r => q ⟨mem_map.2 ⟨⟨u, mem_filter.2 ⟨u.2, r.1⟩⟩, mem_univ _, rfl⟩, mem_map.2 ⟨⟨w, mem_filter.2 ⟨w.2, r.2⟩⟩, mem_univ _, rfl⟩⟩]
      rw [this]; rfl
    · refine le_trans (le_of_eq ?_) (gV_nonneg hρ K0 _ a b)
      unfold gV; rw [dite_eq_right h]
  have B : gInf ρ' (pad k D U) z x ≤ ENNReal.ofReal (∫ φ, φ z * φ x ∂(σ : Measure Cfg)) := iSup_le fun W =>
    ENNReal.ofReal_le_ofReal ((cut W z x zD xD).trans (up _ fun y hy => (mem_filter.1 hy).2))
  have p : 0 ≤ ∫ φ, φ z * φ x ∂(σ : Measure Cfg) := (gV_nonneg hρ K0 _ _ _).trans (up ∅ fun _ h => (notMem_empty _ h).elim)
  refine lb _ fun W _ => (ENNReal.ofReal_le_ofReal_iff p).1 ((le_iSup (fun V => ENNReal.ofReal (gV ρ' (pad k D U) V (θ z) x)) W).trans (R.trans B))

/-! ### The reflection that exchanges time and a direction parallel to the boundary -/

/-- `(x₀, x₁) ↦ (s x₁ - s c, s x₀ + c)`, a diagonal reflection. -/
def dia (s : ℤˣ) (c : ℤ) (x : Z4) : Z4 := ![s * (x 1 - c), s * x 0 + c, x 2, x 3]

lemma dia_dia (s : ℤˣ) (c : ℤ) (x : Z4) : dia s c (dia s c x) = x := by
  ext i; rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> simp [dia]

lemma dia_nbr (s : ℤˣ) (c : ℤ) (x y : Z4) : nbr (dia s c x) (dia s c y) ↔ nbr x y := by
  unfold nbr
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [dia] <;> omega

lemma c0 (j : ℤ) (q : Fin 3 → ℤ) : (Fin.cons j q : Z4) 0 = j := rfl
lemma c1 (j : ℤ) (q : Fin 3 → ℤ) : (Fin.cons j q : Z4) 1 = q 0 := rfl
lemma c2 (j : ℤ) (q : Fin 3 → ℤ) : (Fin.cons j q : Z4) 2 = q 1 := rfl
lemma c3 (j : ℤ) (q : Fin 3 → ℤ) : (Fin.cons j q : Z4) 3 = q 2 := rfl

/-- **Separated points parallel to the boundary come closer if one moves in time.** -/
theorem half_diag (N : Dom.Nice ρ) (H : Below J k HD) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, HD x → -U ≤ k x x) (Ks : SymK k) {σ : ProbabilityMeasure Cfg} (hσ : IsLim N.law k HD σ)
    (s : ℤˣ) {p p' : Fin 3 → ℤ} (h : 0 < p 2) (h' : 0 < p' 2) {j : ℕ} (d : (j : ℤ) ≤ s * (p 0 - p' 0)) :
    ∫ φ, φ (Fin.cons 0 p') * φ (Fin.cons 0 p) ∂(σ : Measure Cfg) ≤ ∫ φ, φ (Fin.cons (j : ℤ) (p' + Pi.single 0 (s * j : ℤ))) * φ (Fin.cons 0 p) ∂(σ : Measure Cfg) := by
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · refine le_of_eq ?_
    simp
  set c : ℤ := p' 0 + s * j with hc
  have e1 : dia (-s) c (Fin.cons (j : ℤ) (p' + Pi.single 0 (s * j : ℤ))) = (Fin.cons 0 p' : Z4) := by
    ext i; rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> simp [dia, hc, c0, c1, c2, c3]
  set g : Z4 → ℤ := fun x => s * (x 1 - c) + x 0 with hg
  have gθ : ∀ x, g (dia (-s) c x) = -g x := fun x => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hg, dia] <;> ring
  have gn : ∀ x y, nbr x y → g x ≤ g y + 1 := fun x y h => by
    unfold nbr at h
    rw [Fin.sum_univ_four] at h
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp only [hg, Units.val_one, Units.val_neg] <;> omega
  have cr : ∀ x y, 0 < g x → 0 < g y → k x (dia (-s) c y) = 0 := fun x y a b => Ks.off _ _ (fun h => by
      have := gθ y; rw [← h] at this; omega) fun h => by
      have := gn _ _ h; rw [gθ] at this; omega
  have key := half_fold N H hM U0 hU hσ (θ := dia (-s) c) (N' := fun x => 0 < g x) (dia_dia _ c) (fun x => Iff.rfl) (fun x h => by rw [gθ]; omega) (fun x h1 h2 => ?_)
    (Ks.sym ⟨dia (-s) c, dia (-s) c, dia_dia _ c, dia_dia _ c⟩ (dia_nbr _ c) fun _ => rfl) (fun x y a b => ⟨cr x y a b, ?_⟩)
    (z := Fin.cons (j : ℤ) (p' + Pi.single 0 (s * j : ℤ))) (x := Fin.cons 0 p) ?_ h ?_ ?_
  · rwa [e1] at key
  · rw [gθ] at h2
    have g0 : g x = 0 := by omega
    ext i; rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> simp [dia, hg] at g0 ⊢ <;> omega
  · have := cr y x b a
    have e := Ks.sym ⟨dia (-s) c, dia (-s) c, dia_dia _ c, dia_dia _ c⟩ (dia_nbr _ c) (fun _ => rfl) x (dia (-s) c y)
    change k (dia (-s) c x) (dia (-s) c (dia (-s) c y)) = _ at e
    rw [dia_dia] at e
    rw [e]; exact cr x y a b
  · change 0 < (p' + (Pi.single 0 (s * j : ℤ) : Fin 3 → ℤ)) 2
    simpa using h'
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hg, hc, c0, c1] <;> omega
  · have g1 : 0 ≤ g (Fin.cons 0 p) := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hg, hc, c0, c1] at d ⊢ <;> omega
    rcases g1.lt_or_eq with g1 | g1
    · exact Or.inl g1
    · right
      ext i; rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> simp [dia, hg, hc, c0, c1, c2, c3] at g1 d ⊢ <;> omega

end RealTime.Lat
