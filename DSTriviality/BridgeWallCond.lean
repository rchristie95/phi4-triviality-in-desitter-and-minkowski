module

public import DSTriviality.StatementWallCond
public import DSTriviality.HalfDyad
public import DSTriviality.BridgeUnif
public import DSTriviality.BridgeAdS
public import DSTriviality.DomGauss

/-!
# Decay near a wall: the statements of `StatementWallCond.lean`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.HalfDyad
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero nrm_pos nrm_sub_comm)
open DSTriviality.Phi4 (Cfg ext Loc loc_coord)

namespace FlatTriviality

/-- What the proofs need from the law. -/
structure WLaw (ρ ρ' : Measure ℝ) : Prop where
  good : Good ρ ρ'
  lieb : GS.LiebLaw ρ'
  fin : ∀ J x, SS ρ' J x ≠ ∞
  bd : BddAbove (Sub ρ')
  crit : ∀ J, AtMostCritical ρ J → J.toNNReal ≤ Jc ρ'

lemma wlaw {ρ : Measure ℝ} (h : SpinLaw ρ) : ∃ ρ', WLaw ρ ρ' := by
  rcases h with rfl | ⟨l, b, hl, rfl⟩
  · exact ⟨_, good_ising, GS.lieb_ising, fin_ising, Flat.bdd_ising, fun J hJ => le_Jc (Spin.ising_law 1) Flat.bdd_ising hJ⟩
  · exact ⟨_, good_phi hl b, GS.lieb_phi hl _, fin_phi hl _, Flat.bdd_phi hl _, fun J hJ => crit_phi_le hl b hJ⟩

section one
variable {ρ ρ' : Measure ℝ} (W : WLaw ρ ρ')
include W

lemma gibbs_gV {J : ℝ} (hJ : 0 ≤ J) (V : Finset Site) (a b : Site) : gibbs ρ J V (fun φ => φ a * φ b) = Spin.gV ρ' (fl J.toNNReal) V a b := by
  rw [← flat_K ρ hJ, ← W.good.same.1, ← gibbsK_ev]
  unfold Spin.gV
  split_ifs with h
  · unfold Spin.G Spin.ev
    simp only [Phi4.ext, dite_eq_left h.1, dite_eq_left h.2]; rfl
  · have : ∀ φ : V → ℝ, ext V φ a * ext V φ b = 0 := fun φ => by
      unfold Phi4.ext
      by_cases ha : a ∈ V
      · rw [dite_eq_right (show b ∉ V from fun k => h ⟨ha, k⟩), mul_zero]
      · rw [dite_eq_right ha, zero_mul]
    simp only [this]
    unfold Spin.ev; simp

lemma gibbs_gg {J : ℝ} (hJ : 0 ≤ J) (V : Finset Site) (a b : Site) : J * gibbs ρ J V (fun φ => φ a * φ b) = ExitG.gg ρ' J.toNNReal V a b := by
  rw [gibbs_gV W hJ]; unfold ExitG.gg; rw [Real.coe_toNNReal _ hJ]

/-- The exit weight is that of the proofs. -/
lemma exitW_ph {J : ℝ} (hJ : 0 ≤ J) {j : ℕ} (hj : 1 ≤ j) : exitW ρ J j = ExitG.ph ρ' J.toNNReal j := by
  classical
  have c : cube (j - 1) = Exit.bl j := by
    ext v; rw [cube_eq, mem_zb, Exit.mem_bl]; omega
  have sb : Exit.bl j ⊆ zb j := Finset.filter_subset _ _
  unfold exitW ExitG.ph ExitG.E ExitG.ex
  rw [c, cube_eq, Finset.sum_comm, ← Finset.sum_sdiff sb, Finset.sum_eq_zero (s := Exit.bl j) fun z hz => ite_eq_left hz, add_zero]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [ite_eq_right (Finset.mem_sdiff.1 hz).2]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [gibbs_gg W hJ]
  exact if_congr (nbr_iff u z) rfl rfl

end one

/-- **Decay near a wall.** -/
theorem wall_decay : WallDecay := by
  intro α η α0 α1 η0
  obtain ⟨C, C1, ir⟩ := ExitG.irG
  refine ⟨32 * C * (16 / min η 1 * (1 + (0 : ℕ))) ^ 2, fun ρ J hρ hJ I P V i i' σ σ' c c' hσ hσ' hV hV' x hx y hy ne d => ?_⟩
  obtain ⟨ρ', W⟩ := wlaw hρ
  have J0 := hJ.1.le
  have L := W.good.nice.law
  have R0 : 0 < nrm (x - y) := nrm_pos (sub_ne_zero.2 ne)
  rw [← nrm_norm] at d ⊢
  rw [gibbs_gg W J0]
  exact ExitG.wall_decay L W.lieb C1 (V := V) (fun a b => (ir L W.lieb W.fin W.bd _ (W.crit J hJ) V a b).2) α0 α1 (lt_min η0 one_pos) (min_le_right _ _)
    (fun j j0 jI => by rw [← exitW_ph W J0 j0]; exact (P j j0 jI).trans (by linarith [min_le_left η 1])) hσ hσ' hV hV' hx hy rfl R0 (by exact_mod_cast d)

/-! ### `BD` -/

lemma phiK_two {J : ℝ} (hJ : 0 ≤ J) : phiK J (-2) = fl J.toNNReal := by
  ext x y
  unfold phiK fl
  rw [Real.coe_toNNReal _ hJ]
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]
    split_ifs <;> simp

/-- The two-point function of the state is a limit of those in finite sets. -/
lemma ads_two {ρ ρ' : Measure ℝ} (W : WLaw ρ ρ') {J : ℝ} (hJ : 0 ≤ J) {τ : ProbabilityMeasure (Site → ℝ)} (h : AdsState ρ (phiK J (-2)) τ) :
    ∃ V : ℕ → Finset Z4, (∀ i, ∀ x ∈ V i, 0 < x 3) ∧ ∀ x y, Tendsto (fun i => ExitG.gg ρ' J.toNNReal (V i) x y) atTop (𝓝 (J * ∫ φ, φ x * φ y ∂(τ : Measure (Site → ℝ)))) := by
  classical
  obtain ⟨m, hm, st⟩ := h
  refine ⟨fun i => half (m i), fun i x hx => (Finset.mem_filter.1 hx).2, fun x y => ?_⟩
  obtain ⟨M, hM⟩ := W.good.bdd J.toNNReal
  have N := W.good.nice
  have ex : Exh (fun x : Z4 => 0 < x 3) fun i => half (m i) := ⟨fun i x hx => (Finset.mem_filter.1 hx).2, fun x hx => by
    filter_upwards [hm.eventually_ge_atTop (nrm x)] with i hi
    exact Finset.mem_filter.2 ⟨mem_zb.2 hi, hx⟩⟩
  have B : Below J.toNNReal (fl J.toNNReal) (fun x : Z4 => 0 < x 3) := ⟨fun x y _ _ _ => fl_nonneg x y, fun _ _ _ _ => le_rfl, fun x y _ _ => fl_symm x y⟩
  have l : Tendsto (fun i => law N.law (fl J.toNNReal) (half (m i))) atTop (𝓝 τ) := by
    rw [← phiK_two hJ]; exact (lim_iff N W.good.same).2 st
  have lc : Loc {x, y} fun φ : Cfg => φ x * φ y := ((loc_coord x).mono (by simp)).mul ((loc_coord y).mono (by simp))
  refine ((lim_loc N B hM ex l lc).2.const_mul J).congr fun i => ?_
  rw [← gibbs_gg W hJ, law_ev N.law _ lc.1.measurable]
  change J * gibbsK ρ' (fl J.toNNReal) (half (m i)) (fun φ => φ x * φ y) = _
  rw [W.good.same.1, flat_K ρ hJ]

lemma hgt_eq (x : Z4) : Exit.ht 3 1 0 x = x 3 := by unfold Exit.ht; ring

/-- The bound in finite volume, in lattice units. -/
lemma row_cond {α η q : ℝ} (hα : 1 / 2 < α) (α1 : α ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1) (j₀ : ℕ) (hq : 3 / 2 < q) (qα : q < 1 + α) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ρ ρ' : Measure ℝ}, WLaw ρ ρ' → ∀ J, AtMostCritical ρ J → (∀ j, j₀ < j → exitW ρ J j * ((6 + 2 ^ α) / 8) ≤ 1 - η) → ∀ D : Finset Z4, (∀ x ∈ D, 0 < x 3) →
      ∀ L : ℝ, 1 ≤ L → ∀ x : Z4, 0 < x 3 → ∀ V : Finset Z4, (∀ y ∈ V, 0 < y 3) →
        ∑ y ∈ V, ExitG.gg ρ' J.toNNReal D x y * ((y 3 : ℝ) ^ (q - 3) * Tm L y ^ (-(2 * q))) ≤ A * ((x 3 : ℝ) ^ (q - 1) * Tm L x ^ (-(2 * q))) := by
  classical
  obtain ⟨C, C1, ir⟩ := ExitG.irG
  obtain ⟨B, B0, hB⟩ := half_sum hα α1 hq qα
  have C0 : 0 < C := by linarith
  set K := 32 * C * (16 / η * (1 + (j₀ : ℝ))) ^ 2 with hK
  have K0 : 0 < K := by positivity
  refine ⟨C + K * B, by positivity, fun {ρ ρ'} W J hJ P D hD L hL x hx V hV => ?_⟩
  have J0 := hJ.1.le
  have Lw := W.good.nice.law
  have h0 : (1 : ℝ) ≤ x 3 := by exact_mod_cast hx
  have T0 : ∀ y, 0 < Tm L y := fun y => lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have g0 : ∀ y, 0 ≤ ExitG.gg ρ' J.toNNReal D x y := fun y => ExitG.gg_nn Lw _ _ _
  have w0 : ∀ y ∈ V, 0 ≤ (y 3 : ℝ) ^ (q - 3) * Tm L y ^ (-(2 * q)) := fun y hy => by
    have : (0 : ℝ) < y 3 := by exact_mod_cast hV y hy
    have := T0 y
    positivity
  rw [← Finset.sum_filter_add_sum_filter_not V (fun y => y ≠ x), add_comm, add_mul]
  refine add_le_add ?_ ?_
  · -- the diagonal term
    have e : V.filter (fun y => ¬ y ≠ x) ⊆ {x} := fun y hy => Finset.mem_singleton.2 (not_not.1 (Finset.mem_filter.1 hy).2)
    have x0 : 0 ≤ ExitG.gg ρ' J.toNNReal D x x * ((x 3 : ℝ) ^ (q - 3) * Tm L x ^ (-(2 * q))) := mul_nonneg (g0 x) (by have := T0 x; positivity)
    refine (Finset.sum_le_sum_of_subset_of_nonneg e fun y hy _ => by rw [Finset.mem_singleton.1 hy]; exact x0).trans ?_
    rw [Finset.sum_singleton]
    have t := (Real.rpow_pos_of_pos (T0 x) (-(2 * q))).le
    exact mul_le_mul (ir Lw W.lieb W.fin W.bd _ (W.crit J hJ) D x x).1 (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h0 (by linarith)) t) (by positivity) C0.le
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB L hL x hx V hV) K0.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨yV, ne⟩ := Finset.mem_filter.1 hy
    have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hV y yV
    have R0 : 0 < nrm (y - x) := nrm_pos (sub_ne_zero.2 ne)
    have r0 : (0 : ℝ) < nrm (y - x) := by exact_mod_cast R0
    unfold term
    rw [← mul_assoc K]
    refine mul_le_mul_of_nonneg_right ?_ (w0 y yV)
    have m1 := (ExitG.mf_pos (α := α) (by linarith : (0 : ℝ) < x 3) r0).le
    have m2 := (ExitG.mf_pos (α := α) y0 r0).le
    by_cases k : x ∈ D ∧ y ∈ D
    · have hh : ∀ z ∈ D, 1 ≤ Exit.ht 3 1 0 z := fun z hz => by rw [hgt_eq]; exact hD z hz
      have key := ExitG.wall_decay (J := J.toNNReal) Lw W.lieb C1 (V := D) (fun a b => (ir Lw W.lieb W.fin W.bd _ (W.crit J hJ) D a b).2) (by linarith : 0 < α) α1 η0 η1 (j0 := j₀) (I := nrm (y - x))
        (fun j j0 _ => by rw [← exitW_ph W J0 (by omega)]; exact P j j0) (Or.inl rfl) (Or.inl rfl) hh hh k.1 k.2 (nrm_sub_comm x y) R0 (by omega)
      rw [hgt_eq, hgt_eq] at key
      refine key.trans (le_of_eq ?_)
      rw [Real.rpow_neg r0.le, Real.rpow_ofNat, ← hK]
      ring
    · rw [ExitG.gg_out (by tauto)]
      have := Real.rpow_nonneg r0.le (-2)
      positivity

/-- `ω` and `T`. -/
lemma omg_T {L : ℕ} (hL : 0 < L) {y : Site} (hy : 0 < y 3) :
    2 * L * y 3 / (5 * Tm L y ^ 2) ≤ omg (fun i => y i / L) ∧ omg (fun i => y i / L) ≤ 2 * L * y 3 / Tm L y ^ 2 := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hy
  have T0 : 0 < Tm L y := l0.trans_le (le_max_left _ _)
  set S := ∑ i, (y i : ℝ) ^ 2 with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : omg (fun i => y i / L) = 2 * L * y 3 / ((L : ℝ) ^ 2 + S) := by
    have : ∑ i, ((y i : ℝ) / L) ^ 2 = S / (L : ℝ) ^ 2 := by simp only [div_pow]; rw [← Finset.sum_div]
    unfold omg
    rw [this]; field_simp
  have n0 : (0 : ℝ) ≤ nrm y := Nat.cast_nonneg _
  have a : S ≤ 4 * (nrm y : ℝ) ^ 2 := Exit.sq_nrm y
  have b : (nrm y : ℝ) ^ 2 ≤ S := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (y i).natAbs
    have : (nrm y : ℝ) ^ 2 = (y i : ℝ) ^ 2 := by
      rw [show nrm y = (y i).natAbs from hi, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [this]; exact Finset.single_le_sum (f := fun i => (y i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have t1 : (L : ℝ) ^ 2 ≤ Tm L y ^ 2 := pow_le_pow_left₀ l0.le (le_max_left _ _) 2
  have t2 : (nrm y : ℝ) ^ 2 ≤ Tm L y ^ 2 := pow_le_pow_left₀ n0 (le_max_right _ _) 2
  have t3 : Tm L y ^ 2 ≤ (L : ℝ) ^ 2 + S := by
    unfold Tm
    rcases max_choice (L : ℝ) (nrm y) with h | h <;> rw [h] <;> nlinarith
  rw [e]
  exact ⟨div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith), div_le_div_of_nonneg_left (by positivity) (by positivity) t3⟩

/-- **The condition for `BD`.** -/
theorem wall_cond : WallCond := by
  intro ρ J L μ τ hρ hJ hL _ hτ θ j₀ hθ P c₁ c0 hs
  choose ρ' W using fun n => wlaw (hρ n)
  -- the exponent
  obtain ⟨α, hα, α1, hαθ⟩ : ∃ α : ℝ, 1 / 2 < α ∧ α ≤ 1 ∧ θ * ((6 + 2 ^ α) / 8) < 1 := by
    have c : Continuous fun α : ℝ => θ * ((6 + 2 ^ α) / 8) := by
      have : Continuous fun α : ℝ => (2 : ℝ) ^ α := Real.continuous_const_rpow (by norm_num)
      fun_prop
    have v : θ * ((6 + 2 ^ (1 / 2 : ℝ)) / 8) < 1 := by
      rw [← Real.sqrt_eq_rpow]
      rw [lt_div_iff₀ (by positivity)] at hθ
      linarith
    have e1 : ∀ᶠ α in 𝓝[>] (1 / 2 : ℝ), θ * ((6 + 2 ^ α) / 8) < 1 := ((c.tendsto _).eventually_lt_const v).filter_mono nhdsWithin_le_nhds
    obtain ⟨α, h1, h2, h3⟩ := (e1.and (Ioc_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    exact ⟨α, h2, h3, h1⟩
  set η := min (1 - θ * ((6 + 2 ^ α) / 8)) 1 with hη
  have η0 : 0 < η := lt_min (by linarith) one_pos
  set q := (5 / 2 + α) / 2 with hq
  have q1 : 3 / 2 < q := by rw [hq]; linarith
  have q2 : q < 1 + α := by rw [hq]; linarith
  obtain ⟨A, A0, H⟩ := row_cond hα α1 η0 (min_le_right _ _) j₀ q1 q2
  refine ⟨25 * A / c₁, q, q1, by linarith, ?_⟩
  filter_upwards [P, hs, hL.eventually_ge_atTop 1] with n hP hc hn x hx V hV
  have J0 := (hJ n).1
  have l0 : (0 : ℝ) < L n := by exact_mod_cast hn
  have l1 : (1 : ℝ) ≤ L n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  have T0 : ∀ y, 0 < Tm (L n) y := fun y => l0.trans_le (le_max_left _ _)
  obtain ⟨D, hD, lim⟩ := ads_two (W n) J0.le (hτ n)
  -- the bound for the state, in lattice units
  have row : ∑ y ∈ V, (J n * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ))) * ((y 3 : ℝ) ^ (q - 3) * Tm (L n) y ^ (-(2 * q))) ≤ A * ((x 3 : ℝ) ^ (q - 1) * Tm (L n) x ^ (-(2 * q))) := by
    refine le_of_tendsto' (tendsto_finsetSum V fun y _ => (lim x y).mul_const _) fun i => H (W n) (J n) (hJ n) (fun j hj => ?_) (D i) (hD i) (L n) l1 x hx V hV
    refine (mul_le_mul_of_nonneg_right (hP j hj) (by positivity)).trans ?_
    linarith [min_le_left (1 - θ * ((6 + 2 ^ α) / 8)) 1]
  set c := (L n : ℝ) * (2 * L n) ^ q with hcd
  have cp : 0 < c := by positivity
  have left : (1 / (L n : ℝ)) ^ 4 * ∑ y ∈ V, (J n * (L n : ℝ) ^ 2 * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ))) * ((y 3 / L n : ℝ) ^ 3)⁻¹ * omg (fun i => y i / L n) ^ q
      ≤ c * ∑ y ∈ V, (J n * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ))) * ((y 3 : ℝ) ^ (q - 3) * Tm (L n) y ^ (-(2 * q))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hV y hy
    have G0 : 0 ≤ J n * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ)) := ge_of_tendsto' (lim x y) fun i => ExitG.gg_nn (W n).good.nice.law _ _ _
    obtain ⟨o1, o2⟩ := omg_T hn (hV y hy)
    have o0 : 0 ≤ omg fun i => (y i : ℝ) / L n := le_trans (by have := T0 y; positivity) o1
    have o := Real.rpow_le_rpow o0 o2 (by linarith : 0 ≤ q)
    have t : (2 * L n * y 3 / Tm (L n) y ^ 2 : ℝ) ^ q = (2 * L n) ^ q * (y 3 : ℝ) ^ q * Tm (L n) y ^ (-(2 * q)) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) y0.le, ← Real.rpow_natCast, ← Real.rpow_mul (T0 y).le, Real.rpow_neg (T0 y).le]; push_cast; rfl
    rw [t] at o
    have p : (y 3 : ℝ) ^ (q - 3) = (y 3 : ℝ) ^ q * ((y 3 : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_sub y0, Real.rpow_ofNat]; rfl
    calc _ = (J n * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ))) * ((L n : ℝ) * ((y 3 : ℝ) ^ 3)⁻¹) * omg (fun i => y i / L n) ^ q := by field_simp
      _ ≤ (J n * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ))) * ((L n : ℝ) * ((y 3 : ℝ) ^ 3)⁻¹) * ((2 * L n) ^ q * (y 3 : ℝ) ^ q * Tm (L n) y ^ (-(2 * q))) := mul_le_mul_of_nonneg_left o (by positivity)
      _ = _ := by rw [p, hcd]; ring
  refine left.trans ((mul_le_mul_of_nonneg_left row cp.le).trans ?_)
  -- the right side
  obtain ⟨o1, -⟩ := omg_T hn hx
  have o := Real.rpow_le_rpow (by have := T0 x; positivity) o1 (by linarith : 0 ≤ q)
  have t : (2 * L n * x 3 / (5 * Tm (L n) x ^ 2) : ℝ) ^ q = (5 ^ q)⁻¹ * ((2 * L n) ^ q * (x 3 : ℝ) ^ q * Tm (L n) x ^ (-(2 * q))) := by
    have a1 : (2 * L n * x 3 : ℝ) ^ q = (2 * L n) ^ q * (x 3 : ℝ) ^ q := Real.mul_rpow (by positivity) h0.le
    have a2 : (5 * Tm (L n) x ^ 2 : ℝ) ^ q = 5 ^ q * Tm (L n) x ^ (2 * q) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_ofNat, ← Real.rpow_mul (T0 x).le]
    rw [Real.div_rpow (by positivity) (by have := T0 x; positivity), a1, a2, Real.rpow_neg (T0 x).le, div_eq_mul_inv, mul_inv]; ring
  rw [t] at o
  have five : (5 : ℝ) ^ q ≤ 25 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : q ≤ 2)).trans (by norm_num)
  have f0 : (0 : ℝ) < 5 ^ q := by positivity
  have p : (x 3 : ℝ) ^ (q - 1) = (x 3 : ℝ) ^ q * (x 3 : ℝ)⁻¹ := by rw [Real.rpow_sub_one h0.ne']; rfl
  set Z := (2 * L n : ℝ) ^ q * (x 3 : ℝ) ^ q * Tm (L n) x ^ (-(2 * q)) with hZ
  have Z0 : 0 ≤ Z := by have := T0 x; positivity
  have one : 1 ≤ 25 * (5 ^ q : ℝ)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ f0]; linarith
  calc _ = A * ((L n : ℝ) * (x 3 : ℝ)⁻¹) * Z := by rw [p, hcd, hZ]; ring
    _ ≤ A * ((L n : ℝ) * (x 3 : ℝ)⁻¹) * (25 * (5 ^ q)⁻¹ * Z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_mul_of_one_le_left Z0 one
    _ = 25 * A / c₁ * c₁ * (x 3 / L n : ℝ)⁻¹ * ((5 ^ q)⁻¹ * Z) := by field_simp
    _ ≤ 25 * A / c₁ * sizeS (J n) (μ n) (L n) * (x 3 / L n : ℝ)⁻¹ * omg (fun i => x i / L n) ^ q := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)) o (by positivity) ?_
        have := c0.trans_le hc
        positivity

end FlatTriviality
