import RealTime.SoftPh
import FixedCoupling.RgCrE12
/-!
# The product of the multipliers: `p_J / (g_J/g_0)^{1/3}` converges
-/
open Finset Filter MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

/-- `p_J` along a critical flow. -/
noncomputable def pG (Nc L N J : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) (V : ℕ → ℝ × ℝ × ℝ) (K : ∀ j, st_Act L N j) : ℝ :=
  (crit_par Nc L N J q Cp σ m2).p (fun j => crit_gam (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j)) (fun j => crit_V (V j)) K J

/-- The linear flow depends only on the background at the smaller scales. -/
theorem lin_congr {E : fl_Par} {γ γ' : ℕ → ℂ} {V V' : ℕ → E.Pot} {K K' : ∀ j, E.Act j} : ∀ j, (∀ l < j, γ l = γ' l ∧ V l = V' l ∧ K l = K' l) →
    E.lin γ V K j = E.lin γ' V' K' j
  | 0, _ => rfl
  | j + 1, h => by
    obtain ⟨a, b, c⟩ := h j (by omega)
    unfold fl_Par.lin
    rw [lin_congr j fun l hl => h l (by omega), a, b, c]

theorem pG_eq {Nc L N J : ℕ} [NeZero L] {q : st_Prm} {Cp CR C lam σ m2 : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j}
    (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hJ : J < N) : pG Nc L N J q Cp σ m2 V K = pW Nc L N q Cp σ m2 V J := by
  unfold pG pW fl_Par.p
  rw [lin_congr (E := crit_par Nc L N J q Cp σ m2) (γ' := gW Nc L N σ m2 V) (V' := fun j => crit_V (V j)) (K' := crL_K Nc L N σ m2 V) J fun l hl => ?_]
  have e := crL_gK h l (by omega)
  exact ⟨by show crit_gam _ _ _ (K l) = _; rw [e]; rfl, rfl, e⟩

theorem eta_lim : Tendsto eta (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x + |x * Real.log x|) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun x : ℝ => x + |x * Real.log x| := continuous_id.add Real.continuous_mul_log.abs
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  unfold eta; rw [abs_mul, abs_of_pos hx]; ring

/-- **The limit of the product.** `ρ` depends on `lam` only, and `ρ → 1` for `lam → 0`. -/
theorem P_conv : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ ls Kc : ℝ, 0 < ls ∧ 0 < Kc ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls →
    ∃ ρ : ℝ, 0 < ρ ∧ |ρ - 1| ≤ Kc * eta (2 * lam) ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ i₀ : ℕ, ∀ N ≥ N₀, ∀ m2 : ℝ, 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
      ∀ gb V K, crit_Good Nc L N q Cp CR C lam 1 m2 gb V K → ∀ J, i₀ ≤ J → J + 2 ≤ N →
        |pG Nc L N J q Cp 1 m2 V K / (gb J / gb 0) ^ (1 / 3 : ℝ) - ρ| ≤ ε := by
  refine fl_mono (fl_and (fl_and P_tail der) (fl_and (fl_and step_cont crL_ctx) crE_crit_a)) ?_
  rintro Nc L _ q Cp CL CR Cc Mc hCp _ hCR _ - ⟨⟨HT, HD⟩, ⟨HS, A, C1, C2, M, gs, c, BX, X⟩, Ca, la, Ca0, la0, ha⟩ C hC
  set D := max C Ca with hDD
  have D0 : 0 < D := lt_max_of_lt_left hC
  obtain ⟨Ct, gt, Ct0, gt0, HT⟩ := HT (max 1 D) (le_max_left _ _)
  obtain ⟨gd, B, gd0, B1, HD⟩ := HD D D0.le
  obtain ⟨gc, gc0, gc1, HS⟩ := HS B B1
  obtain ⟨lu, lu0, hu⟩ := crL_unique X D0.le
  have g0 := X.g0
  obtain ⟨ls, ls0, G1, G2, G3, G4, G5, G6, G7⟩ : ∃ ls : ℝ, 0 < ls ∧ ls ≤ la ∧ ls ≤ lu ∧ ls ≤ gs / 2 ∧ ls ≤ gt / 2 ∧ ls ≤ gd / 2 ∧ ls ≤ gc / 2 ∧ ls ≤ 1 / (4 * D) :=
    ⟨min la (min lu (min (gs / 2) (min (gt / 2) (min (gd / 2) (min (gc / 2) (1 / (4 * D))))))), by positivity,
      by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨ls, Ct, ls0, Ct0, fun lam l0 l1 => ?_⟩
  have L81 : (81:ℝ) ≤ L := by exact_mod_cast X.hL
  have G8 := l1.trans G7
  rw [le_div_iff₀ (by positivity)] at G8
  have lD : crL_lm D gs lam := ⟨D0, l0, by linarith, by linarith⟩
  have Li : (L:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have lam1 : 2 * lam ≤ 1 := by linarith [X.g1]
  have HS' : StepC Nc L q Cp CR (min gd gc) B := fun N j σ m2 T g v Kb V K σ₀ m₀ T₀ g₀ v₀ Kb₀ V₀ K₀ h h0 =>
    HS N j σ m2 T g v Kb V K σ₀ m₀ T₀ g₀ v₀ Kb₀ V₀ K₀ (fun n => { h n with g1 := (h n).g1.trans (min_le_right _ _) }) { h0 with g1 := h0.g1.trans (min_le_right _ _) }
  have HD' : Der Nc L q Cp CR D (min gd gc) B := fun i γ0 h => by
    obtain ⟨τ0, C', a, b, H⟩ := HD i γ0 h
    exact ⟨τ0, C', a, b, fun N σ m2 G W d h0 => H N σ m2 G W d (h0.trans (min_le_left _ _))⟩
  choose r hr using Rp_conv X lD (le_min (by linarith) (by linarith)) HS' HD' (fun g V g' V' => hu lam l0 (l1.trans G2) 1 Li le_rfl g V g' V') Li le_rfl
  -- the tail bound
  have g02 : ∀ {N m2 gb V K}, 2 ≤ N → crit_Good Nc L N q Cp CR D lam 1 m2 gb V K → gb 0 ≤ 2 * lam := fun hN h => (crL_g0 lD (by omega) h).2
  have tail : ∀ {N m2 gb V K}, 2 ≤ N → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → crit_Good Nc L N q Cp CR D lam 1 m2 gb V K → ∀ i j, i ≤ j → j + 2 ≤ N →
      |Rp Nc L N q Cp 1 m2 gb V j - Rp Nc L N q Cp 1 m2 gb V i| ≤ Ct * eta (gb i) ∧ 1 / 5 ≤ Rp Nc L N q Cp 1 m2 gb V j := fun {N m2 gb V K} hN m0 m1 h i j hij hj => by
    have b := crit_bgd (J := N - 2) h (by omega) (le_max_right 1 D)
    have LN : (0:ℝ) < (L:ℝ) ^ (2 * N) := by positivity
    have T := HT N 1 0 m2 hN (crit_ok (by omega) X.hL X.hLP Li le_rfl m0 m1)
      ((mul_le_mul_of_nonneg_right m1 LN.le).trans (by rw [inv_mul_cancel₀ LN.ne']; exact le_max_left _ _)) gb _ _ _ ((g02 hN h).trans (by linarith)) b i j hij (by omega)
    have e : ∀ k, k + 2 ≤ N → (crit_par Nc L N (N - 2) q Cp 1 m2).p (fun j => crit_gam (crit_w Nc L N j 1 m2) (crit_G Nc L N j 1 m2) (crit_V (V j)) (K j))
        (fun j => crit_V (V j)) K k = pW Nc L N q Cp 1 m2 V k := fun k hk => by
      rw [← pG_eq h (by omega)]
      exact congrArg (fun z : st_Pot L N × st_Act L N k => (2 * z.1 0 two).re) (sh_lin_J _ _ _ k)
    have e1 := e j hj
    have e2 := e i (by omega)
    have t := T
    rw [e1, e2] at t
    exact ⟨t.1, t.2.1⟩
  have small : ∀ {N m2 gb V K}, crit_Good Nc L N q Cp CR D lam 1 m2 gb V K → ∀ i : ℕ, 1 ≤ i → i < N → gb i ≤ D / i := fun {N m2 gb V K} h i hi hiN => by
    have i0 : (0:ℝ) < i := by exact_mod_cast hi
    have a := (h.asy i hiN).1
    have p := h.pos i hiN
    have b : D ≤ 1 / lam := by rw [le_div_iff₀ l0]; linarith
    have : (i:ℝ) / D ≤ 1 / gb i := by linarith
    rw [div_le_div_iff₀ D0 p] at this
    rw [le_div_iff₀ i0]; linarith
  have ex : ∀ N, 2 ≤ N → ∃ gb V K, crit_Good Nc L N q Cp CR D lam 1 0 gb V K := fun N hN => by
    obtain ⟨gb, V, K, h⟩ := ha lam l0 (l1.trans G1) N hN 1 0 Li le_rfl le_rfl (by positivity)
    exact ⟨gb, V, K, h.mono Ca0 (le_max_right _ _)⟩
  have rr : ∀ i j, i ≤ j → ∀ b, (∀ N gb V K, j + 2 ≤ N → crit_Good Nc L N q Cp CR D lam 1 0 gb V K → eta (gb i) ≤ b) → |r j - r i| ≤ Ct * b := fun i j hij b hb => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N1, h1⟩ := hr i (ε / 2) (by positivity)
    obtain ⟨N2, h2⟩ := hr j (ε / 2) (by positivity)
    obtain ⟨gb, V, K, h⟩ := ex (max (max N1 N2) (j + 2)) (by omega)
    have a1 := h1 _ (by omega) 0 le_rfl (by positivity) gb V K h
    have a2 := h2 _ (by omega) 0 le_rfl (by positivity) gb V K h
    have a3 := (tail (by omega) le_rfl (by positivity) h i j hij (by omega)).1
    have a4 := mul_le_mul_of_nonneg_left (hb _ gb V K (by omega) h) Ct0.le
    have b1 := abs_le.1 a1; have b2 := abs_le.1 a2; have b3 := abs_le.1 (a3.trans a4)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the bound `eta (D / i)` tends to zero
  have El : Tendsto (fun i : ℕ => Ct * eta (D / i)) atTop (𝓝 0) := by
    have t : Tendsto (fun i : ℕ => D / (i:ℝ)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, (eventually_ge_atTop 1).mono fun i hi => div_pos D0 (Nat.cast_pos.2 hi)⟩
    simpa using (eta_lim.comp t).const_mul Ct
  obtain ⟨n1, hn1⟩ := exists_nat_ge D
  have em : ∀ i : ℕ, max 1 n1 ≤ i → ∀ {N m2 gb V K}, i < N → crit_Good Nc L N q Cp CR D lam 1 m2 gb V K → eta (gb i) ≤ eta (D / i) := fun i hi N m2 gb V K hN h => by
    have i1 : 1 ≤ i := (le_max_left _ _).trans hi
    have i0 : (0:ℝ) < i := by exact_mod_cast i1
    refine eta_mono (h.pos i hN) (small h i i1 hN) ((div_le_one i0).2 (hn1.trans ?_))
    exact_mod_cast (le_max_right 1 n1).trans hi
  have cau : CauchySeq r := Metric.cauchySeq_iff'.2 fun ε hε => by
    obtain ⟨n, h1, h2⟩ := ((El.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max 1 n1))).exists
    exact ⟨n, fun j hj => by rw [Real.dist_eq]; exact (rr n j hj _ fun N gb V K hN h => em n h2 (by omega) h).trans_lt h1⟩
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete cau
  have r0 : r 0 = 1 := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨N1, h1⟩ := hr 0 ε hε
    obtain ⟨gb, V, K, h⟩ := ex (max N1 2) (by omega)
    have a := h1 _ (by omega) 0 le_rfl (by positivity) gb V K h
    have e : Rp Nc L (max N1 2) q Cp 1 0 gb V 0 = 1 := by
      have p0 : pW Nc L (max N1 2) q Cp 1 0 V 0 = 1 := by simp [pW, fl_Par.p, fl_Par.lin, fl_Par.v0]
      rw [Rp, p0, div_self (h.pos 0 (by omega)).ne']; simp
    rw [e] at a
    rwa [Real.dist_eq, abs_sub_comm]
  have rlo : ∀ j, 1 / 5 ≤ r j := fun j => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N1, h1⟩ := hr j ε hε
    obtain ⟨gb, V, K, h⟩ := ex (max N1 (j + 2)) (by omega)
    have a := (abs_le.1 (h1 _ (by omega) 0 le_rfl (by positivity) gb V K h)).2
    have b := (tail (by omega) le_rfl (by positivity) h j j le_rfl (by omega)).2
    linarith
  refine ⟨ρ, by have := ge_of_tendsto' hρ rlo; linarith, ?_, fun ε hε => ?_⟩
  · refine le_of_tendsto' (hρ.sub_const 1).abs fun j => ?_
    have := rr 0 j (Nat.zero_le _) (eta (2 * lam)) fun N gb V K hN h => eta_mono (h.pos 0 (by omega)) (g02 (by omega) h) lam1
    rwa [r0] at this
  · obtain ⟨i, ⟨h1, h2⟩, h3⟩ := (((El.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (eventually_ge_atTop (max 1 n1))).and
      ((hρ.sub_const ρ).abs.eventually (gt_mem_nhds (show |ρ - ρ| < ε / 4 by simpa using hε)))).exists
    obtain ⟨N1, h4⟩ := hr i (ε / 4) (by positivity)
    refine ⟨N1, i, fun N hN m2 m0 m1 gb V K h J hJ hJN => ?_⟩
    have h' := h.mono hC (le_max_left C Ca)
    rw [pG_eq h (by omega)]
    have a1 := h4 N hN m2 m0 m1 gb V K h'
    have a2 := (tail (by omega) m0 m1 h' i J hJ hJN).1.trans ((mul_le_mul_of_nonneg_left (em i h2 (by omega) h') Ct0.le).trans h1.le)
    have b1 := abs_le.1 a1; have b2 := abs_le.1 a2; have b3 := abs_lt.1 h3
    show |Rp Nc L N q Cp 1 m2 gb V J - ρ| ≤ ε
    exact abs_le.2 ⟨by linarith, by linarith⟩
end RealTime.Soft.P
