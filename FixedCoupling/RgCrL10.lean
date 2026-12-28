import FixedCoupling.RgCrL9
/-!
# Package C14, part 10: limits of flows on growing tori are flows on the infinite lattice
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- A sequence of flows on growing tori. -/
structure crL_Sq (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR C lam : ℝ) (N : ℕ → ℕ) (s m : ℕ → ℝ) (gb : ℕ → ℕ → ℝ) (V : ℕ → ℕ → ℝ × ℝ × ℝ)
    (K : ∀ n j, st_Act L (N n) j) : Prop where
  hN : ∀ n, n + 2 ≤ N n
  t : ∀ n, crL_Tor L (N n) (s n) (m n)
  good : ∀ n, crit_Good Nc L (N n) q Cp CR C lam (s n) (m n) (gb n) (V n) (K n)

/-- Smallness of `lam`. -/
structure crL_lm (C gs lam : ℝ) : Prop where
  C0 : 0 < C
  l0 : 0 < lam
  l1 : 2 * lam ≤ gs
  l2 : 4 * C * lam ≤ 1

section
variable {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B lam C σ : ℝ} {N : ℕ → ℕ} {s m : ℕ → ℝ} {gb : ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℝ × ℝ × ℝ}
  {K : ∀ n j, st_Act L (N n) j}

theorem crL_g0 {N : ℕ} {σ m2 : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j} (l : crL_lm C gs lam) (hN : 0 < N)
    (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) : lam / 4 ≤ gb 0 ∧ gb 0 ≤ 2 * lam := by
  have l0 := l.l0; have C0 := l.C0
  have u := h.g0 hN l0 (by nlinarith [l.l2, mul_pos C0 l0])
  refine ⟨?_, u⟩
  have z := (h.z_le 0 hN).1
  have : C * gb 0 ≤ 1 / 2 := by
    calc _ ≤ C * (2 * lam) := by gcongr
      _ ≤ _ := by linarith [l.l2]
  have z' := abs_le.1 (z.trans this)
  rw [h.start.1, h.start.2]
  nlinarith [mul_nonneg l0.le (show 0 ≤ (1 + (V 0).2.1) ^ 2 - 1 / 4 by nlinarith)]

theorem crL_m0 (hL : 81 ≤ L) (h : crL_Sq Nc L q Cp CR C lam N s m gb V K) : Tendsto m atTop (𝓝 0) := by
  have L2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  refine squeeze_zero (fun n => (h.t n).m0) (fun n => (h.t n).m1.trans ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [one_div, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ n ≤ 2 ^ (2 * N n) := pow_le_pow_right₀ (by norm_num) (by have := h.hN n; omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) L2 _

theorem crL_Sq.shift (h : crL_Sq Nc L q Cp CR C lam N s m gb V K) {φ : ℕ → ℕ} (hφ : ∀ n, n ≤ φ n) :
    crL_Sq Nc L q Cp CR C lam (fun n => N (φ n)) (fun n => s (φ n)) (fun n => m (φ n)) (fun n => gb (φ n)) (fun n => V (φ n)) (fun n => K (φ n)) :=
  ⟨fun n => by have := h.hN (φ n); have := hφ n; show n + 2 ≤ N (φ n); omega, fun n => h.t _, fun n => h.good _⟩

/-- **The limit is a flow of infinite length.** -/
theorem crL_lim0 (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (l : crL_lm C gs lam) (h : crL_Sq Nc L q Cp CR C lam N s m gb V K) (hσ : (L : ℝ)⁻¹ < σ)
    (hs : Tendsto s atTop (𝓝 σ)) {g₀ : ℕ → ℝ} {V₀ : ℕ → ℝ × ℝ × ℝ} (hg : ∀ j, Tendsto (fun n => gb n j) atTop (𝓝 (g₀ j)))
    (hV : ∀ j, Tendsto (fun n => V n j) atTop (𝓝 (V₀ j))) : crL_Inf Nc L Cp C lam σ g₀ V₀ := by
  have hm := crL_m0 X.hL h
  have σ1 : σ ≤ 1 := le_of_tendsto' hs fun n => (h.t n).s1
  have hN : ∀ {n j : ℕ}, j ≤ n → j + 1 < N n := fun {n j} hj => by have := h.hN n; omega
  have ev : ∀ {P : ℕ → Prop} (j : ℕ), (∀ n, j ≤ n → P n) → ∀ᶠ n in atTop, P n := fun j H => (eventually_ge_atTop j).mono H
  have v1 := fun j => (continuous_fst.tendsto _).comp (hV j)
  have v2 := fun j => ((continuous_fst.comp continuous_snd).tendsto _).comp (hV j)
  have v3 := fun j => ((continuous_snd.comp continuous_snd).tendsto _).comp (hV j)
  have st : g₀ 0 = (V₀ 0).1 ∧ (V₀ 0).1 = lam * (1 + (V₀ 0).2.1) ^ 2 :=
    ⟨tendsto_nhds_unique (hg 0) ((v1 0).congr fun n => ((h.good n).start.1).symm),
      tendsto_nhds_unique (v1 0) ((((v2 0).const_add 1).pow 2).const_mul lam |>.congr fun n => ((h.good n).start.2).symm)⟩
  have ra : ∀ j, g₀ j / 2 ≤ g₀ (j + 1) ∧ g₀ (j + 1) ≤ g₀ j := fun j =>
    ⟨le_of_tendsto_of_tendsto ((hg j).div_const 2) (hg (j + 1)) (ev j fun n hn => ((h.good n).ratio j (hN hn)).1),
      le_of_tendsto_of_tendsto (hg (j + 1)) (hg j) (ev j fun n hn => ((h.good n).ratio j (hN hn)).2)⟩
  have g0n := fun n => crL_g0 l (show 0 < N n by have := h.hN n; omega) (h.good n)
  have po : ∀ j, 0 < g₀ j := fun j => by
    induction j with
    | zero => exact lt_of_lt_of_le (by have := l.l0; positivity) (ge_of_tendsto' (hg 0) fun n => (g0n n).1)
    | succ j ih => linarith [(ra j).1]
  have up : g₀ 0 ≤ 2 * lam := le_of_tendsto' (hg 0) fun n => (g0n n).2
  have an : ∀ j, g₀ j ≤ gs := fun j => by
    induction j with
    | zero => exact up.trans l.l1
    | succ j ih => exact (ra j).2.trans ih
  have dm : ∀ j, crL_Dm L j Cp (g₀ j) (V₀ j) := fun j =>
    ⟨le_of_tendsto_of_tendsto ((hg j).div_const 4) (v1 j) (ev j fun n hn => (crL_gD (h.good n) (show j < N n by have := @hN n j hn; omega)).1),
      le_of_tendsto_of_tendsto (v1 j) ((hg j).const_mul 4) (ev j fun n hn => (crL_gD (h.good n) (show j < N n by have := @hN n j hn; omega)).2.1),
      le_of_tendsto_of_tendsto (v2 j).abs ((hg j).const_mul Cp) (ev j fun n hn => (crL_gD (h.good n) (show j < N n by have := @hN n j hn; omega)).2.2.1),
      le_of_tendsto_of_tendsto (v3 j).abs (((hg j).const_mul Cp).div_const _) (ev j fun n hn => (crL_gD (h.good n) (show j < N n by have := @hN n j hn; omega)).2.2.2)⟩
  refine ⟨st, up, po, ra, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, dm, fun N' j hj => ?_⟩
  · have b := crL_bl X (j + 2) j (fun n => ((inv_nonneg.2 (Nat.cast_nonneg L)).trans_lt (h.t n).s0).le) ((inv_nonneg.2 (Nat.cast_nonneg L)).trans_lt hσ).le hs hm
    refine tendsto_nhds_unique (hg (j + 1)) (((hg j).sub (b.mul ((hg j).pow 2))).congr' (ev j fun n hn => ?_))
    exact (crL_gR X (h.t n) (h.good n) (hN hn)).symm
  · refine le_of_tendsto_of_tendsto ((v1 j).sub (hg j)).abs ((((hg j).pow 2).mul ((Real.continuousAt_log (po j).ne').tendsto.comp (hg j)).abs).const_mul C)
      (ev j fun n hn => (h.good n).g_near j (by have := @hN n j hn; omega))
  · exact le_of_tendsto_of_tendsto (v2 j).abs ((hg j).const_mul C) (ev j fun n hn => ((h.good n).z_le j (by have := @hN n j hn; omega)).1)
  · exact le_of_tendsto_of_tendsto (v3 j).abs (((hg j).const_mul C).div_const _) (ev j fun n hn => (h.good n).nu_le j (by have := @hN n j hn; omega))
  · have sh : Tendsto (fun n => n + N') atTop atTop := tendsto_add_atTop_nat N'
    have h' := h.shift (φ := fun n => n + N') (fun n => by omega)
    have le : ∀ n, N' + 2 ≤ N (n + N') := fun n => by have := h.hN (n + N'); omega
    have gsn : ∀ n, gb (n + N') 0 ≤ gs := fun n => (g0n _).2.trans l.l1
    have t := crL_ct X (N := N') (J := j) hj (s := fun n => s (n + N')) (m := fun n => m (n + N')) (G := fun n => gb (n + N')) (W := fun n => V (n + N')) (G₀ := g₀) (W₀ := V₀)
      (fun n => (h'.t n).mono (by have := le n; omega)) (crL_tor0 hσ σ1 N') (hs.comp sh) (hm.comp sh)
      (fun n i hi => ⟨(h'.good n).pos i (by have := le n; omega), (crL_gle (h'.good n) (by have := le n; omega)).trans (gsn n)⟩)
      (fun n i hi => (h'.good n).ratio i (by have := le n; omega)) (fun n i hi => crL_gD (h'.good n) (by have := le n; omega))
      (fun i _ => ⟨po i, an i⟩) (fun i _ => ra i) (fun i _ => dm i) (fun i _ => (hV i).comp sh) j le_rfl
    refine tendsto_nhds_unique ((hV (j + 1)).comp sh) (t.2.congr fun n => ?_)
    exact (crL_gT X (h'.t n) (h'.good n) (gsn n) (by have := le n; omega) hj).symm

/-- **Compactness.** -/
theorem crL_cpt (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (l : crL_lm C gs lam) (h : crL_Sq Nc L q Cp CR C lam N s m gb V K) (hσ : (L : ℝ)⁻¹ < σ)
    (hs : Tendsto s atTop (𝓝 σ)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g₀ V₀, crL_Inf Nc L Cp C lam σ g₀ V₀ ∧ Tendsto (fun n => V (φ n) 0) atTop (𝓝 (V₀ 0)) := by
  classical
  have Cp1 := X.Cp1
  let W : ℕ → ℕ → ℝ × ℝ × ℝ × ℝ := fun n j => if j < N n then (gb n j, V n j) else 0
  have hW : ∀ n, W n ∈ Set.pi Set.univ fun _ : ℕ => Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) (4 + Cp) := fun n j _ => by
    rw [mem_closedBall_zero_iff]
    show ‖if j < N n then (gb n j, V n j) else 0‖ ≤ _
    split_ifs with hj
    · have g1 : gb n j ≤ 1 := (crL_gle (h.good n) hj).trans (((crL_g0 l (by omega) (h.good n)).2.trans l.l1).trans X.g1)
      have g0 := (h.good n).pos j hj
      obtain ⟨d1, d2, d3, d4⟩ := crL_gD (h.good n) hj
      have L1 : (1 : ℝ) ≤ (L : ℝ) ^ (2 * j) := one_le_pow₀ (by exact_mod_cast NeZero.pos L)
      refine norm_prod_le_iff.2 ⟨?_, crE_le ?_ ?_ ?_⟩
      · show |gb n j| ≤ _; rw [abs_of_pos g0]; linarith
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact d3.trans (by nlinarith)
      · exact d4.trans ((div_le_self (by positivity) L1).trans (by nlinarith))
    · rw [norm_zero]; linarith
  obtain ⟨W₀, -, φ, hφ, hl⟩ := (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℝ × ℝ × ℝ × ℝ) (4 + Cp)).tendsto_subseq hW
  have pt := fun j => tendsto_pi_nhds.1 hl j
  have eq : ∀ j, ∀ᶠ n in atTop, W (φ n) j = (gb (φ n) j, V (φ n) j) := fun j => (eventually_ge_atTop j).mono fun n hn => by
    have := h.hN (φ n); have := hφ.id_le n
    exact ite_eq_left (show j < N (φ n) by simp only [id] at this; omega)
  have hg : ∀ j, Tendsto (fun n => gb (φ n) j) atTop (𝓝 (W₀ j).1) := fun j =>
    ((continuous_fst.tendsto _).comp (pt j)).congr' ((eq j).mono fun n e => congrArg Prod.fst e)
  have hV : ∀ j, Tendsto (fun n => V (φ n) j) atTop (𝓝 (W₀ j).2) := fun j =>
    ((continuous_snd.tendsto _).comp (pt j)).congr' ((eq j).mono fun n e => congrArg Prod.snd e)
  exact ⟨φ, hφ, fun j => (W₀ j).1, fun j => (W₀ j).2, crL_lim0 X l (h.shift fun n => hφ.id_le n) hσ (hs.comp hφ.tendsto_atTop) hg hV, hV 0⟩

/-- With uniqueness, the whole sequence converges. -/
theorem crL_cv (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (l : crL_lm C gs lam) (h : crL_Sq Nc L q Cp CR C lam N s m gb V K) (hσ : (L : ℝ)⁻¹ < σ)
    (hs : Tendsto s atTop (𝓝 σ)) {V₀ : ℕ → ℝ × ℝ × ℝ} (hu : ∀ g V, crL_Inf Nc L Cp C lam σ g V → V 0 = V₀ 0) :
    Tendsto (fun n => V n 0) atTop (𝓝 (V₀ 0)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, g, W, hi, ht⟩ := crL_cpt X l (h.shift fun n => hψ'.id_le n) hσ (hs.comp hψ'.tendsto_atTop)
  exact ⟨fun n => ψ (φ n), by rw [← hu g W hi]; exact ht⟩
end
end Rg
