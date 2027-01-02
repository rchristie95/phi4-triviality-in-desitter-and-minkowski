import RealTime.SoftPg
import FixedCoupling.RgShUse
/-!
# Convergence of `p_i` at a fixed scale, when the torus grows
-/
open Finset Filter MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

section
variable {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c BX lam C gt B σ m2 : ℝ}

theorem crL_K_congr {N : ℕ} {V V' : ℕ → ℝ × ℝ × ℝ} : ∀ j, (∀ l < j, V l = V' l) → crL_K Nc L N σ m2 V j = crL_K Nc L N σ m2 V' j
  | 0, _ => rfl
  | j + 1, h => by
    show crL_kp Nc L N σ m2 j (V j) (crL_K Nc L N σ m2 V j) = crL_kp Nc L N σ m2 j (V' j) (crL_K Nc L N σ m2 V' j)
    rw [h j (by omega), crL_K_congr j fun l hl => h l (by omega)]

/-- A limit flow, together with the bound on the steps. -/
structure Lim (Nc L : ℕ) [NeZero L] (Cp C lam σ : ℝ) (g : ℕ → ℝ) (V : ℕ → ℝ × ℝ × ℝ) : Prop where
  I : crL_Inf Nc L Cp C lam σ g V
  st : ∀ j, |(V (j + 1)).1 - (V j).1| ≤ C * g j ^ 2

theorem Lim.dt {g : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} (h : Lim Nc L Cp C lam σ g V) (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) {N i : ℕ} (hN : i + 2 ≤ N) :
    Dt Nc L N i Cp C σ 0 g V :=
  ⟨hN, crL_tor0 h0 h1 N, fun j _ => h.I.pos j, fun j _ => h.I.ratio j, fun j _ => h.I.dm j, fun j _ => h.I.near j, fun j _ => h.st j, fun j _ => h.I.nu j,
    fun j hj => h.I.step N j (by omega)⟩

/-- The limit flow is unique. -/
theorem Lim.uniq {g g' : ℕ → ℝ} {V V' : ℕ → ℝ × ℝ × ℝ} (h : Lim Nc L Cp C lam σ g V) (h' : Lim Nc L Cp C lam σ g' V') (e : V 0 = V' 0) :
    g = g' ∧ V = V' := by
  have eg : ∀ j, g j = g' j := fun j => by
    induction j with
    | zero => rw [h.I.start.1, h'.I.start.1, e]
    | succ j ih => rw [h.I.recur, h'.I.recur, ih]
  have eV : ∀ j, ∀ l ≤ j, V l = V' l := fun j => by
    induction j with
    | zero => intro l hl; obtain rfl : l = 0 := by omega
              exact e
    | succ j ih =>
      intro l hl
      rcases Nat.lt_or_ge l (j + 1) with hl' | hl'
      · exact ih l (by omega)
      · obtain rfl : l = j + 1 := by omega
        rw [h.I.step (j + 2) j (by omega), h'.I.step (j + 2) j (by omega), ih j le_rfl, crL_K_congr j fun l hl => ih l (by omega)]
  exact ⟨funext eg, funext fun j => eV j j le_rfl⟩

/-- **Compactness**, at all scales. -/
theorem lim_cpt (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (l : crL_lm C gs lam) {N : ℕ → ℕ} {s m : ℕ → ℝ} {gb : ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℝ × ℝ × ℝ}
    {K : ∀ n j, st_Act L (N n) j} (h : crL_Sq Nc L q Cp CR C lam N s m gb V K) (hσ : (L : ℝ)⁻¹ < σ)
    (hs : Tendsto s atTop (𝓝 σ)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g₀ V₀, Lim Nc L Cp C lam σ g₀ V₀ ∧
      (∀ j, Tendsto (fun n => gb (φ n) j) atTop (𝓝 (g₀ j))) ∧ ∀ j, Tendsto (fun n => V (φ n) j) atTop (𝓝 (V₀ j)) := by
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
  refine ⟨φ, hφ, fun j => (W₀ j).1, fun j => (W₀ j).2, ⟨crL_lim0 X l (h.shift fun n => hφ.id_le n) hσ (hs.comp hφ.tendsto_atTop) hg hV, fun j => ?_⟩, hg, hV⟩
  have v1 := fun j => (continuous_fst.tendsto _).comp (hV j)
  refine le_of_tendsto_of_tendsto ((v1 (j + 1)).sub (v1 j)).abs (((hg j).pow 2).const_mul C) ((eventually_ge_atTop j).mono fun n hn => ?_)
  exact (h.good (φ n)).g_step j (by have := h.hN (φ n); have := hφ.id_le n; simp only [id] at this; omega)

/-- The normalised product. -/
noncomputable def Rp (Nc L N : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) (G : ℕ → ℝ) (W : ℕ → ℝ × ℝ × ℝ) (i : ℕ) : ℝ :=
  pW Nc L N q Cp σ m2 W i / (G i / G 0) ^ (1 / 3 : ℝ)

/-- **Convergence along a sequence.** -/
theorem Rp_seq (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (l : crL_lm C gs lam) (l' : 2 * lam ≤ gt) (St : StepC Nc L q Cp CR gt B) (H : Der Nc L q Cp CR C gt B)
    {N : ℕ → ℕ} {s m : ℕ → ℝ} {gb : ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℝ × ℝ × ℝ} {K : ∀ n j, st_Act L (N n) j} (h : crL_Sq Nc L q Cp CR C lam N s m gb V K)
    (hσ : (L : ℝ)⁻¹ < σ) (hσ1 : σ ≤ 1) (hs : Tendsto s atTop (𝓝 σ)) {g₀ : ℕ → ℝ} {V₀ : ℕ → ℝ × ℝ × ℝ} (hL : Lim Nc L Cp C lam σ g₀ V₀)
    (hg : ∀ j, Tendsto (fun n => gb n j) atTop (𝓝 (g₀ j))) (hV : ∀ j, Tendsto (fun n => V n j) atTop (𝓝 (V₀ j))) (i : ℕ) :
    Tendsto (fun n => Rp Nc L (N n) q Cp (s n) (m n) (gb n) (V n) i) atTop (𝓝 (Rp Nc L (i + 2) q Cp σ 0 g₀ V₀ i)) := by
  have hm := crL_m0 X.hL h
  have pi := hL.I.pos i; have p0 := hL.I.pos 0
  -- a tail on which everything holds
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((hg i).eventually_const_le (show g₀ i / 2 < g₀ i by linarith))
  set sh := fun n => n + (i + 2) + n0 with hsh
  have tsh : Tendsto sh atTop atTop := tendsto_atTop_mono (fun n => by show n ≤ n + (i + 2) + n0; omega) tendsto_id
  have hN : ∀ n, i + 2 ≤ N (sh n) := fun n => by have := h.hN (sh n); simp only [hsh] at this ⊢; omega
  have gl : ∀ n, gb n 0 ≤ 2 * lam := fun n => (crL_g0 l (by have := h.hN n; omega) (h.good n)).2
  have D := fun n => Dt.of_good (J := i) (h.good (sh n)) (h.t (sh n)) (hN n)
  have D' := fun n => (D n).res X ((gl _).trans l.l1) (hN n) le_rfl
  have P := pW_lim X St H D' (hL.dt hσ hσ1 le_rfl) (fun n => (gl _).trans l.l1) (fun n => (gl _).trans l') (hL.I.up.trans l.l1) (hL.I.up.trans l') (hs.comp tsh)
    (hm.comp tsh) (fun j _ => (hV j).comp tsh) (show 0 < g₀ i / 2 by linarith) (fun n => hn0 _ (by show n0 ≤ n + (i + 2) + n0; omega)) (by linarith)
  have R : Tendsto (fun n => (gb n i / gb n 0) ^ (1 / 3 : ℝ)) atTop (𝓝 ((g₀ i / g₀ 0) ^ (1 / 3 : ℝ))) :=
    ((hg i).div (hg 0) p0.ne').rpow_const (Or.inr (by norm_num))
  have T := P.div (R.comp tsh) (by positivity : (g₀ i / g₀ 0) ^ (1 / 3 : ℝ) ≠ 0)
  have T' : Tendsto (fun n => Rp Nc L (N (sh n)) q Cp (s (sh n)) (m (sh n)) (gb (sh n)) (V (sh n)) i) atTop (𝓝 (Rp Nc L (i + 2) q Cp σ 0 g₀ V₀ i)) := by
    refine T.congr fun n => ?_
    have e := pW_eq X H (D n) ((gl _).trans l.l1) ((gl _).trans l') (hN n) le_rfl
    unfold Rp; rw [e]; rfl
  have : Tendsto (fun n => Rp Nc L (N (n + (i + 2 + n0))) q Cp (s (n + (i + 2 + n0))) (m (n + (i + 2 + n0))) (gb (n + (i + 2 + n0))) (V (n + (i + 2 + n0))) i) atTop
      (𝓝 (Rp Nc L (i + 2) q Cp σ 0 g₀ V₀ i)) := by simpa only [hsh, add_assoc] using T'
  exact (tendsto_add_atTop_iff_nat (f := fun n => Rp Nc L (N n) q Cp (s n) (m n) (gb n) (V n) i) (i + 2 + n0)).1 this

/-- **Convergence at a fixed scale.** -/
theorem Rp_conv (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (l : crL_lm C gs lam) (l' : 2 * lam ≤ gt) (St : StepC Nc L q Cp CR gt B) (H : Der Nc L q Cp CR C gt B)
    (un : ∀ g V g' V', crL_Inf Nc L Cp C lam σ g V → crL_Inf Nc L Cp C lam σ g' V' → V 0 = V' 0) (hσ : (L : ℝ)⁻¹ < σ) (hσ1 : σ ≤ 1) (i : ℕ) :
    ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m2 : ℝ, 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K →
      |Rp Nc L N q Cp σ m2 gb V i - r| ≤ ε := by
  by_cases ex : ∃ g V, Lim Nc L Cp C lam σ g V
  · obtain ⟨g₀, V₀, hL⟩ := ex
    refine ⟨Rp Nc L (i + 2) q Cp σ 0 g₀ V₀ i, fun ε hε => ?_⟩
    by_contra hcon
    push Not at hcon
    choose N hN m m0 m1 gb V K hG hV using fun n : ℕ => hcon (n + 2)
    have Sq : crL_Sq Nc L q Cp CR C lam N (fun _ => σ) m gb V K := ⟨hN, fun n => ⟨hσ, hσ1, m0 n, m1 n⟩, hG⟩
    obtain ⟨φ, hφ, g, W, hi, tg, tV⟩ := lim_cpt X l Sq hσ tendsto_const_nhds
    obtain ⟨rfl, rfl⟩ := hi.uniq hL (un _ _ _ _ hi.I hL.I)
    have T := Rp_seq X l l' St H (Sq.shift fun n => hφ.id_le n) hσ hσ1 tendsto_const_nhds hi tg tV i
    obtain ⟨n, hn⟩ := ((T.sub_const (Rp Nc L (i + 2) q Cp σ 0 g W i)).abs.eventually (gt_mem_nhds (by simpa using hε))).exists
    exact absurd hn.le (not_le.2 (hV (φ n)))
  · refine ⟨0, fun ε hε => ?_⟩
    by_contra hcon
    push Not at hcon
    choose N hN m m0 m1 gb V K hG hV using fun n : ℕ => hcon (n + 2)
    have Sq : crL_Sq Nc L q Cp CR C lam N (fun _ => σ) m gb V K := ⟨hN, fun n => ⟨hσ, hσ1, m0 n, m1 n⟩, hG⟩
    obtain ⟨φ, hφ, g, W, hi, -⟩ := lim_cpt X l Sq hσ tendsto_const_nhds
    exact ex ⟨g, W, hi⟩
end
end RealTime.Soft.P
