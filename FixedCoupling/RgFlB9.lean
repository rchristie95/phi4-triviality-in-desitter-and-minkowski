import FixedCoupling.RgFlB6
import FixedCoupling.RgFlB7
import FixedCoupling.RgFlB8
import FixedCoupling.RgFlA6
/-!
# Package F2: the derivative of the step, its quadratic remainder and the differences, all local

`flB_F2` (form `fl_Pre2`). For a scale and a background `(V̄,K̄)` with `st_Bg`: the bounds of `flB_Loc`. "Size in `Y`" is `flB_Sz`: the coefficients
at the sites of `Y` and the activities of the polymers contained in `Y`. The output at the polymer `X` (scale `j+1`) sees only `Y = X^{(4)}`, the
output at the sites of the block `B₀` only `Y = B₀^{(4)}`. Nothing is assumed outside, except the domain.
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- `D K₊` and `D V₊`, the components of `fl_Par.dstep`. -/
noncomputable def flB_dK {L N j : ℕ} [NeZero L] (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) (v : st_Pot L N) (k : st_Act L N j) :
    st_Act L N (j + 1) := fun X φ => flB_D (fun V K => st_oK w Γ γ V K X φ) V K v k
noncomputable def flB_dV {L N j : ℕ} [NeZero L] (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) (v : st_Pot L N) (k : st_Act L N j) :
    st_Pot L N := fun x S => flB_D (fun V K => st_oV w Γ γ V K x S) V K v k
theorem flB_dstep (E : fl_Par) (j : ℕ) (γ : ℂ) (V : E.Pot) (K : E.Act j) (v : E.Pot) (k : E.Act j) :
    E.dstep j γ V K v k = (flB_dV (E.w j) (E.Γ j) γ V K v k, flB_dK (E.w j) (E.Γ j) γ V K v k) := rfl

/-- The local bounds. `Do` is the domain. -/
structure flB_Loc {L N j : ℕ} [NeZero L] (q : st_Prm) (g gp C : ℝ) (w Γ : st_Cov L N) (γ : ℂ) (Do : st_Pot L N → st_Act L N j → Prop)
    (Vb : st_Pot L N) (Kb : st_Act L N j) : Prop where
  /-- linearity of the derivative, for admissible `k`, at every point of the domain -/
  lin : ∀ V K, Do V K → ∀ (v v' : st_Pot L N) (k k' : st_Act L N j), flB_P q g k → flB_P q g k' → ∀ a : ℂ,
    (∀ X, Conn (st_G L N (j + 1)) X → flB_dK w Γ γ V K (v + a • v') (k + a • k') X = (flB_dK w Γ γ V K v k + a • flB_dK w Γ γ V K v' k') X) ∧
    flB_dV w Γ γ V K (v + a • v') (k + a • k') = flB_dV w Γ γ V K v k + a • flB_dV w Γ γ V K v' k'
  admK : ∀ V K, Do V K → ∀ v k, flB_P q g k → flB_P q gp (flB_dK w Γ γ V K v k)
  DK : ∀ V K, Do V K → ∀ (v : st_Pot L N) (k : st_Act L N j) (d n : ℝ), st_Adm k → 0 ≤ d → 0 ≤ n → ∀ X, Conn (st_G L N (j + 1)) X →
    flB_Sz q g (norm_nbU (st_nb 4) X) d n v k → flB_Bd q gp (1 / 16 * (L : ℝ) ^ (-1 / 2 : ℝ) * n + C * g ^ 2 * d) X (flB_dK w Γ γ V K v k X)
  DV : ∀ V K, Do V K → ∀ (v : st_Pot L N) (k : st_Act L N j) (d n : ℝ), st_Adm k → 0 ≤ d → 0 ≤ n → ∀ B₀ : st_Blk L N (j + 1),
    flB_Sz q g (st_nb 4 B₀) d n v k → ∀ x ∈ st_bl B₀, ∀ S, S ≠ one →
      st_w L j (mom_l q.l₀ L j) S * ‖flB_dV w Γ γ V K v k x S - st_EV Γ v x S‖ ≤ C * (g * d + n)
  QK : ∀ V K, Do V K → ∀ d n : ℝ, 0 ≤ d → 0 ≤ n → ∀ X, Conn (st_G L N (j + 1)) X → flB_Sz q g (norm_nbU (st_nb 4) X) d n (V - Vb) (K - Kb) →
    flB_Bd q gp (C * (g * d ^ 2 + g⁻¹ * (d * n) + g ^ (-9 / 4 : ℝ) * n ^ 2)) X
      ((st_oK w Γ γ V K - st_oK w Γ γ Vb Kb - flB_dK w Γ γ Vb Kb (V - Vb) (K - Kb)) X)
  QV : ∀ V K, Do V K → ∀ d n : ℝ, 0 ≤ d → 0 ≤ n → ∀ B₀ : st_Blk L N (j + 1), flB_Sz q g (st_nb 4 B₀) d n (V - Vb) (K - Kb) →
    ∀ x ∈ st_bl B₀, ∀ S, S ≠ one →
      st_w L j (mom_l q.l₀ L j) S * ‖(st_oV w Γ γ V K - st_oV w Γ γ Vb Kb - flB_dV w Γ γ Vb Kb (V - Vb) (K - Kb)) x S‖ ≤ C * (d ^ 2 + d * n + n ^ 2)
  FK : ∀ V K, Do V K → ∀ d n : ℝ, 0 ≤ d → 0 ≤ n → ∀ X, Conn (st_G L N (j + 1)) X → flB_Sz q g (norm_nbU (st_nb 4) X) d n (V - Vb) (K - Kb) →
    flB_Bd q gp (n + C * g ^ 2 * d) X ((st_oK w Γ γ V K - st_oK w Γ γ Vb Kb) X)
  FV : ∀ V K, Do V K → ∀ d n : ℝ, 0 ≤ d → 0 ≤ n → ∀ B₀ : st_Blk L N (j + 1), flB_Sz q g (st_nb 4 B₀) d n (V - Vb) (K - Kb) →
    ∀ x ∈ st_bl B₀, ∀ S, S ≠ one →
      st_w L j (mom_l q.l₀ L j) S * ‖(st_oV w Γ γ V K - st_oV w Γ γ Vb Kb - st_EV Γ (V - Vb)) x S‖ ≤ C * (g * d + d ^ 2 + n)

section one
variable {E : st_Env}
theorem flB_EV_tr (h1f : Spec1f) (h2a : Spec2a) (hE : E.Ok) (v : E.Pot) {Y : Set E.Site} {x} (hx : x ∈ Y) {S} (hS : S ≠ one) :
    st_EV E.Γ (flB_tV Y v 0) x S = st_EV E.Γ v x S := by

  obtain ⟨-, -, a, b⟩ := h1f E hE E.Γ (h2a E hE).1 (h2a E hE).2.2.1 v x
  obtain ⟨-, -, a', b'⟩ := h1f E hE E.Γ (h2a E hE).1 (h2a E hE).2.2.1 (flB_tV Y v 0) x
  have e := flB_tV_in v 0 hx
  by_cases h : S = two
  · subst h; rw [b, b', e]
  · rw [a S hS h, a' S hS h, e]

theorem flB_Bd_mono {q : st_Prm} {L N j : ℕ} [NeZero L] {g M M' : ℝ} (hρ : 0 < q.ρ) (hg : 0 < g) (h : M ≤ M') {X : Finset (st_Blk L N j)} {F : st_Fn L N}
    (H : flB_Bd q g M X F) : flB_Bd q g M' X F := fun φ => by
  have a : 0 ≤ st_A q 1 X * st_RG q X φ := (mul_pos (stH_A_pos hρ 1 X) (stH_RG_pos X φ)).le
  have b : 0 ≤ st_A q 1 X * st_RcG q g 1 X φ := (mul_pos (stH_A_pos hρ 1 X) (stH_RcG_pos g 1 X φ)).le
  have c : 0 ≤ g ^ (-(9 / 4) : ℝ) := by positivity
  exact ⟨(H φ).1.trans (ENNReal.ofReal_le_ofReal (by gcongr)), (H φ).2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

theorem flB_Sz_adm {L N j : ℕ} [NeZero L] {q : st_Prm} {g : ℝ} (hρ : 0 < q.ρ) (hg : 0 < g) {d n : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n) {v : st_Pot L N} {k : st_Act L N j}
    (hk : st_Adm k) {Y : Set (norm_Site 4 (L ^ N))} (h : flB_Sz q g Y d n v k) : flB_P q g (flB_tK Y k 0) :=
  ⟨flB_tK_adm hk stH_adm_zero, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (flB_tr_size hρ hg hd hn h).2⟩

variable {E : st_Env}
set_option maxHeartbeats 1000000 in
theorem flB_loc_of (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h8 : SpecT_locV) (h9 : SpecT_locK) (hE : E.Ok) {CL CB CD : ℝ} {Mc : ℕ → ℕ → ℝ} (hCD : 0 ≤ CD) (hCB : 0 ≤ CB)
    {γ : ℂ} {Vb : E.Pot} {Kb : E.Act} (hbg : st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ Vb Kb γ)
    (hS : ∀ (V : E.Pot) (K : E.Act), st_DB E.j E.g (E.B + 1) E.Cp V → st_Adm K → st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + (E.B + 1)) ^ 3 * E.g ^ 3) →
      st_Concl E.q E.g E.gp (E.B + 1) E.Cp CL E.r CB Mc E.w E.Γ γ Vb Kb V K ∧ fl_QuadV E.q E.g CB E.w E.Γ γ Vb Kb V K)
    (hDV : ∀ (γ : ℂ) (V : E.Pot) (K : E.Act), st_DB E.j E.g E.B E.Cp V → st_Adm K →
      st_nK E.q 1 E.g K ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) → ∀ (v : E.Pot) (k : E.Act) (n : ℝ), st_Adm k → 0 ≤ n →
      st_nK E.q 1 E.g k ≤ ENNReal.ofReal n →
      E.nv false (st_drop fun x S => flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k - st_EV E.Γ v x S) ≤ CD * (E.g * E.nv false v + n))
    {C : ℝ} (c1 : 2 * CD ≤ C) (c2 : |Mc 1 0| * (2 + E.B) ^ 3 ≤ C) (c3 : |Mc 2 0| * (2 + E.B) ^ 3 + 4 * |Mc 1 1| + 4 * |Mc 0 2| ≤ C) (c4 : 4 * CB ≤ C) :
    flB_Loc E.q E.g E.gp C E.w E.Γ γ (fun V K => st_DB E.j E.g E.B E.Cp V ∧ st_Adm K ∧ st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3)) Vb Kb := by
  have hρ := hE.ρ0
  have hg := hE.g0
  have hg1 := hE.g1
  have hB := hE.B1
  have hr := hE.r0
  have hgp : 0 < E.gp := by linarith [hE.gp0]
  have hCp : 0 ≤ E.Cp := by linarith [hE.Cp1]
  have l2 := (stD_l0 hE).2.1
  have eB : 1 + (E.B + 1) = 2 + E.B := by ring
  have hE' : ({ E with B := E.B + 1 } : st_Env).Ok := ⟨hE.hP, hE.hNc, hE.k0, hE.k1, hE.κ0, hE.sc, hE.l0, hE.Cp1, hE.c1, hE.ρ0, hE.ρ1, hE.e0, hE.e1, hE.r0,
    by show 1 ≤ E.B + 1; linarith, hE.g0, hE.g1, hE.gp0, hE.gp1⟩
  have up : ∀ {K : E.Act}, st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3) →
      st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + (E.B + 1)) ^ 3 * E.g ^ 3) := fun h => h.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have dat : ∀ {V : E.Pot} {K : E.Act}, st_DB E.j E.g E.B E.Cp V ∧ st_Adm K ∧ st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3) →
      E.Dat γ Vb Kb V K := fun h => ⟨hbg, h.1, h.2.1, h.2.2⟩
  have con : ∀ {V : E.Pot} {K : E.Act}, st_DB E.j E.g E.B E.Cp V ∧ st_Adm K ∧ st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3) →
      st_Concl E.q E.g E.gp (E.B + 1) E.Cp CL E.r CB Mc E.w E.Γ γ Vb Kb V K := fun h =>
    (hS _ _ (stD_DB_mono (by linarith) hg.le hCp h.1) h.2.1 (up h.2.2)).1
  have hsh : ∀ {Y : Set E.Site} (V : E.Pot) (K : E.Act), flB_tV Y (V - Vb) 0 = flB_tV Y V Vb - Vb ∧ flB_tK Y (K - Kb) 0 = flB_tK Y K Kb - Kb :=
    fun V K => ⟨(flB_tV_sub _ _).symm, (flB_tK_sub _ _).symm⟩
  have tr : ∀ {V : E.Pot} {K : E.Act} (Y : Set E.Site), st_DB E.j E.g E.B E.Cp V ∧ st_Adm K ∧ st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3) →
      ({ E with B := E.B + 1 } : st_Env).Dat γ Vb Kb (flB_tV Y V Vb) (flB_tK Y K Kb) := fun Y h => flB_tr_Dat hE (dat h) Y
  have nK : ∀ {k : E.Act} {n : ℝ}, 0 ≤ n → st_nK E.q 1 E.g k ≤ ENNReal.ofReal n → (st_nK E.q 1 E.g k).toReal ≤ n := fun hn h =>
    ENNReal.toReal_le_of_le_ofReal hn h
  have CD1 : CD ≤ C := by linarith
  have C0 : 0 ≤ C := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- linearity
    intro V K h v v' k k' hk hk' a
    have e1 : v + a • v' = a • v' + v := add_comm _ _
    have e2 : k + a • k' = a • k' + k := add_comm _ _
    rw [e1, e2]
    constructor
    · intro X hX; funext φ
      have := flB_lin (flB_An_K hρ (con h) hX φ) (v := v') (v' := v) hk' hk a (flB_P_comb hρ hk' hk a)
      show flB_D _ _ _ _ _ = flB_D _ _ _ _ _ + a * flB_D _ _ _ _ _
      rw [this]; ring
    · funext x S
      have := flB_lin (flB_An_V h1g h2a h2e hE γ V h.2.1 x S) (v := v') (v' := v) hk'.1 hk.1 a (stH_adm_add (stH_adm_smul a hk'.1) hk.1)
      show flB_D _ _ _ _ _ = flB_D _ _ _ _ _ + a * flB_D _ _ _ _ _
      rw [this]; ring
  · intro V K h v k hk
    obtain ⟨a, b⟩ := flB_DK hρ (con h) v hk
    exact ⟨a, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.2, ENNReal.ofReal_ne_top⟩) b⟩
  · -- `D K₊`
    intro V K h v k d n hk hd hn X hX hs
    obtain ⟨t1, t2⟩ := flB_tr_size hρ hg hd hn hs
    have hk' := flB_Sz_adm hρ hg hd hn hk hs
    obtain ⟨-, b⟩ := flB_DK hρ (con h) (flB_tV (norm_nbU (st_nb 4) X) v 0) hk'
    have e : flB_dK E.w E.Γ γ V K v k X = flB_dK E.w E.Γ γ V K (flB_tV (norm_nbU (st_nb 4) X) v 0) (flB_tK (norm_nbU (st_nb 4) X) k 0) X := funext fun φ =>
      flB_locK_D h9 hE γ hX (fun _ _ => rfl) (fun x hx => (flB_tV_in _ _ hx).symm) (fun _ _ _ => rfl) (fun Z _ hz => (flB_tK_in _ _ hz).symm) φ
    rw [e]
    refine flB_Bd_of hρ hgp (by positivity) (b.trans ?_) hX
    refine (add_le_add (mul_le_mul_right t2 _) (ENNReal.ofReal_le_ofReal (?_ : _ ≤ C * E.g ^ 2 * d))).trans_eq ?_
    · calc _ ≤ d * (|Mc 1 0| * (2 + E.B) ^ 3 * E.g ^ 2) := by
            rw [eB]
            have h0 := stD_nV_nonneg E.j (mom_l E.q.l₀ E.L E.j) (flB_tV (norm_nbU (st_nb 4) X) v 0)
            exact (mul_le_mul_of_nonneg_left (by gcongr; exact le_abs_self _) h0).trans (mul_le_mul_of_nonneg_right t1 (by positivity))
        _ ≤ d * (C * E.g ^ 2) := by gcongr
        _ = _ := by ring
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · -- `D V₊`
    intro V K h v k d n hk hd hn B₀ hs x hx S hS1
    obtain ⟨t1, t2⟩ := flB_tr_size hρ hg hd hn hs
    have b := hDV γ V K h.1 h.2.1 (h.2.2.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ E.r * (1 + E.B) ^ 3 * E.g ^ 3 := by positivity
      linarith))) (flB_tV (st_nb 4 B₀) v 0) (flB_tK (st_nb 4 B₀) k 0) (2 * n) (flB_tK_adm hk stH_adm_zero) (by positivity) t2
    have hxY : x ∈ st_nb 4 B₀ := stD_bl_nb B₀ (k := 4) (by norm_num) hx
    have e : flB_dV E.w E.Γ γ V K v k x S = flB_dV E.w E.Γ γ V K (flB_tV (st_nb 4 B₀) v 0) (flB_tK (st_nb 4 B₀) k 0) x S :=
      flB_locV_D h8 hE γ (fun _ _ => rfl) (fun x hx => (flB_tV_in _ _ hx).symm) (fun _ _ _ => rfl) (fun Z _ hz => (flB_tK_in _ _ hz).symm) hx S
    have c := (stD_coef E.j l2.le _ x S).trans b
    rw [show ∀ A : E.Pot, st_drop A x S = A x S from fun A => ite_eq_right hS1] at c
    rw [e, ← flB_EV_tr h1f h2a hE v hxY hS1]
    refine c.trans ?_
    calc _ ≤ CD * (E.g * d + 2 * n) := by gcongr; exact t1
      _ ≤ 2 * CD * (E.g * d + n) := by nlinarith [mul_nonneg hCD (mul_nonneg hg.le hd)]
      _ ≤ _ := by gcongr
  · -- second order, activities
    intro V K h d n hd hn X hX hs
    obtain ⟨t1, t2⟩ := flB_tr_size hρ hg hd hn hs
    have hk' := flB_Sz_adm hρ hg hd hn (stH_adm_sub h.2.1 hbg.adm) hs
    have D := tr (norm_nbU (st_nb 4) X) h
    obtain ⟨e1, e2⟩ := hsh (Y := norm_nbU (st_nb 4) X) V K
    have Q := flB_Kquad hρ hg hgp (B := E.B + 1) (by linarith) (w := E.w) (Γ := E.Γ) (γ := γ) (V := Vb) (K := Kb) (flB_tV (norm_nbU (st_nb 4) X) (V - Vb) 0) hk'
      (Cp := E.Cp) (CL := CL) (CR := E.r) (CB := CB) (Mc := Mc) (Vb := Vb) (Kb := Kb) fun t ht => by
        rw [e1, e2]
        have s := stH_Dat_seg hE' D ht.1 ht.2
        exact (hS _ _ s.V s.adm s.bd).1
    have e : (st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ Vb Kb - flB_dK E.w E.Γ γ Vb Kb (V - Vb) (K - Kb)) X =
        (fun X φ => st_oK E.w E.Γ γ (Vb + flB_tV (norm_nbU (st_nb 4) X) (V - Vb) 0) (Kb + flB_tK (norm_nbU (st_nb 4) X) (K - Kb) 0) X φ -
          st_oK E.w E.Γ γ Vb Kb X φ - flB_D (fun V K => st_oK E.w E.Γ γ V K X φ) Vb Kb (flB_tV (norm_nbU (st_nb 4) X) (V - Vb) 0)
            (flB_tK (norm_nbU (st_nb 4) X) (K - Kb) 0) : E.Actp) X := by
      funext φ
      have a1 : flB_dK E.w E.Γ γ Vb Kb (V - Vb) (K - Kb) X φ = _ :=
        flB_locK_D h9 hE γ hX (fun _ _ => rfl) (fun x hx => (flB_tV_in _ 0 hx).symm) (fun _ _ _ => rfl) (fun Z _ hz => (flB_tK_in _ 0 hz).symm) φ
      have a2 : st_oK E.w E.Γ γ V K X = st_oK E.w E.Γ γ (Vb + flB_tV (norm_nbU (st_nb 4) X) (V - Vb) 0) (Kb + flB_tK (norm_nbU (st_nb 4) X) (K - Kb) 0) X := by
        rw [e1, e2, add_sub_cancel, add_sub_cancel]
        exact h9 E hE γ _ _ _ _ X hX (fun x hx => (flB_tV_in _ _ hx).symm) fun Z _ hz => (flB_tK_in _ _ hz).symm
      show st_oK E.w E.Γ γ V K X φ - st_oK E.w E.Γ γ Vb Kb X φ - flB_dK E.w E.Γ γ Vb Kb (V - Vb) (K - Kb) X φ = _
      rw [a1, a2]
    rw [e]
    refine flB_Bd_of hρ hgp (by positivity) (Q.trans (ENNReal.ofReal_le_ofReal ?_)) hX
    have u1 := nK (by positivity) t2
    set d' := st_nV E.j (mom_l E.q.l₀ E.L E.j) (flB_tV (norm_nbU (st_nb 4) X) (V - Vb) 0)
    set n' := (st_nK E.q 1 E.g (flB_tK (norm_nbU (st_nb 4) X) (K - Kb) 0)).toReal
    have d0 : 0 ≤ d' := stD_nV_nonneg _ _ _
    have n0 : 0 ≤ n' := ENNReal.toReal_nonneg
    have i1 : 0 ≤ E.g * d ^ 2 := by positivity
    have i2 : 0 ≤ E.g⁻¹ * (d * n) := by positivity
    have i3 : 0 ≤ E.g ^ (-9 / 4 : ℝ) * n ^ 2 := by positivity
    have j1 : 0 ≤ |Mc 2 0| * (2 + E.B) ^ 3 := by positivity
    have j2 := abs_nonneg (Mc 1 1)
    have j3 := abs_nonneg (Mc 0 2)
    calc _ ≤ d ^ 2 * (|Mc 2 0| * (1 + (E.B + 1)) ^ 3 * E.g) + 2 * (d * (2 * n)) * (|Mc 1 1| * E.g⁻¹) + (2 * n) ^ 2 * (|Mc 0 2| * E.g ^ (-9 / 4 : ℝ)) := by
          unfold flB_M; gcongr <;> assumption
      _ = |Mc 2 0| * (2 + E.B) ^ 3 * (E.g * d ^ 2) + 4 * |Mc 1 1| * (E.g⁻¹ * (d * n)) + 4 * |Mc 0 2| * (E.g ^ (-9 / 4 : ℝ) * n ^ 2) := by rw [eB]; ring
      _ ≤ C * (E.g * d ^ 2) + C * (E.g⁻¹ * (d * n)) + C * (E.g ^ (-9 / 4 : ℝ) * n ^ 2) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) i1) (mul_le_mul_of_nonneg_right (by linarith) i2)) (mul_le_mul_of_nonneg_right (by linarith) i3)
      _ = _ := by ring
  · -- second order, potentials
    intro V K h d n hd hn B₀ hs x hx S hS1
    obtain ⟨t1, t2⟩ := flB_tr_size hρ hg hd hn hs
    have D := tr (st_nb 4 B₀) h
    obtain ⟨e1, e2⟩ := hsh (Y := st_nb 4 B₀) V K
    have u1 := nK (by positivity) t2
    have Q := (hS _ _ D.V D.adm D.bd).2
    have c := (stD_coef E.j l2.le _ x S).trans Q
    rw [show ∀ A : E.Pot, st_drop A x S = A x S from fun A => ite_eq_right hS1, ← e1, ← e2] at c
    have a1 : flB_dV E.w E.Γ γ Vb Kb (V - Vb) (K - Kb) x S = _ :=
      flB_locV_D h8 hE γ (fun _ _ => rfl) (fun x hx => (flB_tV_in _ 0 hx).symm) (fun _ _ _ => rfl) (fun Z _ hz => (flB_tK_in _ 0 hz).symm) hx S
    have a2 := congrFun (h8 E hE γ V (flB_tV (st_nb 4 B₀) V Vb) K (flB_tK (st_nb 4 B₀) K Kb) B₀ (fun x hx => (flB_tV_in _ _ hx).symm)
      (fun Z _ hz => (flB_tK_in _ _ hz).symm) x hx).2 S
    show st_w _ _ _ S * ‖st_oV E.w E.Γ γ V K x S - st_oV E.w E.Γ γ Vb Kb x S - flB_dV E.w E.Γ γ Vb Kb (V - Vb) (K - Kb) x S‖ ≤ _
    rw [a1, a2]
    refine c.trans ?_
    set d' := st_nV E.j (mom_l E.q.l₀ E.L E.j) (flB_tV (st_nb 4 B₀) (V - Vb) 0)
    set n' := (st_nK E.q 1 E.g (flB_tK (st_nb 4 B₀) (K - Kb) 0)).toReal
    have d0 : 0 ≤ d' := stD_nV_nonneg _ _ _
    have n0 : 0 ≤ n' := ENNReal.toReal_nonneg
    calc _ ≤ CB * (d ^ 2 + d * (2 * n) + (2 * n) ^ 2) := by gcongr <;> assumption
      _ ≤ 4 * CB * (d ^ 2 + d * n + n ^ 2) := by nlinarith [mul_nonneg hCB (sq_nonneg d), mul_nonneg hCB (mul_nonneg hd hn)]
      _ ≤ _ := by gcongr
  · -- differences, activities
    intro V K h d n hd hn X hX hs
    obtain ⟨t1, t2⟩ := flB_tr_size hρ hg hd hn hs
    have D := tr (norm_nbU (st_nb 4) X) h
    obtain ⟨e1, e2⟩ := hsh (Y := norm_nbU (st_nb 4) X) V K
    have Q := (hS _ _ D.V D.adm D.bd).1.dfK
    rw [← e1, ← e2] at Q
    have a2 := h9 E hE γ V (flB_tV (norm_nbU (st_nb 4) X) V Vb) K (flB_tK (norm_nbU (st_nb 4) X) K Kb) X hX (fun x hx => (flB_tV_in _ _ hx).symm)
      fun Z _ hz => (flB_tK_in _ _ hz).symm
    rw [Pi.sub_apply, a2, ← Pi.sub_apply]
    refine flB_Bd_of hρ hgp (by positivity) (Q.trans ((add_le_add (mul_le_mul_right t2 _) (ENNReal.ofReal_le_ofReal (?_ : _ ≤ C * E.g ^ 2 * d))).trans_eq ?_)) hX
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) t1 (stD_nV_nonneg _ _ _) (by positivity)
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · -- differences, potentials
    intro V K h d n hd hn B₀ hs x hx S hS1
    obtain ⟨t1, t2⟩ := flB_tr_size hρ hg hd hn hs
    have D := tr (st_nb 4 B₀) h
    obtain ⟨e1, e2⟩ := hsh (Y := st_nb 4 B₀) V K
    have u1 := nK (by positivity) t2
    have Q := (hS _ _ D.V D.adm D.bd).1.dfV
    have c := (stD_coef E.j l2.le _ x S).trans Q
    rw [show ∀ A : E.Pot, st_drop A x S = A x S from fun A => ite_eq_right hS1, ← e1, ← e2] at c
    have a2 := congrFun (h8 E hE γ V (flB_tV (st_nb 4 B₀) V Vb) K (flB_tK (st_nb 4 B₀) K Kb) B₀ (fun x hx => (flB_tV_in _ _ hx).symm)
      (fun Z _ hz => (flB_tK_in _ _ hz).symm) x hx).2 S
    show st_w _ _ _ S * ‖st_oV E.w E.Γ γ V K x S - st_oV E.w E.Γ γ Vb Kb x S - st_EV E.Γ (V - Vb) x S‖ ≤ _
    rw [← flB_EV_tr h1f h2a hE (V - Vb) (stD_bl_nb B₀ (k := 4) (by norm_num) hx) hS1, a2]
    refine c.trans ?_
    set d' := st_nV E.j (mom_l E.q.l₀ E.L E.j) (flB_tV (st_nb 4 B₀) (V - Vb) 0)
    set n' := (st_nK E.q 1 E.g (flB_tK (st_nb 4 B₀) (K - Kb) 0)).toReal
    have d0 : 0 ≤ d' := stD_nV_nonneg _ _ _
    have n0 : 0 ≤ n' := ENNReal.toReal_nonneg
    calc _ ≤ CB * (E.g * d + d ^ 2 + 2 * n) := by gcongr <;> assumption
      _ ≤ 4 * CB * (E.g * d + d ^ 2 + n) := by nlinarith [mul_nonneg hCB (sq_nonneg d), mul_nonneg hCB (mul_nonneg hg.le hd), mul_nonneg hCB hn]
      _ ≤ _ := by gcongr
end one

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- **Package F2.** -/
theorem flB_F2 : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ B : ℝ, 1 ≤ B → ∃ gs C : ℝ, 0 < gs ∧ 1 ≤ C ∧ ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
    ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
    st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
    flB_Loc q g gp C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ
      (fun V K => st_DB j g B Cp V ∧ st_Adm K ∧ st_nK q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3)) Vb Kb := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have h2f : Spec2f := st_2f st_1a st_1c st_1e (st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h (st_2c st_1a st_1b st_1d st_1j)
    (st_2i st_1a st_1b st_1e st_1j st_3j) st_3f st_3j) h2e
  have h2g : Spec2g := st_2g st_1a st_1b st_1c st_1d st_1e st_1f st_1j (st_2c st_1a st_1b st_1d st_1j) (st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h
    (st_2c st_1a st_1b st_1d st_1j) (st_2i st_1a st_1b st_1e st_1j st_3j) st_3f st_3j) h2e (st_2i st_1a st_1b st_1e st_1j st_3j) st_3j
  have h3g : Spec3g := st_3g st_1a st_1g st_1j st_2a h2e h2f (st_3d st_1j) (st_4f st_1j h2e h2f) st_4m
  have A := flB_DV_spec st_1f st_1g st_2a st_2b h2e h2g h3g
  obtain ⟨-, -, h8, h9, -⟩ := flA_specs
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A⟩ := A P Nc k₀
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A⟩ := A κ hκ'
  refine ⟨La, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρa, a2, A⟩ := A L hL l₀ Cp 1
  refine ⟨min ρa (1 / 2), lt_min a2 (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨ea, a3, A⟩ := A ρ (hρ'.trans (min_le_left _ _))
  have e0 : 0 < min ea 1 := lt_min a3 one_pos
  refine ⟨1, one_pos, fun CL CR Cc _ hCR _ Mc hS B hB => ?_⟩
  obtain ⟨CD, hCD, ga, a4, A⟩ := A (min ea 1) (min_le_left _ _) CR B
  obtain ⟨gb, CB, b4, hCB, hS⟩ := hS (B + 1) (by linarith)
  set C := max (max (2 * CD) (|Mc 1 0| * (2 + B) ^ 3)) (max (|Mc 2 0| * (2 + B) ^ 3 + 4 * |Mc 1 1| + 4 * |Mc 0 2|) (4 * CB)) with hC
  have m1 : 2 * CD ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨min (min ga gb) 1, C, lt_min (lt_min a4 b4) one_pos, by linarith, ?_⟩
  intro N j σ aD a T hsc g gp hg hgs hgp hgp' Vb Kb γ hbg
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, 1, min ea 1, CR, B, g, gp, σ, aD, a, T⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num), e0,
    min_le_right _ _, by show 0 < CR; linarith, hB, hg, hgs.trans (min_le_right _ _), hgp, hgp'⟩
  have A := A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  refine flB_loc_of (E := E) st_1f st_1g st_2a h2e h8 h9 hOk (CL := CL) (CB := CB) (CD := CD) (Mc := Mc) (by linarith) hCB.le hbg (fun V K h1 h2 h3 => ?_) A m1
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have := hS N j σ aD a T hsc g gp hg (hgs.trans ((min_le_left _ _).trans (min_le_right _ _))) hgp hgp' Vb Kb γ hbg V K h1 h2 h3
  exact ⟨this.1, this.2.2⟩
end Rg
