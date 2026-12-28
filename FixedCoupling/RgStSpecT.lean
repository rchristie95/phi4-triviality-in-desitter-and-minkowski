import FixedCoupling.RgStSpec0
/-!
# The top-level specifications (14, one per clause), and the PROVED assembly: they imply `st_PropStep`
Each specification is one field of `st_Concl`, with the constant at its level.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
namespace Rg
namespace st_Env
variable (E : st_Env)
/-- The hypotheses of prop:step on the background and the input, for real `V`. `E.r` is `C_RG`. -/
structure Dat (γ : ℂ) (Vb : E.Pot) (Kb : E.Act) (V : E.Pot) (K : E.Act) : Prop where
  bg : st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ Vb Kb γ
  V : st_DB E.j E.g E.B E.Cp V
  adm : st_Adm K
  bd : st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3)
/-- `M_{p,q}` as a function of one constant. -/
noncomputable def _root_.Rg.st_Mc (C : ℝ) (m n : ℕ) : ℝ := C * (C * (m + n + 1)) ^ (m + n)
end st_Env
open st_Env

/-- For all data of a step. -/
def st_all (Φ : (E : st_Env) → ℝ → ℂ → E.Pot → E.Act → E.Pot → E.Act → Prop) (E : st_Env) (C : ℝ) : Prop :=
  ∀ (γ : ℂ) (Vb : E.Pot) (Kb : E.Act) (V : E.Pot) (K : E.Act), E.Dat γ Vb Kb V K → Φ E C γ Vb Kb V K

def SpecT_adm : Prop := st_lvl3 (st_all fun E _ γ _ _ V K => st_Adm (st_oK E.w E.Γ γ V K))
def SpecT_exact : Prop := st_lvl3 (st_all fun E _ γ _ _ V K => (E.j = 0 → K = 0) → ∀ φ, st_E E.Γ (st_Z E.w V K) φ =
    Complex.exp (-∑ x, st_oU E.w E.Γ V K x) * st_Z (E.w + E.Γ) (st_oV E.w E.Γ γ V K) (st_oK E.w E.Γ γ V K) φ)
/-- The integrals of the step converge. -/
def SpecT_int : Prop := st_lvl3 (st_all fun E _ _ _ _ V K =>
    (∀ (Y : Finset E.Bk) (φ : E.Fld), Integrable (fun ζ => circ E.G
      (fun b => st_I E.w (st_Vh E.w V (st_K0 K)) b (φ + WithLp.ofLp ζ) - st_It E.w E.Γ V (st_K0 K) b φ)
      (fun Z => st_K2 E.w V (st_K0 K) Z (φ + WithLp.ofLp ζ)) Y) (st_P E.Γ)) ∧
    ((E.j = 0 → K = 0) → ∀ φ : E.Fld, Integrable (fun ζ => st_Z E.w V K (φ + WithLp.ofLp ζ)) (st_P E.Γ)))
/-- `C_RG` is any number `≥ 32 C`. -/
def SpecT_bdK : Prop := st_lvl2 (st_all fun E C γ _ _ V K => 32 * C ≤ E.r →
    st_nK E.q 1 E.gp (st_oK E.w E.Γ γ V K) ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.gp ^ 3))
def SpecT_bdV : Prop := st_lvl2 (st_all fun E C γ _ _ V K =>
    st_nV E.j (E.H false) (st_drop (st_oV E.w E.Γ γ V K - st_EV E.Γ V)) ≤ C * ((1 + E.B) ^ 2 * E.g ^ 2 + (st_nK E.q 1 E.g K).toReal))
def SpecT_bdD : Prop := st_lvl2 (st_all fun E C γ _ _ V K =>
    ∀ (m n : ℕ) (dV : Fin m → E.Pot) (dK : Fin n → E.Act), (∀ i, st_nV E.j (E.H false) (dV i) ≤ 1) →
    (∀ i, st_Adm (dK i)) → (∀ i, st_nK E.q 1 E.g (dK i) ≤ 1) →
    (∀ X, Conn E.Gp X → ∀ φ, AnalyticAt ℂ (st_line (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK) 0) ∧
    st_Adm (fun X φ => st_der (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK) ∧
    st_nK E.q 1 E.gp (fun X φ => st_der (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK) ≤ ENNReal.ofReal
      (if n = 0 then st_Mc (C * (1 + E.r)) m n * (1 + E.B) ^ 3 * E.g ^ (3 - m : ℝ) else st_Mc (C * (1 + E.r)) m n * E.g ^ (-m - 9 / 4 * (n - 1) : ℝ)))
def SpecT_contr : Prop := st_lvl3 (st_all fun E _ γ _ _ V K => ∀ dK : E.Act, st_Adm dK → st_nK E.q 1 E.g dK ≤ 1 →
    st_nK E.q 1 E.gp (fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V K (fun _ => 0) (fun _ => dK))
      ≤ ENNReal.ofReal (1 / 32 * (E.L : ℝ) ^ (-1 / 2 : ℝ)))
def SpecT_W : Prop := st_lvl2 (st_all fun E C _ _ _ V _ =>
    (∀ b : E.Bk, norm_T (st_Ph E.q E.N E.j (E.H false)) (st_WB E.w V b) 0 ≤ ENNReal.ofReal (C * (1 + E.B) ^ 2 * E.g ^ 2)) ∧
    ∀ b : E.Bk, norm_T (st_Ph E.q E.N E.j (E.H true)) (st_WB E.w V b) 0 ≤
      ENNReal.ofReal (C * (1 + E.B ^ 2 * E.g) * E.g ^ (1 / 2 : ℝ)))
/-- Locality needs no smallness and no norm. -/
def SpecT_locV : Prop := ∀ E : st_Env, E.Ok → ∀ (γ : ℂ) (V V' : E.Pot) (K K' : E.Act), ∀ B₀ : E.Bp, (∀ x ∈ st_nb 4 B₀, V x = V' x) →
    (∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ st_nb 4 B₀ → K Z = K' Z) →
    ∀ x ∈ st_bl B₀, st_oU E.w E.Γ V K x = st_oU E.w E.Γ V' K' x ∧ st_oV E.w E.Γ γ V K x = st_oV E.w E.Γ γ V' K' x
def SpecT_locK : Prop := ∀ E : st_Env, E.Ok → ∀ (γ : ℂ) (V V' : E.Pot) (K K' : E.Act),
    ∀ X, Conn E.Gp X → (∀ x ∈ norm_nbU (st_nb 4) X, V x = V' x) →
    (∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) X → K Z = K' Z) →
    st_oK E.w E.Γ γ V K X = st_oK E.w E.Γ γ V' K' X
/-- Symmetry: `K`, `K'` smooth and even, no norm. -/
def SpecT_sym : Prop := ∀ E : st_Env, E.Ok → ∀ (γ : ℂ) (T : sY_Sym 4), st_pres E.L E.N E.j T → st_pres E.L E.N (E.j + 1) T →
    ∀ (V V' : E.Pot) (K K' : E.Act), st_Adm K → st_Adm K' → st_SymV T V V' → st_SymK T K K' →
    (∀ x, st_oU E.w E.Γ V' K' (st_act T x) = st_oU E.w E.Γ V K x) ∧ st_SymV T (st_oV E.w E.Γ γ V K) (st_oV E.w E.Γ γ V' K') ∧
    st_SymK T (st_oK E.w E.Γ γ V K) (st_oK E.w E.Γ γ V' K')
def SpecT_bg : Prop := ∀ E : st_Env, E.Ok → ∀ (γ : ℂ) (Vb : E.Pot) (Kb : E.Act), st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ Vb Kb γ →
    st_BgU γ (st_U E.w E.Γ Vb (st_K0 Kb))
def SpecT_dfK : Prop := st_lvl3 (st_all fun E C γ Vb Kb V K => st_nK E.q 1 E.gp (st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ Vb Kb) ≤
    ENNReal.ofReal (1 / 2) * st_nK E.q 1 E.g (K - Kb) + ENNReal.ofReal (C * E.g ^ 2 * st_nV E.j (E.H false) (V - Vb)))
def SpecT_dfV : Prop := st_lvl3 (st_all fun E C γ Vb Kb V K =>
    st_nV E.j (E.H false) (st_drop (st_oV E.w E.Γ γ V K - st_oV E.w E.Γ γ Vb Kb - st_EV E.Γ (V - Vb))) ≤
    C * (E.g * st_nV E.j (E.H false) (V - Vb) + st_nV E.j (E.H false) (V - Vb) ^ 2 + (st_nK E.q 1 E.g (K - Kb)).toReal))

/-- The form of `V₊` on the background follows from that of `U`. -/
theorem st_bgV_of {L N j : ℕ} [NeZero L] {w Γ : st_Cov L N} {γ : ℂ} {V : st_Pot L N} {K : st_Act L N j}
    (h : st_BgU γ (st_U w Γ V (st_K0 K))) (x) : st_oV w Γ γ V K x = fun S => match S with
      | .four => st_U w Γ V (st_K0 K) 0 .four | .two => st_U w Γ V (st_K0 K) 0 .two
      | .dd p => if p.1.1 = p.1.2 then st_U w Γ V (st_K0 K) 0 (.dd ⟨(0, 0), le_rfl⟩) - γ else 0 | _ => 0 := by
  funext S
  simp only [st_oV, st_Vp, Pi.sub_apply, h.const x, st_cst, st_gN]
  cases S with
  | one => simp
  | two => simp
  | four => simp
  | d1 μ => simp [h.d1]
  | dd p => by_cases hp : p.1.1 = p.1.2
            · simp [hp, (h.diag p hp).2]
            · simp [hp, (h.off p hp).1]
  | gg p => by_cases hp : p.1.1 = p.1.2
            · simp [hp, (h.diag p hp).1]
            · simp [hp, (h.off p hp).2]

private lemma st_ofR {a b : ℝ} (h : a ≤ b) {x : ENNReal} (hx : x ≤ ENNReal.ofReal a) : x ≤ ENNReal.ofReal b :=
  hx.trans (ENNReal.ofReal_le_ofReal h)

set_option maxHeartbeats 1000000 in
/-- **The assembly.** The 14 specifications imply prop:step. -/
theorem st_assembly (h0 : SpecT_int) (h1 : SpecT_adm) (h2 : SpecT_exact) (h3 : SpecT_bdK) (h4 : SpecT_bdV) (h5 : SpecT_bdD) (h6 : SpecT_contr)
    (h7 : SpecT_W) (h8 : SpecT_locV) (h9 : SpecT_locK) (h10 : SpecT_sym) (h11 : SpecT_bg) (h12 : SpecT_dfK) (h13 : SpecT_dfV) :
    st_PropStep := by
  have A2 := st_lvl2_and h3 (st_lvl2_and h4 (st_lvl2_and h5 h7))
  have A3 := st_lvl3_and h1 (st_lvl3_and h2 (st_lvl3_and h6 (st_lvl3_and h12 (st_lvl3_and h13 h0))))
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A2⟩ := A2 P Nc k₀
  obtain ⟨κb, b1, A3⟩ := A3 P Nc k₀
  refine ⟨min κa κb, lt_min a1 b1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A2⟩ := A2 κ (hκ'.trans (min_le_left _ _))
  obtain ⟨Lb, A3⟩ := A3 κ (hκ'.trans (min_le_right _ _))
  refine ⟨max La Lb, fun L _ hL l₀ hl₀ Cp hCp => ?_⟩
  obtain ⟨ρa, a2, A2⟩ := A2 L ((le_max_left _ _).trans hL) l₀ Cp 1
  obtain ⟨ρb, b2, A3⟩ := A3 L ((le_max_right _ _).trans hL) l₀ Cp 1
  refine ⟨min (min ρa ρb) (1 / 2), lt_min (lt_min a2 b2) (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨ea, a3, A2⟩ := A2 ρ (hρ'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨eb, b3, A3⟩ := A3 ρ (hρ'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  set e := min (min ea eb) 1 with he
  have e0 : 0 < e := lt_min (lt_min a3 b3) one_pos
  obtain ⟨C, hC, A2⟩ := A2 e ((min_le_left _ _).trans (min_le_left _ _))
  have hC0 : 0 < C := by linarith
  refine ⟨C, 32 * C, hC0, by positivity, st_Mc (C * (1 + 32 * C)), fun B hB => ?_⟩
  obtain ⟨ga, a4, A2⟩ := A2 (32 * C) B
  obtain ⟨C', hC', gb, b4, A3⟩ := A3 e ((min_le_left _ _).trans (min_le_right _ _)) (32 * C) B
  refine ⟨min (min ga gb) 1, C', lt_min (lt_min a4 b4) one_pos, by linarith, ?_⟩
  intro N j σ aD a T hsc g gp hg hgs hgp hgp' Vb Kb γ hbg V K hV hK hKb
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, 1, e, 32 * C, B, g, gp, σ, aD, a, T⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num), e0,
    min_le_right _ _, by show (0:ℝ) < 32 * C; positivity, hB, hg, hgs.trans (min_le_right _ _), hgp, hgp'⟩
  have hD : E.Dat γ Vb Kb V K := ⟨hbg, hV, hK, hKb⟩
  have hg0 : (0 : ℝ) ≤ g := hg.le
  have hgp0 : (0 : ℝ) ≤ gp := by linarith
  obtain ⟨⟨C₁, c1, c1', F1⟩, _, _, m1, ⟨C₂, c2, c2', F2⟩, _, _, m2, ⟨C₃, c3, c3', F3⟩, C₄, c4, c4', F4⟩ :=
    A2 E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨⟨_, _, _, G1⟩, _, _, _, ⟨_, _, _, G2⟩, _, _, _, ⟨_, _, _, G3⟩, _, _, n3, ⟨D₄, d4, d4', G4⟩, _, _, n4, ⟨D₅, d5, d5', G5⟩, _, _, _, G6⟩ :=
    A3 E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have k2 : C₂ ≤ C := c2'.trans m1
  have k3 : C₃ ≤ C := c3'.trans (m2.trans m1)
  have k4 : C₄ ≤ C := c4'.trans (m2.trans m1)
  have k5 : D₄ ≤ C' := d4'.trans (by linarith)
  have k6 : D₅ ≤ C' := d5'.trans (by linarith)
  have hMc : ∀ m n, st_Mc (C₃ * (1 + 32 * C)) m n ≤ st_Mc (C * (1 + 32 * C)) m n := fun m n => by unfold st_Mc; gcongr
  have nn : ∀ (j) (h : ℝ) (V : st_Pot L N), 0 ≤ st_nV j h V := fun _ _ _ => norm_nonneg _
  exact {
    adm := G1 _ _ _ _ _ hD
    intK := (G6 _ _ _ _ _ hD).1
    intZ := (G6 _ _ _ _ _ hD).2
    exact := G2 _ _ _ _ _ hD
    bdK := F1 _ _ _ _ _ hD (by show 32 * C₁ ≤ 32 * C; linarith)
    bdV := (F2 _ _ _ _ _ hD).trans (mul_le_mul_of_nonneg_right k2 (by have := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g K); positivity))
    bdD := fun m n dV dK h1 h2 h3 => by
      obtain ⟨u, u', v⟩ := F3 _ _ _ _ _ hD m n dV dK h1 h2 h3
      refine ⟨u, u', st_ofR ?_ v⟩
      have := hMc m n
      have hB' : (0:ℝ) ≤ 1 + B := by linarith
      show (if n = 0 then st_Mc (C₃ * (1 + 32 * C)) m n * (1 + B) ^ 3 * g ^ (3 - m : ℝ) else st_Mc (C₃ * (1 + 32 * C)) m n * g ^ (-m - 9 / 4 * (n - 1) : ℝ)) ≤ _
      split_ifs <;> gcongr
    contr := G3 _ _ _ _ _ hD
    Wl := fun b => st_ofR (by gcongr) ((F4 _ _ _ _ _ hD).1 b)
    Wh := fun b => st_ofR (by gcongr) ((F4 _ _ _ _ _ hD).2 b)
    locV := fun V' K' _ _ _ => h8 E hOk γ V V' K K'
    locK := fun V' K' _ _ _ => h9 E hOk γ V V' K K'
    sym := fun T h h' V' K' hV' hK' ha => h10 E hOk γ T h h' V V' K K' hK ha hV' hK'
    bg := h11 E hOk γ Vb Kb hbg
    bgV := st_bgV_of (h11 E hOk γ Vb Kb hbg)
    dfK := (G4 _ _ _ _ _ hD).trans (by
      have := nn j (mom_l l₀ L j) (V - Vb)
      show _ + ENNReal.ofReal (D₄ * g ^ 2 * st_nV j (mom_l l₀ L j) (V - Vb)) ≤ _
      gcongr)
    dfV := (G5 _ _ _ _ _ hD).trans (mul_le_mul_of_nonneg_right k6 (by
      have a := nn E.j (E.H false) (V - Vb)
      have b := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g (K - Kb))
      have : 0 ≤ E.g := hg0
      positivity)) }
end Rg
