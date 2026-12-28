import FixedCoupling.RgFlC15
/-!
# Packages F3, F4, part 16: the induction over the scales, and `fl_FlowThm`
The order of the constants: `C_b, C_ω, B'`; then `B = 1 + 4B'`; the step at `2`, `B`, `2B + 1`; the constants `M_*` of the state; `g_*`.
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- One scale of a background. -/
theorem flC_mkSt {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc B gs CB : ℝ} {Mc : ℕ → ℕ → ℝ} (hB : 1 ≤ B) (hCR : 0 < CR) (hCB : 0 < CB)
    (ST : ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
      ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
        st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
      ∀ (V : st_Pot L N) (K : st_Act L N j), st_DB j g B Cp V → st_Adm K → st_nK q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
        st_Concl q g gp B Cp CL CR CB Mc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K ∧
        st_Comp q g gp B Cc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ V K ∧
        fl_QuadV q g CB (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K)
    {N J : ℕ} {σ aD a : ℝ} {j : ℕ} (S : flC_S ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩ j) {g gp : ℝ} (hg : 0 < g) (hgs : g ≤ gs) (g1 : g ≤ 1) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g)
    {γ : ℂ} {Vb : st_Pot L N} {Kb : st_Act L N j}
    (bg : st_Bg q g Cp (8 * CR) (fl_Par.w ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩ j) (fl_Par.Γ ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩ j) Vb Kb γ) :
    flC_St ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩ j CL CR CB Mc B g gp γ Vb Kb :=
  ⟨S, hB, hCR, hCB, hg, g1, by linarith, bg, fun V K hV hK hn => by
    obtain ⟨a, -, b⟩ := ST N j σ aD a _ S.sc g gp hg hgs h1 (by linarith) Vb Kb γ bg V K hV hK hn
    exact ⟨a, b⟩⟩

set_option maxHeartbeats 2000000 in
theorem flC_core {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc : ℝ} {Mc : ℕ → ℕ → ℝ} (hQ : flC_Q Nc L q Cp) (hL : 4 * 25 ^ 9 ≤ (L : ℝ) ^ 2) (hL' : (81 : ℝ) ≤ L)
    (hCR : 0 < CR) (EV : ∀ E : fl_Par, E.Nc = Nc → E.L = L → E.q = q → E.Cp = Cp → ∀ j, flC_S E j → flC_EVb E j) (ST : fl_StepOK Nc L q Cp CL CR Cc Mc)
    (Cb Cω B' : ℝ) (hCb : 1 ≤ Cb) (hCω : 1 ≤ Cω) (hB' : 1 ≤ B') : ∃ B C gs : ℝ, 1 ≤ B ∧ 0 < C ∧ 0 < gs ∧ ∀ (N J : ℕ) (σ aD a : ℝ),
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  E.Ok → ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E CR Cb g Vb Kb γ →
    (∀ i < J, |E.p γ Vb Kb (i + 1) - E.p γ Vb Kb i| ≤ C * g i * E.p γ Vb Kb i) ∧ (∀ i ≤ J, 0 < E.p γ Vb Kb i) ∧
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) →
    ∀ i ≤ J, fl_AtScale E s C B (g i) (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i)) (E.p γ Vb Kb i) i t ω (Vb i) (Kb i)
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2 := by
  have hB1 : 1 ≤ 1 + 4 * B' := by linarith
  obtain ⟨g2, C2, g2p, C2p, S2⟩ := ST 2 (by norm_num)
  obtain ⟨g3, C3, g3p, C3p, S3⟩ := ST (1 + 4 * B') hB1
  obtain ⟨g4, C4, g4p, C4p, S4⟩ := ST (2 * (1 + 4 * B') + 1) (by linarith)
  have l0 : (1 : ℝ) ≤ q.l₀ := (one_le_pow₀ (by linarith)).trans hQ.l0
  have l1 : 1 ≤ (q.l₀ : ℝ) ^ 2 := one_le_pow₀ l0
  set C := max 1 (max C2 (|Mc 1 0| * (1 + 2) ^ 3)) with hC
  have c1 : 1 ≤ C := le_max_left _ _
  obtain ⟨c, g5, g5p, ec1, ec2, ec3, mk0, mr0, ml0, CH⟩ := flC_choose (C10 := |Mc 1 0| * (1 + (2 * (1 + 4 * B') + 1)) ^ 3) (C20 := |Mc 2 0| * (1 + (2 * (1 + 4 * B') + 1)) ^ 3)
    (C11 := |Mc 1 1|) (C02 := |Mc 0 2|) l1 hCω hB' c1 (by positivity) (by positivity) (by positivity) (by positivity) C4p hL hL'
  have mq0 : 1 ≤ c.Mq := (CH g5 g5p le_rfl).1.mq1
  set Cf := 9 * C * c.lam + CR * (1 + (1 + 4 * B')) ^ 3 + c.Mq + c.Mr + 8 ^ 4 * c.Mk with hCf
  have lam0 : 0 < c.lam := by rw [ec1]; linarith
  have t1 : 0 < 9 * C * c.lam := by positivity
  have t2 : 0 < CR * (1 + (1 + 4 * B')) ^ 3 := by positivity
  have Cf0 : 0 < Cf := by positivity
  refine ⟨1 + 4 * B', Cf, min (min g2 g3) (min g4 (min g5 (1 / (36 * Cb ^ 2)))), hB1, Cf0, by positivity, fun N J σ aD a => ?_⟩
  intro E hOk g Vb Kb γ hg0 hb
  -- the couplings
  have gp : ∀ j ≤ J, 0 < g j := hb.g0
  have gle : ∀ j ≤ J, g j ≤ g 0 := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun hj => (hb.gr j hj).2.trans (ih (by omega))
  have gs : ∀ j ≤ J, g j ≤ g2 ∧ g j ≤ g3 ∧ g j ≤ g4 ∧ g j ≤ g5 ∧ g j * (36 * Cb ^ 2) ≤ 1 := fun j hj => by
    have h := (gle j hj).trans hg0
    refine ⟨h.trans ((min_le_left _ _).trans (min_le_left _ _)), h.trans ((min_le_left _ _).trans (min_le_right _ _)), h.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    have := h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀ (by positivity)] at this
  have cc := fun j hj => (CH (g j) (gp j hj) (gs j hj).2.2.2.1)
  have S : ∀ j ≤ J, flC_S E j := fun j hj => ⟨hQ, hOk.sc j hj⟩
  have h4 : ∀ j ≤ J, |(4 * Vb j 0 four).re - g j| ≤ g j / 2 := fun j hj => (hb.gV j hj).trans (flC_log hCb (gp j hj) (gs j hj).2.2.2.2)
  have hz : ∀ j ≤ J, ‖Vb j 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g j := hb.zV
  have hγ : ∀ j ≤ J, (γ j).im = 0 := fun j hj => by
    rw [(hb.bg j hj).gam]; exact st_real_gam (hb.bg j hj).dom.real (hb.real j hj) _ _
  have g1 : ∀ j ≤ J, g j ≤ 1 := fun j hj => by have := (cc j hj).1.g1; linarith
  have H2 : ∀ j < J, flC_St E j CL CR C2 Mc 2 (g j) (g (j + 1)) (γ j) (Vb j) (Kb j) := fun j hj =>
    flC_mkSt (by norm_num) hCR C2p S2 (S j hj.le) (gp j hj.le) (gs j hj.le).1 (g1 j hj.le) (hb.gr j hj).1 (hb.gr j hj).2 (hb.bg j hj.le)
  have H3 : ∀ j < J, flC_St E j CL CR C3 Mc (1 + 4 * B') (g j) (g (j + 1)) (γ j) (Vb j) (Kb j) := fun j hj =>
    flC_mkSt hB1 hCR C3p S3 (S j hj.le) (gp j hj.le) (gs j hj.le).2.1 (g1 j hj.le) (hb.gr j hj).1 (hb.gr j hj).2 (hb.bg j hj.le)
  have H4 : ∀ j < J, flC_St E j CL CR C4 Mc (2 * (1 + 4 * B') + 1) (g j) (g (j + 1)) (γ j) (Vb j) (Kb j) := fun j hj =>
    flC_mkSt (by linarith) hCR C4p S4 (S j hj.le) (gp j hj.le) (gs j hj.le).2.2.1 (g1 j hj.le) (hb.gr j hj).1 (hb.gr j hj).2 (hb.bg j hj.le)
  have hE : ∀ j ≤ J, flC_EVb E j := fun j hj => EV E rfl rfl rfl rfl j (S j hj)
  -- the linear flow
  have p0 : E.p γ Vb Kb 0 = 1 := by simp [fl_Par.p, fl_Par.lin, fl_Par.v0]
  have LS : ∀ j (hj : j < J), flC_L E j (3 * C * c.lam) (2 * C * c.lam) (g j) (E.p γ Vb Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2 →
      |E.p γ Vb Kb (j + 1) - E.p γ Vb Kb j| ≤ 9 * C * c.lam * g j * E.p γ Vb Kb j ∧
      flC_L E (j + 1) (3 * C * c.lam) (2 * C * c.lam) (g (j + 1)) (E.p γ Vb Kb (j + 1)) (E.lin γ Vb Kb (j + 1)).1 (E.lin γ Vb Kb (j + 1)).2 := fun j hj h =>
    flC_Lstep (H2 j hj) (hE j hj.le) le_rfl (h4 j hj.le) (hz j hj.le) (hb.gr j hj).1 (hγ j hj.le) (hb.real j hj.le) ec1 c1 ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (cc j hj.le).1.sF h
  have LL : ∀ j ≤ J, flC_L E j (3 * C * c.lam) (2 * C * c.lam) (g j) (E.p γ Vb Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2 := fun j => by
    induction j with
    | zero => intro h; rw [p0]; exact flC_zeroL (by positivity) (gp 0 h)
    | succ j ih => exact fun hj => (LS j hj (ih (by omega))).2
  have PS : ∀ j < J, |E.p γ Vb Kb (j + 1) - E.p γ Vb Kb j| ≤ 9 * C * c.lam * g j * E.p γ Vb Kb j := fun j hj => (LS j hj (LL j hj.le)).1
  have PP : ∀ j ≤ J, 0 < E.p γ Vb Kb j := fun j hj => (LL j hj).p0
  have PH : ∀ j < J, E.p γ Vb Kb j / 2 ≤ E.p γ Vb Kb (j + 1) := fun j hj => by
    have h1 := (abs_le.1 (PS j hj)).1
    have h2 := (cc j hj.le).1.sF
    have h3 := PP j hj.le
    nlinarith
  refine ⟨fun i hi => (PS i hi).trans ?_, PP, fun s t ω hLu hlast => ?_⟩
  · have := PP i hi.le; have := gp i hi.le
    have h9 : 9 * C * c.lam ≤ Cf := by rw [hCf]; linarith only [t2, mq0, mr0, mk0]
    gcongr
  have s0 := hLu.s0
  -- the size at all scales
  have XB : ∀ n i, i + n = J → ∀ x, E.p γ Vb Kb i * (L : ℝ) ^ (2 * i) * ω x ≤ B' * g i := fun n => by
    induction n with
    | zero => intro i hi x; obtain rfl : i = J := by omega
              exact hlast x
    | succ n ih =>
      intro i hi x
      have h1 := ih (i + 1) (by omega) x
      have h2 := PH i (by omega)
      have h3 := (hb.gr i (by show i < J; omega)).2
      have wx := hLu.ω0 x
      have e : (L : ℝ) ^ (2 * (i + 1)) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * i) := by ring
      rw [e] at h1
      have h4 : E.p γ Vb Kb i * (L : ℝ) ^ (2 * i) * ω x ≤ E.p γ Vb Kb (i + 1) * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * i)) * ω x := by
        have h5 : E.p γ Vb Kb i ≤ E.p γ Vb Kb (i + 1) * (L : ℝ) ^ 2 := by have := PP i (by omega); nlinarith
        have h6 : 0 ≤ (L : ℝ) ^ (2 * i) * ω x := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h5 h6]
      exact h4.trans (h1.trans (by gcongr))
  have εB : ∀ i ≤ J, s * (L : ℝ) ^ i ≤ 1 := fun i hi =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hi) s0.le).trans hLu.stop
  have hLu' : fl_Lump E s c.Cω t ω := by rw [ec2]; exact hLu
  -- the flow with the lump
  have XX : ∀ j ≤ J, flC_X E j c s t ω CR (1 + 4 * B') (g j) (E.p γ Vb Kb j) (Vb j) (Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2
      (E.flow γ (fl_V0 (Vb 0) t) j).1 (E.flow γ (fl_V0 (Vb 0) t) j).2 := fun j => by
    induction j with
    | zero =>
      intro h
      have b0 := hb.bg 0 h
      have x0 := XB J 0 (by omega)
      rw [hb.K0] at b0
      rw [hb.K0, p0]
      refine flC_zero (S 0 h) (gp 0 h) hCR hB1 b0 (h4 0 h) (hz 0 h) hLu ec1 (by rw [ec3]) (by rw [ec3]; linarith) mr0.le (by linarith) mk0.le ml0.le (cc 0 h).2 fun x => ?_
      have := x0 x
      rw [p0] at this; rw [ec3]; simpa using this
    | succ j ih =>
      intro hj
      have hj' : j < J := hj
      have T : flC_Ctx E j c s t ω CL CR C4 C3 Mc (1 + 4 * B') C (g j) (g (j + 1)) (E.p γ Vb Kb j) (γ j) (Vb j) (Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2
          (E.flow γ (fl_V0 (Vb 0) t) j).1 (E.flow γ (fl_V0 (Vb 0) t) j).2 :=
        ⟨H4 j hj', H3 j hj', (cc j hj'.le).1, hE j hj'.le, h4 j hj'.le, hz j hj'.le, ec1, LL j hj'.le, ih hj'.le, hLu', εB (j + 1) hj, fun x => by
          rw [ec3]; exact XB (J - j) j (by omega) x, (hb.gr j hj').1⟩
      have b1 := hb.bg (j + 1) hj
      have e1 := h4 (j + 1) hj
      have e2 := hz (j + 1) hj
      have vs : Vb (j + 1) = E.oV j (γ j) (Vb j) (Kb j) := hb.Vs j hj'
      have ks : Kb (j + 1) = E.oK j (γ j) (Vb j) (Kb j) := hb.Ks j hj'
      rw [vs, ks] at b1
      rw [vs] at e1 e2
      rw [vs, ks]
      exact T.next (hγ j hj'.le) (by rw [ec3]) (hb.gr j hj').2 (cc j hj'.le).2 (PH j hj') (S (j + 1) hj) b1 e1 e2 (LL (j + 1) hj) fun x => by
        rw [ec3]; exact XB (J - (j + 1)) (j + 1) (by omega) x
  intro i hi
  refine (XX i hi).at (S i hi) (LL i hi) (gp i hi) hLu ec1 (εB i hi) mk0 mq0 mr0 ?_ ?_ ?_ ?_ <;> rw [hCf] <;>
    linarith only [t1, t2, mq0, mr0, mk0]

end Rg
