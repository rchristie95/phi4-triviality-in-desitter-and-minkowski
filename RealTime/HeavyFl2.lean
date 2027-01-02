import RealTime.HeavyFl1
/-!
# The flow with a large lump, part 2: `core2`, `HFlow`

The order of the constants: `C_b, C_ω`; then `B₁, C₁, g_*` (the bound of the first coupling); then the size `B'` of the lump at the last scale; then `B, C`; then `θ`; then the bound `g₁` of the LAST coupling.
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Heavy
open Rg Rg.sY_Idx

/-- **The flow with a lump of any size.** At each scale either the constants `B₁, C₁` are good, which do not depend on `B'`, or the coupling is at most `θ`. -/
def HFlow (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ) : Prop :=
  ∀ Cb Cω : ℝ, 1 ≤ Cb → 1 ≤ Cω → ∃ B₁ C₁ gs : ℝ, 1 ≤ B₁ ∧ 0 < C₁ ∧ 0 < gs ∧ ∀ B' : ℝ, 1 ≤ B' → ∃ B C : ℝ, B₁ ≤ B ∧ C₁ ≤ C ∧ ∀ θ : ℝ, 0 < θ → ∃ g₁ : ℝ, 0 < g₁ ∧ ∀ (N J : ℕ) (σ aD a : ℝ),
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  E.Ok → ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → g J ≤ g₁ → fl_Bgd E CR Cb g Vb Kb γ → (∀ i ≤ J, 0 < E.p γ Vb Kb i) ∧
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) →
    ∀ i ≤ J, fl_AtScale E s C B (g i) (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i)) (E.p γ Vb Kb i) i t ω (Vb i) (Kb i)
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2 ∧
      (g i ≤ θ ∨ fl_AtScale E s C₁ B₁ (g i) (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i)) (E.p γ Vb Kb i) i t ω (Vb i) (Kb i)
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2)

set_option maxHeartbeats 2000000 in
theorem core2 {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc : ℝ} {Mc : ℕ → ℕ → ℝ} (hQ : flC_Q Nc L q Cp) (hL : 4 * 25 ^ 9 ≤ (L : ℝ) ^ 2) (hL' : (81 : ℝ) ≤ L)
    (hCR : 0 < CR) (EV : ∀ E : fl_Par, E.Nc = Nc → E.L = L → E.q = q → E.Cp = Cp → ∀ j, flC_S E j → flC_EVb E j) (ST : fl_StepOK Nc L q Cp CL CR Cc Mc) :
    HFlow Nc L q Cp CL CR Cc Mc := by
  intro Cb Cω hCb hCω
  obtain ⟨g2, C2, g2p, C2p, S2⟩ := ST 2 (by norm_num)
  have l0 : (1 : ℝ) ≤ q.l₀ := (one_le_pow₀ (by linarith)).trans hQ.l0
  have l1 : 1 ≤ (q.l₀ : ℝ) ^ 2 := one_le_pow₀ l0
  have Cp0 : 0 ≤ Cp := zero_le_one.trans hQ.Cp1
  set C := max 1 (max C2 (|Mc 1 0| * (1 + 2) ^ 3)) with hC
  have c1 : 1 ≤ C := le_max_left _ _
  have hB1 : (1 : ℝ) ≤ 1 + 4 * 1 := by norm_num
  obtain ⟨g3, C3, g3p, C3p, S3⟩ := ST (1 + 4 * 1) hB1
  obtain ⟨g4, C4, g4p, C4p, S4⟩ := ST (2 * (1 + 4 * 1) + 1) (by linarith)
  obtain ⟨c, g5, g5p, ec1, ec2, ec3, mk0, mr0, mq0, ml0, CH⟩ := choose2 (C10 := |Mc 1 0| * (1 + (2 * (1 + 4 * 1) + 1)) ^ 3) (C20 := |Mc 2 0| * (1 + (2 * (1 + 4 * 1) + 1)) ^ 3)
    (C11 := |Mc 1 1|) (C02 := |Mc 0 2|) ⟨1, 1, 1, 1, 1, 1, 1⟩ one_pos one_pos one_pos one_pos l1 hCω le_rfl c1 (by positivity) (by positivity) (by positivity) (by positivity) C4p hL hL'
  have mk0 : 1 ≤ c.Mk := mk0
  have mr0 : 1 ≤ c.Mr := mr0
  have mq0 : 1 ≤ c.Mq := mq0
  have ml0 : 1 ≤ c.Ml := ml0
  set Cf := CR * (1 + (1 + 4 * 1)) ^ 3 + c.Mq + c.Mr + 8 ^ 4 * c.Mk with hCf
  have t2 : 0 < CR * (1 + (1 + 4 * 1)) ^ 3 := by positivity
  have Cf0 : 0 < Cf := by positivity
  refine ⟨1 + 4 * 1, Cf, min (min g2 g3) (min g4 (min g5 (1 / (36 * Cb ^ 2)))), hB1, Cf0, by positivity, fun B' hB' => ?_⟩
  have hB2 : 1 ≤ 1 + 4 * B' := by linarith
  obtain ⟨g3', C3', g3p', C3p', S3'⟩ := ST (1 + 4 * B') hB2
  obtain ⟨g4', C4', g4p', C4p', S4'⟩ := ST (2 * (1 + 4 * B') + 1) (by linarith)
  obtain ⟨c', g5', g5p', ec1', ec2', ec3', mk, mr, mq, ml, CH'⟩ := choose2 (C10 := |Mc 1 0| * (1 + (2 * (1 + 4 * B') + 1)) ^ 3) (C20 := |Mc 2 0| * (1 + (2 * (1 + 4 * B') + 1)) ^ 3)
    (C11 := |Mc 1 1|) (C02 := |Mc 0 2|) c (by linarith) (by linarith) (by linarith) (by linarith) l1 hCω hB' c1 (by positivity) (by positivity) (by positivity) (by positivity) C4p' hL hL'
  set Cf' := CR * (1 + (1 + 4 * B')) ^ 3 + c'.Mq + c'.Mr + 8 ^ 4 * c'.Mk with hCf'
  have t2' : CR * (1 + (1 + 4 * 1)) ^ 3 ≤ CR * (1 + (1 + 4 * B')) ^ 3 := by gcongr
  refine ⟨1 + 4 * B', Cf', by linarith, by rw [hCf, hCf']; linarith, fun θ θ0 => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B' < 2 ^ n := pow_unbounded_of_one_lt B' (by norm_num)
  set θ' := min θ (min g3' (min g4' g5')) with hθ'
  have θ'0 : 0 < θ' := by positivity
  refine ⟨θ' / 2 ^ n, by positivity, fun N J σ aD a => ?_⟩
  intro E hOk g Vb Kb γ hg0 hgJ hb
  -- the couplings
  have gp : ∀ j ≤ J, 0 < g j := hb.g0
  have gle : ∀ j ≤ J, g j ≤ g 0 := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun hj => (hb.gr j hj).2.trans (ih (by omega))
  have late : ∀ m i, i + m = J → m ≤ n → g i ≤ θ' := fun m i hi hm => by
    have k : ∀ m i, i + m = J → g i ≤ 2 ^ m * g J := fun m => by
      induction m with
      | zero => intro i hi; obtain rfl : i = J := by omega
                simp
      | succ m ih =>
        intro i hi
        have h1 := ih (i + 1) (by omega)
        have h2 := (hb.gr i (by show i < J; omega)).1
        rw [pow_succ]; linarith
    have gJ := gp J le_rfl
    calc _ ≤ 2 ^ m * g J := k m i hi
      _ ≤ 2 ^ n * (θ' / 2 ^ n) := by gcongr; norm_num
      _ = θ' := by field_simp
  have gs : ∀ j ≤ J, g j ≤ g2 ∧ g j ≤ g3 ∧ g j ≤ g4 ∧ g j ≤ g5 ∧ g j * (36 * Cb ^ 2) ≤ 1 := fun j hj => by
    have h := (gle j hj).trans hg0
    refine ⟨h.trans ((min_le_left _ _).trans (min_le_left _ _)), h.trans ((min_le_left _ _).trans (min_le_right _ _)), h.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    have := h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀ (by positivity)] at this
  have gt : ∀ {x}, x ≤ θ' → x ≤ θ ∧ x ≤ g3' ∧ x ≤ g4' ∧ x ≤ g5' := fun h =>
    ⟨h.trans (min_le_left _ _), h.trans ((min_le_right _ _).trans (min_le_left _ _)), h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have cc := fun j hj => (CH (g j) (gp j hj) (gs j hj).2.2.2.1)
  have S : ∀ j ≤ J, flC_S E j := fun j hj => ⟨hQ, hOk.sc j hj⟩
  have h4 : ∀ j ≤ J, |(4 * Vb j 0 four).re - g j| ≤ g j / 2 := fun j hj => (hb.gV j hj).trans (flC_log hCb (gp j hj) (gs j hj).2.2.2.2)
  have hz : ∀ j ≤ J, ‖Vb j 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g j := hb.zV
  have hγ : ∀ j ≤ J, (γ j).im = 0 := fun j hj => by
    rw [(hb.bg j hj).gam]; exact st_real_gam (hb.bg j hj).dom.real (hb.real j hj) _ _
  have g1 : ∀ j ≤ J, g j ≤ 1 := fun j hj => by have := (cc j hj).1.g1; linarith
  have H2 : ∀ j < J, flC_St E j CL CR C2 Mc 2 (g j) (g (j + 1)) (γ j) (Vb j) (Kb j) := fun j hj =>
    flC_mkSt (by norm_num) hCR C2p S2 (S j hj.le) (gp j hj.le) (gs j hj.le).1 (g1 j hj.le) (hb.gr j hj).1 (hb.gr j hj).2 (hb.bg j hj.le)
  have hE : ∀ j ≤ J, flC_EVb E j := fun j hj => EV E rfl rfl rfl rfl j (S j hj)
  -- the linear flow
  have p0 : E.p γ Vb Kb 0 = 1 := by simp [fl_Par.p, fl_Par.lin, fl_Par.v0]
  have lam0 : 0 < c.lam := by rw [ec1]; linarith
  have LS : ∀ j (hj : j < J), flC_L E j (3 * C * c.lam) (2 * C * c.lam) (g j) (E.p γ Vb Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2 →
      |E.p γ Vb Kb (j + 1) - E.p γ Vb Kb j| ≤ 9 * C * c.lam * g j * E.p γ Vb Kb j ∧
      flC_L E (j + 1) (3 * C * c.lam) (2 * C * c.lam) (g (j + 1)) (E.p γ Vb Kb (j + 1)) (E.lin γ Vb Kb (j + 1)).1 (E.lin γ Vb Kb (j + 1)).2 := fun j hj h =>
    flC_Lstep (H2 j hj) (hE j hj.le) le_rfl (h4 j hj.le) (hz j hj.le) (hb.gr j hj).1 (hγ j hj.le) (hb.real j hj.le) ec1 c1 ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (cc j hj.le).1.sF h
  have LL : ∀ j ≤ J, flC_L E j (3 * C * c.lam) (2 * C * c.lam) (g j) (E.p γ Vb Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2 := fun j => by
    induction j with
    | zero => intro h; rw [p0]; exact flC_zeroL (by positivity) (gp 0 h)
    | succ j ih => exact fun hj => (LS j hj (ih (by omega))).2
  have PP : ∀ j ≤ J, 0 < E.p γ Vb Kb j := fun j hj => (LL j hj).p0
  have PH : ∀ j < J, E.p γ Vb Kb j / 2 ≤ E.p γ Vb Kb (j + 1) := fun j hj => by
    have h1 := (abs_le.1 (LS j hj (LL j hj.le)).1).1
    have h2 := (cc j hj.le).1.sF
    have h3 := PP j hj.le
    nlinarith
  refine ⟨PP, fun s t ω hLu hlast => ?_⟩
  have s0 := hLu.s0
  have L1 : (1 : ℝ) ≤ L := by linarith
  -- the size at all scales
  have XB : ∀ m i, i + m = J → ∀ x, E.p γ Vb Kb i * (L : ℝ) ^ (2 * i) * ω x ≤ (B' / 2 ^ m) * g i := fun m => by
    induction m with
    | zero => intro i hi x; obtain rfl : i = J := by omega
              simpa using hlast x
    | succ m ih =>
      intro i hi x
      have h1 := ih (i + 1) (by omega) x
      have h2 := PH i (by omega)
      have h3 := (hb.gr i (by show i < J; omega)).2
      have wx := hLu.ω0 x
      have e : (L : ℝ) ^ (2 * (i + 1)) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * i) := by ring
      rw [e] at h1
      have L4 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have h4 : 2 * (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i) * ω x) ≤ E.p γ Vb Kb (i + 1) * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * i)) * ω x := by
        have h5 : 2 * E.p γ Vb Kb i ≤ E.p γ Vb Kb (i + 1) * (L : ℝ) ^ 2 := by have := PP i (by omega); nlinarith
        have h6 : 0 ≤ (L : ℝ) ^ (2 * i) * ω x := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h5 h6]
      have h7 : B' / 2 ^ m * g (i + 1) ≤ B' / 2 ^ m * g i := by gcongr
      have h8 : B' / 2 ^ (m + 1) * g i = B' / 2 ^ m * g i / 2 := by rw [pow_succ]; field_simp
      rw [h8]; linarith
  have XB1 : ∀ i ≤ J, ∀ x, E.p γ Vb Kb i * (L : ℝ) ^ (2 * i) * ω x ≤ B' * g i := fun i hi x =>
    (XB (J - i) i (by omega) x).trans (mul_le_mul_of_nonneg_right (div_le_self (by linarith) (one_le_pow₀ (by norm_num))) (gp i hi).le)
  have XB2 : ∀ i, i + n ≤ J → ∀ x, E.p γ Vb Kb i * (L : ℝ) ^ (2 * i) * ω x ≤ 1 * g i := fun i hi x =>
    (XB (J - i) i (by omega) x).trans (mul_le_mul_of_nonneg_right (by
      rw [div_le_one (by positivity)]
      exact hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (gp i (by omega)).le)
  have hz0 : ∀ (d : flC_Cs) (B₀ : ℝ), d.lam = (q.l₀ : ℝ) ^ 2 → d.B' = B₀ → 1 ≤ B₀ → 0 ≤ d.Mr → 0 ≤ d.Mq → 0 ≤ d.Mk → 0 ≤ d.Ml → d.Mr * d.B' * g 0 ≤ 1 / 4 → (∀ x, ω x ≤ d.B' * g 0) →
      flC_X E 0 d s t ω CR (1 + 4 * d.B') (g 0) (E.p γ Vb Kb 0) (Vb 0) (Kb 0) (E.lin γ Vb Kb 0).1 (E.lin γ Vb Kb 0).2
      (E.flow γ (fl_V0 (Vb 0) t) 0).1 (E.flow γ (fl_V0 (Vb 0) t) 0).2 := fun d B₀ h1 h2 h3 r q k l sG hx => by
    have b0 := hb.bg 0 (Nat.zero_le _)
    rw [hb.K0] at b0
    rw [hb.K0, p0]
    exact flC_zero (S 0 (Nat.zero_le _)) (gp 0 (Nat.zero_le _)) hCR (by rw [h2]; linarith) b0 (h4 0 (Nat.zero_le _)) (hz 0 (Nat.zero_le _)) hLu h1 rfl (by rw [h2]; linarith) r q k l sG hx
  have ek : c'.lam = c.lam := ec1'.trans ec1.symm
  have out2 : ∀ i ≤ J, flC_X E i c' s t ω CR (1 + 4 * B') (g i) (E.p γ Vb Kb i) (Vb i) (Kb i) (E.lin γ Vb Kb i).1 (E.lin γ Vb Kb i).2
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2 →
      fl_AtScale E s Cf' (1 + 4 * B') (g i) (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i)) (E.p γ Vb Kb i) i t ω (Vb i) (Kb i)
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2 := fun i hi h =>
    h.at (S i hi) (LL i hi) (gp i hi) hLu ec1' ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 hi) s0.le).trans hLu.stop) (by linarith) (by linarith) (by linarith)
      (by rw [hCf']; linarith) (by rw [hCf']; linarith) (by rw [hCf']; linarith) (by rw [hCf']; linarith)
  have fin : ∀ i₀, J ≤ i₀ + n → i₀ ≤ J → flC_X E i₀ c' s t ω CR (1 + 4 * B') (g i₀) (E.p γ Vb Kb i₀) (Vb i₀) (Kb i₀) (E.lin γ Vb Kb i₀).1 (E.lin γ Vb Kb i₀).2
      (E.flow γ (fl_V0 (Vb 0) t) i₀).1 (E.flow γ (fl_V0 (Vb 0) t) i₀).2 → ∀ i, i₀ ≤ i → i ≤ J →
      fl_AtScale E s Cf' (1 + 4 * B') (g i) (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i)) (E.p γ Vb Kb i) i t ω (Vb i) (Kb i)
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2 := fun i₀ h0 h1 st i hi hi' => by
    have gl : ∀ j, i₀ ≤ j → j < J → g j ≤ g3' ∧ g j ≤ g4' ∧ g j ≤ g5' := fun j a b => (gt (late (J - j) j (by omega) (by omega))).2
    have P := phase (i₀ := i₀) (j₁ := J) (c := c') (CB := C4') (CB1 := C3') (C := C) le_rfl S hE hb h4
      (fun j a b => by
        rw [ec3']
        exact flC_mkSt (by linarith) hCR C4p' S4' (S j b.le) (gp j b.le) (gl j a b).2.1 (g1 j b.le) (hb.gr j b).1 (hb.gr j b).2 (hb.bg j b.le))
      (fun j a b => by
        rw [ec3']
        exact flC_mkSt (by linarith) hCR C3p' S3' (S j b.le) (gp j b.le) (gl j a b).1 (g1 j b.le) (hb.gr j b).1 (hb.gr j b).2 (hb.bg j b.le))
      (fun j a b => by
        rw [ec3']; have := CH' (g j) (gp j b.le) (gl j a b).2.2; rwa [ec3'] at this)
      ec1' (fun j hj => by rw [ek]; exact LL j hj) PH (by rw [ec2']; exact hLu) L1 (fun j hj x => by rw [ec3']; exact XB1 j hj x) (by rw [ec3']; exact st) i hi hi'
    rw [ec3'] at P
    exact out2 i hi' P
  rcases le_or_gt n J with hnJ | hnJ
  · -- the early scales
    have P := phase (i₀ := 0) (j₁ := J - n) (c := c) (CB := C4) (CB1 := C3) (C := C) (Nat.sub_le _ _) S hE hb h4
      (fun j a b => by
        rw [ec3]
        exact flC_mkSt (by linarith) hCR C4p S4 (S j (by omega)) (gp j (by omega)) (gs j (by omega)).2.2.1 (g1 j (by omega)) (hb.gr j (by show j < J; omega)).1 (hb.gr j (by show j < J; omega)).2 (hb.bg j (by show j ≤ J; omega)))
      (fun j a b => by
        rw [ec3]
        exact flC_mkSt (by linarith) hCR C3p S3 (S j (by omega)) (gp j (by omega)) (gs j (by omega)).2.1 (g1 j (by omega)) (hb.gr j (by show j < J; omega)).1 (hb.gr j (by show j < J; omega)).2 (hb.bg j (by show j ≤ J; omega)))
      (fun j a b => by
        rw [ec3]; have := cc j (by omega); rwa [ec3] at this)
      ec1 LL PH (by rw [ec2]; exact hLu) L1 (fun j hj x => by rw [ec3]; exact XB2 j (by omega) x)
      (hz0 c 1 ec1 ec3 le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (cc 0 (Nat.zero_le _)).2 fun x => by
        have := XB2 0 (by omega) x
        rw [p0] at this; rw [ec3]; simpa using this)
    rw [ec3] at P
    have up : ∀ i ≤ J - n, flC_X E i c' s t ω CR (1 + 4 * B') (g i) (E.p γ Vb Kb i) (Vb i) (Kb i) (E.lin γ Vb Kb i).1 (E.lin γ Vb Kb i).2
        (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2 := fun i hi =>
      X_mono (P i (Nat.zero_le _) hi) (gp i (by omega)) (PP i (by omega)) Cp0 hCR (by norm_num) (by linarith) hLu.ω0 mk mr mq ml
    intro i hi
    rcases le_total i (J - n) with h | h
    · refine ⟨out2 i hi (up i h), Or.inr ?_⟩
      exact (P i (Nat.zero_le _) h).at (S i hi) (LL i hi) (gp i hi) hLu ec1 ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 hi) s0.le).trans hLu.stop) (by linarith) (by linarith) (by linarith)
        (by rw [hCf]; linarith) (by rw [hCf]; linarith) (by rw [hCf]; linarith) (by rw [hCf]; linarith)
    · exact ⟨fin (J - n) (by omega) (by omega) (up _ le_rfl) i h hi, Or.inl (gt (late (J - i) i (by omega) (by omega))).1⟩
  · have g00 := (gt (late J 0 (by omega) hnJ.le))
    have st := hz0 c' B' ec1' ec3' hB' (by linarith) (by linarith) (by linarith) (by linarith) (by have := (CH' (g 0) (gp 0 (Nat.zero_le _)) g00.2.2.2).2; exact this) fun x => by
        have := XB1 0 (Nat.zero_le _) x
        rw [p0] at this; rw [ec3']; simpa using this
    rw [ec3'] at st
    exact fun i hi => ⟨fin 0 (by omega) (Nat.zero_le _) st i (Nat.zero_le _) hi, Or.inl (gt (late (J - i) i (by omega) (by omega))).1⟩

/-- **The flow with a lump of any size**, for the constants of the step. -/
theorem hflow : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => HFlow Nc L q Cp CL CR Cc Mc := by
  unfold fl_Pre2
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, h1, EV⟩ := flC_2i P Nc k₀
  obtain ⟨L0, hL0⟩ := exists_nat_ge (3906250 : ℝ)
  refine ⟨κs, h1, fun κ hκ hκ' => ?_⟩
  obtain ⟨Ls, EV⟩ := EV κ hκ'
  refine ⟨max Ls L0, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρs, h2, EV⟩ := EV L ((le_max_left _ _).trans hL) l₀ Cp
  refine ⟨min ρs (1 / 2), lt_min h2 (by norm_num), fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc _ c2 _ Mc ST => ?_⟩⟩
  have L1 : (3906250 : ℝ) ≤ L := hL0.trans (Nat.cast_le.2 ((le_max_right _ _).trans hL))
  have Q : flC_Q Nc L ⟨P, l₀, k₀, κ, ρ⟩ Cp := ⟨hP, hNc, hk, hk1, hκ, hl₀, hCp, hρ, hρ'.trans (min_le_right _ _)⟩
  have a1 : 4 * 25 ^ 9 ≤ (L : ℝ) ^ 2 := (by norm_num : (4 * 25 ^ 9 : ℝ) ≤ 3906250 ^ 2).trans (pow_le_pow_left₀ (by norm_num) L1 2)
  exact core2 Q a1 (by linarith) (by linarith) (EV ρ (hρ'.trans (min_le_left _ _))) ST
end RealTime.Heavy
