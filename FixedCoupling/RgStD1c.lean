import FixedCoupling.RgStD1b
/-!
# Package 4, part 3: geometry of blocks, good potentials as input of the core lemma, Spec4m, chaining 1 → 0
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section geo
variable {L N i : ℕ} [NeZero L]
theorem stD_card (hi : i ≤ N) (b : st_Blk L N i) : (st_bl b).card = (L ^ i) ^ 4 := by rw [st_bl_eq]; exact sob_blk_card hi _
theorem stD_near_nb {b : st_Blk L N i} {x : norm_Site 4 (L ^ N)} (hx : x ∈ st_bl b) {k : ℕ} (hk : 1 ≤ k) : stD_near x ⊆ st_nb k b := by
  rw [st_bl, sob_mem_bl] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  rintro y ⟨z, hz, rfl⟩
  have hR : 1 ≤ L ^ i := Nat.one_le_pow _ _ (NeZero.pos L)
  refine ⟨n + z, fun l => ?_, ?_⟩
  · have a := hn l; have c := abs_le.1 (hz l)
    simp only [sob_sh, Pi.add_apply]
    push_cast at *
    have h1 : (1:ℤ) ≤ (L:ℤ) ^ i := by exact_mod_cast hR
    have h2 : (1:ℤ) ≤ k := by exact_mod_cast hk
    constructor <;> nlinarith [a.1, a.2, c.1, c.2]
  · funext l; simp [sob_pi]
theorem stD_bl_nb (b : st_Blk L N i) {k : ℕ} (hk : 1 ≤ k) : (st_bl b : Set (norm_Site 4 (L ^ N))) ⊆ st_nb k b := fun x hx =>
  stD_near_nb hx hk (stD_near_self x)
theorem stD_nb_mono (b : st_Blk L N i) {k k' : ℕ} (h : k ≤ k') : st_nb k b ⊆ st_nb k' b := sob_nb_mono _ _ h
theorem stD_PhiA_mono {M : ℕ} [NeZero M] (h R : ℝ≥0) (P : ℕ) {Y Y' : Set (norm_Site 4 M)} (hY : Y ⊆ Y') (c : norm_Site 4 M → Fin 4 → ℝ)
    (φ : norm_Site 4 M → ℝ) : norm_PhiA h R P Y c φ ≤ norm_PhiA h R P Y' c φ :=
  norm_inf_anti _ (show norm_aff Y' c ≤ norm_aff Y c by rintro f ⟨α, β, H⟩; exact ⟨α, β, fun x hx => H x (hY hx)⟩) φ
theorem stD_PhiA_scale {M : ℕ} [NeZero M] {h l : ℝ≥0} (hh : h ≠ 0) (hl : l ≠ 0) (R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site 4 M))
    (c : norm_Site 4 M → Fin 4 → ℝ) (φ : norm_Site 4 M → ℝ) : norm_PhiA h R P Y c φ ≤ (l : ℝ) / h * norm_PhiA l R P Y c φ := by
  have h1 : norm_PhiA h R P Y c ≤ (l / h) • norm_PhiA l R P Y c := norm_inf_mono (norm_Phi_le hh hl (le_refl R) P) _
  simpa [NNReal.smul_def] using h1 φ
theorem stD_PhiY_scale {M : ℕ} [NeZero M] {h l : ℝ≥0} (hh : h ≠ 0) (hl : l ≠ 0) (R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site 4 M))
    (φ : norm_Site 4 M → ℝ) : norm_PhiY h R P Y φ ≤ (l : ℝ) / h * norm_PhiY l R P Y φ := by
  simpa [NNReal.smul_def] using norm_PhiY_le hh hl (le_refl R) P Y φ
end geo

/-! ### Coefficients -/
section coef
variable {L N : ℕ} [NeZero L]
theorem stD_w_nonneg (L i : ℕ) {h : ℝ} (hh : 0 ≤ h) (S) : 0 ≤ st_w L i h S := by unfold st_w; cases S <;> simp only [st_fac] <;> positivity
/-- One coefficient. -/
theorem stD_coef (i : ℕ) {h : ℝ} (hh : 0 ≤ h) (V : st_Pot L N) (x S) : st_w L i h S * ‖V x S‖ ≤ st_nV i h V := by
  have h1 := (norm_le_pi_norm (fun S => (st_w L i h S : ℂ) * V x S) S).trans (norm_le_pi_norm (fun x S => (st_w L i h S : ℂ) * V x S) x)
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg L i hh S)] at h1
theorem stD_nV_le {i : ℕ} {h : ℝ} (hh : 0 ≤ h) {V : st_Pot L N} {a : ℝ} (ha : 0 ≤ a) (H : ∀ x S, st_w L i h S * ‖V x S‖ ≤ a) : st_nV i h V ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ha).2 fun x => (pi_norm_le_iff_of_nonneg ha).2 fun S => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg L i hh S)]; exact H x S
theorem stD_nV_nonneg (i : ℕ) (h : ℝ) (V : st_Pot L N) : 0 ≤ st_nV i h V := norm_nonneg _
theorem stD_nV_add (i : ℕ) (h : ℝ) (V W : st_Pot L N) : st_nV i h (V + W) ≤ st_nV i h V + st_nV i h W := by
  unfold st_nV
  rw [show (fun x S => (st_w L i h S : ℂ) * (V + W) x S) = (fun x S => (st_w L i h S : ℂ) * V x S) + (fun x S => (st_w L i h S : ℂ) * W x S) by
    funext x S; simp [mul_add]]
  exact norm_add_le _ _
theorem stD_nV_smul (i : ℕ) (h : ℝ) (a : ℂ) (V : st_Pot L N) : st_nV i h (a • V) = ‖a‖ * st_nV i h V := by
  unfold st_nV
  rw [show (fun x S => (st_w L i h S : ℂ) * (a • V) x S) = a • (fun x S => (st_w L i h S : ℂ) * V x S) by
    funext x S; simp; ring]
  exact norm_smul _ _
theorem stD_nV_neg (i : ℕ) (h : ℝ) (V : st_Pot L N) : st_nV i h (-V) = st_nV i h V := by
  have := stD_nV_smul i h (-1) V; simpa using this
theorem stD_nV_sub (i : ℕ) (h : ℝ) (V W : st_Pot L N) : st_nV i h (V - W) ≤ st_nV i h V + st_nV i h W := by
  rw [sub_eq_add_neg]; exact (stD_nV_add i h V (-W)).trans (by rw [stD_nV_neg])

/-- The coefficients without the quartic one, at any field scale `h ≥ l`. -/
theorem stD_coef_h {i : ℕ} {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) (V : st_Pot L N) (x S) (hS : S ≠ four) :
    st_w L i h S * ‖V x S‖ ≤ (h / l) ^ 2 * st_nV i l V := by
  have h0 := stD_coef i hl.le V x S
  have h1 : 1 ≤ h / l := (one_le_div hl).2 hlh
  have hn := norm_nonneg (V x S)
  have hw := stD_w_nonneg L i hl.le S
  have key : st_w L i h S ≤ (h / l) ^ 2 * st_w L i l S := by
    have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    have e2 : h ^ 2 = (h / l) ^ 2 * l ^ 2 := by field_simp
    unfold st_w
    cases S with
    | four => exact absurd rfl hS
    | one => simp only [st_fac, sY_deg, sY_dif, pow_zero, mul_one, div_one]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
    | two => simp only [sY_deg]; rw [e2]; apply le_of_eq; ring
    | d1 μ => simp only [sY_deg]; rw [e2]; apply le_of_eq; ring
    | dd μ => simp only [sY_deg]; rw [e2]; apply le_of_eq; ring
    | gg μ => simp only [sY_deg]; rw [e2]; apply le_of_eq; ring
  calc _ ≤ (h / l) ^ 2 * st_w L i l S * ‖V x S‖ := mul_le_mul_of_nonneg_right key hn
    _ = (h / l) ^ 2 * (st_w L i l S * ‖V x S‖) := by ring
    _ ≤ _ := by gcongr

/-- Good potentials satisfy the conditions of the core lemma. -/
theorem stD_good_co {i : ℕ} {l h : ℝ≥0} (hl : l ≠ 0) (hlh : l ≤ h) {g B c m : ℝ} {P : ℕ} (hP : 2 ≤ P) {A : st_Pot L N}
    (hA : st_Good i l g B c A) (hm1 : m ≤ 1) (hm : ((h : ℝ) / l) ^ 2 * (c * ((1 + B) * g)) ≤ m)
    {s : Finset (norm_Site 4 (L ^ N))} {Y : Set (norm_Site 4 (L ^ N))} (hY : ∀ x ∈ s, stD_near x ⊆ Y) (hs : (s.card : ℝ) ≤ ((L ^ i : ℕ) : ℝ) ^ 4) :
    0 ≤ m ∧ stD_Co s h ((L ^ i : ℕ) : ℝ≥0) P Y (((L ^ i : ℕ) : ℝ) ^ 4) (g / 16) (16 * g) m (24 * m)
      (fun x => A x one) (fun x => 4 * A x four) (fun x => 2 * A x two) (stD_Gr A s) := by
  have hl' : (0:ℝ) < l := by positivity
  have hlh' : (l:ℝ) ≤ h := by exact_mod_cast hlh
  have hh' : (0:ℝ) < h := hl'.trans_le hlh'
  have hh : h ≠ 0 := by intro h0; rw [h0] at hh'; simp at hh'
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hR : (0:ℝ) < ((L ^ i : ℕ) : ℝ) := by push_cast; positivity
  have hR' : ((L ^ i : ℕ) : ℝ≥0) ≠ 0 := by have := NeZero.ne L; exact_mod_cast pow_ne_zero i this
  have k : ∀ x S, S ≠ four → st_w L i h S * ‖A x S‖ ≤ m := fun x S hS =>
    (stD_coef_h hl' hlh' A x S hS).trans ((mul_le_mul_of_nonneg_left hA.nrm (sq_nonneg _)).trans hm)
  have m0 : 0 ≤ m := (mul_nonneg (sq_nonneg _) ((stD_nV_nonneg i l A).trans hA.nrm)).trans hm
  have e4 : (L:ℝ) ^ (4 * i) = (((L ^ i : ℕ) : ℝ)) ^ 4 := by push_cast; rw [← pow_mul]; ring_nf
  have gr := stD_T_Gr (R := ((L ^ i : ℕ) : ℝ≥0)) hh hR' hP hY (A := A) (n := (((L ^ i : ℕ) : ℝ)) ^ 4) (m := m) (by positivity) hs m0 (fun x _ S h1 h2 h4 => by
    have := k x S h4
    have e : st_w L i h S = ((L ^ i : ℕ) : ℝ) ^ 4 * ((h:ℝ) ^ 2 / (((L ^ i : ℕ) : ℝ≥0) : ℝ) ^ sY_dif S) := by
      unfold st_w; rw [e4]
      cases S with
      | one => exact absurd rfl h1
      | two => exact absurd rfl h2
      | four => exact absurd rfl h4
      | d1 μ => simp only [st_fac, sY_deg]; push_cast; ring
      | dd μ => simp only [st_fac, sY_deg]; push_cast; ring
      | gg μ => simp only [st_fac, sY_deg]; push_cast; ring
    rw [e] at this; linarith)
  refine ⟨m0, fun x _ => hA.re x, fun x _ => hA.arg x, fun x _ => hA.up x, fun x _ => ?_, fun x _ => ?_, gr.1, gr.2⟩
  · have := k x one (by simp)
    simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, mul_one, div_one, e4] at this
    linarith
  · have := k x two (by simp)
    simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one, e4] at this
    rw [norm_mul]; norm_num
    push_cast at this
    linarith
end coef

/-! ### 4m -/
theorem stD_l0 {E : st_Env} (hE : E.Ok) : 1 ≤ (E.q.l₀ : ℝ) ∧ 0 < (E.H false : ℝ) ∧ (E.H false : ℝ) * (E.L : ℝ) ^ E.j = E.q.l₀ ∧
    0 < (E.Hp false : ℝ) ∧ (E.Hp false : ℝ) * (E.L : ℝ) ^ (E.j + 1) = E.q.l₀ := by
  have hL : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have h1 : 1 ≤ (E.q.l₀ : ℝ) := (one_le_pow₀ hL).trans hE.l0
  have h0 : (0:ℝ) < E.q.l₀ := by linarith
  have h2 : ∀ i, (mom_l E.q.l₀ E.L i : ℝ) = E.q.l₀ / (E.L:ℝ) ^ i := fun i => by simp [mom_l]
  simp only [st_Env.H, st_Env.Hp, Bool.false_eq_true, ite_false, h2]
  exact ⟨h1, by positivity, by field_simp, by positivity, by field_simp⟩

/-- Coefficients of a potential from its norm at `ℓ_i`: `|4 V₄| ≤ ‖V‖`, `|V_S| ≤ ‖V‖ L^{q i}/L^{2i}`. -/
theorem stD_coef_l {L N : ℕ} [NeZero L] {i : ℕ} {l l₀ : ℝ} (h1 : 1 ≤ l₀) (hl : l * (L : ℝ) ^ i = l₀) (hl0 : 0 < l) (V : st_Pot L N) (x) :
    ‖4 * V x four‖ ≤ st_nV i l V := by
  have h := stD_coef i hl0.le V x four
  have e : st_w L i l four = 4 * l₀ ^ 4 := by simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one]; rw [← hl]; ring
  rw [e] at h
  rw [norm_mul]; norm_num
  have : 1 ≤ l₀ ^ 4 := one_le_pow₀ h1
  have := norm_nonneg (V x four)
  nlinarith

theorem stD_good_ball {E : st_Env} (hE : E.Ok) {V V₀ : E.Pot} (h0 : st_DB E.j E.g E.B E.Cp V₀) {r : ℝ} (hr : r ≤ E.g / 100)
    (h : st_nV E.j (E.H false) (V - V₀) ≤ r) : (∀ x, E.g / 8 ≤ (4 * V x four).re) ∧ (∀ x, ‖4 * V x four‖ ≤ 6 / 5 * (4 * V x four).re) ∧
    (∀ x, ‖4 * V x four‖ ≤ 5 * E.g) ∧ st_nV E.j (E.H false) V ≤ (4 * E.q.l₀ ^ 4 * E.Cp + 1) * ((1 + E.B) * E.g) := by
  obtain ⟨l1, l2, l3, -, -⟩ := stD_l0 hE
  have hg := hE.g0
  have hB := hE.B1
  have hC := hE.Cp1
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have d : ∀ x, ‖4 * V x four - 4 * V₀ x four‖ ≤ E.g / 100 := fun x => by
    have := stD_coef_l l1 l3 l2 (V - V₀) x
    rw [← mul_sub]; exact this.trans (h.trans hr)
  have hre : ∀ x, ((4 * V₀ x four).re : ℂ) = 4 * V₀ x four := fun x => by
    apply Complex.ext <;> simp [h0.real x four]
  have a1 : ∀ x, |(4 * V x four).re - (4 * V₀ x four).re| ≤ E.g / 100 := fun x => by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (d x)
  have a2 : ∀ x, ‖4 * V x four‖ ≤ (4 * V₀ x four).re + E.g / 100 := fun x => by
    have h1 := norm_add_le (4 * V x four - 4 * V₀ x four) (4 * V₀ x four)
    rw [sub_add_cancel] at h1
    have h2 : ‖4 * V₀ x four‖ = (4 * V₀ x four).re := by
      rw [← hre x, Complex.norm_real, Real.norm_of_nonneg (by linarith [h0.g_lo x])]; simp
    linarith [d x]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · have := abs_le.1 (a1 x); linarith [h0.g_lo x, this.1]
  · have := abs_le.1 (a1 x); linarith [h0.g_lo x, this.1, a2 x]
  · linarith [h0.g_hi x, a2 x]
  · have hl4 : (1:ℝ) ≤ E.q.l₀ ^ 2 := one_le_pow₀ l1
    have hl5 : (E.q.l₀:ℝ) ^ 2 ≤ E.q.l₀ ^ 4 := pow_le_pow_right₀ l1 (by norm_num)
    have n0 : st_nV E.j (E.H false) V₀ ≤ 4 * E.q.l₀ ^ 4 * E.Cp * ((1 + E.B) * E.g) := by
      refine stD_nV_le l2.le (by positivity) fun x S => ?_
      have hb : 4 * E.q.l₀ ^ 4 * E.Cp * ((1 + E.B) * E.g) = (4 * E.q.l₀ ^ 4) * E.Cp * (1 + E.B) * E.g := by ring
      rw [hb]
      have LL : ∀ k : ℕ, (E.H false : ℝ) ^ k * ((E.L:ℝ) ^ E.j) ^ k = E.q.l₀ ^ k := fun k => by rw [← mul_pow, l3]
      have e4 : (E.L:ℝ) ^ (4 * E.j) = ((E.L:ℝ) ^ E.j) ^ 4 := by rw [← pow_mul]; ring_nf
      have e2 : (E.L:ℝ) ^ (2 * E.j) = ((E.L:ℝ) ^ E.j) ^ 2 := by rw [← pow_mul]; ring_nf
      have R0 : 0 < (E.L:ℝ) ^ E.j := by positivity
      set R := (E.L:ℝ) ^ E.j with hR
      have hq : E.q.l₀ ^ 2 * E.Cp * E.g ≤ 4 * E.q.l₀ ^ 4 * E.Cp * (1 + E.B) * E.g := by
        have : (E.q.l₀:ℝ) ^ 2 ≤ 4 * E.q.l₀ ^ 4 * (1 + E.B) := by nlinarith
        have h3 : 0 ≤ E.Cp * E.g := by positivity
        nlinarith
      have gr : ∀ S, S ≠ one → S ≠ two → S ≠ four → st_w E.L E.j (E.H false) S * ‖V₀ x S‖ ≤ 4 * E.q.l₀ ^ 4 * E.Cp * (1 + E.B) * E.g := fun S h1 h2 h4 => by
        have h3 := h0.grad x S h1 h2 h4
        have e : st_w E.L E.j (E.H false) S = R ^ 4 * (E.H false) ^ 2 / R ^ sY_dif S := by
          unfold st_w; rw [e4]
          cases S with
          | one => exact absurd rfl h1
          | two => exact absurd rfl h2
          | four => exact absurd rfl h4
          | d1 μ => simp only [st_fac, sY_deg, mul_one]; rfl
          | dd μ => simp only [st_fac, sY_deg, mul_one]; rfl
          | gg μ => simp only [st_fac, sY_deg, mul_one]; rfl
        rw [e]
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ((le_of_eq ?_).trans hq)
        rw [zpow_natCast, ← hR, e2, ← LL 2]; field_simp
      cases S with
      | one => rw [h0.u x]; simp; positivity
      | four =>
        have h2 : ‖V₀ x four‖ ≤ E.g := by
          have h2 : ‖4 * V₀ x four‖ = (4 * V₀ x four).re := by
            rw [← hre x, Complex.norm_real, Real.norm_of_nonneg (by linarith [h0.g_lo x])]; simp
          rw [norm_mul] at h2; norm_num at h2
          have := h0.g_hi x
          simp at this h2; linarith
        have e : st_w E.L E.j (E.H false) four = 4 * E.q.l₀ ^ 4 := by
          simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one]; rw [e4, ← LL 4]; ring
        rw [e]
        calc _ ≤ 4 * (E.q.l₀:ℝ) ^ 4 * E.g := by gcongr
          _ ≤ _ := by
            have : (1:ℝ) ≤ E.Cp * (1 + E.B) := by nlinarith
            have h3 : 0 ≤ 4 * (E.q.l₀:ℝ) ^ 4 * E.g := by positivity
            nlinarith
      | two =>
        have h2 := h0.ν x
        rw [norm_mul] at h2; norm_num at h2
        have e : st_w E.L E.j (E.H false) two = 2 * (E.q.l₀ ^ 2 * R ^ 2) := by
          simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one]; rw [e4, ← LL 2]; ring
        rw [e]
        have h3 : 2 * (E.q.l₀ ^ 2 * R ^ 2) * ‖V₀ x two‖ ≤ E.q.l₀ ^ 2 * R ^ 2 * (E.B * E.Cp * E.g / (E.L:ℝ) ^ (2 * E.j)) := by
          have : 0 ≤ (E.q.l₀:ℝ) ^ 2 * R ^ 2 := by positivity
          nlinarith
        refine h3.trans ?_
        rw [e2]
        have : (E.q.l₀:ℝ) ^ 2 * R ^ 2 * (E.B * E.Cp * E.g / R ^ 2) = E.q.l₀ ^ 2 * E.B * (E.Cp * E.g) := by field_simp
        rw [this]
        have h4 : (E.q.l₀:ℝ) ^ 2 * E.B ≤ 4 * E.q.l₀ ^ 4 * (1 + E.B) := by nlinarith
        have h3 : 0 ≤ E.Cp * E.g := by positivity
        nlinarith
      | d1 μ => exact gr _ (by simp) (by simp) (by simp)
      | dd μ => exact gr _ (by simp) (by simp) (by simp)
      | gg μ => exact gr _ (by simp) (by simp) (by simp)
    have h2 := stD_nV_add E.j (E.H false) (V - V₀) V₀
    rw [sub_add_cancel] at h2
    have : E.g ≤ (1 + E.B) * E.g := by nlinarith
    linarith

theorem st_4m : Spec4m := by
  have h : st_lvl1 fun E _ => E.e ≤ 1 / 100 := fun _ _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ => ⟨1, le_rfl, 1, one_pos, fun _ _ =>
    ⟨1 / 100, by norm_num, fun _ he _ _ => ⟨1, one_pos, fun E hE => by obtain ⟨-, -, -, -, -, -, a7, -⟩ := hE; rw [a7]; exact he⟩⟩⟩⟩⟩
  refine st_lvl1_mono (fun _ _ _ _ _ l₀ Cp _ _ => 4 * l₀ ^ 4 * |Cp| + 1) (fun _ _ _ _ _ l₀ Cp _ _ _ => by
    have : 0 ≤ 4 * (l₀:ℝ) ^ 4 * |Cp| := by positivity
    linarith) ?_ h
  rintro E hE C hC he V ⟨V₀, h0, h1⟩
  have hg := hE.g0
  obtain ⟨a, b, c, d⟩ := stD_good_ball hE h0 (by nlinarith) h1
  rw [abs_of_nonneg (by linarith [hE.Cp1])]
  exact ⟨fun x => by linarith [a x], b, fun x => by linarith [c x], d⟩

/-! ### From level 1 to level 0, with `g` small -/
/-- If a level 1 statement holds with constant `C₁`, and `K(C₁, …) g^{1/100} ≤ 1`, and this gives `Ψ` with a constant that depends on
`P, Nc, k₀, κ₀` only, then `Ψ` has level 0. `Ls` is a lower bound for `L`. -/
theorem stD_lvl10 {Φ Ψ : st_Env → ℝ → Prop} (f : ℕ → ℕ → ℝ → ℝ → ℝ) (hf : ∀ P Nc k₀ κ, 1 ≤ f P Nc k₀ κ) (Ls₀ : ℕ → ℕ → ℝ → ℝ → ℕ)
    (K : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : st_lvl1 Φ)
    (H : ∀ E : st_Env, E.Ok → Ls₀ E.q.P E.Nc E.q.k₀ E.q.κ ≤ E.L → ∀ C₁, 1 ≤ C₁ → Φ E C₁ → K C₁ E.q E.L E.Cp E.c E.e E.r E.B * E.g ^ (1 / 100 : ℝ) ≤ 1 →
      Ψ E (f E.q.P E.Nc E.q.k₀ E.q.κ)) : st_lvl0 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨f P Nc k₀ κ, hf _ _ _ _, max Ls (Ls₀ P Nc k₀ κ), fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  set k := max (K C ⟨P, l₀, k₀, κ, ρ⟩ L Cp c e r B) 1 with hk
  have k0 : 0 < k := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min gs (k⁻¹ ^ (100 : ℝ)), lt_min h4 (by positivity), fun E hE => ?_⟩
  have h5 := h E (st_Is_g (min_le_left _ _) hE)
  obtain ⟨ok, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  have a11 : E.g ^ (1 / 100 : ℝ) ≤ k⁻¹ := by
    refine (Real.rpow_le_rpow ok.g0.le (a10.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have h6 := H E ok (by rw [a2, a3, a4]; exact (le_max_right _ _).trans hL) C hC h5 (by
    rw [a2, a4, a5, a6, a7, a8, a9]
    have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg ok.g0.le _
    calc _ ≤ k * E.g ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) g0
      _ ≤ k * k⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ k0.ne')
  rw [a2, a3] at h6; exact h6
/-- The same without change of level. -/
theorem stD_lvl11 {Φ : st_Env → ℝ → Prop} (K : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : st_lvl1 Φ) :
    st_lvl1 fun E C => Φ E C ∧ K C E.q E.L E.Cp E.c E.e E.r E.B * E.g ^ (1 / 100 : ℝ) ≤ 1 := by
  refine st_lvl1_imp ?_ (st_lvl1_g (fun C q L Cp c e r B => (max (K C q L Cp c e r B) 1)⁻¹ ^ (100 : ℝ)) (fun _ _ _ _ _ _ _ _ => by positivity) h)
  rintro E ok C hC ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  set k := max (K C E.q E.L E.Cp E.c E.e E.r E.B) 1 with hk
  have k0 : 0 < k := lt_of_lt_of_le one_pos (le_max_right _ _)
  have a11 : E.g ^ (1 / 100 : ℝ) ≤ k⁻¹ := by
    refine (Real.rpow_le_rpow ok.g0.le h2 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg ok.g0.le _
  calc _ ≤ k * E.g ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) g0
    _ ≤ k * k⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ k0.ne'
/-- `a ≤ K`, `x ≥ y + 1/100` give `a g^x ≤ g^y`. -/
theorem stD_gpow {g : ℝ} (h0 : 0 < g) (h1 : g ≤ 1) {K a x y : ℝ} (hK : K * g ^ (1 / 100 : ℝ) ≤ 1) (ha : a ≤ K) (hxy : y + 1 / 100 ≤ x) :
    a * g ^ x ≤ g ^ y := by
  have g1 : 0 < g ^ (1 / 100 : ℝ) := by positivity
  have g2 : 0 < g ^ y := by positivity
  rcases le_or_gt a 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans g2.le
  calc a * g ^ x ≤ a * g ^ (y + 1 / 100) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1 hxy) h.le
    _ = a * g ^ (1 / 100 : ℝ) * g ^ y := by rw [Real.rpow_add h0]; ring
    _ ≤ 1 * g ^ y := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hK) g2.le
        exact mul_le_mul_of_nonneg_right ha g1.le
    _ = _ := one_mul _
end Rg
