import FixedCoupling.RgFlC7
/-!
# Packages F3, F4, part 8: the nonlinear step against the background, on a set of blocks
`V' = V - Vb`, `K' = K - Kb` are bounded only on `flC_N U`. The inputs are truncated: `Vb + 1_W V'`, `Kb + 1_W K'` are again admissible inputs.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {E : fl_Par} {j : ℕ} {CL CR CB B g gp : ℝ} {Mc : ℕ → ℕ → ℝ} {γ : ℂ} {Vb : E.Pot} {Kb : E.Act j}

theorem flC_selfN (h : flC_S E j) {U : Finset (E.Blk (j + 1))} {x : E.Site} (hx : st_bk (j + 1) x ∈ U) : st_bk j x ∈ flC_N U :=
  flC_mem_N.2 ⟨_, hx, by rw [st_up_bk h.hj]; exact bnd_mem_box.2 ⟨0, by simp, by simp⟩⟩

/-- An input of the step near the background; `W = flC_N U`. -/
structure flC_In (E : fl_Par) (j : ℕ) (CR B g : ℝ) (Vb : E.Pot) (Kb : E.Act j) (V : E.Pot) (K : E.Act j) : Prop where
  dV : st_DB j g B E.Cp V
  aK : st_Adm K
  s : st_nK E.q 1 g Kb + st_nK E.q 1 g (K - Kb) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3)

theorem flC_DBt {V : E.Pot} (h : st_DB j g B E.Cp V) (h' : st_DB j g B E.Cp Vb) (W : Finset (E.Blk j)) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    st_DB j g B E.Cp (Vb + (t : ℂ) • flC_tV W (V - Vb)) := by
  let E' : st_Env := ⟨E.Nc, E.L, E.N, j, E.ne, E.q, E.Cp, 1, 1, 1, B, g, g, E.σ, E.aD, E.a, 1⟩
  have h1 : st_DB j g B E.Cp (Vb + flC_tV W (V - Vb)) := by
    have e : ∀ x, (Vb + flC_tV W (V - Vb)) x = V x ∨ (Vb + flC_tV W (V - Vb)) x = Vb x := fun x => by
      by_cases hx : st_bk j x ∈ W
      · left; rw [Pi.add_apply, flC_tV_in _ hx]; simp
      · right; rw [Pi.add_apply, flC_tV_out _ hx]; simp
    constructor
    · intro x S; rcases e x with e | e <;> rw [e]
      exacts [h.real x S, h'.real x S]
    · intro x; rcases e x with e | e <;> rw [e]
      exacts [h.u x, h'.u x]
    · intro x; rcases e x with e | e <;> rw [e]
      exacts [h.g_lo x, h'.g_lo x]
    · intro x; rcases e x with e | e <;> rw [e]
      exacts [h.g_hi x, h'.g_hi x]
    · intro x; rcases e x with e | e <;> rw [e]
      exacts [h.ν x, h'.ν x]
    · intro x S; rcases e x with e | e <;> rw [e]
      exacts [h.grad x S, h'.grad x S]
  have := stH_DB_conv (E := E') h' h1 t0 t1
  rwa [add_sub_cancel_left] at this

theorem flC_EVx (h : flC_S E j) {V V' : E.Pot} {x} (e : V x = V' x) {S} (hS : S ≠ one) : st_EV (E.Γ j) V x S = st_EV (E.Γ j) V' x S := by
  by_cases h2 : S = two
  · rw [h2, (flC_EVeq h _ x).2, (flC_EVeq h _ x).2, e]
  · rw [(flC_EVeq h _ x).1 S hS h2, (flC_EVeq h _ x).1 S hS h2, e]

namespace flC_St
variable (H : flC_St E j CL CR CB Mc B g gp γ Vb Kb) {V v : E.Pot} {K k : E.Act j}
include H

theorem tr (I : flC_In E j CR B g Vb Kb V K) (W : Finset (E.Blk j)) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    st_DB j g B E.Cp (Vb + (t : ℂ) • flC_tV W (V - Vb)) ∧ st_Adm (Kb + (t : ℂ) • flC_tK W (K - Kb)) ∧
      st_nK E.q 1 g (Kb + (t : ℂ) • flC_tK W (K - Kb)) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) := by
  have ak : st_Adm (flC_tK W (K - Kb)) := flC_tK_adm (stH_adm_sub I.aK H.bg.adm)
  refine ⟨flC_DBt I.dV H.domb W t0 t1, stH_adm_add H.bg.adm (stH_adm_smul _ ak), ?_⟩
  refine (stH_nK_add H.S.Q.ρ0 H.bg.adm (stH_adm_smul _ ak)).trans (le_trans ?_ I.s)
  refine add_le_add_right ((stH_nK_smul H.S.Q.ρ0 _ ak).trans ((mul_le_mul' ?_ (flC_tK_le _)).trans (one_mul _).le)) _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg t0]
  exact ENNReal.ofReal_le_one.2 t1

theorem tr1 (I : flC_In E j CR B g Vb Kb V K) (W : Finset (E.Blk j)) :
    st_DB j g B E.Cp (Vb + flC_tV W (V - Vb)) ∧ st_Adm (Kb + flC_tK W (K - Kb)) ∧
      st_nK E.q 1 g (Kb + flC_tK W (K - Kb)) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) := by
  have := H.tr I W (t := 1) zero_le_one le_rfl; simpa using this

theorem dir (I : flC_In E j CR B g Vb Kb V K) : flC_Dir E.q g (K - Kb) := ⟨stH_adm_sub I.aK H.bg.adm,
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans I.s)⟩

theorem oVt (V : E.Pot) (K : E.Act j) (U : Finset (E.Blk (j + 1))) {x : E.Site} (hx : st_bk (j + 1) x ∈ U) :
    E.oV j γ V K x = E.oV j γ (Vb + flC_tV (flC_N U) (V - Vb)) (Kb + flC_tK (flC_N U) (K - Kb)) x :=
  flC_locV H.S γ (U := U) (fun y hy => by simp [flC_tV_in _ hy]) (fun Z _ hZ => by simp [flC_tK_in _ hZ]) hx
theorem oKt (V : E.Pot) (K : E.Act j) (U : Finset (E.Blk (j + 1))) {X} (hX : Conn (st_G E.L E.N (j + 1)) X) (hXU : X ⊆ U) :
    E.oK j γ V K X = E.oK j γ (Vb + flC_tV (flC_N U) (V - Vb)) (Kb + flC_tK (flC_N U) (K - Kb)) X :=
  flC_locK H.S γ (U := U) (fun y hy => by simp [flC_tV_in _ hy]) (fun Z _ hZ => by simp [flC_tK_in _ hZ]) hX hXU
theorem V1 (I : flC_In E j CR B g Vb Kb V K) (x) : (V - Vb) x one = 0 := by simp [I.dV.u, H.bg.dom.u]
theorem Vr (I : flC_In E j CR B g Vb Kb V K) (x S) : ((V - Vb) x S).im = 0 := by simp [I.dV.real, H.bg.dom.real]

theorem N1 (I : flC_In E j CR B g Vb Kb V K) (U : Finset (E.Blk (j + 1))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : flC_Bd E j (flC_N U) (V - Vb) a)
    (hK : st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb)) ≤ ENNReal.ofReal b) {x : E.Site} (hx : st_bk (j + 1) x ∈ U) :
    flC_P E j (E.oV j γ V K - E.oV j γ Vb Kb - st_EV (E.Γ j) (V - Vb)) x (CB * (g * a + a ^ 2 + b)) := by
  obtain ⟨t1, t2, t3⟩ := H.tr1 I (flC_N U)
  have hg := H.g0; have hCB := H.CB0
  have D := (H.step _ _ t1 t2 t3).1.dfV
  rw [add_sub_cancel_left, add_sub_cancel_left] at D
  have n1 := hV.nV ha (H.V1 I)
  have n0 := stD_nV_nonneg j (E.ℓ j) (flC_tV (flC_N U) (V - Vb))
  have fin : (st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb))).toReal ≤ b := ENNReal.toReal_le_of_le_ofReal hb hK
  intro S hS
  have D' : st_w E.L j (E.ℓ j) S * _ ≤ _ := (stD_coef j (E.ℓ j).2 _ x S).trans D
  change _ ≤ CB * (g * st_nV j (E.ℓ j) (flC_tV (flC_N U) (V - Vb)) + st_nV j (E.ℓ j) (flC_tV (flC_N U) (V - Vb)) ^ 2 +
    (st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb))).toReal) at D'
  simp only [st_drop, hS, ite_false, Pi.sub_apply] at D'
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, H.oVt V K U hx, flC_EVx H.S (flC_tV_in (V - Vb) (flC_selfN H.S hx)).symm hS]
  refine D'.trans ?_
  gcongr

theorem N2 (hB : 2 ≤ B) (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2) (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g) (I : flC_In E j CR B g Vb Kb V K)
    (hvr : ∀ x S, (v x S).im = 0) (hv1 : ∀ x, v x one = 0) (hk : flC_Dir E.q g k) (τ : ℝ)
    (U : Finset (E.Blk (j + 1))) {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hV : flC_Bd E j (flC_N U) (V - Vb) a)
    (hK : st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb)) ≤ ENNReal.ofReal b) (hV' : flC_Bd E j (flC_N U) (V - Vb - (τ : ℂ) • v) a')
    (hK' : st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb - (τ : ℂ) • k)) ≤ ENNReal.ofReal b') {x : E.Site} (hx : st_bk (j + 1) x ∈ U) :
    flC_P E j (E.oV j γ V K - E.oV j γ Vb Kb - (τ : ℂ) • (E.dstep j γ Vb Kb v k).1 - st_EV (E.Γ j) (V - Vb - (τ : ℂ) • v)) x
      (CB * (g * a' + b') + CB * (a ^ 2 + a * b + b ^ 2)) := by
  obtain ⟨t1, t2, t3⟩ := H.tr1 I (flC_N U)
  have hg := H.g0; have hCB := H.CB0
  have dd := H.dir I
  have D := (H.step _ _ t1 t2 t3).2
  unfold fl_QuadV at D
  rw [add_sub_cancel_left, add_sub_cancel_left] at D
  have n1 := hV.nV ha (H.V1 I)
  have n0 := stD_nV_nonneg j (E.ℓ j) (flC_tV (flC_N U) (V - Vb))
  have fin : (st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb))).toReal ≤ b := ENNReal.toReal_le_of_le_ofReal hb hK
  have fin0 : 0 ≤ (st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb))).toReal := ENNReal.toReal_nonneg
  have dkk : flC_Dir E.q g (K - Kb - (τ : ℂ) • k) := flC_dir_sub H.S.Q.ρ0 dd (flC_dir_smul H.S.Q.ρ0 _ hk)
  have L := H.LV hB h4 hz ha' hb' (v := V - Vb - (τ : ℂ) • v) (k := K - Kb - (τ : ℂ) • k)
    (fun x S => by have := H.Vr I x S; simp only [Pi.sub_apply, Pi.smul_apply, Complex.sub_im, smul_eq_mul, Complex.im_ofReal_mul, hvr] at this ⊢; rw [this]; ring)
    (fun x => by have := H.V1 I x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv1] at this ⊢; rw [this]; ring)
    U hV' dkk hK' hx (flC_selfN H.S hx)
  intro S hS
  have D' : st_w E.L j (E.ℓ j) S * _ ≤ _ := (stD_coef j (E.ℓ j).2 _ x S).trans D
  change _ ≤ CB * (st_nV j (E.ℓ j) (flC_tV (flC_N U) (V - Vb)) ^ 2 + st_nV j (E.ℓ j) (flC_tV (flC_N U) (V - Vb)) *
    (st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb))).toReal + (st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb))).toReal ^ 2) at D'
  simp only [st_drop, hS, ite_false] at D'
  have e1 : ∀ y, y = (E.dstep j γ Vb Kb (flC_tV (flC_N U) (V - Vb)) (flC_tK (flC_N U) (K - Kb))).1 x S → y = (E.dstep j γ Vb Kb (V - Vb) (K - Kb)).1 x S :=
    fun y hy => by rw [hy, flC_dlocV H.S H.bg.adm dd _ hx]
  have e2 := e1 _ rfl
  have lin : (E.dstep j γ Vb Kb (V - Vb - (τ : ℂ) • v) (K - Kb - (τ : ℂ) • k)).1 x S =
      (E.dstep j γ Vb Kb (V - Vb) (K - Kb)).1 x S - τ * (E.dstep j γ Vb Kb v k).1 x S := by
    rw [flC_ds1 H.S H.bg.adm dkk, flC_ds1 H.S H.bg.adm dd, flC_ds1 H.S H.bg.adm hk]
    have := flC_lin (flC_anV (γ := γ) (V := Vb) H.S H.bg.adm x S) (V - Vb) v dd hk 1 (-τ : ℂ)
    rw [one_smul, one_smul, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    rw [this]; ring
  have w0 := stD_w_nonneg E.L j (E.ℓ j).2 S
  have L' := L S hS
  rw [Pi.sub_apply, Pi.sub_apply, lin] at L'
  set Q := E.oV j γ (Vb + flC_tV (flC_N U) (V - Vb)) (Kb + flC_tK (flC_N U) (K - Kb)) x S - E.oV j γ Vb Kb x S -
    (E.dstep j γ Vb Kb (flC_tV (flC_N U) (V - Vb)) (flC_tK (flC_N U) (K - Kb))).1 x S with hQ
  have D'' : st_w E.L j (E.ℓ j) S * ‖Q‖ ≤ CB * (a ^ 2 + a * b + b ^ 2) := le_trans D' (by gcongr)
  have e3 : (E.oV j γ V K - E.oV j γ Vb Kb - (τ : ℂ) • (E.dstep j γ Vb Kb v k).1 - st_EV (E.Γ j) (V - Vb - (τ : ℂ) • v)) x S =
      ((E.dstep j γ Vb Kb (V - Vb) (K - Kb)).1 x S - τ * (E.dstep j γ Vb Kb v k).1 x S - st_EV (E.Γ j) (V - Vb - (τ : ℂ) • v) x S) + Q := by
    rw [hQ, e2, ← H.oVt V K U hx]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e3]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) w0).trans ?_
  rw [mul_add]; exact add_le_add L' D''

theorem N3 (I : flC_In E j CR B g Vb Kb V K) (U : Finset (E.Blk (j + 1))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : flC_Bd E j (flC_N U) (V - Vb) a)
    (hK : st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb)) ≤ ENNReal.ofReal b) :
    st_nK E.q 1 gp (flC_tK U (E.oK j γ V K - E.oK j γ Vb Kb)) ≤ ENNReal.ofReal (b / 2 + CB * g ^ 2 * a) := by
  obtain ⟨t1, t2, t3⟩ := H.tr1 I (flC_N U)
  have hg := H.g0; have hCB := H.CB0
  have D := (H.step _ _ t1 t2 t3).1.dfK
  rw [add_sub_cancel_left, add_sub_cancel_left] at D
  rw [flC_tK_congr (K' := E.oK j γ (Vb + flC_tV (flC_N U) (V - Vb)) (Kb + flC_tK (flC_N U) (K - Kb)) - E.oK j γ Vb Kb) fun X hX hXU => by
    rw [Pi.sub_apply, Pi.sub_apply, H.oKt V K U hX hXU]]
  refine (flC_tK_le _).trans (D.trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((mul_le_mul_right hK _).trans (le_of_eq ?_)) (ENNReal.ofReal_le_ofReal ?_)
  · rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · have := hV.nV ha (H.V1 I)
    exact mul_le_mul_of_nonneg_left this (by positivity)

theorem N4 (I : flC_In E j CR B g Vb Kb V K) (hk : flC_Dir E.q g k) (hv1 : ∀ x, v x one = 0) (τ : ℝ)
    (U : Finset (E.Blk (j + 1))) {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (hV : flC_Bd E j (flC_N U) (V - Vb) a)
    (hK : st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb)) ≤ ENNReal.ofReal b) (hV' : flC_Bd E j (flC_N U) (V - Vb - (τ : ℂ) • v) a')
    (hK' : st_nK E.q 1 g (flC_tK (flC_N U) (K - Kb - (τ : ℂ) • k)) ≤ ENNReal.ofReal b') :
    st_nK E.q 1 gp (flC_tK U (E.oK j γ V K - E.oK j γ Vb Kb - (τ : ℂ) • (E.dstep j γ Vb Kb v k).2)) ≤
      ENNReal.ofReal ((b' / 2 + |Mc 1 0| * (1 + B) ^ 3 * g ^ 2 * a') +
        (a ^ 2 * (|Mc 2 0| * (1 + B) ^ 3 * g) + 2 * a * b * (|Mc 1 1| * g⁻¹) + b ^ 2 * (|Mc 0 2| * g ^ (-9 / 4 : ℝ)))) := by
  have hg := H.g0; have hB := H.B1
  have hρ := H.S.Q.ρ0
  have dd := H.dir I
  have dkk : flC_Dir E.q g (K - Kb - (τ : ℂ) • k) := flC_dir_sub hρ dd (flC_dir_smul hρ _ hk)
  have ddt : flC_Dir E.q g (flC_tK (flC_N U) (K - Kb)) := ⟨flC_tK_adm dd.1, ne_top_of_le_ne_top dd.2 (flC_tK_le _)⟩
  have Lk := H.LK ha' hb' U (v := V - Vb - (τ : ℂ) • v) (k := K - Kb - (τ : ℂ) • k)
    (fun x => by have := H.V1 I x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv1] at this ⊢; rw [this]; ring) hV' dkk hK'
  have Ak := H.LK0 one_pos one_pos (v := 0) (k := 0) (by rw [show (0 : E.Pot) = (0 : ℂ) • 0 by simp, stD_nV_smul]; simp) stH_adm_zero (by rw [stH_nK_zero]; exact bot_le)
  have q := flC_quadK (dV := flC_tV (flC_N U) (V - Vb)) (dK := flC_tK (flC_N U) (K - Kb)) hρ H.gp0
    (fun t ht => by
      obtain ⟨t1, t2, t3⟩ := H.tr I (flC_N U) ht.1 ht.2
      exact H.bdD t1 t2 t3) (flC_Ch0 (by linarith) hg) ha hb (hV.nV ha.le (H.V1 I)) (flC_tK_adm dd.1) hK
  rw [flC_Ch20, flC_Ch11, flC_Ch02] at q
  obtain ⟨t1, t2, t3⟩ := H.tr1 I (flC_N U)
  have aL : st_Adm (flC_tK U (E.dstep j γ Vb Kb (V - Vb - (τ : ℂ) • v) (K - Kb - (τ : ℂ) • k)).2) := by
    refine flC_tK_adm ?_
    have nn : 0 < (st_nK E.q 1 g (K - Kb - (τ : ℂ) • k)).toReal + 1 := by positivity
    exact (H.LK0 (a := st_nV j (E.ℓ j) (V - Vb - (τ : ℂ) • v) + 1) (by have := stD_nV_nonneg j (E.ℓ j) (V - Vb - (τ : ℂ) • v); linarith) nn (by linarith) dkk.1 (by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal dkk.2]; exact le_self_add)).1
  set Q := E.oK j γ (Vb + flC_tV (flC_N U) (V - Vb)) (Kb + flC_tK (flC_N U) (K - Kb)) - E.oK j γ Vb Kb -
    flC_DK (E.oK j γ) Vb Kb (flC_tV (flC_N U) (V - Vb)) (flC_tK (flC_N U) (K - Kb)) with hQ
  have aQ : st_Adm Q := by
    have a1 := (H.step _ _ t1 t2 t3).1.adm
    have a2 := (H.step _ _ H.domb H.bg.adm H.Kbs).1.adm
    have a3 := (H.LK0 ha hb (hV.nV ha.le (H.V1 I)) (flC_tK_adm dd.1) hK).1
    exact stH_adm_sub (stH_adm_sub a1 a2) (stH_adm_congr (fun X hX => (flC_ds2 hρ H.bdDb ddt _ hX).symm) a3)
  rw [flC_tK_congr (K' := flC_tK U (E.dstep j γ Vb Kb (V - Vb - (τ : ℂ) • v) (K - Kb - (τ : ℂ) • k)).2 + Q) fun X hX hXU => ?_]
  · refine (flC_tK_le _).trans ((stH_nK_add hρ aL aQ).trans ((add_le_add Lk q).trans (le_of_eq ?_)))

    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  · have lin : (E.dstep j γ Vb Kb (V - Vb - (τ : ℂ) • v) (K - Kb - (τ : ℂ) • k)).2 X =
        (E.dstep j γ Vb Kb (V - Vb) (K - Kb)).2 X - (τ : ℂ) • (E.dstep j γ Vb Kb v k).2 X := by
      rw [flC_ds2 hρ H.bdDb dkk _ hX, flC_ds2 hρ H.bdDb dd _ hX, flC_ds2 hρ H.bdDb hk _ hX]
      funext φ
      have := flC_lin (flC_anK hρ H.bdDb hX φ) (V - Vb) v dd hk 1 (-τ : ℂ)
      rw [one_smul, one_smul, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
      simp only [flC_DK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]; ring
    have e4 : Q X = E.oK j γ V K X - E.oK j γ Vb Kb X - (E.dstep j γ Vb Kb (V - Vb) (K - Kb)).2 X := by
      rw [hQ, Pi.sub_apply, Pi.sub_apply, ← H.oKt V K U hX hXU, ← flC_ds2 hρ H.bdDb ddt _ hX, flC_dlocK H.S H.bdDb dd _ hX hXU]
    rw [Pi.add_apply, flC_tK_in _ hXU, lin, e4]
    simp only [Pi.sub_apply, Pi.smul_apply]; abel
end flC_St
end Rg
