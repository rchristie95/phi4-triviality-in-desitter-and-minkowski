import FixedCoupling.RgFlC5
import FixedCoupling.RgFlC6
/-!
# Packages F3, F4, part 7: the linear step at the background, on a set of blocks
`flC_St`: one scale, with the conclusions of the step for one `B`. `flC_LK`, `flC_LV`: the linear step, where the inputs are bounded only on `flC_N U`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
/-- One scale of the flow, with the step for a fixed `B`. -/
structure flC_St (E : fl_Par) (j : ℕ) (CL CR CB : ℝ) (Mc : ℕ → ℕ → ℝ) (B g gp : ℝ) (γ : ℂ) (Vb : E.Pot) (Kb : E.Act j) : Prop where
  S : flC_S E j
  B1 : 1 ≤ B
  CR0 : 0 < CR
  CB0 : 0 < CB
  g0 : 0 < g
  g1 : g ≤ 1
  gp0 : 0 < gp
  bg : st_Bg E.q g E.Cp (8 * CR) (E.w j) (E.Γ j) Vb Kb γ
  step : ∀ (V : E.Pot) (K : E.Act j), st_DB j g B E.Cp V → st_Adm K → st_nK E.q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
    st_Concl E.q g gp B E.Cp CL CR CB Mc (E.w j) (E.Γ j) γ Vb Kb V K ∧ fl_QuadV E.q g CB (E.w j) (E.Γ j) γ Vb Kb V K

/-- The constants of `bdD`. -/
noncomputable def flC_Ch (Mc : ℕ → ℕ → ℝ) (B g : ℝ) (m n : ℕ) : ℝ :=
  if n = 0 then |Mc m n| * (1 + B) ^ 3 * g ^ (3 - m : ℝ) else |Mc m n| * g ^ (-m - 9 / 4 * (n - 1) : ℝ)

variable {E : fl_Par} {j : ℕ} {CL CR CB B g gp : ℝ} {Mc : ℕ → ℕ → ℝ} {γ : ℂ} {Vb : E.Pot} {Kb : E.Act j}

theorem flC_Ch0 (hB : 0 ≤ B) (hg : 0 < g) (m n) : 0 ≤ flC_Ch Mc B g m n := by unfold flC_Ch; split_ifs <;> positivity
theorem flC_Ch10 : flC_Ch Mc B g 1 0 = |Mc 1 0| * (1 + B) ^ 3 * g ^ 2 := by
  simp only [flC_Ch, ite_true, Nat.cast_one]; norm_num
theorem flC_Ch20 : flC_Ch Mc B g 2 0 = |Mc 2 0| * (1 + B) ^ 3 * g := by
  simp only [flC_Ch, ite_true, Nat.cast_ofNat]; norm_num
theorem flC_Ch11 : flC_Ch Mc B g 1 1 = |Mc 1 1| * g⁻¹ := by
  simp only [flC_Ch, Nat.cast_one]; norm_num [Real.rpow_neg_one]
theorem flC_Ch02 : flC_Ch Mc B g 0 2 = |Mc 0 2| * g ^ (-9 / 4 : ℝ) := by
  simp only [flC_Ch, Nat.cast_ofNat]; norm_num

theorem flC_ofR {a b : ℝ} (h : a ≤ b) {x : ENNReal} (hx : x ≤ ENNReal.ofReal a) : x ≤ ENNReal.ofReal b := hx.trans (ENNReal.ofReal_le_ofReal h)

namespace flC_St
variable (H : flC_St E j CL CR CB Mc B g gp γ Vb Kb)
include H
theorem bdD {V : E.Pot} {K : E.Act j} (hV : st_DB j g B E.Cp V) (aK : st_Adm K) (hK : st_nK E.q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3)) :
    flC_bdD E.q g gp (E.ℓ j) (flC_Ch Mc B g) (E.oK j γ) V K := fun m n dV dK h1 h2 h3 => by
  obtain ⟨a, b, c⟩ := (H.step V K hV aK hK).1.bdD m n dV dK h1 h2 h3
  refine ⟨a, b, flC_ofR ?_ c⟩
  have := H.g0; have := H.B1
  unfold flC_Ch
  split_ifs <;> gcongr <;> exact le_abs_self _
theorem domb : st_DB j g B E.Cp Vb := by
  have L1 : (0 : ℝ) < E.L := by have := H.S.L0; linarith
  have hC := H.S.Q.Cp1; have hg := H.g0; have hB := H.B1
  refine ⟨H.bg.dom.real, H.bg.dom.u, H.bg.dom.g_lo, H.bg.dom.g_hi, fun x => (H.bg.dom.ν x).trans ?_, H.bg.dom.grad⟩
  gcongr
theorem Kbs : st_nK E.q 1 g Kb ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) := flC_ofR (by
  have hB := H.B1; have := H.CR0; have := H.g0
  have : (2 : ℝ) ^ 3 ≤ (1 + B) ^ 3 := by gcongr; linarith
  have h0 : 0 ≤ CR * g ^ 3 := by positivity
  nlinarith) H.bg.small
theorem bdDb : flC_bdD E.q g gp (E.ℓ j) (flC_Ch Mc B g) (E.oK j γ) Vb Kb := H.bdD H.domb H.bg.adm H.Kbs
theorem sy : flC_Sy Kb := flC_sy_bg (by have := H.S.hj; omega) H.bg.symK
theorem contrb (k : E.Act j) (hk : st_Adm k) (hn : st_nK E.q 1 g k ≤ 1) :
    st_nK E.q 1 gp (fun X φ => st_der (m := 0) (n := 1) (fun V K => E.oK j γ V K X φ) Vb Kb (fun _ => 0) (fun _ => k)) ≤ ENNReal.ofReal (1 / 2) := by
  refine flC_ofR ?_ ((H.step Vb Kb H.domb H.bg.adm H.Kbs).1.contr k hk hn)
  have : (E.L : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := H.S.L0; linarith) (by norm_num)
  linarith

/-- The derivative of `K₊` on all polymers. -/
theorem LK0 {v : E.Pot} {k : E.Act j} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : st_nV j (E.ℓ j) v ≤ a) (hk : st_Adm k)
    (hn : st_nK E.q 1 g k ≤ ENNReal.ofReal b) : st_Adm (E.dstep j γ Vb Kb v k).2 ∧
    st_nK E.q 1 gp (E.dstep j γ Vb Kb v k).2 ≤ ENNReal.ofReal (b / 2 + |Mc 1 0| * (1 + B) ^ 3 * g ^ 2 * a) := by
  obtain ⟨p, r⟩ := flC_D1 H.S.Q.ρ0 H.bdDb (c := 1 / 2) (by norm_num) (flC_Ch0 (by have := H.B1; linarith) H.g0 _ _) (fun k hk hk' => H.contrb k hk hk') ha hb hv hk hn
  have e : ∀ X, Conn (st_G E.L E.N (j + 1)) X → (E.dstep j γ Vb Kb v k).2 X = flC_DK (E.oK j γ) Vb Kb v k X := fun X hX =>
    flC_ds2 H.S.Q.ρ0 H.bdDb (flC_dirK hk hn) v hX
  refine ⟨stH_adm_congr e p, ?_⟩
  rw [stH_nK_congr e]
  refine flC_ofR (le_of_eq ?_) r
  rw [flC_Ch10]; ring
/-- The same on `U`, from bounds on `flC_N U`. -/
theorem LK {v : E.Pot} {k : E.Act j} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (U : Finset (E.Blk (j + 1))) (hv1 : ∀ x, v x one = 0) (hv : flC_Bd E j (flC_N U) v a)
    (hk : flC_Dir E.q g k) (hn : st_nK E.q 1 g (flC_tK (flC_N U) k) ≤ ENNReal.ofReal b) :
    st_nK E.q 1 gp (flC_tK U (E.dstep j γ Vb Kb v k).2) ≤ ENNReal.ofReal (b / 2 + |Mc 1 0| * (1 + B) ^ 3 * g ^ 2 * a) := by
  rw [← flC_tK_congr fun X hX hXU => flC_dlocK H.S H.bdDb hk v hX hXU]
  exact (flC_tK_le _).trans (H.LK0 ha hb (hv.nV ha.le hv1) (flC_tK_adm hk.1) hn).2

/-- The difference between the derivative of `V₊` and `E₊θ`. -/
theorem LV0 (hB : 2 ≤ B) (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2) (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g) {v : E.Pot} {k : E.Act j} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : ∀ x S, (v x S).im = 0) (hv1 : ∀ x, v x one = 0) (hv : st_nV j (E.ℓ j) v ≤ a) (hk : st_Adm k)
    (hn : st_nK E.q 1 g k ≤ ENNReal.ofReal b) (x) : flC_P E j ((E.dstep j γ Vb Kb v k).1 - st_EV (E.Γ j) v) x (CB * (g * a + b)) := by
  have hg := H.g0; have hC := H.S.Q.Cp1; have hR := H.CR0; have hCB := H.CB0
  have L1 : (0 : ℝ) < E.L := by have := H.S.L0; linarith
  have l1 := H.S.l1
  intro S hS
  -- small steps
  set w0 := min 1 (min (g / (4 * (a + 1))) (min (CR * g ^ 3 / (b + 1)) 1)) with hw0
  have w0p : 0 < w0 := by positivity
  have main : ∀ w : ℝ, 0 < w → w ≤ w0 → st_w E.L j (E.ℓ j) S * ‖(w : ℂ)⁻¹ * (E.oV j γ (Vb + (w : ℂ) • v) (Kb + (w : ℂ) • k) x S - E.oV j γ Vb Kb x S) - st_EV (E.Γ j) v x S‖ ≤
      CB * (g * a + w * a ^ 2 + b) := fun w hw hw' => by
    have e1 : w * a ≤ g / 4 := by
      have : w ≤ g / (4 * (a + 1)) := hw'.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    have e2 : w * b ≤ CR * g ^ 3 := by
      have : w ≤ CR * g ^ 3 / (b + 1) := hw'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    have nwv : st_nV j (E.ℓ j) ((w : ℂ) • v) ≤ w * a := by
      rw [stD_nV_smul, Complex.norm_real, Real.norm_of_nonneg hw.le]; exact mul_le_mul_of_nonneg_left hv hw.le
    have nwk : st_nK E.q 1 g ((w : ℂ) • k) ≤ ENNReal.ofReal (w * b) := by
      refine (stH_nK_smul H.S.Q.ρ0 _ hk).trans ((mul_le_mul_right hn _).trans (le_of_eq ?_))
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw.le, ENNReal.ofReal_mul hw.le]
    have dV : st_DB j g B E.Cp (Vb + (w : ℂ) • v) := by
      refine flC_room H.S hg H.bg h4 hz (fun x S => by simp [hr]) (fun x => by simp [hv1]) (fun x => ?_) fun x S _ _ => ((stD_coef j (E.ℓ j).2 _ x S).trans nwv).trans e1
      have h1 : st_w E.L j (E.ℓ j) two * ‖((w : ℂ) • v) x two‖ ≤ g / 4 := (stD_coef j (E.ℓ j).2 _ x two).trans (nwv.trans e1)
      have h2 : st_w E.L j (E.ℓ j) two = 2 * (E.q.l₀ : ℝ) ^ 2 * (E.L : ℝ) ^ (2 * j) := (flC_w E.L E.q.l₀ j).2.1
      rw [h2] at h1
      rw [le_div_iff₀ (by positivity), norm_mul, Complex.norm_ofNat]
      have h3 : 0 ≤ (E.L : ℝ) ^ (2 * j) * ‖((w : ℂ) • v) x two‖ := by positivity
      have h4 : (1 : ℝ) ≤ (E.q.l₀ : ℝ) ^ 2 := one_le_pow₀ l1
      have h5 : g ≤ (B - 1) * E.Cp * g := by
        have : 1 ≤ (B - 1) * E.Cp := by nlinarith
        nlinarith
      nlinarith
    have nK' : st_nK E.q 1 g (Kb + (w : ℂ) • k) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) := by
      refine (stH_nK_add H.S.Q.ρ0 H.bg.adm (stH_adm_smul _ hk)).trans ((add_le_add H.bg.small nwk).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (3 : ℝ) ^ 3 ≤ (1 + B) ^ 3 := by gcongr; linarith
      have h0 : 0 ≤ CR * g ^ 3 := by positivity
      nlinarith
    have D := (H.step _ _ dV (stH_adm_add H.bg.adm (stH_adm_smul _ hk)) nK').1.dfV
    rw [add_sub_cancel_left, add_sub_cancel_left] at D
    have D' := (stD_coef j (E.ℓ j).2 _ x S).trans D
    change _ ≤ CB * (g * st_nV j (E.ℓ j) ((w : ℂ) • v) + st_nV j (E.ℓ j) ((w : ℂ) • v) ^ 2 + (st_nK E.q 1 g ((w : ℂ) • k)).toReal) at D'
    have fin : (st_nK E.q 1 g ((w : ℂ) • k)).toReal ≤ w * b := ENNReal.toReal_le_of_le_ofReal (by positivity) nwk
    have n0 := stD_nV_nonneg j (E.ℓ j) ((w : ℂ) • v)
    have wc : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have eEV : st_EV (E.Γ j) ((w : ℂ) • v) = (w : ℂ) • st_EV (E.Γ j) v := by
      have z := flC_EVlin H.S (-1) (0 : E.Pot) 0
      have := flC_EVlin H.S (w : ℂ) v 0
      simp only [smul_zero, add_zero, neg_smul, one_smul, neg_add_cancel] at z this
      rw [z, add_zero] at this; exact this
    have e : (w : ℂ)⁻¹ * (E.oV j γ (Vb + (w : ℂ) • v) (Kb + (w : ℂ) • k) x S - E.oV j γ Vb Kb x S) - st_EV (E.Γ j) v x S =
        (w : ℂ)⁻¹ * st_drop (fun x S => E.oV j γ (Vb + (w : ℂ) • v) (Kb + (w : ℂ) • k) x S - E.oV j γ Vb Kb x S - st_EV (E.Γ j) ((w : ℂ) • v) x S) x S := by
      rw [eEV]; simp only [st_drop, hS, ite_false, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le, mul_left_comm, inv_mul_le_iff₀ hw]
    refine D'.trans ?_
    have h1 : st_nV j (E.ℓ j) ((w : ℂ) • v) ^ 2 ≤ (w * a) ^ 2 := by gcongr
    calc _ ≤ CB * (g * (w * a) + (w * a) ^ 2 + w * b) := by gcongr
      _ = _ := by ring
  -- the limit
  have hd := (flC_hd1 (γ := γ) (V := Vb) H.S H.bg.adm (flC_dirK hk hn) v x S)
  have hd' : HasDerivAt (fun t : ℝ => E.oV j γ (Vb + (t : ℂ) • v) (Kb + (t : ℂ) • k) x S) ((E.dstep j γ Vb Kb v k).1 x S) 0 := hd.comp_ofReal (z := 0)
  have lim := hd'.tendsto_slope_zero_right
  simp only [zero_add, Complex.ofReal_zero, zero_smul, add_zero] at lim
  have l1 : Filter.Tendsto (fun t : ℝ => st_w E.L j (E.ℓ j) S * ‖t⁻¹ • (E.oV j γ (Vb + (t : ℂ) • v) (Kb + (t : ℂ) • k) x S - E.oV j γ Vb Kb x S) - st_EV (E.Γ j) v x S‖)
      (𝓝[>] 0) (𝓝 (st_w E.L j (E.ℓ j) S * ‖(E.dstep j γ Vb Kb v k).1 x S - st_EV (E.Γ j) v x S‖)) := ((lim.sub_const _).norm).const_mul _
  have l2 : Filter.Tendsto (fun t : ℝ => CB * (g * a + t * a ^ 2 + b)) (𝓝[>] 0) (𝓝 (CB * (g * a + b))) := by
    have : Continuous fun t : ℝ => CB * (g * a + t * a ^ 2 + b) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa using this
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [Ioc_mem_nhdsGT w0p] with t ht
  have := main t ht.1 ht.2
  rw [Complex.real_smul]; push_cast; exact this
/-- The same at the sites of `U`, from bounds on `flC_N U`. -/
theorem LV (hB : 2 ≤ B) (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2) (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g) {v : E.Pot} {k : E.Act j} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : ∀ x S, (v x S).im = 0) (hv1 : ∀ x, v x one = 0) (U : Finset (E.Blk (j + 1))) (hv : flC_Bd E j (flC_N U) v a) (hk : flC_Dir E.q g k)
    (hn : st_nK E.q 1 g (flC_tK (flC_N U) k) ≤ ENNReal.ofReal b) {x : E.Site} (hx : st_bk (j + 1) x ∈ U) (hx' : st_bk j x ∈ flC_N U) :
    flC_P E j ((E.dstep j γ Vb Kb v k).1 - st_EV (E.Γ j) v) x (CB * (g * a + b)) := by
  have h := H.LV0 hB h4 hz ha hb (flC_tV_real (W := flC_N U) hr) (fun x => by
    by_cases hx : st_bk j x ∈ flC_N U
    · rw [flC_tV_in v hx]; exact hv1 x
    · rw [flC_tV_out v hx]; rfl) (hv.nV ha hv1) (flC_tK_adm hk.1) hn x
  intro S hS
  have e : st_EV (E.Γ j) (flC_tV (flC_N U) v) x S = st_EV (E.Γ j) v x S := by
    by_cases h2 : S = two
    · rw [h2, (flC_EVeq H.S _ x).2, (flC_EVeq H.S _ x).2, flC_tV_in v hx']
    · rw [(flC_EVeq H.S _ x).1 S hS h2, (flC_EVeq H.S _ x).1 S hS h2, flC_tV_in v hx']
  have := h S hS
  rw [Pi.sub_apply, Pi.sub_apply, flC_dlocV H.S H.bg.adm hk v hx, e] at this
  exact this
end flC_St
end Rg
