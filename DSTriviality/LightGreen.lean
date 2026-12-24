module

public import DSTriviality.LightBar
public import DSTriviality.HalfGreen
public import DSTriviality.BridgeWeak

/-!
# The bound on the covariance of the free model for every `α > -1/2`

`green_bound_all`: Lemma 1 of `ads_weak_window.md`, by the barrier of `LightBar.lean` and the maximum principle.
-/

@[expose] public section

open Filter Topology MeasureTheory
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)
open Light

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- `|x' - Y'|²` in the three directions along the wall. -/
noncomputable def rh (Y : Fin 4 → ℝ) (x : Site) : ℝ := ∑ i : Fin 3, ((x i.castSucc : ℝ) - Y i.castSucc) ^ 2

/-- `z^α` times a function of `ρ` and the height. -/
noncomputable def lft (α : ℝ) (Y : Fin 4 → ℝ) (g : ℝ → ℤ → ℝ) (x : Site) : ℝ := hgt α (x 3) * g (rh Y x) (x 3)

lemma rh_nn (Y : Fin 4 → ℝ) (x : Site) : 0 ≤ rh Y x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rh_up (Y : Fin 4 → ℝ) (x : Site) (i : Fin 3) (e : ℤ) : rh Y (up x i.castSucc e) = rh Y x + 2 * e * ((x i.castSucc : ℝ) - Y i.castSucc) + e ^ 2 := by
  have h : ∀ j : Fin 3, ((up x i.castSucc e j.castSucc : ℤ) : ℝ) = x j.castSucc + if j = i then (e:ℝ) else 0 := fun j => by
    unfold up
    by_cases k : j = i
    · subst k; simp
    · rw [Function.update_of_ne fun q => k (Fin.castSucc_injective _ q)]; simp [k]
  unfold rh
  simp only [h]
  rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
  have : ∑ j : Fin 3, ((x j.castSucc : ℝ) + (if j = i then (e:ℝ) else 0) - Y j.castSucc) ^ 2 = ∑ j : Fin 3, ((x j.castSucc : ℝ) - Y j.castSucc) ^ 2 + ∑ j : Fin 3, if j = i then 2 * e * ((x j.castSucc : ℝ) - Y j.castSucc) + e ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [this, Finset.sum_ite_eq' Finset.univ i]; simp

lemma rh_up3 (Y : Fin 4 → ℝ) (x : Site) (e : ℤ) : rh Y (up x 3 e) = rh Y x := by
  unfold rh up
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_of_ne (show j.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last j).ne)]

/-- The displacements along the wall. -/
def dsp (Y : Fin 4 → ℝ) (x : Site) : Fin 3 → ℝ := fun i => (x i.castSucc : ℝ) - Y i.castSucc

/-- The matrix applied to `z^α g`. -/
lemma form_lft (α : ℝ) (Y : Fin 4 → ℝ) (g : ℝ → ℤ → ℝ) {N : ℕ} (x : half N) :
    ∑ v : half N, formK α N x v * lft α Y g v = hgt α ((x : Site) 3) * -opr α g (dsp Y x) ((x : Site) 3) + exo N (lft α Y g) x := by
  classical
  have x3 := (mem_hf.1 x.2).2
  have k1 : (1:ℝ) ≤ (x : Site) 3 := by exact_mod_cast x3
  have k0 : (0:ℝ) < (x : Site) 3 := by linarith
  have e : ∑ v : half N, formK α N x v * lft α Y g v = siteW α x * lft α Y g x - ∑ v : half N, adj N x v * lft α Y g v := by
    rw [form_eq]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have wall : (if (x : Site) 3 = 1 then lft α Y g (up x 3 (-1)) else 0) = 0 := by
    split_ifs with k
    · unfold lft hgt up; rw [Function.update_self, k]; norm_num
    · rfl
  rw [e, adj_sum, wall]
  set z := (x : Site) 3 with hz
  have h0 : hgt α z = (z : ℝ) ^ α := by unfold hgt; rw [ite_eq_left x3]
  have hp : 0 < hgt α z := by rw [h0]; exact Real.rpow_pos_of_pos k0 _
  have h1 : hgt α (z + 1) = hgt α z * rup α z := by
    unfold rup; rw [← h0]; unfold hgt; rw [ite_eq_left (by omega : 1 ≤ z + 1), ite_eq_left x3]; push_cast
    have := Real.rpow_pos_of_pos k0 α; field_simp
  have h2 : hgt α (z - 1) = hgt α z * rdn α z := by
    unfold rdn
    by_cases k : z = 1
    · rw [ite_eq_left k, mul_zero, k]; unfold hgt; norm_num
    · rw [ite_eq_right k, ← h0]; unfold hgt; rw [ite_eq_left (by omega : 1 ≤ z - 1), ite_eq_left x3]; push_cast
      have := Real.rpow_pos_of_pos k0 α; field_simp
  have sw : siteW α x = 6 + rup α z + rdn α z := by
    unfold siteW; rw [← hz, h1, h2]; field_simp; ring
  have nb : nbs (lft α Y g) x = hgt α z * ∑ i, (g (rh Y x + 2 * dsp Y x i + 1) z + g (rh Y x - 2 * dsp Y x i + 1) z) + hgt α (z + 1) * g (rh Y x) (z + 1) + hgt α (z - 1) * g (rh Y x) (z - 1) := by
    unfold nbs
    rw [Fin.sum_univ_castSucc, Finset.mul_sum, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have u3 : ∀ e : ℤ, up (x : Site) i.castSucc e 3 = z := fun e => by unfold up; rw [Function.update_of_ne (show (3 : Fin 4) ≠ i.castSucc from (Fin.castSucc_lt_last i).ne')]
      unfold lft
      rw [u3, u3, rh_up, rh_up]; push_cast
      rw [show rh Y x + 2 * 1 * ((x : Site) i.castSucc - Y i.castSucc : ℝ) + 1 ^ 2 = rh Y x + 2 * dsp Y x i + 1 by unfold dsp; ring,
        show rh Y x + 2 * -1 * ((x : Site) i.castSucc - Y i.castSucc : ℝ) + (-1) ^ 2 = rh Y x - 2 * dsp Y x i + 1 by unfold dsp; ring]
      ring
  have rr : ∑ i, dsp Y x i ^ 2 = rh Y x := rfl
  rw [sw, nb, h1, h2]
  unfold opr
  rw [rr, Finset.sum_sub_distrib]
  unfold lft
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The maximum principle. -/
lemma max_pr {α : ℝ} {Y : Fin 4 → ℝ} {g : ℝ → ℤ → ℝ} {N : ℕ} {s : half N → ℝ} (g0 : ∀ v : Site, 1 ≤ v 3 → 0 ≤ g (rh Y v) (v 3)) (h : ∀ v : half N, s v ≤ -opr α g (dsp Y v) ((v : Site) 3)) (x : half N) :
    ∑ v : half N, greenC α N x v * (hgt α ((v : Site) 3) * s v) ≤ lft α Y g x := by
  rw [← green_app α (fun v : half N => lft α Y g v) x]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (green_nn α x v)
  have hh : ∀ k, 0 ≤ hgt α k := fun k => by unfold hgt; split_ifs <;> positivity
  rw [form_lft]
  have := exo_nn (N := N) (u := lft α Y g) (fun w hw => mul_nonneg (hh _) (g0 w hw)) v
  have := mul_le_mul_of_nonneg_left (h v) (hh ((v : Site) 3))
  linarith

/-! ### Upper and lower bounds on the integrals -/

lemma rpow_cmp {X Y c : ℝ} (hX : 0 < X) (hY : 0 < Y) (hc : 1 ≤ c) (h1 : X ≤ c * Y) (h2 : Y ≤ c * X) (e : ℝ) : X ^ e ≤ c ^ |e| * Y ^ e := by
  have c0 : 0 < c := by linarith
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h, ← Real.mul_rpow c0.le hY.le]; exact Real.rpow_le_rpow hX.le h1 h
  · rw [abs_of_nonpos h, Real.rpow_neg c0.le, ← Real.inv_rpow c0.le, ← Real.mul_rpow (by positivity) hY.le]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ h
    rw [inv_mul_le_iff₀ c0]; exact h2

/-- `∫ (D + 2w(1-s))^(-2) ds`. -/
lemma int_sq {D w : ℝ} (hD : 0 < D) (hw : 0 < w) : IntervalIntegrable (fun s => ((D + 2 * w * (1 - s)) ^ 2)⁻¹) volume (-1) 1 ∧ ∫ s in (-1:ℝ)..1, ((D + 2 * w * (1 - s)) ^ 2)⁻¹ ≤ (2 * w * D)⁻¹ := by
  have p : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < D + 2 * w * (1 - s) := fun s hs => by nlinarith [hs.2]
  have c : ContinuousOn (fun s => ((D + 2 * w * (1 - s)) ^ 2)⁻¹) (Set.uIcc (-1:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]; 
    have h1 : ContinuousOn (fun s : ℝ => (D + 2 * w * (1 - s)) ^ 2) (Set.Icc (-1) 1) := by fun_prop
    exact h1.inv₀ fun s hs => (pow_pos (p s hs) 2).ne'
  have i := c.intervalIntegrable (μ := volume)
  refine ⟨i, ?_⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (2 * w)⁻¹ * (D + 2 * w * (1 - s))⁻¹) (f' := fun s => ((D + 2 * w * (1 - s)) ^ 2)⁻¹) (a := -1) (b := 1) (fun s hs => by
    rw [Set.uIcc_of_le (by norm_num)] at hs
    have d := (((((hasDerivAt_id' s).const_sub 1).const_mul (2 * w)).const_add D).inv (p s hs).ne').const_mul (2 * w)⁻¹
    refine d.congr_deriv ?_
    have := (p s hs).ne'
    field_simp) i
  rw [this]
  have q := p (-1) (by constructor <;> norm_num)
  have : 0 < (2 * w)⁻¹ * (D + 2 * w * (1 - -1))⁻¹ := by positivity
  rw [sub_self, mul_zero, add_zero, mul_inv (2 * w) D]; linarith

/-- The upper bound: with `D = S - 2w`, `EL α (1 + α) S w ≤ C D⁻¹ max(D, w)^(-α)`. -/
lemma EL_up {α : ℝ} (hα : -(1 / 2) < α) : ∃ C : ℝ, 0 < C ∧ ∀ D w : ℝ, 0 < D → 0 < w → EL α (1 + α) (D + 2 * w) w ≤ C * (D⁻¹ * max D w ^ (-α)) := by
  have α1 : -1 < α := by linarith
  have t0 := tw_pos α1
  have p2 := Real.rpow_pos_of_pos two_pos α
  have p2' := Real.rpow_pos_of_pos two_pos (-α)
  refine ⟨2 * tw α + 2 * 2 ^ α * 2 ^ (-α) + 1, by positivity, fun D w hD hw => ?_⟩
  set C := 2 * tw α + 2 * 2 ^ α * 2 ^ (-α) + 1 with hC
  have Q : ∀ s : ℝ, D + 2 * w - 2 * w * s = D + 2 * w * (1 - s) := fun s => by ring
  have Qp : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < D + 2 * w - 2 * w * s := fun s hs => by rw [Q]; nlinarith [hs.2]
  have Dle : ∀ s ∈ Set.Icc (-1:ℝ) 1, D ≤ D + 2 * w - 2 * w * s := fun s hs => by rw [Q]; nlinarith [hs.2]
  have c1 := qp_cont Qp (1 + α)
  have c2 : ContinuousOn (fun s => w ^ 2 * (1 - s ^ 2) * qp (D + 2 * w) w (1 + α + 2) s) (Set.Icc (-1) 1) := (by fun_prop : ContinuousOn (fun s : ℝ => w ^ 2 * (1 - s ^ 2)) _).mul (qp_cont Qp _)
  have e : EL α (1 + α) (D + 2 * w) w = avs α (qp (D + 2 * w) w (1 + α)) + avs α (fun s => w ^ 2 * (1 - s ^ 2) * qp (D + 2 * w) w (1 + α + 2) s) := avs_add α1 c1 c2
  have De : D ^ (-(1 + α)) = D⁻¹ * D ^ (-α) := by rw [show -(1 + α) = -1 + -α by ring, Real.rpow_add hD, Real.rpow_neg_one]
  have triv : avs α (qp (D + 2 * w) w (1 + α)) ≤ tw α * D ^ (-(1 + α)) := by
    have := avs_mono α1 c1 (h := fun _ => D ^ (-(1 + α))) continuousOn_const fun s hs => Real.rpow_le_rpow_of_nonpos hD (Dle s hs) (by linarith)
    rw [avs_const] at this; linarith
  have Dα := Real.rpow_pos_of_pos hD (-α)
  have wα := Real.rpow_pos_of_pos hw (-α)
  have Di := inv_pos.2 hD
  rw [e]
  rcases le_total w D with h | h
  · rw [max_eq_left h]
    have t2 : avs α (fun s => w ^ 2 * (1 - s ^ 2) * qp (D + 2 * w) w (1 + α + 2) s) ≤ tw α * D ^ (-(1 + α)) := by
      have := avs_mono α1 c2 (h := fun _ => D ^ (-(1 + α))) continuousOn_const fun s hs => by
        have p := Qp s hs
        have a : qp (D + 2 * w) w (1 + α + 2) s ≤ D ^ (-(1 + α + 2)) := Real.rpow_le_rpow_of_nonpos hD (Dle s hs) (by linarith)
        have b : D ^ (-(1 + α)) = D ^ 2 * D ^ (-(1 + α + 2)) := by rw [← Real.rpow_two, ← Real.rpow_add hD]; congr 1; ring
        have s1 := one_sub_nn hs
        have s2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
        have q0 := Real.rpow_nonneg p.le (-(1 + α + 2))
        rw [b]
        calc w ^ 2 * (1 - s ^ 2) * qp (D + 2 * w) w (1 + α + 2) s ≤ w ^ 2 * 1 * D ^ (-(1 + α + 2)) := by gcongr
          _ ≤ D ^ 2 * D ^ (-(1 + α + 2)) := by rw [mul_one]; gcongr
      rw [avs_const] at this; linarith
    calc _ ≤ 2 * tw α * D ^ (-(1 + α)) := by linarith
      _ = 2 * tw α * (D⁻¹ * D ^ (-α)) := by rw [De]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hC]; linarith [(by positivity : 0 < 2 * 2 ^ α * (2:ℝ) ^ (-α))]) (by positivity)
  · rw [max_eq_right h]
    have t1 : avs α (qp (D + 2 * w) w (1 + α)) ≤ (tw α + 2 * 2 ^ α * 2 ^ (-α)) * (D⁻¹ * w ^ (-α)) := by
      rcases le_total α 0 with ha | ha
      · refine triv.trans ?_
        rw [De]
        have : D ^ (-α) ≤ w ^ (-α) := Real.rpow_le_rpow hD.le h (by linarith)
        calc _ ≤ tw α * (D⁻¹ * w ^ (-α)) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(by positivity : 0 < 2 * 2 ^ α * (2:ℝ) ^ (-α))]) (by positivity)
      · have : avs α (qp (D + 2 * w) w (1 + α)) ≤ ∫ _s in (-1:ℝ)..1, 2 ^ α * (D⁻¹ * (2 ^ (-α) * w ^ (-α))) := by
          unfold avs
          refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (avs_int α1 c1) intervalIntegrable_const fun s hs => ?_
          have s1 : 0 < 1 - s := by linarith [hs.2]
          have s2 : 0 < 1 + s := by linarith [hs.1]
          have p := Qp s ⟨hs.1.le, hs.2.le⟩
          have a : (1 - s ^ 2) ^ α = (1 + s) ^ α * (1 - s) ^ α := by rw [← Real.mul_rpow s2.le s1.le]; congr 1; ring
          have b : qp (D + 2 * w) w (1 + α) s ≤ D⁻¹ * (2 ^ (-α) * w ^ (-α) * (1 - s) ^ (-α)) := by
            unfold qp
            rw [show -(1 + α) = -1 + -α by ring, Real.rpow_add p, Real.rpow_neg_one, ← Real.mul_rpow two_pos.le hw.le, ← Real.mul_rpow (by positivity) s1.le]
            exact mul_le_mul (inv_anti₀ hD (Dle s ⟨hs.1.le, hs.2.le⟩)) (Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [Q]; linarith) (by linarith)) (Real.rpow_nonneg p.le _) Di.le
          have c : (1 + s) ^ α ≤ 2 ^ α := Real.rpow_le_rpow s2.le (by linarith [hs.2]) ha
          have d : (1 - s) ^ α * (1 - s) ^ (-α) = 1 := by rw [← Real.rpow_add s1]; simp
          have q1 := Real.rpow_pos_of_pos s1 α
          have q2 := Real.rpow_pos_of_pos s2 α
          calc (1 - s ^ 2) ^ α * qp (D + 2 * w) w (1 + α) s ≤ (1 - s ^ 2) ^ α * (D⁻¹ * (2 ^ (-α) * w ^ (-α) * (1 - s) ^ (-α))) := by rw [a]; gcongr
            _ = (1 + s) ^ α * (D⁻¹ * (2 ^ (-α) * w ^ (-α))) * ((1 - s) ^ α * (1 - s) ^ (-α)) := by rw [a]; ring
            _ ≤ _ := by rw [d, mul_one]; gcongr
        refine this.trans ?_
        rw [intervalIntegral.integral_const]
        have : 0 < tw α * (D⁻¹ * w ^ (-α)) := by positivity
        norm_num; nlinarith
    have t2 : avs α (fun s => w ^ 2 * (1 - s ^ 2) * qp (D + 2 * w) w (1 + α + 2) s) ≤ 1 * (D⁻¹ * w ^ (-α)) := by
      obtain ⟨i1, i2⟩ := int_sq hD hw
      have : avs α (fun s => w ^ 2 * (1 - s ^ 2) * qp (D + 2 * w) w (1 + α + 2) s) ≤ ∫ s in (-1:ℝ)..1, w ^ (1 - α) * ((D + 2 * w * (1 - s)) ^ 2)⁻¹ := by
        unfold avs
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (avs_int α1 c2) (i1.const_mul _) fun s hs => ?_
        have s1 : 0 < 1 - s := by linarith [hs.2]
        have s2 : 0 < 1 + s := by linarith [hs.1]
        have p := Qp s ⟨hs.1.le, hs.2.le⟩
        have ss : 0 < 1 - s ^ 2 := by nlinarith
        have a : (1 - s ^ 2) ^ α * (1 - s ^ 2) = (1 - s ^ 2) ^ (α + 1) := by rw [Real.rpow_add ss, Real.rpow_one]
        have b : (1 - s ^ 2) ^ (α + 1) ≤ ((D + 2 * w - 2 * w * s) / w) ^ (α + 1) := Real.rpow_le_rpow ss.le (by rw [le_div_iff₀ hw, Q]; nlinarith) (by linarith)
        rw [Real.div_rpow p.le hw.le] at b
        have c : (D + 2 * w - 2 * w * s) ^ (α + 1) * qp (D + 2 * w) w (1 + α + 2) s = ((D + 2 * w * (1 - s)) ^ 2)⁻¹ := by
          unfold qp; rw [← Real.rpow_add p, ← Q, ← Real.rpow_two, ← Real.rpow_neg p.le]; congr 1; ring
        have d : w ^ (1 - α) = w ^ 2 / w ^ (α + 1) := by rw [← Real.rpow_two, ← Real.rpow_sub hw]; congr 1; ring
        have q0 : 0 ≤ qp (D + 2 * w) w (1 + α + 2) s := Real.rpow_nonneg p.le _
        calc _ = w ^ 2 * (((1 - s ^ 2) ^ α * (1 - s ^ 2)) * qp (D + 2 * w) w (1 + α + 2) s) := by ring
          _ ≤ w ^ 2 * ((D + 2 * w - 2 * w * s) ^ (α + 1) / w ^ (α + 1) * qp (D + 2 * w) w (1 + α + 2) s) := by rw [a]; gcongr
          _ = _ := by rw [d, ← c]; ring
      refine this.trans ?_
      rw [intervalIntegral.integral_const_mul]
      have w1 := Real.rpow_pos_of_pos hw (1 - α)
      calc _ ≤ w ^ (1 - α) * (2 * w * D)⁻¹ := by gcongr
        _ = D⁻¹ * w ^ (-α) / 2 := by rw [show 1 - α = 1 + -α by ring, Real.rpow_add hw, Real.rpow_one]; field_simp
        _ ≤ _ := by have : 0 < D⁻¹ * w ^ (-α) := by positivity
                    linarith
    have q : 0 < D⁻¹ * w ^ (-α) := by positivity
    calc _ ≤ (tw α + 2 * 2 ^ α * 2 ^ (-α) + 1) * (D⁻¹ * w ^ (-α)) := by rw [add_mul]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) q.le

/-- The source at the point itself. -/
lemma EL_dg {α b : ℝ} (hα : -(1 / 2) < α) (hb : 2 ≤ b) : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c * r ^ (-(2 * α)) ≤ EL α (3 + α) (Sz 0 r r b) (r * r) := by
  have α1 : -1 < α := by linarith
  have b0 : 0 < 2 + b := by linarith
  refine ⟨(2 + b) ^ (-(3 + α + 2)) / (α + 2), div_pos (Real.rpow_pos_of_pos b0 _) (by linarith), fun r hr => ?_⟩
  have r0 : 0 < r := by linarith
  set S := Sz 0 r r b
  set w := r * r with hw
  have w1 : 1 ≤ w := by nlinarith
  have w0 : 0 < w := by linarith
  have pos := pos_all (z := r) (r := r) (b := b) (le_refl (0:ℝ)) hb
  have eS : ∀ s, S - 2 * w * s = 2 * w * (1 - s) + b := fun s => by simp only [S, Sz, hw]; ring
  have cE := EL_cont (z := r) (r := r) (le_refl (0:ℝ)) hb (3 + α)
  set δ := w⁻¹ with hδ
  have δ0 : 0 < δ := inv_pos.2 w0
  have δ1 : δ ≤ 1 := inv_le_one_of_one_le₀ w1
  have ii := avs_int α1 cE
  have nn : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 ≤ (1 - s ^ 2) ^ α * (qp S w (3 + α) s + w ^ 2 * (1 - s ^ 2) * qp S w (3 + α + 2) s) := fun s hs =>
    mul_nonneg (Real.rpow_nonneg (one_sub_nn hs) _) (add_nonneg (qp_pos' le_rfl hb _ hs).le (mul_nonneg (mul_nonneg (sq_nonneg _) (one_sub_nn hs)) (qp_pos' le_rfl hb _ hs).le))
  have sub : ∫ s in (1 - δ)..1, (1 - s ^ 2) ^ α * (qp S w (3 + α) s + w ^ 2 * (1 - s ^ 2) * qp S w (3 + α + 2) s) ≤ EL α (3 + α) S w := by
    unfold EL avs
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl ?_ ii
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => nn s ⟨hs.1.le, hs.2⟩)
  have i1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (α + 1)) volume (1 - δ) 1 := (Continuous.rpow_const (by fun_prop) fun s => Or.inr (by linarith)).intervalIntegrable _ _
  have val : ∫ s in (1 - δ)..1, (1 - s) ^ (α + 1) = δ ^ (α + 2) / (α + 2) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ (α + 1)) 1, sub_self, sub_sub_cancel, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    rw [show α + 1 + 1 = α + 2 by ring]
  have low : ∫ s in (1 - δ)..1, w ^ 2 * (2 + b) ^ (-(3 + α + 2)) * (1 - s) ^ (α + 1) ≤ ∫ s in (1 - δ)..1, (1 - s ^ 2) ^ α * (qp S w (3 + α) s + w ^ 2 * (1 - s ^ 2) * qp S w (3 + α + 2) s) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (i1.const_mul _) (ii.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)) fun s hs => ?_
    have hs' : s ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
    have s1 : 0 < 1 - s := by linarith [hs.2]
    have s0 : 0 < s ∨ s ≤ 0 := lt_or_ge _ _
    have s2 : 1 - s ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have ss : 0 < 1 - s ^ 2 := by linarith
    have a : (1 - s ^ 2) ^ α * (1 - s ^ 2) = (1 - s ^ 2) ^ (α + 1) := by rw [Real.rpow_add ss, Real.rpow_one]
    have c : (1 - s) ^ (α + 1) ≤ (1 - s ^ 2) ^ (α + 1) := Real.rpow_le_rpow s1.le s2 (by linarith)
    have d : (2 + b) ^ (-(3 + α + 2)) ≤ qp S w (3 + α + 2) s := by
      refine Real.rpow_le_rpow_of_nonpos (pos s hs') ?_ (by linarith)
      rw [eS]
      have : w * (1 - s) ≤ 1 := by
        calc _ ≤ w * δ := by gcongr; linarith [hs.1]
          _ = 1 := mul_inv_cancel₀ w0.ne'
      linarith
    have p1 := qp_pos' (z := r) (r := r) (b := b) (le_refl (0:ℝ)) hb (3 + α) hs'
    have q0 := Real.rpow_pos_of_pos b0 (-(3 + α + 2))
    have q1 := Real.rpow_pos_of_pos ss α
    have q2 := Real.rpow_pos_of_pos s1 (α + 1)
    calc _ = w ^ 2 * ((1 - s) ^ (α + 1) * (2 + b) ^ (-(3 + α + 2))) := by ring
      _ ≤ w ^ 2 * ((1 - s ^ 2) ^ (α + 1) * qp S w (3 + α + 2) s) := by gcongr
      _ = (1 - s ^ 2) ^ α * (w ^ 2 * (1 - s ^ 2) * qp S w (3 + α + 2) s) := by rw [← a]; ring
      _ ≤ _ := by gcongr; linarith
  refine le_trans (le_of_eq ?_) (low.trans sub)
  rw [intervalIntegral.integral_const_mul, val]
  have : r ^ (-(2 * α)) = w ^ 2 * δ ^ (α + 2) := by
    have e1 : w = r ^ (2:ℝ) := by rw [Real.rpow_two, hw]; ring
    rw [hδ, Real.inv_rpow w0.le, ← Real.rpow_neg w0.le, ← Real.rpow_two w, ← Real.rpow_add w0, e1, ← Real.rpow_mul r0.le]; congr 1; ring
  rw [this]; ring

/-- The distance to `y`. -/
lemma sqv_rh (x y : Site) : sqv (x - y) = rh (fun i => (y i : ℝ)) x + ((x 3 : ℝ) - y 3) ^ 2 := by
  unfold sqv rh
  rw [Fin.sum_univ_castSucc]
  simp only [Pi.sub_apply]; push_cast; rfl

lemma sqv_rs (x y : Site) : sqv (x - y) ≤ 4 * rs x y ^ 2 := by
  unfold sqv
  have : ∀ i, (((x - y) i : ℤ) : ℝ) ^ 2 ≤ rs x y ^ 2 := fun i => by
    have h : (((x - y) i).natAbs : ℝ) ≤ rs x y := (Nat.cast_le.2 (le_nrm (x - y) i)).trans (le_max_right _ _)
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  simp

/-- The comparison function against the size of the covariance. -/
lemma FL_size {α : ℝ} (hα : -(1 / 2) < α) {b : ℝ} (hb : 2 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ x y : Site, 1 ≤ x 3 → 1 ≤ y 3 →
    (x 3 : ℝ) ^ α * (y 3 : ℝ) ^ α * FL α (1 + α) (Sz (rh (fun i => (y i : ℝ)) x) (x 3) (y 3) b) (x 3 * y 3) ≤ C * sizeC α x y := by
  obtain ⟨C, C0, h⟩ := EL_up hα
  set M := Ap α (1 + α) + Bp (1 + α)
  have M0 : 0 < M := add_pos (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  have cc : 1 ≤ 128 + b := by linarith
  have k0 : 0 < (128 + b) ^ |-α| := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨M * (C * (64 * (128 + b) ^ |-α|)), by positivity, fun x y x3 y3 => ?_⟩
  have z1 : (1:ℝ) ≤ x 3 := by exact_mod_cast x3
  have r1 : (1:ℝ) ≤ y 3 := by exact_mod_cast y3
  set z : ℝ := ((x 3 : ℤ) : ℝ)
  set r : ℝ := ((y 3 : ℤ) : ℝ)
  set ρ := rh (fun i => (y i : ℝ)) x
  have ρ0 : 0 ≤ ρ := rh_nn _ _
  set D := ρ + (z - r) ^ 2 + b with hD
  set w := z * r with hw
  have w0 : 0 < w := by positivity
  have D0 : 0 < D := by positivity
  have eS : Sz ρ z r b = D + 2 * w := by rw [hD, hw]; unfold Sz; ring
  have f := (FL_EL (z := z) (r := r) hα ρ0 hb (by linarith : 0 < 1 + α)).2
  rw [eS, ← hw] at f
  have g := h D w D0 w0
  have e1 := rs_sq x y
  have e2 := sqv_rs x y
  have e3 := sqv_rh x y
  have R1 := rs_one x y
  set R := rs x y
  have e4 : sqv (x - y) + b = D := by rw [e3, hD]
  have s0 := sqv_nn (x - y)
  have R2 : R ^ 2 ≤ 64 * D := by linarith
  have R0 : 0 < R := by linarith
  have DR : D ≤ (4 + b) * R ^ 2 := by
    have : b * 1 ≤ b * R ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ R1) (by linarith)
    linarith
  have zr : (z - r) ^ 2 ≤ R ^ 2 := by
    have : (((x - y) 3).natAbs : ℝ) ≤ R := (Nat.cast_le.2 (le_nrm (x - y) 3)).trans (le_max_right _ _)
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs, Pi.sub_apply] at this; push_cast at this; exact this
  have zr' := abs_le.1 (abs_le_of_sq_le_sq zr R0.le)
  set N := max z R * max r R with hN
  have N0 : 0 < N := mul_pos (lt_max_of_lt_right R0) (lt_max_of_lt_right R0)
  have wN : w ≤ N := mul_le_mul (le_max_left _ _) (le_max_left _ _) (by linarith) (by positivity)
  have RN : R ^ 2 ≤ N := by rw [sq]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) R0.le (by positivity)
  have NN : N ≤ 2 * max (R ^ 2) w := by
    have m1 := le_max_left (R ^ 2) w
    have m2 := le_max_right (R ^ 2) w
    rw [hN]
    rcases max_cases z R with a | a <;> rcases max_cases r R with a' | a' <;> rw [a.1, a'.1] <;> nlinarith
  set X := max D w with hX
  have X0 : 0 < X := lt_max_of_lt_left D0
  have c1 : X ≤ (128 + b) * N := max_le (by nlinarith) (by nlinarith)
  have c2 : N ≤ (128 + b) * X := by
    have m1 := le_max_left D w
    have m2 := le_max_right D w
    have : max (R ^ 2) w ≤ 64 * X := max_le (by linarith) (by linarith)
    nlinarith
  have c3 := rpow_cmp X0 N0 cc c1 c2 (-α)
  have c4 : D⁻¹ ≤ 64 * (R ^ 2)⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ D0 (by positivity)]; linarith
  have zα := Real.rpow_pos_of_pos (by linarith : 0 < z) α
  have rα := Real.rpow_pos_of_pos (by linarith : 0 < r) α
  have Nα := Real.rpow_pos_of_pos N0 (-α)
  have Xα := Real.rpow_pos_of_pos X0 (-α)
  have sz : sizeC α x y = (R ^ 2)⁻¹ * (w ^ α * N ^ (-α)) := by
    have : sizeC α x y = (R ^ 2)⁻¹ * (w / N) ^ α := rfl
    rw [this, Real.div_rpow w0.le N0.le, Real.rpow_neg N0.le, div_eq_mul_inv]
  have wα : w ^ α = z ^ α * r ^ α := Real.mul_rpow (by linarith) (by linarith)
  rw [eS, sz, wα]
  calc _ ≤ z ^ α * r ^ α * (M * (C * (D⁻¹ * X ^ (-α)))) := by gcongr; exact f.trans (by gcongr)
    _ ≤ z ^ α * r ^ α * (M * (C * ((64 * (R ^ 2)⁻¹) * ((128 + b) ^ |-α| * N ^ (-α))))) := by gcongr
    _ = _ := by ring

/-- **Lemma 1 of the note, for every `α > -1/2`.** -/
theorem green_bound_all {α : ℝ} (hα : -(1 / 2) < α) : GreenBound α := by
  classical
  obtain ⟨β, τ, K, A, b, C, c, τ0, τ1, K0, b2, C0, c0, H⟩ := barrier hα
  have H := fun a k r => H b a k r le_rfl
  obtain ⟨c1, c10, h1⟩ := EL_dg hα b2
  obtain ⟨M, M0, h2⟩ := FL_size hα b2
  have b0 : 0 < b := by linarith
  have q1 := Real.rpow_pos_of_pos b0 (1 - τ)
  have q2 := Real.rpow_pos_of_pos b0 (-τ)
  set κ := c * (b ^ (1 - τ) * c1)
  have κ0 : 0 < κ := by positivity
  refine ⟨K * b ^ (-τ) * M / κ, fun N x y => ?_⟩
  have x3 := (mem_hf.1 x.2).2
  have y3 := (mem_hf.1 y.2).2
  have r1 : (1:ℝ) ≤ ((y : Site) 3 : ℝ) := by exact_mod_cast y3
  set r : ℝ := ((y : Site) 3 : ℝ) with hr
  have r0 : 0 < r := by linarith
  set Y : Fin 4 → ℝ := fun i => ((y : Site) i : ℝ) with hY
  have rhe : ∀ v : Site, ∑ i, dsp Y v i ^ 2 = rh Y v := fun v => rfl
  have m := max_pr (α := α) (Y := Y) (g := UU α β τ K A b r) (N := N) (s := fun v => if v = y then κ * r ^ (-(2 * α)) else 0)
    (fun v hv => by have := (H (dsp Y v) (v 3) r hv r0.le).2.2.1; rwa [rhe] at this) (fun v => by
      have h := (H (dsp Y v) ((v : Site) 3) r (mem_hf.1 v.2).2 r0.le).2.1
      refine le_trans ?_ h
      rw [rhe]
      have k1 : (1:ℝ) ≤ (v : Site) 3 := by exact_mod_cast (mem_hf.1 v.2).2
      have e0 := EL_nn (z := ((v : Site) 3 : ℝ)) (r := r) (by linarith : -1 < α) (rh_nn Y v) b2 (3 + α)
      have S0 : 0 < Sz (rh Y v) ((v : Site) 3) r b := by have := (Sz_ge (z := ((v : Site) 3 : ℝ)) (r := r) (b := b) (rh_nn Y v)).1; linarith
      have s1 := Real.rpow_pos_of_pos S0 (-(2 + α))
      have s2 := Real.rpow_pos_of_pos S0 (-(2 + α + τ))
      split_ifs with k
      · subst k
        have z0 : rh Y v = 0 := by unfold rh; simp [hY]
        have := h1 r r1
        rw [z0] at s1 s2 ⊢
        rw [← hr] at s1 s2 ⊢
        have : κ * r ^ (-(2 * α)) = c * (b ^ (1 - τ) * (c1 * r ^ (-(2 * α)))) := by simp only [κ]; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ c0.le
        have : b ^ (1 - τ) * (c1 * r ^ (-(2 * α))) ≤ b ^ (1 - τ) * EL α (3 + α) (Sz 0 r r b) (r * r) := by gcongr
        have : 0 ≤ (r ^ 2)⁻¹ * Sz 0 r r b ^ (-(2 + α)) := by positivity
        linarith
      · positivity) x
  rw [Finset.sum_eq_single y (fun v _ hv => by rw [ite_eq_right hv, mul_zero, mul_zero]) fun h => absurd (Finset.mem_univ y) h, ite_eq_left rfl] at m
  have u := (H (dsp Y x) ((x : Site) 3) r x3 r0.le).2.2.2
  rw [rhe] at u
  have hx : hgt α ((x : Site) 3) = ((x : Site) 3 : ℝ) ^ α := by unfold hgt; rw [ite_eq_left x3]
  have hy : hgt α ((y : Site) 3) = r ^ α := by unfold hgt; rw [ite_eq_left y3]
  have x1 : (1:ℝ) ≤ (x : Site) 3 := by exact_mod_cast x3
  have xα := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < (x : Site) 3) α
  have rα := Real.rpow_pos_of_pos r0 α
  have f := h2 x y x3 y3
  rw [hy] at m
  unfold lft at m
  rw [hx] at m
  have rr : r ^ α * (r ^ α * r ^ (-(2 * α))) = 1 := by rw [← Real.rpow_add r0, ← Real.rpow_add r0]; ring_nf; exact Real.rpow_zero r
  rw [div_mul_eq_mul_div, le_div_iff₀ κ0]
  calc greenC α N x y * κ = r ^ α * (greenC α N x y * (r ^ α * (κ * r ^ (-(2 * α))))) := by
        calc _ = greenC α N x y * κ * (r ^ α * (r ^ α * r ^ (-(2 * α)))) := by rw [rr, mul_one]
          _ = _ := by ring
    _ ≤ r ^ α * (((x : Site) 3 : ℝ) ^ α * (K * b ^ (-τ) * FL α (1 + α) (Sz (rh Y x) ((x : Site) 3) r b) ((x : Site) 3 * r))) := by
        refine mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left u xα.le)) rα.le
    _ = K * b ^ (-τ) * (((x : Site) 3 : ℝ) ^ α * r ^ α * FL α (1 + α) (Sz (rh Y x) ((x : Site) 3) r b) ((x : Site) 3 * r)) := by ring
    _ ≤ K * b ^ (-τ) * (M * sizeC α x y) := by gcongr
    _ = _ := by ring

end FlatTriviality
