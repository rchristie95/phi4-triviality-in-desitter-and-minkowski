import RealTime.SoftMassStatement
import RealTime.SoftPm
import RealTime.SoftPn
/-!
# The constant of the mass renormalisation: the proof

`mass_const : MassConst`, the statement of `RealTime/SoftMassStatement.lean`.  Nothing is assumed.
-/
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Soft
open Rg RealTime.Mass RealTime.Heavy

lemma third_nn (x : ℝ) : 0 ≤ x ^ (1 / 3 : ℝ) := by
  rcases le_or_gt 0 x with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)

lemma logScale_third {A : ℝ} (h : 0 < A) : OneThird (logScale A) := ⟨A, A, h, Eventually.of_forall fun a => ⟨le_rfl, le_rfl⟩⟩

lemma LLpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < bx_LL a ^ (1 / 3 : ℝ) := (sm_LL.eventually_gt_atTop 0).mono fun a h => Real.rpow_pos_of_pos h _

/-- `x^{1/3}` near `1`. -/
lemma third_near {r : ℝ} (h1 : 1 / 2 ≤ r) : |(r ^ (1 / 3 : ℝ))⁻¹ - 1| ≤ 2 * |r - 1| := by
  have r0 : 0 < r := by linarith
  have e : (r ^ (1 / 3 : ℝ))⁻¹ = r⁻¹ ^ (1 / 3 : ℝ) := (Real.inv_rpow r0.le _).symm
  have i0 : 0 < r⁻¹ := by positivity
  have k : |r⁻¹ - 1| ≤ 2 * |r - 1| := by
    have : r⁻¹ - 1 = -(r⁻¹ * (r - 1)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos i0]
    have : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ r0 two_pos]; linarith
    gcongr
  refine le_trans ?_ k
  rw [e]
  rcases le_total 1 r⁻¹ with h | h
  · have a1 : 1 ≤ r⁻¹ ^ (1 / 3 : ℝ) := Real.one_le_rpow h (by norm_num)
    have a2 : r⁻¹ ^ (1 / 3 : ℝ) ≤ r⁻¹ := by simpa using Real.rpow_le_rpow_of_exponent_le h (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have a1 : r⁻¹ ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one i0.le h (by norm_num)
    have a2 : r⁻¹ ≤ r⁻¹ ^ (1 / 3 : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_ge i0 h (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- `η(2g)` against `η(g)`. -/
lemma eta_two {g : ℝ} (h : 0 < g) : P.eta (2 * g) ≤ 4 * P.eta g := by
  unfold P.eta
  rw [Real.log_mul two_ne_zero h.ne']
  have a := abs_add_le (Real.log 2) (Real.log g)
  have b : |Real.log 2| ≤ 1 := by rw [abs_of_pos (Real.log_pos one_lt_two)]; linarith [Real.log_two_lt_d9]
  nlinarith [abs_nonneg (Real.log g)]

lemma eta_small {c : ℝ} (h : 0 < c) : ∃ δ > 0, ∀ g, 0 < g → g < δ → P.eta g ≤ c := by
  have t : Tendsto (fun x : ℝ => |x| + |x * Real.log x|) (𝓝 0) (𝓝 0) := (continuous_abs.add Real.continuous_mul_log.abs).tendsto' 0 0 (by simp)
  obtain ⟨δ, d0, H⟩ := Metric.eventually_nhds_iff.1 (t.eventually (gt_mem_nhds h))
  refine ⟨δ, d0, fun g g0 hg => ?_⟩
  have := H (y := g) (by rwa [Real.dist_eq, sub_zero, abs_of_pos g0])
  rw [abs_mul, abs_of_pos g0] at this
  unfold P.eta; linarith

/-- The size of the constant. -/
lemma const_size {g r ρ C K : ℝ} (g0 : 0 < g) (r1 : 1 / 2 ≤ r) (hr : |r - 1| ≤ C * g) (C0 : 0 ≤ C) (K0 : 0 < K) (ρ1 : |ρ - 1| ≤ K * P.eta (2 * g)) (sm : P.eta g ≤ 1 / (8 * K)) :
    |2 * ((g * r ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ / r) / (2 * (9 * g / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) - 1| ≤ (4 * C + 8 * K) * P.eta g := by
  have r0 : 0 < r := by linarith
  have e1 : |ρ - 1| ≤ 4 * K * P.eta g := ρ1.trans (by have := mul_le_mul_of_nonneg_left (eta_two g0) K0.le; linarith)
  have e2 : 4 * K * P.eta g ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left sm (show 0 ≤ 4 * K by positivity)
    rwa [show 4 * K * (1 / (8 * K)) = 1 / 2 by field_simp; norm_num] at this
  have ρ2 : 1 / 2 ≤ ρ := by linarith [(abs_le.1 e1).1]
  have ρ0 : 0 < ρ := by linarith
  have x0 : 0 < (9 * g / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) := by positivity
  have y0 : 0 < r ^ (1 / 3 : ℝ) := by positivity
  have cu : r ^ (1 / 3 : ℝ) * r ^ (1 / 3 : ℝ) * r ^ (1 / 3 : ℝ) = r := by
    rw [← Real.rpow_add r0, ← Real.rpow_add r0]; norm_num
  have e : 2 * ((g * r ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ / r) / (2 * (9 * g / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) = (r ^ (1 / 3 : ℝ))⁻¹ / ρ := by
    rw [show g * r ^ 2 / (8 * Real.pi ^ 2 / 9) = 9 * g / (8 * Real.pi ^ 2) * (r * r) by field_simp, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow r0.le r0.le]
    generalize (9 * g / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) = x at x0 ⊢
    generalize r ^ (1 / 3 : ℝ) = y at cu y0 ⊢
    rw [← cu]; field_simp
  rw [e]
  have k := third_near r1
  have s : (r ^ (1 / 3 : ℝ))⁻¹ / ρ - 1 = ρ⁻¹ * ((r ^ (1 / 3 : ℝ))⁻¹ - 1 - (ρ - 1)) := by field_simp; ring
  rw [s, abs_mul, abs_of_pos (by positivity : 0 < ρ⁻¹)]
  have i : ρ⁻¹ ≤ 2 := by rw [inv_le_comm₀ ρ0 two_pos]; linarith
  have j : |(r ^ (1 / 3 : ℝ))⁻¹ - 1 - (ρ - 1)| ≤ 2 * (C * P.eta g) + 4 * K * P.eta g := by
    refine (abs_sub _ _).trans (add_le_add (k.trans ?_) e1)
    have := mul_le_mul_of_nonneg_left (P.eta_ge g0) C0
    linarith
  calc _ ≤ 2 * (2 * (C * P.eta g) + 4 * K * P.eta g) := mul_le_mul i j (abs_nonneg _) two_pos.le
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The mass law with an explicit mass renormalisation**, unconditionally. -/
theorem mass_const : MassConst := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, ls, Kc, Ct6, p1, Cg0, Kc0, H⟩ := V.familyA crE_crit_a crF_c crF_lim crG_asy
  obtain ⟨l2, p2, R⟩ := sm_run main_parts Nc L q Cp CR Cg Ct
  obtain ⟨l₀, l0, C', S⟩ := Scale.no_exceptional_scales
  obtain ⟨g₁, C₁, p3, M⟩ := all_mass_law
  obtain ⟨δ, δ0, Hδ⟩ := eta_small (show 0 < 1 / (8 * Kc) by positivity)
  refine ⟨min (min (min ls l2) (min l₀ 4)) (min g₁ δ), |C'| + (4 * (2 * Cg) + 8 * Kc), by positivity, fun g g0 hg => ?_⟩
  simp only [lt_min_iff] at hg
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hg
  obtain ⟨uq, M⟩ := M g g0 h5
  refine ⟨uq, fun b hb => ?_⟩
  have g4 : 0 < g / 4 := by positivity
  obtain ⟨r, r0, r1, r2, A⟩ := (S (g / 4) g4 (by linarith)).2 b hb
  have FL := flat_limit g4 hb r0 (Wall.zeta_tend (Gap.phi_transform g4 b) hb A.zeta)
  rw [show 4 * (g / 4) = g by ring] at FL
  obtain ⟨rf, ρ, rf1, rf2, ρ0, ρ1, H⟩ := H g g0 h1.le (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  have rf0 : 0 < rf := by linarith
  -- one scale on the lattice is compared with the tori
  have key : ∀ (r' : ℝ) (Zs : ℝ → ℝ), 0 < r' → AllMassAt g b r' Zs → r' = rf ∧ Tendsto (fun a => Zs a / bx_LL a ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (2 * ((g * rf ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ / rf))) := fun r' Zs r0' AM => by
    obtain ⟨q₁, K⟩ := P.mass_scale g0 h4.le hb rf0 r0' AM
    obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, zl, HM, -⟩ := H (max q₁ 12) (by omega)
    obtain ⟨B, BH⟩ := HM Ct le_rfl
    set F₀ : sm_Fam := { F with Ct := Ct } with hF₀
    obtain ⟨S0, M1, h⟩ := R F₀ e1 e2 e3 e4 e5 e6 rfl (by show F.l ≤ l2; rw [el]; exact h2.le) B
    have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F₀.zs a / F₀.ra a := by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F₀.ra a := by linarith
      positivity
    have G : sh_Geo (F₀.T fun a => 2 * F₀.zs a / F₀.ra a) F₀.pw := sm_geo B z (tendsto_const_nhds.congr' (by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F₀.ra a := by linarith
      unfold sm_Fam.tau; field_simp))
    have t := torLim B (Heavy.N.baseN_of B BH Ct6) S0 (h 1 one_pos).1 (fun a => 2 * F₀.zs a / F₀.ra a) (b := b) eν
    have el' : F₀.l = g := el
    have er' : F₀.r = rf := er
    have ep' : F₀.pw = max q₁ 12 := ep
    rw [el', er'] at t
    rw [ep'] at G
    obtain ⟨k1, k2⟩ := K _ (le_max_left _ _) _ G t
    refine ⟨k1, ?_⟩
    have ra : Tendsto F.ra (𝓝[>] 0) (𝓝 rf) := by have := B.ra; rwa [er'] at this
    have k2 : Tendsto (fun a => F.zs a / F.ra a / Zs a) (𝓝[>] 0) (𝓝 (1 / 2)) := k2
    have := ((zl.div ra rf0.ne').div k2 (by norm_num))
    rw [div_div_eq_mul_div, div_one, mul_comm _ (2 : ℝ)] at this
    refine this.congr' ?_
    filter_upwards [sm_ev B, k2.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), LLpos] with a ⟨a0, l1, r1, r2, z0, G0⟩ kp lp
    have z0 : 0 < F.zs a := z0
    have r1 : 1 / 4 ≤ F.ra a := r1
    have rp : F.ra a ≠ 0 := by linarith
    have zn : Zs a ≠ 0 := fun h => by rw [h, div_zero] at kp; exact lt_irrefl _ kp
    simp only [Pi.div_apply]
    generalize bx_LL a ^ (1 / 3 : ℝ) = x at lp ⊢
    field_simp
  -- the soft family
  obtain ⟨F, -, -, -, -, -, -, -, el, eν, er, ep, zl, -, HF⟩ := H 12 (by norm_num)
  subst el
  obtain ⟨Q⟩ : Nonempty V.Prof := ⟨{ f := fun _ => 0, smooth := contDiff_const, nn := fun _ => le_rfl, le := fun _ => zero_le_one, cpt := HasCompactSupport.zero, Λ := 1, Λ1 := le_rfl }⟩
  obtain ⟨C₂, B, BN⟩ := HF Q
  have ers : F.r = r := strength_eq B BN (F := { F with Ct := C₂ }) hb eν ep.ge A.near.1
  obtain rfl : rf = r := er.symm.trans ers
  set Am := 2 * ((F.l * rf ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ / rf) with hAm
  have A0 : 0 < Am := by positivity
  have T' := logScale_third A0
  obtain ⟨r', Zs, r0', -, AM, MM, LM, BM⟩ := M b hb
  obtain ⟨rfl, kZ⟩ := key r' Zs r0' AM
  have hZ : Tendsto (fun a => logScale Am a / Zs a) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_const_nhds (x := Am)).div kZ A0.ne'
    rw [div_self A0.ne'] at this
    refine this.congr' ?_
    filter_upwards [LLpos] with a h
    simp only [Pi.div_apply]
    show Am / (Zs a / bx_LL a ^ (1 / 3 : ℝ)) = Am * bx_LL a ^ (1 / 3 : ℝ) / Zs a
    rw [div_div_eq_mul_div]
  have ex := BM.exist.2
  have hη : P.eta F.l = F.l * (1 + |Real.log F.l|) := rfl
  have η0 : 0 ≤ P.eta F.l := g0.le.trans (P.eta_ge g0)
  refine ⟨r', Am, r0, ?_, A0, ?_, FL, P.all_to MM.third T' hZ ex AM, P.mass_to MM.third T' hZ ex MM, P.large_to MM.third T' hZ ex LM, BM, ?_, key⟩
  · rw [abs_le]
    have := mul_le_mul_of_nonneg_right (le_abs_self C') g0.le
    have : 0 ≤ (4 * (2 * Cg) + 8 * Kc) * F.l := by positivity
    have : 0 ≤ |C'| * F.l := by positivity
    constructor <;> nlinarith
  · rw [← hη]
    refine (const_size g0 rf1 rf2 (by positivity) Kc0 ρ1 (Hδ _ g0 h6)).trans ?_
    have := mul_nonneg (abs_nonneg C') η0
    linarith
  · refine soft_at g0 hb eν ep.ge HF r0 ers A.near.1 (fun a => mul_nonneg (half_pos A0).le (third_nn _)) ?_ (logScale_third (half_pos A0))
    have ra : Tendsto F.ra (𝓝[>] 0) (𝓝 F.r) := B.ra
    rw [ers] at ra
    set D := (F.l * r' ^ 2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ) / ρ with hD
    have D0 : 0 < D := by positivity
    have := (ra.const_mul (Am / 2)).div zl D0.ne'
    rw [show Am / 2 * r' / D = 1 by rw [hAm]; field_simp] at this
    refine this.congr' ?_
    filter_upwards [LLpos] with a h
    simp only [Pi.div_apply]
    show Am / 2 * F.ra a / (F.zs a / bx_LL a ^ (1 / 3 : ℝ)) = Am / 2 * bx_LL a ^ (1 / 3 : ℝ) * F.ra a / F.zs a
    rw [div_div_eq_mul_div]; ring

/-- **The running coupling of the flow** (internal to the proof; a restatement of `Rg.crG_asy` and `Rg.crG_bt`): along every flow with the bounds `crit_Good`, the reference coupling `ḡ_j`
satisfies `|1/ḡ_j - 1/g - β_L j| ≤ ε j + T_ε`, uniformly in the size of the torus, with `β_L = (9/(8π²)) log L` by definition.  It follows, but is not stated here, that `ḡ_j log(1/a) → 8π²/9` at the scale `L^j ~ 1/a`.  The actual
`g_j` is compared with `ḡ_j` in `crit_Good.g_near`. -/
theorem running_coupling : crit_asy ∧ ∀ L : ℕ, 2 ≤ L → 0 < crit_bt L ∧ Real.log L / crit_bt L = 8 * Real.pi ^ 2 / 9 := ⟨crG_asy, fun _ h => crG_bt h⟩

end RealTime.Soft
