import RealTime.MassMain
import RealTime.HeavyQG
import RealTime.HeavyFam
/-!
# The second moments on the tori for every `τ < 1`

`TorLimH`: `Mass.TorLim` with no lower bound of `τ`.  `all_inputsH`: one field strength and one bound of the coupling for all.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Heavy
open Rg RealTime.Mass

/-- The limit of the second moment on the tori, `-C_t/4 < τ`, `t ≤ 0`. -/
theorem tor_lim {F : sm_Fam} (B : sm_Base F) (BN : N.sm_BaseH F) {a t : ℕ → ℝ} {τ : ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (τ0 : -(F.Ct / 4) < τ) (τ1 : τ < 1)
    (hτ : Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ)) : Tendsto (fun n => F.S (a n) (t n)) atTop (𝓝 (F.r * bx_vv / (2 * (1 - τ)))) := by
  have v := bx_vv_pos
  have ha' := ev_of a0 ha
  have ev := ha'.eventually (sm_ev B)
  have X0 : ∀ᶠ n in atTop, 0 ≤ F.S (a n) (t n) / F.ra (a n) := by
    filter_upwards [ev] with n ⟨_, _, r1, _, _, _⟩
    exact div_nonneg (sm_S_nn _ _) (by linarith)
  have u : Tendsto (fun n => 2 * (1 - F.tau (a n) (t n))) atTop (𝓝 (2 * (1 - τ))) := (hτ.const_sub 1).const_mul 2
  have key : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, |2 * (1 - F.tau (a n) (t n)) * (F.S (a n) (t n) / F.ra (a n)) - bx_vv| ≤ ε n * (1 + F.S (a n) (t n) / F.ra (a n)) := by
    obtain ⟨K', hS⟩ := smb_S0 B
    have D := sma_dict B
    obtain ⟨C, hC⟩ := N.sm_eqN B D BN one_pos (smb_propD B D (sma_LPex B) one_pos) (sma_cdec B 1) hS
    refine ⟨fun n => |C| * (smb_y (a n))⁻¹, by simpa using ((tendsto_inv_atTop_zero.comp (y_top.comp ha')).const_mul |C|), ?_⟩
    filter_upwards [ev, ha'.eventually hC, hτ.eventually (lt_mem_nhds τ0), X0] with n ⟨_, l1, r1, r2, z0, G0⟩ k h x0
    have rg : N.RngH F (a n) (t n) := ⟨t0 n, by
      unfold sm_Fam.tau at h
      rw [lt_div_iff₀ (by linarith)] at h; linarith⟩
    have y0 : 0 ≤ |C| * (smb_y (a n))⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.2 (Real.rpow_nonneg (by linarith) _))
    calc _ ≤ C * (smb_y (a n))⁻¹ := k _ rg
      _ ≤ |C| * (smb_y (a n))⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.2 (Real.rpow_nonneg (by linarith) _))
      _ ≤ _ := le_mul_of_one_le_right y0 (by linarith)
  obtain ⟨ε, e0, hε⟩ := key
  have L := (B.ra.comp ha').mul (lim_of v (by linarith : 0 < 2 * (1 - τ)) X0 u e0 hε)
  rw [← mul_div_assoc] at L
  refine L.congr' ?_
  filter_upwards [ev] with n ⟨_, _, r1, _, _, _⟩
  have : F.ra (a n) ≠ 0 := by linarith
  simp only [Function.comp_apply]; field_simp

/-- What is used of the second moments on a family of tori: `Mass.TorLim`, and the limits for `t ≤ 0` with no lower bound of `τ`. -/
structure TorLimH (T : bx_Fam) (l b r : ℝ) : Prop where
  base : TorLim T l b r
  lim : ∀ (a t : ℕ → ℝ) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → τ < 1 → Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) →
    Tendsto (fun n => (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ))))
  two : ∀ (h : C(S4, ℝ)) (G H : R5 → ℝ) (a t : ℕ → ℝ) (τ : ℝ), ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) → (∀ p : S4, H p = -sphLap G p + 2 * (1 - τ) * G p) →
    (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) →
    Tendsto (fun n => ∫ φ, (T.sys l (2 * b - 8) (a n) (t n)).fld h φ ^ 2 ∂(T.sys l (2 * b - 8) (a n) (t n)).P) atTop (𝓝 (r * ∫ p : S4, G p * h p ∂area))

/-- **The tori of the flow**, for every `τ < 1`: the lump may have any size. -/
theorem torLimH {F : sm_Fam} (Ct6 : 6 ≤ F.Ct) (HB : ∀ C₁, F.Ct ≤ C₁ → sm_Base { F with Ct := C₁ } ∧ N.sm_BaseH { F with Ct := C₁ }) (H0 : sm_S0 F) (A : sm_Av F 1) (t1 : ℝ → ℝ) {b : ℝ} (hν : F.νc = 2 * b - 8) :
    TorLimH (F.T t1) F.l b F.r := by
  obtain ⟨B, BH⟩ := HB F.Ct le_rfl
  have hSS : ∀ a t, ((F.T t1).sys F.l (2 * b - 8) a t).S = F.S a t := fun a t => by rw [← hν]; rfl
  refine ⟨torLim B (N.baseN_of B BH Ct6) H0 A t1 hν, fun a t τ a0 ha t0 τ1 hτ => ?_, fun h G H a t τ hG hH eh e a0 ha t0 hτ => ?_⟩
  · simp only [hSS]
    obtain ⟨B', BH'⟩ := HB (F.Ct + 4 * |τ| + 1) (by have := abs_nonneg τ; linarith)
    exact tor_lim B' BH' a0 ha t0 (show -((F.Ct + 4 * |τ| + 1) / 4) < τ by linarith [neg_abs_le τ]) τ1 hτ
  · obtain ⟨B', BH'⟩ := HB (F.Ct + 4 * |τ| + 1) (by have := abs_nonneg τ; linarith)
    have k := N.tor_two B' BH' hG hH (τ := τ) (fun p => by rw [e p]; ring) a0 ha t0 (show -((F.Ct + 4 * |τ| + 1) / 4) < τ by linarith [neg_abs_le τ]) hτ
    have ei : ∫ p : S4, H p * G p ∂area = ∫ p : S4, G p * h p ∂area := integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [eh p, mul_comm])
    rw [ei] at k
    refine k.congr fun n => ?_
    rw [← hν]
    exact smc_int (F := F) _ _ fun ω => by
      have := smc_fld F (a n) (t n) h eh ω
      exact congrArg (· ^ 2) this.symm

/-- **One field strength for everything**, with tori of arbitrarily large side for all `τ`.  The bound `ls` of the coupling does not depend on `τ`. -/
theorem all_inputsH : ∃ ls Cr : ℝ, 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∀ b, Critical (phiSpin (l / 4) b) 1 →
    ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ sh_InputsAt l b r (sm_cg r) ∧ (∃ T : bx_Fam, bx_Geo T 12 ∧ (∀ a z, T.u a z = 1) ∧ TorNeg T l b (r * bx_vv / 2)) ∧
      ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLimH T l b r := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, l1, Ct6, p1, H⟩ := N.sm_familyH crE_crit_a crF_c crF_lim crG_asy
  obtain ⟨l2, p2, R⟩ := sm_run main_parts Nc L q Cp CR Cg Ct
  refine ⟨min l1 l2, 2 * Cg, lt_min p1 p2, fun l l0 hl b hb => ?_⟩
  obtain ⟨r, r0, r1, H⟩ := H l l0 (hl.trans (min_le_left _ _)) (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  have geo : ∀ F : sm_Fam, sm_Base F → sh_Geo (F.T fun a => 2 * F.zs a / F.ra a) F.pw := fun F B => by
    have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F.zs a / F.ra a := by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F.ra a := by linarith
      positivity
    exact sm_geo B z (tendsto_const_nhds.congr' (by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F.ra a := by linarith
      unfold sm_Fam.tau; field_simp))
  refine ⟨r, by linarith, r1, fun K hK => ⟨10, fun pw hpw => ?_⟩, ?_, fun q₀ => ?_⟩
  · obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, HB⟩ := H pw hpw
    obtain ⟨B, -⟩ : sm_Base F ∧ _ := HB F.Ct e7.ge
    obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
    have := sm_facts B hK S0 (h K hK).1 (h K hK).2 M1
    rwa [el, eν, er, ep] at this
  · obtain ⟨F, -, -, -, -, -, -, e7, el, eν, er, ep, HB⟩ := H 12 (by norm_num)
    obtain ⟨B, BH⟩ : sm_Base F ∧ N.sm_BaseH F := HB F.Ct e7.ge
    have G := geo F B
    rw [ep] at G
    have t := tor_neg B (N.baseN_of B BH (by rw [e7]; exact Ct6)) (fun a => 2 * F.zs a / F.ra a) eν
    rw [el, er] at t
    exact ⟨_, G.tobx_Geo, fun _ _ => rfl, t⟩
  · obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, HB⟩ := H (max q₀ 12) (by omega)
    obtain ⟨B, -⟩ : sm_Base F ∧ _ := HB F.Ct e7.ge
    obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
    have G := geo F B
    rw [ep] at G
    have t := torLimH (by rw [e7]; exact Ct6) (by rw [e7]; exact HB) S0 (h 1 one_pos).1 (fun a => 2 * F.zs a / F.ra a) eν
    rw [el, er] at t
    exact ⟨_, _, le_max_left _ _, le_max_right _ _, G, t⟩
end RealTime.Heavy
