import FixedCoupling.RgSmbA24
/-!
# P4, part 25: continuity in `t`; the bootstrap: `a² Q(s) ≤ C s⁶` on the path, `smb_boot`
-/
open MeasureTheory Filter Topology Finset DSTriviality DSTriviality.PhiFour DSTriviality.Src
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

/-- Second moments of the spins are continuous in `t`. -/
lemma smb_mom_cont (B : sm_Base F) (a : ℝ) (h : F.Site a → ℝ) : Continuous fun t => ∫ φ, (∑ x, h x * φ x) ^ 2 ∂F.mu a t := by
  have hg := B.l0
  have e : (fun t => ∫ φ, (∑ x, h x * φ x) ^ 2 ∂F.mu a t) =
      fun t => avg (fun _ => F.l) (fun x => (F.T 0).mass F.νc a 0 x + 8) (bx_tK ((F.T 0).n a) + t • Matrix.diagonal ((F.T 0).lump a)) fun φ => lin h φ ^ 2 := by
    funext t
    change ∫ φ, lin h φ ^ 2 ∂bx_torP F.l ((F.T 0).mass F.νc a t) = _
    rw [bx_tor_avg F.l ((F.T 0).mass F.νc a t) (t • (F.T 0).lump a), Matrix.diagonal_smul]
    congr 1
    ext x
    unfold bx_Fam.mass bx_Fam.lump
    rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  have ts : Tame fun φ : F.Fld a => lin h φ ^ 2 := tame_npow (lam := fun _ => F.l) (fun _ => hg) (tame_ln _) 2
  exact continuous_iff_continuousAt.2 fun t => (avg_line (fun _ => hg) _ _ ts t).continuousAt

lemma smb_Q_cont (B : sm_Base F) (a : ℝ) (r : ℕ) : Continuous fun t => smb_Q F a t r := by
  classical
  have e : (fun t => smb_Q F a t r) = fun t => (∫ φ, (∑ x, (if x ∈ smb_cu (0 : F.Site a) r then (1 : ℝ) else 0) * φ x) ^ 2 ∂F.mu a t) / (F.ra a * a ^ 2) := by
    funext t
    rw [smb_quad B, smb_ind]
    unfold smb_Q sm_Fam.G2
    simp only [sum_div]
  rw [e]
  exact (smb_mom_cont B a _).div_const _

lemma smb_Q_mono (B : sm_Base F) {a t : ℝ} (r0 : 0 ≤ F.ra a) {r r' : ℕ} (h : r ≤ r') : smb_Q F a t r ≤ smb_Q F a t r' := by
  have G := fun x y => sm_G2_nn B (t := t) r0 x y
  have s : smb_cu (0 : F.Site a) r ⊆ smb_cu 0 r' := fun x hx => smb_cu_mono h hx
  unfold smb_Q
  exact (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg s fun y _ _ => G x y).trans (sum_le_sum_of_subset_of_nonneg s fun x _ _ => sum_nonneg fun y _ => G x y)

/-- `(as)² ≤ 9L² 𝖫^{-0.51}`. -/
lemma smb_as2 {a : ℝ} (Z : smb_Sz F a) : (a * smb_s F a) ^ 2 ≤ 9 * (F.L : ℝ) ^ 2 * bx_LL a ^ (-0.51 : ℝ) := by
  have l0 : 0 < bx_LL a := by linarith [Z.l1]
  have g0 := Z.g0
  have h1 : F.g a ≤ 9 * (bx_LL a)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ l0]; exact Z.g2
  have h2 : F.g a ^ (1 - sh_k) ≤ 9 * bx_LL a ^ (-0.51 : ℝ) := by
    have ek : 1 - sh_k = 0.51 := by unfold sh_k sh_e; norm_num
    rw [ek]
    calc _ ≤ (9 * (bx_LL a)⁻¹) ^ (0.51 : ℝ) := Real.rpow_le_rpow g0.le h1 (by norm_num)
      _ = 9 ^ (0.51 : ℝ) * bx_LL a ^ (-0.51 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow l0.le, Real.rpow_neg l0.le]
      _ ≤ 9 ^ (1 : ℝ) * bx_LL a ^ (-0.51 : ℝ) := by gcongr <;> norm_num
      _ = _ := by rw [Real.rpow_one]
  calc _ ≤ F.L ^ 2 * (9 * bx_LL a ^ (-0.51 : ℝ)) := Z.s1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- `Λ⁻² (1+S) ≤ 1` on the path. -/
lemma smb_path_ev (B : sm_Base F) (K : ℝ) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → (a * smb_s F a) ^ 2 * (1 + F.S a t) ≤ 1 := by
  filter_upwards [smb_sz B, ((tendsto_rpow_atTop (show (0 : ℝ) < 0.01 by norm_num)).comp sm_LL).eventually_ge_atTop (9 * (F.L : ℝ) ^ 2 * (1 + |K|))] with a Z h t ht
  have l1 := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have q1 : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 (by linarith)
  have h1 : 1 + F.S a t ≤ (1 + |K|) * √(bx_LL a) := by
    have := ht.2
    have := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg (bx_LL a))
    nlinarith
  simp only [Function.comp] at h
  calc _ ≤ (9 * (F.L : ℝ) ^ 2 * bx_LL a ^ (-0.51 : ℝ)) * ((1 + |K|) * √(bx_LL a)) := by
        have := sm_S_nn (F := F) a t
        exact mul_le_mul (smb_as2 Z) h1 (by linarith) (by positivity)
    _ = (9 * (F.L : ℝ) ^ 2 * (1 + |K|)) * (bx_LL a ^ (-0.51 : ℝ) * √(bx_LL a)) := by ring
    _ ≤ bx_LL a ^ (0.01 : ℝ) * (bx_LL a ^ (-0.51 : ℝ) * √(bx_LL a)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add l0, ← Real.rpow_add l0]; norm_num

/-- `c Λ⁻¹ ≤ R_b`. -/
lemma smb_Rb_big (B : sm_Base F) {c : ℝ} (c0 : 0 ≤ c) : ∀ᶠ a : ℝ in 𝓝[>] 0, c * (a * smb_s F a) ≤ sm_Rb a := by
  filter_upwards [smb_sz B, ((tendsto_rpow_atTop (show (0 : ℝ) < 0.47 by norm_num)).comp sm_LL).eventually_ge_atTop (9 * (F.L : ℝ) ^ 2 * c ^ 2)] with a Z h
  have l0 : 0 < bx_LL a := by linarith [Z.l1]
  simp only [Function.comp] at h
  unfold sm_Rb sh_Rb2
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow]
  calc _ ≤ c ^ 2 * (9 * (F.L : ℝ) ^ 2 * bx_LL a ^ (-0.51 : ℝ)) := mul_le_mul_of_nonneg_left (smb_as2 Z) (by positivity)
    _ = (9 * (F.L : ℝ) ^ 2 * c ^ 2) * bx_LL a ^ (-0.51 : ℝ) := by ring
    _ ≤ bx_LL a ^ (0.47 : ℝ) * bx_LL a ^ (-0.51 : ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add l0]; congr 1; unfold sh_e; norm_num

/-- **The bootstrap.** On the path the average at the scale `1/Λ` is bounded, the coarse field is typical, and the bound holds at all larger scales. -/
theorem smb_boot (B : sm_Base F) (D : sm_Dict F) (Lx : sm_LPex F) {K : ℝ} (K0 : 0 < K) : ∃ (k C₂ : ℕ) (C₁ C₃ : ℝ), 1 ≤ C₂ ∧ 0 < C₁ ∧ 0 < C₃ ∧ (∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smb_At F a t k) ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    a ^ 2 * smb_Q F a t (smb_s F a) ≤ C₃ * (smb_s F a : ℝ) ^ 6 ∧
    ∀ r : ℕ, C₂ * smb_s F a ≤ r → a * r ≤ 4 → a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 ≤ C₁ * (a ^ 2 * (1 + F.S a t) + 1 / (r : ℝ) ^ 2) := by
  obtain ⟨k, C₂, C₁, c2, c1, hA, hsc⟩ := smb_scale B D Lx
  obtain ⟨C0, C00, hir⟩ := smb_ir0 B
  set C₃ := 2 * C₁ * (C₂ : ℝ) ^ 8 + C0 + 1 with hC3
  have c20 : (1 : ℝ) ≤ C₂ := by exact_mod_cast c2
  have c3 : 0 < C₃ := by positivity
  obtain ⟨M, M1, hty⟩ := smb_typ B D hA (show 0 ≤ 2 * C₃ by positivity) 3
  refine ⟨k, C₂, C₁, C₃, c2, c1, c3, hA, ?_⟩
  filter_upwards [hA, hir, hsc M M1, hty, smb_sz B, smb_path_ev B K, smb_as_ev B (show (0 : ℝ) < 1 / C₂ by positivity)] with a A ir sc ty Z pa as t ht
  have a0 := Z.a0
  have t0 : 0 ≤ t := ht.1.1
  have A0 := A t ht.1
  have s1 := A0.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have s6 : (0 : ℝ) < (smb_s F a : ℝ) ^ 6 := by positivity
  have ra0 : 0 < F.ra a := by linarith [A0.O.r1]
  have path : ∀ τ ∈ Set.Icc 0 t, F.Path K a τ := fun τ hτ => ⟨⟨hτ.1, (mul_le_mul_of_nonneg_left hτ.2 ra0.le).trans ht.1.2⟩, (sm_S_mono B a hτ.2).trans ht.2⟩
  have cs : a * (C₂ * smb_s F a : ℕ) ≤ 4 := by
    push_cast
    have := mul_le_mul_of_nonneg_left as (show (0 : ℝ) ≤ C₂ by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  -- one step
  have step : ∀ τ ∈ Set.Icc 0 t, a ^ 2 * smb_Q F a τ (smb_s F a) ≤ 2 * C₃ * (smb_s F a : ℝ) ^ 6 → a ^ 2 * smb_Q F a τ (smb_s F a) ≤ C₃ * (smb_s F a : ℝ) ^ 6 := fun τ hτ h => by
    have p := path τ hτ
    have h1 := sc τ p.1 (ty τ p.1 h) (C₂ * smb_s F a) le_rfl cs
    have h2 := pa τ p
    have h3 := smb_Q_mono B (t := τ) ra0.le (show smb_s F a ≤ C₂ * smb_s F a from Nat.le_mul_of_pos_left _ c2)
    have q0 : (0 : ℝ) < ((C₂ * smb_s F a : ℕ) : ℝ) := by push_cast; positivity
    rw [div_le_iff₀ (by positivity)] at h1
    calc _ ≤ a ^ 2 * smb_Q F a τ (C₂ * smb_s F a) := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
      _ ≤ _ := h1
      _ = C₁ * (C₂ : ℝ) ^ 8 * (smb_s F a : ℝ) ^ 6 * ((a * smb_s F a) ^ 2 * (1 + F.S a τ) + 1 / (C₂ : ℝ) ^ 2) := by push_cast; field_simp
      _ ≤ C₁ * (C₂ : ℝ) ^ 8 * (smb_s F a : ℝ) ^ 6 * (1 + 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h2 ?_) (by positivity)
          rw [div_le_one (by positivity)]; exact one_le_pow₀ c20
      _ = 2 * C₁ * (C₂ : ℝ) ^ 8 * (smb_s F a : ℝ) ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) s6.le
  have st : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C₃ * (smb_s F a : ℝ) ^ 6 := by
    have h := ir (smb_s F a) s1 (by linarith [Z.hs])
    have a2 : 0 < a ^ 2 := by positivity
    rw [le_div_iff₀ a2] at h
    calc _ ≤ C0 * (smb_s F a : ℝ) ^ 6 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ 2 * C₁ * (C₂ : ℝ) ^ 8 := by positivity
                                              linarith) s6.le
  have main : a ^ 2 * smb_Q F a t (smb_s F a) ≤ C₃ * (smb_s F a : ℝ) ^ 6 := by
    by_contra h
    push Not at h
    have c : ContinuousOn (fun τ => a ^ 2 * smb_Q F a τ (smb_s F a)) (Set.Icc 0 t) := ((smb_Q_cont B a _).const_mul _).continuousOn
    set v := min (a ^ 2 * smb_Q F a t (smb_s F a)) (2 * C₃ * (smb_s F a : ℝ) ^ 6) with hv
    have v1 : C₃ * (smb_s F a : ℝ) ^ 6 < v := lt_min h (by nlinarith [mul_pos c3 s6])
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc t0 c ⟨st.trans v1.le, min_le_left _ _⟩
    dsimp only at e
    have := step τ hτ (by rw [e]; exact min_le_right _ _)
    linarith
  exact ⟨main, sc t ht.1 (ty t ht.1 (main.trans (by nlinarith [mul_pos c3 s6])))⟩
end Rg
