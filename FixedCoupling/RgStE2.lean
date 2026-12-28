import FixedCoupling.RgStE1
/-!
# Package 5, file 2: 5a, 5b
* `stE_mom`: `mom_lemma3_large` for blocks of type `st_Blk`. * `stE_W`: the noise factor of the majorant; `stE_W_bd`: its integral.
* `stE_Sup_le`: `Sup q r Y φ ζ ≤ 𝒢^(2q)(Y,φ) W_(2q+1,r)(Y,ζ)` pointwise.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {L N j : ℕ} [NeZero L]
theorem stE_bk_cor (hj : j ≤ N) (b : st_Blk L N j) : st_bk j (st_cor b) = b := by
  funext i; apply ZMod.val_injective
  have hR : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have h1 : L ^ j * (b i).val < L ^ N := by
    calc L ^ j * (b i).val < L ^ j * L ^ (N - j) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hR
      _ = L ^ N := by rw [← pow_add]; congr 1; omega
  have h2 : ((st_cor b i : ZMod (L ^ N))).val = L ^ j * (b i).val := by
    have : st_cor b i = ((L ^ j * (b i).val : ℕ) : ZMod (L ^ N)) := by simp [st_cor, mom_pr, st_co]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  rw [st_bk_val hj, h2, Nat.mul_div_cancel_left _ hR]
theorem stE_cor_inj (hj : j ≤ N) : Function.Injective (st_cor : st_Blk L N j → _) := fun b b' h => by
  rw [← stE_bk_cor hj b, h, stE_bk_cor hj]
theorem stE_nb_box (b : st_Blk L N j) :
    (mom_box (st_cor b) (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ)) : Set (norm_Site 4 (L ^ N))) = st_nb 16 b := by
  ext x; have := st_mom_box 16 b x; norm_num at this ⊢; exact this
theorem stE_bl_nb (k : ℕ) (b : st_Blk L N j) : (st_bl b : Set (norm_Site 4 (L ^ N))) ⊆ st_nb k b := by
  intro x hx
  have h1 : x ∈ sob_cube (L ^ N) (st_co b) (L ^ j) := by
    have : x ∈ st_bl b := hx
    simpa [st_bl, sob_bl] using this
  obtain ⟨n, hn, rfl⟩ := h1
  refine ⟨n, fun i => ?_, rfl⟩
  have h1 := hn i
  have h2 : (0 : ℤ) ≤ (k : ℤ) * (L : ℤ) ^ j := by positivity
  simp only [sob_sh]; push_cast at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2]
end

theorem stE_mom (P Nc : ℕ) (hNc : 2 * P + 15 ≤ 2 * Nc) (τ₀ : ℝ) : ∃ L₀ : ℕ, ∀ E : st_Env, E.Ok → E.q.P = P → E.Nc = Nc → L₀ ≤ E.L →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ (Y : Finset E.Bk), ∀ i ∈ ({E.j, E.j + 1} : Set ℕ),
      Integrable (fun ζ => Real.exp (τ * ∑ b ∈ Y, E.nz i b (WithLp.ofLp ζ) ^ 2)) (st_P E.Γ) ∧
        ∫ ζ, Real.exp (τ * ∑ b ∈ Y, E.nz i b (WithLp.ofLp ζ) ^ 2) ∂(st_P E.Γ) ≤ 2 ^ Y.card := by
  classical
  obtain ⟨L₀, H⟩ := mom_lemma3_large (cov_cut_f0 (show 2 ≤ Nc by omega)) (cov_f0_zero Nc) P hNc τ₀
  refine ⟨L₀, ?_⟩
  rintro E hE rfl rfl hL τ hτ hτ₀ Y i hi
  have hj := (stE_j hE).le
  have hinj := stE_cor_inj (L := E.L) (N := E.N) (j := E.j) (by omega)
  obtain ⟨h1, h2⟩ := H E.L E.N E.j E.j E.σ E.aD E.a E.T 1 hE.sc hL E.q.l₀ τ hE.l0 hτ hτ₀ (Y.image st_cor)
    (by intro x hx; obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hx); exact st_cor_grid b)
    (fun s => (mom_box s (-16 * (E.L ^ E.j : ℕ)) (17 * (E.L ^ E.j : ℕ)) : Set _)) (fun _ _ => le_rfl) i hi
  rw [card_image_of_injective _ hinj] at h2
  simp only [sum_image (fun x _ y _ h => hinj h), stE_nb_box] at h1 h2
  exact ⟨h1, h2⟩

namespace st_Env
variable (E : st_Env)
/-- The noise factor of the majorant. -/
noncomputable def _root_.Rg.stE_W (q r : ℝ) (Y : Finset E.Bk) (ζ : E.Fld) : ℝ :=
  ∏ b ∈ Y, (Real.exp (q * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ r * (1 + E.nz (E.j + 1) b ζ) ^ r)
end st_Env
theorem stE_nz_nn (E : st_Env) (i : ℕ) (b : E.Bk) (ζ : E.Fld) : 0 ≤ E.nz i b ζ := apply_nonneg _ _
theorem stE_W_eq (E : st_Env) (q r : ℝ) (Y : Finset E.Bk) (ζ : E.Fld) : stE_W E q r Y ζ = Real.exp (q * ∑ b ∈ Y, E.nz E.j b ζ ^ 2) *
    mom_pw (fun b : E.Bk => mom_nrm E.q.P E.q.l₀ E.L E.j (st_nb 16 b)) (fun b => mom_nrm E.q.P E.q.l₀ E.L (E.j + 1) (st_nb 16 b)) r r Y ζ := by
  rw [mul_sum, Real.exp_sum, mom_pw, ← prod_mul_distrib]
  exact prod_congr rfl fun b _ => mul_assoc _ _ _
theorem stE_W_nn (E : st_Env) (q r : ℝ) (Y : Finset E.Bk) (ζ : E.Fld) : 0 ≤ stE_W E q r Y ζ :=
  prod_nonneg fun b _ => by
    have := stE_nz_nn E E.j b ζ; have := stE_nz_nn E (E.j + 1) b ζ
    positivity
theorem stE_W_cont (E : st_Env) (q r : ℝ) (Y : Finset E.Bk) :
    Continuous fun ζ : EuclideanSpace ℝ E.Site => stE_W E q r Y (WithLp.ofLp ζ) := by
  have h : ∀ i b, Continuous fun ζ : EuclideanSpace ℝ E.Site => E.nz i b (WithLp.ofLp ζ) := fun i b => mom_cont _
  have h3 : ∀ i b, Continuous fun ζ : EuclideanSpace ℝ E.Site => (1 + E.nz i b (WithLp.ofLp ζ)) ^ r := fun i b =>
    (continuous_const.add (h i b)).rpow_const fun ζ => Or.inl
      (by linarith [stE_nz_nn E i b (WithLp.ofLp ζ)] : (0:ℝ) < 1 + E.nz i b (WithLp.ofLp ζ)).ne'
  exact continuous_finsetProd _ fun b _ => ((Real.continuous_exp.comp (continuous_const.mul ((h _ b).pow 2))).mul (h3 _ b)).mul (h3 _ b)

theorem stE_W_bd (P Nc : ℕ) (hNc : 2 * P + 15 ≤ 2 * Nc) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : ∃ L₀ : ℕ, ∀ E : st_Env, E.Ok → E.q.P = P →
    E.Nc = Nc → L₀ ≤ E.L → ∀ (Y : Finset E.Bk),
      ∫⁻ ζ, ENNReal.ofReal (stE_W E q r Y (WithLp.ofLp ζ)) ∂(st_P E.Γ) ≤ ENNReal.ofReal ((2 * Real.exp (r ^ 2 / 4 + r ^ 2 / 4)) ^ Y.card) := by
  obtain ⟨L₀, H⟩ := stE_mom P Nc hNc (2 * (q + 1))
  refine ⟨L₀, fun E hE hP hN hL Y => ?_⟩
  obtain ⟨h1, h1'⟩ := H E hE hP hN hL (2 * (q + 1)) (by linarith) le_rfl Y E.j (Or.inl rfl)
  obtain ⟨h2, h2'⟩ := H E hE hP hN hL 2 (by norm_num) (by linarith) Y (E.j + 1) (Or.inr rfl)
  have h := mom_sup_core (st_P E.Γ) (fun b : E.Bk => mom_nrm E.q.P E.q.l₀ E.L E.j (st_nb 16 b))
    (fun b => mom_nrm E.q.P E.q.l₀ E.L (E.j + 1) (st_nb 16 b)) hr hr Y (τ := q) zero_le_one
    (fun (_ : Unit) ζ => Real.exp (q * ∑ b ∈ Y, E.nz E.j b ζ ^ 2)) (fun _ ζ => (one_mul _).ge) h1 h1' h2 h2'
  rw [mul_one] at h
  refine le_trans (lintegral_mono fun ζ => ?_) h
  rw [stE_W_eq]
  exact le_iSup (fun _ : Unit => ENNReal.ofReal _) ()
theorem stE_W_int (P Nc : ℕ) (hNc : 2 * P + 15 ≤ 2 * Nc) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : ∃ L₀ : ℕ, ∀ E : st_Env, E.Ok → E.q.P = P →
    E.Nc = Nc → L₀ ≤ E.L → ∀ (Y : Finset E.Bk), Integrable (fun ζ => stE_W E q r Y (WithLp.ofLp ζ)) (st_P E.Γ) := by
  obtain ⟨L₀, H⟩ := stE_W_bd P Nc hNc hq hr
  refine ⟨L₀, fun E hE hP hN hL Y => ⟨(stE_W_cont E q r Y).aestronglyMeasurable, ?_⟩⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ζ => stE_W_nn E q r Y _)]
  exact (H E hE hP hN hL Y).trans_lt ENNReal.ofReal_lt_top

/-- **5b.** -/
theorem st_5b : Spec5b := fun q r hq hr => stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨L₀, H⟩ := stE_W_bd P Nc hNc hq hr
  refine ⟨2 * Real.exp (r ^ 2 / 4 + r ^ 2 / 4), ?_, L₀, fun _ _ => 1, fun _ _ => one_pos, fun E hE h1 h2 _ _ hL _ Y => H E hE h1 h2 hL Y⟩
  linarith [Real.one_le_exp (x := r ^ 2 / 4 + r ^ 2 / 4) (by positivity)]

theorem stE_R_one (E : st_Env) (q : ℝ) (Y : Finset E.Bk) (f : E.Bk → E.Fld) : ∏ b ∈ Y, E.R true q {b} (f b) =
    norm_cG E.q.κ (E.H true) (E.H false) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P st_bl (st_nb 16) st_cht q Y f := by
  rw [mom_cG_prod]
  refine prod_congr rfl fun b _ => ?_
  change st_RcG E.q E.g q {b} (f b) = _
  simp only [st_RcG, norm_cG, norm_H, norm_Gt, sum_singleton]; rfl

theorem stE_Sup_le {E : st_Env} (hE : E.Ok) (hs : E.q.κ * ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1) {q : ℝ} (r : ℝ) (hq : 1 ≤ q)
    (Y : Finset E.Bk) (φ ζ : E.Fld) :
    E.Sup q r Y φ ζ ≤ ENNReal.ofReal (E.R true (2 * q) Y φ * stE_W E (2 * q + 1) r Y ζ) := by
  refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  have h1 := mom_cG_shift hE.κ0.le (stE_H_ne hE false) (E.H true) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P hs st_bl (st_nb 16) (stE_bl_nb 16) st_cht Y hq φ ζ
    (fun b => (t b : ℝ)) (fun b => (t b).2)
  have e : ∏ b ∈ Y, (E.R true q {b} (φ + (t b : ℝ) • ζ) * Real.exp (q * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ r * (1 + E.nz (E.j + 1) b ζ) ^ r) =
      (∏ b ∈ Y, E.R true q {b} (φ + (t b : ℝ) • ζ)) * stE_W E q r Y ζ := by
    rw [stE_W, ← prod_mul_distrib]; exact prod_congr rfl fun b _ => by ring
  rw [e, stE_R_one E q Y fun b => φ + (t b : ℝ) • ζ]
  refine (mul_le_mul_of_nonneg_right h1 (stE_W_nn E q r Y ζ)).trans (le_of_eq ?_)
  rw [stE_W_eq, stE_W_eq, mul_assoc]
  change st_RcG E.q E.g (2 * q) Y φ * _ = st_RcG E.q E.g (2 * q) Y φ * _
  congr 1
  rw [← mul_assoc, show (2 * q + 1) * ∑ b ∈ Y, E.nz E.j b ζ ^ 2 = (q + 1) * ∑ b ∈ Y, E.nz E.j b ζ ^ 2 + q * ∑ b ∈ Y, E.nz E.j b ζ ^ 2 by ring, Real.exp_add]
  rfl

/-- **5a.** -/
theorem st_5a : Spec5a := fun q r hq hr => stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨L₀, H⟩ := stE_W_bd P Nc hNc (show 0 ≤ 2 * q + 1 by linarith) hr
  obtain ⟨gs, hgs, Hg⟩ := stE_small k₀ κ hκ.le
  refine ⟨2 * Real.exp (r ^ 2 / 4 + r ^ 2 / 4), ?_, L₀, fun _ l => gs l, fun _ l => hgs l, ?_⟩
  · linarith [Real.one_le_exp (x := r ^ 2 / 4 + r ^ 2 / 4) (by positivity)]
  intro E hE h1 h2 h3 h4 hL hg Y φ
  have hs := (Hg E hE h3 hg).1
  rw [← h4] at hs
  have hR : 0 ≤ E.R true (2 * q) Y φ := (stE_RcG_pos _ _ _ _ _).le
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (E.R true (2 * q) Y φ) * ENNReal.ofReal (stE_W E (2 * q + 1) r Y (WithLp.ofLp ζ)) ∂(st_P E.Γ) :=
        lintegral_mono fun ζ => (stE_Sup_le hE hs r hq Y φ _).trans_eq (ENNReal.ofReal_mul hR)
    _ = ENNReal.ofReal (E.R true (2 * q) Y φ) * ∫⁻ ζ, ENNReal.ofReal (stE_W E (2 * q + 1) r Y (WithLp.ofLp ζ)) ∂(st_P E.Γ) :=
        lintegral_const_mul _ (stE_W_cont E _ r Y).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (E.R true (2 * q) Y φ) * ENNReal.ofReal ((2 * Real.exp (r ^ 2 / 4 + r ^ 2 / 4)) ^ Y.card) := by gcongr; exact H E hE h1 h2 hL Y
    _ = ENNReal.ofReal ((2 * Real.exp (r ^ 2 / 4 + r ^ 2 / 4)) ^ Y.card * E.R true (2 * q) Y φ) := by rw [← ENNReal.ofReal_mul hR, mul_comm]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact stE_RcG_mono hE.κ0.le E.g (by linarith) (by linarith) Y φ
end Rg
