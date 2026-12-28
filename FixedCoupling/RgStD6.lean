import FixedCoupling.RgStD8c
/-!
# Package 4, part 14: 4f
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-- The inverse of `1 + W` for small `W`. -/
theorem stD_T_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : Seminorm ℝ F) {W : F → ℂ} (hW : ContDiff ℝ ∞ W) (φ : F)
    (h : norm_T p W φ ≤ ENNReal.ofReal (1 / 2)) :
    1 + W φ ≠ 0 ∧ ContDiffAt ℝ ∞ (fun y => (1 + W y)⁻¹) φ ∧ norm_T p (fun y => (1 + W y)⁻¹) φ ≤ ENNReal.ofReal 2 := by
  have h0 : ‖W φ‖ ≤ 1 / 2 := by
    have := (norm_enorm_le_T p W φ).trans h
    rw [← ofReal_norm] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
  have hne : 1 + W φ ≠ 0 := fun h1 => by
    have : W φ = -1 := by linear_combination h1
    rw [this] at h0; norm_num at h0
  have hG : ContDiffAt ℝ ∞ (fun y => (1 + W y)⁻¹) φ := (contDiff_const.add hW).contDiffAt.inv hne
  refine ⟨hne, hG, ?_⟩
  set G := fun y => (1 + W y)⁻¹ with hGd
  set W' := fun y => W y - W φ with hW'
  have sW' : ContDiff ℝ ∞ W' := hW.sub contDiff_const
  -- the part without value at the point
  have aW0 : norm_A p W' 0 φ = 0 := by rw [norm_A_zero]; simp [hW']
  have aW : ∀ n, norm_A p W' (n + 1) φ = norm_A p W (n + 1) φ := fun n => by
    have : iteratedFDeriv ℝ (n + 1) W' φ = iteratedFDeriv ℝ (n + 1) W φ := by
      have : W' = W - fun _ => W φ := rfl
      rw [this, iteratedFDeriv_sub_apply (hW.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
    unfold norm_A norm_D; rw [this]
  have eq : (fun y => (1 + W φ) * G y) =ᶠ[𝓝 φ] fun y => 1 - W' y * G y := by
    have : ∀ᶠ y in 𝓝 φ, 1 + W y ≠ 0 := (continuous_const.add hW.continuous).continuousAt.eventually_ne hne
    filter_upwards [this] with y hy
    simp only [hGd, hW']; field_simp; ring
  set a : ℕ → ℝ≥0∞ := fun n => norm_A p G n φ with ha
  set e : ℝ≥0∞ := ‖1 + W φ‖ₑ with he
  have e0 : e ≠ 0 := by simpa [he] using hne
  have et : e ≠ ⊤ := eNorm_ne_top
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  have mulA : ∀ n, norm_A p (fun y => W' y * G y) n φ ≤ ∑ ij ∈ antidiagonal n, norm_A p W' ij.1 φ * a ij.2 := fun n => by
    obtain ⟨G', b, b'⟩ := st_germ_cut n (hG.of_le (hi n))
    have h1 : norm_A p (fun y => W' y * G y) n φ = norm_A p (fun y => W' y * G' y) n φ :=
      st_germ_A p (by filter_upwards [b'] with y hy; rw [hy]) n
    rw [h1]
    refine (norm_A_mul_le p (sW'.of_le (hi n)) b φ).trans (le_of_eq (sum_congr rfl fun ij _ => ?_))
    rw [st_germ_A p b' ij.2]
  have cA : ∀ n, e * a n = norm_A p (fun y => (1 + W φ) * G y) n φ := fun n => by
    unfold a norm_A norm_D
    have : iteratedFDeriv ℝ n (fun y => (1 + W φ) * G y) φ = (1 + W φ) • iteratedFDeriv ℝ n G φ :=
      iteratedFDeriv_const_smul_apply (f := G) (a := 1 + W φ) (hG.of_le (hi n))
    rw [this, mul_left_comm]; congr 1
    simp only [smul_apply, eNorm_smul]
    simp only [ENNReal.mul_iSup]; rfl
  have step : ∀ n, e * a n ≤ (if n = 0 then 1 else 0) + ∑ ij ∈ antidiagonal n, norm_A p W' ij.1 φ * a ij.2 := fun n => by
    rw [cA, st_germ_A p eq]
    cases n with
    | zero =>
      rw [norm_A_zero]; simp [hW']
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), zero_add]
      refine le_trans (le_of_eq ?_) (mulA (n + 1))
      have : iteratedFDeriv ℝ (n + 1) (fun y => 1 - W' y * G y) φ = -iteratedFDeriv ℝ (n + 1) (fun y => W' y * G y) φ := by
        have : (fun y => 1 - W' y * G y) = (fun _ => (1:ℂ)) - fun y => W' y * G y := rfl
        rw [this, iteratedFDeriv_sub_apply contDiffAt_const ((sW'.contDiffAt.mul hG).of_le (hi _)), iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
        simp
      unfold norm_A norm_D; rw [this]; simp
  have TW : ∑' n, norm_A p W' n φ + ‖W φ‖ₑ ≤ ENNReal.ofReal (1 / 2) := by
    refine le_trans (le_of_eq ?_) h
    rw [norm_T_eq_add, tsum_eq_zero_add' CompleteLattice.summable, aW0, zero_add, add_comm]
    simp only [aW]
  have tW : ∑' n, norm_A p W' n φ ≤ ENNReal.ofReal (1 / 2) := le_self_add.trans TW
  have fin : ∀ n, a n ≠ ⊤ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h1 := step n
      rw [hn, ENNReal.mul_top e0, top_le_iff] at h1
      refine absurd h1 (ENNReal.add_ne_top.2 ⟨by split_ifs <;> simp, ENNReal.sum_ne_top.2 fun ij hij => ?_⟩)
      rcases Nat.eq_zero_or_pos ij.1 with h2 | h2
      · rw [h2, aW0, zero_mul]; exact ENNReal.zero_ne_top
      · rw [HasAntidiagonal.mem_antidiagonal] at hij
        exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_tsum _ ij.1).trans tW)) (ih _ (by omega))
  -- partial sums
  have S : ∀ n, ∑ k ∈ range n, a k ≤ ENNReal.ofReal 2 := fun n => by
    set s := ∑ k ∈ range n, a k with hs
    have sf : s ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => fin k
    have h1 : e * s ≤ 1 + (∑' n, norm_A p W' n φ) * s := by
      calc e * s = ∑ k ∈ range n, e * a k := mul_sum _ _ _
        _ ≤ ∑ k ∈ range n, ((if k = 0 then 1 else 0) + ∑ ij ∈ antidiagonal k, norm_A p W' ij.1 φ * a ij.2) := sum_le_sum fun k _ => step k
        _ ≤ 1 + (∑ i ∈ range n, norm_A p W' i φ) * s := by
          rw [sum_add_distrib]
          refine add_le_add ?_ ?_
          · rw [sum_ite_eq']; split_ifs <;> simp
          · rw [hs, sum_mul_sum, ← sum_product']
            set P := (range n ×ˢ range n).filter fun x => x.1 + x.2 ∈ range n with hP
            have h2 := sum_fiberwise_of_maps_to (s := P) (t := range n) (g := fun x => x.1 + x.2) (fun x hx => (mem_filter.1 hx).2) (fun x => norm_A p W' x.1 φ * a x.2)
            refine le_trans (le_of_eq ?_) (h2.le.trans (sum_le_sum_of_subset (filter_subset _ _)))
            refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
            ext x
            simp only [hP, mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal] at hk ⊢
            omega
        _ ≤ _ := by gcongr; exact sum_le_tsum _
    set t := (∑' n, norm_A p W' n φ) with ht
    have tf : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top tW
    have r1 : t.toReal + ‖W φ‖ ≤ 1 / 2 := by
      have := ENNReal.toReal_le_of_le_ofReal (by norm_num) TW
      rwa [ENNReal.toReal_add tf eNorm_ne_top, toReal_eNorm] at this
    have r2 : ‖1 + W φ‖ * s.toReal ≤ 1 + t.toReal * s.toReal := by
      have := ENNReal.toReal_mono (by finiteness) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_mul, he, toReal_eNorm, ENNReal.toReal_one] at this
    have r3 : 1 - ‖W φ‖ ≤ ‖1 + W φ‖ := by
      have := norm_sub_norm_le (1:ℂ) (-W φ)
      simpa using this
    have s0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal sf]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  rw [norm_T, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le S

section
variable {E : st_Env}
theorem stD_nv_T' (hE : E.Ok) (hK : stD_KS E.q (E.c * (1 + E.B)) * E.g ^ (1 / 100 : ℝ) ≤ 1) {A : E.Pot} (hA : E.Gd E.c A) : E.nv true A ≤ 16 := by
  have hk := hE.k0
  have hk1 := hE.k1
  have hg := hE.g0
  have hg1 := hE.g1
  have l1 := (stD_l0 hE).1
  have hcB' : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  set cB := E.c * (1 + E.B) with hcB
  have e8 := stD_e8_pos E.q.P
  have t1 : 0 ≤ (E.q.l₀:ℝ) / E.q.k₀ := by positivity
  have t2 : 0 ≤ 144 * cB / stD_e8 E.q.P := by positivity
  have t3 : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
  have hKe : stD_KS E.q cB = 2 + E.q.l₀ / E.q.k₀ + 144 * cB + 144 * cB / stD_e8 E.q.P + 20000 * E.q.l₀ ^ 4 + 64 * 146 * cB := rfl
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := stD_h (L := E.L) (i := E.j) hk hk1 l1 hg hg1 hK (by linarith)
  have m1 : cB * E.g ^ (1 / 2 : ℝ) ≤ 1 := by
    have := stD_gpow (a := cB) (x := 1 / 2) (y := 0) hg hg1 hK (by linarith) (by norm_num)
    rwa [Real.rpow_zero] at this
  show st_nV E.j (st_h E.q.k₀ E.L E.j E.g) A ≤ 16
  refine stD_nV_h p1 (by exact_mod_cast p2) hA m1 ?_ (by rw [p4]; exact pow_le_one₀ hk.le hk1)
  calc _ = cB * (((st_h E.q.k₀ E.L E.j E.g : ℝ) / mom_l E.q.l₀ E.L E.j) ^ 2 * E.g) := by rw [hcB]; ring
    _ ≤ _ := by gcongr

/-- Sizes at zero field. -/
theorem stD_4f0 (h2f : Spec2f) : st_lvl0 fun E _ => ∀ A : E.Pot, E.Gd E.c A → ∀ s : Bool, E.nv s A ≤ 16 ∧ ∀ b : E.Bk, E.T' s (st_WB E.w A b) 0 ≤ ENNReal.ofReal (1 / 2) := by
  refine stD_lvl10 (fun P Nc k₀ κ => 1) (fun P Nc k₀ κ => le_rfl) (fun _ _ _ _ => 0) (fun C q _ _ c _ _ B => stD_K4 (2 * C) q (c * (1 + B))) h2f ?_
  intro E hE _ C hC h2 hK A hA s
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  obtain ⟨k1, k2, k3, k4, k5⟩ := stD_K4_le (by linarith : 0 ≤ 2 * C) hcB hE.k0
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg hE.g0.le _
  have hKS : stD_KS E.q (E.c * (1 + E.B)) * E.g ^ (1 / 100 : ℝ) ≤ 1 := by
    have := stD_KS_one hcB hE.k0; nlinarith
  have nT := stD_nv_T' hE hKS hA
  have nF : E.nv false A ≤ 2 * (E.c * (1 + E.B)) * E.g := hA.nrm.trans (by have := hE.g0; nlinarith)
  have r := stD_ranv hE hcB (by linarith : 0 ≤ 2 * C) hK k2 k3 k4 (n := fun s => E.nv s A) (fun s => stD_nV_nonneg _ _ _) nT nF s
  refine ⟨?_, fun b => ((h2 s A A 0).1 b).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · cases s
    · have := stD_gpow (a := E.c * (1 + E.B)) (x := 1) (y := 0) hE.g0 hE.g1 hK k5 (by norm_num)
      rw [Real.rpow_zero, Real.rpow_one] at this
      linarith
    · exact nT
  · have : E.ph s (st_nb 15 b) 0 = 0 := map_zero _
    rw [this, add_zero, one_pow, mul_one]; linarith [r.2]

theorem stD_T_germ_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : Seminorm ℝ F) {ι : Type*} (s : Finset ι) {G : ι → F → ℂ} {φ : F}
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (G i) φ) {M : ℝ} (hM : 0 ≤ M) (hT : ∀ i ∈ s, norm_T p (G i) φ ≤ ENNReal.ofReal M) :
    norm_T p (fun y => ∏ i ∈ s, G i y) φ ≤ ENNReal.ofReal (M ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, card_insert_of_notMem ha, pow_succ']
    rw [ENNReal.ofReal_mul hM]
    refine (st_T_germ_mul p (h a (by simp)) (contDiffAt_prod fun i hi => h i (by simp [hi]))).trans ?_
    exact mul_le_mul' (hT a (by simp)) (ih (fun i hi => h i (by simp [hi])) fun i hi => hT i (by simp [hi]))

noncomputable def stD_C6 (C : ℝ) : ℝ := (Real.exp (16 * C) * 2) ^ 16
theorem stD_4f1 (h2e : Spec2e) (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) {C₁ : ℝ} (a1 : 1 ≤ C₁) (a1' : C₁ ≤ C)
    (h1 : ∀ (s : Bool) (A : E.Pot) (b : E.Bk), E.T' s (st_Vb A b) 0 ≤ ENNReal.ofReal (C₁ * E.nv s A * (1 + E.ph s (st_nb 15 b) 0) ^ 4))
    {A : E.Pot} (hs : ∀ s : Bool, E.nv s A ≤ 16 ∧ ∀ b : E.Bk, E.T' s (st_WB E.w A b) 0 ≤ ENNReal.ofReal (1 / 2)) (X : Finset E.Bk) (s : Bool) (hX : Small E.G X) :
    (∀ b : E.Bk, st_I E.w A b 0 ≠ 0) ∧ E.T' s (fun φ => (∏ b ∈ X, st_I E.w A b φ)⁻¹) 0 ≤ ENNReal.ofReal (stD_C6 C) := by
  have inv : ∀ (s : Bool) (b : E.Bk), 1 + st_WB E.w A b 0 ≠ 0 ∧ ContDiffAt ℝ ∞ (fun y => (1 + st_WB E.w A b y)⁻¹) 0 ∧
      norm_T (st_Ph E.q E.N E.j (E.H s)) (fun y => (1 + st_WB E.w A b y)⁻¹) 0 ≤ ENNReal.ofReal 2 := fun s b => by
    have h3 := (hs s).2 b
    have h4 : ContDiff ℝ ∞ (st_WB E.w A b) := stD_WB_smooth (fun x => (h2e E hE A A x).2.2.1.smooth) b
    exact stD_T_inv _ h4 0 h3
  refine ⟨fun b => mul_ne_zero (Complex.exp_ne_zero _) (inv s b).1, ?_⟩
  have e : (fun φ => (∏ b ∈ X, st_I E.w A b φ)⁻¹) = fun φ => ∏ b ∈ X, Complex.exp (st_Vb A b φ) * (1 + st_WB E.w A b φ)⁻¹ := by
    funext φ; rw [← prod_inv_distrib]; refine prod_congr rfl fun b _ => ?_
    rw [st_I, mul_inv, ← Complex.exp_neg, neg_neg]
  rw [e]
  have sV : ∀ b : E.Bk, ContDiff ℝ ∞ (st_Vb A b) := fun b => stD_VX_smooth A (st_bl b)
  have sE : ∀ b : E.Bk, ContDiff ℝ ∞ (fun φ => Complex.exp (st_Vb A b φ)) := fun b => Complex.contDiff_exp.comp (sV b)
  have p0 : 1 ≤ Real.exp (16 * C) := Real.one_le_exp (by linarith)
  unfold stD_C6
  have hp : (Real.exp (16 * C) * 2) ^ X.card ≤ (Real.exp (16 * C) * 2) ^ 16 := pow_le_pow_right₀ (by linarith) hX.2
  refine le_trans (stD_T_germ_prod (st_Ph E.q E.N E.j (E.H s)) X (φ := 0) (fun b _ => (sE b).contDiffAt.mul (inv s b).2.1) (M := Real.exp (16 * C) * 2) (by positivity) fun b _ => ?_)
    (ENNReal.ofReal_le_ofReal hp)
  refine (st_T_germ_mul _ (sE b).contDiffAt (inv s b).2.1).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' ?_ (inv s b).2.2
  have T : E.T' s (st_Vb A b) 0 ≤ ENNReal.ofReal (16 * C) := by
    refine (h1 s A b).trans (ENNReal.ofReal_le_ofReal ?_)
    have : E.ph s (st_nb 15 b) 0 = 0 := map_zero _
    rw [this, add_zero, one_pow, mul_one]
    have n0 : 0 ≤ E.nv s A := stD_nV_nonneg _ _ _
    nlinarith [(hs s).1]
  refine (norm_T_exp _ (sV b) 0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top T)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have := Complex.re_le_norm (st_Vb A b 0)
  have := ENNReal.toReal_le_of_le_ofReal (by linarith) T
  unfold st_Env.T' at this
  linarith
theorem st_4f (h1j : Spec1j) (h2e : Spec2e) (h2f : Spec2f) : Spec4f := by
  refine st_lvl0_mono stD_C6 (fun C hC => one_le_pow₀ (by have := Real.one_le_exp (by linarith : 0 ≤ 16 * C); linarith)) ?_
    (st_lvl0_and h1j (stD_4f0 h2f))
  rintro E hE C hC ⟨⟨C₁, a1, a1', h1⟩, C₂, -, -, h2⟩ A hA X s hX
  exact stD_4f1 h2e hE hC a1 a1' (fun s A b => ((h1 s).2 A 0).2.2.1 b) (h2 A hA) X s hX
end
end Rg
