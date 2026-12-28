import FixedCoupling.RgSob3

/-!
`lem:absorb` of `notes/small_coupling_revised.tex` and Lemma 7 of `notes/t2_t4_norms.md`, on the torus `(ℤ/L^N)^d`.

* `sob_absorb` is `lem:absorb`. `norm_absorb` had the Sobolev bound and `G~_j^(4q) ≤ G~_+` as hypotheses; here both are
  proved (Lemmas 5 and 6). `η_*` depends on `κ₀` and `P` only, "`L ≥ L(q)`" is `L² ≥ C q` with `C` depending on `P`
  only, and "`g` small" is `(ℓ₀/k₀)² g₊^(1/2) ≤ 1/4`. The regulators have `b^(□,1)`, and `P_B` may have `B^□` or
  `B^(□,1)` (`k' = 15` or `16`).
* `sob_gluing` is the gluing step of Lemma 7: `‖φ‖_(ℓ,Φ(X^□)) ≤ C max_b ‖φ‖_(ℓ,Φ(b^(□,1)))` with `C` depending on `P`
  only. No condition on the size of the torus or of `L` is needed.
* `sob_lemma7` is Lemma 7. `X` may be any finite set of blocks, connected or not. "`g ≤ g_*(L)`" is `g ≤ 1` and
  `(ℓ₀/k₀)^10 g^(1/4) ≤ 1`. The constant depends on `P` only. The suprema have values in `[0, ∞]`.
  `sob_lemma7_gen` is the same for blocks at arbitrary positions, with `X^□` made of `k` layers and `k + 1` layers in
  the regulators.

Differences: `lem:absorb` is stated for `j + 1 < N` (the text says `j ≥ 0` only). `sob_lemma7` holds in any dimension. `F` is smooth with values in any real normed space.
-/

open scoped NNReal ENNReal ContDiff
open Finset

namespace Rg

variable {d M : ℕ}

theorem sob_nb_mono (a : Fin d → ℤ) (R : ℕ) {k k' : ℕ} (h : k ≤ k') : sob_nb M a R k ⊆ sob_nb M a R k' := by
  rintro x ⟨n, hn, rfl⟩
  refine ⟨n, fun i => ?_, rfl⟩
  have h1 := hn i
  simp only [sob_sh] at h1 ⊢
  have h2 : ((k * R : ℕ) : ℤ) ≤ (k' * R : ℕ) := by exact_mod_cast Nat.mul_le_mul_right _ h
  push_cast at h1 h2 ⊢
  constructor <;> nlinarith

theorem sob_PhiY_mono [NeZero M] (h R : ℝ≥0) (P : ℕ) {Y Y' : Set (norm_Site d M)} (hY : Y ⊆ Y') (φ : norm_Site d M → ℝ) :
    norm_PhiY h R P Y φ ≤ norm_PhiY h R P Y' φ :=
  norm_inf_anti _ (fun f (hf : ∀ x ∈ Y', f x = 0) x hx => hf x (hY hx)) φ

theorem sob_Lq_two (S : Finset (norm_Site d M)) (h : ℝ≥0) (φ : norm_Site d M → ℝ) :
    sob_Lq S h 2 φ ^ 2 = norm_avg S h φ := by
  have h0 := norm_avg_nonneg S h φ
  have h1 : (∑ x ∈ S, |φ x / h| ^ (2 : ℝ)) / S.card = norm_avg S h φ := by
    rw [norm_avg]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.rpow_two, sq_abs]
  rw [sob_Lq, h1, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

/-- The cubes do not wind around the torus if `j + 1 < N` and `L ≥ 2k + 2`. -/
theorem sob_wind {L N j k : ℕ} (hj : j + 1 < N) (hL : 2 * k + 2 ≤ L) : (2 * k + 2) * L ^ (j + 1) ≤ L ^ N := by
  calc (2 * k + 2) * L ^ (j + 1) ≤ L * L ^ (j + 1) := Nat.mul_le_mul_right _ hL
    _ = L ^ (j + 2) := by ring
    _ ≤ L ^ N := Nat.pow_le_pow_right (by omega) (by omega)

/-- **`lem:absorb`**. `b^(□,1)` is `k = 16`; `P_B = 1 + ‖φ‖_(h₊,Φ₊(B^□))` is `k' = 15`. -/
theorem sob_absorb (P k : ℕ) (hP : 2 ≤ P) : ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → ∃ ηs : ℝ, 0 < ηs ∧
    ∀ (L N j : ℕ) [NeZero L], j + 1 < N → ∀ q : ℝ, 1 ≤ q → C * q ≤ (L : ℝ) ^ 2 →
    ∀ (k₀ l₀ g gp : ℝ), 0 < k₀ → 0 < l₀ → 0 < g → 0 < gp → gp ≤ 2 * g → (l₀ / k₀) ^ 2 * gp ^ (1 / 2 : ℝ) ≤ 1 / 4 →
    ∀ (h hp l lp : ℝ≥0), (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹ →
    (hp : ℝ) = k₀ * gp ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ (j + 1))⁻¹ → (l : ℝ) = l₀ * ((L : ℝ) ^ j)⁻¹ →
    (lp : ℝ) = l₀ * ((L : ℝ) ^ (j + 1))⁻¹ → ∀ η : ℝ, 0 ≤ η → η ≤ ηs → ∀ k' ≤ k,
    ∀ (X : Finset (sob_Blk 4 L N (j + 1))) (φ : norm_Site 4 (L ^ N) → ℝ),
      Real.exp (η * ∑ B ∈ X, (1 + norm_PhiY hp (L ^ (j + 1) : ℕ) P (sob_nbd k' B) φ) ^ 2)
          * norm_cG κ h l (L ^ j : ℕ) P sob_blk (sob_nbd k) (sob_cht k) q (X.biUnion sob_sub) (fun _ => φ)
        ≤ 2 ^ X.card * norm_cG κ hp lp (L ^ (j + 1) : ℕ) P sob_blk (sob_nbd k) (sob_cht k) (1 / 2) X fun _ => φ := by
  obtain ⟨C₅, hC₅, H5⟩ := sob_lemma5 4 P k
  obtain ⟨C₆, hC₆, H6⟩ := sob_lemma6a_reg P k hP
  set C₁ : ℝ := 3 * (1 + C₅ ^ 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨max (max (4 * C₆) (3 * √2)) ((2 * k + 2) ^ 2), by positivity, fun κ hκ =>
    ⟨min κ (1 / 2) / C₁, by positivity, ?_⟩⟩
  intro L N j _ hj q hq hLq k₀ l₀ g gp hk hl0 hg hgp hggp hsmall h hp l lp hh hhp hl hlp η hη hηs k' hk' X φ
  have hL0 : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hq0 : 0 < q := by linarith
  have hLk : 2 * k + 2 ≤ L := by
    have h1 : ((2 * k + 2 : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
      refine le_trans ?_ hLq
      push_cast
      calc ((2 : ℝ) * k + 2) ^ 2 ≤ max (max (4 * C₆) (3 * √2)) ((2 * k + 2) ^ 2) * 1 := by
            rw [mul_one]; exact le_max_right _ _
        _ ≤ _ := by gcongr
    exact_mod_cast (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hL'.le (by norm_num)).1 h1
  have hW := sob_wind hj hLk
  have hhp0 : hp ≠ 0 := by
    intro h0
    have : (0 : ℝ) < hp := by rw [hhp]; positivity
    rw [h0] at this; simp at this
  have hl' : l ≠ 0 := by
    intro h0
    have : (0 : ℝ) < l := by rw [hl]; positivity
    rw [h0] at this; simp at this
  have hlp' : lp ≠ 0 := by
    intro h0
    have : (0 : ℝ) < lp := by rw [hlp]; positivity
    rw [h0] at this; simp at this
  have hηC : η * C₁ ≤ min κ (1 / 2) := by rwa [le_div_iff₀ hC₁0] at hηs
  refine norm_absorb X sob_sub (fun B _ B' _ h => sob_sub_disj h) sob_blk sob_blk
    (fun B _ => sob_blk_union hj.le B) (fun B _ b _ b' _ h => sob_blk_disj (by omega) h)
    (fun B _ b _ => sob_blk_card (by omega) b) (fun B _ => sob_sub_card hj.le B) hL0 (by positivity)
    (sob_nbd k) (sob_cht k) (sob_nbd k) (sob_cht k) hg hgp hggp (Lj := (L : ℝ) ^ j) (by positivity) hk hh
    (by rw [hhp, pow_succ']) hlp' ?_ P hκ hC₁0.le hη (hηC.trans (min_le_left _ _)) (hηC.trans (min_le_right _ _)) hq
    ?_ φ (fun B => 1 + norm_PhiY hp (L ^ (j + 1) : ℕ) P (sob_nbd k' B) φ) ?_ ?_
  · -- the size of `g`
    refine le_trans (le_of_eq ?_) hsmall
    have a1 : gp ^ (-1 / 4 : ℝ) = (gp ^ (1 / 4 : ℝ))⁻¹ := by rw [← Real.rpow_neg hgp.le]; norm_num
    have a2 : gp ^ (1 / 2 : ℝ) = (gp ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le]; norm_num
    have c1 : 0 < gp ^ (1 / 4 : ℝ) := by positivity
    rw [hlp, hhp, a1, a2]; field_simp
  · refine le_trans ?_ hLq
    gcongr
    exact (le_max_right _ _).trans (le_max_left _ _)
  · intro B _
    have h1 := H5 (L ^ N) (L ^ (j + 1)) (by
        calc 2 ≤ L := by omega
          _ = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ (j + 1) := Nat.pow_le_pow_right hL0 (by omega)) hW (sob_co B) hp hhp0 2 (by norm_num) φ
    have h2 := (sob_PhiY_mono hp (L ^ (j + 1) : ℕ) P (sob_nb_mono (M := L ^ N) (sob_co B) (L ^ (j + 1)) hk') φ).trans h1
    have h3 := sob_Lq_two (sob_blk B) hp φ
    set x := norm_PhiY hp (L ^ (j + 1) : ℕ) P (sob_nbd k' B) φ with hx
    set u := sob_Lq (sob_blk B) hp 2 φ with hu
    set v := norm_PhiA hp (L ^ (j + 1) : ℕ) P (sob_nbd k B) (sob_cht k B) φ with hv
    have h4 : x ≤ C₅ * (u + v) := h2
    have hx0 : 0 ≤ x := apply_nonneg _ _
    rw [← h3]
    have h5 : (1 + x) ^ 2 ≤ (1 + C₅ * u + C₅ * v) ^ 2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (1 + x) ^ 2 ≤ (1 + C₅ * u + C₅ * v) ^ 2 := h5
      _ ≤ 3 * (1 + (C₅ * u) ^ 2 + (C₅ * v) ^ 2) := by
          nlinarith [sq_nonneg (1 - C₅ * u), sq_nonneg (1 - C₅ * v), sq_nonneg (C₅ * u - C₅ * v)]
      _ ≤ _ := by rw [hC₁]; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg C₅]
  · refine (H6 L N j (by omega) hj.le ((Nat.mul_le_mul_right _ (by omega)).trans hW) l lp hl'
      (by rw [hlp, hl, pow_succ]; field_simp) (4 * q) (by positivity) ?_ _ φ).trans
      (sob_Gt_mono lp _ P _ _ (sob_clos_sub X) φ)
    refine le_trans ?_ hLq
    calc C₆ * (4 * q) = 4 * C₆ * q := by ring
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)

/-! ### Lemma 7 -/

section gluing
variable [NeZero M] {β : Type*}

/-- **Gluing.** `X^□ = ⋃ b^□` with `k` layers; the bound of the field is on the cubes with `k + 1` layers. -/
theorem sob_gluing {R : ℕ} (hR : 0 < R) (P k : ℕ) (co : β → Fin d → ℤ) (X : Finset β) {l : ℝ≥0} (hl : l ≠ 0)
    (φ : norm_Site d M → ℝ) {m : ℝ} (hm : 0 ≤ m) (h : ∀ b ∈ X, norm_PhiY l R P (sob_nb M (co b) R (k + 1)) φ ≤ m) :
    norm_PhiY l R P (norm_nbU (fun b => sob_nb M (co b) R k) X) φ ≤ sob_C P * m := by
  classical
  have key : ∀ s, m < s → norm_PhiY l R P (norm_nbU (fun b => sob_nb M (co b) R k) X) φ ≤ sob_C P * s := by
    intro s hs
    have hw : ∀ b, ∃ w : norm_Site d M → ℝ, b ∈ X →
        w ∈ norm_van (sob_nb M (co b) R (k + 1)) ∧ norm_Phi l R P (φ + w) < s := by
      intro b
      by_cases hb : b ∈ X
      · obtain ⟨w, h1, h2⟩ := norm_inf_lt _ _ _ ((h b hb).trans_lt hs)
        exact ⟨w, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose w hw using hw
    set T : norm_Site d M → β → Prop := fun i b => b ∈ X ∧ ∃ v : Fin d → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (R : ℤ)) ∧
      ∃ x ∈ sob_nb M (co b) R k, x + sob_pi M v = i with hT
    obtain ⟨E, hE1, hE2⟩ := sob_glue (M := M) hR P
      (fun i => if hi : ∃ b, T i b then φ + w hi.choose else 0) hl (γ := s) (hm.trans hs.le) (fun i => by
        by_cases hi : ∃ b, T i b
        · simp only [hi, dite_true]
          exact (hw _ hi.choose_spec.1).2.le
        · simp only [hi, dite_false, map_zero]
          exact hm.trans hs.le)
    have h1 : (E - φ : norm_Site d M → ℝ) ∈ norm_van (norm_nbU (fun b => sob_nb M (co b) R k) X) := by
      rintro x ⟨b, hb, hx⟩
      rw [Pi.sub_apply, hE2 x (φ x), sub_self]
      intro v hv
      have hi : ∃ b, T (x + sob_pi M v) b := ⟨b, hb, v, hv, x, hx, rfl⟩
      simp only [hi, dite_true]
      obtain ⟨hb', v', hv', x', ⟨n, hn, rfl⟩, he⟩ := hi.choose_spec
      have hxn : x = sob_pi M (n + (v' - v)) := by
        have h2 : sob_pi M (n + (v' - v)) + sob_pi M v = sob_pi M n + sob_pi M v' := by
          rw [← sob_pi_add, ← sob_pi_add]; congr 1; abel
        rw [he] at h2
        exact (add_right_cancel h2).symm
      rw [Pi.add_apply, (hw _ hb').1 x ?_, add_zero]
      refine ⟨_, fun i => ?_, hxn.symm⟩
      have h1 := hn i; have h2 := hv i; have h3 := hv' i
      simp only [sob_sh, Pi.add_apply, Pi.sub_apply] at h1 ⊢
      push_cast at h1 ⊢
      constructor <;> nlinarith
    have h2 := norm_inf_le_add (norm_Phi l R P) _ φ h1
    rw [add_sub_cancel] at h2
    exact h2.trans hE1
  have hcont : Filter.Tendsto (fun s : ℝ => sob_C P * s) (nhdsWithin m (Set.Ioi m)) (nhds (sob_C P * m)) := by
    have : Continuous fun s : ℝ => sob_C P * s := by fun_prop
    exact (this.tendsto m).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => key s hs)

/-- The constant of Lemma 7. -/
noncomputable def sob_C7 (P : ℕ) : ℝ := (11 * (1 + sob_C P)) ^ 10

theorem sob_poly_exp (P : ℕ) {m : ℝ} (hm : 0 ≤ m) : (1 + sob_C P * m) ^ 10 ≤ sob_C7 P * Real.exp (m ^ 2 / 4) := by
  have hC := sob_C_pos P
  have h1 : 1 + sob_C P * m ≤ 11 * (1 + sob_C P) * Real.exp (m ^ 2 / 40) := by
    have h2 := Real.add_one_le_exp (m ^ 2 / 40)
    have h3 : 1 + m ≤ 11 * Real.exp (m ^ 2 / 40) := by nlinarith [sq_nonneg (m - 2)]
    calc 1 + sob_C P * m ≤ (1 + sob_C P) * (1 + m) := by nlinarith
      _ ≤ (1 + sob_C P) * (11 * Real.exp (m ^ 2 / 40)) := by gcongr
      _ = _ := by ring
  calc (1 + sob_C P * m) ^ 10 ≤ (11 * (1 + sob_C P) * Real.exp (m ^ 2 / 40)) ^ 10 := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, sob_C7]; congr 2; push_cast; ring

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- **Lemma 7** for blocks at arbitrary positions, with a bound `S` of the norm at `h`. -/
theorem sob_lemma7_gen {R : ℕ} (hR : 0 < R) (P k : ℕ) (co : β → Fin d → ℤ) (X : Finset β) {l h : ℝ≥0} (hl : l ≠ 0)
    (hlh : l ≤ h) {δ κ : ℝ} (hδ : ((l : ℝ) / h) ^ 10 ≤ δ) (hκ : 0 ≤ κ) (bl : β → Finset (norm_Site d M))
    (c : β → norm_Site d M → Fin d → ℝ) {F : (norm_Site d M → ℝ) → A} (hF : ContDiff ℝ ∞ F)
    (hY : norm_Dep F (norm_nbU (fun b => sob_nb M (co b) R k) X)) {γ : ℝ} (hγ : 1 / 2 ≤ γ) {S : ℝ≥0∞}
    (hS : ∀ ψ, norm_T (norm_Phi h R P) F ψ
      ≤ S * ENNReal.ofReal (norm_cG κ h l R P bl (fun b => sob_nb M (co b) R (k + 1)) c γ X fun _ => ψ))
    (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi l R P) F φ ≤ ENNReal.ofReal (sob_C7 P) * (norm_T (norm_Phi l R P) F 0 + ENNReal.ofReal δ * S)
      * ENNReal.ofReal (norm_G l R P (fun b => sob_nb M (co b) R (k + 1)) X (fun _ => φ) ^ γ) := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0] at hlh; exact hl (le_antisymm hlh zero_le)
  have hC := sob_C_pos P
  have hC7 : 0 ≤ sob_C7 P := by unfold sob_C7; positivity
  set nb := fun b => sob_nb M (co b) R (k + 1) with hnb
  set Sm := ∑ b ∈ X, norm_PhiY l R P (nb b) φ ^ 2 with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set m := √Sm with hm
  have hm2 : m ^ 2 = Sm := Real.sq_sqrt hSm0
  have hx : norm_PhiY l R P (norm_nbU (fun b => sob_nb M (co b) R k) X) φ ≤ sob_C P * m :=
    sob_gluing hR P k co X hl φ (Real.sqrt_nonneg _) fun b hb =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b => norm_PhiY l R P (nb b) φ ^ 2)
        (fun _ _ => sq_nonneg _) hb)
  have h1 := norm_interp_Y hh hl hlh (le_refl (R : ℝ≥0)) P 10 hF hY φ
  have hsup : ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h R P) F (t • φ)
      ≤ S * ENNReal.ofReal (Real.exp (γ / 2 * m ^ 2)) := by
    refine iSup₂_le fun t ht => (hS _).trans ?_
    gcongr
    rw [norm_cG_eq, hm2]
    refine Real.exp_le_exp.2 ?_
    have h2 : ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) (t • φ) ^ 2 ≤ Sm := by
      refine Finset.sum_le_sum fun b _ => ?_
      refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ 2
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) ht.2).trans (norm_PhiA_le l R P (nb b) (c b) φ)
    have h3 : 0 ≤ κ / γ * ∑ b ∈ X, norm_avg (bl b) h (t • φ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_avg_nonneg _ _ _)
    have h4 : γ / 2 * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) (t • φ) ^ 2 ≤ γ / 2 * Sm := by gcongr
    linarith
  have hpow : (1 + ENNReal.ofReal (norm_PhiY l R P (norm_nbU (fun b => sob_nb M (co b) R k) X) φ)) ^ 10
      ≤ ENNReal.ofReal (sob_C7 P) * ENNReal.ofReal (Real.exp (γ / 2 * m ^ 2)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (apply_nonneg _ _),
      ← ENNReal.ofReal_pow (by have := apply_nonneg (norm_PhiY l R P (norm_nbU (fun b => sob_nb M (co b) R k) X)) φ
                               linarith), ← ENNReal.ofReal_mul hC7]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := apply_nonneg (norm_PhiY l R P (norm_nbU (fun b => sob_nb M (co b) R k) X)) φ
    calc _ ≤ (1 + sob_C P * m) ^ 10 := by gcongr
      _ ≤ sob_C7 P * Real.exp (m ^ 2 / 4) := sob_poly_exp P (Real.sqrt_nonneg _)
      _ ≤ _ := by
          gcongr
          nlinarith [sq_nonneg m]
  have hθ : ((l / h : ℝ≥0) : ℝ≥0∞) ^ 10 ≤ ENNReal.ofReal δ := by
    have h2 : ((l / h : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((l : ℝ) / h) := by
      rw [← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]
    rw [h2, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal hδ
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (γ / 2 * m ^ 2)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have hG : ENNReal.ofReal (norm_G l R P nb X (fun _ => φ) ^ γ)
      = ENNReal.ofReal (Real.exp (γ / 2 * m ^ 2)) * ENNReal.ofReal (Real.exp (γ / 2 * m ^ 2)) := by
    rw [norm_G_rpow, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hm2]; congr 2; ring
  rw [hG]
  set e := ENNReal.ofReal (Real.exp (γ / 2 * m ^ 2)) with hee
  set T0 := norm_T (norm_Phi l R P) F 0 with hT0
  calc norm_T (norm_Phi l R P) F φ ≤ _ := h1
    _ ≤ (ENNReal.ofReal (sob_C7 P) * e) * (T0 * e + ENNReal.ofReal δ * (S * e)) := by
        gcongr
        exact le_mul_of_one_le_right zero_le he
    _ = _ := by ring

end gluing

/-- **Lemma 7** (`φ = 0` is enough). The field enters `F` in `X^□` only, and the regulators have `b^(□,1)`. -/
theorem sob_lemma7 {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {L N j : ℕ} [NeZero L] (P : ℕ)
    {k₀ l₀ g κ : ℝ} (hk : 0 < k₀) (hl₀ : 0 < l₀) (hg : 0 < g) (hg1 : g ≤ 1) (hgs : (l₀ / k₀) ^ 10 * g ^ (1 / 4 : ℝ) ≤ 1)
    (hκ : 0 ≤ κ) {h l : ℝ≥0} (hh : (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹)
    (hl : (l : ℝ) = l₀ * ((L : ℝ) ^ j)⁻¹) {γ : ℝ} (hγ : γ ∈ Set.Icc (1 / 2 : ℝ) 4)
    (X : Finset (sob_Blk d L N j)) {F : (norm_Site d (L ^ N) → ℝ) → A} (hF : ContDiff ℝ ∞ F)
    (hY : norm_Dep F (norm_nbU (sob_nbd 15) X)) :
    ⨆ φ, norm_T (norm_Phi l (L ^ j : ℕ) P) F φ
        / ENNReal.ofReal (norm_G l (L ^ j : ℕ) P (sob_nbd 16) X (fun _ => φ) ^ γ)
      ≤ ENNReal.ofReal (sob_C7 P) * (norm_T (norm_Phi l (L ^ j : ℕ) P) F 0 + ENNReal.ofReal (g ^ (9 / 4 : ℝ)) *
        ⨆ φ, norm_T (norm_Phi h (L ^ j : ℕ) P) F φ
          / ENNReal.ofReal (norm_cG κ h l (L ^ j : ℕ) P sob_blk (sob_nbd 16) (sob_cht 16) γ X fun _ => φ)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hR : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have hl' : l ≠ 0 := by
    intro h0
    have : (0 : ℝ) < l := by rw [hl]; positivity
    rw [h0] at this; simp at this
  have c1 : 0 < g ^ (1 / 4 : ℝ) := by positivity
  have hratio : (l : ℝ) / h = l₀ / k₀ * g ^ (1 / 4 : ℝ) := by
    have a1 : g ^ (-1 / 4 : ℝ) = (g ^ (1 / 4 : ℝ))⁻¹ := by rw [← Real.rpow_neg hg.le]; norm_num
    rw [hl, hh, a1]; field_simp
  have h10 : ((l : ℝ) / h) ^ 10 ≤ g ^ (9 / 4 : ℝ) := by
    have a2 : (g ^ (1 / 4 : ℝ)) ^ 10 = g ^ (1 / 4 : ℝ) * g ^ (9 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_add hg]; norm_num
    rw [hratio, mul_pow, a2, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hgs
  have hlh : l ≤ h := by
    have hh0 : (0 : ℝ) < h := by rw [hh]; positivity
    have h2 : ((l : ℝ) / h) ^ 10 ≤ 1 := h10.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
    have h3 : (l : ℝ) / h ≤ 1 := by
      by_contra hc
      push Not at hc
      exact absurd h2 (not_le.2 (one_lt_pow₀ hc (by norm_num)))
    rw [div_le_one hh0] at h3
    exact_mod_cast h3
  refine iSup_le fun φ => ?_
  have hGpos : 0 < norm_G l (L ^ j : ℕ) P (sob_nbd 16) X (fun _ => φ) ^ γ := Real.rpow_pos_of_pos (Real.exp_pos _) _
  refine ENNReal.div_le_of_le_mul ?_
  refine sob_lemma7_gen hR P 15 sob_co X hl' hlh h10 hκ sob_blk (sob_cht 16) hF hY hγ.1 (fun ψ => ?_) φ
  have hcG : 0 < norm_cG κ h l (L ^ j : ℕ) P sob_blk (sob_nbd 16) (sob_cht 16) γ X fun _ => ψ := by
    rw [norm_cG_eq]; exact Real.exp_pos _
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (le_iSup (fun φ => norm_T (norm_Phi h (L ^ j : ℕ) P) F φ
    / ENNReal.ofReal (norm_cG κ h l (L ^ j : ℕ) P sob_blk (sob_nbd 16) (sob_cht 16) γ X fun _ => φ)) ψ) _)
  exact (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hcG).ne' ENNReal.ofReal_ne_top).symm

end Rg
