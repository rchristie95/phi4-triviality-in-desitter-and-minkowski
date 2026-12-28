import FixedCoupling.RgNorm4

/-!
Regulators: Lemma 4 of `notes/t3_covariance.md` (pointwise bounds), and Lemmas `lem:manyW` and
`lem:absorb` of `notes/small_coupling_revised.tex`.

* A block `b` is given by its set of sites `bl b`, the neighbourhood `nb b` (the note: `b^□`, now
  `b^(□,1)`) and a chart `c b` for affine functions. `norm_G`, `norm_Gt`, `norm_H` are the
  regulators `G`, `G~`, `H`, and `norm_cG q = H^(1/q) G~^q` is `𝒢^(q)`. The field may be different
  in every factor, as in `φ_s = φ + s(b) ζ`.
* `norm_reg_G`, `norm_reg_Gt`, `norm_reg_H` are the three bounds of Lemma 4 of the T3 note. In the
  third one only `bl b ⊆ nb b` is used about the blocks.
* `norm_manyW` is `lem:manyW` for numbers `w b` with `w b ≤ δ P^6`. The text does not say that
  `δ_W ≤ 1`, which its proof uses (`δ^(1/6) ≤ δ^(1/12)`); it is assumed here. `norm_manyW_T` has the
  Taylor norms, with (T4) = `norm_poly_Y` proved and only the bound at zero field assumed.
* `norm_absorb` is `lem:absorb`. Assumed from (T4): the Sobolev bound for the blocks of side at least
  `L` (`hSob`), and `G~_j^(4q)(X) ≤ G~_+(X)` (`hGt`). The relation between the decaying parts of the
  two scales is proved (`norm_H_scale`). "`L ≥ L(q)`" is `L² ≥ 3 √2 q` besides `hGt`, and "`g` small"
  is `(ℓ₊/𝔥₊)² ≤ 1/4`; `P_B` is any number that satisfies `hSob`.
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {d M : ℕ} [NeZero M] {β : Type*}

/-- Block average of `|φ/h|²`. -/
noncomputable def norm_avg (S : Finset (norm_Site d M)) (h : ℝ≥0) (φ : norm_Site d M → ℝ) : ℝ :=
  (∑ x ∈ S, (φ x / h) ^ 2) / S.card

/-- `G`. The field `φ b` is the one in the factor of the block `b`. -/
noncomputable def norm_G (l R : ℝ≥0) (P : ℕ) (nb : β → Set (norm_Site d M)) (X : Finset β)
    (φ : β → norm_Site d M → ℝ) : ℝ := Real.exp (∑ b ∈ X, norm_PhiY l R P (nb b) (φ b) ^ 2)

/-- `G~`. -/
noncomputable def norm_Gt (l R : ℝ≥0) (P : ℕ) (nb : β → Set (norm_Site d M))
    (c : β → norm_Site d M → Fin d → ℝ) (X : Finset β) (φ : β → norm_Site d M → ℝ) : ℝ :=
  Real.exp (1 / 2 * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) (φ b) ^ 2)

/-- `H`. -/
noncomputable def norm_H (κ : ℝ) (h : ℝ≥0) (bl : β → Finset (norm_Site d M)) (X : Finset β)
    (φ : β → norm_Site d M → ℝ) : ℝ := Real.exp (-κ * ∑ b ∈ X, norm_avg (bl b) h (φ b))

/-- `𝒢^(q) = H^(1/q) G~^q`. -/
noncomputable def norm_cG (κ : ℝ) (h l R : ℝ≥0) (P : ℕ) (bl : β → Finset (norm_Site d M))
    (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ) (q : ℝ) (X : Finset β)
    (φ : β → norm_Site d M → ℝ) : ℝ :=
  norm_H κ h bl X φ ^ (1 / q) * norm_Gt l R P nb c X φ ^ q

/-! ### Lemma 4 of the T3 note -/

theorem norm_sq_add_le {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (φ ζ : E)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : p (φ + s • ζ) ^ 2 ≤ 2 * p φ ^ 2 + 2 * p ζ ^ 2 := by
  have h2 : p (φ + s • ζ) ≤ p φ + p ζ := by
    refine (map_add_le_add p _ _).trans ?_
    rw [map_smul_eq_mul, Real.norm_of_nonneg h0]
    have := apply_nonneg p ζ
    nlinarith
  have h3 := apply_nonneg p (φ + s • ζ)
  have h4 : p (φ + s • ζ) ^ 2 ≤ (p φ + p ζ) ^ 2 := by gcongr
  nlinarith [sq_nonneg (p φ - p ζ)]

/-- The bound for `G^γ`. -/
theorem norm_reg_G (l R : ℝ≥0) (P : ℕ) (nb : β → Set (norm_Site d M)) (X : Finset β)
    (φ ζ : norm_Site d M → ℝ) (s : β → ℝ) (hs : ∀ b, s b ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ}
    (hγ : 0 < γ) :
    norm_G l R P nb X (fun b => φ + s b • ζ) ^ γ ≤ norm_G l R P nb X (fun _ => φ) ^ (2 * γ)
      * Real.exp (2 * γ * ∑ b ∈ X, norm_PhiY l R P (nb b) ζ ^ 2) := by
  rw [norm_G, norm_G, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ∑ b ∈ X, norm_PhiY l R P (nb b) (φ + s b • ζ) ^ 2
      ≤ 2 * ∑ b ∈ X, norm_PhiY l R P (nb b) φ ^ 2 + 2 * ∑ b ∈ X, norm_PhiY l R P (nb b) ζ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => norm_sq_add_le _ _ _ (hs b).1 (hs b).2
  nlinarith

/-- The bound for `G~^γ`. -/
theorem norm_reg_Gt (l R : ℝ≥0) (P : ℕ) (nb : β → Set (norm_Site d M))
    (c : β → norm_Site d M → Fin d → ℝ) (X : Finset β) (φ ζ : norm_Site d M → ℝ) (s : β → ℝ)
    (hs : ∀ b, s b ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : 0 < γ) :
    norm_Gt l R P nb c X (fun b => φ + s b • ζ) ^ γ
      ≤ norm_Gt l R P nb c X (fun _ => φ) ^ (2 * γ)
        * Real.exp (γ * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) ζ ^ 2) := by
  rw [norm_Gt, norm_Gt, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) (φ + s b • ζ) ^ 2
      ≤ 2 * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) φ ^ 2
        + 2 * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) ζ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => norm_sq_add_le _ _ _ (hs b).1 (hs b).2
  nlinarith

/-- The average of `|ζ/h|²` over `b` is at most `(ℓ/h)² ‖ζ‖²_(ℓ,Φ(b^□))`. -/
theorem norm_avg_le {l : ℝ≥0} (hl : l ≠ 0) (R h : ℝ≥0) (P : ℕ) {S : Finset (norm_Site d M)}
    {Y : Set (norm_Site d M)} (hSY : ↑S ⊆ Y) (ζ : norm_Site d M → ℝ) :
    norm_avg S h ζ ≤ ((l : ℝ) / h) ^ 2 * norm_PhiY l R P Y ζ ^ 2 := by
  set a := ((l : ℝ) / h) ^ 2 * norm_PhiY l R P Y ζ ^ 2 with ha
  have h1 : ∀ x ∈ S, (ζ x / h) ^ 2 ≤ a := by
    intro x hx
    have h2 := norm_abs_le_PhiY (R := R) hl P ζ (hSY hx)
    have h3 : ζ x ^ 2 ≤ (l * norm_PhiY l R P Y ζ) ^ 2 := by
      rw [← sq_abs]; gcongr
    calc (ζ x / h) ^ 2 = ζ x ^ 2 * ((h : ℝ)⁻¹) ^ 2 := by rw [div_eq_mul_inv, mul_pow]
      _ ≤ (l * norm_PhiY l R P Y ζ) ^ 2 * ((h : ℝ)⁻¹) ^ 2 := by gcongr
      _ = a := by rw [ha, div_eq_mul_inv]; ring
  have ha0 : 0 ≤ a := by positivity
  rw [norm_avg]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) ha0 ?_
  calc ∑ x ∈ S, (ζ x / h) ^ 2 ≤ ∑ _x ∈ S, a := Finset.sum_le_sum h1
    _ = a * S.card := by simp [mul_comm]

/-- The bound for `H^t`. -/
theorem norm_reg_H {κ : ℝ} (hκ : 0 ≤ κ) {l : ℝ≥0} (hl : l ≠ 0) (R h : ℝ≥0) (P : ℕ)
    (bl : β → Finset (norm_Site d M)) (nb : β → Set (norm_Site d M))
    (hbn : ∀ b, ↑(bl b) ⊆ nb b) (X : Finset β) (φ ζ : norm_Site d M → ℝ) (s : β → ℝ)
    (hs : ∀ b, s b ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    norm_H κ h bl X (fun b => φ + s b • ζ) ^ t ≤ norm_H κ h bl X (fun _ => φ) ^ (t / 2)
      * Real.exp (t * κ * ((l : ℝ) / h) ^ 2 * ∑ b ∈ X, norm_PhiY l R P (nb b) ζ ^ 2) := by
  rw [norm_H, norm_H, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 1 / 2 * ∑ b ∈ X, norm_avg (bl b) h φ
      ≤ ∑ b ∈ X, norm_avg (bl b) h (φ + s b • ζ)
        + ((l : ℝ) / h) ^ 2 * ∑ b ∈ X, norm_PhiY l R P (nb b) ζ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    refine le_trans ?_ (add_le_add_right (norm_avg_le hl R h P (hbn b) ζ) _)
    rw [norm_avg, norm_avg, norm_avg, ← add_div, ← mul_div_assoc, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    gcongr with x _
    have h0 := (hs b).1
    have h2 := (hs b).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div]
    have e : s b * ζ x / h = s b * (ζ x / h) := by ring
    rw [e]
    have h3 : (s b * (ζ x / h)) ^ 2 ≤ (ζ x / h) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0 h2)
    nlinarith [sq_nonneg (φ x / h + 2 * (s b * (ζ x / h)))]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ ht.le)
  linarith

/-- The value of `(ℓ/𝔥)²`. -/
theorem norm_scale_ratio {l₀ k₀ g Lj : ℝ} (hg : 0 < g) (hL : 0 < Lj) :
    (l₀ * Lj⁻¹ / (k₀ * g ^ (-1 / 4 : ℝ) * Lj⁻¹)) ^ 2 = (l₀ / k₀) ^ 2 * g ^ (1 / 2 : ℝ) := by
  have h1 : g ^ (-1 / 4 : ℝ) = (g ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hg.le]; norm_num
  have h2 : g ^ (1 / 2 : ℝ) = (g ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have h3 : 0 < g ^ (1 / 4 : ℝ) := by positivity
  rw [h1, h2, mul_div_mul_right _ _ (inv_ne_zero hL.ne'), div_mul_eq_div_div, div_inv_eq_mul,
    mul_pow]

/-! ### `lem:manyW` -/

/-- **`lem:manyW`**, for numbers. -/
theorem norm_manyW {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι} (hS : Disjoint S₁ S₂) {L : ℕ}
    (hc : (S₁ ∪ S₂).card ≤ L ^ 4) {δ Q : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hQ : 0 ≤ Q) {w : ι → ℝ}
    (hw0 : ∀ b ∈ S₁ ∪ S₂, 0 ≤ w b) (hw : ∀ b ∈ S₁ ∪ S₂, w b ≤ δ * Q ^ 6) :
    (∏ b ∈ S₁, (1 + w b)) * ∏ b ∈ S₂, w b
      ≤ δ ^ ((S₂.card : ℝ) / 2) * Real.exp (6 * L ^ 4 * δ ^ (1 / 12 : ℝ) * Q) := by
  set y := δ ^ (1 / 12 : ℝ) * Q with hy
  have hy0 : 0 ≤ y := by positivity
  have h6 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 6 ≤ Real.exp (6 * x) := by
    intro x hx
    have : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ 6 ≤ Real.exp x ^ 6 := by gcongr
      _ = Real.exp (6 * x) := by rw [← Real.exp_natCast_mul]; norm_num
  have e1 : δ = (δ ^ (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have e2 : δ = δ ^ (1 / 2 : ℝ) * (δ ^ (1 / 12 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ, ← Real.rpow_add_of_nonneg hδ (by norm_num)
      (by norm_num)]; norm_num
  have h12 : δ ^ (1 / 6 : ℝ) ≤ δ ^ (1 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hδ hδ1 (by norm_num) (by norm_num)
  have b1 : ∀ b ∈ S₁, 1 + w b ≤ Real.exp (6 * y) := by
    intro b hb
    set z := δ ^ (1 / 6 : ℝ) * Q
    have hz : 0 ≤ z := by positivity
    have h1 : 1 + w b ≤ 1 + z ^ 6 := by
      have := hw b (Finset.mem_union_left _ hb)
      have e : z ^ 6 = δ * Q ^ 6 := by rw [mul_pow, ← e1]
      linarith
    have h2 : 1 + z ^ 6 ≤ (1 + z) ^ 6 := by
      have : (1 + z) ^ 6 = 1 + z ^ 6 + (6 * z + 15 * z ^ 2 + 20 * z ^ 3 + 15 * z ^ 4 + 6 * z ^ 5) := by
        ring
      rw [this]
      exact le_add_of_nonneg_right (by positivity)
    refine h1.trans (h2.trans ((h6 z hz).trans (Real.exp_le_exp.2 ?_)))
    have : z ≤ y := mul_le_mul_of_nonneg_right h12 hQ
    linarith
  have b2 : ∀ b ∈ S₂, w b ≤ δ ^ (1 / 2 : ℝ) * Real.exp (6 * y) := by
    intro b hb
    have h1 : w b ≤ δ ^ (1 / 2 : ℝ) * y ^ 6 := by
      refine (hw b (Finset.mem_union_right _ hb)).trans (le_of_eq ?_)
      nth_rw 1 [e2]; rw [hy]; ring
    refine h1.trans ?_
    gcongr
    exact le_trans (by gcongr; linarith) (h6 y hy0)
  have hexp : Real.exp (6 * y) ^ S₁.card * Real.exp (6 * y) ^ S₂.card
      ≤ Real.exp (6 * L ^ 4 * δ ^ (1 / 12 : ℝ) * Q) := by
    rw [← pow_add, ← Finset.card_union_of_disjoint hS, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : ((S₁ ∪ S₂).card : ℝ) ≤ (L : ℝ) ^ 4 := by exact_mod_cast hc
    calc ((S₁ ∪ S₂).card : ℝ) * (6 * y) ≤ (L : ℝ) ^ 4 * (6 * y) := by gcongr
      _ = _ := by rw [hy]; ring
  have p1 : ∏ b ∈ S₁, (1 + w b) ≤ Real.exp (6 * y) ^ S₁.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀
      (fun b hb => by have := hw0 b (Finset.mem_union_left _ hb); positivity) b1
  have p2 : ∏ b ∈ S₂, w b ≤ (δ ^ (1 / 2 : ℝ) * Real.exp (6 * y)) ^ S₂.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun b hb => hw0 b (Finset.mem_union_right _ hb)) b2
  have e3 : δ ^ ((S₂.card : ℝ) / 2) = (δ ^ (1 / 2 : ℝ)) ^ S₂.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; congr 1; ring
  calc _ ≤ Real.exp (6 * y) ^ S₁.card * (δ ^ (1 / 2 : ℝ) * Real.exp (6 * y)) ^ S₂.card :=
        mul_le_mul p1 p2 (Finset.prod_nonneg fun b hb => hw0 b (Finset.mem_union_right _ hb))
          (by positivity)
    _ = δ ^ ((S₂.card : ℝ) / 2) * (Real.exp (6 * y) ^ S₁.card * Real.exp (6 * y) ^ S₂.card) := by
        rw [e3, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **`lem:manyW`** for Taylor norms. `W b` has degree 6 in the field and depends on the field in
`Y = B^□`; at zero field its norm is at most `δ`; `P_B = 1 + ‖φ‖_(h,Φ(Y))`. -/
theorem norm_manyW_T {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι} (hS : Disjoint S₁ S₂) {L : ℕ}
    (hc : (S₁ ∪ S₂).card ≤ L ^ 4) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (h R : ℝ≥0) (P : ℕ)
    {W : ι → (norm_Site d M → ℝ) → ℂ} (hW : ∀ b, ContDiff ℝ ∞ (W b))
    (hdeg : ∀ b ψ, iteratedFDeriv ℝ 7 (W b) ψ = 0) {Y : Set (norm_Site d M)}
    (hY : ∀ b, norm_Dep (W b) Y) (h0 : ∀ b, norm_T (norm_Phi h R P) (W b) 0 ≤ ENNReal.ofReal δ)
    (φ : norm_Site d M → ℝ) :
    (∏ b ∈ S₁, (1 + (norm_T (norm_Phi h R P) (W b) φ).toReal))
        * ∏ b ∈ S₂, (norm_T (norm_Phi h R P) (W b) φ).toReal
      ≤ δ ^ ((S₂.card : ℝ) / 2)
        * Real.exp (6 * L ^ 4 * δ ^ (1 / 12 : ℝ) * (1 + norm_PhiY h R P Y φ)) := by
  have hn : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  refine norm_manyW hS hc hδ hδ1 (by positivity) (fun _ _ => ENNReal.toReal_nonneg) fun b _ => ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (norm_poly_Y h R P (k := 6) (hW b) (hdeg b) (hY b) φ).trans ?_
  rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add zero_le_one hn, ENNReal.ofReal_one]
  gcongr
  exact h0 b

/-! ### `lem:absorb` -/

omit [NeZero M] in
/-- Change of the scale in the block average. -/
theorem norm_avg_scale (S : Finset (norm_Site d M)) {h h' : ℝ≥0} (hh' : h' ≠ 0)
    (φ : norm_Site d M → ℝ) : norm_avg S h φ = ((h' : ℝ) / h) ^ 2 * norm_avg S h' φ := by
  have : (h' : ℝ) ≠ 0 := by exact_mod_cast hh'
  rw [norm_avg, norm_avg, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

omit [NeZero M] in
/-- `log H_j(X) = L² (g/g₊)^(1/2) log H_+(X)`: here for one block `B` of the next scale, cut into
`L⁴` blocks `b` of the same size. -/
theorem norm_H_scale [DecidableEq β] {bB : Finset (norm_Site d M)} {sub : Finset β}
    {bl : β → Finset (norm_Site d M)} (hU : bB = sub.biUnion bl)
    (hd : (sub : Set β).PairwiseDisjoint bl) {n L : ℕ} (hn : ∀ b ∈ sub, (bl b).card = n)
    (hs : sub.card = L ^ 4) (hL : 0 < L) (hn0 : 0 < n) {k₀ g gp Lj : ℝ} (hg : 0 < g) (hgp : 0 < gp)
    (hLj : 0 < Lj) (hk : 0 < k₀) {h hp : ℝ≥0} (hh : (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * Lj⁻¹)
    (hhp : (hp : ℝ) = k₀ * gp ^ (-1 / 4 : ℝ) * (L * Lj)⁻¹) (φ : norm_Site d M → ℝ) :
    ∑ b ∈ sub, norm_avg (bl b) h φ
      = (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) * norm_avg bB hp φ := by
  classical
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hhp0 : hp ≠ 0 := by
    intro h0
    have : (0 : ℝ) < hp := by rw [hhp]; positivity
    rw [h0] at this; simp at this
  have hcard : (bB.card : ℝ) = L ^ 4 * n := by
    rw [hU, Finset.card_biUnion hd, Finset.sum_congr rfl hn]; simp [hs]
  have h1 : ∑ b ∈ sub, norm_avg (bl b) hp φ = (L : ℝ) ^ 4 * norm_avg bB hp φ := by
    have h2 : ∀ b ∈ sub, norm_avg (bl b) hp φ = (∑ x ∈ bl b, (φ x / hp) ^ 2) / n := fun b hb => by
      rw [norm_avg, hn b hb]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_div, norm_avg, hcard, hU, Finset.sum_biUnion hd]
    field_simp
  simp_rw [fun b => norm_avg_scale (bl b) (h := h) hhp0 φ]
  rw [← Finset.mul_sum, h1, ← mul_assoc]
  congr 1
  have a1 : ∀ x : ℝ, 0 < x → x ^ (-1 / 4 : ℝ) = (x ^ (1 / 4 : ℝ))⁻¹ := fun x hx => by
    rw [← Real.rpow_neg hx.le]; norm_num
  have a2 : ∀ x : ℝ, 0 < x → x ^ (1 / 2 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ 2 := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [Real.div_rpow hg.le hgp.le, a2 g hg, a2 gp hgp, hh, hhp, a1 g hg, a1 gp hgp]
  have c1 : 0 < g ^ (1 / 4 : ℝ) := by positivity
  have c2 : 0 < gp ^ (1 / 4 : ℝ) := by positivity
  field_simp

/-- **`lem:absorb`.** `X` is a set of blocks `B` of scale `j+1`, `sub B` the set of the blocks of
scale `j` in `B`. `Lj = L^j`. -/
theorem norm_absorb [DecidableEq β] {𝔅 : Type*} (X : Finset 𝔅)
    -- blocks of the two scales
    (sub : 𝔅 → Finset β) (hsub : (X : Set 𝔅).PairwiseDisjoint sub)
    (bB : 𝔅 → Finset (norm_Site d M)) (bl : β → Finset (norm_Site d M))
    (hU : ∀ B ∈ X, bB B = (sub B).biUnion bl)
    (hd : ∀ B ∈ X, (sub B : Set β).PairwiseDisjoint bl) {n L : ℕ}
    (hn : ∀ B ∈ X, ∀ b ∈ sub B, (bl b).card = n) (hs : ∀ B ∈ X, (sub B).card = L ^ 4)
    (hL : 0 < L) (hn0 : 0 < n)
    (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ)
    (nbB : 𝔅 → Set (norm_Site d M)) (cB : 𝔅 → norm_Site d M → Fin d → ℝ)
    -- scales
    {k₀ g gp Lj : ℝ} (hg : 0 < g) (hgp : 0 < gp) (hggp : gp ≤ 2 * g) (hLj : 0 < Lj) (hk : 0 < k₀)
    {h hp l lp R Rp : ℝ≥0} (hh : (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * Lj⁻¹)
    (hhp : (hp : ℝ) = k₀ * gp ^ (-1 / 4 : ℝ) * (L * Lj)⁻¹) (hlp : lp ≠ 0)
    (hsmall : ((lp : ℝ) / hp) ^ 2 ≤ 1 / 4) (P : ℕ)
    -- constants
    {κ C₁ η q : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C₁) (hη : 0 ≤ η) (hηκ : η * C₁ ≤ κ)
    (hη2 : η * C₁ ≤ 1 / 2) (hq : 1 ≤ q) (hLq : 3 * Real.sqrt 2 * q ≤ (L : ℝ) ^ 2)
    (φ : norm_Site d M → ℝ)
    -- (T4)
    (PB : 𝔅 → ℝ)
    (hSob : ∀ B ∈ X, PB B ^ 2 ≤ C₁ * (1 + norm_avg (bB B) hp φ
      + norm_PhiA hp Rp P (nbB B) (cB B) φ ^ 2))
    (hGt : norm_Gt l R P nb c (X.biUnion sub) (fun _ => φ) ^ (4 * q)
      ≤ norm_Gt lp Rp P nbB cB X fun _ => φ) :
    Real.exp (η * ∑ B ∈ X, PB B ^ 2) * norm_cG κ h l R P bl nb c q (X.biUnion sub) (fun _ => φ)
      ≤ 2 ^ X.card * norm_cG κ hp lp Rp P bB nbB cB (1 / 2) X fun _ => φ := by
  have hhp0 : hp ≠ 0 := by
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    intro h0
    have : (0 : ℝ) < hp := by rw [hhp]; positivity
    rw [h0] at this; simp at this
  set S2 := ∑ B ∈ X, norm_avg (bB B) hp φ with hS2
  set SA := ∑ B ∈ X, norm_PhiA lp Rp P (nbB B) (cB B) φ ^ 2 with hSA
  set T := ∑ b ∈ X.biUnion sub, norm_PhiA l R P (nb b) (c b) φ ^ 2 with hT
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun B _ => by unfold norm_avg; positivity
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun B _ => sq_nonneg _
  have hq0 : 0 < q := by linarith
  -- decaying part
  have hS1 : ∑ b ∈ X.biUnion sub, norm_avg (bl b) h φ
      = (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) * S2 := by
    rw [Finset.sum_biUnion hsub, hS2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B hB => norm_H_scale (hU B hB) (hd B hB) (hn B hB) (hs B hB) hL
      hn0 hg hgp hLj hk hh hhp φ
  have hc3 : 3 * q ≤ (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have h1 : (Real.sqrt 2)⁻¹ ≤ (g / gp) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hgp]; linarith
    calc 3 * q = 3 * Real.sqrt 2 * q * (Real.sqrt 2)⁻¹ := by field_simp
      _ ≤ (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) := by gcongr
  obtain ⟨K, hK⟩ : ∃ K, K = (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hK] at hS1 hc3
  -- growing part
  have hT4 : 4 * q * T ≤ SA := by
    rw [norm_Gt, norm_Gt, ← Real.exp_mul] at hGt
    have := Real.exp_le_exp.1 hGt
    linarith
  -- the field `P_B`
  have hA : ∀ B ∈ X, norm_PhiA hp Rp P (nbB B) (cB B) φ ^ 2
      ≤ 1 / 4 * norm_PhiA lp Rp P (nbB B) (cB B) φ ^ 2 := by
    intro B _
    have h1 := norm_inf_mono (norm_Phi_le (d := d) (M := M) hhp0 hlp (le_refl Rp) P)
      (norm_aff (nbB B) (cB B)) φ
    rw [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_div] at h1
    have h0 := apply_nonneg (norm_PhiA hp Rp P (nbB B) (cB B)) φ
    calc norm_PhiA hp Rp P (nbB B) (cB B) φ ^ 2
        ≤ ((lp : ℝ) / hp * norm_PhiA lp Rp P (nbB B) (cB B) φ) ^ 2 := by
          exact pow_le_pow_left₀ h0 h1 2
      _ = ((lp : ℝ) / hp) ^ 2 * norm_PhiA lp Rp P (nbB B) (cB B) φ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hP : ∑ B ∈ X, PB B ^ 2 ≤ C₁ * (X.card + S2 + 1 / 4 * SA) := by
    calc ∑ B ∈ X, PB B ^ 2 ≤ ∑ B ∈ X, C₁ * (1 + norm_avg (bB B) hp φ
          + 1 / 4 * norm_PhiA lp Rp P (nbB B) (cB B) φ ^ 2) :=
          Finset.sum_le_sum fun B hB => (hSob B hB).trans (by gcongr; exact hA B hB)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [hS2, hSA]
  have hηP : η * ∑ B ∈ X, PB B ^ 2 ≤ 1 / 2 * X.card + κ * S2 + 1 / 8 * SA := by
    have h1 := mul_le_mul_of_nonneg_left hP hη
    have h2 := mul_le_mul_of_nonneg_right hη2 (Nat.cast_nonneg X.card)
    have h3 := mul_le_mul_of_nonneg_right hηκ hS20
    have h4 := mul_le_mul_of_nonneg_right hη2 hSA0
    have e : η * (C₁ * (X.card + S2 + 1 / 4 * SA))
        = η * C₁ * X.card + η * C₁ * S2 + 1 / 4 * (η * C₁ * SA) := by ring
    linarith
  -- end
  have h2 : Real.exp (1 / 2 * X.card) ≤ 2 ^ X.card := by
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    calc Real.exp (1 / 2 * X.card) = Real.exp (1 / 2) ^ X.card := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ 2 ^ X.card := by gcongr
  have hHq : κ * (3 * S2) ≤ κ * (K * S2) * (1 / q) := by
    rw [mul_one_div, le_div_iff₀ hq0]
    calc κ * (3 * S2) * q = κ * (3 * q * S2) := by ring
      _ ≤ _ := by gcongr
  have hTq : 1 / 2 * T * q ≤ 1 / 8 * SA := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 ?_)
  · simp only [norm_cG, norm_H, norm_Gt, ← Real.exp_mul, ← Real.exp_add]
    rw [hS1, ← hS2, ← hSA, ← hT]
    refine Real.exp_le_exp.2 ?_
    rw [one_div q] at hHq ⊢
    norm_num
    linarith
  · simp only [norm_cG, norm_H, norm_Gt]; positivity

end Rg
