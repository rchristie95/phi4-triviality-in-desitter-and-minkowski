import FixedCoupling.RgLat4

/-!
# Step 5 of the proof of Proposition `prop:step` of `small_coupling_revised.tex`: the bound (third)

`Rg.lat_third`: `‖K^(3,0)(X) - Ĩ^X ϖ(X)‖ ≤ 22 J K⁶ M n² ε³` if `|X|₊ ≤ 2`, and both terms vanish
otherwise. `n` is the number of blocks `b` in `X`, `J` a bound for `‖Ĩ^(X\Y)‖`, `K` for `e^(-U)` and
for the constants in the inputs, `M` for the sixth moment of the regulator `ξ`. In the text
`ε = ε(𝔥)` or `ε(ℓ)`, `n = 2 L⁴` at most, and the regulators in `J`, `K`, `M` are absorbed afterwards by
Lemma `lem:absorb`, which is not repeated here.

`Rg.lat_varpi_sum` is the sentence "Sum (one) over `b ⊂ X` and (two) over pairs with closure `X`":
the covariances add up to `ϖ(X) = ∑_B ϖ_B(X)` of (varpi).

Setting as in `RgLat4`: the values are in a commutative Banach algebra. Blocks `b ∈ Λ`, their blocks of
the next scale are `cl b`. Inputs, besides those of `lat_Step`, are the hypotheses `hKU` to `hJ`:
`‖W₊[U]‖ ≤ K ε²` (Wbd), `‖P‖ ≤ K ε²` (Pbd), `‖W₊[E₊θV̂] - W₊[U]‖ ≤ K ε³`,
`‖Cov₊[θV̂(b);θV̂(Λ\b)]‖ ≤ K ε²` (Fbd).
-/

open MeasureTheory Finset
open NormedSpace (exp)

namespace Rg

variable {𝒜 : Type*} [NormedCommRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]
variable {Ω ι κ : Type*} [MeasurableSpace Ω] [DecidableEq ι] [DecidableEq κ]

/-! ### Pairs -/

/-- Unordered pairs with a property against ordered pairs. -/
theorem lat_pairs {R : Type*} [AddCommMonoid R] (s : Finset ι) (r : Finset ι → Prop) [DecidablePred r]
    (f : ι × ι → R) : ∑ Y ∈ (s.powersetCard 2).filter r, ∑ p ∈ Y.offDiag, f p =
      ∑ p ∈ s.offDiag.filter (fun p => r {p.1, p.2}), f p := by
  rw [sum_sigma']
  have key : ∀ Y : Finset ι, Y.card = 2 → ∀ p ∈ Y.offDiag, ({p.1, p.2} : Finset ι) = Y := by
    intro Y hY p hp
    rw [mem_offDiag] at hp
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hp.1
      · rw [mem_singleton.1 hx]; exact hp.2.1
    · rw [hY, card_pair hp.2.2]
  refine sum_nbij' (fun x => x.2) (fun p => ⟨{p.1, p.2}, p⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Y, p⟩ h
    simp only [mem_sigma, mem_filter, mem_powersetCard] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [mem_filter, key Y h2 p h4]
    exact ⟨offDiag_mono h1 h4, h3⟩
  · intro p h
    rw [mem_filter, mem_offDiag] at h
    simp only [mem_sigma, mem_filter, mem_powersetCard, mem_offDiag, mem_insert, mem_singleton]
    refine ⟨⟨⟨?_, card_pair h.1.2.2⟩, h.2⟩, by simp, by simp, h.1.2.2⟩
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact h.1.1
    · rw [mem_singleton.1 hx]; exact h.1.2.1
  · rintro ⟨Y, p⟩ h
    simp only [mem_sigma, mem_filter, mem_powersetCard] at h
    simp only [key Y h.1.1.2 p h.2]
  · intro p _; rfl
  · intro x _; rfl

/-- The blocks `b ∈ Λ` in the polymer `X` of the next scale. -/
def lat_in (Λ : Finset ι) (cl : ι → κ) (X : Finset κ) : Finset ι := Λ.filter fun b => cl b ∈ X

/-- One or two blocks with closure `X`. -/
def lat_Ys (Λ : Finset ι) (cl : ι → κ) (X : Finset κ) : Finset (Finset ι) :=
  (lat_in Λ cl X).powerset.filter fun Y => Y.image cl = X ∧ (Y.card = 1 ∨ Y.card = 2)

/-- What (one) and (two) contribute to the leading order. -/
noncomputable def lat_c (Λ : Finset ι) (q : ι → ι → 𝒜) (Y : Finset ι) : 𝒜 :=
  if Y.card = 1 then -((1 / 2 : ℝ) • ∑ b ∈ Y, ∑ b' ∈ Λ.erase b, q b b')
  else (1 / 2 : ℝ) • ∑ p ∈ Y.offDiag, q p.1 p.2

/-- `ϖ_B(X)` of (varpi), for the bilinear form `q(b,b') = Cov₊[θV̂(b);θV̂(b')]`. -/
noncomputable def lat_vq (Λ : Finset ι) (cl : ι → κ) (q : ι → ι → 𝒜) (B : κ) (X : Finset κ) : 𝒜 :=
  if X = {B} then -((1 / 2 : ℝ) • ∑ b ∈ lat_in Λ cl {B}, ∑ b' ∈ Λ.filter (fun b' => cl b' ≠ B), q b b')
  else if X.card = 2 ∧ B ∈ X then
    (1 / 2 : ℝ) • ∑ b ∈ lat_in Λ cl {B}, ∑ b' ∈ lat_in Λ cl (X.erase B), q b b'
  else 0

omit [CompleteSpace 𝒜] in
/-- The contributions of (one) and (two) to `X` add up to `ϖ(X)`. -/
theorem lat_varpi_sum (Λ : Finset ι) (cl : ι → κ) (q : ι → ι → 𝒜) (X : Finset κ) :
    ∑ Y ∈ lat_Ys Λ cl X, lat_c Λ q Y = ∑ B ∈ X, lat_vq Λ cl q B X := by
  set s := lat_in Λ cl X with hs
  have hdec : lat_Ys Λ cl X = (s.powersetCard 1).filter (fun Y => Y.image cl = X)
      ∪ (s.powersetCard 2).filter (fun Y => Y.image cl = X) := by
    ext Y
    simp only [lat_Ys, mem_filter, mem_powerset, mem_union, mem_powersetCard]
    tauto
  have hdis : Disjoint ((s.powersetCard 1).filter (fun Y => Y.image cl = X))
      ((s.powersetCard 2).filter (fun Y => Y.image cl = X)) := by
    rw [disjoint_left]
    intro Y h1 h2
    simp only [mem_filter, mem_powersetCard] at h1 h2
    omega
  have h2 : ∑ Y ∈ (s.powersetCard 2).filter (fun Y => Y.image cl = X), lat_c Λ q Y =
      (1 / 2 : ℝ) • ∑ p ∈ s.offDiag.filter (fun p => ({cl p.1, cl p.2} : Finset κ) = X), q p.1 p.2 := by
    have h := lat_pairs s (fun Y => Y.image cl = X) (fun p => q p.1 p.2)
    simp only [image_insert, image_singleton] at h
    rw [← h, smul_sum]
    refine sum_congr rfl fun Y hY => ?_
    simp only [mem_filter, mem_powersetCard] at hY
    rw [lat_c, ite_eq_right (by omega)]
  rw [hdec, sum_union hdis, h2]
  have hoff : ∀ (P : ι → ι → Prop) [∀ b b', Decidable (P b b')],
      ∑ p ∈ s.offDiag.filter (fun p => P p.1 p.2), q p.1 p.2 =
        ∑ b ∈ s, ∑ b' ∈ (s.erase b).filter (fun b' => P b b'), q b b' := by
    intro P _
    rw [sum_sigma']
    refine sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_offDiag] at hp
      simp only [mem_sigma, mem_filter, mem_erase]
      exact ⟨hp.1.1, ⟨hp.1.2.2.symm, hp.1.2.1⟩, hp.2⟩
    · rintro ⟨b, b'⟩ hp
      simp only [mem_sigma, mem_filter, mem_erase] at hp
      simp only [mem_filter, mem_offDiag]
      exact ⟨⟨hp.1, hp.2.1.2, hp.2.1.1.symm⟩, hp.2.2⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  rw [hoff (fun b b' => ({cl b, cl b'} : Finset κ) = X)]
  by_cases h1 : X.card = 1
  · obtain ⟨B, rfl⟩ := card_eq_one.1 h1
    have hB : ∀ b ∈ s, cl b = B := fun b hb => by
      have := (mem_filter.1 hb).2; simpa using this
    have hs1 : ∑ Y ∈ (s.powersetCard 1).filter (fun Y => Y.image cl = {B}), lat_c Λ q Y =
        ∑ b ∈ s, -((1 / 2 : ℝ) • ∑ b' ∈ Λ.erase b, q b b') := by
      have : (s.powersetCard 1).filter (fun Y => Y.image cl = {B}) = s.image fun b => {b} := by
        ext Y
        simp only [mem_filter, mem_powersetCard, mem_image]
        constructor
        · rintro ⟨⟨h, hc⟩, -⟩
          obtain ⟨b, rfl⟩ := card_eq_one.1 hc
          exact ⟨b, by simpa using h, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          simp [hb, hB b hb]
      rw [this, sum_image (by simp)]
      refine sum_congr rfl fun b _ => ?_
      simp [lat_c]
    rw [hs1, sum_singleton, lat_vq, ite_eq_left rfl, smul_sum, ← sum_add_distrib, smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun b hb => ?_
    have hf : (s.erase b).filter (fun b' => ({cl b, cl b'} : Finset κ) = {B}) = s.erase b := by
      refine filter_true_of_mem fun b' hb' => ?_
      rw [hB b hb, hB b' (mem_of_mem_erase hb')]; simp
    have hΛ : Λ.erase b = s.erase b ∪ Λ.filter (fun b' => cl b' ≠ B) := by
      ext x
      simp only [mem_erase, mem_union, mem_filter, hs, lat_in, mem_singleton]
      have := hB b hb
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : cl x = B
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h2, h3⟩
      · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨fun h => h2 (h ▸ this), h1⟩
    have hd : Disjoint (s.erase b) (Λ.filter (fun b' => cl b' ≠ B)) := by
      rw [disjoint_left]
      intro x hx hx'
      exact (mem_filter.1 hx').2 (hB x (mem_of_mem_erase hx))
    rw [hf, hΛ, sum_union hd]
    module
  · have hs1 : (s.powersetCard 1).filter (fun Y => Y.image cl = X) = ∅ := by
      refine filter_eq_empty_iff.2 fun Y hY h => h1 ?_
      obtain ⟨b, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hY).2
      rw [← h]; simp
    rw [hs1, sum_empty, zero_add]
    by_cases h2' : X.card = 2
    · have hv : ∀ B ∈ X, lat_vq Λ cl q B X =
          (1 / 2 : ℝ) • ∑ b ∈ lat_in Λ cl {B}, ∑ b' ∈ lat_in Λ cl (X.erase B), q b b' := by
        intro B hB
        rw [lat_vq, ite_eq_right (fun h => h1 (by rw [h]; simp)), ite_eq_left ⟨h2', hB⟩]
      rw [sum_congr rfl hv, ← smul_sum]
      congr 1
      have hfib : ∑ b ∈ s, ∑ b' ∈ (s.erase b).filter (fun b' => ({cl b, cl b'} : Finset κ) = X), q b b' =
          ∑ B ∈ X, ∑ b ∈ s.filter (fun b => cl b = B),
            ∑ b' ∈ (s.erase b).filter (fun b' => ({cl b, cl b'} : Finset κ) = X), q b b' :=
        (sum_fiberwise_of_maps_to (fun b hb => (mem_filter.1 hb).2) _).symm
      rw [hfib]
      refine sum_congr rfl fun B hB => ?_
      have e1 : s.filter (fun b => cl b = B) = lat_in Λ cl {B} := by
        ext x
        simp only [hs, lat_in, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hB⟩, h3⟩
      rw [e1]
      refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
      have hbB : cl b = B := by have := (mem_filter.1 hb).2; simpa using this
      ext x
      simp only [hs, lat_in, mem_filter, mem_erase, hbB]
      constructor
      · rintro ⟨⟨-, h4, h5⟩, h6⟩
        refine ⟨h4, fun h => h1 ?_, h5⟩
        rw [← h6, h]; simp
      · rintro ⟨h4, h5, h6⟩
        refine ⟨⟨fun h => h5 (h ▸ hbB), h4, h6⟩, ?_⟩
        refine eq_of_subset_of_card_le ?_ (by rw [h2', card_pair (Ne.symm h5)])
        intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact hB
        · rw [mem_singleton.1 hy]; exact h6
    · have : ∀ b ∈ s, (s.erase b).filter (fun b' => ({cl b, cl b'} : Finset κ) = X) = ∅ := by
        intro b _
        refine filter_eq_empty_iff.2 fun b' _ h => ?_
        have hc : X.card ≤ 2 := h ▸ card_le_two
        have h0 : X.card ≠ 0 := by rw [← h]; simp
        omega
      rw [sum_eq_zero fun b hb => by rw [this b hb, sum_empty], smul_zero]
      symm
      refine sum_eq_zero fun B hB => ?_
      rw [lat_vq, ite_eq_right (fun h => h1 (by rw [h]; simp)), ite_eq_right (fun h => h2' h.1)]

/-! ### The bound -/

/-- `Ĩ(b) = e^(-U(b)) (1 + W₊[U](b))`. -/
noncomputable def lat_It (U Wu : ι → 𝒜) (b : ι) : 𝒜 := exp (-U b) * (1 + Wu b)

/-- `K^(3,0)(X)`: the part of `K^(3)(X)` without `K^(2)` and with one or two factors `δI`. -/
noncomputable def lat_K30 (μ : Measure Ω) (Λ : Finset ι) (cl : ι → κ) (v w : ι → Ω → 𝒜) (U Wu : ι → 𝒜)
    (X : Finset κ) : 𝒜 :=
  ∑ Y ∈ lat_Ys Λ cl X, (∏ b ∈ lat_in Λ cl X \ Y, lat_It U Wu b) * ∫ ω, ∏ b ∈ Y, lat_dI v w U Wu b ω ∂μ

/-- `ϖ_B(X)` of (varpi): `-½ Cov₊[θV̂(B);θV̂(Λ\B)]` for `X = B`, `½ Cov₊[θV̂(B);θV̂(B')]` for
`X = B ∪ B'`, and zero otherwise. -/
noncomputable def lat_varpi (μ : Measure Ω) (Λ : Finset ι) (cl : ι → κ) (v : ι → Ω → 𝒜) (B : κ)
    (X : Finset κ) : 𝒜 :=
  if X = {B} then -((1 / 2 : ℝ) • lat_cov μ (fun ω => ∑ b ∈ lat_in Λ cl {B}, v b ω)
      (fun ω => ∑ b' ∈ Λ.filter (fun b' => cl b' ≠ B), v b' ω))
  else if X.card = 2 ∧ B ∈ X then
    (1 / 2 : ℝ) • lat_cov μ (fun ω => ∑ b ∈ lat_in Λ cl {B}, v b ω)
      (fun ω => ∑ b' ∈ lat_in Λ cl (X.erase B), v b' ω)
  else 0

omit [CompleteSpace 𝒜] [DecidableEq ι] in
theorem lat_cov_comm (μ : Measure Ω) (f g : Ω → 𝒜) : lat_cov μ f g = lat_cov μ g f := by
  simp only [lat_cov, mul_comm]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Λ : Finset ι} {v w : ι → Ω → 𝒜}
  {U P Wu Wp : ι → 𝒜} {ξ : Ω → ℝ} {ε M : ℝ}

omit [CompleteSpace 𝒜] [DecidableEq ι] in
theorem lat_cov_sums (S : lat_Step μ Λ v w U P Wu Wp ξ ε M) {s t : Finset ι} (hs : s ⊆ Λ) (ht : t ⊆ Λ) :
    lat_cov μ (fun ω => ∑ b ∈ s, v b ω) (fun ω => ∑ b' ∈ t, v b' ω) =
      ∑ b ∈ s, ∑ b' ∈ t, lat_cov μ (v b) (v b') := by
  have h : ∀ b ∈ s, ∑ b' ∈ t, lat_cov μ (v b) (v b') =
      lat_cov μ (v b) (fun ω => ∑ b' ∈ t, v b' ω) := fun b hb => (S.cov_sum (hs hb) ht).symm
  rw [sum_congr rfl h]
  unfold lat_cov
  simp only [sum_mul]
  have hi : ∀ b ∈ s, Integrable (fun ω => v b ω * ∑ b' ∈ t, v b' ω) μ := fun b hb => by
    simp only [mul_sum]
    exact integrable_finsetSum _ fun b' hb' => S.ivv (hs hb) (ht hb')
  rw [integral_finsetSum _ hi, integral_finsetSum _ fun b hb => S.iv (hs hb), sum_mul, sum_sub_distrib]

omit [CompleteSpace 𝒜] in
theorem lat_varpi_eq (S : lat_Step μ Λ v w U P Wu Wp ξ ε M) (cl : ι → κ) (B : κ) (X : Finset κ) :
    lat_varpi μ Λ cl v B X = lat_vq Λ cl (fun b b' => lat_cov μ (v b) (v b')) B X := by
  unfold lat_varpi lat_vq
  have h1 : ∀ Z, lat_in Λ cl Z ⊆ Λ := fun Z => filter_subset _ _
  rw [lat_cov_sums S (h1 _) (filter_subset _ _), lat_cov_sums S (h1 _) (h1 _)]

/-- **The bound (third).** -/
theorem lat_third (S : lat_Step μ Λ v w U P Wu Wp ξ ε M) (cl : ι → κ) (X : Finset κ) {K J : ℝ}
    (hJ0 : 0 ≤ J) (hK : 1 ≤ K) (hε : ε ≤ 1) (hKU : ∀ b ∈ Λ, ‖exp (-U b)‖ ≤ K) (hKW : ∀ b ∈ Λ, ‖Wu b‖ ≤ K * ε ^ 2)
    (hP : ∀ b ∈ Λ, ‖P b‖ ≤ K * ε ^ 2) (hWW : ∀ b ∈ Λ, ‖Wp b - Wu b‖ ≤ K * ε ^ 3)
    (hF : ∀ b ∈ Λ, ‖lat_cov μ (v b) (fun ω => ∑ b' ∈ Λ.erase b, v b' ω)‖ ≤ K * ε ^ 2)
    (hJ : ∀ Y ∈ lat_Ys Λ cl X, ‖∏ b ∈ lat_in Λ cl X \ Y, lat_It U Wu b‖ ≤ J) :
    ‖lat_K30 μ Λ cl v w U Wu X
        - (∏ b ∈ lat_in Λ cl X, lat_It U Wu b) * ∑ B ∈ X, lat_varpi μ Λ cl v B X‖
      ≤ if X.card ≤ 2 then 22 * J * K ^ 6 * M * ((lat_in Λ cl X).card : ℝ) ^ 2 * ε ^ 3 else 0 := by
  classical
  have h0 := S.ε0
  have hM : 1 ≤ M := by
    refine le_trans ?_ S.mom
    have h1 : ∫ _ω, (1:ℝ) ∂μ ≤ ∫ ω, ξ ω ^ 6 ∂μ :=
      integral_mono (integrable_const _) S.int fun ω => one_le_pow₀ (S.one_le ω)
    simpa using h1
  set q : ι → ι → 𝒜 := fun b b' => lat_cov μ (v b) (v b') with hq
  have hsub : ∀ Y ∈ lat_Ys Λ cl X, Y ⊆ lat_in Λ cl X := fun Y hY =>
    mem_powerset.1 (mem_filter.1 hY).1
  have hin : lat_in Λ cl X ⊆ Λ := filter_subset _ _
  -- the estimate for one `Y`
  have hY : ∀ Y ∈ lat_Ys Λ cl X,
      ‖(∏ b ∈ lat_in Λ cl X \ Y, lat_It U Wu b) * ∫ ω, ∏ b ∈ Y, lat_dI v w U Wu b ω ∂μ
        - (∏ b ∈ lat_in Λ cl X, lat_It U Wu b) * lat_c Λ q Y‖ ≤ 22 * J * K ^ 6 * M * ε ^ 3 := by
    intro Y hYm
    have hYs := hsub Y hYm
    have hJY := hJ Y hYm
    have hJ0 : 0 ≤ J := (norm_nonneg _).trans hJY
    rw [← prod_sdiff hYs, mul_assoc, ← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    have e2 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0 hε (by norm_num)
    have e3 : 0 ≤ ε ^ 3 := by positivity
    have k16 : ∀ n ≤ 6, K ^ n ≤ K ^ 6 := fun n hn => pow_le_pow_right₀ hK hn
    have kM : ∀ n ≤ 6, K ^ n * ε ^ 3 ≤ K ^ 6 * M * ε ^ 3 := fun n hn => by
      have : K ^ n ≤ K ^ 6 * M := (k16 n hn).trans (le_mul_of_one_le_right (by positivity) hM)
      exact mul_le_mul_of_nonneg_right this e3
    have k0 : M * ε ^ 3 ≤ K ^ 6 * M * ε ^ 3 := by
      have : M ≤ K ^ 6 * M := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hK)
      exact mul_le_mul_of_nonneg_right this e3
    suffices h : ‖(∫ ω, ∏ b ∈ Y, lat_dI v w U Wu b ω ∂μ) - (∏ b ∈ Y, lat_It U Wu b) * lat_c Λ q Y‖ ≤
        22 * (K ^ 6 * M * ε ^ 3) by
      calc _ ≤ J * (22 * (K ^ 6 * M * ε ^ 3)) := mul_le_mul hJY h (norm_nonneg _) hJ0
        _ = _ := by ring
    rcases (mem_filter.1 hYm).2.2 with hc | hc
    · obtain ⟨b, rfl⟩ := card_eq_one.1 hc
      have hb : b ∈ Λ := hin (hYs (mem_singleton_self b))
      have hcb : lat_c Λ q {b} = -((1 / 2 : ℝ) • lat_cov μ (v b) (fun ω => ∑ b' ∈ Λ.erase b, v b' ω)) := by
        rw [S.cov_sum hb (erase_subset _ _)]; simp [lat_c, hq]
      simp only [prod_singleton]
      rw [lat_one S hb, hcb]
      set c := lat_cov μ (v b) (fun ω => ∑ b' ∈ Λ.erase b, v b' ω) with hcdef
      have hcn : ‖(1 / 2 : ℝ) • c‖ ≤ K * ε ^ 2 := by
        rw [norm_smul]
        have := hF b hb
        have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        rw [h2]; have := norm_nonneg c; linarith
      have hPn : ‖(1 / 2 : ℝ) • P b ^ 2‖ ≤ K ^ 2 * ε ^ 3 := by
        rw [norm_smul]
        have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        have h3 : ‖P b ^ 2‖ ≤ (K * ε ^ 2) ^ 2 :=
          (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) (hP b hb) 2)
        rw [h2]
        have h4 : (K * ε ^ 2) ^ 2 ≤ K ^ 2 * ε ^ 3 := by
          rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
        have := norm_nonneg (P b ^ 2)
        linarith
      have a3 := (S.bd (S.mA3 hb) (by positivity) (by norm_num) (S.bA3 hb)).2
      have a4 := (S.bd (S.mew hb) (by positivity) (by norm_num) (S.bew hb)).2
      have hsplit : exp (-U b) * (-((1 / 2 : ℝ) • c) + (Wp b - Wu b) + (1 / 2 : ℝ) • P b ^ 2)
          + ∫ ω, lat_A3 v U b ω ∂μ + ∫ ω, lat_ew v w U b ω ∂μ - lat_It U Wu b * -((1 / 2 : ℝ) • c) =
          exp (-U b) * (Wu b * ((1 / 2 : ℝ) • c) + (Wp b - Wu b) + (1 / 2 : ℝ) • P b ^ 2)
          + ∫ ω, lat_A3 v U b ω ∂μ + ∫ ω, lat_ew v w U b ω ∂μ := by
        rw [lat_It]; ring
      rw [hsplit]
      have b1 : ‖Wu b * ((1 / 2 : ℝ) • c)‖ ≤ K ^ 2 * ε ^ 3 := by
        refine (norm_mul_le _ _).trans ?_
        calc _ ≤ (K * ε ^ 2) * (K * ε ^ 2) := mul_le_mul (hKW b hb) hcn (norm_nonneg _) (by positivity)
          _ = K ^ 2 * ε ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
      have b2 : ‖exp (-U b) * (Wu b * ((1 / 2 : ℝ) • c) + (Wp b - Wu b) + (1 / 2 : ℝ) • P b ^ 2)‖ ≤
          K * (K ^ 2 * ε ^ 3 + K * ε ^ 3 + K ^ 2 * ε ^ 3) := by
        refine (norm_mul_le _ _).trans (mul_le_mul (hKU b hb) ?_ (norm_nonneg _) (by positivity))
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 (hWW b hb))) hPn)
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b2 a3)) a4).trans ?_)
      have r3 := kM 3 (by norm_num)
      have r2 := kM 2 (by norm_num)
      have : 0 ≤ K ^ 6 * M * ε ^ 3 := by positivity
      linarith
    · obtain ⟨b, b', hne, rfl⟩ := card_eq_two.1 hc
      have hb : b ∈ Λ := hin (hYs (by simp))
      have hb' : b' ∈ Λ := hin (hYs (by simp))
      have hcb : lat_c Λ q {b, b'} = lat_cov μ (v b) (v b') := by
        have ho : ({b, b'} : Finset ι).offDiag = {(b, b'), (b', b)} := by
          ext ⟨x, y⟩
          simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl, h⟩ <;> simp_all
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hne, hne.symm]
        rw [lat_c, ite_eq_right (by omega), ho, sum_pair (by simp [hne])]
        simp only [hq]
        rw [lat_cov_comm μ (v b') (v b), ← two_smul ℝ, smul_smul]; norm_num
      rw [hcb]
      simp only [prod_pair hne]
      rw [lat_two S hK hKU hKW hε hb hb']
      set c := lat_cov μ (v b) (v b') with hcdef
      have hcn : ‖c‖ ≤ 2 * K ^ 2 * M * ε ^ 2 := by
        rw [hcdef, S.cov_eq hb hb']
        have i1 := (S.bd ((S.md hb).mul (S.md hb')) (C := ε ^ 2) (by positivity) (n := 2) (by norm_num)
          fun ω => by
            refine (norm_mul_le _ _).trans ?_
            have hx : 0 ≤ ξ ω := zero_le_one.trans (S.one_le ω)
            calc _ ≤ (ε * ξ ω) * (ε * ξ ω) :=
                  mul_le_mul (S.dV b hb ω) (S.dV b' hb' ω) (norm_nonneg _) (by positivity)
              _ = _ := by ring).2
        have i2 : ‖P b * P b'‖ ≤ (K * ε ^ 2) * (K * ε ^ 2) :=
          (norm_mul_le _ _).trans (mul_le_mul (hP b hb) (hP b' hb') (norm_nonneg _) (by positivity))
        have i3 : (K * ε ^ 2) * (K * ε ^ 2) ≤ K ^ 2 * M * ε ^ 2 := by
          have : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε (by norm_num)
          have h5 : ε ^ 4 ≤ M * ε ^ 2 := this.trans (le_mul_of_one_le_left (by positivity) hM)
          calc _ = K ^ 2 * ε ^ 4 := by ring
            _ ≤ K ^ 2 * (M * ε ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
            _ = _ := by ring
        have i4 : ε ^ 2 * M ≤ K ^ 2 * M * ε ^ 2 := by
          have : 1 ≤ K ^ 2 := one_le_pow₀ hK
          have h5 : 0 ≤ ε ^ 2 * M := by positivity
          nlinarith
        refine (norm_sub_le _ _).trans ((add_le_add i1 i2).trans ?_)
        linarith
      have hsplit : exp (-U b) * exp (-U b') * (c + P b * P b') + ∫ ω, lat_E2 v w U Wu b b' ω ∂μ
          - lat_It U Wu b * lat_It U Wu b' * c =
          exp (-U b) * exp (-U b') * (P b * P b' - (Wu b + Wu b' + Wu b * Wu b') * c)
            + ∫ ω, lat_E2 v w U Wu b b' ω ∂μ := by
        rw [lat_It, lat_It]; ring
      rw [hsplit]
      have a5 := (S.bd (S.mE2 hb hb') (by positivity) le_rfl (S.bE2 hK hKU hKW hε hb hb')).2
      have b0 : ‖exp (-U b) * exp (-U b')‖ ≤ K * K :=
        (norm_mul_le _ _).trans (mul_le_mul (hKU b hb) (hKU b' hb') (norm_nonneg _) (by positivity))
      have b1 : ‖P b * P b'‖ ≤ K ^ 2 * ε ^ 3 := by
        refine (norm_mul_le _ _).trans ?_
        calc _ ≤ (K * ε ^ 2) * (K * ε ^ 2) :=
              mul_le_mul (hP b hb) (hP b' hb') (norm_nonneg _) (by positivity)
          _ = K ^ 2 * ε ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
      have b2 : ‖Wu b + Wu b' + Wu b * Wu b'‖ ≤ 3 * K ^ 2 * ε ^ 2 := by
        have j1 := hKW b hb
        have j2 := hKW b' hb'
        have j3 : ‖Wu b * Wu b'‖ ≤ (K * ε ^ 2) * (K * ε ^ 2) :=
          (norm_mul_le _ _).trans (mul_le_mul j1 j2 (norm_nonneg _) (by positivity))
        have j4 : K * ε ^ 2 ≤ K ^ 2 * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        have j5 : (K * ε ^ 2) * (K * ε ^ 2) ≤ K ^ 2 * ε ^ 2 := by
          have : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hε (by norm_num)
          calc _ = K ^ 2 * ε ^ 4 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        linarith
      have b3 : ‖(Wu b + Wu b' + Wu b * Wu b') * c‖ ≤ 6 * K ^ 4 * M * ε ^ 3 := by
        refine (norm_mul_le _ _).trans ?_
        calc _ ≤ (3 * K ^ 2 * ε ^ 2) * (2 * K ^ 2 * M * ε ^ 2) :=
              mul_le_mul b2 hcn (norm_nonneg _) (by positivity)
          _ = 6 * K ^ 4 * M * ε ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
      have b4 : ‖exp (-U b) * exp (-U b') * (P b * P b' - (Wu b + Wu b' + Wu b * Wu b') * c)‖ ≤
          K * K * (K ^ 2 * ε ^ 3 + 6 * K ^ 4 * M * ε ^ 3) :=
        (norm_mul_le _ _).trans (mul_le_mul b0 ((norm_sub_le _ _).trans (add_le_add b1 b3))
          (norm_nonneg _) (by positivity))
      refine (norm_add_le _ _).trans ((add_le_add b4 a5).trans ?_)
      have r4 := kM 4 (by norm_num)
      have r5 : K ^ 4 * M * ε ^ 3 ≤ K ^ 6 * M * ε ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (k16 4 (by norm_num)) (by linarith)) e3
      nlinarith
  -- the sum
  have hsum : lat_K30 μ Λ cl v w U Wu X
        - (∏ b ∈ lat_in Λ cl X, lat_It U Wu b) * ∑ B ∈ X, lat_varpi μ Λ cl v B X =
      ∑ Y ∈ lat_Ys Λ cl X, ((∏ b ∈ lat_in Λ cl X \ Y, lat_It U Wu b)
          * ∫ ω, ∏ b ∈ Y, lat_dI v w U Wu b ω ∂μ
        - (∏ b ∈ lat_in Λ cl X, lat_It U Wu b) * lat_c Λ q Y) := by
    rw [sum_congr rfl fun B _ => lat_varpi_eq S cl B X, ← lat_varpi_sum, mul_sum, lat_K30,
      sum_sub_distrib]
  rw [hsum]
  have hcard : (lat_Ys Λ cl X).card ≤ (lat_in Λ cl X).card ^ 2 := by
    set s := lat_in Λ cl X
    have h1 : lat_Ys Λ cl X ⊆ (s ×ˢ s).image fun p => {p.1, p.2} := by
      intro Y hY
      have hYs := hsub Y hY
      rw [mem_image]
      rcases (mem_filter.1 hY).2.2 with hc | hc
      · obtain ⟨b, rfl⟩ := card_eq_one.1 hc
        exact ⟨(b, b), by simpa using hYs, by simp⟩
      · obtain ⟨b, b', -, rfl⟩ := card_eq_two.1 hc
        exact ⟨(b, b'), by simp only [mem_product]; exact ⟨hYs (by simp), hYs (by simp)⟩, rfl⟩
    refine (card_le_card h1).trans (card_image_le.trans ?_)
    rw [card_product, pow_two]
  split_ifs with hX
  · refine (norm_sum_le_of_le _ hY).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc' : ((lat_Ys Λ cl X).card : ℝ) ≤ ((lat_in Λ cl X).card : ℝ) ^ 2 := by exact_mod_cast hcard
    rcases (lat_Ys Λ cl X).eq_empty_or_nonempty with he | ⟨Y, hYm⟩
    · rw [he] at hc' ⊢
      simp only [card_empty, Nat.cast_zero, zero_mul]
      positivity
    · calc _ ≤ ((lat_in Λ cl X).card : ℝ) ^ 2 * (22 * J * K ^ 6 * M * ε ^ 3) :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring
  · have : lat_Ys Λ cl X = ∅ := by
      refine filter_eq_empty_iff.2 fun Y _ h => hX ?_
      rw [← h.1]
      refine card_image_le.trans ?_
      rcases h.2 with h | h <;> omega
    simp [this]

end Rg
