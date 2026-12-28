import FixedCoupling.RgNorm7
import FixedCoupling.RgNorm5

/-!
(T7), Proposition 3 of `notes/t1_t7_localisation.md`, for the lattice norms and the regulators on
the torus `(ℤ/M)^d`: `norm_T7_G` (regulators `G^γ`) and `norm_T7_cG` (regulators `𝒢^(γ)`).

`F a X` is a family of activities with `a` in a topological space, `X` in a finite set `ι` of polymers,
`bX X` the set of the blocks of `X`. `Y X = ⋃_(b ⊂ X) nb b` contains the sites on which `F a X` may
depend (the note: `X^□`, contained in the union of the `b^(□,1)`). If the norm at `v h`, `v = 1/θ > 1`,
is bounded by `K w(X) Reg_γ(X)` uniformly in `a`, and `a ↦ F a X φ` is continuous at `a₀` for every
`(X, φ)`, then `F a → F a₀` in the norm at `h` with weight `w'(X) Reg_γ'(X)`, `γ' > γ`.

For `𝒢` the blocks must have side at least 2: `hside` says that `b` contains a site and its neighbours
in the `d` coordinate directions of the chart. No Sobolev or gluing lemma is assumed: what is needed
of them is proved here with constants that depend on everything except `a`.

Differences: torus only (for `ℤ⁴` see `norm_T7`; the reduction to finitely many polymers by
translations and by the weights is its hypothesis `htail`). On the torus there are finitely many
polymers, so the weights `w = A^α`, `w' = A^α'` may be any positive numbers, and `α' < α` is not
needed. The torus may have any dimension.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {d M : ℕ} [NeZero M] {β : Type*}
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem norm_sup_le_Phi {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) (f : norm_Site d M → ℝ) :
    ‖f‖ ≤ h * norm_Phi h R P f :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => norm_abs_le_Phi hh P f x

omit [NeZero M] in
open Classical in
/-- A field that is bounded on `Y` is bounded up to a function that vanishes on `Y`. -/
theorem norm_cut {Y : Set (norm_Site d M)} {φ : norm_Site d M → ℝ} {ρ : ℝ} [NeZero M] (hρ : 0 ≤ ρ)
    (h : ∀ x ∈ Y, |φ x| ≤ ρ) : ∃ u ∈ norm_van Y, ‖φ + u‖ ≤ ρ := by
  refine ⟨fun x => if x ∈ Y then 0 else -φ x, fun x hx => by simp [hx], ?_⟩
  refine (pi_norm_le_iff_of_nonneg hρ).2 fun x => ?_
  by_cases hx : x ∈ Y
  · simpa [hx] using h x hx
  · simpa [hx] using hρ

/-- The union of the neighbourhoods of the blocks. -/
def norm_nbU (nb : β → Set (norm_Site d M)) (X : Finset β) : Set (norm_Site d M) :=
  {x | ∃ b ∈ X, x ∈ nb b}

section G

variable {l R : ℝ≥0} {P : ℕ} {nb : β → Set (norm_Site d M)} {X : Finset β}

theorem norm_G_rpow (γ : ℝ) (φ : norm_Site d M → ℝ) :
    norm_G l R P nb X (fun _ => φ) ^ γ
      = Real.exp (γ * ∑ b ∈ X, norm_PhiY l R P (nb b) φ ^ 2) := by
  rw [norm_G, ← Real.exp_mul, mul_comm]

/-- Steps 2 and 3 for `G`. -/
theorem norm_G_coer (hl : l ≠ 0) {γ γ' : ℝ} (hγ' : 0 < γ') (hγ : γ < γ')
    (ε : ℝ) (hε : 0 < ε) : ∃ ρ c : ℝ, 0 < c ∧ ∀ φ : norm_Site d M → ℝ,
      norm_G l R P nb X (fun _ => φ) ^ γ ≤ ε * norm_G l R P nb X (fun _ => φ) ^ γ' ∨
      (c ≤ norm_G l R P nb X (fun _ => φ) ^ γ' ∧ ∃ u ∈ norm_van (norm_nbU nb X), ‖φ + u‖ ≤ ρ) := by
  set r := max (-Real.log ε / (γ' - γ)) 0 with hr
  have hd : 0 < γ' - γ := by linarith
  refine ⟨l * Real.sqrt r, 1, one_pos, fun φ => ?_⟩
  simp only [norm_G_rpow]
  set S := ∑ b ∈ X, norm_PhiY l R P (nb b) φ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : r ≤ S
  · left
    have h1 : -Real.log ε ≤ S * (γ' - γ) :=
      (div_le_iff₀ hd).1 ((le_max_left _ _).trans h)
    calc Real.exp (γ * S) ≤ Real.exp (Real.log ε + γ' * S) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hε]
  · right
    push Not at h
    refine ⟨Real.one_le_exp (by positivity), norm_cut (by positivity) ?_⟩
    rintro x ⟨b, hb, hx⟩
    refine (norm_abs_le_PhiY (R := R) hl P φ hx).trans ?_
    gcongr
    refine Real.le_sqrt_of_sq_le ?_
    exact (Finset.single_le_sum (f := fun b => norm_PhiY l R P (nb b) φ ^ 2)
      (fun _ _ => sq_nonneg _) hb).trans h.le

theorem norm_PhiY_ball (l R : ℝ≥0) (P : ℕ) : ∃ C, 0 < C ∧ ∀ (Y : Set (norm_Site d M))
    (φ : norm_Site d M → ℝ), norm_PhiY l R P Y φ ≤ C * ‖φ‖ := by
  obtain ⟨C, hC, h⟩ := norm_fin_bound (norm_Phi l R P : Seminorm ℝ (norm_Site d M → ℝ))
  exact ⟨C, hC, fun Y φ => (norm_inf_le _ _ φ).trans (h φ)⟩

theorem norm_G_ball {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) :
    ∃ C, ∀ φ ∈ Metric.closedBall (0 : norm_Site d M → ℝ) ρ,
      norm_G l R P nb X (fun _ => φ) ^ γ ≤ C := by
  obtain ⟨C, hC, h⟩ := norm_PhiY_ball (d := d) (M := M) l R P
  refine ⟨Real.exp (γ * ∑ _b ∈ X, (C * ρ) ^ 2), fun φ hφ => ?_⟩
  rw [mem_closedBall_zero_iff] at hφ
  rw [norm_G_rpow]
  gcongr with b _
  exact (h _ φ).trans (by gcongr)

/-- **(T7)** for the regulators `G^γ`. -/
theorem norm_T7_G {𝒜 : Type*} [TopologicalSpace 𝒜] {ι : Type*} [Finite ι] (bX : ι → Finset β)
    {h : ℝ≥0} (hh : h ≠ 0) (hl : l ≠ 0) {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ < 1)
    {F : 𝒜 → ι → (norm_Site d M → ℝ) → A} (hF : ∀ a X, ContDiff ℝ ∞ (F a X))
    (hY : ∀ a X, norm_Dep (F a X) (norm_nbU nb (bX X)))
    {w w' : ι → ℝ} (hw : ∀ X, 0 < w X) (hw' : ∀ X, 0 < w' X) {γ γ' : ℝ} (hγ : 0 < γ) (hγ' : γ < γ')
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ a X φ, norm_T (θ • norm_Phi h R P) (F a X) φ
      ≤ ENNReal.ofReal (K * w X * norm_G l R P nb (bX X) (fun _ => φ) ^ γ))
    (a₀ : 𝒜) (hc : ∀ X φ, ContinuousAt (fun a => F a X φ) a₀) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ X φ, norm_T (norm_Phi h R P) (fun y => F a X y - F a₀ X y) φ
      ≤ ENNReal.ofReal (ε * (w' X * norm_G l R P nb (bX X) (fun _ => φ) ^ γ')) := by
  have hpos : ∀ (γ : ℝ) X φ, 0 < norm_G l R P nb (bX X) (fun _ => φ) ^ γ := fun γ X φ => by
    rw [norm_G_rpow]; exact Real.exp_pos _
  exact norm_T7 (E := fun _ : ι => norm_Site d M → ℝ) (fun _ => norm_Phi h R P)
    (fun _ => ⟨h, by positivity, norm_sup_le_Phi hh P⟩) hθ hθ1 hF (hF a₀)
    (fun X => norm_van (norm_nbU nb (bX X))) (fun a X => norm_Dep_van (hY a X))
    (fun X => norm_Dep_van (hY a₀ X)) hw hw' (hpos γ) (hpos γ') hK hb (hb a₀) (fun X φ => hc X φ)
    (fun _ _ => Set.toFinite _)
    (fun X φ => by
      rw [norm_G_rpow, norm_G_rpow]
      have : 0 ≤ ∑ b ∈ bX X, norm_PhiY l R P (nb b) φ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      gcongr)
    (fun X ρ => norm_G_ball hγ ρ) (fun X ε hε => norm_G_coer hl (hγ.trans hγ') hγ' ε hε) ε hε

end G

section cG

variable {l R 𝔥 : ℝ≥0} {P : ℕ} {κ : ℝ} {bl : β → Finset (norm_Site d M)}
  {nb : β → Set (norm_Site d M)} {c : β → norm_Site d M → Fin d → ℝ} {X : Finset β}

theorem norm_cG_eq (γ : ℝ) (φ : norm_Site d M → ℝ) :
    norm_cG κ 𝔥 l R P bl nb c γ X (fun _ => φ)
      = Real.exp (γ / 2 * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) φ ^ 2
        - κ / γ * ∑ b ∈ X, norm_avg (bl b) 𝔥 φ) := by
  rw [norm_cG, norm_H, norm_Gt, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1; ring

omit [NeZero M] in
theorem norm_avg_nonneg (S : Finset (norm_Site d M)) (h : ℝ≥0) (φ : norm_Site d M → ℝ) :
    0 ≤ norm_avg S h φ := by unfold norm_avg; positivity

omit [NeZero M] in
theorem norm_abs_le_avg {S : Finset (norm_Site d M)} {h : ℝ≥0} (hh : h ≠ 0) {φ : norm_Site d M → ℝ}
    {r : ℝ} (hr : norm_avg S h φ ≤ r) {x : norm_Site d M} (hx : x ∈ S) :
    |φ x| ≤ h * Real.sqrt (r * S.card) := by
  have hh' : (0 : ℝ) < h := by positivity
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  rw [norm_avg, div_le_iff₀ hc] at hr
  have h1 : (φ x / h) ^ 2 ≤ r * S.card :=
    (Finset.single_le_sum (f := fun x => (φ x / h) ^ 2) (fun _ _ => sq_nonneg _) hx).trans hr
  have h2 := Real.abs_le_sqrt h1
  rwa [abs_div, abs_of_pos hh', div_le_iff₀' hh'] at h2

/-- Bound of the field on `nb b` by the average over `b` and the seminorm modulo affine functions.
A qualitative form of the Sobolev bound for blocks of side at least 2. -/
theorem norm_sob (hl : l ≠ 0) (h𝔥 : 𝔥 ≠ 0) (P : ℕ) {S : Finset (norm_Site d M)}
    {Y : Set (norm_Site d M)} (hSY : ↑S ⊆ Y) (e : norm_Site d M → Fin d → ℝ)
    (hside : ∃ x₀ ∈ S, ∀ i, ∃ y ∈ S, ∀ k, e y k = e x₀ k + if k = i then 1 else 0) (r : ℝ) :
    ∃ K, ∀ φ : norm_Site d M → ℝ, norm_avg S 𝔥 φ ≤ r → norm_PhiA l R P Y e φ ≤ r →
      ∀ x ∈ Y, |φ x| ≤ K := by
  obtain ⟨x₀, hx₀, hy⟩ := hside
  choose y hyS hye using hy
  set K₁ := (𝔥 : ℝ) * Real.sqrt (r * S.card) + l * (r + 1) with hK₁
  set D := ∑ x, ∑ i, |e x i - e x₀ i| with hD
  refine ⟨l * (r + 1) + K₁ + 2 * K₁ * D, fun φ h1 h2 x hx => ?_⟩
  obtain ⟨u, ⟨α, B, hu⟩, hup⟩ := norm_inf_lt _ _ φ (show _ < r + 1 by
    exact lt_of_le_of_lt h2 (by linarith))
  have h3 : ∀ x, |φ x + u x| ≤ l * (r + 1) := fun x =>
    (norm_abs_le_Phi (R := R) hl P (φ + u) x).trans (by gcongr)
  have h4 : ∀ x ∈ S, |u x| ≤ K₁ := by
    intro x hx
    have := norm_abs_le_avg h𝔥 h1 hx
    calc |u x| = |(φ x + u x) - φ x| := by congr 1; ring
      _ ≤ |φ x + u x| + |φ x| := abs_sub _ _
      _ ≤ K₁ := by have := h3 x; linarith
  have h5 : ∀ i, |B i| ≤ 2 * K₁ := by
    intro i
    have h6 : u (y i) - u x₀ = B i := by
      rw [hu _ (hSY (hyS i)), hu _ (hSY hx₀)]
      simp [hye, mul_add, Finset.sum_add_distrib]
    rw [← h6]
    exact (abs_sub _ _).trans (by have := h4 _ (hyS i); have := h4 _ hx₀; linarith)
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (h4 x₀ hx₀)
  have h7 : |u x| ≤ K₁ + 2 * K₁ * D := by
    have h8 : u x = u x₀ + ∑ i, B i * (e x i - e x₀ i) := by
      rw [hu _ hx, hu _ (hSY hx₀)]
      simp [mul_sub, Finset.sum_sub_distrib]
    have h9 : ∑ i, |e x i - e x₀ i| ≤ D :=
      Finset.single_le_sum (f := fun x => ∑ i, |e x i - e x₀ i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    rw [h8]
    refine (abs_add_le _ _).trans (add_le_add (h4 _ hx₀) ?_)
    calc |∑ i, B i * (e x i - e x₀ i)| ≤ ∑ i, |B i * (e x i - e x₀ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2 * K₁ * |e x i - e x₀ i| :=
          Finset.sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact h5 i
      _ = 2 * K₁ * ∑ i, |e x i - e x₀ i| := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  calc |φ x| = |(φ x + u x) - u x| := by congr 1; ring
    _ ≤ |φ x + u x| + |u x| := abs_sub _ _
    _ ≤ _ := by have := h3 x; linarith

/-- Steps 2 and 3 for `𝒢`. -/
theorem norm_cG_coer (hl : l ≠ 0) (h𝔥 : 𝔥 ≠ 0) (hκ : 0 < κ) (hbn : ∀ b, ↑(bl b) ⊆ nb b)
    (hside : ∀ b, ∃ x₀ ∈ bl b, ∀ i, ∃ y ∈ bl b, ∀ k, c b y k = c b x₀ k + if k = i then 1 else 0)
    {γ γ' : ℝ} (hγ0 : 0 < γ) (hγ : γ < γ') (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ q : ℝ, 0 < q ∧ ∀ φ : norm_Site d M → ℝ,
      norm_cG κ 𝔥 l R P bl nb c γ X (fun _ => φ)
        ≤ ε * norm_cG κ 𝔥 l R P bl nb c γ' X (fun _ => φ) ∨
      (q ≤ norm_cG κ 𝔥 l R P bl nb c γ' X (fun _ => φ) ∧
        ∃ u ∈ norm_van (norm_nbU nb X), ‖φ + u‖ ≤ ρ) := by
  have hγ' : 0 < γ' := hγ0.trans hγ
  set m := min ((γ' - γ) / 2) (κ / γ - κ / γ') with hm
  have hm0 : 0 < m := by
    refine lt_min (by linarith) (sub_pos.2 ?_)
    gcongr
  set r := max (-Real.log ε / m) 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  choose K hK using fun b => norm_sob (R := R) hl h𝔥 P (hbn b) (c b) (hside b) r
  set ρ := ∑ b ∈ X, max (K b) 0 with hρ
  refine ⟨ρ, Real.exp (-(κ / γ' * r)), Real.exp_pos _, fun φ => ?_⟩
  simp only [norm_cG_eq]
  set S := ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) φ ^ 2 with hS
  set T := ∑ b ∈ X, norm_avg (bl b) 𝔥 φ with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_avg_nonneg _ _ _
  by_cases h : r ≤ S + T
  · left
    have h1 : -Real.log ε ≤ (S + T) * m := (div_le_iff₀ hm0).1 ((le_max_left _ _).trans h)
    have h2 : S * m ≤ S * ((γ' - γ) / 2) := by gcongr; exact min_le_left _ _
    have h3 : T * m ≤ T * (κ / γ - κ / γ') := by gcongr; exact min_le_right _ _
    calc _ ≤ Real.exp (Real.log ε + (γ' / 2 * S - κ / γ' * T)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hε]
  · right
    push Not at h
    constructor
    · refine Real.exp_le_exp.2 ?_
      have h1 : κ / γ' * T ≤ κ / γ' * r := by gcongr; linarith
      have h2 : 0 ≤ γ' / 2 * S := by positivity
      linarith
    · refine norm_cut (Finset.sum_nonneg fun _ _ => le_max_right _ _) ?_
      rintro x ⟨b, hb, hx⟩
      have h1 : norm_avg (bl b) 𝔥 φ ≤ r :=
        (Finset.single_le_sum (f := fun b => norm_avg (bl b) 𝔥 φ)
          (fun _ _ => norm_avg_nonneg _ _ _) hb).trans (by linarith)
      have h2 : norm_PhiA l R P (nb b) (c b) φ ^ 2 ≤ r :=
        (Finset.single_le_sum (f := fun b => norm_PhiA l R P (nb b) (c b) φ ^ 2)
          (fun _ _ => sq_nonneg _) hb).trans (by linarith)
      have h3 : norm_PhiA l R P (nb b) (c b) φ ≤ r := by
        by_contra h4
        push Not at h4
        nlinarith
      exact (hK b φ h1 h3 x hx).trans ((le_max_left _ _).trans
        (Finset.single_le_sum (f := fun b => max (K b) 0) (fun _ _ => le_max_right _ _) hb))

theorem norm_cG_ball (hκ : 0 < κ) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) :
    ∃ C, ∀ φ ∈ Metric.closedBall (0 : norm_Site d M → ℝ) ρ,
      norm_cG κ 𝔥 l R P bl nb c γ X (fun _ => φ) ≤ C := by
  obtain ⟨C, hC, h⟩ := norm_PhiY_ball (d := d) (M := M) l R P
  refine ⟨Real.exp (γ / 2 * ∑ _b ∈ X, (C * ρ) ^ 2), fun φ hφ => ?_⟩
  rw [mem_closedBall_zero_iff] at hφ
  rw [norm_cG_eq]
  refine Real.exp_le_exp.2 ((sub_le_self _ ?_).trans ?_)
  · have : 0 ≤ ∑ b ∈ X, norm_avg (bl b) 𝔥 φ := Finset.sum_nonneg fun _ _ => norm_avg_nonneg _ _ _
    positivity
  · gcongr with b _
    exact (norm_PhiA_le l R P (nb b) (c b) φ).trans ((h _ φ).trans (by gcongr))

/-- **(T7)** for the regulators `𝒢^(γ)`, on blocks of side at least 2. -/
theorem norm_T7_cG {𝒜 : Type*} [TopologicalSpace 𝒜] {ι : Type*} [Finite ι] (bX : ι → Finset β)
    {h : ℝ≥0} (hh : h ≠ 0) (hl : l ≠ 0) (h𝔥 : 𝔥 ≠ 0) (hκ : 0 < κ) (hbn : ∀ b, ↑(bl b) ⊆ nb b)
    (hside : ∀ b, ∃ x₀ ∈ bl b, ∀ i, ∃ y ∈ bl b, ∀ k, c b y k = c b x₀ k + if k = i then 1 else 0)
    {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ < 1)
    {F : 𝒜 → ι → (norm_Site d M → ℝ) → A} (hF : ∀ a X, ContDiff ℝ ∞ (F a X))
    (hY : ∀ a X, norm_Dep (F a X) (norm_nbU nb (bX X)))
    {w w' : ι → ℝ} (hw : ∀ X, 0 < w X) (hw' : ∀ X, 0 < w' X) {γ γ' : ℝ} (hγ : 0 < γ) (hγ' : γ < γ')
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ a X φ, norm_T (θ • norm_Phi h R P) (F a X) φ
      ≤ ENNReal.ofReal (K * w X * norm_cG κ 𝔥 l R P bl nb c γ (bX X) (fun _ => φ)))
    (a₀ : 𝒜) (hc : ∀ X φ, ContinuousAt (fun a => F a X φ) a₀) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ X φ, norm_T (norm_Phi h R P) (fun y => F a X y - F a₀ X y) φ
      ≤ ENNReal.ofReal (ε * (w' X * norm_cG κ 𝔥 l R P bl nb c γ' (bX X) (fun _ => φ))) := by
  have hpos : ∀ (γ : ℝ) X φ, 0 < norm_cG κ 𝔥 l R P bl nb c γ (bX X) (fun _ => φ) := fun γ X φ => by
    rw [norm_cG_eq]; exact Real.exp_pos _
  exact norm_T7 (E := fun _ : ι => norm_Site d M → ℝ) (fun _ => norm_Phi h R P)
    (fun _ => ⟨h, by positivity, norm_sup_le_Phi hh P⟩) hθ hθ1 hF (hF a₀)
    (fun X => norm_van (norm_nbU nb (bX X))) (fun a X => norm_Dep_van (hY a X))
    (fun X => norm_Dep_van (hY a₀ X)) hw hw' (hpos γ) (hpos γ') hK hb (hb a₀) (fun X φ => hc X φ)
    (fun _ _ => Set.toFinite _)
    (fun X φ => by
      rw [norm_cG_eq, norm_cG_eq]
      have h1 : 0 ≤ ∑ b ∈ bX X, norm_PhiA l R P (nb b) (c b) φ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ b ∈ bX X, norm_avg (bl b) 𝔥 φ :=
        Finset.sum_nonneg fun _ _ => norm_avg_nonneg _ _ _
      gcongr)
    (fun X ρ => norm_cG_ball hκ hγ ρ)
    (fun X ε hε => norm_cG_coer hl h𝔥 hκ hbn hside hγ hγ' ε hε) ε hε

end cG

end Rg
