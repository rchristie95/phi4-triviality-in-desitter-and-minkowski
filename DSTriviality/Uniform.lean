import DSTriviality.PhiBond

/-!
# `W/S² → 0` uniformly in the bare parameters

The last statement of the main theorems: for fixed `Σ` the supremum of `W/S²` over the bare parameters that satisfy (R) tends to `0` as `a → 0`.  It is written as
`W/S² ≤ ε` for all admissible parameters with `a ≤ a₀(ε)`.  It follows from `phi_w` and `ising_w` by contradiction, along a sequence of bad parameters.
The hypotheses are (C1) to (C6) and the first half of `prop:flat`, uniformly in the admissible parameters.

`ising_sup`: the Ising bond model, all `t ≥ 0`.  `site_sup`, `bond_sup`: the two `φ⁴` models, for bare couplings `λ₀/J² ≥ κ₀` with a fixed `κ₀ > 0`.
The paper treats `λ₀/J² → 0` by a different argument, because `prop:flat` does not cover it; that case is not included here.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Phi4

open Current GS
open Spin (Om)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0}

/-- (R) for the `φ⁴` models. -/
def Resp (Sig : ℝ≥0) (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (phG l mu J t a) a x ≤ Sig * SP J (phG l mu J 0 1) a * ENNReal.ofReal (Om a x)

/-- The uniform statement for any class `A` of parameters `(l, μ, J, t, a)`. -/
theorem phi_sup (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (A : ℝ → ℝ → ℝ≥0 → ℝ × ℝ → ℝ → Prop) (pos : ∀ l mu J t a, A l mu J t a → 0 < a)
    (h : ∃ a₁ > 0, ∀ l mu J t a, A l mu J t a → a ≤ a₁ → PhiInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig l mu a J t)
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l mu J t a, A l mu J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l mu J t a x y).toReal / phG0 l mu J (x - y) - 1| ≤ δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ l mu J t a, A l mu J t a → a ≤ a₀ → WP J (phU l mu J t a) a / SP J (phG l mu J t a) a ^ 2 ≤ ε := by
  by_contra! hc
  choose l mu J t a hA ha hw using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have la : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (pos _ _ _ _ _ (hA n)).le) ha
  have T := phi_w (Sig := Sig) (P := P) (c₀ := c₀) (c₅ := c₅) C0 c0 h4 h6 (l := l) (mu := mu) (J := J) (t := t) la
    (by obtain ⟨a₁, h1, h⟩ := h
        exact (la.eventually (ge_mem_nhds h1)).mono fun n hn => h _ _ _ _ _ (hA n) hn)
    (fun ℓ δ hδ => by
      obtain ⟨a₁, h1, h⟩ := flt ℓ δ hδ
      exact (la.eventually (ge_mem_nhds h1)).mono fun n hn => h _ _ _ _ _ (hA n) hn)
  obtain ⟨n, hn⟩ := (T.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.2 (hw n).le)

/-- The parameters of the site model with `λ₀/J² ≥ κ₀`, mass parameter `m l J`, any `t ≥ 0`, and (R) with the constant `Σ`. -/
def SiteAdm (κ₀ : ℝ) (Sig : ℝ≥0) (m : ℝ → ℝ≥0 → ℝ) (l : ℝ) (J : ℝ≥0) (t a : ℝ) : Prop :=
  0 < a ∧ 0 < l ∧ 0 < J ∧ κ₀ ≤ l / (J : ℝ) ^ 2 ∧ 0 ≤ t ∧ Resp Sig l (m l J) J (0, t) a

/-- **The supremum statement for the site model, for bare couplings `λ₀/J² ≥ κ₀`.**  `m l J` stands for the critical mass parameter `μ_c`, and is used only
through (C1) to (C6) and `flt`. -/
theorem site_sup (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {κ₀ : ℝ} {m : ℝ → ℝ≥0 → ℝ}
    (C1 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → ∀ v, v ≠ 0 → J * phG0 l (m l J) J v ≤ C₁ / (nrm v : ℝ) ^ 2)
    (C1' : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → J * phG0 l (m l J) J 0 ≤ C₁)
    (C2 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l (m l J) J v)
    (C3 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → Mono4 (phG0 l (m l J) J))
    (C4 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → Slide (phG0 l (m l J) J) c₄)
    (crit : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → Crit (phG0 l (m l J) J) J P c₀ c₅ c₆)
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l J t a, SiteAdm κ₀ Sig m l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l (m l J) J (0, t) a x y).toReal / phG0 l (m l J) J (x - y) - 1| ≤ δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ l J t a, SiteAdm κ₀ Sig m l J t a → a ≤ a₀ →
      WP J (phU l (m l J) J (0, t) a) a / SP J (phG l (m l J) J (0, t) a) a ^ 2 ≤ ε := by
  obtain ⟨a₀, h0, H⟩ := phi_sup (Sig := Sig) (P := P) (c₀ := c₀) (c₅ := c₅) C0 c0 h4 h6
    (fun l mu J t a => mu = m l J ∧ t.1 = 0 ∧ SiteAdm κ₀ Sig m l J t.2 a) (fun _ _ _ _ _ h => h.2.2.1)
    ⟨1, one_pos, by
      rintro l _ J ⟨_, t⟩ a ⟨rfl, rfl, ha, hl, hJ, hk, ht, hR⟩ _
      exact ⟨⟨hl, ha, ⟨le_rfl, ht⟩, C1 l J hl hJ hk, C1' l J hl hJ hk, C2 l J hl hJ hk, C3 l J hl hJ hk, C4 l J hl hJ hk, crit l J hl hJ hk, hR⟩, by simp⟩⟩
    (fun ℓ δ hδ => by
      obtain ⟨a₁, h1, h⟩ := flt ℓ δ hδ
      refine ⟨a₁, h1, ?_⟩
      rintro l _ J ⟨_, t⟩ a ⟨rfl, rfl, hA⟩
      exact h l J t a hA) hε
  exact ⟨a₀, h0, fun l J t a hA => H l _ J (0, t) a ⟨rfl, rfl, hA⟩⟩

/-- The parameters of the bond model with `λ₀/J² ≥ κ₀`, mass parameter `m l J`, any `t ≥ 0`, and (R) with the constant `Σ`. -/
def BondAdm (κ₀ : ℝ) (Sig : ℝ≥0) (m : ℝ → ℝ≥0 → ℝ) (l : ℝ) (J : ℝ≥0) (t a : ℝ) : Prop :=
  0 < a ∧ 0 < l ∧ 0 < J ∧ κ₀ ≤ l / (J : ℝ) ^ 2 ∧ 0 ≤ t ∧ Resp Sig l (m l J) J (t, 0) a

/-- **The supremum statement for the `φ⁴` bond model, for bare couplings `λ₀/J² ≥ κ₀`.**  `t2` is part of the second half of `prop:flat`. -/
theorem bond_sup (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {κ₀ : ℝ} {m : ℝ → ℝ≥0 → ℝ}
    (C1 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → ∀ v, v ≠ 0 → J * phG0 l (m l J) J v ≤ C₁ / (nrm v : ℝ) ^ 2)
    (C1' : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → J * phG0 l (m l J) J 0 ≤ C₁)
    (C2 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l (m l J) J v)
    (C3 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → Mono4 (phG0 l (m l J) J))
    (C4 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → Slide (phG0 l (m l J) J) c₄)
    (crit : ∀ l (J : ℝ≥0), 0 < l → 0 < J → κ₀ ≤ l / (J : ℝ) ^ 2 → Crit (phG0 l (m l J) J) J P c₀ c₅ c₆)
    (t2 : ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₁ → t * a ^ 2 ≤ 2)
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l (m l J) J (t, 0) a x y).toReal / phG0 l (m l J) J (x - y) - 1| ≤ δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₀ →
      WP J (phU l (m l J) J (t, 0) a) a / SP J (phG l (m l J) J (t, 0) a) a ^ 2 ≤ ε := by
  obtain ⟨a₂, h2, t2⟩ := t2
  obtain ⟨a₀, h0, H⟩ := phi_sup (Sig := Sig) (P := P) (c₀ := c₀) (c₅ := c₅) C0 c0 h4 h6
    (fun l mu J t a => mu = m l J ∧ t.2 = 0 ∧ BondAdm κ₀ Sig m l J t.1 a) (fun _ _ _ _ _ h => h.2.2.1)
    ⟨a₂, h2, by
      rintro l _ J ⟨t, _⟩ a ⟨rfl, rfl, hA⟩ h
      have k := t2 l J t a hA h
      obtain ⟨ha, hl, hJ, hk, ht, hR⟩ := hA
      exact ⟨⟨hl, ha, ⟨ht, le_rfl⟩, C1 l J hl hJ hk, C1' l J hl hJ hk, C2 l J hl hJ hk, C3 l J hl hJ hk, C4 l J hl hJ hk, crit l J hl hJ hk, hR⟩, k⟩⟩
    (fun ℓ δ hδ => by
      obtain ⟨a₁, h1, h⟩ := flt ℓ δ hδ
      refine ⟨a₁, h1, ?_⟩
      rintro l _ J ⟨t, _⟩ a ⟨rfl, rfl, hA⟩
      exact h l J t a hA) hε
  exact ⟨a₀, h0, fun l J t a hA => H l _ J (t, 0) a ⟨rfl, rfl, hA⟩⟩

end DSTriviality.Phi4

namespace DSTriviality.Current

open Spin (Om)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0}

/-- The parameters of the Ising bond model: any `t ≥ 0`, and (R) with the constant `Σ`. -/
def IsingAdm (Sig : ℝ≥0) (J : ℝ≥0) (t a : ℝ) : Prop :=
  0 < a ∧ 0 ≤ t ∧ ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (isG J t a) a x ≤ Sig * SP J (isG J 0 1) a * ENNReal.ofReal (Om a x)

/-- **The supremum statement for the Ising bond model.**  `J` stands for the critical coupling, and is used only through (C1) to (C6), `t2` and `flt`. -/
theorem ising_sup (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {J : ℝ≥0}
    (C1 : ∀ v, v ≠ 0 → J * isG0 J v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * isG0 J 0 ≤ C₁)
    (C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * isG0 J v) (C3 : Mono4 (isG0 J)) (C4 : Slide (isG0 J) c₄) (crit : Crit (isG0 J) J P c₀ c₅ c₆)
    (t2 : ∃ a₁ > 0, ∀ t a, IsingAdm Sig J t a → a ≤ a₁ → t * a ^ 2 ≤ 2)
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ t a, IsingAdm Sig J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(isG J t a x y).toReal / isG0 J (x - y) - 1| ≤ δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ t a, IsingAdm Sig J t a → a ≤ a₀ → WP J (isU J t a) a / SP J (isG J t a) a ^ 2 ≤ ε := by
  by_contra! hc
  choose t a hA ha hw using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have la : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hA n).1.le) ha
  have T := ising_w (Sig := Sig) (P := P) (c₀ := c₀) (c₅ := c₅) C0 c0 h4 h6 (J := fun _ => J) (t := t) la
    (by obtain ⟨a₁, h1, h⟩ := t2
        exact (la.eventually (ge_mem_nhds h1)).mono fun n hn => ⟨(hA n).1, (hA n).2.1, h _ _ (hA n) hn, C1, C1', C2, C3, C4, crit, (hA n).2.2⟩)
    (fun ℓ δ hδ => by
      obtain ⟨a₁, h1, h⟩ := flt ℓ δ hδ
      exact (la.eventually (ge_mem_nhds h1)).mono fun n hn => h _ _ (hA n) hn)
  obtain ⟨n, hn⟩ := (T.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.2 (hw n).le)

end DSTriviality.Current
