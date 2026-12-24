module

public import DSTriviality.BrokenB

/-!
# Broken phase and transport: the statements for lattice `φ⁴` and Ising models

The theorems of `notes/broken_phase_notes.md` (Theorems A, B and C) and `notes/transport_notes.md` (Theorems 1 and 2, Proposition 3), without hypotheses from the literature: the GHS inequality and the absence of zeros (Lee-Yang) are
proved for these laws in `GhsMono.lean` and `LyLaw.lean`.

All systems are finite; `n` numbers a sequence of them, with any index sets, weights `w > 0`, ferromagnetic couplings and bare parameters.  None of these theorems says that the unchanged lattice in its broken phase
has Gaussian limits: Theorems B, 1 and 2 are about lattices with an added term, and Theorem C and Proposition 3 are equivalences.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace DSTriviality.Src

open Spin PhiFour

/-- The single-site law of a lattice `φ⁴` model with a positive coupling, or of the Ising model. -/
def IsModel (ρ : Measure ℝ) : Prop := (∃ l mu : ℝ, 0 < l ∧ ρ = phi4 l mu) ∨ ρ = ising 1

lemma IsModel.law {ρ : Measure ℝ} (h : IsModel ρ) : Law ρ := by
  rcases h with ⟨l, mu, hl, rfl⟩ | rfl
  exacts [phi4_law hl mu, ising_law 1]

lemma IsModel.four {ρ : Measure ℝ} (h : IsModel ρ) : Four ρ := by
  rcases h with ⟨l, mu, hl, rfl⟩ | rfl
  exacts [four_phi4 hl mu, four_ising]

lemma IsModel.ly {ρ : Measure ℝ} (h : IsModel ρ) : LY.{0} ρ := by
  rcases h with ⟨l, mu, hl, rfl⟩ | rfl
  exacts [ly_phi4 hl mu, ly_ising]

/-- **Theorem A.**  In a source `J ≥ h > r > 0`, the `n`-th cumulant of a smeared field with `|f| ≤ 1`, `n ≥ 2`, is at most `n! r^(2-n)` times the variance of `∑ w_x |f_x| φ_x` in the source `J - r`. -/
theorem broken_cumulants {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : IsModel ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {w J : ι → ℝ} (w0 : ∀ x, 0 < w x) {h r : ℝ} (hJ : ∀ x, h ≤ J x)
    (r0 : 0 < r) (rh : r < h) {f : ι → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖cu (st ρ K fun x => w x * J x) (fun x => w x * f x) n‖ ≤ n.factorial * (vr (st ρ K fun x => w x * (J x - r)) (fun x => w x * ‖f x‖) / r ^ (n - 2)) :=
  theoremA hρ.law hρ.ly hρ.four h0 w0 hJ r0 rh hf hn

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ρ : ℕ → Measure ℝ} {M : ∀ n, Matrix (ι n) (ι n) ℝ} {w : ∀ n, ι n → ℝ}

/-- **Theorem B** (a lattice with `(δ/2) X²` added, `X = ∑ w_x φ_x`, `δ → 0`, `δ m(1) → ∞`, bounded `V(1)`).  `plus` is the law of the field given that the random uniform source is positive.  The lattice is the average of
`plus` and its mirror image; given the positive sign, all weak limits of finitely many smeared fields, centred with the means of the original lattice in a uniform source `t_n → ∞`, are Gaussian; and `X > 0` with probability tending
to one. -/
theorem broken_two_vacua (hρ : ∀ n, IsModel (ρ n)) (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) (w0 : ∀ n x, 0 < w n x) {δ : ℕ → ℝ} {V : ℝ} (d0 : ∀ n, 0 < δ n) (dz : Tendsto δ atTop (𝓝 0)) (hV : ∀ n, vX (ρ n) (M n) (w n) 1 ≤ V)
    (hm : Tendsto (fun n => δ n * mX (ρ n) (M n) (w n) 1) atTop atTop) :
    (∀ n, ∀ f : (ι n → ℝ) → ℝ, Tm nsq f → Tm nsq (fun φ => f (-φ)) → ∫ φ, f φ ∂st (ρ n) (M n + δ n • Matrix.of fun x y => w n x * w n y) 0
      = 1 / 2 * ∫ φ, f φ ∂plus (ρ n) (M n) (w n) (δ n) + 1 / 2 * ∫ φ, f (-φ) ∂plus (ρ n) (M n) (w n) (δ n)) ∧
    (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ GaussLim (fun n => plus (ρ n) (M n) (w n) (δ n)) w fun n => mn (st (ρ n) (M n) (t n • w n))) ∧
    Tendsto (fun n => (plus (ρ n) (M n) (w n) (δ n)).real {φ | lin (w n) φ ≤ 0}) atTop (𝓝 0) := by
  obtain ⟨t, a, -, b, c⟩ := theorem_b (fun n => (hρ n).law) (fun n => (hρ n).ly) (fun n => (hρ n).four) h0 w0 d0 dz hV hm
  exact ⟨fun n f hf hf' => two_signs (hρ n).law (M n) (w n) (d0 n) hf hf', ⟨t, a, b⟩, c⟩

/-- **Theorem C** (the unchanged lattice in a uniform source `s_n → 0`, with bounded variance `V_n(s_n)` of `X`).  All weak limits of finitely many smeared fields, centred with their means, are Gaussian if and only if
`V_n(h₁) - V_n(h) → 0` for all fixed `0 < h₁ < h`. -/
theorem broken_one_vacuum (hρ : ∀ n, IsModel (ρ n)) (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) (w0 : ∀ n x, 0 < w n x) {s : ℕ → ℝ} {V : ℝ} (s0 : ∀ n, 0 ≤ s n) (sz : Tendsto s atTop (𝓝 0)) (hV : ∀ n, vX (ρ n) (M n) (w n) (s n) ≤ V) :
    AllGauss (fun n => st (ρ n) (M n) (s n • w n)) w (fun n => mn (st (ρ n) (M n) (s n • w n))) ↔
      ∀ h₁ h : ℝ, 0 < h₁ → h₁ < h → Tendsto (fun n => vX (ρ n) (M n) (w n) h₁ - vX (ρ n) (M n) (w n) h) atTop (𝓝 0) :=
  (theorem_c (fun n => (hρ n).law) (fun n => (hρ n).four) h0 w0 s0 sz hV).1

/-- **Theorem 1 of the transport notes** (a lattice with a vanishing multiple of `X²` added). -/
theorem broken_square (hρ : ∀ n, IsModel (ρ n)) (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) (w0 : ∀ n x, 0 < w n x) (hm : Tendsto (fun n => mX (ρ n) (M n) (w n) 1) atTop atTop) :
    ∃ (δ κ : ℕ → ℝ) (P : ℕ → Measure ℝ), Tendsto δ atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
    (∀ᶠ n in atTop, 0 < δ n ∧ IsProbabilityMeasure (P n) ∧ MeasurePreserving (fun s : ℝ => -s) (P n) (P n) ∧
      ∀ f : (ι n → ℝ) → ℝ, Tm nsq f → ∫ φ, f φ ∂st (ρ n) (M n + δ n • Matrix.of fun x y => w n x * w n y) 0 = ∫ s, (∫ φ, f φ ∂st (ρ n) (M n) (s • w n)) ∂P n) ∧
    Tendsto (fun n => (P n).real {s | |s| ≤ κ n / 2}) atTop (𝓝 0) ∧
    ∀ k : ℕ, 3 ≤ k → ∀ ε > 0, ∀ᶠ n in atTop, ∀ s : ℝ, κ n / 2 ≤ |s| → ∀ f : ι n → ℂ, (∀ x, ‖f x‖ ≤ 1) → ‖cu (st (ρ n) (M n) (s • w n)) (fun x => w n x * f x) k‖ ≤ ε :=
  theorem_one (fun n => (hρ n).law) (fun n => (hρ n).ly) (fun n => (hρ n).four) h0 w0 hm

/-- **Theorem 2 of the transport notes** (a lattice with an added term `(τ/2) ∑∑ w_x w_y K_xy φ_x φ_y`, `τ → 0`). -/
theorem broken_kernel (hρ : ∀ n, IsModel (ρ n)) (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) (w0 : ∀ n x, 0 < w n x) {K : ∀ n, Matrix (ι n) (ι n) ℝ} (Ks : ∀ n x y, K n x y = K n y x) (K0 : ∀ n x y, 0 ≤ K n x y)
    {κ τ h L : ℕ → ℝ} {V : ℝ} (κ0 : ∀ n, 0 ≤ κ n) (hK : ∀ n x y, K n x y ≤ κ n) (t0 : ∀ n, 0 ≤ τ n) (hh : ∀ n, 0 ≤ h n) (L0 : ∀ n, 0 < L n) (B1 : Tendsto (fun n => τ n * κ n) atTop (𝓝 0))
    (B2 : ∀ n, ∀ s ∈ Set.Icc 0 (τ n), vr (st (ρ n) (M n + s • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) (w n) ≤ V)
    (B3 : ∀ n x, L n ≤ τ n * ∑ y, w n y * K n x y * mn (st (ρ n) (M n) (h n • w n)) y) (B3' : Tendsto L atTop atTop) :
    ∃ J : ∀ n, ι n → ℝ, (∀ n x, h n + L n ≤ J n x) ∧
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ f : ι n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
        |lg (st (ρ n) (M n + τ n • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) (fun x => w n x * f x)
          - (lin (fun x => w n x * f x) (mn (st (ρ n) (M n) fun x => w n x * J n x)) + 1 / 2 * vr (st (ρ n) (M n) fun x => w n x * J n x) fun x => w n x * f x)| ≤ ε) ∧
      GaussLim (fun n => st (ρ n) (M n + τ n • Matrix.of fun x y => w n x * w n y * K n x y) (h n • w n)) w fun n => mn (st (ρ n) (M n) fun x => w n x * J n x) :=
  theorem_two (fun n => (hρ n).law) (fun n => (hρ n).ly) (fun n => (hρ n).four) h0 w0 Ks K0 κ0 hK t0 hh L0 B1 B2 B3 B3'

/-- **Proposition 3 of the transport notes** (the unchanged `φ⁴` lattice, with the mass parameter raised by `τ → 0`).  The path `H` of sources exists; and for every such path, all weak limits of the smeared fields
are Gaussian if and only if the integrated response of the local variance is asymptotically linear plus quadratic. -/
theorem broken_plain {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h0 : ∀ n x y, x ≠ y → 0 ≤ M n x y) (w0 : ∀ n x, 0 < w n x) {τ h L : ℕ → ℝ} {V χ : ℝ} (χ0 : 0 ≤ χ) (t0 : ∀ n, 0 ≤ τ n) (hh : ∀ n, 0 ≤ h n) (L0 : ∀ n, 0 < L n)
    (tz : Tendsto τ atTop (𝓝 0)) (B2 : ∀ n, ∀ s ∈ Set.Icc 0 (τ n), vr (st (phi4 (l n) (mu n)) (M n + s • Matrix.diagonal (w n)) (h n • w n)) (w n) ≤ V)
    (B3 : ∀ n x, L n ≤ τ n * mn (st (phi4 (l n) (mu n)) (M n) (h n • w n)) x) (B3' : Tendsto L atTop atTop) :
    (∃ H : ∀ n, ℝ → ι n → ℝ, ∀ n, Flow (phi4 (l n) (mu n)) (M n) (Matrix.diagonal (w n)) (τ n) (h n • w n) (H n)) ∧
    ∀ H : ∀ n, ℝ → ι n → ℝ, (∀ n, Flow (phi4 (l n) (mu n)) (M n) (Matrix.diagonal (w n)) (τ n) (h n • w n) (H n)) →
      (∀ n, ∀ s ∈ Set.Icc 0 (τ n), ∀ x, ∑ z, w n z * cv (st (phi4 (l n) (mu n)) (M n + s • Matrix.diagonal (w n)) (H n s)) x z ≤ χ) →
      (AllGauss (fun n => st (phi4 (l n) (mu n)) (M n + τ n • Matrix.diagonal (w n)) (h n • w n)) w (fun n => mn (st (phi4 (l n) (mu n)) (M n + τ n • Matrix.diagonal (w n)) (h n • w n))) ↔
        LinQuad fun n f => ∫ s in (0:ℝ)..τ n, bs (w n) (st (phi4 (l n) (mu n)) (M n + s • Matrix.diagonal (w n)) (H n s)) (st (phi4 (l n) (mu n)) (M n + s • Matrix.diagonal (w n)) (H n s + fun x => w n x * f x))) := by
  have m : ∀ n, IsModel (phi4 (l n) (mu n)) := fun n => .inl ⟨_, _, hl n, rfl⟩
  constructor
  · choose H hH using fun n => exists_flow (m n).law (m n).four (h0 n) (Q := Matrix.diagonal (w n)) (fun x y => by rw [Matrix.diagonal_apply]; split_ifs; exacts [(w0 n x).le, le_rfl]) (t0 n)
      (H0 := h n • w n) fun x => mul_nonneg (hh n) (w0 n x).le
    exact ⟨H, hH⟩
  · intro H fl Hχ
    exact (prop_three (fun n => (m n).law) (fun n => (m n).ly) (fun n => (m n).four) h0 w0 χ0 t0 hh L0 tz B2 B3 B3' fl Hχ).2.1

end DSTriviality.Src
