module

public import DSTriviality.UrsellMono
public import DSTriviality.PhiState
public import DSTriviality.IsingNewman

/-!
# Monotonicity of `-U₄` for `φ⁴` spins, and couplings with a negative diagonal

* `mon_ising`, `mon_phi`: `-U₄` increases with the couplings, for Ising spins and for `φ⁴` spins (limits of blocks of Ising spins, with the same blocks for both couplings).
* `Nice ρ`: what the comparison of two models needs.  A negative diagonal of the couplings, that is a mass that depends on the site, is moved
  into the single-spin law: `exp(-½ μ φ²) = exp(-½ (μ + U) φ²) exp(½ U φ²)`.
* `nice_ising`, `nice_phi`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Current GS
open Spin (ising ising_law Tm Law G G4 ev)
open PhiFour (pair nsq)

/-- `-U₄`. -/
noncomputable def U4 {ι : Type} [Fintype ι] (ρ : Measure ℝ) (J : Matrix ι ι ℝ) (x y z t : ι) : ℝ :=
  G ρ J x y * G ρ J z t + G ρ J x z * G ρ J y t + G ρ J x t * G ρ J y z - G4 ρ J x y z t

/-- `-U₄` increases with the couplings. -/
def Mon (ρ : Measure ℝ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}, (∀ x y, 0 ≤ A x y) → (∀ x y, A x y ≤ B x y) → (∀ x y, A x y = A y x) →
  (∀ x y, B x y = B y x) → ∀ x y z t, U4 ρ A x y z t ≤ U4 ρ B x y z t

/-- Newman's inequalities. -/
def New (ρ : Measure ℝ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}, (∀ x y, 0 ≤ A x y) → (∀ x y, A x y = A y x) → ∀ {c : ι → ℝ}, (∀ x, 0 ≤ c x) →
  ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) / 2 - (3 * ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) ^ 2 - ev ρ A fun φ => (∑ x, c x * φ x) ^ 4) / 24
      ≤ Real.log (ev ρ A fun φ => Real.exp (∑ x, c x * φ x))
    ∧ Real.log (ev ρ A fun φ => Real.exp (∑ x, c x * φ x)) ≤ ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) / 2

/-! ### Ising spins -/

section ising
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal of the couplings does not matter for Ising spins. -/
lemma ising_diag {A B : Matrix ι ι ℝ} (h : ∀ x y, x ≠ y → A x y = B x y) {f : (ι → ℝ) → ℝ} (hf : Measurable f) : ev (ising 1) A f = ev (ising 1) B f := by
  set c := ∑ x, (A x x - B x x) / 2 with hc
  have e : ∀ s : ι → ZMod 2, pair A (fun x => sg (s x)) = pair B (fun x => sg (s x)) + c := fun s => by
    have sq1 : ∀ a : ZMod 2, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
    have k : ∀ x y, A x y * sg (s x) * sg (s y) = B x y * sg (s x) * sg (s y) + if x = y then A x x - B x x else 0 := fun x y => by
      by_cases k : x = y
      · subst k; rw [ite_eq_left rfl, mul_assoc, mul_assoc, sq1]; ring
      · rw [ite_eq_right k, h x y k, add_zero]
    unfold PhiFour.pair
    simp only [k, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [hc, ← sum_div]; ring
  have i : ∀ g : (ι → ℝ) → ℝ, Measurable g → ∫ φ, g φ * Real.exp (pair A φ) ∂Spin.free ι (ising 1) = Real.exp c * ∫ φ, g φ * Real.exp (pair B φ) ∂Spin.free ι (ising 1) := fun g hg => by
    rw [free_ising (f := fun φ => g φ * Real.exp (pair A φ)) (hg.mul (PhiFour.measurable_pair _).exp), free_ising (f := fun φ => g φ * Real.exp (pair B φ)) (hg.mul (PhiFour.measurable_pair _).exp), mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [e, Real.exp_add]; ring
  have i1 := i (fun _ => 1) measurable_const
  simp only [one_mul] at i1
  unfold Spin.ev
  rw [i f hf, i1, mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- Couplings as weights of the edges. -/
noncomputable def edg (A : Matrix ι ι ℝ) (hs : ∀ x y, A x y = A y x) : Sym2 ι → ℝ≥0 :=
  Sym2.lift ⟨fun x y => if x = y then 0 else (A x y).toNNReal, fun x y => by simp only [eq_comm (a := y), hs y x]⟩

omit [Fintype ι] in
lemma edg_mk (A : Matrix ι ι ℝ) (hs : ∀ x y, A x y = A y x) (x y : ι) : edg A hs s(x, y) = if x = y then 0 else (A x y).toNNReal := rfl

lemma rc_ev {A : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ A x y) (hs : ∀ x y, A x y = A y x) {f : (ι → ℝ) → ℝ} (hf : Measurable f) (n : 0 ≤ ev (ising 1) A f) (C : ι → ZMod 2)
    (hC : ∀ s : ι → ZMod 2, f (fun x => sg (s x)) = chi C s) : rc (edg A hs) C = ev (ising 1) A f := by
  unfold rc
  rw [cr_ising (edg A hs) (fun x => by simp [edg_mk]) C hf hC]
  have : ev (ising 1) (fun x y => (edg A hs s(x, y) : ℝ)) f = ev (ising 1) A f := ising_diag (fun x y h => by
    rw [edg_mk, ite_eq_right h, Real.coe_toNNReal _ (h0 x y)]) hf
  rw [this, ENNReal.toReal_ofReal n]

lemma U4_ur {A : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ A x y) (hs : ∀ x y, A x y = A y x) (x y z t : ι) : U4 (ising 1) A x y z t = ur (edg A hs) x y z t := by
  have L := ising_law 1
  have g : ∀ x y, G (ising 1) A x y = rc (edg A hs) (dl x + dl y) := fun x y =>
    (rc_ev h0 hs (f := fun φ => φ x * φ y) (by fun_prop) (Spin.G_nonneg L h0 x y) _ fun s => by rw [chi_add, chi_dl, chi_dl]).symm
  have g4 : G4 (ising 1) A x y z t = rc (edg A hs) (dl x + dl y + (dl z + dl t)) :=
    (rc_ev h0 hs (f := fun φ => φ x * φ y * (φ z * φ t)) (by fun_prop) (Spin.G4_nonneg L h0 x y z t) _ fun s => by rw [chi_add, chi_add, chi_add, chi_dl, chi_dl, chi_dl, chi_dl]).symm
  unfold U4 ur
  simp only [g, g4]

end ising

theorem mon_ising : Mon (ising 1) := by
  intro ι _ _ A B h0 h sA sB x y z t
  rw [U4_ur h0 sA, U4_ur (fun x y => (h0 x y).trans (h x y)) sB]
  refine ursell_mono (fun e => ?_) x y z t
  induction e using Sym2.ind with
  | _ u v =>
    rw [edg_mk, edg_mk]
    split_ifs
    · exact le_rfl
    · exact Real.toNNReal_le_toNNReal (h u v)

theorem new_ising : New (ising 1) := by
  intro ι _ _ A h0 hs c hc
  have := LeeYang.ising_newman (K := A) h0 hs hc 1
  simpa using this

/-! ### `φ⁴` spins -/

/-- `u4` as a real number. -/
lemma u4_ur {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0) (p q r s : S) : u4 K p q r s = ENNReal.ofReal (ur K p q r s) := by
  have e : ∀ C, cr K C = ENNReal.ofReal (rc K C) := fun C => (ENNReal.ofReal_toReal (cr_top K C)).symm
  have n : ∀ C, 0 ≤ rc K C := fun C => ENNReal.toReal_nonneg
  have m := fun C D => mul_nonneg (n C) (n D)
  unfold u4 ur
  simp only [e]
  rw [ENNReal.ofReal_sub _ (n _), ENNReal.ofReal_add (add_nonneg (m _ _) (m _ _)) (m _ _), ENNReal.ofReal_add (m _ _) (m _ _), ENNReal.ofReal_mul (n _), ENNReal.ofReal_mul (n _), ENNReal.ofReal_mul (n _)]

/-- `-U₄` of the block spins, in the block law and in the Ising system. -/
lemma U4_bl {V : Type} [Fintype V] [DecidableEq V] {l mu : ℝ} {b : ℕ} {θ Q : ℝ≥0} (hθ : (θ : ℝ) = GS.th (mu * al l ^ 2) b)
    (hQ : (Q : ℝ) = al l / be b ^ 3) (C : Matrix V V ℝ) (Cn : V → V → ℝ≥0) (c0 : ∀ x y, (Cn x y : ℝ) = C x y) (sC : ∀ x y, Cn x y = Cn y x) (x y z t : V) :
    U4 (bl l mu b) C x y z t = (U4B (KB θ Q Cn sC b) Q x y z t).toReal := by
  set K := KB θ Q Cn sC b with hK
  have E : ∀ {f : (V → ℝ) → ℝ}, Measurable f → ev (ising 1) (KM K) (fun φ => f fun x => Q * ∑ i, φ (x, i)) = ev (bl l mu b) C f := fun hf => by
    have := ev_block (θ := θ) (Q := Q) (J := Cn) (sJ := sC) (b := b) hf
    rw [hθ, hQ, show (fun x y => (Cn x y : ℝ)) = C from funext fun x => funext fun y => c0 x y] at this
    simp only [hQ]
    exact this
  have L := ising_law 1
  have g : ∀ x y, GG K Q x y = ENNReal.ofReal (G (bl l mu b) C x y) := fun x y => by
    rw [GG_ev _ (fun p => KB_diag p)]; exact congrArg ENNReal.ofReal (E (f := fun φ => φ x * φ y) (by fun_prop))
  have g4 : F4 K Q x y z t = ENNReal.ofReal (G4 (bl l mu b) C x y z t) := by
    rw [F4_ev _ (fun p => KB_diag p)]; exact congrArg ENNReal.ofReal (E (f := fun φ => φ x * φ y * (φ z * φ t)) (by fun_prop))
  have n : ∀ x y, 0 ≤ G (bl l mu b) C x y := fun x y => by
    have := E (f := fun φ => φ x * φ y) (by fun_prop)
    unfold G; rw [← this]
    have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i)) = ∑ i, ∑ j, (Q : ℝ) ^ 2 * (φ (x, i) * φ (y, j)) := fun φ => by
      rw [show ∀ q A B : ℝ, q * A * (q * B) = q ^ 2 * (A * B) from fun q A B => by ring, sum_mul_sum]
      simp only [mul_sum]
    have t : ∀ i j, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 2 * (φ (x, i) * φ (y, j)) := fun i j => (Tm.const _).mul ((Spin.tm_coord _).mul (Spin.tm_coord _))
    simp only [e]
    rw [Spin.ev_sum L _ _ fun i => Tm.sum PhiFour.nsq_nonneg _ fun j => t i j]
    simp only [Spin.ev_sum L _ _ fun j => t _ j, Spin.ev_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (by positivity) (Spin.G_nonneg L (KM_nonneg K) _ _)
  have n4 : 0 ≤ G4 (bl l mu b) C x y z t := by
    have := E (f := fun φ => φ x * φ y * (φ z * φ t)) (by fun_prop)
    unfold G4; rw [← this]
    have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i)) * ((Q * ∑ i, φ (z, i)) * (Q * ∑ i, φ (t, i)))
        = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ) ^ 4 * (φ (x, i) * φ (y, j) * (φ (z, k) * φ (t, l))) := fun φ => by
      rw [show ∀ q A B C D : ℝ, q * A * (q * B) * (q * C * (q * D)) = q ^ 4 * ((A * B) * (C * D)) from fun q A B C D => by ring, sum_mul_sum, sum_mul_sum]
      simp only [sum_mul]
      simp only [mul_sum]
    have tm : ∀ i j k l, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 4 * (φ (x, i) * φ (y, j) * (φ (z, k) * φ (t, l))) := fun i j k l => (Tm.const _).mul (Spin.tm4 _ _ _ _)
    have N := PhiFour.nsq_nonneg (ι := V × Fin b)
    simp only [e]
    rw [Spin.ev_sum L _ _ fun i => Tm.sum N _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm i j k l]
    simp only [Spin.ev_sum L _ _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm _ j k l, Spin.ev_sum L _ _ fun k => Tm.sum N _ fun l => tm _ _ k l,
      Spin.ev_sum L _ _ fun l => tm _ _ _ l, Spin.ev_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (Spin.G4_nonneg L (KM_nonneg K) _ _ _ _)
  have h := U4B_add K Q x y z t
  rw [g4] at h
  simp only [g] at h
  have m := fun x y z t => mul_nonneg (n x y) (n z t)
  rw [← ENNReal.ofReal_mul (n _ _), ← ENNReal.ofReal_mul (n _ _), ← ENNReal.ofReal_mul (n _ _), ← ENNReal.ofReal_add (m _ _ _ _) (m _ _ _ _), ← ENNReal.ofReal_add (add_nonneg (m _ _ _ _) (m _ _ _ _)) (m _ _ _ _)] at h
  have fin : U4B K Q x y z t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h ▸ le_self_add)
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal n4, ENNReal.toReal_ofReal (add_nonneg (add_nonneg (m _ _ _ _) (m _ _ _ _)) (m _ _ _ _))] at h'
  unfold U4
  linarith

theorem mon_phi {l mu : ℝ} (hl : 0 < l) : Mon (nphi l mu) := by
  intro V _ _ A B h0 h sA sB x y z t
  have hB := fun x y => (h0 x y).trans (h x y)
  -- the limit of the blocks
  have lim : ∀ C : Matrix V V ℝ, Tendsto (fun b => U4 (bl l mu b) C x y z t) atTop (𝓝 (U4 (nphi l mu) C x y z t)) := fun C => by
    have g : ∀ x y, Tendsto (fun b => G (bl l mu b) C x y) atTop (𝓝 (G (nphi l mu) C x y)) := fun x y =>
      ev_lim hl C (f := fun φ => φ x * φ y) (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
    have g4 : Tendsto (fun b => G4 (bl l mu b) C x y z t) atTop (𝓝 (G4 (nphi l mu) C x y z t)) :=
      ev_lim hl C (f := fun φ => φ x * φ y * (φ z * φ t)) (by fun_prop) (Spin.tm4 _ _ _ _)
    exact ((((g x y).mul (g z t)).add ((g x z).mul (g y t))).add ((g x t).mul (g y z))).sub g4
  refine le_of_tendsto_of_tendsto (lim A) (lim B) ?_
  filter_upwards [den_pos (mu * al l ^ 2)] with b hb
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = GS.th (mu * al l ^ 2) b := ⟨⟨_, one_div_nonneg.2 hb.2.le⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ) = al l / be b ^ 3 := ⟨⟨_, div_nonneg (al_pos hl).le (pow_pos hb.1 _).le⟩, rfl⟩
  obtain ⟨An, hA⟩ : ∃ An : V → V → ℝ≥0, ∀ x y, (An x y : ℝ) = A x y := ⟨fun x y => ⟨A x y, h0 x y⟩, fun _ _ => rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ Bn : V → V → ℝ≥0, ∀ x y, (Bn x y : ℝ) = B x y := ⟨fun x y => ⟨B x y, hB x y⟩, fun _ _ => rfl⟩
  have AB : ∀ x y, An x y ≤ Bn x y := fun x y => by rw [← NNReal.coe_le_coe, hA, hBn]; exact h x y
  rw [U4_bl hθ hQ A An hA (fun x y => NNReal.eq (by rw [hA, hA, sA])), U4_bl hθ hQ B Bn hBn (fun x y => NNReal.eq (by rw [hBn, hBn, sB]))]
  refine ENNReal.toReal_mono ?_ ?_
  · unfold U4B
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun k' _ => ENNReal.sum_ne_top.2 fun l _ =>
      ENNReal.mul_ne_top (by finiteness) (by rw [u4_ur]; exact ENNReal.ofReal_ne_top)
  · unfold U4B
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    gcongr
    rw [u4_ur, u4_ur]
    refine ENNReal.ofReal_le_ofReal (ursell_mono (fun e => ?_) _ _ _ _)
    induction e using Sym2.ind with
    | _ p q =>
      rw [KB_mk, KB_mk]
      split_ifs
      · exact le_rfl
      · gcongr; exact AB _ _
      · gcongr; exact AB _ _

theorem new_phi {l mu : ℝ} (hl : 0 < l) : New (nphi l mu) := by
  intro V _ _ A h0 hs c hc
  exact phi_newman hl h0 hs hc

/-! ### Couplings with a negative diagonal -/

/-- What the comparison needs from the single-spin law. -/
structure Nice (ρ : Measure ℝ) : Prop where
  law : Law ρ
  shift : ∀ U : ℝ, 0 ≤ U → ∃ ρ', Law ρ' ∧ New ρ' ∧ Mon ρ' ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ}, Measurable f →
    ev ρ A f = ev ρ' (A + U • (1 : Matrix ι ι ℝ)) f

theorem nice_ising : Nice (ising 1) := ⟨ising_law 1, fun U _ => ⟨ising 1, ising_law 1, new_ising, mon_ising, fun A f hf => ising_diag (fun x y h => by simp [h]) hf⟩⟩

theorem nice_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : Nice (nphi l mu) := by
  refine ⟨nphi_law hl, fun U _ => ⟨nphi l (mu + U), nphi_law hl, new_phi hl, mon_phi hl, fun {ι} _ _ A f _ => ?_⟩⟩
  rw [ev_avg hl, ev_avg hl]
  have e : ∀ φ : ι → ℝ, PhiFour.weight (fun _ => 4 * l) (fun _ => mu) A φ = PhiFour.weight (fun _ => 4 * l) (fun _ => mu + U) (A + U • (1 : Matrix ι ι ℝ)) φ := fun φ => by
    have p : pair (A + U • (1 : Matrix ι ι ℝ)) φ = pair A φ + ∑ x, 1 / 2 * U * φ x ^ 2 := by
      have k : ∀ x y, (A + U • (1 : Matrix ι ι ℝ)) x y * φ x * φ y = A x y * φ x * φ y + if x = y then U * φ x ^ 2 else 0 := fun x y => by
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases k : x = y
        · subst k; simp only [ite_true]; ring
        · simp only [k, ite_false]; ring
      unfold PhiFour.pair
      simp only [k, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [mul_add, mul_sum (f := fun x => U * φ x ^ 2)]
      congr 1
      exact sum_congr rfl fun x _ => by ring
    rw [weight_eq, weight_eq, p, Real.exp_add, Real.exp_sum, mul_comm (Real.exp (pair A φ)), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun x _ => ?_
    unfold GS.dens
    rw [← Real.exp_add]; congr 1; ring
  unfold PhiFour.avg
  simp only [e]

end DSTriviality.Dom
