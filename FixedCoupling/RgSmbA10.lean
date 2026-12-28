import FixedCoupling.RgSmbA9
/-!
# P4, part 10: the coarse field at one spacing: kernels, law, moments of linear forms

`smb_At`, `smb_at_ev`; `smb_mom`: `⟨(∑hχ)^{2p}⟩ ≤ (2p-1)!! (C(∑p)²(a²Q(r)+r⁶))^p`; `smb_cs`: Cauchy and Schwarz with the indicator of a set.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}

structure smb_At (F : sm_Fam) (a t : ℝ) (k : ℕ) : Prop where
  O : smb_Ok F a t
  K : smb_Kn F a k
  a1 : a ≤ 1
  sd : ∀ r : ℕ, a * r ≤ 8 → 2 * r < F.L ^ F.N a
  pr : IsProbabilityMeasure (F.law a t)
  mi : ∀ n : ℕ, Integrable (fun χ => ‖χ‖ ^ n) (F.law a t)
  nm : ∀ (h : F.Site a → ℝ) (p : ℕ), ∫ χ, (∑ x, h x * χ x) ^ (2 * p) ∂F.law a t ≤ ((2 * p - 1)‼ : ℝ) * F.GGk a t h h ^ p

lemma smb_GGk_nn (B : sm_Base F) (r0 : 0 ≤ F.ra a) (h h' : F.Site a → ℝ) : 0 ≤ F.GGk a t h h' :=
  add_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn B r0 u v)) (abs_nonneg _))) (abs_nonneg _)

theorem smb_at_ev (B : sm_Base F) (D : sm_Dict F) : ∃ k : ℕ, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smb_At F a t k := by
  obtain ⟨C, hC⟩ := D.kb
  refine ⟨⌈|C|⌉₊ + 1, ?_⟩
  set k : ℕ := ⌈|C|⌉₊ + 1 with hk
  have Ck : C ≤ k := by rw [hk]; push_cast; linarith [le_abs_self C, Nat.le_ceil |C|]
  filter_upwards [hC, smb_ok B, smb_side B 8, D.law, D.mom, sm_newk B D] with a hC ok ⟨a1, sd⟩ hl hm hn t ht
  have L1 : 1 ≤ F.L := by have := B.L1; omega
  have s1 : 1 ≤ smb_s F a := Nat.one_le_pow _ _ L1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  simp only [es] at hC
  have cu : ∀ x y : F.Site a, (cov_len (y - x) : ℝ) ≤ C * smb_s F a → y ∈ smb_cu x (k * smb_s F a) := fun x y h => by
    refine smb_cu_len ?_
    have : (cov_len (y - x) : ℝ) ≤ (k * smb_s F a : ℕ) := h.trans (by push_cast; exact mul_le_mul_of_nonneg_right Ck s0.le)
    exact_mod_cast this
  have O := ok t ht.1
  refine ⟨O, ⟨by omega, s1, fun x y => (hC x y).1.trans (by gcongr), fun x y h => cu x y ((hC x y).2.1 h), fun x y => (hC x y).2.2.1.trans (by gcongr), fun x y h => cu x y ((hC x y).2.2.2 h)⟩,
    a1, sd, (hl t ht).1, hm t ht, fun h p => ?_⟩
  have := hn t ht (2 * p) fun _ => h
  have e : (sm_W fun _ _ : Fin (2 * p) => F.GGk a t h h) = ((2 * p - 1)‼ : ℝ) * F.GGk a t h h ^ p := by
    unfold sm_W
    have : (Sym2.lift ⟨fun i j : Fin (2 * p) => max (F.GGk a t h h) (F.GGk a t h h), fun i j => max_comm _ _⟩) = fun _ => F.GGk a t h h := by
      funext s; induction s using Sym2.ind with | _ i j => simp
    rw [this, nw_W_const, card_univ, Fintype.card_fin, ite_eq_left (even_two_mul p), Nat.mul_div_cancel_left p two_pos]
  rw [e] at this
  simp only [prod_const, card_univ, Fintype.card_fin] at this
  exact (le_abs_self _).trans this

variable {k : ℕ}

/-- Polynomially bounded functions are integrable. -/
lemma smb_At.pint (A : smb_At F a t k) {f : F.Fld a → ℝ} (hf : Continuous f) {C : ℝ} {n : ℕ} (h : ∀ χ, |f χ| ≤ C * ‖χ‖ ^ n) : Integrable f (F.law a t) :=
  ((A.mi n).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

lemma smb_lin_le (h : F.Site a → ℝ) (χ : F.Fld a) : |∑ x, h x * χ x| ≤ (∑ x, |h x|) * ‖χ‖ := by
  rw [sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm χ x) (abs_nonneg _))
lemma smb_lin_c (h : F.Site a → ℝ) : Continuous fun χ : F.Fld a => ∑ x, h x * χ x := by fun_prop

lemma smb_At.lint (A : smb_At F a t k) (h : F.Site a → ℝ) (n : ℕ) : Integrable (fun χ => (∑ x, h x * χ x) ^ n) (F.law a t) :=
  A.pint ((smb_lin_c h).pow n) (C := (∑ x, |h x|) ^ n) (n := n) fun χ => by rw [abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (smb_lin_le h χ) n
lemma smb_At.lint2 (A : smb_At F a t k) (h h' : F.Site a → ℝ) : Integrable (fun χ => (∑ x, h x * χ x) * ∑ x, h' x * χ x) (F.law a t) :=
  A.pint ((smb_lin_c h).mul (smb_lin_c h')) (C := (∑ x, |h x|) * ∑ x, |h' x|) (n := 2) fun χ => by
    rw [abs_mul]
    exact (mul_le_mul (smb_lin_le h χ) (smb_lin_le h' χ) (abs_nonneg _) ((abs_nonneg _).trans (smb_lin_le h χ))).trans_eq (by ring)

/-- `L²` norm of a linear form. -/
noncomputable def smb_N (F : sm_Fam) (a t : ℝ) (h : F.Site a → ℝ) : ℝ := √(∫ χ, (∑ x, h x * χ x) ^ 2 ∂F.law a t)
lemma smb_N_nn (h : F.Site a → ℝ) : 0 ≤ smb_N F a t h := Real.sqrt_nonneg _
lemma smb_N_sq (h : F.Site a → ℝ) : smb_N F a t h ^ 2 = ∫ χ, (∑ x, h x * χ x) ^ 2 ∂F.law a t := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- The second moment. -/
lemma smb_At.sec (B : sm_Base F) (A : smb_At F a t k) {h p : F.Site a → ℝ} (p0 : ∀ x, 0 ≤ p x) {r : ℕ} (sr : smb_s F a ≤ r) (hr : a * r ≤ 8)
    (hh : ∀ y, |h y| ≤ ∑ x, p x * if y ∈ smb_cu x r then 1 else 0) : smb_N F a t h ^ 2 ≤ smb_c1 k * (∑ x, p x) ^ 2 * (a ^ 2 * smb_Q F a t r + (r : ℝ) ^ 6) := by
  rw [smb_N_sq]
  have := A.nm h 1
  simp only [mul_one, pow_one] at this
  norm_num at this
  exact this.trans (smb_form B A.O A.K p0 sr (A.sd r hr) hh)

/-- Cauchy and Schwarz. -/
lemma smb_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ} (mf : AEStronglyMeasurable f μ) (mg : AEStronglyMeasurable g μ) (hf : Integrable (fun o => f o ^ 2) μ) (hg : Integrable (fun o => g o ^ 2) μ) :
    ∫ o, |f o * g o| ∂μ ≤ √(∫ o, f o ^ 2 ∂μ) * √(∫ o, g o ^ 2 ∂μ) := by
  have hf' : MemLp f 2 μ := (memLp_two_iff_integrable_sq mf).2 hf
  have hg' : MemLp g 2 μ := (memLp_two_iff_integrable_sq mg).2 hg
  have := conv_cs μ hf'.abs hg'.abs (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  simp only [abs_mul]
  refine this.trans (le_of_eq ?_)
  congr 2 <;> simp [sq_abs]

lemma smb_At.cs (A : smb_At F a t k) (h h' : F.Site a → ℝ) : ∫ χ, |(∑ x, h x * χ x) * ∑ x, h' x * χ x| ∂F.law a t ≤ smb_N F a t h * smb_N F a t h' := by
  have := A.pr
  exact smb_cs (smb_lin_c h).aestronglyMeasurable (smb_lin_c h').aestronglyMeasurable (A.lint h 2) (A.lint h' 2)
end Rg
