import FixedCoupling.RgSmbA10
/-!
# P4, part 11: differences of the coarse field have Gaussian moments; the probability of atypical fields at one spacing

`smb_typ1`: `P(Typ(M)ᶜ) ≤ 16 N (V/s⁴) (2048 B p/u²)^p`, `B = C(1 + a²Q(s)/s⁶)`.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}
section
variable {M : ℕ} [NeZero M]
/-- The weight of a difference at `x`. -/
noncomputable def smb_dw {n : ℕ} (w : Fin n → Fin 4 × Bool) (x z : norm_Site 4 M) : ℝ := norm_diffs w (Pi.single z 1) x
lemma smb_dw_eq {n : ℕ} (w : Fin n → Fin 4 × Bool) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : norm_diffs w f x = ∑ z, smb_dw w x z * f z := by
  have e : f = ∑ z, f z • (Pi.single z 1 : norm_Site 4 M → ℝ) := by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun z _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- Differences are local. -/
lemma smb_diffs_loc {n : ℕ} : ∀ (w : Fin n → Fin 4 × Bool) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M), norm_diffs w f x ≠ 0 → ∃ z ∈ smb_cu x n, f z ≠ 0 := by
  induction n with
  | zero => intro w f x h; exact ⟨x, by rw [smb_cu_mem]; intro i; simp [smb_ab], by simpa [norm_diffs] using h⟩
  | succ n ih =>
    intro w f x h
    have e : norm_diffs w f = norm_diff (w 0) (norm_diffs (Fin.tail w) f) := by rw [smb_diffs_cons, Fin.cons_self_tail]
    rw [e] at h
    change norm_diffs (Fin.tail w) f (x + Pi.single (w 0).1 (if (w 0).2 then 1 else -1)) - norm_diffs (Fin.tail w) f x ≠ 0 at h
    by_cases h0 : norm_diffs (Fin.tail w) f x = 0
    · rw [h0, sub_zero] at h
      obtain ⟨z, hz, hf⟩ := ih _ f _ h
      refine ⟨z, ?_, hf⟩
      have st : (x + Pi.single (w 0).1 (if (w 0).2 then 1 else -1) : norm_Site 4 M) ∈ smb_cu x 1 := by
        rw [smb_cu_mem]
        intro i
        rw [Pi.add_apply, sub_add_cancel_left, smb_ab_neg]
        by_cases hi : i = (w 0).1
        · subst hi; rw [Pi.single_eq_same]
          split_ifs
          · exact smb_ab_le _ 1 (by simp)
          · exact smb_ab_le (-1 : ZMod M) (-1) (by push_cast; rfl)
        · rw [Pi.single_eq_of_ne hi]; exact (smb_ab_le _ 0 (by simp)).trans (by simp)
      rw [add_comm]; exact smb_cu_tri st hz
    · obtain ⟨z, hz, hf⟩ := ih _ f _ h0
      exact ⟨z, smb_cu_mono (Nat.le_succ n) hz, hf⟩

/-- The sum of the powers, integrated. -/
lemma smb_Gq_I {μ : Measure (norm_Site 4 M → ℝ)} {S q K : ℕ} {B : ℝ} (y : norm_Site 4 M)
    (h : ∀ n ≤ K, ∀ w : Fin n → Fin 4 × Bool, Integrable (fun χ => |norm_diffs w χ y| ^ q) μ ∧ ((S : ℝ) ^ n) ^ q * ∫ χ, |norm_diffs w χ y| ^ q ∂μ ≤ B) (m : List (Fin 4)) :
    ∀ (n : ℕ), n + m.length ≤ K → ∀ w : Fin n → Fin 4 × Bool, Integrable (fun χ => smb_Gq S q m (norm_diffs w χ) y) μ ∧
      ((S : ℝ) ^ n) ^ q * ∫ χ, smb_Gq S q m (norm_diffs w χ) y ∂μ ≤ 2 ^ m.length * B := by
  induction m with
  | nil => intro n hn w; simpa [smb_Gq] using h n (by simpa using hn) w
  | cons i m ih =>
    intro n hn w
    rw [List.length_cons] at hn
    have h1 := ih n (by omega) w
    have h2 := ih (n + 1) (by omega) (Fin.cons (i, true) w)
    simp only [smb_Gq, smb_diffs_cons]
    refine ⟨h1.1.add (h2.1.const_mul _), ?_⟩
    rw [integral_add h1.1 (h2.1.const_mul _), integral_const_mul]
    calc _ = ((S : ℝ) ^ n) ^ q * ∫ χ, smb_Gq S q m (norm_diffs w χ) y ∂μ + ((S : ℝ) ^ (n + 1)) ^ q * ∫ χ, smb_Gq S q m (norm_diffs (Fin.cons (i, true) w : Fin (n + 1) → _) χ) y ∂μ := by
          rw [pow_succ, mul_pow]; ring
      _ ≤ 2 ^ m.length * B + 2 ^ m.length * B := add_le_add h1.2 h2.2
      _ = _ := by rw [List.length_cons, pow_succ]; ring
end

/-- Differences of the kernels. -/
def smb_Kd (F : sm_Fam) (a : ℝ) (k : ℕ) : Prop := ∀ n ≤ F.q.P + 4, ∀ (w : Fin n → Fin 4 × Bool) (x : F.Site a), (∀ u, |norm_diffs w (fun z => F.kk a z u) x| ≤ k / (smb_s F a : ℝ) ^ (4 + n)) ∧
  |norm_diffs w (fun z => norm_diffs w (F.DD a z) x) x| ≤ k / (smb_s F a : ℝ) ^ (2 + n + n)

/-- The constant of the moments of the differences. -/
noncomputable def smb_c2 (P k k' : ℕ) (C : ℝ) : ℝ := 256 * (k' * (2 * (k + P + 6)) ^ 4) ^ 2 * C + k'

variable {k k' : ℕ}
/-- The kernel of a difference. -/
lemma smb_dform (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6)
    {n : ℕ} (hn : n ≤ F.q.P + 4) (w : Fin n → Fin 4 × Bool) (x : F.Site a) :
    ((smb_s F a : ℝ) ^ n) ^ 2 * F.GGk a t (smb_dw w x) (smb_dw w x) ≤ smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2 := by
  have a0 := A.O.a0
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  set s := smb_s F a with hsd
  have Q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) s
  have e1 : ∀ u, F.kf a (smb_dw w x) u = norm_diffs w (fun z => F.kk a z u) x := fun u => (smb_dw_eq w _ x).symm
  have h1 := smb_ball B A.O (f := F.kf a (smb_dw w x)) (c := k' / (s : ℝ) ^ (4 + n)) (by positivity) (x := x) (R := (k + F.q.P + 4) * s) (r := s) (A.sd s (by linarith))
    (fun u => by rw [e1]; exact (Kd n hn w x).1 u) (fun u hu => by
      rw [e1] at hu
      obtain ⟨z, hz, hf⟩ := smb_diffs_loc w _ x hu
      refine smb_cu_mono ?_ (smb_cu_tri hz (A.K.ks z u hf))
      have : 1 ≤ s := A.K.s1
      calc n + k * s ≤ (F.q.P + 4) * s + k * s := by nlinarith
        _ = _ := by ring)
  have h4 : (2 * ((((k + F.q.P + 4) * s : ℕ) : ℝ) + s) + 1) / (s + 1) ≤ 2 * (k + F.q.P + 6) := by
    rw [div_le_iff₀ (by positivity)]; push_cast
    nlinarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
  have a8 : 0 < a ^ 8 := by positivity
  have h5 : a ^ 2 * (∑ u, ∑ v, |F.kf a (smb_dw w x) u| * F.G2 a t u v * |F.kf a (smb_dw w x) v|) ≤ 256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * (C * (s : ℝ) ^ 6) := by
    unfold sm_Fam.GG at h1
    have h6 : (∑ u, ∑ v, |F.kf a (smb_dw w x) u| * F.G2 a t u v * |F.kf a (smb_dw w x) v|) ≤ 256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * smb_Q F a t s := by
      refine le_of_mul_le_mul_left (h1.trans ?_) a8
      calc _ = a ^ 8 * (256 * (k' / (s : ℝ) ^ (4 + n) * ((2 * ((((k + F.q.P + 4) * s : ℕ) : ℝ) + s) + 1) / (s + 1)) ^ 4) ^ 2 * smb_Q F a t s) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ a ^ 2 * _ := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * (a ^ 2 * smb_Q F a t s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h7 : |∑ y, ∑ z, smb_dw w x y * F.DD a y z * smb_dw w x z| ≤ k' / (s : ℝ) ^ (2 + n + n) := by
    refine le_trans (le_of_eq ?_) (Kd n hn w x).2
    congr 1
    rw [smb_dw_eq]
    refine sum_congr rfl fun y _ => ?_
    rw [smb_dw_eq, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  unfold sm_Fam.GGk
  calc _ ≤ ((s : ℝ) ^ n) ^ 2 * (256 * (k' / (s : ℝ) ^ (4 + n) * (2 * (k + F.q.P + 6)) ^ 4) ^ 2 * (C * (s : ℝ) ^ 6) + k' / (s : ℝ) ^ (2 + n + n)) := mul_le_mul_of_nonneg_left (add_le_add h5 h7) (by positivity)
    _ = _ := by unfold smb_c2; rw [pow_add, pow_add, pow_add]; field_simp

/-- Moments of the differences. -/
lemma smb_dmom (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6)
    (p : ℕ) {n : ℕ} (hn : n ≤ F.q.P + 4) (w : Fin n → Fin 4 × Bool) (x : F.Site a) : Integrable (fun χ => |norm_diffs w χ x| ^ (2 * p)) (F.law a t) ∧
    ((smb_s F a : ℝ) ^ n) ^ (2 * p) * ∫ χ, |norm_diffs w χ x| ^ (2 * p) ∂F.law a t ≤ ((2 * p - 1)‼ : ℝ) * (smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2) ^ p := by
  have e : ∀ χ : F.Fld a, |norm_diffs w χ x| ^ (2 * p) = (∑ z, smb_dw w x z * χ z) ^ (2 * p) := fun χ => by rw [(even_two_mul p).pow_abs, smb_dw_eq]
  simp only [e]
  refine ⟨A.lint _ _, ?_⟩
  have g0 := smb_GGk_nn B (t := t) (by linarith [A.O.r1] : 0 ≤ F.ra a) (smb_dw w x) (smb_dw w x)
  calc _ ≤ ((smb_s F a : ℝ) ^ n) ^ (2 * p) * (((2 * p - 1)‼ : ℝ) * F.GGk a t (smb_dw w x) (smb_dw w x) ^ p) := mul_le_mul_of_nonneg_left (A.nm _ p) (by positivity)
    _ = ((2 * p - 1)‼ : ℝ) * (((smb_s F a : ℝ) ^ n) ^ 2 * F.GGk a t (smb_dw w x) (smb_dw w x)) ^ p := by rw [pow_mul, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (smb_dform B A Kd hs hQ hn w x) p) (by positivity)

/-- The differences of order at most `P`. -/
abbrev smb_ix (P : ℕ) := Σ n : Fin (P + 1), Fin n → Fin 4 × Bool
def smb_nd (P : ℕ) : ℕ := Fintype.card (smb_ix P)

/-- The function that is large on atypical fields. -/
noncomputable def smb_Φ {M : ℕ} [NeZero M] (P s p : ℕ) (χ : norm_Site 4 M → ℝ) : ℝ :=
  ∑ i : smb_ix P, ((s : ℝ) ^ (i.1 : ℕ)) ^ (2 * p) * ((2 ^ (2 * p)) ^ 4 * (((s : ℝ) ^ 4)⁻¹ * ∑ y, smb_Gq s (2 * p) [0, 1, 2, 3] (norm_diffs i.2 χ) y))
lemma smb_Φ_tm {M : ℕ} [NeZero M] {P : ℕ} (s p : ℕ) (χ : norm_Site 4 M → ℝ) (i : smb_ix P) :
    0 ≤ ((s : ℝ) ^ (i.1 : ℕ)) ^ (2 * p) * ((2 ^ (2 * p)) ^ 4 * (((s : ℝ) ^ 4)⁻¹ * ∑ y, smb_Gq s (2 * p) [0, 1, 2, 3] (norm_diffs i.2 χ) y)) :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun y _ => smb_Gq_nn _ _ _ _ _)))
lemma smb_Φ_nn {M : ℕ} [NeZero M] (P s p : ℕ) (χ : norm_Site 4 M → ℝ) : 0 ≤ smb_Φ P s p χ := sum_nonneg fun i _ => smb_Φ_tm s p χ i

lemma smb_Φ_I (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6) (p : ℕ) :
    Integrable (smb_Φ F.q.P (smb_s F a) p) (F.law a t) ∧ ∫ χ, smb_Φ F.q.P (smb_s F a) p χ ∂F.law a t ≤
      smb_nd F.q.P * ((2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 * (16 * (((2 * p - 1)‼ : ℝ) * (smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2) ^ p))))) := by
  set D := ((2 * p - 1)‼ : ℝ) * (smb_c2 F.q.P k k' C / (smb_s F a : ℝ) ^ 2) ^ p with hD
  have mo := fun (i : smb_ix F.q.P) (y : F.Site a) => smb_Gq_I (μ := F.law a t) (S := smb_s F a) (q := 2 * p) (K := F.q.P + 4) (B := D) y (fun n hn w => smb_dmom B A Kd hs hQ p hn w y) [0, 1, 2, 3] i.1
    (by have := i.1.2; simp only [List.length_cons, List.length_nil]; omega) i.2
  have ii := fun i : smb_ix F.q.P => (((integrable_finsetSum univ fun y _ => (mo i y).1).const_mul ((smb_s F a : ℝ) ^ 4)⁻¹).const_mul ((2 ^ (2 * p)) ^ 4)).const_mul (((smb_s F a : ℝ) ^ (i.1 : ℕ)) ^ (2 * p))
  have card : (Fintype.card (F.Site a) : ℝ) = ((F.L ^ F.N a : ℕ) : ℝ) ^ 4 := by
    simp [ZMod.card]
  refine ⟨integrable_finsetSum _ fun i _ => ii i, ?_⟩
  unfold smb_Φ
  rw [integral_finsetSum _ fun i _ => ii i]
  refine (sum_le_card_nsmul _ _ ((2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 * (16 * D)))) fun i _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul]; rfl))
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ fun y _ => (mo i y).1]
  calc _ = (2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ y, ((smb_s F a : ℝ) ^ (i.1 : ℕ)) ^ (2 * p) * ∫ χ, smb_Gq (smb_s F a) (2 * p) [0, 1, 2, 3] (norm_diffs i.2 χ) y ∂F.law a t) := by rw [← mul_sum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        refine (sum_le_card_nsmul _ _ (16 * D) fun y _ => (mo i y).2.trans (le_of_eq (by norm_num))).trans (le_of_eq ?_)
        rw [nsmul_eq_mul, card_univ, card]

lemma smb_Φ_big (s1 : 1 ≤ smb_s F a) (SM : smb_s F a ≤ F.L ^ F.N a) {M : ℝ} (u0 : 0 < sh_u M (F.g a)) {p : ℕ} (p1 : 1 ≤ p) {χ : F.Fld a} (hχ : χ ∉ sh_Typ (F.par a) (F.m a) M (F.g a)) :
    (sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p) ≤ smb_Φ F.q.P (smb_s F a) p χ := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have h0 : 0 < sh_u M (F.g a) / (smb_s F a : ℝ) := by positivity
  have hh : (sh_u M (F.g a) / (smb_s F a : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 h0).ne'
  have h1 : ¬ sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / smb_s F a) χ ≤ 1 / 2 := fun h => hχ (by
    change sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) χ < 1
    rw [es]; exact lt_of_le_of_lt h (by norm_num))
  unfold sh_Ph at h1
  rw [norm_Phi_le_iff hh χ (by norm_num)] at h1
  push Not at h1
  obtain ⟨n, hn, w, x, h2⟩ := h1
  rw [Real.coe_toNNReal _ h0.le] at h2
  have h3 : sh_u M (F.g a) / smb_s F a / 2 ≤ (smb_s F a : ℝ) ^ n * |norm_diffs w χ x| := by
    have h2 : 1 / 2 * (sh_u M (F.g a) / (smb_s F a : ℝ)) < (smb_s F a : ℝ) ^ n * |norm_diffs w χ x| := h2
    linarith
  refine (pow_le_pow_left₀ (by positivity) h3 (2 * p)).trans ?_
  rw [mul_pow]
  have h4 := smb_sob (S := smb_s F a) (q := 2 * p) s1 SM (by omega) (norm_diffs w χ) x
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 : ∀ i : smb_ix F.q.P, ((smb_s F a : ℝ) ^ (i.1 : ℕ)) ^ (2 * p) * ((2 ^ (2 * p)) ^ 4 * (((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ y, smb_Gq (smb_s F a) (2 * p) [0, 1, 2, 3] (norm_diffs i.2 χ) y)) ≤ smb_Φ F.q.P (smb_s F a) p χ :=
    fun i => single_le_sum (fun i _ => smb_Φ_tm (smb_s F a) p χ i) (mem_univ i)
  exact h5 ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩

lemma smb_alg {N V s c D u : ℝ} (s0 : 0 < s) (u0 : 0 < u) (p : ℕ) : N * ((2 ^ (2 * p)) ^ 4 * ((s ^ 4)⁻¹ * (V ^ 4 * (16 * (D * (c / s ^ 2) ^ p))))) / (u / s / 2) ^ (2 * p) = N * (V ^ 4 / s ^ 4) * (16 * D) * (1024 * c / u ^ 2) ^ p := by
  have h : (1024 * c / u ^ 2) ^ p = (2 ^ (2 * p)) ^ 4 * (c / s ^ 2) ^ p / (u / s / 2) ^ (2 * p) := by
    rw [pow_mul (u / s / 2), pow_mul (2 : ℝ), ← pow_mul, mul_comm p 4, pow_mul (2 ^ 2 : ℝ), ← mul_pow, ← div_pow]
    congr 1; field_simp; ring
  rw [h]; ring

/-- **The probability of atypical fields, at one spacing.** -/
theorem smb_typ1 (B : sm_Base F) (A : smb_At F a t k) (Kd : smb_Kd F a k') (hs : a * smb_s F a ≤ 1) {C : ℝ} (hQ : a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6)
    {M : ℝ} (u0 : 0 < sh_u M (F.g a)) {p : ℕ} (p1 : 1 ≤ p) :
    (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ smb_nd F.q.P * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4) * (16 * ((2 * p - 1)‼ : ℝ)) * (1024 * smb_c2 F.q.P k k' C / sh_u M (F.g a) ^ 2) ^ p := by
  have := A.pr
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have SM : smb_s F a ≤ F.L ^ F.N a := by have := A.sd (smb_s F a) (by linarith); omega
  obtain ⟨Φi, ΦI⟩ := smb_Φ_I B A Kd hs hQ p
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun χ => smb_Φ_nn F.q.P (smb_s F a) p χ) Φi ((sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p))
  have h5 : (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (F.law a t).real {χ | (sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p) ≤ smb_Φ F.q.P (smb_s F a) p χ} :=
    measureReal_mono fun χ hχ => smb_Φ_big A.K.s1 SM u0 p1 hχ
  have h6 : (0 : ℝ) < (sh_u M (F.g a) / smb_s F a / 2) ^ (2 * p) := by positivity
  rw [mul_comm] at mk
  exact h5.trans (((le_div_iff₀ h6).2 (mk.trans ΦI)).trans (le_of_eq (smb_alg s0 u0 p)))
end Rg
