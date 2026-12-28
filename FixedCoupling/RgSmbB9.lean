import FixedCoupling.RgSmbB8
/-!
# P5, part 9: functions of polynomial growth; Hölder; the kernel of one letter
-/
open MeasureTheory Filter Topology Finset
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- Continuous and of polynomial growth. -/
def smb_pg (f : F.Fld a → ℝ) : Prop := Continuous f ∧ ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∀ χ, |f χ| ≤ C * (1 + ‖χ‖) ^ n
namespace smb_pg
variable {f g : F.Fld a → ℝ}
lemma const (c : ℝ) : smb_pg (F := F) (a := a) fun _ => c := ⟨continuous_const, |c| + 1, 0, by linarith [abs_nonneg c], fun χ => by simp⟩
lemma lin (h : F.Site a → ℝ) : smb_pg (F := F) (a := a) fun χ => ∑ x, h x * χ x := by
  refine ⟨smb_lin_c h, ∑ x, |h x| + 1, 1, by have := sum_nonneg fun x (_ : x ∈ univ) => abs_nonneg (h x); linarith, fun χ => ?_⟩
  have h0 := sum_nonneg fun x (_ : x ∈ univ) => abs_nonneg (h x)
  have := smb_lin_le h χ
  have n0 := norm_nonneg χ
  nlinarith
lemma coord (x : F.Site a) : smb_pg (F := F) (a := a) fun χ => χ x := ⟨continuous_apply x, 1, 1, le_rfl, fun χ => by have := norm_le_pi_norm χ x; rw [Real.norm_eq_abs] at this; linarith⟩
lemma mul (hf : smb_pg f) (hg : smb_pg g) : smb_pg fun χ => f χ * g χ := by
  obtain ⟨cf, C, n, C1, hC⟩ := hf; obtain ⟨cg, C', n', C1', hC'⟩ := hg
  refine ⟨cf.mul cg, C * C', n + n', by nlinarith, fun χ => ?_⟩
  rw [abs_mul]
  have n0 := norm_nonneg χ
  calc _ ≤ (C * (1 + ‖χ‖) ^ n) * (C' * (1 + ‖χ‖) ^ n') := mul_le_mul (hC χ) (hC' χ) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring
lemma add (hf : smb_pg f) (hg : smb_pg g) : smb_pg fun χ => f χ + g χ := by
  obtain ⟨cf, C, n, C1, hC⟩ := hf; obtain ⟨cg, C', n', C1', hC'⟩ := hg
  refine ⟨cf.add cg, C + C', n + n', by linarith, fun χ => ?_⟩
  have n0 := norm_nonneg χ
  have h1 : (1 + ‖χ‖) ^ n ≤ (1 + ‖χ‖) ^ (n + n') := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 + ‖χ‖) ^ n' ≤ (1 + ‖χ‖) ^ (n + n') := pow_le_pow_right₀ (by linarith) (by omega)
  calc _ ≤ |f χ| + |g χ| := abs_add_le _ _
    _ ≤ C * (1 + ‖χ‖) ^ (n + n') + C' * (1 + ‖χ‖) ^ (n + n') := add_le_add ((hC χ).trans (by gcongr)) ((hC' χ).trans (by gcongr))
    _ = _ := by ring
lemma sub (hf : smb_pg f) (hg : smb_pg g) : smb_pg fun χ => f χ - g χ := by
  have := hf.add ((const (-1)).mul hg)
  refine (funext fun χ => ?_ : (fun χ => f χ - g χ) = _) ▸ this
  ring
lemma abs (hf : smb_pg f) : smb_pg fun χ => |f χ| := by
  obtain ⟨cf, C, n, C1, hC⟩ := hf
  exact ⟨cf.abs, C, n, C1, fun χ => by rw [abs_abs]; exact hC χ⟩
lemma pow (hf : smb_pg f) (m : ℕ) : smb_pg fun χ => f χ ^ m := by
  induction m with
  | zero => simpa using const (F := F) (a := a) 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf
lemma prod {ι : Type*} (s : Finset ι) {f : ι → F.Fld a → ℝ} (h : ∀ i ∈ s, smb_pg (f i)) : smb_pg fun χ => ∏ i ∈ s, f i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (F := F) (a := a) 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
lemma sum {ι : Type*} (s : Finset ι) {f : ι → F.Fld a → ℝ} (h : ∀ i ∈ s, smb_pg (f i)) : smb_pg fun χ => ∑ i ∈ s, f i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (F := F) (a := a) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma int (hf : smb_pg f) (A : smb_At F a t k) : Integrable f (F.law a t) := by
  obtain ⟨cf, C, n, C1, hC⟩ := hf
  have := A.pr
  have i : Integrable (fun χ : F.Fld a => C * (2 ^ n * (1 + ‖χ‖ ^ n))) (F.law a t) := (((integrable_const 1).add (A.mi n)).const_mul _).const_mul _
  refine i.mono' cf.aestronglyMeasurable (ae_of_all _ fun χ => ?_)
  rw [Real.norm_eq_abs]
  refine (hC χ).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have n0 := norm_nonneg χ
  rcases le_total ‖χ‖ 1 with h | h
  · calc _ ≤ (2 : ℝ) ^ n * 1 := by rw [mul_one]; exact pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ _ := by gcongr; linarith [pow_nonneg n0 n]
  · calc _ ≤ (2 * ‖χ‖) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
lemma rpow (hf : smb_pg f) {p : ℝ} (p0 : 0 ≤ p) : smb_pg fun χ => |f χ| ^ p := by
  obtain ⟨cf, C, n, C1, hC⟩ := hf
  refine ⟨cf.abs.rpow_const fun _ => Or.inr p0, C ^ p, ⌈n * p⌉₊, Real.one_le_rpow C1 p0, fun χ => ?_⟩
  have n0 := norm_nonneg χ
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ (C * (1 + ‖χ‖) ^ n) ^ p := Real.rpow_le_rpow (abs_nonneg _) (hC χ) p0
    _ = C ^ p * (1 + ‖χ‖) ^ (n * p) := by rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ ≤ C ^ p * (1 + ‖χ‖) ^ ((⌈n * p⌉₊ : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)) (by positivity)
    _ = _ := by rw [Real.rpow_natCast]
lemma mem (hf : smb_pg f) (A : smb_At F a t k) {p : ℝ} (p0 : 0 < p) : MemLp f (ENNReal.ofReal p) (F.law a t) := by
  rw [← integrable_norm_rpow_iff hf.1.aestronglyMeasurable (by simpa using p0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal p0.le]
  exact (hf.rpow p0.le).int A
end smb_pg

/-- Hölder with an indicator. -/
lemma smb_hol (A : smb_At F a t k) {p q : ℝ} (hpq : p.HolderConjugate q) {f g : F.Fld a → ℝ} (hf : smb_pg f) (hg : smb_pg g) {T : Set (F.Fld a)} (hT : MeasurableSet T) :
    Integrable (fun χ => |f χ| * (|g χ| * T.indicator 1 χ)) (F.law a t) ∧ ∫ χ, |f χ| * (|g χ| * T.indicator 1 χ) ∂F.law a t ≤ F.nrm a t p f * (∫ χ, |g χ| ^ q * T.indicator 1 χ ∂F.law a t) ^ (1 / q) := by
  have mI : AEStronglyMeasurable (T.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (measurable_one.indicator hT).aestronglyMeasurable
  have m1 : MemLp (fun χ => |f χ|) (ENNReal.ofReal p) (F.law a t) := hf.abs.mem A hpq.pos
  have m2 : MemLp (fun χ => |g χ| * T.indicator 1 χ) (ENNReal.ofReal q) (F.law a t) := by
    refine (hg.abs.mem A hpq.symm.pos).mono (hg.abs.1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => ?_)
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases c : χ ∈ T <;> simp [c]
  have I0 : ∀ χ, 0 ≤ T.indicator (1 : F.Fld a → ℝ) χ := fun χ => Set.indicator_nonneg (fun _ _ => zero_le_one) χ
  refine ⟨?_, ?_⟩
  · refine ((hf.abs.mul hg.abs).int A).mono (hf.abs.1.aestronglyMeasurable.mul (hg.abs.1.aestronglyMeasurable.mul mI)) (ae_of_all _ fun χ => ?_)
    rw [← mul_assoc, norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases c : χ ∈ T <;> simp [c]
  · refine (integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun χ => abs_nonneg _) (ae_of_all _ fun χ => mul_nonneg (abs_nonneg _) (I0 χ)) m1 m2).trans (le_of_eq ?_)
    unfold sm_Fam.nrm
    congr 2
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    dsimp only
    by_cases c : χ ∈ T
    · simp [c]
    · simp [c, Real.zero_rpow hpq.symm.ne_zero]

/-- `E|f| ≤ ‖f‖_p`. -/
lemma smb_jen (A : smb_At F a t k) {p : ℝ} (p1 : 1 < p) {f : F.Fld a → ℝ} (hf : smb_pg f) : ∫ χ, |f χ| ∂F.law a t ≤ F.nrm a t p f := by
  have := A.pr
  have h := (smb_hol A (Real.HolderConjugate.conjExponent p1) hf (smb_pg.const 1) MeasurableSet.univ).2
  simpa using h
lemma smb_nrm_nn {p : ℝ} (f : F.Fld a → ℝ) : 0 ≤ F.nrm a t p f := Real.rpow_nonneg (integral_nonneg fun χ => Real.rpow_nonneg (abs_nonneg _) _) _

/-! ## Letters -/
/-- The unit weight at `x`. -/
noncomputable abbrev smb_dl (x : F.Site a) : F.Site a → ℝ := Pi.single x 1
lemma smb_dl_ap (x : F.Site a) (χ : F.Fld a) : ∑ y, smb_dl x y * χ y = χ x := by simp [smb_dl, Pi.single_apply]
lemma smb_dl_sup (h : F.Site a → ℝ) : (fun x => ∑ y, h y * smb_dl y x) = h := by funext x; simp [smb_dl, Pi.single_apply]

/-- **The kernel of one letter.** -/
theorem smb_al (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) : ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ c / (smb_s F a : ℝ) ^ 2 := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨k', hK⟩ := smb_kd_ev D
  obtain ⟨C, C0, hQ⟩ := smb_Qs B D HD
  refine ⟨|smb_c2 F.q.P k k' C| + 1, by linarith [abs_nonneg (smb_c2 F.q.P k k' C)], ?_⟩
  filter_upwards [hA, hK, hQ, smb_sz B] with a A Kd hQ Z t ht x
  have h := smb_dform B (A t ht.1) Kd Z.hs (hQ t ht) (Nat.zero_le _) Fin.elim0 x
  have e : smb_dw (Fin.elim0 : Fin 0 → Fin 4 × Bool) x = smb_dl x := by
    funext z; unfold smb_dw smb_dl; simp [norm_diffs, Pi.single_apply, eq_comm]
  rw [e, pow_zero, one_pow, one_mul] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith [le_abs_self (smb_c2 F.q.P k k' C)]) (by positivity))

/-- Averages of letters. -/
lemma smb_GGk_av (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) {b : ℝ} (hb : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ b) (h : F.Site a → ℝ) :
    F.GGk a t h h ≤ (∑ x, |h x|) ^ 2 * b := by
  have b0 : 0 ≤ b := (smb_GGk_nn B r0 _ _).trans (hb 0)
  have h1 : ∀ x y : F.Site a, F.GGk a t (smb_dl x) (smb_dl y) ≤ b := fun x y => (smb_GGk_cs B r0 hD _ _).trans (by
    calc _ ≤ √b * √b := mul_le_mul (Real.sqrt_le_sqrt (hb x)) (Real.sqrt_le_sqrt (hb y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = b := Real.mul_self_sqrt b0)
  have h2 : ∀ h' : F.Site a → ℝ, F.GGk a t h h' ≤ ∑ y, |h y| * F.GGk a t (smb_dl y) h' := fun h' => by
    have := smb_GGk_sup (t := t) B r0 h smb_dl h'
    rwa [smb_dl_sup] at this
  calc _ ≤ ∑ y, |h y| * F.GGk a t (smb_dl y) h := h2 h
    _ ≤ ∑ y, |h y| * ((∑ x, |h x|) * b) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
        rw [smb_GGk_symm hD]; refine (h2 _).trans ?_; rw [sum_mul]; exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; ring
end Rg
