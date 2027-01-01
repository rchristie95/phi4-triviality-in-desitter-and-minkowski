import RealTime.WickMaut
import RealTime.WickKak
import RealTime.WickCurv

/-!
# The theorem of Howe and Moore for the one-particle spaces of the curved spaces

`howe`: the matrix elements of the isometries of de Sitter and anti-de Sitter space in the one-particle space tend to zero along every family of isometries that leaves all compact sets.
-/

open Filter Topology FlatTriviality
open scoped Matrix

namespace RealTime.Wick

abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ

/-- The sum of the squares of the matrix elements. -/
def hs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma hs_cont {n : ℕ} : Continuous (hs (n := n)) := by unfold hs; fun_prop

lemma entry_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (h : hs M ≤ R) (i j : Fin n) : |M i j| ≤ R + 1 := by
  have a : M i j ^ 2 ≤ R := ((Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans h
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma hs_compact {n : ℕ} (R : ℝ) : IsCompact {M : Matrix (Fin n) (Fin n) ℝ | hs M ≤ R} := by
  have c : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Set.Icc (-(R + 1)) (R + 1)) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact c.of_isClosed_subset (isClosed_le hs_cont continuous_const) fun M h i _ j _ => abs_le.1 (entry_le h i j)

/-- A family of matrices leaves every compact set if and only if the sum of the squares of the matrix elements tends to infinity. -/
lemma hs_inf {n : ℕ} : Tendsto (hs (n := n)) (cocompact _) atTop :=
  tendsto_atTop.2 fun R => mem_cocompact.2 ⟨_, hs_compact R, fun M h => (not_le.1 h : R < hs M).le⟩

/-- `M T M⁻¹` for an isometry `M`. -/
noncomputable def cnj (S : Space) (M T : M5) : M5 := M * T * (gm S * Mᵀ * gm S)

variable {S : Space}

lemma isom_one (S : Space) : Isom S 1 := ⟨by simp, by cases S <;> simp⟩

lemma isom_iff {M : M5} : Isom S M ↔ Mᵀ * gm S * M = gm S ∧ 0 < ori S M := by cases S <;> exact Iff.rfl

lemma isom_inv {M : M5} (h : Isom S M) : Isom S (gm S * Mᵀ * gm S) := by
  have t : (gm S)ᵀ = gm S := Matrix.diagonal_transpose _
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, t]
    have := isom_rows h.1
    calc gm S * (M * gm S) * gm S * (gm S * Mᵀ * gm S) = gm S * (M * (gm S * (gm S * gm S)) * Mᵀ) * gm S := by simp only [mul_assoc]
      _ = gm S := by rw [gm_sq, mul_one, this, mul_assoc, gm_sq, mul_one]
  · have := h.2
    cases S
    · simpa [gm, Matrix.mul_apply, Fin.sum_univ_five, Matrix.diagonal] using this
    · simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Matrix.diagonal, Space.sgn] at this ⊢
      linarith

lemma cnj_mul (S : Space) (X Y T : M5) : cnj S (X * Y) T = X * cnj S Y T * (gm S * Xᵀ * gm S) := by
  unfold cnj
  rw [Matrix.transpose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (gm S) (gm S), gm_sq, one_mul]

lemma cnj_move {Λ k T : M5} (h : Isom S Λ) : cnj S k T * Λ = Λ * cnj S (gm S * Λᵀ * gm S * k) T := by
  have r := isom_right h.1
  have t : (gm S)ᵀ = gm S := Matrix.diagonal_transpose _
  have tt : gm S * (gm S * Λᵀ * gm S)ᵀ * gm S = Λ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, t]
    calc _ = (gm S * gm S) * Λ * (gm S * gm S) := by simp only [mul_assoc]
      _ = Λ := by rw [gm_sq, one_mul, mul_one]
  rw [cnj_mul, tt, ← mul_assoc, ← mul_assoc, r, one_mul]

/-- The generator of `M (trans S a) M⁻¹`. -/
noncomputable def mgen (S : Space) (M : M5) : M5 :=
  (Matrix.vecMulVec (M *ᵥ Pi.single 1 1) (M *ᵥ nul S) - Matrix.vecMulVec (M *ᵥ nul S) (M *ᵥ Pi.single 1 1)) * gm S

lemma mgen_apply (S : Space) (i j : Fin 5) : mgen S 1 i j = ((if i = 1 then 1 else 0) * nul S j - nul S i * (if j = 1 then 1 else 0)) * ![-1, 1, 1, 1, S.sgn] j := by
  unfold mgen gm
  rw [Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.single_apply, Pi.single_apply]

lemma mgen_dS : mgen .dS 1 = !![0, 1, 0, 0, 0; 1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, 0, 0] := by
  ext i j; rw [mgen_apply]; fin_cases i <;> fin_cases j <;> simp [nul, Space.sgn]

lemma mgen_adS : mgen .adS 1 = !![0, 0, 0, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 1, 0, 0, 0] := by
  ext i j; rw [mgen_apply]; fin_cases i <;> fin_cases j <;> simp [nul, Space.sgn]

lemma trans_gen (S : Space) (a : ℝ) : trans S a = 1 + a • mgen S 1 + (a ^ 2 / 2) • (mgen S 1 * mgen S 1) := by
  cases S
  · rw [mgen_dS]
    ext i j; fin_cases i <;> fin_cases j <;> simp [trans, Matrix.mul_apply, Fin.sum_univ_five, sub_eq_add_neg]
  · rw [mgen_adS]
    ext i j; fin_cases i <;> fin_cases j <;> simp [trans, Matrix.mul_apply, Fin.sum_univ_five, sub_eq_add_neg]

lemma gen_cnj (S : Space) (M : M5) : cnj S M (mgen S 1) = mgen S M := by
  unfold cnj mgen
  rw [Matrix.one_mulVec, Matrix.one_mulVec]
  have a : ∀ u v : Fin 5 → ℝ, M * Matrix.vecMulVec u v * Mᵀ = Matrix.vecMulVec (M *ᵥ u) (M *ᵥ v) := fun u v => by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  rw [← a, ← a, ← sub_mul, ← mul_sub]
  calc _ = M * (Matrix.vecMulVec (Pi.single 1 1) (nul S) - Matrix.vecMulVec (nul S) (Pi.single 1 1)) * (gm S * gm S) * Mᵀ * gm S := by simp only [mul_assoc]
    _ = _ := by rw [gm_sq, mul_one]

lemma cnj_trans {M : M5} (h : Isom S M) (a : ℝ) : cnj S M (trans S a) = 1 + a • mgen S M + (a ^ 2 / 2) • (mgen S M * mgen S M) := by
  have l := isom_left h.1
  have r := isom_right h.1
  rw [trans_gen, ← gen_cnj S M]
  unfold cnj
  have e : M * mgen S 1 * (gm S * Mᵀ * gm S) * (M * mgen S 1 * (gm S * Mᵀ * gm S)) = M * (mgen S 1 * mgen S 1) * (gm S * Mᵀ * gm S) := by
    calc _ = M * mgen S 1 * (gm S * Mᵀ * gm S * M) * mgen S 1 * (gm S * Mᵀ * gm S) := by simp only [mul_assoc]
      _ = _ := by rw [l, mul_one]; simp only [mul_assoc]
  rw [e, mul_add, mul_add, add_mul, add_mul, mul_one, r, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]

lemma gen_zero {ι : Type*} {l : Filter ι} {M : ι → M5} (h1 : Tendsto (fun i => sq5 (M i *ᵥ nul S)) l (𝓝 0)) (h2 : ∀ᶠ i in l, sq5 (M i *ᵥ Pi.single 1 1) ≤ 1) : Tendsto (fun i => mgen S (M i)) l (𝓝 0) := by
  have s : ∀ (x : Fin 5 → ℝ) j, x j ^ 2 ≤ sq5 x := fun x j => Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have n : ∀ j, Tendsto (fun i => (M i *ᵥ nul S) j) l (𝓝 0) := fun j => by
    have := squeeze_zero (fun _ => sq_nonneg _) (fun i => s (M i *ᵥ nul S) j) h1
    have := (Real.continuous_sqrt.tendsto 0).comp this
    rw [Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 (this.congr fun i => Real.sqrt_sq_eq_abs _)
  have b : ∀ j, ∀ᶠ i in l, |(M i *ᵥ Pi.single 1 1) j| ≤ 1 := fun j => h2.mono fun i hi => abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact (s _ j).trans hi)
  have p : ∀ j k, Tendsto (fun i => (M i *ᵥ Pi.single 1 1) j * (M i *ᵥ nul S) k) l (𝓝 0) := fun j k =>
    bdd_le_mul_tendsto_zero' 1 (b j) (n k)
  have q : Tendsto (fun i => Matrix.vecMulVec (M i *ᵥ Pi.single 1 1) (M i *ᵥ nul S) - Matrix.vecMulVec (M i *ᵥ nul S) (M i *ᵥ Pi.single 1 1)) l (𝓝 0) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => by
      have := (p j k).sub (p k j)
      rw [sub_zero] at this
      exact this.congr fun i => by simp [Matrix.vecMulVec_apply]; ring
  have c : Continuous fun X : M5 => X * gm S := continuous_id.matrix_mul continuous_const
  have := (c.tendsto 0).comp q
  rw [zero_mul] at this; exact this

/-! ### The theorem -/

/-- The orthogonal matrices form a compact set. -/
lemma orth_compact : IsCompact {k : M5 | kᵀ * k = 1} := by
  refine (hs_compact 5).of_isClosed_subset (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const) fun k (hk : kᵀ * k = 1) => ?_
  have a := fun i => congrFun (congrFun hk i) i
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4
  simp [Matrix.mul_apply, Fin.sum_univ_five] at a0 a1 a2 a3 a4
  simp only [Set.mem_ofPred_eq, hs, Fin.sum_univ_five]; linarith

/-- A limit of isometries is an isometry. -/
lemma isom_closed (S : Space) : IsClosed {M : M5 | Isom S M} := by
  have e : {M : M5 | Isom S M} = {M | Mᵀ * gm S * M = gm S} ∩ {M | 0 ≤ ori S M} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isom_iff]
    exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 (ori_ne h.1).symm⟩⟩
  rw [e]
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter (isClosed_le continuous_const (ori_cont S))

lemma cnj_cont (S : Space) (T : M5) : Continuous fun M => cnj S M T :=
  (continuous_id.matrix_mul continuous_const).matrix_mul ((continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul continuous_const)

lemma hs_inv {M : M5} (S : Space) : hs (gm S * Mᵀ * gm S) = hs M := by
  cases S <;> simp [hs, gm, Fin.sum_univ_five, Matrix.diagonal, Matrix.mul_apply, Space.sgn] <;> ring

section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {U : M5 → K →L[ℂ] K}

/-- **Howe and Moore, for the isometries of the curved spaces.**  Let `U` be a strongly continuous unitary representation such that the matrix elements of the translations `trans S a` tend to zero for
`a → ∞`.  Then the matrix elements tend to zero along every family of isometries that leaves all compact sets. -/
theorem howe (uni : ∀ Λ, Isom S Λ → ∀ x y, inner ℂ (U Λ x) (U Λ y) = inner ℂ x y) (one : U 1 = 1) (mul : ∀ Λ M, Isom S Λ → Isom S M → Isom S (Λ * M) ∧ U Λ * U M = U (Λ * M))
    (cont : ∀ x, Continuous fun Λ : {Λ // Isom S Λ} => U Λ.1 x) (d : ∀ x y, Tendsto (fun a => inner ℂ x (U (trans S a) y)) atTop (𝓝 0))
    {ι : Type*} {l : Filter ι} {Λ : ι → M5} (hΛ : ∀ i, Isom S (Λ i)) (inf : Tendsto Λ l (cocompact M5)) (x y : K) : Tendsto (fun i => inner ℂ x (U (Λ i) y)) l (𝓝 0) := by
  classical
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  have inf : Tendsto Λ g (cocompact M5) := inf.mono_left hg
  set M : ι → M5 := fun i => gm S * (Λ i)ᵀ * gm S with hM
  have iM : ∀ i, Isom S (M i) := fun i => isom_inv (hΛ i)
  have big : Tendsto (fun i => boo S (M i)) g atTop := by
    have a : Tendsto (fun i => hs (Λ i)) g atTop := hs_inf.comp inf
    have b : ∀ i, boo S (M i) = (hs (Λ i) - 5) / 4 := fun i => by rw [← hs_inv S]; change _ = ((∑ i', ∑ j, M i i' j ^ 2) - 5) / 4; rw [boo_le (iM i)]; ring
    simp only [b]
    exact (tendsto_atTop_add_const_right _ (-5) a).atTop_div_const (by norm_num)
  have ex : ∀ i, ∃ k, Isom S k ∧ kᵀ * k = 1 ∧ (0 < boo S (M i) → sq5 ((M i * k) *ᵥ nul S) ≤ 1 / boo S (M i) ∧ sq5 ((M i * k) *ᵥ Pi.single 1 1) = 1) := fun i => by
    by_cases h : 0 < boo S (M i)
    · obtain ⟨k, a, b, c, e⟩ := kak (iM i) h
      rw [Matrix.mulVec_mulVec] at c e
      exact ⟨k, a, b, fun _ => ⟨c, e⟩⟩
    · exact ⟨1, isom_one S, by simp, fun k => absurd k h⟩
  choose k hk ok pr using ex
  obtain ⟨κ, -, lim⟩ := orth_compact.ultrafilter_le_nhds (g.map k) (le_principal_iff.2 (mem_map.2 (univ_mem' ok)))
  have lim : Tendsto k g (𝓝 κ) := lim
  have iκ : Isom S κ := (isom_closed S).mem_of_tendsto lim (Eventually.of_forall hk)
  have iso : ∀ {Λ}, Isom S Λ → ∀ x, ‖U Λ x‖ = ‖x‖ := fun h x => by rw [@norm_eq_sqrt_re_inner ℂ, uni _ h, ← @norm_eq_sqrt_re_inner ℂ]
  have icn : ∀ {N}, Isom S N → ∀ a, Isom S (cnj S N (trans S a)) := fun h a => (mul _ _ (mul _ _ h (trans_isom S a)).1 (isom_inv h)).1
  have iN : ∀ i, Isom S (M i * k i) := fun i => (mul _ _ (iM i) (hk i)).1
  have small : Tendsto (fun i => mgen S (M i * k i)) g (𝓝 0) := by
    have pos := big.eventually_gt_atTop 0
    refine gen_zero ?_ (pos.mono fun i h => ((pr i h).2).le)
    refine squeeze_zero' (Eventually.of_forall fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) (pos.mono fun i h => (pr i h).1) ?_
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp big
  have str : ∀ {N : ι → M5} {N₀ : M5} (h : ∀ i, Isom S (N i)) (h₀ : Isom S N₀), Tendsto N g (𝓝 N₀) → ∀ x, Tendsto (fun i => U (N i) x) g (𝓝 (U N₀ x)) := fun {N N₀} h h₀ t x =>
    ((cont x).tendsto ⟨N₀, h₀⟩).comp (tendsto_subtype_rng.2 t : Tendsto (fun i => (⟨N i, h i⟩ : {Λ // Isom S Λ})) g (𝓝 ⟨N₀, h₀⟩))
  refine mautner g (V := fun i => U (Λ i)) (fun i => iso (hΛ i)) (A := fun a => U (cnj S κ (trans S a))) (A' := fun i a => U (cnj S (k i) (trans S a)))
    (B := fun i a => U (cnj S (M i * k i) (trans S a))) (fun i a => uni _ (icn (hk i) a)) (fun i a y => ?_) (fun a x => ?_) (fun a y => ?_) (fun x y => ?_) x y
  · have e1 := (mul _ _ (icn (hk i) a) (hΛ i)).2
    have e2 := (mul _ _ (hΛ i) (icn (iN i) a)).2
    have := congrArg (fun L : K →L[ℂ] K => L y) (e1.trans ((congrArg U (cnj_move (T := trans S a) (k := k i) (hΛ i))).trans e2.symm))
    exact this
  · exact str (fun i => icn (hk i) a) (icn iκ a) (((cnj_cont S _).tendsto κ).comp lim) x
  · have t : Tendsto (fun i => cnj S (M i * k i) (trans S a)) g (𝓝 1) := by
      have c2 : Continuous fun X : M5 => X * X := continuous_id.matrix_mul continuous_id
      have c : Continuous fun X : M5 => 1 + a • X + (a ^ 2 / 2) • (X * X) := (continuous_const.add (continuous_id.const_smul a)).add (c2.const_smul (a ^ 2 / 2))
      have := (c.tendsto 0).comp small
      simp only [smul_zero, add_zero, mul_zero] at this
      exact this.congr fun i => (cnj_trans (iN i) a).symm
    have := str (fun i => icn (iN i) a) (isom_one S) t y
    rwa [one] at this
  · have i' := isom_inv iκ
    have e : ∀ a, inner ℂ x (U (cnj S κ (trans S a)) y) = inner ℂ (U (gm S * κᵀ * gm S) x) (U (trans S a) (U (gm S * κᵀ * gm S) y)) := fun a => by
      have e1 : U (cnj S κ (trans S a)) = U κ * U (trans S a) * U (gm S * κᵀ * gm S) := by
        rw [(mul _ _ iκ (trans_isom S a)).2, (mul _ _ (mul _ _ iκ (trans_isom S a)).1 i').2]; rfl
      have e2 : x = U κ (U (gm S * κᵀ * gm S) x) := by
        have := (mul _ _ iκ i').2
        rw [isom_right iκ.1, one] at this
        exact (congrArg (fun L : K →L[ℂ] K => L x) this).symm
      rw [e1]
      conv_lhs => rw [e2]
      exact uni _ iκ _ _
    simp only [e]; exact d _ _
end

end RealTime.Wick
