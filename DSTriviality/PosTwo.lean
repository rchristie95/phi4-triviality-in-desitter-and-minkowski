import DSTriviality.CritFin

/-!
# The two-point function is positive

At every coupling `J > 0` the two-point functions of the Ising model and of the `φ⁴` models on `ℤ⁴` are positive (`ising_pos`, `phi_pos`): a path of edges
is a current with the right sources.
-/

open Finset
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S] {K : Sym2 S → ℝ≥0}

/-- Two spins connected by edges with positive coupling have a positive correlation. -/
lemma cr_pos {x y : S} (h : con (univ.filter fun e => 0 < K e) x y) : 0 < cr K (dl x + dl y) := by
  obtain ⟨T, h1, h2⟩ := con_edges h
  refine ENNReal.div_pos ?_ (Z_ne_top inc K ∅ 0)
  set n : Sym2 S → ℕ := fun e => if e ∈ T then 1 else 0 with hn
  have s : src inc n = dl x + dl y := by rw [← h2]; simp [src, hn, ite_smul]
  have w0 : 0 < w K n := by
    unfold w
    refine ENNReal.coe_pos.2 (prod_pos fun e _ => ?_)
    simp only [hn]
    split_ifs with k
    · simpa using (mem_filter.1 (h1 k)).2
    · simp
  refine (w0.trans_le ?_).ne'
  unfold Z
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  rw [ite_eq_left ⟨by simp, s⟩]

end DSTriviality.Current

namespace DSTriviality.Flat

open Current
open Spin (ising ising_law gInf gV)
open GS (nphi)

variable {J : ℝ≥0}

/-- **The Ising two-point function is positive.** -/
theorem ising_pos (hJ : 0 < J) (x : Z4) : 0 < SS (ising 1) J x := by
  classical
  -- it is enough to consider the axis
  set n := 4 * nrm x with hn
  have ax : SS (ising 1) J (Fin.cons (n : ℤ) 0) ≤ SS (ising 1) J x := by
    refine S_four (ising_law 1) ?_
    exact (le_of_eq (by rw [Fin.cons_zero, Int.natAbs_natCast])).trans (le_nrm (Fin.cons (n : ℤ) 0 : Z4) 0)
  refine lt_of_lt_of_le ?_ ax
  set e : ℕ → Z4 := fun k => Fin.cons (k : ℤ) 0 with he
  set V : Finset Z4 := (range (n + 1)).image e with hV
  have eV : ∀ k, k ≤ n → e k ∈ V := fun k hk => mem_image_of_mem _ (mem_range.2 (by omega))
  have e0 : e 0 = 0 := by funext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp [he]
  set K := bondK J (le_refl (0 : ℝ)) 1 V with hK
  have step : ∀ k (hk : k ≤ n), con (univ.filter fun f => 0 < K f) ((⟨e 0, eV 0 (Nat.zero_le _)⟩ : V), (0 : Fin 1)) (⟨e k, eV k hk⟩, 0) := fun k => by
    induction k with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← NNReal.coe_pos, hK, bondK_coe]
      have nb : Spin.nn (e k) (e (k + 1)) := ⟨0, Or.inr (by simp [he]), fun l hl => by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl; simp [he]⟩
      have : bond J 0 1 (e k) (e (k + 1)) = fl J (e k) (e (k + 1)) := by simp [bond, Spin.cpl, fl]
      rw [this]
      unfold fl
      rw [ite_eq_left nb]; exact_mod_cast hJ
  have p := cr_pos (con_symm (step n le_rfl))
  rw [cr_two] at p
  rw [← isG_SS]
  refine p.trans_le ?_
  have g : ENNReal.ofReal (gV (ising 1) (bond J 0 1) V (e n) (e 0)) ≤ isG J 0 1 (e n) (e 0) :=
    le_iSup (fun V => ENNReal.ofReal (gV (ising 1) (bond J 0 1) V (e n) (e 0))) V
  exact g.trans_eq (by rw [e0])

/-- **The `φ⁴` two-point function is positive.** -/
theorem phi_pos {l : ℝ} (hl : 0 < l) (mu : ℝ) (hJ : 0 < J) (x : Z4) : 0 < SS (nphi l mu) J x := by
  obtain ⟨T, c, T0, c0, h⟩ := phi_cmp hl mu
  refine lt_of_lt_of_le ?_ (h J x)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (pow_pos T0 2)).ne' (ising_pos (mul_pos c0 hJ) x).ne'

end DSTriviality.Flat
