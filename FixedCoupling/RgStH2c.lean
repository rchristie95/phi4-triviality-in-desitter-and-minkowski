import FixedCoupling.RgStH2b
/-!
# Package 8, file 2c: 8a. Analyticity of `V̂` and `K⁽²⁾`
-/
open Finset
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section
variable {L N j : ℕ} [NeZero L]
theorem stH_mon_smooth {M : ℕ} [NeZero M] (S : sY_Idx 4) (x : norm_Site 4 M) : ContDiff ℝ ∞ fun φ : norm_Site 4 M → ℝ => (st_mon S φ x : ℂ) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  cases S <;> simp only [st_mon, st_D, st_L] <;> (try split_ifs) <;> fun_prop
theorem stH_mon_zero {M : ℕ} (S : sY_Idx 4) (x : norm_Site 4 M) : st_mon S (0 : norm_Site 4 M → ℝ) x = if S = .one then 1 else 0 := by
  cases S <;> simp [st_mon, st_D]
/-- `(1-Loc_x)F` vanishes at zero field. -/
theorem stH_oml_zero (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) : st_oml x F 0 = 0 := by
  simp only [st_oml, Pi.sub_apply, st_Vx, stH_mon_zero]
  rw [sum_eq_single sY_Idx.one (fun S _ h => by simp [h]) (by simp)]; simp [st_locx, st_loc]
theorem stH_WB_zero (w : st_Cov L N) (A A' : st_Pot L N) (b : st_Blk L N j) : (∑ x ∈ st_bl b, st_Wb w A A' x) 0 = 0 := by
  rw [Finset.sum_apply]
  exact sum_eq_zero fun x _ => by simp [st_Wb, stH_oml_zero]
/-- `I(b)(0) = e^{-V(b)(0)}`, never zero. -/
theorem stH_I_zero (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N j) : st_I w V b 0 = Complex.exp (-st_Vb V b 0) := by
  have h : st_WB w V b 0 = 0 := stH_WB_zero w V V b
  simp [st_I, h]
theorem stH_I_ne (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N j) : st_I w V b 0 ≠ 0 := by
  rw [stH_I_zero]; exact Complex.exp_ne_zero _

/-- From the rule `f (a A + B) = a f A + f B` to a linear map. -/
theorem stH_lin {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] {f : M → M'}
    (h : ∀ (a : ℂ) A B, f (a • A + B) = a • f A + f B) : ∃ l : M →ₗ[ℂ] M', ∀ A, l A = f A := by
  have h0 : f 0 = 0 := by have := h 1 0 0; rw [one_smul, one_smul, add_zero] at this; exact left_eq_add.1 this
  exact ⟨{ toFun := f, map_add' := fun A B => by simpa using h 1 A B, map_smul' := fun a A => by simpa [h0] using h a A 0 }, fun _ => rfl⟩

/-- The basis of the space of potentials. -/
noncomputable def stH_e (p : norm_Site 4 (L ^ N) × sY_Idx 4) : st_Pot L N := Pi.single p.1 (Pi.single p.2 1)
theorem stH_e_sum (V : st_Pot L N) : V = ∑ p : norm_Site 4 (L ^ N) × sY_Idx 4, V p.1 p.2 • stH_e p := by
  funext x S
  rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_apply, sum_eq_single x, Finset.sum_apply, Finset.sum_apply, sum_eq_single S]
  · simp [stH_e]
  · intro T _ hT; simp [stH_e, hT.symm]
  · simp
  · intro y _ hy; rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_eq_zero fun T _ => by simp [stH_e, Pi.single_apply, hy.symm]
  · simp
/-- `W` in the basis. -/
theorem stH_Wb_exp {w : st_Cov L N} (hl : ∀ (a : ℂ) (A B C : st_Pot L N), st_Wb w (a • A + B) C = a • st_Wb w A C + st_Wb w B C ∧
    st_Wb w C (a • A + B) = a • st_Wb w C A + st_Wb w C B) (A A' : st_Pot L N) (x φ) :
    st_Wb w A A' x φ = ∑ p : norm_Site 4 (L ^ N) × sY_Idx 4, ∑ q : norm_Site 4 (L ^ N) × sY_Idx 4, A p.1 p.2 * (A' q.1 q.2 * st_Wb w (stH_e p) (stH_e q) x φ) := by
  obtain ⟨l, hl1⟩ := stH_lin (f := fun A => st_Wb w A A') fun a A B => (hl a A B A').1
  have e1 : st_Wb w A A' = ∑ p : norm_Site 4 (L ^ N) × sY_Idx 4, A p.1 p.2 • st_Wb w (stH_e p) A' := by
    rw [← hl1]; conv_lhs => rw [stH_e_sum A]
    rw [map_sum]; exact sum_congr rfl fun p _ => by rw [map_smul, hl1]
  rw [e1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨l, hl2⟩ := stH_lin (f := fun A' => st_Wb w (stH_e p) A') fun a A B => (hl a A B (stH_e p)).2
  have e2 : st_Wb w (stH_e p) A' = ∑ q : norm_Site 4 (L ^ N) × sY_Idx 4, A' q.1 q.2 • st_Wb w (stH_e p) (stH_e q) := by
    rw [← hl2]; conv_lhs => rw [stH_e_sum A']
    rw [map_sum]; exact sum_congr rfl fun p _ => by rw [map_smul, hl2]
  rw [e2]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]

variable {n : ℕ} {O : Set (Fin n → ℂ)} {φ₀ : st_Fld L N} {m : ℕ} {V : (Fin n → ℂ) → st_Pot L N}
theorem stH_VX_An (hO : IsOpen O) (hV : ∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O) (s) : stH_An O φ₀ m fun z φ => st_VX (V z) s φ := by
  simp only [st_VX, Finset.sum_apply, st_Vx]
  exact stH_An.sum hO _ fun x _ => stH_An.sum hO _ fun S _ => (stH_An_coef (hV x S)).mul hO (stH_An_const (stH_mon_smooth S x).contDiffAt)
theorem stH_WB_An {w : st_Cov L N} (hl : ∀ (a : ℂ) (A B C : st_Pot L N), st_Wb w (a • A + B) C = a • st_Wb w A C + st_Wb w B C ∧
    st_Wb w C (a • A + B) = a • st_Wb w C A + st_Wb w C B) (hs : ∀ A A' x, ContDiff ℝ ∞ (st_Wb w A A' x)) (hO : IsOpen O)
    (hV : ∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O) (b : st_Blk L N j) : stH_An O φ₀ m fun z φ => st_WB w (V z) b φ := by
  simp only [st_WB, st_W, Finset.sum_apply]
  refine stH_An.sum hO _ fun x _ => ?_
  rw [show (fun z φ => st_Wb w (V z) (V z) x φ) = _ from funext fun z => funext fun φ => stH_Wb_exp hl (V z) (V z) x φ]
  exact stH_An.sum hO _ fun p _ => stH_An.sum hO _ fun q _ => (stH_An_coef (hV _ _)).mul hO
    ((stH_An_coef (hV _ _)).mul hO (stH_An_const (hs _ _ x).contDiffAt))
theorem stH_I_An {w : st_Cov L N} (hl : ∀ (a : ℂ) (A B C : st_Pot L N), st_Wb w (a • A + B) C = a • st_Wb w A C + st_Wb w B C ∧
    st_Wb w C (a • A + B) = a • st_Wb w C A + st_Wb w C B) (hs : ∀ A A' x, ContDiff ℝ ∞ (st_Wb w A A' x)) (hO : IsOpen O)
    (hV : ∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O) (b : st_Blk L N j) : stH_An O φ₀ m fun z φ => st_I w (V z) b φ := by
  have h1 : stH_An O φ₀ m fun z φ => (-1 : ℂ) * st_Vb (V z) b φ := (stH_An_const (g := fun _ => (-1 : ℂ)) contDiffAt_const).mul hO (stH_VX_An hO hV _)
  have := (h1.cexp hO).mul hO ((stH_An_const (g := fun _ => (1 : ℂ)) contDiffAt_const).add hO (stH_WB_An hl hs hO hV b))
  simpa only [st_I, neg_one_mul] using this

/-- The coefficients of `Loc` of an analytic family of germs. -/
theorem stH_loc_an (hO : IsOpen O) {F : (Fin n → ℂ) → st_Fn L N} (h : stH_An O 0 4 F) (z₀ : norm_Site 4 (L ^ N)) (X) (S) :
    AnalyticOnNhd ℂ (fun z => st_loc z₀ X (F z) S) O := by
  have hp : ∀ k ≤ 4, ∀ f, AnalyticOnNhd ℂ (fun z => st_pr k (F z) f) O := fun k hk f => by
    unfold st_pr
    exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun y _ => analyticOnNhd_const.mul (h.iter hO k hk _))
  have h2 := hp 2 (by norm_num)
  have h4 := hp 4 le_rfl
  have d : ∀ {f : (Fin n → ℂ) → ℂ} (c : ℂ), AnalyticOnNhd ℂ f O → AnalyticOnNhd ℂ (fun z => f z / c) O := fun c h => by
    simp only [div_eq_mul_inv]; exact h.mul analyticOnNhd_const
  cases S <;> simp only [st_loc]
  · exact d _ h.an
  · exact d _ (h2 _)
  · exact d _ (h4 _)
  · exact d _ (h2 _)
  · exact analyticOnNhd_const.mul ((d _ (h2 _)).sub ((analyticOnNhd_const.mul (d _ (h2 _))).mul analyticOnNhd_const))
  · exact analyticOnNhd_const.mul ((d _ (h2 _)).sub ((analyticOnNhd_const.mul (d _ (h2 _))).mul analyticOnNhd_const))

/-- `circ` of analytic families at one field. -/
theorem stH_circ_an {I : (Fin n → ℂ) → st_Blk L N j → ℂ} {K : (Fin n → ℂ) → Finset (st_Blk L N j) → ℂ} (hI : ∀ b, AnalyticOnNhd ℂ (fun z => I z b) O)
    (hK : ∀ X, Conn (st_G L N j) X → AnalyticOnNhd ℂ (fun z => K z X) O) (X) : AnalyticOnNhd ℂ (fun z => circ (st_G L N j) (I z) (K z) X) O := by
  classical
  unfold circ ext
  exact Finset.analyticOnNhd_fun_sum _ fun Y _ => (Finset.analyticOnNhd_fun_prod _ fun b _ => hI b).mul
    (Finset.analyticOnNhd_fun_prod _ fun W hW => hK W (mem_filter.1 hW).2.1)
/-- `alg_Rp` of analytic families at one field. -/
theorem stH_Rp_an {I : (Fin n → ℂ) → st_Blk L N j → ℂ} {K : (Fin n → ℂ) → Finset (st_Blk L N j) → ℂ} {J : (Fin n → ℂ) → st_Blk L N j → Finset (st_Blk L N j) → ℂ}
    (hI : ∀ b, AnalyticOnNhd ℂ (fun z => I z b) O) (hK : ∀ X, Conn (st_G L N j) X → AnalyticOnNhd ℂ (fun z => K z X) O)
    (hJ : ∀ b X, AnalyticOnNhd ℂ (fun z => J z b X) O) (X) :
    AnalyticOnNhd ℂ (fun z => alg_Rp (st_G L N j) (Small (st_G L N j)) univ (I z) (K z) (J z) X) O := by
  classical
  have hP : ∀ s : Finset (st_Blk L N j), AnalyticOnNhd ℂ (fun z => ∏ b ∈ s, I z b) O := fun s => Finset.analyticOnNhd_fun_prod _ fun b _ => hI b
  have hA : ∀ W, AnalyticOnNhd ℂ (fun z => alg_J (Small (st_G L N j)) (I z) (J z) W) O := fun W => by
    unfold alg_J; split_ifs
    · exact Finset.analyticOnNhd_fun_sum _ fun b _ => (hP _).mul (hJ b W)
    · exact analyticOnNhd_const
  unfold alg_Rp ext
  refine Finset.analyticOnNhd_fun_sum _ fun Y _ => Finset.analyticOnNhd_fun_sum _ fun Z _ => Finset.analyticOnNhd_fun_sum _ fun b _ => ?_
  split_ifs
  · exact ((hP _).mul (Finset.analyticOnNhd_fun_prod _ fun W hW => (hK W (mem_filter.1 hW).2.1).sub (hA W))).mul
      (Finset.analyticOnNhd_fun_prod _ fun z _ => (hP _).mul (hJ _ _))
  · exact analyticOnNhd_const
end

/-- Values at a field. -/
theorem stH_Rp_eval {L N j : ℕ} [NeZero L] (I : st_Blk L N j → st_Fn L N) (K : st_Act L N j) (J : st_Blk L N j → Finset (st_Blk L N j) → st_Fn L N) (X) (ψ : st_Fld L N) :
    alg_Rp (st_G L N j) (Small (st_G L N j)) univ I K J X ψ =
      alg_Rp (st_G L N j) (Small (st_G L N j)) univ (fun b => I b ψ) (fun Y => K Y ψ) (fun b Y => J b Y ψ) X :=
  (st_Rp_map (Pi.evalRingHom _ ψ) _ _ I K J X).symm

/-- What is used of packages 1, 2 about `W` at scale `j`. -/
theorem stH_Wfacts (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (E : st_Env) (hE : E.Ok) :
    (∀ (a : ℂ) (A B C : E.Pot), st_Wb E.w (a • A + B) C = a • st_Wb E.w A C + st_Wb E.w B C ∧
      st_Wb E.w C (a • A + B) = a • st_Wb E.w C A + st_Wb E.w C B) ∧ ∀ (A A' : E.Pot) x, ContDiff ℝ ∞ (st_Wb E.w A A' x) :=
  ⟨fun a A B C => by
    obtain ⟨u, v, -⟩ := h1g E hE E.w E.w (h2a E hE).2.1 (h2a E hE).2.1 a A B C
    exact ⟨u, v⟩, fun A A' x => (h2e E hE A A' x).2.2.1.smooth⟩

/-- 8a without the smallness conditions, and in the strong form for `Q`. -/
theorem stH_8a (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (E : st_Env) (hE : E.Ok) {n : ℕ} {O : Set (Fin n → ℂ)} {V : (Fin n → ℂ) → E.Pot} {K : (Fin n → ℂ) → E.Act}
    (hO : IsOpen O) (hKs : ∀ z ∈ O, ∀ X, Conn E.G X → ContDiff ℝ ∞ (K z X)) (hV : ∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O)
    (hK : ∀ m x, Conn E.G x → ∀ φ (f : Fin m → E.Fld), AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ m (K z x) φ f) O) :
    (∀ X, Small E.G X → ∀ x S, AnalyticOnNhd ℂ (fun z => st_LocX X (st_KI E.w (V z) (K z) X) x S) O) ∧
    (∀ x S, AnalyticOnNhd ℂ (fun z => st_Vh E.w (V z) (K z) x S) O) ∧
    ∀ X, ∀ φ, AnalyticOnNhd ℂ (fun z => st_K2 E.w (V z) (K z) X φ) O := by
  classical
  obtain ⟨hl, hs⟩ := stH_Wfacts h1g h2a h2e E hE
  have a1 : ∀ X, Small E.G X → ∀ x S, AnalyticOnNhd ℂ (fun z => st_LocX X (st_KI E.w (V z) (K z) X) x S) O := fun X hX x S => by
    unfold st_LocX
    split_ifs
    · refine stH_loc_an hO ?_ _ _ _
      have h1 : stH_An O (0 : E.Fld) 4 fun z => K z X := stH_An_of hO (fun z hz => (hKs z hz X hX.1).contDiffAt) fun k _ f => hK k X hX.1 0 f
      have h2 : stH_An O (0 : E.Fld) 4 fun z φ => ∏ b ∈ X, st_I E.w (V z) b φ := stH_An.prod hO _ fun b _ => stH_I_An hl hs hO hV b
      exact (h1.mul hO (h2.inv hO fun z _ => prod_ne_zero_iff.2 fun b _ => stH_I_ne _ _ _)).congr hO fun z _ => Filter.Eventually.of_forall fun φ => div_eq_mul_inv _ _
    · exact analyticOnNhd_const
  have a2 : ∀ x S, AnalyticOnNhd ℂ (fun z => st_Vh E.w (V z) (K z) x S) O := fun x S => by
    simp only [st_Vh, st_Q, Pi.sub_apply, Finset.sum_apply]
    exact (hV x S).sub (Finset.analyticOnNhd_fun_sum _ fun X hX => a1 X (mem_filter.1 hX).2 x S)
  refine ⟨a1, a2, fun X φ => ?_⟩
  have i1 : ∀ b : E.Bk, AnalyticOnNhd ℂ (fun z => st_I E.w (V z) b φ) O := fun b => (stH_I_An (m := 0) hl hs hO hV b).an
  have i2 : ∀ b : E.Bk, AnalyticOnNhd ℂ (fun z => st_I E.w (st_Vh E.w (V z) (K z)) b φ) O := fun b => (stH_I_An (m := 0) hl hs hO a2 b).an
  have hJ : ∀ (b : E.Bk) X, AnalyticOnNhd ℂ (fun z => st_J E.w (V z) (K z) b X φ) O := fun b X => by
    have k : ∀ X, Small E.G X → AnalyticOnNhd ℂ (fun z => st_Vb (st_LocX X (st_KI E.w (V z) (K z) X)) b φ) O := fun X hX =>
      (stH_VX_An (m := 0) (φ₀ := φ) hO (a1 X hX) (st_bl b)).an
    unfold st_J
    split_ifs with h1 h2
    · simp only [Pi.neg_apply, Finset.sum_apply]
      exact (Finset.analyticOnNhd_fun_sum _ fun X hX => k X (mem_filter.1 hX).2.1).neg
    · exact k X h2.1
    · exact analyticOnNhd_const
  simp only [st_K2, ← st_circ_eval, st_K1, stH_Rp_eval]
  exact stH_circ_an (I := fun z b => (st_I E.w (V z) b - st_I E.w (st_Vh E.w (V z) (K z)) b) φ) (fun b => (i1 b).sub (i2 b))
    (fun X hX => stH_Rp_an i1 (fun Y hY => by simpa using hK 0 Y hY φ 0) hJ X) X
/-- 8a. -/
theorem st_8a (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) : Spec8a :=
  st_lvl3_imp (fun E hE _ _ _ n O l V K hO hI hV hK => by
    obtain ⟨-, u, v⟩ := stH_8a h1g h2a h2e E hE hO (fun z hz => (hI z hz).adm.smooth) hV hK
    exact ⟨u, fun X _ => v X⟩) st_lvl3_ok
end Rg
