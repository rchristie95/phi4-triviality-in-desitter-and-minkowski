import FixedCoupling.RgNorm2
/-!
Package S4a, Lemma 8 of `laststep.md`, analysis: the Taylor norm `T(χ)` of functions that are smooth on an open set only:
products, inverses `‖F⁻¹‖ ≤ 1/(1-κ)`, logarithms `‖Log F‖ ≤ κ/(1-κ)`, linear images on a closed subspace.
-/
open Finset Filter Topology
open scoped Nat ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A A' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- The Taylor norm depends on the germ only. -/
lemma ln_A_congr (p : Seminorm ℝ E) {F F' : E → A} {χ : E} (h : F =ᶠ[𝓝 χ] F') (n : ℕ) : norm_A p F n χ = norm_A p F' n χ := by
  have := (h.iteratedFDeriv ℝ n).eq_of_nhds
  simp only [norm_A, norm_D, this]
lemma ln_T_congr (p : Seminorm ℝ E) {F F' : E → A} {χ : E} (h : F =ᶠ[𝓝 χ] F') : norm_T p F χ = norm_T p F' χ :=
  tsum_congr fun n => ln_A_congr p h n

lemma ln_ext [FiniteDimensional ℝ E] {F : E → A} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {χ : E} (hχ : χ ∈ U) :
    ∃ F' : E → A, ContDiff ℝ ∞ F' ∧ F' =ᶠ[𝓝 χ] F := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU χ hχ
  let f : ContDiffBump χ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun x => f x • F x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact f.contDiff.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hx))
    · have h1 : x ∉ tsupport f := fun h => hx (hb (by
        rw [f.tsupport_eq] at h
        exact Metric.closedBall_subset_ball (by simp only [f]; linarith) h))
      have h2 : (fun x => f x • F x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h1] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · filter_upwards [f.eventuallyEq_one] with y hy
    rw [hy]; simp

section
variable [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (p : Seminorm ℝ E) {χ : E} (hχ : χ ∈ U)
include hU hχ

lemma ln_T_mul {F G : E → R} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    norm_T p (fun x => F x * G x) χ ≤ norm_T p F χ * norm_T p G χ := by
  obtain ⟨F', h1, h2⟩ := ln_ext hU hF hχ
  obtain ⟨G', h3, h4⟩ := ln_ext hU hG hχ
  rw [← ln_T_congr p h2, ← ln_T_congr p h4, ← ln_T_congr p (show (fun x => F' x * G' x) =ᶠ[𝓝 χ] fun x => F x * G x from h2.mul h4)]
  exact norm_T_mul_le p h1 h3 χ

lemma ln_A_mul {F G : E → R} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (n : ℕ) :
    norm_A p (fun x => F x * G x) n χ ≤ ∑ i ∈ range (n + 1), norm_A p F i χ * norm_A p G (n - i) χ := by
  obtain ⟨F', h1, h2⟩ := ln_ext hU hF hχ
  obtain ⟨G', h3, h4⟩ := ln_ext hU hG hχ
  have hi : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have h := norm_A_mul_le p (h1.of_le hi) (h3.of_le hi) χ
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => norm_A p F' i χ * norm_A p G' j χ)] at h
  simp only [ln_A_congr p h2, ln_A_congr p h4] at h
  rwa [ln_A_congr p (show (fun x => F' x * G' x) =ᶠ[𝓝 χ] fun x => F x * G x from h2.mul h4)] at h

lemma ln_T_add {F G : E → A} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    norm_T p (fun x => F x + G x) χ ≤ norm_T p F χ + norm_T p G χ := by
  obtain ⟨F', h1, h2⟩ := ln_ext hU hF hχ
  obtain ⟨G', h3, h4⟩ := ln_ext hU hG hχ
  rw [← ln_T_congr p h2, ← ln_T_congr p h4, ← ln_T_congr p (show (fun x => F' x + G' x) =ᶠ[𝓝 χ] fun x => F x + G x from h2.add h4)]
  exact norm_T_add_le p h1 h3 χ

lemma ln_T_sum {ι : Type*} (s : Finset ι) {F : ι → E → A} (hF : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) U) :
    norm_T p (fun x => ∑ i ∈ s, F i x) χ ≤ ∑ i ∈ s, norm_T p (F i) χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (ln_T_add hU p hχ (hF i (mem_insert_self _ _)) (ContDiffOn.sum fun j hj => hF j (mem_insert_of_mem hj))).trans
      (add_le_add le_rfl (ih fun j hj => hF j (mem_insert_of_mem hj)))

omit [FiniteDimensional ℝ E] in
/-- A linear map that is small on a closed subspace in which `F` takes its values. -/
theorem ln_T_lin (S : Submodule ℝ A) (hS : IsClosed (S : Set A)) (T : A →L[ℝ] A') {c : ℝ} (hc : 0 ≤ c) (hT : ∀ f ∈ S, ‖T f‖ ≤ c * ‖f‖)
    {F : E → A} (hF : ContDiffOn ℝ ∞ F U) (hFS : ∀ ψ ∈ U, F ψ ∈ S) : norm_T p (fun x => T (F x)) χ ≤ ENNReal.ofReal c * norm_T p F χ := by
  rw [norm_T, norm_T, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have hi : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hFn : ContDiffAt ℝ n F χ := (hF.contDiffAt (hU.mem_nhds hχ)).of_le hi
  have h1 : ∀ v, iteratedFDeriv ℝ n F χ v ∈ S := by
    intro v
    have : IsClosed (S : Set A) := hS
    have h2 : (fun x => S.mkQL (F x)) =ᶠ[𝓝 χ] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hχ] with y hy
      simpa using hFS y hy
    have h3 := (h2.iteratedFDeriv ℝ n).eq_of_nhds
    have h4 := S.mkQL.iteratedFDeriv_comp_left hFn le_rfl
    have h5 : S.mkQL (iteratedFDeriv ℝ n F χ v) = 0 := by
      have := congrArg (fun m => m v) (h4.symm.trans h3)
      rw [show iteratedFDeriv ℝ n (fun _ : E => (0 : A ⧸ S)) χ = 0 from by rw [show (fun _ : E => (0 : A ⧸ S)) = 0 from rfl, iteratedFDeriv_zero]; rfl] at this
      simpa using this
    simpa using h5
  rw [norm_A, norm_A, ← mul_assoc, mul_comm (ENNReal.ofReal c), mul_assoc]
  refine mul_le_mul_right (norm_D_le fun f hf => ?_) _
  have h6 := congrArg (fun m => m f) (T.iteratedFDeriv_comp_left hFn le_rfl)
  have h7 : iteratedFDeriv ℝ n (fun x => T (F x)) χ f = T (iteratedFDeriv ℝ n F χ f) := h6
  rw [h7]
  refine le_trans ?_ (mul_le_mul_right (norm_le_D p F χ f hf) _)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hT _ (h1 f))
end

/-- A convolution of two sequences. -/
lemma ln_conv (a g : ℕ → ℝ≥0∞) (N : ℕ) : ∑ n ∈ range N, ∑ i ∈ range (n + 1), a i * g (n - i) ≤ (∑' i, a i) * ∑ n ∈ range N, g n := by
  rw [Finset.sum_range_diag_flip N fun i k => a i * g k]
  calc _ ≤ ∑ i ∈ range N, a i * ∑ k ∈ range N, g k := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_sum]
        exact sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))
    _ = (∑ i ∈ range N, a i) * ∑ k ∈ range N, g k := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_left (sum_le_tsum _) _

section
variable [FiniteDimensional ℝ E] [NormOneClass R] {U : Set E} (hU : IsOpen U) (p : Seminorm ℝ E) {χ : E} (hχ : χ ∈ U)
include hU hχ

/-- The inverse. -/
theorem ln_T_inv {F G : E → R} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (h1 : ∀ ψ ∈ U, F ψ * G ψ = 1) {κ : ℝ} (hκ : κ < 1)
    (hκ0 : 0 ≤ κ) (hT : norm_T p (fun x => F x - 1) χ ≤ ENNReal.ofReal κ) : norm_T p G χ ≤ ENNReal.ofReal (1 / (1 - κ)) := by
  have hF1 : ContDiffOn ℝ ∞ (fun x => F x - 1) U := hF.sub contDiffOn_const
  set a := fun n => norm_A p (fun x => F x - 1) n χ with ha
  set g := fun n => norm_A p G n χ with hg
  have hat : ∀ n, a n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((norm_A_le_T p _ n χ).trans hT)
  -- finiteness
  have hgt : ∀ n, g n ≠ ⊤ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [hg, norm_A_zero]
      | succ n =>
        have e : G =ᶠ[𝓝 χ] fun x => G χ + -G χ * ((F x - F χ) * G x) := by
          filter_upwards [hU.mem_nhds hχ] with y hy
          have := h1 y hy; have := h1 χ hχ
          linear_combination G χ * h1 y hy - G y * h1 χ hχ
        have hH : ContDiffOn ℝ ∞ (fun x => (F x - F χ) * G x) U := (hF.sub contDiffOn_const).mul hG
        obtain ⟨H', h3, h4⟩ := ln_ext hU hH hχ
        have h5 : g (n + 1) ≤ ‖-G χ‖ₑ * norm_A p (fun x => (F x - F χ) * G x) (n + 1) χ := by
          rw [hg]
          simp only
          rw [ln_A_congr p e, ln_A_congr p (show (fun x => G χ + -G χ * ((F x - F χ) * G x)) =ᶠ[𝓝 χ] fun x => G χ + -G χ * H' x from h4.mono fun x hx => by simp only [hx]), ← ln_A_congr p h4]
          have hi : ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
          refine (norm_A_add_le p contDiff_const (contDiff_const.mul (h3.of_le hi)) χ).trans ?_
          have h6 : norm_A p (fun _ : E => G χ) (n + 1) χ = 0 := by rw [norm_A, norm_D_const, mul_zero]
          rw [h6, zero_add]
          refine (norm_A_mul_le p contDiff_const (h3.of_le hi) χ).trans ?_
          rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => norm_A p (fun _ : E => -G χ) i χ * norm_A p H' j χ), sum_eq_single 0]
          · rw [norm_A_zero]; rfl
          · intro i _ hi0
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            rw [norm_A, norm_D_const, mul_zero, zero_mul]
          · simp
        refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ?_) h5
        refine ne_top_of_le_ne_top ?_ (ln_A_mul hU p hχ (hF.sub contDiffOn_const) hG (n + 1))
        refine ENNReal.sum_ne_top.2 fun i hi => ?_
        by_cases hi0 : i = 0
        · subst hi0; rw [norm_A_zero]; simp
        · refine ENNReal.mul_ne_top ?_ (ih _ (by omega))
          have h7 : norm_A p (fun x => F x - F χ) i χ = a i := by
            obtain ⟨F', h8, h9⟩ := ln_ext hU hF hχ
            have hii : ((i : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
            have e1 : ∀ c : R, iteratedFDeriv ℝ i (fun x => F x - c) χ = iteratedFDeriv ℝ i F' χ := fun c => by
              rw [((show (fun x => F x - c) =ᶠ[𝓝 χ] fun x => F' x - c from h9.mono fun x hx => by simp only [hx]).iteratedFDeriv ℝ i).eq_of_nhds]
              have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := χ) (f := F') (g := fun _ => c) (h8.of_le hii).contDiffAt contDiffAt_const
              rw [show (fun x => F' x - c) = F' - fun _ => c from rfl, this, iteratedFDeriv_const_of_ne hi0]; simp
            simp only [ha, norm_A, norm_D, e1]
          rw [h7]; exact hat i
  -- the sum
  have hrec : ∀ n, g n ≤ (if n = 0 then 1 else 0) + ∑ i ∈ range (n + 1), a i * g (n - i) := by
    intro n
    have e : G =ᶠ[𝓝 χ] fun x => 1 + -((F x - 1) * G x) := by
      filter_upwards [hU.mem_nhds hχ] with y hy
      linear_combination h1 y hy
    obtain ⟨H', h3, h4⟩ := ln_ext hU (hF1.mul hG) hχ
    have hi : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have h5 : g n ≤ norm_A p (fun _ : E => (1 : R)) n χ + norm_A p (fun x => (F x - 1) * G x) n χ := by
      rw [hg]; simp only
      rw [ln_A_congr p e, ln_A_congr p (show (fun x => 1 + -((F x - 1) * G x)) =ᶠ[𝓝 χ] fun x => 1 + -H' x from h4.mono fun x hx => by simp only [hx])]
      refine (norm_A_add_le p contDiff_const (h3.of_le hi).neg χ).trans (add_le_add le_rfl (le_of_eq ?_))
      rw [← ln_A_congr p h4]
      simp only [norm_A, norm_D]
      congr 1
      refine iSup_congr fun f => iSup_congr fun _ => ?_
      rw [show (fun y => -H' y) = -H' from rfl, iteratedFDeriv_neg]; simp
    refine h5.trans (add_le_add ?_ (ln_A_mul hU p hχ hF1 hG n))
    cases n with
    | zero => simp [norm_A_zero]
    | succ n => rw [norm_A, norm_D_const]; simp
  have hκ1 : ENNReal.ofReal κ < 1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hκ
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  set s := ∑ n ∈ range N, g n with hs
  have hst : s ≠ ⊤ := ENNReal.sum_ne_top.2 fun n _ => hgt n
  have h8 : s ≤ 1 + ENNReal.ofReal κ * s := by
    refine (sum_le_sum fun n _ => hrec n).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ((ln_conv a g N).trans (mul_le_mul_left hT _))
    rw [sum_ite_eq']; split_ifs <;> simp
  have h9 : s.toReal ≤ 1 + κ * s.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hst⟩) h8
    rwa [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hst), ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0,
      ENNReal.toReal_one] at this
  rw [← ENNReal.ofReal_toReal hst]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by linarith)).2 (by linarith))
end
end Rg
