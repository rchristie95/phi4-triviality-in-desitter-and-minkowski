module

public import DSTriviality.StatementWall
public import DSTriviality.HomGrow
public import DSTriviality.UrsellPhi

/-!
# The effect of the wall, exactly

Proof of `FlatTriviality.Wall`: the derivative of `⟨φ_x φ_y⟩_ε - ⟨φ_x φ_θy⟩_ε` in the strength `ε` of the wall bonds, and the two copies are independent at `ε = 0`.
-/

@[expose] public section

open MeasureTheory Finset
open DSTriviality DSTriviality.GS

namespace FlatTriviality

open PhiFour (nsq pair)
open Spin (G G4 ev Law)

variable {ρ : Measure ℝ} {S : Type} [Fintype S] [DecidableEq S] {K : S → S → ℝ} {W : S → ℝ}

lemma meanW_ev {V : Type} [Fintype V] (ρ : Measure ℝ) (M : V → V → ℝ) (f : (V → ℝ) → ℝ) : meanW ρ M f = ev ρ M f := rfl
lemma twoW_G {V : Type} [Fintype V] (ρ : Measure ℝ) (M : V → V → ℝ) (x y : V) : twoW ρ M x y = G ρ M x y := rfl
lemma ursW_U {V : Type} [Fintype V] (ρ : Measure ℝ) (M : V → V → ℝ) (x y u v : V) : ursW ρ M x y u v = Dom.U4 ρ M x y u v := by
  unfold ursW Dom.U4 G4
  simp only [twoW_G, meanW_ev, mul_assoc]

/-- The couplings at `ε = 0`, and minus the wall bonds. -/
def dA (K : S → S → ℝ) : Matrix (S ⊕ S) (S ⊕ S) ℝ := fun a b => dbl K 0 0 a b
def dQ (W : S → ℝ) : Matrix (S ⊕ S) (S ⊕ S) ℝ := fun a b => -dbl 0 W 1 a b

lemma dbl_Ks (K : S → S → ℝ) (W : S → ℝ) (ε : ℝ) : dbl K W ε = Src.Ks (dA K) (dQ W) ε := by
  ext a b
  change _ = dbl K 0 0 a b + -ε * -dbl 0 W 1 a b
  rcases a with a | a <;> rcases b with b | b <;> simp only [dbl, Pi.zero_apply] <;> (try split_ifs) <;> ring

/-- The mirror. -/
lemma dbl_mir (hρ : Law ρ) (ε : ℝ) (a b : S ⊕ S) : G ρ (dbl K W ε) a.swap b.swap = G ρ (dbl K W ε) a b := by
  have h := Spin.ev_equiv hρ (Equiv.sumComm S S) (dbl K W ε) fun φ => φ a * φ b
  have e : (fun x y => dbl K W ε (Equiv.sumComm S S x) (Equiv.sumComm S S y)) = dbl K W ε := by
    ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
  rw [e] at h
  exact h

lemma G_dbl (hρ : Law ρ) (K : S → S → ℝ) (W : S → ℝ) (a b : S ⊕ S) (ε : ℝ) :
    HasDerivAt (fun ε => G ρ (dbl K W ε) a b) (∑ u, W u * c4 ρ (dbl K W ε) a b (.inl u) (.inr u)) ε := by
  simp only [dbl_Ks K W]
  refine (G_ds hρ (dA K) (dQ W) a b ε).congr_deriv ?_
  have sy : ∀ u, c4 ρ (Src.Ks (dA K) (dQ W) ε) a b (.inr u) (.inl u) = c4 ρ (Src.Ks (dA K) (dQ W) ε) a b (.inl u) (.inr u) := fun u => by
    unfold c4 G4
    have g := Spin.G_symm ρ (Src.Ks (dA K) (dQ W) ε) (.inr u) (.inl u)
    have f : ∀ φ : S ⊕ S → ℝ, φ a * φ b * (φ (.inr u) * φ (.inl u)) = φ a * φ b * (φ (.inl u) * φ (.inr u)) := fun φ => by ring
    simp only [g, f]
  simp only [Fintype.sum_sum_type, dQ, dbl, Pi.zero_apply, neg_zero, zero_mul, sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul, sum_neg_distrib, sum_ite_eq, mem_univ, ite_true, sy]
  ring

lemma G4_cont (hρ : Law ρ) (K : S → S → ℝ) (W : S → ℝ) (a b c d : S ⊕ S) : Continuous fun ε => G4 ρ (dbl K W ε) a b c d := by
  refine continuous_iff_continuousAt.2 fun ε => ?_
  simp only [dbl_Ks K W]
  have := (Src.st_derivK hρ (dA K) (dQ W) 0 (Spin.tm4 a b c d) (-ε)).comp ε (hasDerivAt_neg ε)
  simp only [Src.st_ev] at this
  exact this.continuousAt

lemma G_cont (hρ : Law ρ) (K : S → S → ℝ) (W : S → ℝ) (a b : S ⊕ S) : Continuous fun ε => G ρ (dbl K W ε) a b :=
  continuous_iff_continuousAt.2 fun ε => (G_dbl hρ K W a b ε).continuousAt

lemma wall_cont (hρ : Law ρ) (K : S → S → ℝ) (W : S → ℝ) (x y : S) : Continuous (wallSum ρ K W x y) := by
  unfold wallSum oddW
  simp only [ursW_U, twoW_G]
  unfold Dom.U4
  have g := G_cont hρ K W
  have g4 := G4_cont hρ K W
  fun_prop

lemma pair_dbl (K : S → S → ℝ) (W : S → ℝ) (φ : S ⊕ S → ℝ) : pair (dbl K W 0) φ = pair K (fun u => φ (.inl u)) + pair K (fun u => φ (.inr u)) := by
  unfold pair
  simp only [Fintype.sum_sum_type, dbl, zero_mul, ite_self, sum_const_zero, add_zero, zero_add]
  ring

/-- At `ε = 0` the copies are independent. -/
lemma ev_dbl (hρ : Law ρ) (f g : (S → ℝ) → ℝ) : ev ρ (dbl K W 0) (fun φ => f (fun u => φ (.inl u)) * g (fun u => φ (.inr u))) = ev ρ K f * ev ρ K g := by
  have := hρ.fin
  have I : ∀ f g : (S → ℝ) → ℝ, ∫ φ, f (fun u => φ (.inl u)) * g (fun u => φ (.inr u)) * Real.exp (pair (dbl K W 0) φ) ∂Spin.free (S ⊕ S) ρ
      = (∫ φ, f φ * Real.exp (pair K φ) ∂Spin.free S ρ) * ∫ φ, g φ * Real.exp (pair K φ) ∂Spin.free S ρ := fun f g => by
    rw [← integral_prod_mul, ← (measurePreserving_sumPiEquivProdPi (X := fun _ : S ⊕ S => ℝ) fun _ => ρ).integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [pair_dbl, Real.exp_add]
    exact mul_mul_mul_comm (f fun u => φ (.inl u)) (g fun u => φ (.inr u)) (Real.exp (pair K fun u => φ (.inl u))) (Real.exp (pair K fun u => φ (.inr u)))
  have Z := I (fun _ => 1) fun _ => 1
  simp only [one_mul] at Z
  unfold ev
  rw [I, Z, mul_div_mul_comm]

lemma ev_one (hρ : Law ρ) (K : S → S → ℝ) : ev ρ K (fun _ => 1) = 1 := by
  unfold ev; simp only [one_mul]; exact div_self (Spin.Z_pos hρ K).ne'

lemma ev_odd (hρ : Law ρ) (K : S → S → ℝ) (x : S) : ev ρ K (fun φ => φ x) = 0 := by
  have := hρ.fin
  have h := (measurePreserving_pi (fun _ : S => ρ) (fun _ => ρ) fun _ => hρ.even).integral_comp (MeasurableEquiv.neg (S → ℝ)).measurableEmbedding fun φ : S → ℝ => φ x * Real.exp (pair K φ)
  have p : ∀ φ : S → ℝ, pair K (-φ) = pair K φ := fun φ => by unfold pair; simp only [Pi.neg_apply, mul_neg, neg_mul, neg_neg]
  have h' : -∫ φ, φ x * Real.exp (pair K φ) ∂Spin.free S ρ = ∫ φ, φ x * Real.exp (pair K φ) ∂Spin.free S ρ := by
    rw [← integral_neg]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun φ => ?_)) h
    change _ = (-φ) x * Real.exp (pair K (-φ))
    rw [p, Pi.neg_apply, neg_mul]
  unfold ev
  rw [show ∫ φ, φ x * Real.exp (pair K φ) ∂Spin.free S ρ = 0 by linarith, zero_div]

lemma G_zero (hρ : Law ρ) (x y : S) : G ρ (dbl K W 0) (.inl x) (.inl y) = G ρ K x y := by
  have h := ev_dbl (K := K) (W := W) hρ (fun φ => φ x * φ y) fun _ => 1
  rw [ev_one hρ, mul_one] at h
  simp only [mul_one] at h
  exact h

lemma G_cross (hρ : Law ρ) (x y : S) : G ρ (dbl K W 0) (.inl x) (.inr y) = 0 :=
  (ev_dbl (K := K) (W := W) hρ (fun φ => φ x) fun φ => φ y).trans (by rw [ev_odd hρ, zero_mul])

/-- **The effect of the wall.** -/
theorem wall : Wall := by
  intro ρ fi ne evn ga S _ _ K W x y
  have hρ : Law ρ := ⟨fi, ne, evn, ga⟩
  have c := wall_cont hρ K W x y
  refine ⟨c, ?_⟩
  have d : ∀ ε, HasDerivAt (fun ε => G ρ (dbl K W ε) (.inl x) (.inr y) - G ρ (dbl K W ε) (.inl x) (.inl y)) (wallSum ρ K W x y ε) ε := fun ε => by
    refine ((G_dbl hρ K W (.inl x) (.inr y) ε).sub (G_dbl hρ K W (.inl x) (.inl y) ε)).congr_deriv ?_
    rw [← sum_sub_distrib]
    unfold wallSum
    refine sum_congr rfl fun u _ => ?_
    have m1 := dbl_mir (K := K) (W := W) hρ ε (.inl y) (.inl u)
    have m2 := dbl_mir (K := K) (W := W) hρ ε (.inl y) (.inr u)
    simp only [Sum.swap_inl, Sum.swap_inr] at m1 m2
    simp only [ursW_U, twoW_G, oddW, Dom.U4, c4, m1, m2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ε _ => d ε) (c.intervalIntegrable _ _)]
  simp only [twoW_G, G_zero hρ, G_cross hρ]
  ring

end FlatTriviality
