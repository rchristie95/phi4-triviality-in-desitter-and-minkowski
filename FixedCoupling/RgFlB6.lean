import FixedCoupling.RgFlB5
import FixedCoupling.RgFlA3
/-!
# Package F2, part 2: the derivative of `V₊`

`st_Concl` says nothing about analyticity of `V₊` and nothing about its derivative at a point on the boundary of the domain, so both are taken from
the formula `V₊ = l(V̂) - b(V̂,V̂)` up to the constant part and `γ N`, `V̂ = V - Q(V,K)`.
* `flB_An_V`: every coefficient of `V₊` is analytic along affine families, everywhere.
* `flB_DV_spec` (level 3): `‖D V₊(V,K)[v,k] - E₊θ v‖ ≤ C (g ‖v‖ + ‖k‖)`, constant parts dropped, for every `(V,K)` of the domain.
-/
open Finset MeasureTheory Metric
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {E : st_Env}

theorem flB_oV_one {L N j : ℕ} [NeZero L] (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) (x) : st_oV w Γ γ V K x one = 0 := by
  simp [st_oV, st_Vp, st_cst, st_gN]

theorem flB_K0_sum {L N j : ℕ} [NeZero L] {ι : Type*} [Fintype ι] (K : st_Act L N j) (dK : ι → st_Act L N j) (z : ι → ℂ) :
    st_K0 (K + ∑ i, z i • dK i) = st_K0 K + ∑ i, z i • st_K0 (dK i) := by
  unfold st_K0; split_ifs <;> simp

/-- **`V₊` is analytic along all affine families.** -/
theorem flB_An_V (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) (γ : ℂ) (V : E.Pot) {K : E.Act} (hK : st_Adm K) (x S) :
    flB_An (fun k : E.Act => st_Adm k) (fun V K => st_oV E.w E.Γ γ V K x S) V K := by
  by_cases hS : S = one
  · subst hS
    intro m n dV dK _
    have : st_line (fun V K => st_oV E.w E.Γ γ V K x one) V K dV dK = fun _ => 0 := by funext z; simp only [st_line, flB_oV_one]
    rw [this]; exact analyticAt_const
  intro m n dV dK hd
  let e := finSumFinEquiv (m := m) (n := n)
  let dV' : Fin (m + n) → E.Pot := fun i => Sum.elim dV (fun _ => 0) (e.symm i)
  let dK' : Fin (m + n) → E.Act := fun i => Sum.elim (fun _ => 0) (fun i => st_K0 (dK i)) (e.symm i)
  have hd' : ∀ i, st_Adm (dK' i) := fun i => by
    simp only [dK']; rcases e.symm i with a | a
    · exact stH_adm_zero
    · exact st_K0_adm (hd a)
  obtain ⟨fa, fb⟩ := stH_fam_an (V := V) (dV := dV') (st_K0_adm hK) hd' Set.univ
  obtain ⟨-, u, -⟩ := stH_8a h1g h2a h2e E hE isOpen_univ (fun z _ X hX =>
    (stH_adm_add (st_K0_adm hK) (stH_nK_sum hE.ρ0 (a := 1) (g := E.g) univ (K := fun i => z i • dK' i) fun i _ => stH_adm_smul _ (hd' i)).1).smooth X hX) fa fb
  let A : (Fin (m + n) → ℂ) → E.Pot := fun z => st_Vh E.w (V + ∑ i, z i • dV' i) (st_K0 K + ∑ i, z i • dK' i)
  have hA : AnalyticAt ℂ A 0 := AnalyticAt.pi fun x => AnalyticAt.pi fun S => u x S 0 trivial
  let l := (flA_l h1g h2a hE).toContinuousLinearMap
  let b := ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E.Pot) (F' := E.Pot)).toLinearMap ∘ₗ flA_b h1g h2a hE).toContinuousLinearMap
  have h1 : AnalyticAt ℂ (fun z => l (A z) - b (A z) (A z)) 0 :=
    ((l.analyticAt _).comp hA).sub ((b.analyticAt_bilinear (A 0, A 0)).comp₂ hA hA)
  have h2 : AnalyticAt ℂ (fun z => (l (A z) - b (A z) (A z)) x S - st_gN (L := E.L) (N := E.N) γ x S) 0 :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : sY_Idx 4 => ℂ) S).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E.Site => sY_Idx 4 → ℂ) x)).analyticAt _
      |>.comp h1).sub analyticAt_const
  let T : (Fin m ⊕ Fin n → ℂ) → (Fin (m + n) → ℂ) := fun z i => z (e.symm i)
  have hT : AnalyticAt ℂ T 0 := AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ⊕ Fin n => ℂ) (e.symm i)).analyticAt 0
  refine (h2.comp_of_eq hT (by funext i; simp [T])).congr (Filter.Eventually.of_forall fun z => ?_)
  have e1 : ∑ i, T z i • dV' i = ∑ i, z (.inl i) • dV i := by
    simp only [T, dV']
    rw [Equiv.sum_comp e.symm fun s => z s • Sum.elim dV (fun _ => 0) s, Fintype.sum_sum_type]; simp
  have e2 : ∑ i, T z i • dK' i = ∑ i, z (.inr i) • st_K0 (dK i) := by
    simp only [T, dK']
    rw [Equiv.sum_comp e.symm fun s => z s • Sum.elim (fun _ => 0) (fun i => st_K0 (dK i)) s, Fintype.sum_sum_type]; simp
  simp only [Function.comp_apply, st_line]
  rw [flA_oV _ _ _ _ _ x hS, flB_K0_sum]
  simp only [A, e1, e2]
  rfl

/-! ### The size of the derivative -/
theorem flB_dQ (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (H : stD_H E C) {V₀ : E.Pot} (v : E.Pot)
    (h0 : st_DB E.j E.g E.B E.Cp V₀) {K : E.Act} (hK : st_Adm K) {M : ℝ} (hM : 0 ≤ M) (hKM : st_nK E.q 1 E.g K ≤ ENNReal.ofReal M) :
    E.nv false (flA_dQ E V₀ v K) ≤ 2 * C * M / (E.e * E.g) * E.nv false v := by
  have hg := hE.g0
  have he := hE.e0
  have l2 := (stD_l0 hE).2.1
  set r := E.e * E.g with hr
  have r0 : 0 < r := by positivity
  have C0 : 0 < C := by linarith
  have key : ∀ d : ℝ, E.nv false v < d → E.nv false (flA_dQ E V₀ v K) ≤ 2 * C * M / r * d := by
    intro d hd
    have d0 : 0 < d := (stD_nV_nonneg _ _ _).trans_lt hd
    have hb : ∀ z ∈ ball (0 : ℂ) (r / d), st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) (V₀ + z • v) := fun z hz => by
      refine ⟨V₀, h0, ?_⟩
      rw [add_sub_cancel_left, stD_nV_smul]
      have hz' : ‖z‖ < r / d := by simpa using hz
      calc _ ≤ r / d * d := mul_le_mul hz'.le hd.le (stD_nV_nonneg _ _ _) (by positivity)
        _ = r := by field_simp
    have hbd : ∀ x S, ∀ z ∈ ball (0 : ℂ) (r / d), ‖(st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w (V₀ + z • v) K x S‖ ≤ C * M := fun x S z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg _ _ l2.le S)]
      exact (stD_coef E.j l2.le _ x S).trans (H.Q _ (hb z hz) K hK M hM hKM).1
    have hdf : ∀ x S, Differentiable ℂ fun z : ℂ => (st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w (V₀ + z • v) K x S := fun x S =>
      (flA_Qan h1g h2a h2e hE V₀ v hK x S).const_mul _
    have hde : ∀ x S, deriv (fun z : ℂ => (st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w (V₀ + z • v) K x S) 0 =
        (st_w E.L E.j (E.H false) S : ℂ) * flA_dQ E V₀ v K x S := fun x S => deriv_const_mul _ (flA_Qan h1g h2a h2e hE V₀ v hK x S 0)
    have hr2 : r / (2 * d) < r / d := by gcongr; linarith
    have hr3 : 0 < r / (2 * d) := by positivity
    have h2 : E.nv false (flA_dQ E V₀ v K) ≤ C * M / (r / (2 * d)) := by
      refine stD_nV_le l2.le (by positivity) fun x S => ?_
      have h3 := flA_cauchy hr3 hr2 (hdf x S).differentiableOn (hbd x S)
      rw [hde, norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg _ _ l2.le S)] at h3
      exact h3
    refine h2.trans (le_of_eq (by field_simp))
  have hc : Filter.Tendsto (fun d : ℝ => 2 * C * M / r * d) (𝓝[>] (E.nv false v)) (𝓝 (2 * C * M / r * E.nv false v)) := by
    have : Continuous fun d : ℝ => 2 * C * M / r * d := by fun_prop
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin fun d hd => key d hd)

/-- The formula of the derivative. -/
theorem flB_DV_eq (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {V₀ v : E.Pot} {K₀ k : E.Act} (hK₀ : st_Adm K₀) (γ : ℂ)
    (hlin : ∀ t : ℂ, st_Q E.w V₀ (t • st_K0 k + st_K0 K₀) = t • st_Q E.w V₀ (st_K0 k) + st_Q E.w V₀ (st_K0 K₀)) (x) {S : sY_Idx 4} (hS : S ≠ one) :
    let A₀ := st_Vh E.w V₀ (st_K0 K₀)
    let d := v - flA_dQ E V₀ v (st_K0 K₀) - st_Q E.w V₀ (st_K0 k)
    flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ v k = (st_EV E.Γ d - (st_PPb E.w E.Γ A₀ d + st_PPb E.w E.Γ d A₀)) x S := by
  intro A₀ d
  let l := flA_l h1g h2a hE
  let b := flA_b h1g h2a hE
  have o : ∀ (V : E.Pot) (K : E.Act), st_oV E.w E.Γ γ V K x S =
      (l (st_Vh E.w V (st_K0 K)) - b (st_Vh E.w V (st_K0 K)) (st_Vh E.w V (st_K0 K))) x S - st_gN γ x S := fun V K => flA_oV _ _ _ _ _ x hS
  set d₁ : E.Pot := v - flA_dQ E V₀ v (st_K0 K₀) with hd₁
  set d₂ : E.Pot := -st_Q E.w V₀ (st_K0 k) with hd₂
  have h1 : st_der (m := 1) (n := 0) (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ (fun _ => v) (fun _ => 0) = (l d₁ - (b A₀ d₁ + b d₁ A₀)) x S := by
    refine flA_der10 ?_
    have e : ∀ x S, HasDerivAt (fun t : ℂ => st_Vh E.w (V₀ + t • v) (st_K0 K₀) x S) (d₁ x S) 0 := fun x S => by
      have a := (flA_Qan h1g h2a h2e hE V₀ v (st_K0_adm hK₀) x S 0).hasDerivAt
      have c : HasDerivAt (fun t : ℂ => (V₀ + t • v) x S) (v x S) 0 := by
        have := ((hasDerivAt_id (0 : ℂ)).mul_const (v x S)).const_add (V₀ x S)
        simpa using this
      exact c.sub a
    have f := flA_hasDeriv l b e x S
    simp only [zero_smul, add_zero] at f
    simp only [o]
    exact f.sub_const _
  have h2 : st_der (m := 0) (n := 1) (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ (fun _ => 0) (fun _ => k) = (l d₂ - (b A₀ d₂ + b d₂ A₀)) x S := by
    refine flA_der01 ?_
    have e0 : ∀ t : ℂ, st_Vh E.w V₀ (st_K0 (K₀ + t • k)) = A₀ + t • d₂ := fun t => by
      rw [flA_K0_line, st_Vh, hlin]; simp only [A₀, d₂, st_Vh]; module
    have e : ∀ x S, HasDerivAt (fun t : ℂ => (A₀ + t • d₂) x S) (d₂ x S) 0 := fun x S => by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const (d₂ x S)).const_add (A₀ x S)
      simpa using this
    have f := flA_hasDeriv l b e x S
    simp only [zero_smul, add_zero] at f
    simp only [o, e0]
    exact f.sub_const _
  have hd : d = d₁ + d₂ := by simp only [d, hd₁, hd₂]; abel
  show _ = (l d - (b A₀ d + b d A₀)) x S
  rw [flB_D, h1, h2, hd]
  simp only [map_add, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply]; ring

/-- The constant. -/
noncomputable def flB_c (l₀ : ℝ≥0) (Cp e r B C : ℝ) : ℝ :=
  (1 + 3 * C) * (16 * C * r * (1 + B) ^ 3 / e) + 2 * C * ((stD_a1 l₀ Cp + 1) * (1 + B)) + (1 + 3 * C) * C

/-- **F2.2 for potentials**, as a specification. -/
def flB_SpecDV : Prop := st_lvl3 fun E C => ∀ (γ : ℂ) (V : E.Pot) (K : E.Act), st_DB E.j E.g E.B E.Cp V → st_Adm K →
    st_nK E.q 1 E.g K ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) → ∀ (v : E.Pot) (k : E.Act) (n : ℝ), st_Adm k → 0 ≤ n →
    st_nK E.q 1 E.g k ≤ ENNReal.ofReal n →
    E.nv false (st_drop fun x S => flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k - st_EV E.Γ v x S) ≤ C * (E.g * E.nv false v + n)

set_option maxHeartbeats 1000000 in
theorem flB_DV_spec (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2g : Spec2g) (h3g : Spec3g) : flB_SpecDV := by
  refine st_lvl3_mono (fun q L Cp c e r B C => 1 + |flB_c q.l₀ Cp e r B C|) (fun q L Cp c e r B C hC => by have := abs_nonneg (flB_c q.l₀ Cp e r B C); linarith) ?_
    (st_lvl23 (st_lvl12 (stD_lvl11 (fun C q L Cp c _ r B => 8 * |C| * |r| * |1 + B| ^ 3 + (stD_a1 q.l₀ Cp + 1) * |1 + B|) (stD_H_lvl h1f h2a h2b h2g h3g))))
  rintro E hE C hC ⟨H, hK⟩ γ V K hV ha kn v k n hk hn0 hkn
  have hg := hE.g0
  have hg1 := hE.g1
  have hr := hE.r0
  have hB := hE.B1
  have he := hE.e0
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + E.B), abs_of_nonneg (by linarith : 0 ≤ C), abs_of_nonneg hr.le] at hK
  obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
  have ha1 := stD_a1_one E.q.l₀ E.Cp
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  have hK' : 8 * C * E.r * (1 + E.B) ^ 3 * E.g ^ (1 / 100 : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by
    have : 0 ≤ (stD_a1 E.q.l₀ E.Cp + 1) * (1 + E.B) := by positivity
    linarith) g0) hK
  have kba := st_K0_adm ha
  have kbn := (st_nK_K0 _ _ _ _).trans kn
  obtain ⟨n2, -⟩ := stD_nV_Vh hE hC H hK' hV kba kbn
  have ak := st_K0_adm hk
  have q1 := H.Q V (stD_DBc_self hE hV) _ ak n hn0 ((st_nK_K0 _ _ _ _).trans hkn)
  have q3 := flB_dQ h1g h2a h2e hE hC H v hV kba (by positivity) kbn
  set d := E.nv false v with hd
  have hd0 : 0 ≤ d := stD_nV_nonneg _ _ _
  have hid := fun x S hS => flB_DV_eq h1g h2a h2e hE (V₀ := V) (v := v) (K₀ := K) (k := k) ha γ (fun t => q1.2.2 t _ kba) x (S := S) hS
  simp only at hid
  set Ab := st_Vh E.w V (st_K0 K) with hAb
  set P := flA_dQ E V v (st_K0 K) + st_Q E.w V (st_K0 k) with hP
  have hdP : v - flA_dQ E V v (st_K0 K) - st_Q E.w V (st_K0 k) = v - P := by rw [hP]; abel
  rw [hdP] at hid
  have lsub : st_EV E.Γ (v - P) = st_EV E.Γ v - st_EV E.Γ P := map_sub (flA_l h1g h2a hE) v P
  have e : st_drop (fun x S => flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k - st_EV E.Γ v x S) =
      st_drop (-(st_EV E.Γ P + (st_PPb E.w E.Γ Ab (v - P) + st_PPb E.w E.Γ (v - P) Ab))) := by
    funext x S
    simp only [st_drop]; split_ifs with hS
    · rfl
    · rw [hid x S hS, lsub]; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
  rw [e]
  set κ := 16 * C * E.r * (1 + E.B) ^ 3 / E.e with hκ
  have κ0 : 0 ≤ κ := by positivity
  have hPn : E.nv false P ≤ κ * (E.g * d) + C * n := by
    refine (stD_nV_add _ _ _ _).trans (add_le_add (q3.trans ?_) q1.1)
    have : 2 * C * (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) / (E.e * E.g) * d = κ * (E.g * d) * E.g := by rw [hκ]; field_simp; ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hg1
  set a := (stD_a1 E.q.l₀ E.Cp + 1) * (1 + E.B) with haa
  have a0 : 0 ≤ a := by positivity
  have hAb1 : a * E.g ≤ 1 := by
    have := stD_gpow (a := a) (x := 1) (y := 0) hg hg1 hK (by
      have : 0 ≤ 8 * C * E.r * (1 + E.B) ^ 3 := by positivity
      linarith) (by norm_num)
    rwa [Real.rpow_one, Real.rpow_zero] at this
  have nn : ∀ A : E.Pot, 0 ≤ E.nv false A := fun A => stD_nV_nonneg _ _ _
  have z2 := nn Ab
  have C0 : 0 ≤ C := by linarith
  have hdd : E.nv false (v - P) ≤ d + (κ * (E.g * d) + C * n) := (stD_nV_sub _ _ _ _).trans (add_le_add le_rfl hPn)
  refine (stD_nV_drop l2.le _).trans ((stD_nV_neg _ _ _).le.trans ((stD_nV_add _ _ _ _).trans ((add_le_add (H.EV P) ((stD_nV_add _ _ _ _).trans
    (add_le_add (H.PP Ab (v - P)) (H.PP (v - P) Ab)))).trans ?_)))
  have z3 := nn (v - P)
  have hP0 : 0 ≤ κ * (E.g * d) + C * n := by positivity
  calc _ = (1 + C) * E.nv false P + 2 * C * (E.nv false Ab * E.nv false (v - P)) := by ring
    _ ≤ (1 + C) * (κ * (E.g * d) + C * n) + 2 * C * (a * E.g * (d + (κ * (E.g * d) + C * n))) := by gcongr
    _ = (1 + C) * (κ * (E.g * d) + C * n) + 2 * C * a * (E.g * d) + 2 * C * ((a * E.g) * (κ * (E.g * d) + C * n)) := by ring
    _ ≤ (1 + C) * (κ * (E.g * d) + C * n) + 2 * C * a * (E.g * d) + 2 * C * (1 * (κ * (E.g * d) + C * n)) := by gcongr
    _ = ((1 + 3 * C) * κ + 2 * C * a) * (E.g * d) + (1 + 3 * C) * C * n := by ring
    _ ≤ flB_c E.q.l₀ E.Cp E.e E.r E.B C * (E.g * d) + flB_c E.q.l₀ E.Cp E.e E.r E.B C * n := by
        rw [flB_c, ← hκ, ← haa]
        have s1 : 0 ≤ (1 + 3 * C) * κ := by positivity
        have s2 : 0 ≤ 2 * C * a := by positivity
        have s3 : 0 ≤ (1 + 3 * C) * C := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (mul_le_mul_of_nonneg_right (by linarith) hn0)
    _ = flB_c E.q.l₀ E.Cp E.e E.r E.B C * (E.g * d + n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (by positivity)
end Rg
