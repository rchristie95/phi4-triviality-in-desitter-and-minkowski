import FixedCoupling.RgCrL5
import FixedCoupling.RgCrT9
/-!
# Package C14, part 6: the context of constants, the climb, independence of the torus
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The parameters of one torus. -/
structure crL_Tor (L N : ℕ) (σ m2 : ℝ) : Prop where
  s0 : (L : ℝ)⁻¹ < σ
  s1 : σ ≤ 1
  m0 : 0 ≤ m2
  m1 : m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹

/-- The body of `ct_Pt`. -/
def crL_Pt (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR gs : ℝ) : Prop := ∀ N j : ℕ,
  let ok := fun (σ m2 T g : ℝ) (v : ℝ × ℝ × ℝ) (K : st_Act L N j) =>
    mom_Scale q.P L N j j σ 0 m2 T 1 ∧ 0 < g ∧ g ≤ gs ∧ crit_Ad q g Cp (8 * CR) (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) v K
  ∀ (σ m2 T g : ℕ → ℝ) (v : ℕ → ℝ × ℝ × ℝ) (K : ℕ → st_Act L N j) (σ₀ m₀ T₀ g₀ : ℝ) (v₀ : ℝ × ℝ × ℝ) (K₀ : st_Act L N j),
    (∀ n, ok (σ n) (m2 n) (T n) (g n) (v n) (K n)) → ok σ₀ m₀ T₀ g₀ v₀ K₀ →
    Tendsto σ atTop (𝓝 σ₀) → Tendsto m2 atTop (𝓝 m₀) → Tendsto T atTop (𝓝 T₀) → Tendsto v atTop (𝓝 v₀) →
    (∀ X, Conn (st_G L N j) X → ∀ φ, Tendsto (fun n => K n X φ) atTop (𝓝 (K₀ X φ))) →
  Tendsto (fun n => ct_crd (ct_V (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_V (v n)) (K n))) atTop
    (𝓝 (ct_crd (ct_V (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) (crit_V v₀) K₀))) ∧
  ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ,
    Tendsto (fun n => ct_K (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_V (v n)) (K n) X φ) atTop
      (𝓝 (ct_K (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) (crit_V v₀) K₀ X φ))

/-- Everything that is used about one step, for one choice of the constants. -/
structure crL_Ctx (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR A C1 C2 M gs c B : ℝ) : Prop where
  hP : 3 ≤ q.P
  hNc : 2 * q.P + 15 ≤ 2 * Nc
  hL : 81 ≤ L
  hLP : 80 + 2 * q.P < L
  l1 : 1 ≤ q.l₀
  rho : 0 < q.ρ
  Cp1 : 1 ≤ Cp
  CR0 : 0 < CR
  A0 : 0 ≤ A
  C10 : 0 ≤ C1
  C20 : 0 ≤ C2
  M0 : 0 < M
  g0 : 0 < gs
  g1 : gs ≤ 1
  c0 : 0 < c
  B0 : 0 < B
  own : crE_Own Nc L q Cp CR M gs
  kp : ∀ (N j : ℕ) (σ m2 : ℝ), mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 → ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ g →
    ∀ (v : ℝ × ℝ × ℝ) (K : st_Act L N j), crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v K →
    st_Adm (crL_kp Nc L N σ m2 j v K) ∧ (∀ X φ, (crL_kp Nc L N σ m2 j v K X φ).im = 0) ∧
      ∀ T, st_pres L N (j + 1) T → st_SymK T (crL_kp Nc L N σ m2 j v K) (crL_kp Nc L N σ m2 j v K)
  pt : crL_Pt Nc L q Cp CR gs
  β : ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → crL_Tor L N σ m2 → c ≤ (crit_coef Nc L N j σ m2).β ∧ (crit_coef Nc L N j σ m2).β ≤ B
  adm : ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → crL_Tor L N σ m2 → flow_Adm A 1 (crit_coef Nc L N j σ m2)
  H1 : ∀ c, flow_Adm A 1 c → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖flow_pt c x - flow_pt c y‖ ≤ C1 * ‖x - y‖
  H2 : ∀ c, flow_Adm A 1 c → ∀ r : ℝ, r ≤ 1 → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖flow_R c x‖ ≤ C2 * r ^ 3 ∧ ‖flow_R c x - flow_R c y‖ ≤ C2 * r ^ 2 * ‖x - y‖

/-- The domain of `V` at scale `j`. -/
def crL_Dm (L j : ℕ) (Cp g : ℝ) (v : ℝ × ℝ × ℝ) : Prop :=
  g / 4 ≤ v.1 ∧ v.1 ≤ 4 * g ∧ |v.2.1| ≤ Cp * g ∧ |v.2.2| ≤ Cp * g / (L : ℝ) ^ (2 * j)

/-- `K_j` is determined by the potentials. -/
noncomputable def crL_K (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (V : ℕ → ℝ × ℝ × ℝ) : ∀ j, st_Act L N j
  | 0 => 0
  | j + 1 => crL_kp Nc L N σ m2 j (V j) (crL_K Nc L N σ m2 V j)

section
variable {Nc L N N' : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B σ m2 : ℝ}

theorem crL_Tor.mono (t : crL_Tor L N σ m2) (h : N' ≤ N) : crL_Tor L N' σ m2 := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  refine ⟨t.s0, t.s1, t.m0, t.m1.trans ?_⟩
  have : (0 : ℝ) < (L : ℝ) ^ (2 * N') := by positivity
  gcongr

theorem crL_Ctx.sc (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (t : crL_Tor L N σ m2) {j : ℕ} (hj : j + 1 < N) :
    mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 :=
  (crit_ok (Nc := Nc) (J := j) (Cp := Cp) (by omega) X.hL X.hLP t.s0 t.s1 t.m0 t.m1).sc j le_rfl

theorem crL_Ad (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) {j : ℕ} {g : ℝ} (hg : 0 < g) {v : ℝ × ℝ × ℝ} (hv : crL_Dm L j Cp g v) {K : st_Act L N j}
    (hK : crE_Kd q g CR K) (w Γ : st_Cov L N) : crit_Ad q g Cp (4 * CR) w Γ v K :=
  crE_Ad hg.le (by linarith [X.Cp1]) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hK.adm hK.sym hK.small hK.real w Γ

/-- **The climb**: the bounds on `K` follow from those on the potentials. -/
theorem crL_climb (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (t : crL_Tor L N σ m2) {G : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {J : ℕ} (hJ : J < N)
    (hG : ∀ j ≤ J, 0 < G j ∧ G j ≤ gs) (hr : ∀ j < J, G j / 2 ≤ G (j + 1) ∧ G (j + 1) ≤ G j) (hV : ∀ j < J, crL_Dm L j Cp (G j) (V j)) :
    ∀ j ≤ J, crE_Kd q (G j) CR (crL_K Nc L N σ m2 V j) := by
  intro j
  induction j with
  | zero => intro _; exact crE_Kd_zero q _ CR
  | succ j ih =>
    intro hj
    have k := ih (by omega)
    obtain ⟨p, p'⟩ := hG j (by omega)
    obtain ⟨pp, -⟩ := hG (j + 1) hj
    obtain ⟨r1, r2⟩ := hr j (by omega)
    have sc := X.sc t (show j + 1 < N by omega)
    have ad := crL_Ad X p (hV j (by omega)) k (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)
    have ad0 := crL_Ad X p (hV j (by omega)) (crE_Kd_zero (N := N) q (G j) CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)
    obtain ⟨o1, o2, o3⟩ := X.kp N j σ m2 sc _ _ p p' r1 r2 _ _ ad
    have oz := (X.kp N j σ m2 sc _ _ p p' r1 r2 _ _ ad0).1
    refine ⟨o1, o3, ?_, o2⟩
    have b0 := (X.own N j σ m2 sc _ _ p p' r1 r2).1 _ ad0
    have b1 := (crL_dl X.l1 X.own X.M0.le sc p p' r1 r2 ad ad0).2
    rw [sub_self, norm_zero, mul_zero, mul_zero, ENNReal.ofReal_zero, add_zero, sub_zero] at b1
    have e : crL_K Nc L N σ m2 V (j + 1) = (crL_kp Nc L N σ m2 j (V j) (crL_K Nc L N σ m2 V j) - crL_kp Nc L N σ m2 j (V j) 0) + crL_kp Nc L N σ m2 j (V j) 0 :=
      (sub_add_cancel _ _).symm
    rw [e]
    refine (stH_nK_add X.rho (stH_adm_sub o1 oz) oz).trans ((add_le_add (b1.trans (mul_le_mul_right k.small _)) b0).trans ?_)
    have CR0 := X.CR0.le
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : G j ^ 3 ≤ (2 * G (j + 1)) ^ 3 := pow_le_pow_left₀ p.le (by linarith) 3
    have q3 : 0 ≤ CR * G (j + 1) ^ 3 := by positivity
    calc 1 / 16 * (4 * CR * G j ^ 3) + CR * G (j + 1) ^ 3 ≤ 1 / 16 * (4 * CR * (2 * G (j + 1)) ^ 3) + CR * G (j + 1) ^ 3 := by gcongr
      _ = 3 * (CR * G (j + 1) ^ 3) := by ring
      _ ≤ _ := by linarith

/-- The range that is left on the smaller torus is large enough. -/
theorem crL_rg (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (L : ℤ) ^ n - 40 ∧ (L : ℤ) * ((L : ℤ) ^ n - 40 + 10) ≤ (L : ℤ) ^ (n + 1) - 40 := by
  have hL : (81 : ℤ) ≤ L := by exact_mod_cast X.hL
  have : (L : ℤ) ≤ (L : ℤ) ^ n := le_self_pow₀ (by linarith) (by omega)
  refine ⟨by linarith, ?_⟩
  rw [pow_succ]; nlinarith

/-- **The flow on two tori.** -/
theorem crL_res (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (t : crL_Tor L N σ m2) (h : N' ≤ N) {V : ℕ → ℝ × ℝ × ℝ} {J : ℕ} (hJ : J < N')
    (a : ∀ j ≤ J, st_Adm (crL_K Nc L N σ m2 V j)) (a' : ∀ j ≤ J, st_Adm (crL_K Nc L N' σ m2 V j)) : ∀ j ≤ J,
    ct_Agr L j N N' ((L : ℤ) ^ (N' - j) - 40) (crL_K Nc L N σ m2 V j) (crL_K Nc L N' σ m2 V j) ∧
    (j + 1 < N' → crL_vp Nc L N σ m2 j (V j) (crL_K Nc L N σ m2 V j) = crL_vp Nc L N' σ m2 j (V j) (crL_K Nc L N' σ m2 V j)) := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := X.hL; omega)
  have key : ∀ j ≤ J, j + 1 < N' → ct_Agr L j N N' ((L : ℤ) ^ (N' - j) - 40) (crL_K Nc L N σ m2 V j) (crL_K Nc L N' σ m2 V j) →
      crL_vp Nc L N σ m2 j (V j) (crL_K Nc L N σ m2 V j) = crL_vp Nc L N' σ m2 j (V j) (crL_K Nc L N' σ m2 V j) ∧
      ct_Agr L (j + 1) N N' ((L : ℤ) ^ (N' - (j + 1)) - 40) (crL_K Nc L N σ m2 V (j + 1)) (crL_K Nc L N' σ m2 V (j + 1)) := fun j hj hj' ag => by
    obtain ⟨r0, r1⟩ := crL_rg X (show 1 ≤ N' - (j + 1) by omega)
    rw [show N' - (j + 1) + 1 = N' - j by omega] at r1
    exact crT_Trans q.P Nc L N N' j σ 0 m2 _ X.hP X.hNc (X.sc t (by omega)) (X.sc (t.mono h) hj') (V j) _ _ (a j hj) (a' j hj) _ _ r0 r1
      (by rw [sub_add_cancel]; exact pow_le_pow_right₀ hL (by omega)) (by rw [sub_add_cancel]) ag
  have ag : ∀ j ≤ J, ct_Agr L j N N' ((L : ℤ) ^ (N' - j) - 40) (crL_K Nc L N σ m2 V j) (crL_K Nc L N' σ m2 V j) := fun j => by
    induction j with
    | zero => intro _ Y _ _ _ φ φ' _; rfl
    | succ j ih => intro hj; exact (key j (by omega) (by omega) (ih (by omega))).2
  exact fun j hj => ⟨ag j hj, fun hj' => (key j hj hj' (ag j hj)).1⟩

theorem crL_ext {c c' : flow_Coef ℝ} (l : c.lam = c'.lam) (l0 : c.lam ≠ 0) (a : c.a = c'.a) (b : c.b = c'.b) (h : ∀ x, flow_pt c x = flow_pt c' x) :
    c.β = c'.β ∧ c.a' = c'.a' ∧ c.b' = c'.b' := by
  have e1 := congrArg (fun v => v.2.2) (h (0, 0, 1))
  have e2 := congrArg (fun v => v.2.1) (h (0, 0, 1))
  have e3 := congrArg (fun v => v.2.2) (h (1, 0, 0))
  have e4 := congrArg (fun v => v.2.2) (h (-1, 0, 0))
  have e5 := congrArg (fun v => v.1) (h (1, 0, 0))
  simp only [flow_pt, flow_ptg, flow_ptz, flow_ptm, flow_dq, flow_M] at e1 e2 e3 e4 e5
  rw [← l, ← a] at e1 
  rw [← l, ← b] at e2
  rw [← l] at e3 e4 e5
  have l2 : c.lam ^ 2 ≠ 0 := pow_ne_zero 2 l0
  have a' : c.a' = c'.a' := mul_left_cancel₀ l2 (by linear_combination (-1) * e1)
  have b' : c.b' = c'.b' := mul_left_cancel₀ l2 (by linear_combination e2)
  have eη : c.η = c'.η := by rw [← a'] at e3 e4; linear_combination (e3 - e4) / 2
  rw [← a', ← eη] at e5
  exact ⟨by linear_combination (-1) * e5, a', b'⟩

/-- **The coefficients do not depend on the torus.** -/
theorem crL_ceq (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (t : crL_Tor L N σ m2) (h : N' ≤ N) : ∀ j, j + 1 < N' →
    (crit_coef Nc L N j σ m2).β = (crit_coef Nc L N' j σ m2).β ∧ crE_a Nc L N σ m2 (j + 1) = crE_a Nc L N' σ m2 (j + 1) ∧
    crE_b Nc L N σ m2 (j + 1) = crE_b Nc L N' σ m2 (j + 1) := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := X.hL; omega)
  have key : ∀ j, j + 1 < N' → crE_a Nc L N σ m2 j = crE_a Nc L N' σ m2 j → crE_b Nc L N σ m2 j = crE_b Nc L N' σ m2 j → 
      (crit_coef Nc L N j σ m2).β = (crit_coef Nc L N' j σ m2).β ∧ crE_a Nc L N σ m2 (j + 1) = crE_a Nc L N' σ m2 (j + 1) ∧
      crE_b Nc L N σ m2 (j + 1) = crE_b Nc L N' σ m2 (j + 1) := fun j hj ha hb => by
    have s := X.sc t (show j + 1 < N by omega)
    have s' := X.sc (t.mono h) hj
    obtain ⟨r0, r1⟩ := crL_rg X (show 1 ≤ N' - (j + 1) by omega)
    rw [show N' - (j + 1) + 1 = N' - j by omega] at r1
    have e : ∀ x, flow_pt (crit_coef Nc L N j σ m2) x = flow_pt (crit_coef Nc L N' j σ m2) x := fun x => by
      have := (crT_Trans q.P Nc L N N' j σ 0 m2 _ X.hP X.hNc s s' (crE_us L j x) 0 0 stH_adm_zero stH_adm_zero _ _ r0 r1
        (by rw [sub_add_cancel]; exact pow_le_pow_right₀ hL (by omega)) (by rw [sub_add_cancel]) (fun Y _ _ _ φ φ' _ => rfl)).1
      have p := crL_vp0 X.hNc s (crE_us L j x)
      have p' := crL_vp0 X.hNc s' (crE_us L j x)
      rw [crE_sc_us] at p p'
      rw [← p, ← p']
      exact congrArg _ this
    have l0 : (crit_coef Nc L N j σ m2).lam ≠ 0 := by
      show (L : ℝ) ^ 2 ≠ 0
      exact pow_ne_zero 2 (by exact_mod_cast NeZero.ne L)
    have := crL_ext (c := crit_coef Nc L N j σ m2) (c' := crit_coef Nc L N' j σ m2) rfl l0 ha hb e
    exact ⟨this.1, this.2.1, by rw [← (crE_b_eq Nc L N σ m2 j).2, ← (crE_b_eq Nc L N' σ m2 j).2]; exact this.2.2⟩
  intro j
  induction j with
  | zero => intro hj; exact key 0 hj (by rw [(crE_ab0 _ _ _ _ _).1, (crE_ab0 _ _ _ _ _).1]) (by rw [(crE_ab0 _ _ _ _ _).2, (crE_ab0 _ _ _ _ _).2])
  | succ j ih => intro hj; exact key _ hj (ih (by omega)).2.1 (ih (by omega)).2.2
end
end Rg
