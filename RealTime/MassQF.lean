import RealTime.MassPLaw
/-!
# The full field for `t ≤ 0`, part 6: lattice against torus, for every test function

`Dn` is the near part of the average of the torus whose bonds across the cut are removed.  Its two-point function is below the one of the lattice and the one of the torus (Griffiths), and its second moment of the constant function
agrees with both up to `o(1)`.  Hence the three second moments agree for **every** test function.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- The near part on the torus with the cut. -/
noncomputable def Dn (T : bx_Fam) (l b a t : ℝ) : ℝ := avg (fun _ => l) (fun z => T.mass (2 * b - 8) a t z + 8) (bxS_tC (T.n a)) fun φ => lin (fun x : Tor (T.n a) => bxS_wn a (T.n a / 8) (bxS_c x)) φ ^ 2

section
variable {l b a : ℝ} {n : ℕ} [NeZero n] {V : Finset Z4} {bT0 bT : Tor n → ℝ} {β γ : Z4 → ℝ} {R : ℕ} {η Λ : ℝ}
set_option maxHeartbeats 1000000 in
/-- **A cube against the cut torus, from above**, with an added mass `γ ≥ 0`. -/
theorem box_upD (H : bxS_Set l b a 0 n V bT0 β) (G : bxS_Err l b a 0 n V bT0 β R η) (γ0 : ∀ x, 0 ≤ γ x) (eT : ∀ z, bT z = bT0 z + γ (bxS_c z)) (η0 : 0 < η) (Λ1 : 1 ≤ Λ) (η1 : 256 * Λ * η ^ 2 ≤ 1)
    (hT : avg (fun _ => l) bT0 (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ Λ) :
    avg (fun _ => l) (fun x : V => 2 * b + γ x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_w a x) φ ^ 2)
      ≤ avg (fun _ => l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) + 200000 * Λ ^ 4 * η := by
  have hl : ∀ _ : V, 0 < l := fun _ => H.l0
  have hl' : ∀ _ : Tor n, 0 < l := fun _ => H.l0
  have ηη : η ≤ 1 := by nlinarith
  have e4 : 4 * η ^ 2 ≤ 1 := by nlinarith [sq_nonneg η]
  have w0 : ∀ x : V, 0 ≤ bxS_wn a R x := fun x => bxS_wn_nn H.a0 R x
  have w0' : ∀ x : Tor n, 0 ≤ bxS_wn a R (bxS_c x) := fun x => bxS_wn_nn H.a0 R _
  have n0 := (bxS_near H G Λ1 η1 (Or.inr hT)).1
  rw [KL0] at n0
  -- bounds at `t = 0`
  have full : ∀ γ' : Z4 → ℝ, (∀ x, 0 ≤ γ' x) → (∀ x, γ' x ≤ β x) → 1 + avg (fun _ => l) (fun x : V => 2 * b + γ' x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) ≤ 68 * Λ := fun γ' h0 h1 => by
    have f := bxS_full H G e4 h0 h1
    rw [KL0] at f
    have m := sq_anti (b := fun _ : V => 2 * b) (b' := fun x : V => 2 * b + γ' x) hl bxS_nK_nn (fun x => by linarith [h0 x]) w0
    linarith
  have sq1 : ∀ {x : ℝ}, 0 ≤ x → 1 + x ≤ 68 * Λ → (1 + x) ^ 2 ≤ (68 * Λ) ^ 2 := fun h0 h => pow_le_pow_left₀ (by linarith) h 2
  set I := avg (fun _ => l) (fun x : V => 2 * b + γ x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) with hI
  set M := avg (fun _ => l) (fun x : V => 2 * b + γ x + β x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) with hM
  set D := avg (fun _ => l) (fun x : V => 2 * b + γ x + β x) (bxS_KD n V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) with hD
  set T := avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) with hTT
  have I0 : 0 ≤ I := avg_nonneg' hl _ fun _ => sq_nonneg _
  have M0 : 0 ≤ M := avg_nonneg' hl _ fun _ => sq_nonneg _
  have D0 : 0 ≤ D := avg_nonneg' hl _ fun _ => sq_nonneg _
  have T0 : 0 ≤ T := avg_nonneg' hl' _ fun _ => sq_nonneg _
  have I1 : I ≤ 16 * Λ := (sq_anti (b := fun _ : V => 2 * b) hl bxS_nK_nn (fun x => by linarith [γ0 x]) w0).trans n0
  have T1 : T ≤ Λ := (sq_anti (b := bT0) hl' bx_tK_nn (fun z => by rw [eT]; linarith [γ0 (bxS_c z)]) w0').trans hT
  have dβ : EntryNonneg (Matrix.diagonal fun x : V => β x) := fun x y => by rw [Matrix.diagonal_apply]; split_ifs; exacts [H.β0 _, le_rfl]
  -- the added mass `β`
  have g1 : 1 / (1 + M) - η ^ 2 * (68 * Λ) ^ 2 ≤ 1 / (1 + I) := by
    have eI : I = avg (fun _ => l) (fun x : V => 2 * b + γ x + β x) (bxS_nK V + Matrix.diagonal fun x : V => β x) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) := by
      rw [bxS_avg_diag]; exact congrArg (fun m : V → ℝ => avg (fun _ => l) m (bxS_nK V) fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) (funext fun x => by ring)
    rw [eI]
    refine sq_grow hl bxS_nK_nn dβ w0 fun s s0 s1 => ?_
    have h0 : ∀ x : Z4, 0 ≤ (1 - s) * β x := fun x => mul_nonneg (by linarith) (H.β0 x)
    have h1 : ∀ x : Z4, (1 - s) * β x ≤ β x := fun x => by nlinarith [H.β0 x]
    have e1 : bxS_nK V + s • Matrix.diagonal (fun x : V => β x) = bxS_nK V + Matrix.diagonal fun x : V => s * β x := by rw [← Matrix.diagonal_smul]; rfl
    have k := (G.I (fun x => (1 - s) * β x) h0 h1).2
    rw [KL0] at k
    have f := full (fun x => (1 - s) * β x) h0 h1
    have a0 := avg_nonneg' (lam := fun _ : V => l) (b := fun x : V => 2 * b + (1 - s) * β x) hl (bxS_nK V) (p := fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) fun _ => sq_nonneg _
    have e2 : PhiFour.BB (fun _ => l) (fun x : V => 2 * b + γ x + β x) (bxS_nK V + s • Matrix.diagonal fun x : V => β x) (Matrix.diagonal fun x : V => β x) (fun x : V => bxS_wn a R x)
        = PhiFour.BB (fun _ => l) (fun x : V => 2 * b + γ x + β x - s * β x) (bxS_nK V) (Matrix.diagonal fun x : V => β x) (fun x : V => bxS_wn a R x) := by
      unfold PhiFour.BB; rw [e1, bxS_mf_diag]
    rw [e2]
    have an := BB_anti (b := fun x : V => 2 * b + (1 - s) * β x) (b' := fun x : V => 2 * b + γ x + β x - s * β x) hl (bxS_nK_nn (V := V)) dβ (fun x => by linarith [γ0 x]) w0
    refine (an.trans (k.trans (mul_le_mul_of_nonneg_left (sq1 a0 f) (sq_nonneg η)))).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    have := avg_nonneg' (lam := fun _ : V => l) (b := fun x : V => 2 * b + γ x + β x) hl (bxS_nK V + s • Matrix.diagonal fun x : V => β x) (p := fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) fun _ => sq_nonneg _
    linarith
  -- the bonds that are cut
  have g2 : 1 / (1 + D) - η ^ 2 ≤ 1 / (1 + M) := by
    have nB : EntryNonneg (bxS_nK V - bxS_KD n V) := fun x y => by rw [Matrix.sub_apply]; linarith [bxS_KD_le (n := n) x y]
    have e : bxS_nK V = bxS_KD n V + (bxS_nK V - bxS_KD n V) := by abel
    have := sq_grow (b := fun x : V => 2 * b + γ x + β x) hl (bxS_KD_nn (n := n) (V := V)) nB w0 (δ := η ^ 2) fun s s0 s1 => by
      have q := BB_mono (b := fun x : V => 2 * b + γ x + β x) hl (line_nn hl (bxS_KD_nn (n := n) (V := V)) nB s0) (line_le hl nB s1) nB w0
      rw [← e] at q
      have an := BB_anti (b := fun x : V => bxS_bM b a 0 β x) (b' := fun x : V => 2 * b + γ x + β x) hl (bxS_nK_nn (V := V)) nB (fun x => by unfold bxS_bM; have := γ0 x; linarith) w0
      have p := avg_nonneg' (b := fun x : V => 2 * b + γ x + β x) hl (bxS_KD n V + s • (bxS_nK V - bxS_KD n V)) (p := fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) fun _ => sq_nonneg _
      exact (q.trans (an.trans G.M)).trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith)))
    rwa [← e] at this
  have g4 : D = avg (fun _ => l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) := by
    have H' : bxS_Set l b a 0 n V bT fun x => γ x + β x := ⟨H.l0, H.crit, H.a0, H.a1, le_rfl, H.emb, fun x => add_nonneg (γ0 x) (H.β0 x), fun z => by rw [eT, H.eq]; ring⟩
    have e1 : D = avg (fun _ => l) (fun x : V => bxS_bM b a 0 (fun x => γ x + β x) x) (bxS_KD n V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) := by
      exact congrArg (fun m : V → ℝ => avg (fun _ => l) m (bxS_KD n V) fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) (funext fun x => by unfold bxS_bM; ring)
    have e2 : (fun φ : V → ℝ => lin (fun x : V => bxS_wn a R x) φ ^ 2) = fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) (fun x => φ (bxS_e H'.emb x)) ^ 2 :=
      funext fun φ => congrArg (· ^ 2) (bxS_lin_e H'.emb G.Rn (bxS_w a) φ)
    rw [e1, e2, bxS_avD H' fun ψ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) ψ ^ 2]
  have g3 : D ≤ T := by rw [g4]; exact sq_monoK hl' bxS_tC_nn bxS_tC_le w0'
  rw [← g4]
  -- the near part
  have near : I ≤ D + 157250 * Λ ^ 4 * η ^ 2 := by
    have k1 : 1 / (1 + D) - (η ^ 2 * (68 * Λ) ^ 2 + η ^ 2) ≤ 1 / (1 + I) := by linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ (1 + I) * (1 + D) by positivity)
    have a1 : (1 + I) * (1 + D) * (1 / (1 + D) - (η ^ 2 * (68 * Λ) ^ 2 + η ^ 2)) = (1 + I) - (1 + I) * (1 + D) * (η ^ 2 * (68 * Λ) ^ 2 + η ^ 2) := by field_simp
    have a2 : (1 + I) * (1 + D) * (1 / (1 + I)) = 1 + D := by field_simp
    rw [a1, a2] at k2
    have k3 : (1 + I) * (1 + D) ≤ (17 * Λ) * (2 * Λ) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have k4 : η ^ 2 * (68 * Λ) ^ 2 + η ^ 2 ≤ 4625 * Λ ^ 2 * η ^ 2 := by
      have : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ Λ1
      nlinarith [sq_nonneg η]
    have k5 := mul_le_mul k3 k4 (by positivity) (by positivity)
    have e : 17 * Λ * (2 * Λ) * (4625 * Λ ^ 2 * η ^ 2) = 157250 * Λ ^ 4 * η ^ 2 := by ring
    linarith
  -- the far part
  have far : avg (fun _ => l) (fun x : V => 2 * b + γ x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_wf a R x) φ ^ 2) ≤ η ^ 2 * (68 * Λ) := by
    have k := (G.I (fun _ => 0) (fun _ => le_rfl) H.β0).1
    have f := full (fun _ => 0) (fun _ => le_rfl) H.β0
    rw [KL0] at k
    refine (sq_anti (b := fun _ : V => 2 * b + 0) hl bxS_nK_nn (fun x => by linarith [γ0 x]) fun x => bxS_wf_nn H.a0 R _).trans (k.trans (mul_le_mul_of_nonneg_left f (sq_nonneg η)))
  have sp := sq_split (b := fun x : V => 2 * b + γ x) hl (bxS_nK V) (fun x : V => bxS_wn a R x) (fun x : V => bxS_wf a R x) η
  simp only [bxS_wnf] at sp
  rw [← hI] at sp
  set F := avg (fun _ => l) (fun x : V => 2 * b + γ x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) with hF
  have sp2 : F ≤ (1 + η) * I + (1 + η) * (η * (68 * Λ)) := by
    have : η * F ≤ η * ((1 + η) * I + (1 + η) * (η * (68 * Λ))) := by nlinarith [mul_le_mul_of_nonneg_left far (show 0 ≤ 1 + η by linarith)]
    exact le_of_mul_le_mul_left this η0
  have ΛΛ : Λ ≤ Λ ^ 4 := le_self_pow₀ Λ1 (by norm_num)
  have u1 : η * I ≤ 16 * (Λ ^ 4 * η) := by nlinarith [mul_le_mul_of_nonneg_left I1 η0.le, mul_le_mul_of_nonneg_left ΛΛ η0.le]
  have u2 : (1 + η) * (η * (68 * Λ)) ≤ 136 * (Λ ^ 4 * η) := by
    have : (1 + η) * (η * (68 * Λ)) ≤ 2 * (η * (68 * Λ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ΛΛ η0.le]
  have u3 : Λ ^ 4 * η ^ 2 ≤ Λ ^ 4 * η := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have u4 : 0 ≤ Λ ^ 4 * η := by positivity
  nlinarith
end

/-- **The lattice from above by the cut torus**, all `t ≤ 0`. -/
theorem lat_upD {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) {Λ : ℝ} (Λ1 : 1 ≤ Λ) :
    ∀ᶠ a in 𝓝[>] 0, (T.sys l (2 * b - 8) a 0).S ≤ Λ → ∀ t σ, t ≤ 0 → bx_IsSt l b a t σ → (bx_latSys a σ).S ≤ Dn T l b a t + 200000 * Λ ^ 4 * (bx_LL a)⁻¹ := by
  classical
  filter_upwards [box_err0 hl hl4 hb G 1 hq, bxS_LL.eventually_ge_atTop (256 * Λ)] with a ⟨H, E⟩ big hΛ t σ t0 hσ
  rw [pow_one] at E
  have a0 := H.a0
  have x0 : 0 < bx_LL a := by linarith [H.x1]
  have η0 : 0 < (bx_LL a)⁻¹ := by positivity
  have hl4' : 0 < l / 4 := by positivity
  have η1 : 256 * Λ * (bx_LL a)⁻¹ ^ 2 ≤ 1 := by
    have h1 : 256 * Λ * (bx_LL a)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one x0]; exact big
    have h2 : (bx_LL a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc _ = 256 * Λ * (bx_LL a)⁻¹ * (bx_LL a)⁻¹ := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 η0.le zero_le_one
      _ = 1 := one_mul 1
  rw [tor_S] at hΛ
  have hn := (bxS_sq_mono (lam := fun _ : Tor (T.n a) => l) (b := fun z => T.mass (2 * b - 8) a 0 z + 8) (fun _ => hl) bx_tK_nn (h := fun x => bxS_wn a (T.n a / 8) (bxS_c x)) (fun x => bxS_wn_nn a0 _ _) fun x => bxS_wn_le a0 _ _).trans hΛ
  have γ0 : ∀ y : Z4, 0 ≤ -(t * a ^ 2 * cf a y ^ 2) := fun y => by
    have : 0 ≤ (-t) * a ^ 2 * cf a y ^ 2 := by have : 0 ≤ -t := by linarith
                                               positivity
    linarith
  have eT : ∀ z, T.mass (2 * b - 8) a t z + 8 = T.mass (2 * b - 8) a 0 z + 8 + -(t * a ^ 2 * cf a (bxS_c z) ^ 2) := fun z => by
    simp only [bx_Fam.mass, hu, bxS_conf]; ring
  obtain ⟨m, hm, L⟩ := Small.c2_neg hl4' t0 hσ
  refine le_of_tendsto' (c2s_neg hl a0 H.a1 t0 hσ) fun M => ?_
  have lim : Tendsto (fun k => ∑ x ∈ zb M, ∑ y ∈ zb M, bxS_w a x * bxS_w a y * Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb (m k)) x y) atTop (𝓝 (c2s a σ M)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (L x y).2.const_mul _
  refine le_of_tendsto lim ?_
  filter_upwards [hm.eventually_ge_atTop (T.n a), hm.eventually_ge_atTop M] with k h1 h2
  rw [← near_gV hl h2]
  unfold Dn
  have key := box_upD (bxS_set H hl hb h1) (E _ h1) γ0 eT η0 Λ1 η1 hn
  refine (bxS_sq_mono (fun _ => hl) bxS_nK_nn (fun x => bxS_wn_nn a0 _ _) fun x => bxS_wn_le a0 _ _).trans (le_trans (le_of_eq ?_) key)
  congr 1

/-- Termwise domination. -/
lemma dom_le {ι : Type} (s : Finset ι) {A B : ι → ι → ℝ} {u : ι → ℝ} {H : ℝ} (h0 : ∀ x y, 0 ≤ A x y) (h : ∀ x y, A x y ≤ B x y) (hu : ∀ x, |u x| ≤ H) :
    |∑ x ∈ s, ∑ y ∈ s, u x * u y * B x y - ∑ x ∈ s, ∑ y ∈ s, u x * u y * A x y| ≤ H ^ 2 * (∑ x ∈ s, ∑ y ∈ s, B x y - ∑ x ∈ s, ∑ y ∈ s, A x y) := by
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hu x)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (h x y))]
  have := mul_le_mul (hu x) (hu y) (abs_nonneg _) H0
  exact mul_le_mul_of_nonneg_right (this.trans (le_of_eq (by ring))) (sub_nonneg.2 (h x y))

/-- A quadratic form as a double sum. -/
lemma sq_S2 {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (h : ι → ℝ) : avg lam b K (fun φ => lin h φ ^ 2) = ∑ x, ∑ y, h x * h y * S2 lam b K x y := by
  rw [bxS_sq hl]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold mf
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The cut torus is below the lattice**, pointwise. -/
lemma cut_le {l b a t : ℝ} {n : ℕ} [NeZero n] {bT : Tor n → ℝ} {β : Z4 → ℝ} (hl : 0 < l) (t0 : t ≤ 0) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : bx_IsSt l b a t σ) (β0 : ∀ x, 0 ≤ β x)
    (H : ∀ N, n ≤ N → bxS_Set l b a 0 n (zb N) bT (fun x => -(t * a ^ 2 * cf a x ^ 2) + β x)) (z z' : Tor n) :
    0 ≤ S2 (fun _ => l) bT (bxS_tC n) z z' ∧ S2 (fun _ => l) bT (bxS_tC n) z z' ≤ Small.c2 σ (bxS_c z) (bxS_c z') := by
  have hl4 : 0 < l / 4 := by positivity
  refine ⟨S2_nonneg (fun _ => hl) bxS_tC_nn z z', ?_⟩
  obtain ⟨m, hm, L⟩ := Small.c2_neg hl4 t0 hσ
  refine ge_of_tendsto (L _ _).2 ?_
  filter_upwards [hm.eventually_ge_atTop n] with k hk
  have S := H _ hk
  have e1 := bxS_gV (b := b) (a := a) (t := t) hl (bxS_e S.emb z) (bxS_e S.emb z')
  change _ ≤ Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb (m k)) ((bxS_e S.emb z : zb (m k)) : Z4) ((bxS_e S.emb z' : zb (m k)) : Z4)
  have e2 : S2 (fun _ => l) bT (bxS_tC n) z z' = S2 (fun _ => l) (fun x : zb (m k) => bxS_bM b a 0 (fun x => -(t * a ^ 2 * cf a x ^ 2) + β x) x) (bxS_KD n (zb (m k))) (bxS_e S.emb z) (bxS_e S.emb z') :=
    (bxS_avD S fun ψ => ψ z * ψ z').symm
  rw [e1, e2, bxS_KL, bxS_S2_diag]
  refine (S2_mono (fun _ => hl) bxS_KD_nn bxS_KD_le _ _).trans (bxS_S2_anti (fun _ => hl) bxS_nK_nn (fun x => ?_) _ _)
  unfold bxS_bM; linarith [β0 x]

/-- Near sums over `ℤ⁴` and over the torus. -/
lemma near_sum {n N R : ℕ} [NeZero n] (hN : n ≤ N) (Rn : 2 * R < n) (f : Z4 → ℝ) (hf : ∀ x, R < nrm x → f x = 0) : ∑ x ∈ zb N, f x = ∑ z : Tor n, f (bxS_c z) := by
  classical
  have e : ∑ z : Tor n, f (bxS_c z) = ∑ x ∈ Finset.univ.map ⟨bxS_c (n := n), bxS_c_inj⟩, f x := by rw [Finset.sum_map]; rfl
  rw [e]
  refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_).symm
  · obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
    exact mem_zb.2 (by have := bxS_c_le z; change nrm (bxS_c z) ≤ N; omega)
  · refine hf x ?_
    by_contra k
    exact hx (Finset.mem_map.2 ⟨pr n x, Finset.mem_univ _, bxS_c_pr (by omega)⟩)

/-- The second moment of a test function on the torus. -/
lemma tor_h {T : bx_Fam} (l ν a t : ℝ) (h : C(S4, ℝ)) : ∫ φ, (T.sys l ν a t).fld h φ ^ 2 ∂(T.sys l ν a t).P
    = avg (fun _ => l) (fun z => T.mass ν a t z + 8) (bx_tK (T.n a)) fun φ => lin (fun y => bxS_w a (bxS_c y) * h (stereo fun i => a * bxS_c y i)) φ ^ 2 := by
  change ∫ φ, bx_tfld a h φ ^ 2 ∂bx_torP l (T.mass ν a t) = _
  rw [bxS_tor]
  have e : ∀ φ : Tor (T.n a) → ℝ, bx_tfld a h φ = lin (fun y => bxS_w a (bxS_c y) * h (stereo fun i => a * bxS_c y i)) φ := fun φ => by rw [sh1_lin]; rfl
  exact congrArg (avg (fun _ => l) _ (bx_tK (T.n a))) (funext fun φ => by rw [e])

/-- **The lattice and the torus are close for every test function**, uniformly in all `t ≤ 0`. -/
theorem lat_near_h {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) {Λ : ℝ}
    (hΛ : ∀ᶠ a in 𝓝[>] 0, (T.sys l (2 * b - 8) a 0).S ≤ Λ) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t σ, t ≤ 0 → bx_IsSt l b a t σ → ∀ h : C(S4, ℝ),
      |∫ φ, (bx_latSys a σ).fld h φ ^ 2 ∂(σ : Measure (Site → ℝ)) - ∫ φ, (T.sys l (2 * b - 8) a t).fld h φ ^ 2 ∂(T.sys l (2 * b - 8) a t).P| ≤ ε * ‖h‖ ^ 2 := by
  classical
  set Λ' := max Λ 1 with hΛ'
  have Λ1 : 1 ≤ Λ' := le_max_right _ _
  have small : Tendsto (fun a => 200000 * Λ' ^ 4 * (bx_LL a)⁻¹) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp bxS_LL).const_mul (200000 * Λ' ^ 4)
  filter_upwards [lat_upD hl hl4 hb G hu hq Λ1, lat_near hl hl4 hb G hu hq hΛ (show 0 < ε / 3 by positivity), hΛ, small.eventually (ge_mem_nhds (show 0 < ε / 3 by positivity)), box_err0 hl hl4 hb G 1 hq]
    with a up near h0 hs ⟨H, E⟩ t σ t0 hσ h
  have a0 := H.a0
  have up := up (h0.trans (le_max_left Λ 1)) t σ t0 hσ
  have near := abs_le.1 (near t σ t0 hσ)
  have E0 := E (T.n a) le_rfl
  have hl' : ∀ _ : Tor (T.n a), 0 < l := fun _ => hl
  set n := T.n a with hn
  set R := n / 8 with hR
  have Rn : 2 * R < n := E0.Rn
  set bT : Tor n → ℝ := fun z => T.mass (2 * b - 8) a t z + 8 with hbT
  set β' : Z4 → ℝ := fun y => if ∃ z : Tor n, bxS_c z = y then a ^ 2 * T.w a (pr n y) else 0 with hβ
  have wn : ∀ y, 0 ≤ β' y := fun y => by
    simp only [hβ]
    split_ifs
    · exact mul_nonneg (sq_nonneg a) (H.w0 _)
    · exact le_rfl
  have nn : ∀ y, 0 ≤ -(t * a ^ 2 * cf a y ^ 2) := fun y => by
    have : 0 ≤ (-t) * a ^ 2 * cf a y ^ 2 := by have : 0 ≤ -t := by linarith
                                               positivity
    linarith
  have HS : ∀ N, n ≤ N → bxS_Set l b a 0 n (zb N) bT (fun x => -(t * a ^ 2 * cf a x ^ 2) + β' x) := fun N hN =>
    ⟨hl, hb, a0, H.a1, le_rfl, fun z => mem_zb.2 (by have := bxS_c_le z; omega), fun y => add_nonneg (nn y) (wn y), fun z => by
      have e : β' (bxS_c z) = a ^ 2 * T.w a z := by simp only [hβ]; rw [ite_eq_left ⟨z, rfl⟩, bxS_pr_c]
      simp only [e, hbT, bx_Fam.mass, hu, bxS_conf]; ring⟩
  have cut := cut_le hl t0 hσ wn HS
  have H0 := norm_nonneg h
  set u : Z4 → ℝ := fun x => h (stereo fun i => a * x i) with hud
  have hu1 : ∀ x, |u x| ≤ ‖h‖ := fun x => h.norm_coe_le_norm _
  have w0 : ∀ x, 0 ≤ bxS_wn a R x := bxS_wn_nn a0 R
  have wl : ∀ x, bxS_wn a R x ≤ bxS_w a x := bxS_wn_le a0 R
  have wz : ∀ x, R < nrm x → bxS_wn a R x = 0 := fun x hx => by unfold bxS_wn; exact ite_eq_left hx
  have cp : ∀ x, ¬ R < nrm x → bxS_c (pr n x) = x := fun x hx => bxS_c_pr (by omega)
  -- the near part with the test function
  set Dh := ∑ z : Tor n, ∑ z' : Tor n, u (bxS_c z) * u (bxS_c z') * (bxS_wn a R (bxS_c z) * bxS_wn a R (bxS_c z') * S2 (fun _ => l) bT (bxS_tC n) z z') with hDh
  have eD : Dn T l b a t = ∑ z : Tor n, ∑ z' : Tor n, bxS_wn a R (bxS_c z) * bxS_wn a R (bxS_c z') * S2 (fun _ => l) bT (bxS_tC n) z z' := by unfold Dn; exact sq_S2 hl' _ _
  -- the lattice
  have lat : |∫ φ, (bx_latSys a σ).fld h φ ^ 2 ∂(σ : Measure (Site → ℝ)) - Dh| ≤ ‖h‖ ^ 2 * ((bx_latSys a σ).S - Dn T l b a t) := by
    refine le_of_tendsto_of_tendsto ((sec_neg hl a0 H.a1 t0 hσ h).sub_const Dh).abs (((c2s_neg hl a0 H.a1 t0 hσ).sub_const _).const_mul _) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    have d := dom_le (zb N) (A := fun x y => bxS_wn a R x * bxS_wn a R y * S2 (fun _ => l) bT (bxS_tC n) (pr n x) (pr n y)) (B := fun x y => bxS_w a x * bxS_w a y * Small.c2 σ x y) (u := u) (H := ‖h‖)
      (fun x y => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (cut _ _).1) (fun x y => by
        by_cases hx : R < nrm x
        · have c0 : 0 ≤ Small.c2 σ x y := (c2_up hl t0 hσ (ex_st hl hb a 0).choose_spec x y).1
          rw [wz x hx, zero_mul, zero_mul]; exact mul_nonneg (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y)) c0
        by_cases hy : R < nrm y
        · have c0 : 0 ≤ Small.c2 σ x y := (c2_up hl t0 hσ (ex_st hl hb a 0).choose_spec x y).1
          rw [wz y hy, mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y)) c0
        have c := cut (pr n x) (pr n y)
        rw [cp x hx, cp y hy] at c
        exact mul_le_mul (mul_le_mul (wl x) (wl y) (w0 y) (bxS_w_nn a0 x)) c.2 c.1 (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y))) hu1
    have s1 : ∑ x ∈ zb N, ∑ y ∈ zb N, bxS_wn a R x * bxS_wn a R y * S2 (fun _ => l) bT (bxS_tC n) (pr n x) (pr n y) = Dn T l b a t := by
      rw [near_sum hN Rn _ fun x hx => Finset.sum_eq_zero fun y _ => by rw [wz x hx]; ring, eD]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [near_sum hN Rn _ fun y hy => by rw [wz y hy]; ring]
      exact Finset.sum_congr rfl fun z' _ => by rw [bxS_pr_c, bxS_pr_c]
    have s2 : ∑ x ∈ zb N, ∑ y ∈ zb N, u x * u y * (bxS_wn a R x * bxS_wn a R y * S2 (fun _ => l) bT (bxS_tC n) (pr n x) (pr n y)) = Dh := by
      rw [near_sum hN Rn _ fun x hx => Finset.sum_eq_zero fun y _ => by rw [wz x hx]; ring, hDh]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [near_sum hN Rn _ fun y hy => by rw [wz y hy]; ring]
      exact Finset.sum_congr rfl fun z' _ => by rw [bxS_pr_c, bxS_pr_c]
    rw [s1, s2] at d
    refine le_trans (le_of_eq ?_) d
    congr 2
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [hud]; ring
  -- the torus
  have tor : |∫ φ, (T.sys l (2 * b - 8) a t).fld h φ ^ 2 ∂(T.sys l (2 * b - 8) a t).P - Dh| ≤ ‖h‖ ^ 2 * ((T.sys l (2 * b - 8) a t).S - Dn T l b a t) := by
    have d := dom_le (Finset.univ : Finset (Tor n)) (A := fun x y => bxS_wn a R (bxS_c x) * bxS_wn a R (bxS_c y) * S2 (fun _ => l) bT (bxS_tC n) x y) (B := fun x y => bxS_w a (bxS_c x) * bxS_w a (bxS_c y) * S2 (fun _ => l) bT (bx_tK n) x y)
      (u := fun z => u (bxS_c z)) (H := ‖h‖) (fun x y => mul_nonneg (mul_nonneg (w0 _) (w0 _)) (cut _ _).1)
      (fun x y => mul_le_mul (mul_le_mul (wl _) (wl _) (w0 _) (bxS_w_nn a0 _)) (S2_mono hl' bxS_tC_nn bxS_tC_le _ _) (cut _ _).1 (mul_nonneg (bxS_w_nn a0 _) (bxS_w_nn a0 _))) fun z => hu1 _
    rw [tor_h, tor_S, sq_S2 hl', sq_S2 hl', eD]
    refine le_trans (le_of_eq ?_) d
    congr 2
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [hud, hbT]; ring
  have k : ‖h‖ ^ 2 * ((bx_latSys a σ).S - Dn T l b a t) + ‖h‖ ^ 2 * ((T.sys l (2 * b - 8) a t).S - Dn T l b a t) ≤ ε * ‖h‖ ^ 2 := by
    rw [← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [near.1]) (sq_nonneg _)
  rw [abs_le] at lat tor ⊢
  constructor <;> linarith [lat.1, lat.2, tor.1, tor.2]
end RealTime.Mass
