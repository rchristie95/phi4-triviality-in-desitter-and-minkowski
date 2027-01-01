import RealTime.MassNTwo
/-!
# Large masses, part 1: the lattice against the torus for all `t ≤ 0`

`box_up`: one cube of `ℤ⁴` against the torus, from above, with any added site mass `γ ≥ 0`.  `lat_near`: for all `t ≤ 0`, without a lower bound of `t`, the second moments of the average over the sphere on `ℤ⁴` and on the torus
are close.  All errors are bounded by their values at `t = 0` (Griffiths).
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

lemma KL0 (a : ℝ) (V : Finset Z4) : bx_KL a 0 V = bxS_nK V := by rw [bxS_KL]; simp

lemma BB_anti {ι : Type} [Fintype ι] [DecidableEq ι] {lam b b' : ι → ℝ} (hl : ∀ i, 0 < lam i) {K B : Matrix ι ι ℝ} (hK : EntryNonneg K) (hB : EntryNonneg B) (h : ∀ i, b i ≤ b' i) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    PhiFour.BB lam b' K B g ≤ PhiFour.BB lam b K B g :=
  Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left
    (mul_le_mul (mf_anti hl hK h g0 z) (mf_anti hl hK h g0 z') (mf_nn hl hK g0 _) ((mf_nn hl hK g0 _).trans (mf_anti hl hK h g0 z))) (hB z z')

section
variable {l b a : ℝ} {n : ℕ} [NeZero n] {V : Finset Z4} {bT0 bT : Tor n → ℝ} {β γ : Z4 → ℝ} {R : ℕ} {η Λ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **A cube against the torus, from above**, with an added mass `γ ≥ 0`. -/
theorem box_up (H : bxS_Set l b a 0 n V bT0 β) (G : bxS_Err l b a 0 n V bT0 β R η) (γ0 : ∀ x, 0 ≤ γ x) (eT : ∀ z, bT z = bT0 z + γ (bxS_c z)) (η0 : 0 < η) (Λ1 : 1 ≤ Λ) (η1 : 256 * Λ * η ^ 2 ≤ 1)
    (hT : avg (fun _ => l) bT0 (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ Λ) :
    avg (fun _ => l) (fun x : V => 2 * b + γ x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_w a x) φ ^ 2)
      ≤ avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_w a (bxS_c x)) φ ^ 2) + 200000 * Λ ^ 4 * η := by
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
  have g3 : D ≤ T := by
    have H' : bxS_Set l b a 0 n V bT fun x => γ x + β x := ⟨H.l0, H.crit, H.a0, H.a1, le_rfl, H.emb, fun x => add_nonneg (γ0 x) (H.β0 x), fun z => by rw [eT, H.eq]; ring⟩
    have e1 : D = avg (fun _ => l) (fun x : V => bxS_bM b a 0 (fun x => γ x + β x) x) (bxS_KD n V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) := by
      exact congrArg (fun m : V → ℝ => avg (fun _ => l) m (bxS_KD n V) fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) (funext fun x => by unfold bxS_bM; ring)
    have e2 : (fun φ : V → ℝ => lin (fun x : V => bxS_wn a R x) φ ^ 2) = fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) (fun x => φ (bxS_e H'.emb x)) ^ 2 :=
      funext fun φ => congrArg (· ^ 2) (bxS_lin_e H'.emb G.Rn (bxS_w a) φ)
    rw [e1, e2, bxS_avD H' fun ψ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) ψ ^ 2]
    exact sq_monoK hl' bxS_tC_nn bxS_tC_le w0'
  -- the near part
  have near : I ≤ T + 157250 * Λ ^ 4 * η ^ 2 := by
    have k0 : 1 / (1 + T) ≤ 1 / (1 + D) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have k1 : 1 / (1 + T) - (η ^ 2 * (68 * Λ) ^ 2 + η ^ 2) ≤ 1 / (1 + I) := by linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ (1 + I) * (1 + T) by positivity)
    have a1 : (1 + I) * (1 + T) * (1 / (1 + T) - (η ^ 2 * (68 * Λ) ^ 2 + η ^ 2)) = (1 + I) - (1 + I) * (1 + T) * (η ^ 2 * (68 * Λ) ^ 2 + η ^ 2) := by field_simp
    have a2 : (1 + I) * (1 + T) * (1 / (1 + I)) = 1 + T := by field_simp
    rw [a1, a2] at k2
    have k3 : (1 + I) * (1 + T) ≤ (17 * Λ) * (2 * Λ) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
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
  have TT : T ≤ avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_w a (bxS_c x)) φ ^ 2) := bxS_sq_mono hl' bx_tK_nn w0' fun x => bxS_wn_le H.a0 R _
  have ΛΛ : Λ ≤ Λ ^ 4 := le_self_pow₀ Λ1 (by norm_num)
  have u1 : η * I ≤ 16 * (Λ ^ 4 * η) := by nlinarith [mul_le_mul_of_nonneg_left I1 η0.le, mul_le_mul_of_nonneg_left ΛΛ η0.le]
  have u2 : (1 + η) * (η * (68 * Λ)) ≤ 136 * (Λ ^ 4 * η) := by
    have : (1 + η) * (η * (68 * Λ)) ≤ 2 * (η * (68 * Λ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ΛΛ η0.le]
  have u3 : Λ ^ 4 * η ^ 2 ≤ Λ ^ 4 * η := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have u4 : 0 ≤ Λ ^ 4 * η := by positivity
  nlinarith
end

/-- The second moment on the torus in the notation of `PhiFour.lean`. -/
lemma tor_S {T : bx_Fam} (l ν a t : ℝ) : (T.sys l ν a t).S = avg (fun _ => l) (fun z => T.mass ν a t z + 8) (bx_tK (T.n a)) fun φ => lin (fun y => bxS_w a (bxS_c y)) φ ^ 2 := by
  change ∫ φ, bx_tfld a 1 φ ^ 2 ∂bx_torP l (T.mass ν a t) = _
  rw [bxS_tor]
  have e : ∀ φ : Tor (T.n a) → ℝ, bx_tfld a 1 φ = lin (fun y => bxS_w a (bxS_c y)) φ := fun φ => by
    rw [sh1_lin]
    have : (fun y : Tor (T.n a) => bxS_w a (bxS_c y)) = fun y : Tor (T.n a) => bxS_w a (bxS_c y) * (1 : C(S4, ℝ)) (stereo fun i => a * bxS_c y i) := by ext y; simp
    rw [this]; rfl
  exact congrArg (avg (fun _ => l) _ (bx_tK (T.n a))) (funext fun φ => by rw [e])

/-- On the lattice the second moment is the limit of the sums over cubes, `t ≤ 0`. -/
lemma c2s_neg {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) : Tendsto (fun N => c2s a σ N) atTop (𝓝 (bx_latSys a σ).S) := by
  have := sec_neg hl a0 a1 t0 hσ 1
  simp only [one_apply, mul_one] at this
  exact this

/-- **The lattice from above**, all `t ≤ 0`. -/
theorem lat_up {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) {Λ : ℝ} (Λ1 : 1 ≤ Λ) :
    ∀ᶠ a in 𝓝[>] 0, (T.sys l (2 * b - 8) a 0).S ≤ Λ → ∀ t σ, t ≤ 0 → bx_IsSt l b a t σ → (bx_latSys a σ).S ≤ (T.sys l (2 * b - 8) a t).S + 200000 * Λ ^ 4 * (bx_LL a)⁻¹ := by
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
  rw [← near_gV hl h2, tor_S]
  have key := box_up (bxS_set H hl hb h1) (E _ h1) γ0 eT η0 Λ1 η1 hn
  refine (bxS_sq_mono (fun _ => hl) bxS_nK_nn (fun x => bxS_wn_nn a0 _ _) fun x => bxS_wn_le a0 _ _).trans (le_trans (le_of_eq ?_) key)
  congr 1

/-- **The lattice and the torus are close**, uniformly in all `t ≤ 0`. -/
theorem lat_near {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) {Λ : ℝ}
    (hΛ : ∀ᶠ a in 𝓝[>] 0, (T.sys l (2 * b - 8) a 0).S ≤ Λ) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t σ, t ≤ 0 → bx_IsSt l b a t σ → |(bx_latSys a σ).S - (T.sys l (2 * b - 8) a t).S| ≤ ε := by
  set Λ' := max Λ 1 with hΛ'
  have Λ1 : 1 ≤ Λ' := le_max_right _ _
  have small : Tendsto (fun a => 200000 * Λ' ^ 4 * (bx_LL a)⁻¹) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp bxS_LL).const_mul (200000 * Λ' ^ 4)
  filter_upwards [lat_up hl hl4 hb G hu hq Λ1, lat_low hl hl4 hb G hu 1 hq, hΛ, small.eventually (ge_mem_nhds e0), bxS_LL.eventually_ge_atTop 1, self_mem_nhdsWithin, box_err0 hl hl4 hb G 1 hq]
    with a up ⟨x0, lo⟩ h0 hs x1 a0 ⟨H, _⟩ t σ t0 hσ
  have a0 : 0 < a := a0
  have h0 := h0.trans (le_max_left Λ 1)
  have up := up h0 t σ t0 hσ
  have lo := lo t σ t0 hσ
  dsimp only at lo
  rw [pow_one] at lo
  set η := (bx_LL a)⁻¹ with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := inv_le_one_of_one_le₀ x1
  set S := (T.sys l (2 * b - 8) a t).S with hS
  have S0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have SΛ : S ≤ Λ' := by
    refine le_trans ?_ h0
    rw [hS, tor_S, tor_S]
    refine sq_anti (fun _ => hl) bx_tK_nn (fun z => ?_) fun x => bxS_w_nn a0 _
    simp only [bx_Fam.mass]
    have : 0 ≤ (-t) * a ^ 2 * conf (bx_torY a z) ^ 2 * T.u a z := by
      have : 0 ≤ -t := by linarith
      rw [hu]; positivity
    linarith
  have cS : c2s a σ (T.n a / 8) ≤ (bx_latSys a σ).S := by
    have hμ : ∀ x y, 0 ≤ bxS_w a x * bxS_w a y * Small.c2 σ x y := fun x y => by
      refine mul_nonneg (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y)) ?_
      have hl4' : 0 < l / 4 := by positivity
      obtain ⟨m, hm, L⟩ := Small.c2_neg hl4' t0 hσ
      refine ge_of_tendsto' (L x y).2 fun k => ?_
      exact (Spin.gV_nonneg (GS.nphi_law hl4') (fl_nonneg (J := 1)) _ _ _).trans (Small.gV_t2 hl4' (2 * b) a (K := -t) (by linarith) (by linarith) _ x y)
    refine Monotone.ge_of_tendsto (fun M N h => ?_) (c2s_neg hl a0 H.a1 t0 hσ) _
    have s : zb M ⊆ zb N := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans h)
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg s fun y _ _ => hμ x y).trans (Finset.sum_le_sum_of_subset_of_nonneg s fun x _ _ => Finset.sum_nonneg fun y _ => hμ x y)
  have Λ4 : Λ' ≤ Λ' ^ 4 := le_self_pow₀ Λ1 (by norm_num)
  have Λ2 : Λ' ^ 2 ≤ Λ' ^ 4 := pow_le_pow_right₀ Λ1 (by norm_num)
  have Λ0 : (1 : ℝ) ≤ Λ' ^ 4 := one_le_pow₀ Λ1
  refine abs_le.2 ⟨?_, by linarith⟩
  rcases le_total S (bx_latSys a σ).S with h | h
  · linarith
  have k1 : η ^ 2 * (1 + S) ^ 2 ≤ η * (4 * Λ' ^ 4) := by
    have h1 : η ^ 2 ≤ η := by nlinarith
    have h2 : (1 + S) ^ 2 ≤ 4 * Λ' ^ 4 := by
      calc (1 + S) ^ 2 ≤ (2 * Λ') ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 4 * Λ' ^ 2 := by ring
        _ ≤ _ := by linarith
    exact mul_le_mul h1 h2 (by positivity) η0.le
  have k2 : (1 + η) * (c2s a σ (T.n a / 8) + η ^ 2 * (1 + S) ^ 2) ≤ (1 + η) * ((bx_latSys a σ).S + η * (4 * Λ' ^ 4)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k3 : η * (bx_latSys a σ).S ≤ η * Λ' ^ 4 := mul_le_mul_of_nonneg_left (by linarith) η0.le
  have k4 : η * (η * (4 * Λ' ^ 4)) ≤ η * (4 * Λ' ^ 4) := mul_le_of_le_one_left (by positivity) η1
  have k5 : (1 + η) * η ≤ 2 * (η * Λ' ^ 4) := by nlinarith
  have k6 : 0 ≤ η * Λ' ^ 4 := by positivity
  nlinarith
end RealTime.Mass
