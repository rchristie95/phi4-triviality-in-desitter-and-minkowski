# What the Lean files prove

Lean 4.37.0, Mathlib v4.37.0. The overview is in [README.md](README.md). Theorem numbers are those of a draft, `ds_triviality.tex`;
a second table covers another draft, `sphere_paper.tex`. Neither draft is in this repository. The files were written with AI.
A clean `lake build` succeeds. Apart from the placeholders in `Challenge.lean` (ten) and `ChallengeMinkowski.lean` (six), which `Solution.lean` and `SolutionMinkowski.lean` prove, there is no `sorry`, and there is no added axiom: `CheckAxioms.lean`, `CheckAxiomsFixedCoupling.lean` and `CheckAxiomsRealTime.lean` list only `propext`,
`Classical.choice` and `Quot.sound` for every main statement.
A second AI session, which had not written the code, checked the files of the first version on 23 December 2026: it rebuilt all 126 files from source, found only these three axioms in every constant of the project, and passed all 1051 theorems listed in `CheckAxioms.lean` through the separate checker nanoda. After that the files were converted to the module system of Lean (headers, a few added Mathlib imports, one namespace renamed) and `Exist.lean` was added. The same session later checked the converted version (commit a31ff8f): it rebuilt it, compared every old statement with the earlier version, read `Challenge.lean`, and passed the 1062 theorems then listed in `CheckAxioms.lean` and the ten in `Solution.lean` through nanoda. It found no error. The files on real time, the critical coupling, Minkowski space and the sphere at the critical coupling (sections below) were added later; that session checked them before their conversion to the module system. The same session checked the converted version (commit 3b7a0fa): it rebuilt it, compared every statement with the earlier version, read `ChallengeMinkowski.lean`, found only the three standard axioms, and passed the 1774 theorems then listed in `CheckAxioms.lean` and the 16 in the two solution files through nanoda. It read the statements and definitions, not every proof. The files on anti-de Sitter space, on the sphere with bare mass² at or above 2, on real time in curved spaces, on a rapidly vanishing coupling, on the broken phase, on small offsets on the sphere, on the growth inequality, on continuity at the critical point, on bounds common to all φ⁴ models, on φ⁴ models that change with the spacing, on the effect of the wall, on the critical mass, on free boxes above the critical coupling, on the sphere from (R) alone, on anti-de Sitter space at and below bare mass² −2 at small coupling, and on light fields on the sphere are newer; what was checked is said in their sections. No human expert has reviewed the files.

**Newer files.** The paragraphs "What is not proved here" below are about the files of their own section. The folder `RealTime` settles some of the points listed there, see [Real time and renormalisation](#real-time-and-renormalisation-the-folder-realtime) near the end.

**To check the claim on flat space, read `DSTriviality/Statement.lean`.** Its first part states the theorem on one page with Mathlib only (`FlatTriviality.LimitsGaussian`), and that session wrote it without using the project's definitions. `Bridge.lean` derives it from the project's theorems, for Ising spins (`FlatTriviality.adc_ising`) and for every φ⁴ model with l > 0 (`FlatTriviality.adc_phi`).

**No numbered theorem of the note about the sphere is proved in full.** Lean checks the arguments below. What is not in Lean
appears as an explicit hypothesis or in the last column.

| Statement | Proved in Lean | Hypothesis in Lean, or missing |
|---|---|---|
| Theorem 1 (heavy fields) | Final step from the bounds to Gaussian moments (`heavy_moments_gaussian`); derivatives of Ω and the identity behind ∂²Ω = −2H²Ω³; sign of V; monotone block coupling | Hypotheses: property (G) as κ₄ → 0, Camia–Jiang–Newman monotonicity (published proof corrected in arXiv:2611.09151), Aizenman's moment inequality, bounded moments. The radial form of the Laplacian is used, not derived. The Griffiths–Simon limit is proved for the lattice φ⁴ models on the sphere (second table), but not connected to this theorem |
| Lemma 1 (comparison) | Both bounds, for φ⁴ on any finite set of sites with ferromagnetic couplings (`comparison`, `comparison_diagonal`) | Hypothesis, second bound only: Shlosman's U₆ ≥ 0. This is now proved when all sites have the same single-spin law exp(−l φ⁴ − ½ μ φ²), l > 0 (`DSTriviality.Six.U6_nonneg`, in `SixPoint.lean`); the lemma itself still has it. The spectral condition is stated as summability of the powers of G₀v; this is derived from ‖v^½G₀v^½‖ < 1 for diagonal v |
| Inequalities used in Lemma 1 and Theorem 2 | Griffiths' first (`griffiths`) and second (`griffiths_two`) and Lebowitz' (`lebowitz`), directly for finite lattice φ⁴; the bound on \|U₄\| used for the tail (`U4_abs_le`) | None |
| Theorem 2 (all positive masses) | First inequality of step (iii), on a finite lattice (`cumulant_bound`) | Hypothesis: U₆ ≥ 0. Missing: infrared bound, spectral gap on the sphere, step (ii), infinite volume, the limit a → 0, conclusion |
| Corollary 1 | Nothing | All |
| Lemma 2 (sandwich) | Both parts, pointwise and averaged (`action_lower`, `action_upper`, `excess_mean`) | The field's properties in `FreeField` (measurable, integrable, zero mean, Gaussian second and fourth moments) |
| Theorem 3 (light fields) | Error bound (`expect_bound`), law of y (`constant_mode_limit`), factorisation from ψ (`joint_limit`), convergence of all even moments of y (`moments_limit`) | Hypothesis: the structure `FreeField`. For the truncated harmonics on S⁴ it follows from `Harmonics` (`Harmonics.modes`, `Modes.wickField`). Missing: that P_L converges to the free field |
| Corollary after Theorem 3 (kurtosis) | Kurtosis of the average field tends to Γ(1/4)²/(4Γ(3/4)²) (`kurtosis_limit`), which is below 3 (`kurtosis_lt_three`) | Same `FreeField` hypothesis. The digits 2.1884 are not proved, only "less than 3". Convergence of the whole field to a random constant is missing |
| Mode sum | Σ dₙ/(n(n+3)) ≤ (5/4)L² (`mode_sum_le`) | The multiplicities dₙ are taken as given |
| Theorem 4 (one loop) | The law of y converges to the quartic law, for the field built from the harmonics of degree 1 to L, with the counterterm and in the window 3λG_L + κ₋√λ ≤ 4(1−η) (`sphere_law`). All of steps (i) to (v) that this needs is proved: the splitting, the convexity (`strong_convex`), the cascade of Wick powers (`lev1` to `lev4`), the three variance bounds (`variance_bounds`), the Gaussian moments (`wickField`), \|log r(y) − log r(0)\| ≤ C λ^¼ I₂ (1 + y⁴) (`log_rfun_bound`), I₂ = O(log L) (`sumI_le`). Separately: the last estimate of step (vi) | Hypotheses: `BrascampLieb`, the published inequality for strongly convex potentials on ℝⁿ; `Harmonics`, the standard facts about harmonics on S⁴: orthonormal, zero mean, multiplicities dₙ, rotations act orthogonally. Missing: the total-variation rate, and convergence of ψ with independence |
| Lemma 3 (criterion) | Its two ingredients (`tilted_law`, `stein_gaussian`) | Missing: the combined statement, with independence |
| Theorem 5 (Lee–Yang) | The Lee–Yang property for finite lattice φ⁴, in the form of Newman's inequalities (`newman`) | The theorem itself |
| Random-walk representation of Brydges, Fröhlich and Spencer | For φ⁴ on any finite set of sites with symmetric ferromagnetic couplings: the general formula (`walk_rep`), the two-point function (`rep2`) and \|U₄\| (`repU`). Proved by integration by parts, with convergence of the sum over walks | None |
| Theorem 6 (quartic law on the lattice) | The four inequalities, on a finite lattice: G ≤ G₀ + G₀vG (`walk_SL`), its error (`walk_D`), the bound for one leg of U₄ (`walk_L`), the tree bound and its error (`walk_tree`, `walk_S`) | Hypothesis, `walk_L` only: \|U₄\| does not increase when masses are raised, a case of Camia–Jiang–Newman (`CJN`; the published proof is corrected in the erratum, arXiv:2611.09151). This hypothesis is now proved for φ⁴ on any finite set of sites (`DSTriviality.PhiFour.cjn` in `Cjn.lean`) |
| Theorem 6 (i), (ii), (iii), for sequences of finite lattices | `flat_quartic_law`: for every s > 0 an offset with ⟨Y²⟩ = s exists; Var X → 0; the law of Y converges to the density ∝ exp(−V y⁴/4 − c y²/2) with second moment s; if κ is raised by any real θ, then c is replaced by c + θV; under the extra conditions of (iii) the bare κ tends to c/V. `flat_quartic_law_bare`: at a fixed bare κ the law converges to ∝ exp(−V(y⁴/4 + κy²/2)). Convergence holds for all continuous observables of exponential growth, so for all moments and the kurtosis | Hypotheses, collected in `Flat`: (a) (P) in the form G₀ ≤ (1 + Kλ₀)C, and ∑∑ m m \|G₀ − C\| ≤ dV with d → 0, which leaves room for the boundary of the box; (b) facts on the **free** lattice propagator C only: symmetry, row sums at most (1 + e)/2 and close to ½ on average, a bounded threefold product, a spectral gap of 2C in L¹, and λ₀∑∑C² → 0, λ₀²∑(C²(w,w))² → 0 (for (iii): √λ₀∑∑C² → 0 and e/√λ₀, d/√λ₀ → 0); (c) the monotonicity of \|U₄\| (`CJN`). Missing: the proof of (P); the facts (b) for the actual lattice; the infinite-volume limit at fixed a; Lemma 4 (boundary conditions) |
| Theorem 6, steps (1) to (3) | (1), (2): `steps_one_two`. (3): Cov(X, Y²) ≥ −o(1) (`step_three_a`), the oscillation of ⟨X⟩ against a model with small s (`step_three_b`), and Var X → 0 (`step_three`) | Used in the row above; stated for `Model` |
| Theorem 6, steps (4) and (5) | Lee–Yang property and Newman's inequalities for finite lattice φ⁴ (`newman`), proved by approximating the φ⁴ weight by polynomials times Gaussians. Tilting (`tilt_lim`). Selection of the quartic law, as a statement on one probability measure on ℝ (`Sel.quartic`). Together: `quartic_limit` | None beyond the first row. The proof of the selection differs from the paper's: it uses Newman's sixth-order inequality in place of the theorems of Hadamard and Lindelöf |
| Theorem 6, step (6) | Existence of the offset (`offset`), the bare mass (`bare`), all assembled for a reference model with an abstract propagator (`quartic_law`, `quartic_law_bare`) | As in the first row |
| Theorem 7 and Corollary 3 (the other modes on the lattice) | Nothing | All |

### Statements of `sphere_paper.tex`

The first rows are lemmas that the paper proves itself. The later rows lead to the main theorems, `thm:main` and `thm:bond`. All statements of these two theorems are proved **conditionally**:
on (R), on the cited facts (C1) to (C6), on the first half of `prop:flat`, and for the bond models on t a² ≤ 2 for small a. The lists of hypotheses follow the table. `thm:tune` is proved, for φ⁴ with one constant for all models, see below. At the critical coupling, for fixed bare parameters and a small offset t, they are proved without these assumptions (`CritSmall.lean`). At the critical coupling, for φ⁴ with any bare parameters and any t ≥ 0, and for Ising spins, only (R) is left as an assumption; see "(R) alone is enough" and the two paragraphs after it.

| Statement | Proved in Lean | Hypothesis in Lean, or missing |
|---|---|---|
| Tree bound with a coupling constant (`lem:tree`) | 0 ≤ −U₄ ≤ 24 λ₀ ∑ G G G G in the paper's normalisation, for any real μ_x that may depend on the site (`tree24`), and the bound summed over the four points (`tree24_sum`) | None. The infinite-volume form for the two φ⁴ models on the sphere is `Phi4.phU_tree` |
| The response falls along each axis (`lem:mono`) | For every even single-site law with Gaussian moments of all orders, which includes φ⁴ (`phi4_law`) and Ising spins (`ising_law`): moments of ψ± are non-negative (`fold_pos`); the response in a symmetric finite set falls across the plane (`fold_le`, `resp_fold_finite`); in infinite volume, for both models, R does not increase if \|x_i\| increases strictly (`resp_axis`, `resp_sphere`). For the models of the paper also with equality allowed, in all coordinates at once: R(y) ≤ R(x) if \|x_i\| ≤ \|y_i\| for all i, so R is the same at x_i and −x_i (`Phi4.bond_mono`, `Current.bond_mono`) | None |
| Comparison after Wells (`lem:wells`) | ⟨s_x s_y⟩ ≥ (1−η)⟨σ_x σ_y⟩ for all couplings K ≥ 0 on a finite set, 0 < η < 1/4 and B ≥ 6/η² (`wells`). The paper has some B(η); the proof in Lean gives the explicit value 6/η² | None |
| Switching with a surgery (`lem:switch`) | Both identities, and the first for sourceless pairs, on every finite graph with couplings K ≥ 0 (`switch_surgery`, `switch_surgery_zero`, `switch_connected`). E and F may be functions with values in [0, 1]. Also the version with one depleted graph (`switch_depleted`) | None. The positions of X, U, Y relative to the boxes are not needed for the identity |
| Coarse connections (`lem:coarse`) | The bound with 8J², for H ⊂ H' ⊂ the full graph (`coarse_sites`; for single spins `coarse`) | None. That A and B have no common neighbour is not needed. Couplings between different sites are only assumed to be at most 2JQ² for neighbours and zero otherwise |
| Backbone (`lem:back`) | (a) The bounds with 2J and 4J², with the far source averaged over a finite set with any weights (`back_sites_one`, `back_sites_two`). The chain rule, which the paper cites, is proved, as an inequality (`chain`). (b) For given sources X, Y: the backbone ends at Y (`back_end`), given its final state the rest is a sourceless current on the unexplored edges (`back_rest`), and every explored edge touches it (`back_touch`). All for any rule that picks the next unexplored edge | None |
| Two connections at once, (A.11) of Aizenman and Duminil-Copin, which the paper cites | ⟨XY⟩ P[U, V ↔ X] ≤ ⟨XU⟩⟨UV⟩⟨VY⟩ + ⟨XV⟩⟨VU⟩⟨UY⟩ on every finite graph (`two_conn`), by splitting off the cluster of V (`cluster_split`, `conn_le`) | None |
| Weighted number of connected sites (`lem:N`) | The mean: E[I_u] = G(x,u)h(u)/h(x) (`mean_I`) and E[N] = 1 (`mean_N`). The first inequality of the second moment, `eq. (second)`: E[I_u I_v] ≤ (G(x,u)G(u,v)h(v) + G(x,v)G(v,u)h(u))/h(x) (`second_I`), also for u = v. **Conditionally**, the variance: E[(N−1)²] ≤ C(1/log N + η), with an explicit C (`var_N`, constant `cVar`) | Exchangeability of the spins in a block, as in the paper (`Exch`). For the variance also: (H1) with η ≤ ½ (`Close`); V contains the box of radius L/2; `lem:far` in the paper's form, h(u)/h(v) ≤ 1 + C₃(\|u−v\|/N + η); (P1) to (P4) at every scale of 𝒦 (`Reg`); scales of 𝒦 that differ by at least 2 and with P·2^k < 2^l for k < l; \|𝒦\| ≥ c₅ log N. That such a 𝒦 exists is (C5), which is cited in the paper and not proved in Lean |
| Mixing proposition (`prop:one`), Step 1 of its proof | For any finite number of pairs, sourced and sourceless, and events E, F that depend on all currents jointly: E[N 1_E 1_F] and ∑_u δ(u) P^{x,u}[E] P^{u,h}[F] differ by at most ∑_u δ(u) (P^{x,u} ⊗ P^{u,h})[𝒢ᶜ] (`step_one_le`, `step_one_ge`). N = ∏_i ∑_u c_i(u) I_u with any weights c_i ≥ 0; δ(u) = ∏ c_i(u_i) a_i(u_i) sums to 1 if N has mean 1 (`del_sum`). The averaged law is normalised (`EJ_one`) | Exchangeability (`Exch`). As in the paper: x_i in the inner box, c_i supported between the boxes, far sources outside the outer box. The other steps are in the next row |
| Mixing proposition (`prop:one`), **proved conditionally** | On a finite graph: the event 𝒢 occurs outside two rare events (`cut_of_good`), and P[𝒢ᶜ] is at most a sum of backbone and coarse-connection bounds (`err_le`); the pairs are independent, so the variance bound passes to the product N (`EJ_prod`, `var_joint`); the replacement of 1 by N (`mixing_finite`). In boxes of ℤ⁴: P[𝒢ᶜ] ≤ C q^(−1/2) with q = ⌊N^(1/128)⌋, which is the paper's C N^(−1/256) (`step_two`). Together `mixing_conditional`: for n ≥ 2 and n^768 ≤ N ≤ L/8 the weights δ sum to 1 and the difference in `eq. (one)` is at most C((log N)^(−1/2) + η^(1/2)). C is explicit (`cstMix`) and depends only on the constants in the hypotheses and the number of currents. `mixing_regular` is the same theorem with the variance bound no longer assumed, but derived from regular scales | Hypotheses, in the order of the theorem: exchangeable blocks, and couplings at most 2JQ² between neighbours and zero otherwise (`Exch`, `Near`); V contains the box of radius L/2; (H1) with η ≤ ½, (C1) and (C2) for v ≠ 0 (`Prop4`; J G₀(0) is not used); far sources outside Λ_N with h(x_i) ≠ 0; scales 𝒦 with N^(1/64) ≤ 2^k and 2^(k+1) ≤ N^(1/16); `lem:far` as h(u) ≤ C₃ h(v) on Λ_2M, which for the averaged source follows from (H2) with C₃ = 3/2 (`far_of_H2`); the variance bound of `lem:N`, E[(N_i−1)²] ≤ C₄(1/log N + η). In `mixing_regular` the last one is replaced by the hypotheses on 𝒦 in the row on `lem:N`, and `lem:far` has the form given there; for the averaged source it follows from (H2) with C₃ = 1 (`far_of_H2'`). Not proved in Lean: (C1), (C2) and the existence of enough regular scales (C5) |
| Comparison of the far weights (`lem:far`) for a single far site z, **proved conditionally** | h(u) ≤ (1 + C(\|u−v\|/N + η)) h(v) with C = 6P + 4, for h = G(·,z), 0 < N ≤ \|z\| ≤ L/4, z at a regular scale k and 4\|u\|, 4\|v\| ≤ 2^k (`far_site`) | (H1) with η ≤ ½ (`Close`) and (P2) at the scale of z (`Reg`) |
| Moving the far source (`lem:move`), **proved conditionally** | For two choices of far sources and an event E inside Λ_n the probabilities differ by at most C((log N)^(−1/2) + η^(1/2)), with C explicit (`move`, constant `cMove`) | Those of `mixing_regular` (collected in `Sys`, `Sca`, `Src`), for both choices. Single sites at distance more than N are allowed; the paper asks for N² |
| Mixing theorem (`thm:mix`), **proved conditionally** | For n ≥ 2 and n^α ≤ N ≤ L/8 with α = 768·128, any finite number of currents with averaged far sources and of sourceless currents, E inside Λ_n and F outside Λ_N: \|P[E∩F] − P[E]P[F]\| ≤ C((log N)^(−1/2) + η^(1/2)) (`mixing_theorem`). C is explicit (`cThm`) and depends only on the constants of the hypotheses and the numbers of currents. The set 𝒦 of scales is constructed from (C5) (`scales_exist`) | Listed below the table |
| Intersections (`lem:inter`), **proved conditionally** | For ℓ large, ℓ^256 ≤ ℓ′ ≤ L/8 and B_{ℓ′} ≥ Δ B_ℓ with Δ large: with probability at least 2c₀ each of n₁+n₃, n₂+n₄ has exactly one cluster that crosses ℓ ≤ \|v\| ≤ ℓ′, and some site there is met by both. c₀ = `cInt c₆` depends only on the constant of (C6) (`inter_lower`; deterministic part `crossing`, rare events `exB_le`, moments `moment_one`, `moment_two`) | (H1), (H2), (C1), (C2), (C6) |
| Scales ℓ_k | ℓ_{k+1} = min{ℓ : B_ℓ ≥ Δ B_{ℓ_k}}, T the last k with ℓ_k ≤ L/8: existence (`scales_ex`), ℓ_{k+1} ≥ ℓ_k^α (`Scales.pow`), log ℓ_{k+1} ≥ α^k log 2 (`Scales.log`), B_L ≤ ((1+8c₆)Δ)^(T+1) B₀ (`Scales.count`) | (C6), (C1) with J G₀(0) ≥ 1/8 |
| Clustering (`prop:clust`), **proved conditionally** | There are Δ and δ > 0, which depend only on the constants in (C1), (C2), (C5), (C6), with P[𝒯′ meets fewer than δT of the annuli ℓ_k ≤ \|v\| ≤ ℓ_{k+1}, 1 ≤ k < T] ≤ 2·2^(−δT) (`clustering`; for a fixed set of annuli `miss_le'`) | The same as for `mixing_theorem`, and (C6), J G₀(0) ≥ 1/8, η ≤ 1/log L; the far sources lie outside Λ_L |
| Covering lemma | If every u ∈ 𝒯 ⊂ ℤ⁴ sees points of 𝒯 in at least m of the annuli ℓ_k ≤ \|v−u\| ≤ ℓ_{k+1} with k even, then 𝒯 has at least 2^m points (`cover`). This replaces Lemma 4.2 of Aizenman and Duminil-Copin | ℓ_k ≥ 2^k ℓ_{k−1}, which `Scales.pow` gives |
| Four-point function through currents | −U₄ = 2⟨XY⟩⟨ZT⟩ P[X ↔ Z] (`u4_eq`), and two sourceless currents may be added (`four_le`): (3.11) and (A.4) of Aizenman and Duminil-Copin. Coarse switching (`csw`) with 4JQ² in place of 2JQ². Removal of sources (`drop_sources`, `drop_two`): their Lemma A.1 for the event that is needed | None; `csw` needs couplings of at most 2JQ² between neighbours and zero otherwise |
| Improved tree bound (`thm:tree`), **proved conditionally** | For block spins with any b, in lattice units: W ≤ C(J² ∑_{U^c} S̄⁴ + [(B₀/B_L)^c + η] J² ∑_U S̄⁴ + J ∑ w S̄³ + ∑ w² S²) (`tree_bound`). C and c > 0 depend only on the constants in (C1), (C2), (C5), (C6), not on b, V, L, w or U | Those of `clustering` for every origin u ∈ U, the bound on the near sources, and L ≥ 32; see below |
| W/S² → 0 (final section), **proved conditionally** | Along spacings a_n → 0 with (R), in infinite volume: W/S² → 0 (`w_tendsto`, `w_small`), from the explicit bound `final_bound`. Derived on the way: (H1), (H2) and the bound on the near sources (`good_at`), the slow variation of the response (`slow_card`, `lem:slow`), S₀ ≤ C and the growth of the bubble (`S0_le`, `S0_bub`, from `lem:crit`), S(x) ≥ c_R a (`resp_low`), the sums of Ω⁴, Ω⁶, Ω⁸ (`sum_Om`, `tail_Om`), the scaling to physical units, and the limits b → ∞ and V → ℤ⁴ of the bound (`one_spacing`) | Listed below under "Hypotheses of `w_tendsto`" |
| W/S² → 0 for the Ising bond model, **proved conditionally** | For spins ±1 on ℤ⁴ with couplings J(1 + (t/8)a²Ω(x)Ω(y)) between neighbours and free boundary, in infinite volume: W/S² → 0 (`ising_w`). For this model the approximation (`bond_approx`, with one spin per block), G ≥ G₀ (`bond_griff`) and the monotonicity of the response (`bond_mono`, `lem:mono`) are proved | (R), (C1) to (C6), prop:flat and t a² ≤ 2 for small a. Listed below under "Hypotheses for the Ising bond model" |
| Consequence (a) for the Ising bond model, **proved conditionally** | Let h_1, …, h_k be bounded test functions of any sign. The laws of (Φ(h_1), …, Φ(h_k))/√S are tight (`ising_tight`), and every limit in law along a subsequence is a centred Gaussian vector, possibly degenerate (`ising_vec`). For h = 1 the characteristic function tends to that of the standard normal law (`ising_total`). The expectation is that of any infinite-volume state, that is any limit in law of the finite-volume laws along boxes; states exist (`exists_state`) | The same as for `ising_w`. Newman's inequalities for Ising spins are proved (`ising_newman`), as a limit of the φ⁴ case |
| Consequence (b) for the Ising bond model, **proved conditionally** | Let 0 ≤ h ≤ H, and h ≥ δ > 0 on a fixed cube in the chart. Then Φ(h) divided by its standard deviation converges in law to a standard Gaussian (`ising_b`). On the way: Var Φ(h) ≥ c S, with c independent of the spacing (`var_low`), from (R), (C3), (C4) and G ≥ G₀. For h = 1 this is `ising_total_law` | The same as for `ising_w` |
| First half of `prop:flat` for the Ising bond model at a fixed coupling J, **proved conditionally** | G/G₀ → 1, uniformly at each fixed distance (`flat_conv`), because G₀ ≤ G ≤ the flat two-point function with coupling J(1 + t a²/2) | t a² → 0, and continuity of the flat two-point function from the right in the coupling, at J (`RightCont`) |
| W/S² → 0 for the φ⁴ site model and the φ⁴ bond model, **proved conditionally** | For real spins with single-site law ∝ exp(−l φ⁴ − ½ μ φ²), l > 0, μ ∈ ℝ, on ℤ⁴ with free boundary, in infinite volume: W/S² → 0 (`phi_w`). The offset is a pair t = (t₁, t₂) (`GS.cp`): couplings J(1 + (t₁/8)a²Ω(x)Ω(y)) between neighbours, and the site term ½ t₂ J a²Ω(x)²φ_x² in the exponent. The site model of the paper is t = (0, t) (`cp_site`), the bond model is t = (t, 0) (`cp_bond`). The site term enters as a diagonal coupling; in the approximation by block spins it is added to the coupling inside each block, as in the paper. l, μ, J, t may change with the spacing in any way that keeps the hypotheses. For this model the approximation by block spins (`mgf_lim`, `phi_block`, `phi_approx`: the construction of Simon and Griffiths), G ≥ G₀ and `lem:mono` are proved | (R), (C1) to (C6), prop:flat and t₁ a² ≤ 2 for small a, the same list as for Ising spins. For the site model the last condition is empty. Listed below under "Hypotheses for the φ⁴ models" |
| Consequences (a) and (b) for the φ⁴ site and bond models, **proved conditionally** | The statements of the three Ising rows above, with l, μ and J allowed to depend on n: `phi_total`, `phi_total_law`, `phi_vec`, `phi_tight`, `phi_b`, `Phi4.var_low`. Infinite-volume states exist (`Phi4.exists_state`), with ⟨exp(hφ_x)⟩ ≤ exp(h²M/2) for a constant M that depends on l, μ, J, t, a but not on x or on the volume (`state_sub`). The sum Φ(h) converges absolutely for almost every configuration (`good_ae`) | The same as for `phi_w` |
| First half of `prop:flat` for the φ⁴ bond model at fixed l, μ, J, **proved conditionally** | `Phi4.flat_conv`, with the proof used for Ising spins | t a² → 0 and `Phi4.RightCont l mu J`. It does not cover laws that change with a, which `prop:flat` does; from (R), these are covered by `Flat.flt_bond` |
| First half of `prop:flat` for the φ⁴ site model at fixed l, μ, J, **proved conditionally** | `Phi4.site_flat`, because G₀ ≤ G ≤ the flat two-point function with mass parameter μ − 4tJa² (`site_upper`) | t a² → 0 and `Phi4.MassCont l mu J`. It does not cover laws that change with a; from (R), these are covered by `Flat.flt_site` |
| The supremum statement for the Ising bond model, **proved conditionally** | For fixed Σ and every ε > 0 there is a₀ > 0 with W/S² ≤ ε for all a ≤ a₀ and all t ≥ 0 that satisfy (R) (`Current.ising_sup`) | (C1) to (C6) at the critical coupling; `prop:flat` uniformly in the admissible t. Listed below under "Hypotheses for the supremum statements" |
| The supremum statement for the φ⁴ site and bond models, **proved conditionally** | The same, over all l > 0, J > 0 and all t ≥ 0 that satisfy (R), that is over all bare couplings κ = l/J² > 0 (`Phi4.site_sup_all`, `Phi4.bond_sup_all`). For κ ≥ κ₀ it is `site_sup` and `bond_sup`, from `phi_w`; for small κ it is the next row | (C1) to (C6) for all critical models, with common constants; `prop:flat` uniformly on κ ≥ κ₀, for each κ₀ > 0. All of these are proved at the critical coupling, so only (R) is left: `Flat.all_unif` |
| W/S² → 0, (a) and (b) for any sequence of bare couplings, φ⁴ site and bond models, **proved conditionally** | For a_n → 0 and any l_n, J_n > 0, t_n ≥ 0 that satisfy (R) with one Σ, also if κ_n → 0 or κ_n does not converge (`Phi4.site_triv_all`, `Phi4.bond_triv_all`). They give `Triv` and `PhiInp0`, from which (a) and (b) follow by `phi_total_law`, `phi_vec`, `phi_tight` and `phi_b` | The same as in the previous row, with only (R) left: `Flat.bond_all`, `Flat.site_all` |
| Weak bare coupling, equation `weak`, for the φ⁴ site and bond models, **proved conditionally** | W/S² ≤ C κ Σ⁴ for a ≤ 1, with C depending only on the constant in (C1) (`Phi4.weak`). It uses the tree bound of `lem:tree` in infinite volume (`Phi4.phU_tree`), which has no hypotheses | (R), (C1) and G₀ > 0. No condition on t, and no `prop:flat` |
| Random currents and the Ising model | The random-current formula for spin correlations on a finite graph (`ising_eq`) and the inequality for depleted graphs (`depleted_le`) | None |
| Griffiths' second inequality for any even law | Monotonicity of the two-point function in the couplings, in the site term (`Spin.griffiths2`) and in the volume (`gV_mono`) | None |

**Hypotheses of `mixing_theorem`.** Its proof uses no others. "Cited" means that `sphere_paper.tex` takes the statement from the literature.

| In Lean | Statement | Place in `sphere_paper.tex` | Status in the paper |
|---|---|---|---|
| `hK : Exch K` | Permuting the spins of a block does not change the couplings | Section on blocks, "exchangeability" | Holds by construction of the blocks |
| `hN : Near …` | Couplings between different sites are at most 2JQ² for neighbours in ℤ⁴ and zero otherwise | Section on blocks; J ≤ J_xy ≤ 2J in the theorem on the tree bound | Hypothesis there, verified for the sphere later in the paper. In the bond model it needs t a² ≤ 2 |
| `hp`, `hV` | V is a finite subset of ℤ⁴ and contains the box Λ_{L/2} around the origin | Section on far sources, "Hypotheses at the origin" | Set-up |
| `A.H1`, `A.η0`, `A.η1` | (H1): \|G(x,y)/G₀(x−y) − 1\| ≤ η on Λ_{L/2}, 0 ≤ η ≤ ½ | "Hypotheses at the origin" | Hypothesis, verified in the paper for good origins |
| `H2` | (H2): \|h(x)/h(y) − 1\| ≤ η on Λ_{L/2} | The same | Hypothesis, verified in the paper for good origins |
| `A.C1` | (C1): J G₀(v) ≤ C₁/\|v\|² for v ≠ 0. J G₀(0) is not used | List (C1) to (C6) | Cited: Fröhlich, Simon and Spencer; Aizenman and Duminil-Copin (5.37) |
| `A.C2` | (C2): J G₀(v) ≥ c₂/\|v\|³ for v ≠ 0 | The same | Cited: Aizenman and Duminil-Copin, Cor. 5.8 |
| `C5 : Many …` | (C5): for a ≥ 2 and B ≥ a³ at least c₅ log(B/a) scales k with a ≤ 2^k ≤ B satisfy (P1) to (P4) | The same | Cited: Aizenman and Duminil-Copin, Def. 5.11 and Thm. 5.12 |
| `hw` | The far sources lie outside Λ_N | D is the complement of Λ_L, which is stronger | Set-up |

`mixing_theorem` does not use (C3), (C4) and (C6). In Lean \|·\| is the maximum norm on ℤ⁴; another norm changes only constants. G₀ is any function on ℤ⁴ with these properties; for the critical Ising model and each critical φ⁴ model they are proved in `Flat.facts_ising` and `Flat.facts_phi`, see the section on flat space.

**Further hypotheses of `clustering`.** `Crit.C6 : Grow …` is (C6), B_{ℓ′} ≤ (1 + c₆ log(ℓ′/ℓ)/log ℓ) B_ℓ for 2 ≤ ℓ ≤ ℓ′; `Crit.C10` is J G₀(0) ≥ 1/8,
which is part of (C1). Both are cited in the paper. The far sources lie outside Λ_L, as in the paper. The condition on η is η ≤ 1/log L, so the exponent
C₁ of `prop:clust` can be taken as 1: the exponent α of the growth ℓ_{k+1} ≥ ℓ_k^α is free, and a large α makes the error of the mixing theorem small
at every scale.

**Hypotheses of `tree_bound`.** `Exch`, `Near`, `Crit` and η ≤ 1/log L are as above. `GoodAt` collects what is assumed for each good origin u ∈ U,
with u as the origin: `box` (V contains Λ_{L/2}), `prop4` ((H1), (C1), (C2) and 0 ≤ η ≤ ½), `H2` ((H2) for the sources in the complement of Λ_L),
and `near`, that the sources within L of u contribute at most η S(u) to S(u) = ∑_y G(u,y) w(y). The paper assumes `near` with the radius 2L in the
Euclidean norm, which is stronger. The paper does not state L ≥ 32; L tends to infinity there. The weight w ≥ 0 is arbitrary. S̄(u) is the maximum of S
over u and its neighbours in V. The paper's version in physical units follows by scaling, which is not done in Lean. The three statements that the
paper cites from Aizenman and Duminil-Copin for this proof, namely the covering lemma, (3.11) with (A.4), and Lemma A.1, are proved here in the form in
which they are used.

**Hypotheses of `w_tendsto`.** Its proof uses no others. For each n, `Inp` holds at the spacing a_n with constants that do not depend on n, a_n → 0, and
`flt` holds. In lattice units G is the two-point function on the sphere, U = −U₄, and G₀ is the critical two-point function of the flat model.

| In Lean | Statement | Place in `sphere_paper.tex` | Status in the paper |
|---|---|---|---|
| `R` | (R): ⟨Φ(x)X⟩ ≤ Σ S₀ for all x, with one Σ for all n | Theorem `thm:main` | Hypothesis of the main theorems |
| `C1`, `C1'`, `crit.C10` | (C1): J G₀(v) ≤ C₁/\|v\|², J G₀(0) ≤ C₁, J G₀(0) ≥ 1/8 | List (C1) to (C6) | Cited |
| `C2` | (C2): J G₀(v) ≥ c₂/\|v\|³ | The same | Cited |
| `C3 : Mono4` | (C3): G₀(w) ≤ G₀(v) if \|w\| ≥ 4\|v\| | The same | Cited |
| `C4 : Slide` | (C4): χ_ℓ′/ℓ′² ≤ c₄ χ_ℓ/ℓ² for 1 ≤ ℓ ≤ ℓ′ | The same | Cited |
| `crit.C5`, `crit.C6` | (C5), (C6), as above | The same | Cited |
| `G0` | G₀ > 0 | Used without comment | Follows from (C2) for v ≠ 0 and from (C1) for v = 0 |
| `flt` | G(x,y)/G₀(x−y) → 1 as n → ∞, uniformly in \|x−y\| ≤ ℓ, for each fixed ℓ | Proposition `prop:flat` | Proved there, from cited uniqueness results. In Lean it is proved from (R) for critical φ⁴ models with l_n/J_n² ≥ κ₀ > 0 (`Flat.flt_bond`, `Flat.flt_site`) |
| `griff` | G ≥ G₀ | Griffiths' inequality for t ≥ 0 | Cited. `Spin.griffiths2` proves it in Lean for finite systems |
| `mono` | The response ∑_y G(x,y) Ω(y)³ does not increase if some \|x_i\| increase | Lemma `lem:mono` | Proved there. `Spin.resp_sphere` proves it in Lean for one coordinate and a strict increase; `Current.bond_mono` proves `mono` for the Ising bond model and `Phi4.bond_mono` for the φ⁴ bond and site models |
| `approx : Approx` | G and U are limits of the correlations in finite sets V with free boundary, which are at most G; those are limits of block spins with couplings of at most 2JQ² between neighbours and zero otherwise | Section on blocks, and the final section | Griffiths and Simon, cited; convergence as V grows. In the bond model the bound 2JQ² also needs t a² ≤ 2, which holds for small a by the second half of `prop:flat` (t a² → 0) |

So prop:flat, (R), the cited facts (C1) to (C6), and the approximation by block spins are what is assumed. `lem:slow` and `lem:crit` are used in a weaker form:
the variation of the response is controlled up to a factor 1 + θ for fixed θ > 0, at a fixed number L of lattice steps, and `lem:crit` without the bound rs₀ ≤ C S₀ Ω,
which only the existence of t with (R) needs. L does not have to grow with n: it is enough to let a → 0 at fixed R and L and then L, R → ∞. For the critical
models with fixed parameters (C1) to (C6) are proved in Lean, see `CritThm.lean`. There prop:flat follows from (R): t a² → 0 is in `RCrit.lean`, and G/G₀ → 1 then follows from
continuity at the critical point (`RightCrit.lean`, with `flat_conv` in `IsingVar.lean` and `PhiVar.lean` and `site_flat` in `PhiVar.lean`). (R) is proved only for small t (`CritSmall.lean`).

**Hypotheses for the Ising bond model** (`ising_w`, and through `ising_triv` or `ising_triv'` also `ising_gauss`, `ising_total_law`, `ising_vec`, `ising_tight` and `ising_b`). The proofs use no
others. G₀ is now the two-point function of the flat Ising model with coupling J_n, a supremum over finite sets with free boundary, and G that of the bond
model. For all large n, `IsingInp` holds at the spacing a_n with constants that do not depend on n, a_n → 0, and `flt` holds.

| In Lean | Statement | Status in the paper |
|---|---|---|
| `R` | (R), in the form ⟨Φ(x)X⟩ ≤ Σ S₀ Ω(x) for all x, with one Σ for all n | Hypothesis of the main theorems |
| `C1`, `C1'`, `C2`, `C3`, `C4`, `crit` | (C1) to (C6) for the flat Ising model, as above. They hold only at or near the critical coupling | Cited |
| `flt` | First half of `prop:flat`: G/G₀ → 1, uniformly at each fixed distance | Proved there, from cited uniqueness results. For a coupling J that does not depend on n, `ising_triv'` replaces it by the next two rows |
| `rc : RightCont J` | The two-point function G₀(v) of the flat Ising model is continuous from the right in the coupling, at J, for each v. It concerns the flat model only | Not stated separately. Proved at the critical coupling (`Flat.ising_right`), see the end of this section |
| `ta` | t a² → 0 | Second half of `prop:flat`. Proved from (R) at the critical coupling (`Flat.ising_ta`) |
| `t2` | t a² ≤ 2 | Follows for small a from t a² → 0 |
| `pos`, `t0` | a > 0, t ≥ 0 | Set-up |

`griff`, `mono`, `approx` and `G0` of the previous table are proved for this model. All hypotheses are now statements about one concrete model. That they can be
satisfied together is now checked in Lean: at the critical coupling, for a small offset t, all of them are proved (`CritSmall.lean`, see the last tables of this section).

**Hypotheses for the φ⁴ models** (namespace `Phi4`; `phi_w`, and through `phi_triv`, `phi_triv'` or `site_triv'` also `phi_gauss`, `phi_total_law`, `phi_vec`, `phi_tight` and
`phi_b`). `PhiInp` has the same fields as `IsingInp`, for the φ⁴ model with parameters l_n, μ_n, J_n, and `lpos : 0 < l`. `PhiInp0` is the same without `t2`; it is enough for `phi_b`. The constants in (R) and (C1) to (C6) do not depend on n.

| In Lean | Difference from the Ising table |
|---|---|
| `R`, `C1`, `C1'`, `C2`, `C3`, `C4`, `crit` | The same statements for the φ⁴ model. (C1) to (C6) are cited in the paper for φ⁴ too, with universal constants |
| `flt` | First half of `prop:flat` for the sequence l_n, μ_n, J_n, for the model in question. The paper proves it for all sequences, by compactness and with Ising limits at strong coupling. In Lean it is proved from (R) for critical models with l_n/J_n² ≥ κ₀, for each κ₀ > 0 (`Flat.flt_bond`, `Flat.flt_site`). For small l_n/J_n² it is not needed for W/S² → 0, because `weak` is used; there it is proved if t_n a_n → 0 (`Flat.loc_one`) |
| `rc : RightCont l mu J` (bond model) | Replaces `flt`, with t a² → 0, only if l, μ and J do not depend on n (`phi_triv'`). Not stated separately in the paper. Proved at the critical coupling of each φ⁴ model (`Flat.phi_right`), see the end of this section |
| `mc : MassCont l mu J` (site model) | The two-point function G₀(v) of the flat model is continuous from the left in μ, at μ, for each v. Replaces `flt`, with t a² → 0, only if l, μ and J do not depend on n (`site_triv'`). Proved at the critical coupling (`Flat.phi_mass`) |
| `t2` | t₁ a² ≤ 2. Empty for the site model |
| `ta` | The same statement, with a different status. The [paper](triviality_paper.tex) derives it from (R) with its own Theorem A on free boxes above the critical coupling (`thm:box`): if l_n/J_n² has a limit in (0, ∞) (`lem:ta`, for the site model also with `lem:strict` and `prop:growth`), and in the bond model also if it tends to ∞ (`lem:theta`). No preprint is used for this. `sphere_paper.tex` took the statement on boxes from arXiv 2501.05353 for φ⁴. For a fixed law at its critical coupling, (R) ⇒ t a² → 0 is proved in Lean for Ising spins and φ⁴ (`Flat.ising_ta`, `Flat.phi_ta`), without percolation, see the end of this section. For φ⁴ laws that change with a, t a² → 0 is proved for the bond model (`Flat.ta_bond`); for the site model `Flat.ta_site` gives instead that J ≤ (1 + ε)·(critical coupling of the law with μ lowered by t J a²), which is enough for `flt`, and t a² → 0 itself is `FlatTriviality.offset_seq`, for l/J² → κ with 0 < κ < ∞ |
| `pos`, `t0` | None |

**Hypotheses for the supremum statements** (`ising_sup`, `site_sup`, `bond_sup`, `site_sup_all`, `bond_sup_all`, `site_triv_all`, `bond_triv_all`). `IsingAdm`, `SiteAdm` and `BondAdm` say which parameters are admissible: a > 0, t ≥ 0, (R)
with the given Σ, and for φ⁴ also l > 0, J > 0 and l/J² ≥ κ₀. The mass parameter is a function `m l J`, which stands for μ_c.

| In Lean | Statement | Status in the paper |
|---|---|---|
| `C1`, `C1'`, `C2`, `C3`, `C4`, `crit` | (C1) to (C6) for each flat model in the class, with the same constants for all. They do not involve a or t | Cited, with universal constants |
| `flt` | For each ℓ and δ > 0 there is a₁ > 0 with \|G/G₀ − 1\| ≤ δ at all distances up to ℓ, for all admissible parameters with a ≤ a₁ | `prop:flat` is stated for sequences along which l/J² converges to a limit in (0, ∞]. The uniform form follows by passing to subsequences. Proved in Lean at the critical mass (`Flat.flt_bond`, `Flat.flt_site`), see "The same for all critical φ⁴ laws at once" below |
| `t2` (bond models only) | There is a₁ > 0 with t a² ≤ 2 for all admissible parameters with a ≤ a₁ | Follows in the same way from t a² → 0, which the [paper](triviality_paper.tex) derives from its Theorem A (`thm:box`). Proved in Lean (`Flat.ta_bond`) |

`site_sup_all`, `bond_sup_all`, `site_triv_all` and `bond_triv_all` assume (C1) to (C6) for all l, J > 0, and `flt` and `t2` on l/J² ≥ κ₀ for each κ₀ > 0, with a₁ depending on κ₀. Nothing is assumed about `prop:flat` as
l/J² → 0, which it does not cover: there `weak` is used, as in the paper.

No new cited result is used: the Simon–Griffiths construction, the bound on the moments that does not depend on the volume, and the infinite-volume states are proved.
For fixed l, μ at the critical coupling and a small offset t, the hypotheses of the φ⁴ table are proved too (`CritSmall.lean`). (C1) to (C6) are proved with common constants for all critical φ⁴ models (`Flat.facts_phi_unif`), and a supremum statement for t a ≤ η without `flt` is `Flat.phi_unif`, see "All critical φ⁴ models at once" below.

*Differences from the paper in consequence (a).* The test functions are bounded functions on the lattice, which may depend on n; restrictions of continuous
functions on S⁴ are a special case. For test functions of both signs the paper uses that joint moments are polynomials in the coefficients. The Lean proof
(`diff_gauss`) instead continues the moment generating function analytically. In (b) the paper takes h continuous and not
identically zero; then h ≥ δ on some ball, so the condition here is met. (C1) to (C6) are proved at the critical coupling for fixed l and μ (`Flat.facts_ising`, `Flat.facts_phi`), and with constants that do not depend on l and μ in `Flat.facts_phi_unif`. `RightCont` and `MassCont` are proved at the critical coupling too. That (R) implies t a² → 0 is proved for these fixed laws too (`Flat.ising_ta`, `Flat.phi_ta`). The choice of t for a prescribed response (Theorem `thm:tune`) is proved, see the end of this section. For small t this is not needed, see below.

**The same theorems at the critical coupling, with (C1) to (C6) proved** (`CritSphere.lean`). Here J = J_c, and l > 0 and μ are fixed. The conclusions are W/S² → 0 and with it the
consequences (a) (`ising_vec`, `ising_tight`, `phi_vec`, `phi_tight`) and (b). These are **proved conditionally**; the table lists all that is assumed about the models.

| Model | W/S² → 0 | (b) | Still assumed |
|---|---|---|---|
| Ising, bond | `Flat.ising_sphere_triv` | `Flat.ising_sphere_b` | (R) (`IsingR`), t a² → 0, `RightCont` at J_c. The last one is proved: without it, `Flat.ising_sphere` and `Flat.ising_sphere_gauss`. From (R) alone: `Flat.ising_sphere_R` and `Flat.ising_sphere_gauss_R` |
| φ⁴, bond | `Flat.bond_sphere_triv` | `Flat.phi_sphere_b` | (R) (`PhiR`), t a² → 0, `RightCont` at J_c. The last one is proved: without it, `Flat.bond_sphere` and `Flat.bond_sphere_gauss`. From (R) alone: `Flat.bond_sphere_R` and `Flat.bond_sphere_gauss_R` |
| φ⁴, site | `Flat.site_sphere_triv` | `Flat.phi_sphere_b` | (R) (`PhiR`), t a² → 0, `MassCont` at J_c. The last one is proved: without it, `Flat.site_sphere` and `Flat.site_sphere_gauss`. From (R) alone: `Flat.site_sphere_R` and `Flat.site_sphere_gauss_R` |

**Small offsets, and no continuity assumption** (`CritSmall.lean`). The setting is the same: J = J_c, with l > 0 and μ fixed.

| Statement | Ising, bond | φ⁴, bond t = (t, 0) and site t = (0, t) | Assumed about the models |
|---|---|---|---|
| There is t₀ > 0 such that for 0 ≤ t ≤ t₀ and a → 0, (R) holds with one Σ, and W/S² → 0 | `Flat.ising_small` | `Flat.phi_small` | Nothing |
| Consequence (b) for 0 ≤ t ≤ t₀ | `Flat.ising_small_b` | `Flat.phi_small_b` | Nothing |
| The same as in the first row for t S₀ ≤ τ, with some τ > 0 | `Flat.ising_small'` | `Flat.phi_small'` | Nothing |
| W/S² → 0 for larger t | `Flat.ising_loc_triv` | `Flat.phi_loc_triv` | (R) and t a → 0. This condition is stronger than t a² → 0, but `RightCont` and `MassCont` are not needed |

*What the first two rows mean on the sphere.* At the critical coupling with fixed bare parameters, and for a fixed bare offset 0 ≤ t ≤ t₀, all scaling limits of averages of the field on the sphere are Gaussian, with no
assumption on the response. This covers the conformally coupled field, M² = 2H², and at most a small, unspecified range of masses just below it. It is not shown that a fixed bare t changes the mass of the limit, so the result
without assumptions may cover only M² = 2H². For t = 0 the limit is identified for most scales, see the section on the free field with M² = 2H². It says nothing about light fields or the broken phase. The numbers t₀ and τ
depend on l and μ in these theorems and are not computed; a common t₀ is in the next paragraph. That (R) holds for small t is implicit in the proof of `thm:tune` in the paper, where τ is universal.

**All critical φ⁴ models at once** (`InfraBound.lean`, `UnifFacts.lean`, `UnifLoc.lean`, `UnifSmall.lean`). To check the first part, read `DSTriviality/StatementUnif.lean`, one page. The facts (C1) to (C6) hold at the critical coupling with constants common to Ising spins and to all φ⁴ models
with l > 0 and μ real (`Flat.facts_unif`, `Flat.facts_phi_unif`, `FlatTriviality.unif_bounds`). Nothing is assumed. The only constant that depended on the law was the bound on J_c ⟨φ_0²⟩. It now comes from a form of the infrared bound of Fröhlich, Simon and Spencer for one reflection, for every even
single-site law: ⟨(∑ k_x m_x (φ_x − φ_θx))²⟩ ≤ 2 ∑ k_x m_x² (`Spin.dom_finite`), with a worse constant than theirs. The bounds are known; the proof uses one plane and the monotonicity in the momentum in place of a torus.

| Statement, for a → 0 and any l_n > 0, μ_n, with J_n the critical coupling of the model with these parameters; bond t = (t, 0), site t = (0, t) | In Lean | Assumed about the models |
|---|---|---|
| W/S² → 0 if t_n a_n → 0 | `Flat.phi_seq_triv` | (R) with one Σ |
| W/S² ≤ ε for all these models with (R), if a ≤ η and t a ≤ η; η depends on Σ and ε only | `Flat.phi_unif` | (R) |
| There are t₀ > 0 and Σ, common to all models, such that for a ≤ 1 and 0 ≤ t ≤ t₀ (R) holds | `Flat.phi_R_unif` | Nothing |
| W/S² → 0 for 0 ≤ t_n ≤ t₀, and the uniform form | `Flat.phi_seq_small`, `Flat.phi_small_unif` | Nothing |
| Consequence (b), under the conditions of the first row and of the fourth | `Flat.phi_seq_b`, `Flat.phi_seq_small_b` | (R); nothing |

So the bare coupling κ_n = l_n/J_n² may change with the spacing in any way, also κ_n → 0 or κ_n → ∞. `UnifLoc.lean` proves G/G₀ → 1 at fixed distances with bounds that depend only on the constants in (C1), (C2) and (R) (`Flat.loc_one`). The conditions t_n a_n → 0 and t a ≤ η in the first two rows are not needed, see "The same for all critical φ⁴ laws at once" below.
Within 0 ≤ t ≤ t₀ it is again not shown that a fixed t changes the mass of the limit, and t₀ is not computed.

**(R) is a normalisation (Theorem `thm:tune`).** To check it, read `DSTriviality/StatementTune.lean`, one page. For a fixed law at its critical coupling there is a constant Σ₀ such that for every spacing a ≤ 1 and every Σ ≥ Σ₀ some t ≥ 0 gives
sup_x ⟨Φ(x)Φ(1)⟩ = Σ S₀. `FlatTriviality.Tunable` is proved for φ⁴ with the mass in a site term (`FlatTriviality.tune_phi_site`) or in the bonds (`FlatTriviality.tune_phi_bond`), and for Ising spins with the mass in the bonds (`FlatTriviality.tune_ising`). Nothing is assumed about the models.
In this statement Σ₀ depends on the law. In the paper it is universal, and this is proved too, for all φ⁴ models with l > 0 at once (`DSTriviality/StatementTuneAll.lean`, `FlatTriviality.tune_all_site`, `FlatTriviality.tune_all_bond`). The argument is that of the paper, with one change: the continuity from the right uses G(t + s) ≤ G(t) + G(t) v G(t + s) and not a differential inequality (`Tune.resp_step`, `Tune.Fam.tune`).
With Σ fixed and a → 0 this gives sequences of models that satisfy (R), and (R) is all that the theorems for a fixed law need, see "(R) alone is enough" below.

The proof for small offsets uses G ≤ G₀ + G₀ v G for the added couplings v (`add_ising`, `add_phi`, `add_inf`), the inequality of Simon and Lieb with old and new bonds, from the switching lemma.

**The growth inequality** (the proposition labelled `prop:growth` in the [source of the paper](triviality_paper.tex)). To check it, read `DSTriviality/StatementGrowth.lean`, one page. On a finite set with symmetric couplings J ≥ 0 and weights exp(−λ_x φ⁴ − ½ μ_x φ²), λ_x > 0 and μ_x real, both depending on the site,
G(x,u) G(u,y) ≤ T_u(x,y) + 12 Σ_k λ_k G(k,u)² T_k(x,y), with T_u(x,y) = ½⟨φ_x φ_y; φ_u²⟩. `FlatTriviality.growth` proves this as it stands in the paper, with the constant 12 and without hypotheses from the literature.
The proof is that of the paper: an inequality for Ising spins from random currents (`Current.growth_cr`), its sum over blocks (`Current.growth_GG`, with every error term written out), and the limit of large blocks
(`GS.growth_hom`). Blocks are used for one coefficient of φ⁴ only; the general case follows by rescaling each φ_x, with the masses in the diagonal of the couplings. That 12 is the best constant is not in Lean.
The paper uses this inequality for `lem:strict`, see below.

The two files on the growth inequality were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed both files through leanchecker and the 2939 theorems then listed in `CheckAxioms.lean` through nanoda, compared the statement with the paper, and read the proof, but not the earlier lemmas it uses. No human expert has read any of it. The same session also checked the converted files (commit 8aee96a): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed both new files through leanchecker and the 2950 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

**Continuity at the critical point (`RightCont`, `MassCont`).** To check it, read `DSTriviality/StatementRight.lean`, one page. With free boundary conditions and at zero field, the infinite-volume two-point function ⟨φ_0 φ_x⟩ on ℤ⁴ is, for each x,
continuous in the coupling at the critical coupling, from both sides, for Ising spins (`FlatTriviality.cont_ising`) and for every φ⁴ model with l > 0 (`FlatTriviality.cont_phi`). For φ⁴ with the coupling fixed at its critical value it is also continuous in the mass parameter there (`FlatTriviality.cont_mass`).
Nothing is assumed about the models, and uniqueness of the Gibbs state is not used. There is no rate and no uniformity in x or in the law.

With this, W/S² → 0 and consequence (b) at the critical coupling and fixed l, μ need only (R) and t a² → 0. For a fixed law t a² → 0 follows from (R), see "(R) alone is enough" below.

The proof is a variant of that of M. Aizenman and R. Fernández, *On the critical behavior of the magnetization in high-dimensional Ising models*, J. Stat. Phys. 44 (1986). The steps are:
1. An inequality for the curvature of the magnetization in the field, on a finite set, from random currents with a ghost spin (`Current.field_ineq`, `Current.ising_field`); on a torus for Ising spins (`GS.ising_hom`), and for φ⁴ by blocks of Ising spins (`GS.blk_hom`, `GS.phi_hom`).
2. Below the critical coupling, a bound for the susceptibility that is not much larger than the inverse distance to the critical point (`Flat.susc`), from the growth inequality on a torus (`GS.ising_grow`, `GS.phi_grow`), the infrared bound, and a comparison of large tori with ℤ⁴ (`Flat.sum_torus`, `Flat.sq_torus`).
3. From these two, the magnetization on large tori at the critical coupling is small in a small field (`MagCore.crit_zero`, `Flat.ising_mag`, `Flat.phi_mag`).
4. From the inequality of Griffiths, Hurst and Sherman, a small magnetization gives the continuity (`Src.fin_step`, `Flat.right_cont`).

The 17 files on continuity at the critical point were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the files through leanchecker and the 3209 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions, the real analysis, and the derivation of the continuity from the magnetization. It read only a part of the proofs of the inequalities from random currents and of their versions for blocks and tori. No human expert has read any of it. The same session also checked the converted files (commit b2c65be): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 17 new files through leanchecker and the 3220 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

**(R) alone is enough, for a fixed law.** To check it, read `DSTriviality/StatementSphereR.lean`, one page. Take a fixed law at its critical coupling, spacings a_n → 0 and any t_n ≥ 0, and assume (R): the response ⟨Φ(x)Φ(1)⟩ is at most Σ S₀ for all x, with Σ independent of n. Then
t_n a_n² → 0, and for every continuous h ≥ 0 on the sphere, not zero everywhere, the average of the field against h, divided by its own standard deviation, converges in law to a standard normal variable. This is `FlatTriviality.sphere_reg_ising` for Ising spins with the mass in the bonds,
and `FlatTriviality.sphere_reg_site` and `FlatTriviality.sphere_reg_bond` for φ⁴ with any l > 0. Nothing else is assumed about the models. (R) itself is an assumption on the sequence t_n: for each large enough Σ there are sequences that satisfy it (`Tunable` above), and it excludes others, such as those in the broken phase.
Laws that change with a are treated in "The same for all critical φ⁴ laws at once" below.

**Several averages at once, and all offsets together, for a fixed law.** To check it, read `DSTriviality/StatementSphereR2.lean`, one page. The models and (R) are as in the last paragraph.
- Consequence (a) of the main theorem, from (R) alone: take averages against continuous functions h_1, …, h_k of any sign, divided by the standard deviation of the average over the whole sphere. Their joint laws have limits along subsequences, every limit is a centred Gaussian vector, possibly degenerate, and a combination with ∑ c_i h_i = 1 has variance one in the limit (`FlatTriviality.RegVec`; `FlatTriviality.reg_vec_ising`, `FlatTriviality.reg_vec_site`, `FlatTriviality.reg_vec_bond`).
- The supremum over t: for given Σ and ε there is one a₀ such that for all a ≤ a₀ and all t ≥ 0 with (R), t a² ≤ ε, and 3⟨Φ(h)²⟩² − ⟨Φ(h)⁴⟩ ≤ ε ⟨Φ(1)²⟩² for all continuous 0 ≤ h ≤ 1. For h = 1 the left side is the paper's W, up to the common factor of the normalisation, and ⟨Φ(1)²⟩ is S. The convergence to a normal variable in the last paragraph is uniform in t in the same sense (`FlatTriviality.RegUnif`; `FlatTriviality.reg_unif_ising`, `FlatTriviality.reg_unif_site`, `FlatTriviality.reg_unif_bond`).

Here a₀ depends on the law. The next paragraph removes this for φ⁴.

**The same for all critical φ⁴ laws at once.** To check it, read `DSTriviality/StatementSphereR3.lean`, one page. The parameters l_n > 0 and b_n of the law may change with a_n in any way, each law is taken at its own critical coupling, t_n ≥ 0 is arbitrary, and (R) is assumed with one Σ. Nothing else is assumed about the models.
- For h ≥ 0, not zero everywhere, the normalised average converges in law to a standard normal variable (`FlatTriviality.AllGauss`; `FlatTriviality.all_gauss_site`, `FlatTriviality.all_gauss_bond`).
- Several averages at once, as in the last paragraph (`FlatTriviality.AllVec`; `FlatTriviality.all_vec_site`, `FlatTriviality.all_vec_bond`).
- The supremum over all bare couplings and all t: for given Σ and ε there is one a₀ such that for all a ≤ a₀, all l > 0 and b, and all t ≥ 0 with (R), 3⟨Φ(h)²⟩² − ⟨Φ(h)⁴⟩ ≤ ε ⟨Φ(1)²⟩² for all continuous 0 ≤ h ≤ 1, and the convergence in the first item is uniform in the same sense (`FlatTriviality.AllUnif`; `FlatTriviality.all_unif_site`, `FlatTriviality.all_unif_bond`). For the quantities W and S of the paper this is `Flat.all_unif`.
- With the mass in the bonds also t a² ≤ ε for all these models (`FlatTriviality.AllOffset`; `FlatTriviality.all_offset_bond`). For the site model this is proved for bare couplings l/J² between two positive numbers κ₀ ≤ κ₁, with an a₀ that depends on them, and so for l_n/J_n² → κ with 0 < κ < ∞, as in `lem:ta` of the paper: read `DSTriviality/StatementSphereTa.lean`, half a page (`FlatTriviality.OffsetBetween`, `FlatTriviality.OffsetSeq`; `FlatTriviality.offset_between`, `FlatTriviality.offset_seq`). The proof takes `Flat.ta_site` and uses that the critical laws with these couplings form a compact set in units with J = 1, where the critical coupling is continuous and strictly increasing in the mass (`FlatTriviality.drop_unif`). It is not shown for couplings that tend to zero or to infinity.

The steps of the proof are:
1. Free boxes above the critical coupling grow with one scale for all laws (`Flat.free_unif`), and with (R) this bounds the offset (`Flat.ta_bond`, `Flat.ta_site`).
2. φ⁴ laws with deep wells, exp(−B(s² − 1)²) with B → ∞, have critical couplings and two-point functions close to those of the Ising model, up to the critical coupling and slightly above it (`Flat.Jc_deep`, `Flat.near_ising`). The bound from above uses free energies and boxes of a fixed size (`Tile.tile_bound`).
3. With comparison of laws at a finite mass, this gives one bound near criticality for all laws with l/J² ≥ κ₀ (`Flat.crit_one`, `Flat.crit_near`). For small l/J² the bound `weak` is used, as in the paper.

It does not cover laws below or above their critical coupling, t for which (R) fails, or a rate.

**Free boxes above the critical coupling.** The step (R) ⇒ t a² → 0 uses the following theorem. To check it, read `DSTriviality/StatementFree.lean`, half a page. At a fixed coupling J > J_c, for the cube {−n, …, n}⁴ with free boundary, ⟨(∑ φ_x)²⟩/n⁶ → ∞ (`FlatTriviality.free_growth_ising`, `FlatTriviality.free_growth_phi`).
This is weaker than long-range order, for which the second moment is of order n⁸, and long-range order in a free box is not proved here. The proof uses no percolation. The steps are:
1. For four sites, ⟨1234⟩ − ⟨12⟩⟨34⟩ ≥ |⟨13⟩⟨24⟩ − ⟨14⟩⟨23⟩| (`GS.WickLaw`, `GS.wick_ising`, `GS.wick_phi`).
2. If the two halves of a box are only weakly correlated, their correlation grows fast with the coupling (`Flat.half_deriv`). So, if the second moment per site in one half is at least 64 l/δ, l being its thickness, then an increase of the coupling by δ makes it 3/2 times as large in the whole box (`Flat.half_step`).
3. Doubling the four sides one after the other multiplies the second moment per site by at least 5, while the square of the side grows by 4 only. The increases of the coupling add up to a finite sum (`Flat.cube_grow`, `Flat.box_super`).
4. To start, one needs a cube for which the second moment per site is a large multiple of the side. At J_c there is one (`Flat.first_scale`): a free box contains a fixed part of the critical two-point function near its centre (`Flat.box_compare`, `Flat.crit_box`), and that function has ∑_{|x| ≤ R} ⟨φ_0 φ_x⟩ ≥ c R²/log R (`Flat.low_log`).

The 12 files on bounded response alone and on free boxes above the critical coupling (`Wick4.lean`, `HalfFold.lean`, `HalfBox.lean`, `HalfStep.lean`, `BoxGrow.lean`, `BoxFirst.lean`, `BoxSuper.lean`, `RCrit.lean`, `StatementFree.lean`, `BridgeFree.lean`, `StatementSphereR.lean`, `BridgeSphereR.lean`) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, found only the three standard axioms, passed the 12 new files through leanchecker and the 3529 theorems then listed in `CheckAxioms.lean` through nanoda, and read the new proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit b2ff60f): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 12 new files through leanchecker and the 3540 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. No human expert has read any of it.

The ten files on several averages, all offsets and all critical φ⁴ laws (`StatementSphereR2.lean`, `BridgeSphereR2.lean`, `UnifTa.lean`, `TileA.lean`, `TileB.lean`, `NearIsing.lean`, `UnifCrit.lean`, `UnifAll.lean`, `StatementSphereR3.lean`, `BridgeSphereR3.lean`), and changes to `DCPLow.lean`, `BoxGrow.lean`, `BoxSuper.lean`, `BridgeAdS2.lean`, `RightCrit.lean` and `BridgeSphereR.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, used leanchecker and nanoda, and read the written proof and the new statements, definitions and proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit 9508adc): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new and changed files through leanchecker and the 3673 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. No human expert has read any of it.

**The critical coupling increases strictly with the mass (`lem:strict`).** To check it, read `DSTriviality/StatementStrict.lean`, one page. For φ⁴ on ℤ⁴ with density exp(−l s⁴ − b s²), l > 0, a larger b has a strictly larger critical coupling (`FlatTriviality.strict_mass`). At the critical coupling the
susceptibility is infinite, for φ⁴ and for Ising spins (`FlatTriviality.inf_phi`, `FlatTriviality.inf_ising`). Nothing is assumed about the models. As in the paper the proof uses the growth inequality on a torus and the infrared bound: at the critical coupling of μ the susceptibility of μ + s is finite for every s > 0 (`Flat.phi_fam`).
This does not say how much larger the critical coupling is.

**There is exactly one critical mass, and the critical coupling is continuous (`lem:same` and `lem:cont`).** To check it, read `DSTriviality/StatementMass.lean`, one page. For φ⁴ on ℤ⁴ with density exp(−l s⁴ − b s²):
- For every l > 0 and J > 0 there is exactly one b_c for which J is the critical coupling, and the susceptibility at J is finite exactly for b > b_c (`FlatTriviality.crit_mass`).
- The critical coupling is continuous in l and b together (`FlatTriviality.coupling_cont`).
- If l_n and J_n converge to positive limits, then the critical masses converge to that of the limit (`FlatTriviality.mass_lim`).

Nothing is assumed about the models. The paper uses here that the two-point function does not decay above the critical coupling, which it cites. The proof in Lean does not use this. It raises the mass by s and the coupling by the factor 1 + C s together, and shows that the two-point
function in a finite box falls at most by the factor e^{−C s} (`GS.path_le`). For this the Schwinger–Dyson equation turns the change of the coupling into a term with φ⁴, and a moment inequality for one spin (`GS.site_mom`) shows that it outweighs the change of the mass.
So the critical coupling grows at most by the factor 1 + C s (`Flat.Jc_path`). The rest is scaling, the infrared bound and one-site estimates: m/8 ≤ J_c, and J_c |m| ≤ C l for m < 0, with m = 2 b.
Nothing is said about the two-point function above the critical coupling. For the check of these files see the end of the section on the effect of the wall.

The 13 files on the strict increase of the critical coupling, on the limit point by point, on constants common to all φ⁴ models and on the sphere for parameters that change with the spacing (from `StatementStrict.lean` to `TuneAll.lean`), and changes to the proofs in `CritPoint.lean`, `CritScale.lean` and `Tune.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the 16 new or changed files through leanchecker and the 3263 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms in every constant, and found that no older statement or definition had changed. It read the new statements, definitions and proofs, but not all of the earlier lemmas they use. No human expert has read any of it. The same session also checked the converted files (commit 573ac56): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 16 new or changed files through leanchecker and the 3274 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## The theorem of Aizenman and Duminil-Copin on flat space

`FlatResp.lean`, `FlatTest.lean`, `FlatIsing.lean` and `FlatPhi.lean` contain Theorem 1.2 of M. Aizenman and H. Duminil-Copin, *Marginal triviality of the
scaling limits of critical 4D Ising and φ⁴₄ models* (arXiv 1912.07973), at and below the critical coupling. At the critical coupling it is first proved conditionally on cited facts about the
two-point function; `CritPoint.lean`, `CritFin.lean` and `CritThm.lean` then prove these facts, so that **nothing about the models is assumed**.
`NearThm.lean` extends the result to every sequence of couplings 0 < J_n ≤ J_c, again with nothing assumed about the models.
The setting is the Euclidean lattice ℤ⁴, as in the original.

**Theorems without hypotheses on the models.** `Flat.Jc ρ` is the critical coupling: the supremum of all J with ∑_x ⟨φ_0 φ_x⟩ < ∞, for free boundary
conditions. It is positive and finite (`Jc_pos`, `bdd_ising`, `bdd_phi`).

| Statement | Ising | φ⁴, density ∝ exp(−l φ⁴ − ½ μ φ²), any fixed l > 0 and μ ∈ ℝ |
|---|---|---|
| At J = J_c every limit in law of (T_{f_1,L_n}, …, T_{f_k,L_n}), L_n → ∞, is a centred Gaussian vector | `Flat.ising_crit_gaussian` | `Flat.phi_crit_gaussian` |
| Such limits exist along every subsequence | `Flat.ising_crit_limits` | `Flat.phi_crit_limits` |
| For **every** sequence 0 < J_n ≤ J_c and every L_n → ∞, each limit in law of (T_{f_1,L_n}, …, T_{f_k,L_n}) is a centred Gaussian vector | `Flat.ising_near_gaussian` | `Flat.phi_near_gaussian` |
| The limits are not zero: for g = ∑ c_i f_i with g ≥ 0, and g ≥ 1 on [−1,1]⁴, the limit of T_g has variance at least 1 | `Flat.ising_near_nonzero`, `FlatTriviality.adc_ising_nonzero` | `Flat.phi_near_nonzero`, `FlatTriviality.adc_phi_nonzero` |
| Such limits exist along every subsequence | `Flat.ising_near_limits` | `Flat.phi_near_limits` |
| (C1) to (C6) hold at J = J_c | `Flat.facts_ising` | `Flat.facts_phi` |

The remaining hypotheses are those of the statement itself: f_i continuous with compact support, and the expectation is that of an infinite-volume state
with free boundary conditions, which exists (`Current.exists_state`, `Phi4.exists_state`).

**How couplings below J_c are treated.** W/S² ≤ ε for all spacings a ≤ a₀, with one a₀ for all couplings 0 < J ≤ J_c (`Flat.w_all`, there also for all φ⁴ laws at once). Fix ε, and take a large m that depends only on ε. If Y_r > ½ for all r ≤ 4m,
where Y_r is the sum of J⟨φ₀φ_x⟩ over the edges at the surface of a cube, the lower bound (C2) holds up to the distance m. G₀(v) + (c₂/J)(m + 1 + ∑\|v_i\|)⁻³ then satisfies (C1), (C2), (C5), (C6) at all distances with
uniform constants and is close to G₀ at distances much smaller than m (`NearExt.lean`), which is all that the improved tree bound uses (`Flat.near_w`). If Y_r ≤ ½
for some r ≤ 4m, J χ is bounded in terms of m, S is at most of order a², and the tree bound without improvement is enough (`Flat.far_w`).

**The conditional theorems.**

| Statement | In Lean | Hypotheses |
|---|---|---|
| Let L_n → ∞ and T_{f,L} = Σ_L^{−1/2} ∑_x f(x/L) σ_x, where Σ_L is the variance of the sum of the spins in the box Λ_L. If for continuous f_1, …, f_k of compact support the vectors (T_{f_i,L_n}) converge in law along a subsequence, then the limit is a centred Gaussian vector | `Flat.ising_gaussian` for Ising, `Flat.phi_gaussian` for φ⁴ with l > 0 and μ ∈ ℝ | `Facts`: (C1) to (C6) below, with common constants for all n |
| Such limits exist along every subsequence | `Flat.ising_limits`, `Flat.phi_limits` | The same |
| The response of the flat critical model: a² J ∑_y G₀(x−y) Ω(y)³ ≤ C S₀ Ω(x). So hypothesis (R) of the theorem on the sphere is not needed at t = 0 | `resp_flat` | (C3), (C4) and G₀ > 0 |

`Facts` is the list (C1) to (C6) of the table above, for the flat model: the infrared bound, the lower bound of order \|v\|⁻³, monotonicity up to a factor 4,
the sliding-scale infrared bound, the number of regular scales, and the growth of the bubble. In the original these are results of Section 5 and Lemma 6.3,
or cited there.

**Cited facts that are now proved.** These replace items of `Facts` by theorems.

| Statement | In Lean | Holds for |
|---|---|---|
| (C3), monotonicity (Messager and Miracle-Solé): G₀(w) ≤ G₀(v) if \|w\| ≥ 4\|v\| | `Flat.mono4_ising`, `Flat.mono4_phi` | Every coupling J |
| Reflection positivity of the two-point function for planes through sites, planes between sites, and diagonal planes | `Spin.rp_inf`, `Flat.fld_of` | Every even single-site law of the class used here |
| The Fourier transform of G₀ is nonnegative and decreasing in every \|p_i\|, and Ĝ₀(q/m) ≤ 32π² m² Ĝ₀(q) for \|q_i\| ≤ π/4 | `Flat.Fh_anti`, `Flat.Fh_scale` | Couplings with ∑_x G₀(x) < ∞ |
| (C4), the sliding-scale infrared bound, with an absolute constant (Theorem 5.6 of the original) | `Flat.Fld.slide`, `Flat.slide_of` | Couplings with ∑_x G₀(x) < ∞; at the critical coupling `Flat.slide_crit` |
| The inequality of Simon and Lieb in finite volume | `lieb_ising`, `lieb_phi` | Ising and φ⁴, all finite graphs |
| If ∑_{u ∈ Λ_r, v ∉ Λ_r} ⟨φ_0 φ_u⟩_{Λ_r} J_{uv} < 1 for some r, then ∑_x G₀(x) < ∞ | `Flat.sum_of_Y` | Laws with the inequality of Simon and Lieb |
| (C1), (C2) and J G₀(0) ≥ 1/8 at the critical coupling | `Flat.facts_crit`, `Flat.low_crit` | Ising and φ⁴ |
| The gradient estimate | `Flat.Mon.grad` | Every coupling with G₀ finite |
| (C5), the number of regular scales | `Flat.many_unif` | Every function with reflection positivity, (C1) to (C4); so at the critical coupling |
| (C6), the growth of the bubble (Lemma 6.3) | `Flat.grow_unif` | Every function with (C3) to (C5); so at the critical coupling |
| G₀(x) > 0 | `Flat.ising_pos`, `Flat.phi_pos` | Every coupling J > 0 |
| The critical coupling is finite: for Ising from (C4) and convexity, for φ⁴ by comparison with Ising spins ±T for small T | `Flat.bdd_ising`, `Flat.bdd_phi` | Ising and φ⁴ |

The proof of (C4) differs from the original in two points. The Fejér kernel replaces the Gaussian function, and the correction C/β in (5.24) is not needed,
because the Fourier transform at p + π(1,1,0,0) is at most that at p.

*Differences from the original.* The original lets the size of the box and L go to infinity together; here the infinite-volume state is taken first, and then L_n → ∞.
The original lets the parameters of the model change along the sequence; in the theorems without hypotheses above J_n may change, up to J_c, but l and μ are fixed. For φ⁴ this restriction is removed in `FlatTriviality.flat_seq`, see "φ⁴ models that change with the spacing" below. The original defines
the critical coupling by the correlation length; here J_c is the supremum of all J with ∑_x ⟨φ_0 φ_x⟩ < ∞. The two agree: this is now proved in `RealTime.Gap.ising_corrLen` and `RealTime.Gap.phi_corrLen`.
"Gaussian" allows variance zero in `Flat.ising_near_gaussian` and `Flat.phi_near_gaussian`; `Flat.ising_near_nonzero` and `Flat.phi_near_nonzero` show that the limits are not zero. The limits are joint laws of finitely many averages; a random field on ℝ⁴ is not constructed.
The original gives a rate, a power of log L, for L up to the correlation length; the theorems here are about limits only and give
no rate, but need no relation between L_n and J_n. In the mixing theorem
the far sources are averaged, as in the proof on the sphere; the original treats fixed sources. *Not in Lean:* the rate, the identification of the limit when l or μ varies along the
sequence, and Lorentz invariance of the theory in real time for couplings below J_c (sections below).

## Real time on flat space

**To check this claim, read the part "Real time" of `DSTriviality/Statement.lean`**, which uses only Mathlib. `FlatTriviality.RealTimeLimits` is proved for Ising spins
(`FlatTriviality.real_time_ising`) and for every φ⁴ model with l > 0 (`FlatTriviality.real_time_phi`), under the same assumptions as `FlatTriviality.LimitsGaussian`: fixed single-spin law, any
0 < J_n ≤ J_c, any L_n → ∞. There is no further hypothesis. This is the step of Osterwalder and Schrader from Euclidean to real time, for these limits.

| Statement | In Lean |
|---|---|
| Along a subsequence, the same for all test functions, the characteristic function of every smeared field T_{f,L} converges to exp(−C(f,f)/2) | `combine`, from `ising_char`, `phi_char` and `cov_lim` |
| C is invariant under **all translations** of ℝ⁴ and under the symmetries of the cube, reflection positive, and C(f,f) ≥ 1 if f ≥ 0 and f ≥ 1 on [−1,1]⁴ (`FlatTriviality.EuclidCov`) | `cov_lim` |
| For every such C there is a Hilbert space with a vacuum vector and a family E(z), Re z ≥ 0, of contractions, holomorphic for Re z > 0, unitary for z = it, which fixes the vacuum. It plays the role of exp(−zH) with H ≥ 0; the operator H itself is not constructed. Translations of space are unitary and commute with it (`FlatTriviality.RealTime`) | `OS.real_time` |
| No interaction: matrix elements of E(z) between the vectors of exp(iφ(f)) are those of coherent states over a one-particle space with its own positive-energy evolution | `OS.real_time` |
| The abstract step: a strongly continuous semigroup of symmetric contractions is exp(−tH) with H ≥ 0, and extends to complex time | `CSemi`, `CSemi.E_diff`, `CSemi.U_inner`, `half_unique` in `OSSemigroup.lean` |

**What is not proved here.** (At J = J_c, for most scales, counted logarithmically, the next two sections settle these points, except the joint spectrum on the full Hilbert space, unbounded field operators and higher Wightman functions.)

- Invariance of C under rotations, so also Lorentz invariance. Without it C need not be the covariance of a (generalised) free field, and the theorem of Osterwalder
  and Schrader in its usual form cannot be applied.
- That the theory in real time contains more than the vacuum. C is not zero, but C(θf, f) for f at positive times may be. For J_n = J fixed below J_c we expect
  white noise in the limit, and then the Hilbert space is one-dimensional.
- That the joint spectrum of energy and momentum lies in the forward light cone (only positive energy is shown), and locality, that fields at spacelike separation commute.
- That the vacuum is the only invariant vector, that the limit does not depend on the subsequence, and the existence of field operators or Wightman functions.
  The field enters through the vectors of exp(iφ(f)) with f continuous, of compact support and at positive times.

The seven files on real time were checked, before their conversion to the module system, by a second AI session, which had not written them: it built them, found only the three standard axioms
in every constant of the project, and passed all 1184 theorems then listed in `CheckAxioms.lean` through nanoda. It read the statements and definitions, not every proof.

## The critical coupling: the massless free field

**To check this claim, read `ChallengeMinkowski.lean`** or the part "The critical coupling" of `DSTriviality/Statement.lean`, which use only Mathlib. `FlatTriviality.CritFree` is proved for
Ising spins (`FlatTriviality.crit_free_ising`) and for every φ⁴ model with l > 0 (`FlatTriviality.crit_free_phi`), and `FlatTriviality.MasslessFree` is `FlatTriviality.massless_free`. Nothing is assumed about the models.

| Statement | In Lean |
|---|---|
| At J = J_c there is a set E of natural numbers of density zero, depending on the model, such that for every L_n → ∞ with ⌊log₂ L_n⌋ ∉ E the characteristic functions of all smeared fields T_{f,L_n} converge to exp(−C(f,f)/2), with C(f,g) = c∬ f(x) g(y)/\|x − y\|² dx dy and c fixed by the normalisation. No subsequence is taken. These are most scales counted logarithmically: one j ∈ E removes all L with 2^j ≤ L < 2^(j+1), so the density of the excluded integers L themselves need not be zero | `Flat.crit_free`, `FlatTriviality.CritFree` |
| C is invariant under **all rotations** and translations and reflection positive, and has the theory in real time of the previous section | `Flat.free_rot`, `Flat.free_euclid`, `FlatTriviality.massless_free` |
| C(f,g) > 0 for f, g ≥ 0 that are not zero. So C(θf, f) > 0 for such f at positive times, and the Hilbert space contains more than the vacuum | `Flat.free_pos` |
| For all large R, the lower bound J_c ∑_{\|x\| ≤ 4R} G₀(x) ≥ c R²/(1 + log R) at the critical coupling, an averaged form of the theorem of Duminil-Copin and Panis (arXiv:2404.05700). The infrared bound (C1) is an input of this theorem; it is supplied by `Flat.facts_crit` in `Flat.crit_free` | `Flat.low_log`, from `Flat.dcp_ising`, `Flat.dcp_phi` |

**The argument** uses a mechanism due to Qiu (arXiv:2611.35889, d = 3). For J < J_c let Ĝ be the Fourier transform of the two-point function and
θ(k) = 2(1 − cos k) Ĝ(k,0,0,0), which increases in k. By reflection positivity for the coordinate and the diagonal planes, 1/Ĝ is concave in suitable
variables (`Conc.lean`). At scales where θ varies slowly this forces Ĝ(p) ≈ θ/\|p\|² (`Profile.lean`, `ProfLim.lean`). Since θ(2^{-j}) is bounded, decreasing in j and at least c/(1 + j), it varies
slowly for all j outside a set of density zero (`BadScale.lean`, `CritScale.lean`).

**Point by point.** To check it, read `DSTriviality/StatementPoint.lean`, one page. On the same kind of scales the critical two-point function G₀ itself satisfies G₀(x_n)/G₀(L_n e₀) → 1/|u|² whenever x_n/L_n → u ≠ 0, for Ising spins (`FlatTriviality.point_ising`) and for every φ⁴ model with l > 0
(`FlatTriviality.point_phi`). This is part (a) of `thm:crit` on the scales of part (b), with G₀(L_n e₀) in place of the paper's ζ_a. Nothing is assumed about the models. The proof compares G₀(x) with averages over cubes nearer to the origin and farther away, by the inequalities of Messager and Miracle-Solé
(`Flat.Mon.shift`, `Flat.point_lim`), as in the paper. It says nothing about the size of L² G₀(L e₀).

**What is not proved here.** Anything about the scales in E, or about the size of c in terms of the lattice; the same for J_n < J_c; a rate. No random field (a measure on distributions on ℝ⁴) is constructed, and the infinite volume is taken before L_n → ∞. Lorentz invariance and the field in real time are in the next section.

The files on the critical coupling were checked, before their conversion, by a second AI session, which had not written them: it built them, found only the three standard axioms in every constant of
the project, and passed all 1435 theorems then listed in `CheckAxioms.lean` through nanoda. It read the statements and definitions, not every proof.

## The massless free field on Minkowski space

**To check this claim, read `ChallengeMinkowski.lean`** or the part "Minkowski space" of `DSTriviality/Statement.lean`, which use only Mathlib. `FlatTriviality.MinkowskiFree` is `FlatTriviality.minkowski_free`, without
hypotheses. It says that the theory in real time which belongs to the covariance C(x,y) = c/|x − y|² of the previous section is the free massless scalar field on Minkowski space. With `FlatTriviality.CritFree`
this is the limit at J = J_c, for most scales, counted logarithmically.

| Statement | In Lean |
|---|---|
| ∫ e^{−τ\|p\| + i x·p} d³p/2\|p\| = 2π/(τ² + \|x\|²) for Re τ > 0 | `Mink.cone_kern'` |
| The one-particle space reconstructed from C is L²(d³p/2\|p\|), with evolution exp(−z\|p\|); a test function f at positive times is the vector ∫ f(y) e^{−y₀\|p\| − i y·p} dy, up to a constant | `Mink.nk_inner`, `Mink.nk_dense`, `Mink.one_evolution` |
| d³p/2\|p\| is invariant under Lorentz transformations, and (U(a,Λ)ψ)(p) = e^{i(a₀\|p\| − a·p)} ψ(Λ⁻¹p) is a strongly continuous unitary representation of the Poincaré group (transformations that preserve the direction of time) | `Mink.cone_inv`, `Mink.U_mul`, `Mink.U_cont` |
| The vector of the field smeared with a real Schwartz function h on Minkowski space is ∫ h(x) e^{i(x₀\|p\| − x·p)} dx, up to the same constant; the two-point function is the limit ε → 0 of c/(\|x − y\|² − (x₀ − y₀ − iε)²) | `Mink.wv_cov`, `Mink.two_point` |
| The Hilbert space reconstructed from the Euclidean expectations of exp(iφ(f)), for real continuous f with compact support at positive times, is the Fock space over the one-particle space, with the same time evolution. The vector of exp(iφ(f)) is e^{−C(f,f)/2} e(i k_f), where k_f is the one-particle vector of f, in agreement with the field Φ below | `Mink.vf_rep`, `Mink.evolI`, `Mink.timeI` |
| The vacuum is invariant under the Poincaré group, is the only vector invariant under translations of space (up to factors), and is cyclic for the field | `Mink.vac_unique`, `Mink.Wey_cyclic`, `Mink.wv_dense` |
| The operators Φ(h) = exp(iφ(h)) are unitary, satisfy the commutation relations in the form of Weyl, transform covariantly under the Poincaré group, and commute for functions h, g with compact supports at spacelike separation | `Mink.Wey_mul`, `Mink.Gam_Wey`, `Mink.spacelike`, collected in `Mink.free_field` |

**The argument** is direct and does not use the general theorem of Osterwalder and Schrader. The Laplace transform of d³p/2|p| is 2π/(τ² − |w|²), a function of a Lorentz square; since it determines the
measure, the measure is invariant. The rest is the usual construction of a free field.

**What is not proved here.** The unbounded field operators φ(h) and their products are not constructed (by Stone's theorem φ(h) generates t ↦ Φ(t h)), so there are no Wightman functions of order higher than two;
they are fixed by the Gaussian vacuum expectations of Φ. That the joint spectrum of energy and momentum lies in the forward light cone is visible for one particle, where energy and momentum are |p| and p;
for the Fock space only positive energy is stated. The limitations of the previous section remain: nothing is said about the scales in E or about J_n < J_c.

The files on Lorentz invariance were checked, before their conversion, by a second AI session, which had not written them. It rebuilt the project, found only the three standard axioms in every constant, and passed all
1763 theorems then listed in `CheckAxioms.lean` through nanoda. It read the statements, the definitions and the final derivation, not every proof. It found one mismatch in an earlier form of the statement, corrected
with a short proof that it had supplied (`Mink.fockI`, `Mink.evolI`, `Mink.timeI`); for these three lemmas the only independent check is the one by machine.

## The sphere at the critical coupling: the free field with M² = 2H²

On Euclidean de Sitter space (the four-sphere), one lattice version of φ⁴ and of the Ising model, at critical coupling and with the conformal mass M² = 2H², has the free field as its
continuum limit on most length scales, counted logarithmically. This is the flat result carried to the sphere; it says nothing about other masses, light fields, the broken phase or real time in de Sitter space.

**To check this claim, read `DSTriviality/StatementSphere.lean`**, two pages that use only Mathlib and `Statement.lean`. `FlatTriviality.SphereFree` is proved for
Ising spins (`FlatTriviality.sphere_free_ising`) and for every φ⁴ model with l > 0 (`FlatTriviality.sphere_free_phi`), and `FlatTriviality.ConformalField` is `FlatTriviality.conformal_field`. Nothing is assumed about the models.

| Statement | In Lean |
|---|---|
| Zero offset, J = J_c, fixed parameters. There is a set E of density zero, depending on the model, such that for all real spacings a_n → 0 with ⌊log₂⌊1/a_n⌋⌋ ∉ E and every continuous h on S⁴, the average of the sphere's field against h, divided by the standard deviation of the average over the whole sphere, converges in law to a centred Gaussian with variance C(h,h). No subsequence is taken | `S4.ising_sph`, `S4.phi_sph`, `FlatTriviality.SphereFree` |
| C(f,g) = c∬ f(p) g(q) 𝒢(p,q) over S⁴ × S⁴ with 𝒢(p,q) = 1/(4π²\|p − q\|²) and the distance in ℝ⁵; c is fixed by C(1,1) = 1 | `S4.sph_lim`, `S4.chart_cov` |
| 𝒢 inverts −Δ + 2 on the unit sphere, in the sense G(−Δ + 2)F = F: ∫ 𝒢(p,q) (−ΔF + 2F)(p) dp = F(q) for F of class C². So C is the covariance of the free field with M² = 2H², up to the normalisation | `S4.green_all` |
| C is invariant under all rotations and reflections of the sphere | `S4.sphCov_turn` |

**The lattice model is a definition.** Its spacing on the sphere is a·Ω(y), which varies from point to point, and the bare mass is critical in these local units. The lattice model itself is the flat
critical model, and the sphere enters through the change of variables φ_sphere = φ/Ω. For Ising the spins ±1 are φ, not φ_sphere. Other lattices on the sphere are not covered.

**The argument.** In stereographic coordinates y the averages are sums ∑ Ω³ h φ over aℤ⁴ with Ω = 2/(1 + \|y\|²). They are Gaussian in the limit by the theorems of the previous sections at t = 0.
For their variances the region \|y\| ≤ R is the flat theorem `Flat.crit_free`, and the rest is small uniformly in a by (R) for the flat model (`DSTriviality.Current.resp_flat`). The identities
Ω(x)Ω(y)\|x − y\|² = \|p − q\|² and dp = Ω⁴dy carry the limit to the sphere (`S4.st_dist`, `S4.st_map`). The equation for 𝒢 follows from Δ(ΩF) = Ω³(Δ_S F − 2F) (`S4.lap_chart`) and an
integration by parts in the chart whose origin is opposite to q.

**Offsets that vanish** (the case t > 0 of the theorem labelled `thm:dSconf` in the [source of the paper](triviality_paper.tex)). Let the bare mass be M² = 2 − t_n with t_n ≥ 0 and t_n S₀ → 0, where S₀ is the second moment of the average over the whole sphere in the critical flat model, for the field √J φ/a. Then the
limit is the same free field, on the same kind of scales, and the variance of the total average divided by its value at t = 0 tends to one. Nothing is assumed about the models. S₀ is bounded, so t_n → 0 is enough.
To check it, read `DSTriviality/StatementSphere3.lean`, one page. `FlatTriviality.SphereNear` is proved for φ⁴ with the mass in a site term (`FlatTriviality.near_phi_site`) or in the bonds (`FlatTriviality.near_phi_bond`), and for Ising spins with the mass in the bonds
(`FlatTriviality.near_ising`). It includes the existence of the states and the bound on S₀. The proof is `Flat.SP_close`: S ≤ S₀(1 + C t S₀), from G ≤ G₀ + G₀vG and (R). In the paper the condition is written with ζ_a. In Lean it is S₀; that the two are
comparable is a lemma of the paper and is not used.

**What is not proved here.** Anything about the scales in E. The limit for a fixed offset t ≠ 0, so also other masses. The normalisation is the variance of the total average, and its size is not identified:
before this normalisation the two-point function may carry a factor that tends to zero. The theory in real time is in the section "De Sitter and anti-de Sitter space in real time".
For φ⁴ the sum over the lattice in `sphField` converges for almost every field (`Phi4.good_ae`); this is not part of `SphereFree`.

The sphere files were checked, before their conversion, by a second AI session, which had not written them; it also passed all 1568 theorems then listed in `CheckAxioms.lean` through nanoda.

The files on small offsets on the sphere, on the choice of the offset and on uniqueness of the covariance were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the five files through leanchecker and the 2923 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions and most of the proofs. No human expert has read any of it. The same session also checked the converted files (commit 7f40357): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the five new files through leanchecker and the 2934 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## The critical coupling for φ⁴ models that change with the scale

The sections above on the critical coupling fix the single-spin law. Here the parameters l_n > 0 and b_n of the density exp(−l_n s⁴ − b_n s²) may change with the scale in any way, and J_n is the critical coupling of the model with these parameters.

**To check this claim, read `DSTriviality/StatementCritSeq.lean`**, one page that uses the definitions of `Statement.lean`, `StatementPoint.lean`, `StatementSphere.lean`, `StatementSphere2.lean` and `StatementSphere3.lean`, and the type of `FlatTriviality.crit_free_seq : CritFreeSeq`.

| Statement | In Lean |
|---|---|
| Each model (l, b) has a set E of exceptional scales, counted by ⌊log₂⌋, with at most C(1 + log N)³ elements below N. C is the same for all models | first item |
| Below every spacing a ≤ 1 there is a spacing a′ outside E with log(a/a′) ≤ C(1 + log(1 + log(1/a)))³ | second item |
| Flat space: if for every n the scale L_n is not in the set of the n-th model, and L_n → ∞, then the smeared fields converge in law to the massless free field, and g_n(x_n)/g_n(L_n e₀) → 1/\|u\|² if x_n/L_n → u ≠ 0, for the critical two-point functions g_n | `FlatTriviality.CritFlat` |
| Sphere: for spacings a_n → 0 outside the sets and bare masses 2 − t_n with t_n ≥ 0 and t_n S₀ → 0, the averages converge in law to the free field with M² = 2. This holds for the mass in a site term and in the bonds. S₀ is bounded by C, so t_n → 0 is enough | `FlatTriviality.CritSphere` |

There is no further hypothesis. **The set of exceptional scales depends on the model, so for a given sequence of models every scale may be exceptional.** This is not a statement about most scales of a given sequence.

**The argument** is that for a fixed law, with constants that do not depend on the law. (i) The function θ of the two-point function, which measures its strength at a scale, satisfies c/(1 + j) ≤ J_c θ(2^(−j)) ≤ C with c and C the same for all laws (`Flat.crit_theta_unif`). (ii) So log θ can change by a fixed amount only at few scales (`Flat.bad_card`).
(iii) At the other scales the block averages converge to those of the free field (`Flat.crit_blocks_seq`). (iv) The Gaussian part was already known for changing laws; the response to t is bounded with one constant (`Flat.phi_seq_S0`).

**What is not proved here.** The set E depends on the model. For a given sequence of models and scales all scales may be exceptional, and then only the second item applies. Nothing is said about the scales in E, about t_n S₀ that does not tend to 0, or about a rate. Ising spins are one law and are covered by the sections above.

The six files of this section (from `BadUnif.lean` to `BridgeCritSeq.lean`), and a more general form of a theorem in `PointLim.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the six new files and `PointLim.lean` through leanchecker and the 4823 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. It read `StatementCritSeq.lean` and `BridgeCritSeq.lean` in full, but not the other proofs. After the conversion (commit 9ff4e19) the same session compared the seven files with the checked ones, rebuilt the project, passed the seven files through leanchecker and the 4834 theorems listed in `CheckAxioms.lean` through nanoda, and found no difference in content and only the three standard axioms.

## The sphere with bare mass² at or above 2

This is the theorem "Masses at or above the conformally coupled value" of the [paper](triviality_paper.pdf), for a fixed single-spin law. On the lattice of the section "The sphere at the critical coupling" let the bare mass be M_b² ≥ 2. All limits of the averages over the sphere are Gaussian, and they are not zero if M_b² ≤ 2 + T. The single-spin law is fixed, J is its critical
coupling, and nothing is assumed about the models.

**To check this claim, read `DSTriviality/StatementSphere2.lean`**, two pages that use only the definitions of `StatementSphere.lean` and `StatementAdS.lean`. `FlatTriviality.Heavy` is proved for φ⁴ with l > 0 with the mass in a
site term (`FlatTriviality.heavy_phi_site`) and in the couplings (`FlatTriviality.heavy_phi_bond`), and for Ising spins with the mass in the couplings (`FlatTriviality.heavy_ising`).

| Statement | In Lean |
|---|---|
| (a) For every sequence a_n → 0, every sequence M_b(a_n)² ≥ 2 and all infinite-volume states: every limit in law of S₀^{−1/2}(Φ(h₁), …, Φ(h_k)), with h_i continuous on S⁴, is a centred Gaussian vector, possibly degenerate. S₀ is the variance of Φ(1) in the flat critical model | `FlatTriviality.HeavyGauss` |
| Without a limit: the variances are bounded, and E exp(iΦ(h)/√S₀) − exp(−Var/2) → 0 | `FlatTriviality.HeavyNear` |
| The states exist, the sums over the lattice converge almost surely and in L², and limits exist along subsequences | `FlatTriviality.HeavyExist` |
| (b) If M_b² ≤ 2 + T and h ≥ 0, h ≠ 0, then Var Φ(h) ≥ c S₀ for all a ≤ a₀; c and a₀ depend on the law, h and T only | `FlatTriviality.HeavyLow` |
| Φ(h) divided by its own standard deviation converges to a standard normal variable, and the limits in (a) are not zero for h ≥ 0, h ≠ 0 | `FlatTriviality.HeavyNormal`, `FlatTriviality.HeavyNonzero` |

**The argument.** (a) is that of the paper: the comparison with the flat critical model of the section on anti-de Sitter space, and W₀ = o(S₀²) for the flat model at t = 0. The sums over the infinite lattice are
first cut off at a cube that depends on a, with an error that tends to zero in L² (`Dom.tail_core`). For (b) the paper takes a derivative in the mass and uses the inequality of Lebowitz. Here the bound for part of the lattice from the
anti-de Sitter files (`Dom.low_state`) is used again, with a lattice plane at a distance of order one from the support of h; it uses a reflection inequality, which the proof in the paper does not need.

**Laws that change with a.** The table is for one fixed law. For φ⁴ the parameters l_n > 0 and b_n may also change with a_n in any way, with J_n the critical coupling of the model with these parameters: (a) and (b) hold for all these
sequences (`FlatTriviality.heavy_seq_site`, `FlatTriviality.heavy_seq_bond`), and the lower bound in (b) holds with c and a₀ that depend on h and T only, the same for all critical φ⁴ models (`FlatTriviality.heavy_low_site`, `FlatTriviality.heavy_low_bond`). The
statements are on one page, `DSTriviality/StatementSphereAll.lean`. The proof is the same, with the constants common to all models.

**What is not proved here.** Nothing is said about M_b² < 2, about limits that are not zero for unbounded M_b², or about the covariance, the symmetries
or the mass of the limits. M_b² is the parameter in the lattice action.

The files of this section were checked, before their conversion to the module system, by a second AI session, which had not written them. It rebuilt the project, passed the new files through leanchecker and the 2015 theorems then listed in `CheckAxioms.lean` through nanoda, compared the statements and definitions with the paper, and followed the main steps of the proofs. It did not read every proof, and no human expert has read any of it. That session also checked the converted files (commit 7f66907): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new files through leanchecker and the 2026 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Light fields on the sphere at vanishing coupling: the law of the average (part of Theorem `thm:light` of `triviality_paper.tex`)

On the sphere of radius one, a field with bare mass² near 0 is light. Its average over the sphere is not Gaussian, even when the coupling tends to zero. **This says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereLight.lean`**, two pages that use the definitions of `StatementSphere2.lean`, and the types of `FlatTriviality.light_mean : LightMean` and `FlatTriviality.light_exist : LightExist`.

The models are φ⁴ models on aℤ⁴ in stereographic coordinates, with the critical nearest-neighbour coupling J of flat space, and λ = 4l/J². The regions Λ_n are finite, lie in cubes [−N_n, N_n]⁴, and contain every fixed ball of the chart in the end. The condition on the coupling is λ(1 + log(1 + N))^(3/2) → 0. (Until 25 December 2026 it was λ log² → 0, here and in the four sections below. That is the stronger condition; `FlatTriviality.SeqLight.of_sq` and `FlatTriviality.SeqInf.of_sq` show that it implies the present one.)
Y = λ^¼ V⁻¹∫χ is the rescaled average of the field over Λ_n.

| Statement | In Lean |
|---|---|
| For every real κ there are bare masses M²_n → 0 for which the law of Y converges to the density ∝ exp(−V(y⁴/4 + κy²/2)), V = 8π²/3, and ⟨Y²⟩ is equal to the second moment of this density for all large n. If M²_n is raised by θ√λ, for any real θ, then κ is replaced by κ + θ. Convergence holds for all continuous observables of exponential growth, so for all moments | `FlatTriviality.LightMean`, second part, no further hypothesis |
| Every positive number is the second moment of exactly one of these densities | `FlatTriviality.LightMean`, first part |
| Such sequences of models exist for all spacings a_n → 0 and all cubes with a_n N_n → ∞ | `FlatTriviality.LightExist` |

**The argument** is the one of Theorem 6 of the draft `ds_triviality.tex` (`quartic_law`, first table above), whose hypotheses are all proved here for the sphere. (i) At the critical coupling and small λ log^(3/2), the flat two-point function is close to 1/(4π²|x|²), point by point (`DSTriviality.Mom.flat_pt3`) and smeared, also in finite regions (`FlatTriviality.flat_cmp3`, `FlatTriviality.flat_gen3`).
(ii) So the constant function is almost an eigenfunction of the two-point function on the sphere, and the other modes have a gap (`FlatTriviality.gap_fin`, `FlatTriviality.ok_ev`). (iii) \|U₄\| does not increase when masses are raised (`DSTriviality.PhiFour.cjn`). This was the last open hypothesis of the older theorem, and it follows from the monotonicity in the couplings that was already in Lean.

**What is not proved here.** Anything at a fixed coupling, or for couplings that vanish like 1/log^(3/2) or more slowly, or for Ising spins. (Two later sections treat the average for couplings that vanish faster than 1/log.) The regions in this section are finite, with free boundary conditions; regions of any size and the infinite lattice are treated in the sections after the next one. The paper takes the lowest mode u of the lattice, and here it is the plain average; the last of those sections on the condition λ log^(3/2) → 0 has the form of the paper.
The other modes of the field are in the next section. The masses M²_n are not computed: only M²_n → 0 is proved. There is no rate.

The 11 files of this section (from `RiemG.lean` to `BridgeLight.lean`) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the new files through leanchecker and the 4093 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. It read the statement, the definitions it uses, and the proofs in `Cjn.lean`, `SphLight.lean` and `BridgeLight.lean`, but not the other proofs. The same session also checked the converted files (commit a487a04): it rebuilt the project, compared the 11 new files with the earlier version, found only the three standard axioms, passed the 11 files through leanchecker and the 4104 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Light fields on the sphere at vanishing coupling: the other modes (part (b) of Theorem `thm:light`, on finite regions)

The setting, the regions, the coupling (λ log^(3/2) → 0) and Y are those of the last section. **Again this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereModes.lean`**, two pages that use the definitions of `StatementSphereLight.lean`, and the type of `FlatTriviality.light_modes : LightModes`.

G₀ is the two-point function of the field χ on the region in the critical flat model (M² = 2). The lowest mode u is a non-negative eigenfunction of G₀ for its largest eigenvalue, with ∫u² = V. Φ̃ = V⁻¹∫uχ is its amplitude, and ψ(f) = ∫f(χ − Φ̃u).

| Statement | In Lean |
|---|---|
| The lowest mode exists for all large n, and ∫(u − 1)² → 0 | `FlatTriviality.LightModes`, first line |
| For every real κ there are bare masses M²_n → 0, with ⟨Y²⟩ as in the last section, such that for all real θ, s and c, all F of class C³ on ℝ⁵ and f = −ΔF + c on the sphere, at bare mass² M²_n + θ√λ: ⟨exp(isY + iψ(f))⟩ → E exp(isY_∞) · exp(−½∫F(−ΔF)). Here Y_∞ has the density ∝ exp(−V(y⁴/4 + (κ + θ)y²/2)) | `FlatTriviality.LightModes`, second part, no further hypothesis |

The functions f form a linear space, so this is the joint characteristic function of Y and ψ(f₁), …, ψ(f_k). In the limit the average has the quartic law, the other modes are Gaussian with covariance (−Δ)⁻¹ on functions of mean zero, and the two are independent.

**The argument** is close to the one in the paper, on finite regions. (i) The lowest mode exists by compactness, and the other modes have a gap (`DSTriviality.Light1.Low.mode`, `DSTriviality.Light1.Low.inv`). (ii) A mass β that is added to all modes but the lowest changes the law little, if β → 0 slowly (`DSTriviality.Light1.Bs.keep`, `DSTriviality.Light1.Bs.near`). This writes the law as a
mixture over an external field in the direction of u (`DSTriviality.Light1.Bs.mix`). (iii) In such a field the ψ(f) are almost Gaussian, with a mean and a variance that do not depend on the field in the limit. This uses the field equation for the mean in a source of any sign (`DSTriviality.Urs.defect`), and the gap (`DSTriviality.Light1.Bs.cond`). (iv) So the joint law factorises in the limit (`DSTriviality.Light1.Sq.joint`, `DSTriviality.Light1.Sq.full`).
(v) The covariance follows from G₀(−Δ + 2)F → F in L¹ (`FlatTriviality.eq_ev`).

**What is not proved here.** All that the last section leaves out: a fixed coupling, couplings that vanish like 1/log^(3/2) or more slowly, Ising spins, the masses M²_n, a rate. The infinite lattice is treated in the next section. u may not be replaced by 1 in ψ, because Φ̃ is multiplied by a number that grows.
That every smooth function on the sphere has the form −ΔF + c is standard and is not proved here.

**u → 1 uniformly.** `FlatTriviality.low_unif : LowUnif` (`DSTriviality/StatementSphereLow.lean`, one page) proves the rest of what the paper says about u, in the same setting and with no open hypothesis: for all sequences of lowest modes, u → 1 uniformly on compact subsets of the chart, ∫(u − 1)² → 0, and the largest eigenvalue tends to ½.
The proof: ∫G₀(x,·) → ½ uniformly on compact sets, u is bounded and u → 1 in L¹, and ∫G₀(x,·)^(3/2) is bounded, so G₀u = θu gives the claim at every point. Nothing is said about u near the south pole, except in L².

The two files `StatementSphereLow.lean` and `BridgeLow.lean`, and a change to a proof in `LowMode.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the two new files and `LowMode.lean` through leanchecker and the 4304 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, found that no older statement had changed, and read both new files in full. The same session also checked the converted files (commit d4d2f87): it rebuilt the project, compared the two new files and `LowMode.lean` with the earlier version, found only the three standard axioms, passed these three files through leanchecker and the 4315 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The 13 files of this section (from `SrcWalk.lean` to `BridgeModes.lean`), and an addition to `RefSph.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the 13 new files and `RefSph.lean` through leanchecker and the 4301 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. It read the statement, the definitions it uses, and the last part of `BridgeModes.lean`, but not the other proofs. The same session also checked the converted files (commit 34babad): it rebuilt the project, compared the 13 new files and `RefSph.lean` with the earlier version, found only the three standard axioms, passed these 14 files through leanchecker and the 4312 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Light fields on the sphere in regions of any size, and on the infinite lattice (Theorem `thm:light` of `triviality_paper.tex`)

The two sections above treat finite regions whose size enters the hypothesis on the coupling. Here the hypothesis is only on the spacing, and the regions may be as large as one likes. **This says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereInf.lean`**, two pages that use the definitions of `StatementSphereModes.lean` and `StatementSphereLight.lean`, and the types of `FlatTriviality.light_inf : LightInf` and `FlatTriviality.inf_exist : InfExist`.

| Statement | Where |
|---|---|
| Take critical φ⁴ models with a_n → 0 and (l_n/J_n²)(1 + log(1 + 1/a_n))^(3/2) → 0. There are cubes of size N_n with a_n N_n → ∞, and their lowest modes u_n, extended by zero, with ∫(u_n − 1)² → 0 over the cube | `FlatTriviality.SeqInf`, `FlatTriviality.LowCube` |
| For every real κ there are bare masses M²_n → 0 such that for all real θ, at bare mass² M²_n + θ√λ, the average of f(Y) converges to its value for the quartic law with κ + θ, for all continuous f of exponential growth, **uniformly in all finite regions that contain the cube** | `FlatTriviality.LightInf`, first part |
| In the same sense ⟨cos(sY + ψ(f))⟩ → E cos(sY) · exp(−½∫F(−ΔF)) for f = −ΔF + c, and ⟨sin(sY + ψ(f))⟩ = 0 | second part |
| For all large n the averages ⟨cos(sY + ψ(f))⟩ have a limit when the region grows to ℤ⁴, along all finite regions ordered by inclusion, and the limits converge to the same values as n → ∞ | last part |
| Such sequences exist for all spacings a_n → 0 | `FlatTriviality.InfExist` |

**The argument** uses the theorems on finite regions for a cube, and bounds what changes when the region grows. (i) The couplings between the cube and the rest are switched on along a line. The GHS inequality bounds the growth of ⟨exp ∫χ⟩ along it (`DSTriviality.PhiFour.exp_grow`), and Griffiths' inequality for power series
bounds the change of ⟨cos⟩ by the change of ⟨exp⟩ (`DSTriviality.PhiFour.trig_mono`). (ii) The susceptibility at a point is bounded by a constant times 1 + ⟨(∫χ)²⟩, without a logarithm of the size of the region, because the sum of G₀^{3/2} is bounded (`DSTriviality.PhiFour.sup_g`). The couplings that are switched on sum to at most a constant times 1/(a²N). (iii) So the change is small
when N is large compared with ⟨exp(q∫χ)⟩/(λa²). For the average alone this is a power of 1/a and 1/λ. For the other modes q∫χ is of the order λ^{−1/4}Y, and log⟨exp(q∫χ)⟩ could be of the order λ^{−1/2}, which is just too large. It is smaller, because log⟨exp(tY)⟩/t² decreases in t (`DSTriviality.PhiFour.grow_sq`, from the GHS inequality) and tends to zero for the quartic law
(`FlatTriviality.quart_grow`). A first cube gives this bound uniformly in the region, and the bound determines the second cube, which is the one of the theorem.

**What is not proved here.** A fixed coupling, couplings that vanish like 1/log^(3/2) or more slowly, Ising spins, the masses M²_n, a rate. In this statement u_n is the lowest mode of the cube; the next section has the one of the infinite lattice. The size of the cube is not given in the statement. For the infinite lattice the limits are stated for the characteristic functions; for the other
test functions of Y the statement is the uniform one, for all finite regions that contain the cube.

The 11 files of this section (from `RegionGks.lean` to `BridgeInfFinal.lean`) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the 11 new files through leanchecker and the 4462 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. It read `StatementSphereInf.lean`, `BridgeInf.lean` and `BridgeInfFinal.lean` in full and the statements of the main steps in `BridgeInfMain.lean`, but not the other proofs. The same session also checked the converted files (commit 41d3a21): it rebuilt the project, compared the 11 new files with the earlier version, found only the three standard axioms, passed the 11 files through leanchecker and the 4473 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Light fields on the infinite lattice, with its own lowest mode and the exact second moment (Theorem `thm:light` of `triviality_paper.tex`)

The section above compares the infinite lattice with a cube. Here both quantities that referred to the cube are replaced by the ones of ℤ⁴. **The coupling still tends to zero, and this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereFull.lean`** (one page; it uses the definitions of `StatementSphereExact.lean`, `StatementSphereInf.lean`, `StatementSphereModes.lean` and `StatementSphereLight.lean`), and the type of `FlatTriviality.light_full : LightFull`.

| Statement | Where |
|---|---|
| Take critical φ⁴ models with a_n → 0 and (l_n/J_n²)(1 + log(1 + 1/a_n))^(3/2) → 0. For all large n the critical two-point functions of finite regions converge to the one of ℤ⁴, along all finite regions ordered by inclusion, and the operator on ℤ⁴ with this kernel has a lowest mode: u_n ≥ 0, an eigenfunction, ∫u_n² = V over the whole lattice, with an eigenvalue τ_n that bounds the quadratic form on all functions of finite support | `FlatTriviality.IsLowInf` |
| τ_n → 1/2, and ∫(u_n − 1)² → 0 over the whole lattice | `FlatTriviality.LightFull`, first part |
| For every real κ there are bare masses M²_n → 0 such that, for all large n, ⟨Y²⟩ in finite regions converges, as the region grows to ℤ⁴, to a number that is **exactly** the second moment of the quartic law | second part |
| With these masses and these u_n: all statements of the section above, that is the laws of Y and of the pair (Y, ψ(f)) at bare mass² M²_n + θ√λ, uniformly in all finite regions that contain a cube, and for the limits on ℤ⁴ | last part |

The same without the lowest mode of ℤ⁴, only with the exact second moment, is `FlatTriviality.light_exact : LightExact`.

**The argument.** (i) The second moment S(M²) = ⟨(∫χ)²⟩ increases with the region, and 1/(1 + S) is Lipschitz in M² with a constant that does not depend on the region (`FlatTriviality.mass_lip`, from Lebowitz' inequality and the bound on the susceptibility at a point). So the limit on ℤ⁴ is continuous in the mass and takes the exact value somewhere (`FlatTriviality.exact_mass`).
Since S is monotone and the law is known at M²_n ± ε√λ, the new mass differs from the old one by o(√λ), and this does not change the law (`FlatTriviality.law_near`). (ii) The two-point functions of a cube and of a larger region differ in L¹ by at most a constant times 1/(a²N) (`FlatTriviality.lk_facts`). With the spectral gap in the cube (`FlatTriviality.gap_seq`) the lowest modes of the cube and of every larger cube
are close in L¹, with an error that is small compared with λ (`FlatTriviality.close_core`). (iii) The modes of the larger cubes are bounded, so a subsequence converges at each site; the limit is a lowest mode of ℤ⁴ (`FlatTriviality.lowInf_ex`). (iv) The characteristic functions change little when u changes little in L¹, uniformly in the region (`FlatTriviality.mode_move`).

**What is not proved here.** That ℤ⁴ has only one lowest mode for each n: the theorem gives one with these properties. That u_n → 1 uniformly on compact subsets of the chart; for the lowest modes of finite regions this is `FlatTriviality.low_unif`. The paper forms Y with the lowest mode, and here it is the plain average, so the exact second moment is that of the plain average. The next section treats the last two points. A fixed coupling, couplings that vanish like 1/log^(3/2) or more slowly, Ising spins, the values of M²_n, a rate. For the infinite lattice the limits are stated for ⟨Y²⟩ and the characteristic functions; for the other test functions of Y the statement is the uniform one.

The seven new files of this section (from `RegionMass.lean` to `BridgeFull.lean`), and changes to `RegionSph.lean`, `BridgeInf.lean`, `BridgeInfModes.lean`, `BridgeInfMain.lean`, `BridgeInfFinal.lean` and `BridgeModes.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the seven new files and the six changed ones through leanchecker and the 4501 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no main theorem had changed; only two internal lemmas and one internal structure have a new form. It read `StatementSphereExact.lean`, `StatementSphereFull.lean` and `BridgeFull.lean` in full, but not all of the other proofs. The same session also checked the converted files (commit a6675a2): it rebuilt the project, compared the seven new files and the six changed ones with the earlier version, found only the three standard axioms, passed these 13 files through leanchecker and the 4512 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Light fields on the sphere as in the paper, with the lowest mode in the average (Theorem `thm:light` of `triviality_paper.tex`)

In the sections above Y is the plain average of the field. In the paper it is the amplitude of the lowest mode u of ℤ⁴, Y = λ^(1/4) V⁻¹∫uχ. Here the theorem is stated in that form. **The coupling still tends to zero, and this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSpherePaper.lean`** (one page; it uses the definitions of `StatementSphereFull.lean` and of the files named there), and the type of `FlatTriviality.light_paper : LightPaper`.

| Part of the theorem | In Lean, for critical φ⁴ models with a_n → 0 and (l_n/J_n²)(1 + log(1 + 1/a_n))^(3/2) → 0 |
|---|---|
| (a) | For every real κ there are bare masses M²_n → 0 for which ⟨Y²⟩ on ℤ⁴ is, for all large n, exactly the second moment of the density ∝ exp(−V(y⁴/4 + κy²/2)). Every ς > 0 is this second moment for exactly one κ (first part of `FlatTriviality.LightMean`) |
| (b) | u_n → 1 in L² over the whole lattice, and uniformly on compact subsets of the chart. For the masses in (a) the characteristic functions of sY + ψ(f), for all real s and all f = −ΔF + c with F three times continuously differentiable, converge to exp(−½∫F(−ΔF)) times the one of the quartic law, uniformly in all finite regions that contain a cube, and for the limits on ℤ⁴, which exist (`FlatTriviality.LawU`) |
| (c) | There are numbers c_n that do not depend on κ, with c_n√λ → 0, such that the laws in (b) hold at bare mass² (c_n + κ)√λ |

**The argument.** (i) On the infinite lattice the rows of the critical two-point function are close to ½ on compact sets, because this holds in all large regions with the same constants, and u_n − 1 is small in L¹; so the eigenvalue equation gives the uniform convergence (`FlatTriviality.lowInf_unif`).
(ii) The two averages differ by λ^(1/4) V⁻¹∫(u_n − 1)χ, whose second moment tends to zero uniformly in the region (`FlatTriviality.close_seq`). (iii) Since 0 ≤ u_n ≤ U, the increments of ⟨(∫u_nχ)²⟩ in the mass are at most U² times those of ⟨(∫χ)²⟩. So this moment on ℤ⁴ is continuous in the mass, and takes the exact value (`FlatTriviality.exact_massW`).

**What is not proved here.** That ℤ⁴ has only one lowest mode. That every smooth function on the sphere has the form −ΔF + c, and that the convergence of these characteristic functions is the convergence in law of (Y, ψ(f₁), …, ψ(f_k)); both are standard. A fixed coupling, couplings that vanish like 1/log^(3/2) or more slowly, Ising spins, the values of c_n, a rate.

The check of these files is described at the end of the section "One logarithm, with the lowest mode in the average".

## Light fields on the sphere: the law of the average with one logarithm (Theorem `thm:lightlog` of `triviality_paper.tex`, on finite regions that grow slowly)

The law of the average holds under a weaker condition on the coupling, λ log(1/a) → 0 in place of λ log^(3/2) → 0. **The bare coupling still tends to zero, and this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereLog.lean`**, one page that uses the definitions of `StatementSphereLight.lean`, and the types of `FlatTriviality.light_log : LightLog` and `FlatTriviality.log_exist : LogExist`.

| Statement | In Lean |
|---|---|
| Take critical φ⁴ models with a_n → 0 and (l_n/J_n²)(1 + log(1 + 1/a_n)) → 0. There are radii T_n → ∞ such that the following holds for all finite regions Λ_n that lie in the ball \|ax\| ≤ T_n of the chart (maximum norm) and exhaust the sphere. For every real κ there are bare masses M²_n for which ⟨Y²⟩ is equal to the second moment of the density ∝ exp(−V(y⁴/4 + κy²/2)) for all large n and Y converges in law to this density. If M²_n is raised by θ√λ, for any real θ, then κ is replaced by κ + θ | `FlatTriviality.LightLog`, no further hypothesis |
| Such sequences of models exist for all a_n → 0 and all prescribed values q_n = l_n/J_n² with q_n(1 + log(1 + 1/a_n)) → 0. Among them are sequences with q_n log²(1/a_n) → ∞ | `FlatTriviality.LogExist` |

**The argument** differs from the paper. (i) The exit kernel of a cube of size r has mass 1 + O(κ log r), κ = l/J², with one logarithm (`ph_bound1`). (ii) Let ζ be the ratio of the sum of the two-point function over a cube of size ⌊ρ/a⌋ to its value for the free field. Up to universal constants the two-point function at the scale 1/a is ζ/\|x\|²,
and at shorter distances it is larger by at most the factor (1/(a\|x\|))^(1/3) (`prof`). (iii) So the two-point function divided by ζ is close to the free one after rescaling (`FlatTriviality.cmpZ`). It is not needed that ζ varies slowly with the scale, which is how the paper argues, because ζ may depend on n in any way. (iv) The field divided by √ζ, with the coupling λζ²,
satisfies the hypotheses of the quartic law (`FlatTriviality.ok_evZ`), and Y does not change under this rescaling (`FlatTriviality.avg_lightZ`).

**What is not proved here.** The radii T_n come from a diagonal argument. They depend on the models and are not computed, and regions that grow faster and the infinite lattice are treated in the next section. It is not proved that M²_n → 0 or that ζ → 1. Nothing is said about the other modes, a fixed coupling, Ising spins, or a rate.

The eight files of this section (from `LayerSum.lean` to `BridgeLog.lean`) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the eight new files through leanchecker and the 4351 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. It read `StatementSphereLog.lean` and `BridgeLog.lean` in full and the statements of the main steps, but not the other proofs. The same session also checked the converted files (commit 3f68467): it rebuilt the project, compared the eight new files with the earlier version, found only the three standard axioms, passed the eight files through leanchecker and the 4362 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## The law of the average with one logarithm in regions of any size, and on the infinite lattice (Theorem `thm:lightlog` of `triviality_paper.tex`)

The section above needs regions that grow slowly. Here there is no upper limit on the region. **The bare coupling still tends to zero, and this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereLogInf.lean`**, one page that uses the definitions of `StatementSphereLog.lean`, `StatementSphereLight.lean` and `StatementSphereExact.lean`, and the type of `FlatTriviality.light_log_inf : LightLogInf`.

| Statement | In Lean |
|---|---|
| Take critical φ⁴ models with a_n → 0 and (l_n/J_n²)(1 + log(1 + 1/a_n)) → 0. There are cubes, whose size in the chart tends to infinity, and for every real κ there are bare masses M²_n with the following properties. On the infinite lattice ⟨Y²⟩ is equal to the second moment of the density ∝ exp(−V(y⁴/4 + κy²/2)) for all large n. If M²_n is raised by θ√λ, for any real θ, then the law of Y converges to the density with κ + θ in place of κ, uniformly in all finite regions that contain the cube, and for all continuous test functions that grow at most exponentially. The characteristic functions of Y on the infinite lattice exist for all large n and converge to those of the same density | `FlatTriviality.LightLogInf`, no further hypothesis |

Such sequences of models exist by `FlatTriviality.log_exist` of the last section.

**The argument.** (i) The bounds on the propagator with a mass no longer need the effect of the mass outside a large ball to be small; it is enough that it is bounded. So the reference models and the constant ζ do not depend on the region (`FlatTriviality.ok_evZ`). (ii) This gives the law in cubes with N_n of the order 1/(λ²a²), because λ log N_n → 0 (`FlatTriviality.log_core`, `FlatTriviality.lgN_log`).
(iii) The comparison of a cube with a larger region is done for the field divided by √ζ, so that 2 − M² may be as large as 3/ζ and no lower bound on ζ is needed (`FlatTriviality.regionZ`). The rest is as for λ log^(3/2) → 0 (`FlatTriviality.mean_core`, `FlatTriviality.lim_core`). (iv) The masses with the exact ⟨Y²⟩ exist because this moment is continuous in M² on the infinite lattice, also in this range (`FlatTriviality.mass_lipZ`, `FlatTriviality.exact_core`).

**What is not proved here.** That M²_n → 0 or ζ → 1. The other modes, a fixed coupling, Ising spins, a rate. For the infinite lattice the limits are stated for ⟨Y²⟩ and the characteristic functions; for the other test functions of Y the statement is the uniform one.

The check of these files is described at the end of the next section.

## One logarithm, with the lowest mode in the average (Theorem `thm:lightlog` of `triviality_paper.tex`)

In the last two sections Y is the plain average. Here it is the amplitude of the lowest mode u of ℤ⁴, Y = λ^(1/4) V⁻¹∫uχ, as in the written proof. **The bare coupling still tends to zero, and this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementSphereLogPaper.lean`**, one page that uses the definitions of `StatementSpherePaper.lean`, `StatementSphereFull.lean` and `StatementSphereLog.lean`, and the type of `FlatTriviality.light_log_paper : LightLogPaper`.

| Statement | In Lean |
|---|---|
| Take critical φ⁴ models with a_n → 0 and (l_n/J_n²)(1 + log(1 + 1/a_n)) → 0. For all large n there is a lowest mode u_n of ℤ⁴, and ∫(u_n − 1)² → 0 over the whole lattice | `FlatTriviality.LightLogPaper`, first lines |
| (a) For every real κ there are bare masses for which ⟨Y²⟩ on ℤ⁴ is equal to the second moment of the density ∝ exp(−V(y⁴/4 + κy²/2)) for all large n. For these masses Y converges in law to this density. By `FlatTriviality.light_mean` every ς > 0 is the second moment for some κ | (a) |
| (b) There are numbers m_n, the same for all κ, such that for the masses m_n + κ√λ the law of Y converges to the density with κ | (b) |

The laws are given by characteristic functions, uniformly in all finite regions that contain a cube, whose size in the chart tends to infinity, and for the limits of the finite regions, which exist. There is no further hypothesis.

**The argument.** The two-point function of the critical model is close to ζ times the free one, and ζ is not known to tend to 1. A constant factor changes the lowest eigenvalue but not the lowest mode, so u → 1 follows in this range too (`Light1.mode_near` for one kernel, `FlatTriviality.mode_log` for ℤ⁴).
The bound needs only that the rows of the kernel are close to ½ on average, and that they are bounded. The difference of the two averages is λ^(1/4) V⁻¹∫(u − 1)χ. Its second moment tends to zero (`FlatTriviality.closeC`), and the law of the plain average is known from the last section.
The written proof goes another way, with the slow variation of ζ with the scale and Bôcher's theorem.

**What is not proved here.** That M²_n → 0 or ζ → 1, or the value of the lowest eigenvalue. The formula for m_n in the written proof. That ℤ⁴ has only one lowest mode. The other modes, a fixed coupling, Ising spins, a rate. As in the other sections, averages are divided by the volume of the lattice, which tends to V.

The 19 new files of this section, of the last section, of the section "Light fields on the sphere as in the paper", of the next section, of the section "Decay near a wall", and on t a² → 0 for the site model (`StatementSphereTa.lean`, `BridgeTa.lean`), and changes to `BridgeExact.lean`, `BridgeFull.lean`, `BridgeInf.lean`, `BridgeInfMain.lean`, `BridgeInfModes.lean`, `BridgeLog.lean`, `GapFin.lean`, `Propagator.lean`, `PropagatorIter.lean`, `PropagatorPair.lean`, `QuarticBare.lean`, `QuarticCov.lean`, `QuarticFlat.lean`, `QuarticLimit.lean`, `QuarticOsc.lean`, `QuarticSteps.lean`, `QuarticTilt.lean`, `RefSph.lean`, `RefZ.lean`, `RegionAbs.lean`, `RegionMass.lean` and `RegionSph.lean`, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed these 41 files through leanchecker and the 4802 theorems then listed in `CheckAxioms.lean` through nanoda, and found only the three standard axioms. No older statement file had changed, and no theorem stated in one of them has a new type. Among the internal lemmas named in `STATEMENTS.md`, `FlatTriviality.law_near` and `FlatTriviality.exact_mass` now have weaker hypotheses, and `FlatTriviality.ok_evZ` is restated: its reference models and its constant ζ no longer depend on the region. It read the six new statement files, `BridgeLogInf.lean`, `BridgeLogPaper.lean` and `BridgeWallCond.lean` in full and most of `BridgePaper.lean`, but not all of the other proofs. After the conversion (commit 25e8375) the same session compared all 41 files with the checked ones, rebuilt the project, passed the 41 files through leanchecker and the 4813 theorems listed in `CheckAxioms.lean` through nanoda, and found no difference in content and only the three standard axioms.

## Larger range of couplings (Theorem `thm:lightgap` of `triviality_paper.tex`)

Both parts are in Lean. **The bare coupling still tends to zero, there is no rate, and this says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementLightGap.lean`**, one page that uses the definitions of `StatementFlatFree.lean` and `StatementSpherePaper.lean`, and the type of `FlatTriviality.light_gap : LightGap`.

| Part | In Lean |
|---|---|
| (a) | There is exactly one function C₀ on ℤ⁴ with −ΔC₀ = δ₀ that tends to zero at infinity, and it is positive. For every η > 0 there is κ₀ > 0, common to all φ⁴ models with density exp(−l s⁴ − b s²), l > 0, such that at the critical coupling J: \|J⟨φ₀φ_x⟩/C₀(x) − 1\| ≤ η **for all** x with max\|x_i\| ≤ H, if λ = l/J² satisfies λ²(1 + log(1 + H))³ ≤ κ₀ (`FlatTriviality.GapFlat`) |
| (b) | `FlatTriviality.LightPaper`, the theorem of the section "Light fields on the sphere as in the paper", for (l_n/J_n²)(1 + log(1 + 1/a_n))^(3/2) → 0. No additional power ε of the logarithm is needed. For every sequence a_n → 0 there are such models with (l_n/J_n²) log²(1/a_n) → ∞, so the range is larger than that of λ log² → 0 (`FlatTriviality.GapLight`) |

**The argument for (a).** At distances above some r₀(η) this is `FlatTriviality.flat_free : FlatFree` (`DSTriviality/StatementFlatFree.lean`), which compares with 1/(4π²|x|²). Its proof is not that of the paper: it moves the coupling on a torus, uses the infrared bound with its sharp constant, and ends with compactness.
At bounded distances: by the field equation and Lebowitz' inequality, every limit h of critical two-point functions for λ → 0 satisfies m h − ∑h = δ₀ with one number m, the sum over the eight neighbours (`FlatTriviality.g0_fe`). Because h behaves like 1/(4π²|x|²), m = 8 (`FlatTriviality.mass_eight`), and the maximum principle shows that there is only one such function (`FlatTriviality.free_unique`).

**The argument for (b)** differs in the second half from the full written proof, which is in the version of the paper at commit `10c6182c`. As there, a mass β is added to all modes but the lowest, and the condition for this to change the law little and to leave no zero of the characteristic function is λ log^(3/2) → 0.
(i) For Ising spins with couplings J ≥ 0, −∂_v log Z is a power series in the imaginary source. All its coefficients are nonnegative (Shlosman), and they increase with the couplings (Camia, Jiang and Newman, erratum arXiv:2611.09151): `DSTriviality.Urs.ursell_all`. The proof follows the erratum, with a decomposition over the cluster of two spins in place of currents, and with one coupling added after the other.
(ii) So, below the first zero of ⟨cos(y,φ)⟩, averages in a real source h of any sign, \|h\| ≤ y, are controlled by those in the imaginary source iy. This passes to φ⁴ through blocks of Ising spins (`DSTriviality.Urs.cmp_phi`, `DSTriviality.Urs.cmp_avg`).
(iii) A lower bound for the first zero (`DSTriviality.Urs.zero_free`). (iv) The mean M in a source of any sign solves the equation of the free field up to a cubic error (`DSTriviality.Urs.defect`). Both follow from the field equation and one comparison of the two sides as functions of the masses (`DSTriviality.Urs.cmpr`). There are no random walks in a source, and no estimate of cumulants of high order.
(v) So the exponential moments of ψ(f), given the amplitude of the lowest mode, are those of a Gaussian variable in the limit (`DSTriviality.Light1.Bs.cond`).
(vi) The two-point function on the sphere, its lowest mode and the inverse of −Δ + 2 are treated as before, with `DSTriviality.Mom.flat_pt3` in place of `FlatTriviality.flat_pt`. In finite regions the comparison under one logarithm gives the row sums up to one constant, and a comparison with a model of much smaller coupling shows that this constant tends to one (`FlatTriviality.flat_cmp3`).

**Part (a) is not new.** At weak coupling G. Slade and A. Tomberg (Commun. Math. Phys. 342 (2016) 675, arXiv:1412.2668) prove more by the renormalisation group, without a condition on a logarithm. The proof here uses correlation inequalities.

**What is not proved here.** A fixed coupling, the other modes for couplings that vanish like 1/log^(3/2) or more slowly, Ising spins, a rate. Statement (i) for all coefficients is proved for Ising spins only; for φ⁴ only its consequences (ii) are.

The 29 new files behind this section, and changes to `BridgeExact.lean`, `BridgeInf.lean`, `BridgeInfFinal.lean`, `BridgeInfModes.lean`, `BridgeLight.lean`, `BridgeLow.lean`, `BridgeModes.lean`, `InfraBound.lean`, `LowInfUnif.lean`, `ModeCompare.lean`, `ModeCond.lean`, `ModeFull.lean`, `ModeInf.lean`, `ModeLim.lean`, `ModeSph.lean`, `ModeTv.lean`, `RefSph.lean`, `SphRow.lean` and six statement files, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the new and changed files through leanchecker and the 5234 theorems then listed in `CheckAxioms.lean` through nanoda, and found only the three standard axioms. In the older statement files one thing had changed besides comments: the condition on the coupling in `FlatTriviality.SeqLight` and `FlatTriviality.SeqInf` is weaker, λ log^(3/2) → 0 in place of λ log² → 0, so the theorems that use these structures say more than before. It read the new statements and followed the main steps of the proof of part (b), but did not read every proof. The same session also checked the converted files (commit 6a18fa9): it rebuilt the project, compared the 29 new files and the 24 changed ones with the earlier version, found only the three standard axioms, passed these 53 files through leanchecker and the 5234 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Light fields on the sphere at a small fixed coupling (Theorem `thm:fixed` of `triviality_paper.tex`)

**To check this claim, read `FixedCoupling/RgAuStatement.lean`**, which uses Mathlib only, and the type of `RgAu.main_claim : RgAu.MainClaim` in `FixedCoupling/RgFinal.lean`. There is no hypothesis; in particular `FlatTriviality.RGInput` is not used.

| Statement | In Lean |
|---|---|
| The theorem, with definitions from Mathlib only | `RgAu.main_claim` |
| The same in the form in which it is proved | `Rg.main_claimV : Rg.sh_MainClaimV`, with definitions in `RgValDef.lean`, `RgShDef.lean` and `RgBxDef.lean` |
| An earlier form, without the values of r and c | `Rg.main_claim : Rg.sh_MainClaim` |
| The second form implies the first | `RgAu.bridge` |

Checks of the statement are in `RgAu1.lean` and `RgAuC1.lean` to `RgAuC3.lean`: the action and the critical mass are the intended ones, all three cases occur, the limits are not degenerate, and the constant of the quartic law is determined by the statement.

**What is not proved here.** The number r beyond |r − 1| ≤ constant × coupling; it is determined by the case without a mass term, S → rV/2. How κ depends on the bare mass. A rate, or a bound for the largest coupling. S/(log 1/a)^(1/2) → ∞, bare M² > 2, couplings that change with a, Ising spins, real time.

**The proof** uses a renormalisation-group map with coefficients that depend on the position, a variant of the one of J. Park, arXiv:2511.03495 (`st_propStep`); the flow of the critical model on tori (`crE_crit_a`, `crB_b`, `crF_c`, `crF_lim`); the flow with the mass term (`flC_FlowThm`, `flP_prod`, `flD_OutThm`); one cluster expansion step (`lsA_LastThm`); the comparison of the infinite lattice with the torus (`bxS_boxShort`); and eight statements on moments (`sm_P1` to `sm_P8`), from which `mainOf_parts` derives the claim. All names are in the namespace `Rg`. No estimate of the preprint is assumed.

Comments in these files refer to working notes, such as `small_coupling_revised.tex`, `laststep.md` and `t3_covariance.md`, which are not in this repository. Definitions named "statement" or "package" there are propositions; where a comment says that one is not proved, it is not used, or it is proved in a later file. The version before the conversion has some more files, on lemmas that the theorem does not need.

## Bounded bare masses on the sphere at a small fixed coupling: a conditional theorem (Theorem `thm:bounded` of `triviality_paper.tex`)

**A version without the hypothesis** is `RealTime.Mass.bounded_mass_small`, for all couplings below some g₀ > 0. The rest of this section is about the older theorem.

**This theorem is conditional.** It rests on published theorems of the renormalisation group that are **not proved in Lean**. They enter as one named hypothesis, `FlatTriviality.RGInput L g`, and no statement of this section is proved without it. The hypothesis is not an axiom, so the list of axioms in `CheckAxioms.lean` does not show it; it stands in the statement of the theorem.

**To check this claim, read `DSTriviality/StatementSmallCoupling.lean`**, two pages that use the definitions of `Statement.lean`, `StatementSphere.lean`, `StatementSphere2.lean` and `StatementTune.lean`, and the types of `FlatTriviality.small_coupling : SmallCoupling` and `FlatTriviality.small_coupling' : SmallCoupling'`.

**The hypothesis.** The model is φ⁴ with one component on the tori ℤ⁴/L^N ℤ⁴, in the notation of Bauerschmidt, Slade, Tomberg and Wallace, arXiv:1511.02790. `RGInput L g` says that there are constants ν_c, A > 0 and 1 + z > 0 such that, for ν = ν_c + ε and ε ↓ 0:

| In the file | In arXiv:1511.02790 |
|---|---|
| the limits N → ∞ of the two-point function and of the susceptibility χ exist for small ε > 0 | (1.3), (1.6) |
| χ ∼ A ε⁻¹ (log ε⁻¹)^{1/3} | (1.7) |
| the critical two-point function exists as the limit ε ↓ 0, and is ∼ (1 + z) (−Δ)⁻¹ at large distances | (1.8) |
| ∑ x² G(x)/χ ∼ 8 (A/(1 + z)) ε⁻¹ (log ε⁻¹)^{1/3} | Theorem 1.1, (1.13), for p = 2, with the constant (1.12) |

(1.7) and (1.8) are quoted there from Bauerschmidt, Brydges and Slade, and from Slade and Tomberg, arXiv:1412.2668. `FlatTriviality.PublishedRG` is their theorem in the form "for all large L and all 0 < g < g₀(L)".

| Statement, for the coupling g > 0 and any L ≥ 2 with `RGInput L g` | In Lean |
|---|---|
| The model on ℤ⁴ with J = 1 and the weight exp(−(g/4) s⁴ − b s²) is critical for exactly one b | `FlatTriviality.BoundedMass` |
| At the critical point a³ ∑ f(ax) φ_x converges in law to the massless free field with covariance Z/(4π²\|x − y\|²), along **every** sequence a → 0, with one constant Z > 0 | `FlatTriviality.BoundedMassAt.flat` |
| On the sphere with M_b² = 2 − t in a site term, condition (R) holds for all \|t\| ≤ T and all small a, with a constant that depends on T | `FlatTriviality.BoundedMassAt.resp` |
| For all a_n → 0 and all bounded t_n, of either sign, a³ ∑ Ω³ h φ converges in law to the free field with M² = 2, with the covariance Z/(4π²\|p − q\|²) and the same Z | `FlatTriviality.BoundedMassAt.sphere` |
| The states exist, so the statements are not empty | `FlatTriviality.BoundedMassAt.exist` |
| The same for all 0 < g < g₀ with some g₀ > 0, if `FlatTriviality.PublishedRG` holds | `FlatTriviality.SmallCoupling'` |

The convergence is that of the characteristic functions for every single test function, which includes linear combinations. That the covariance on the sphere is that of the free field with M² = 2 is in `ConformalField` and needs no hypothesis.

**The argument** uses only two-point functions from the literature. It uses neither the bound on the four-field sum, (1.22) of arXiv:1412.2668, nor the asymptotics of the two-point function that are uniform in ε.
(1) The tori are compared with the infinite lattice with free boundary; this identifies the critical mass and carries the hypothesis over. (2) The critical decay gives θ → Z for the function θ of the section "The critical coupling", hence the free field at all scales. (3) The susceptibility and the second moment give a lower bound for θ at momenta of order a
in the models with mass shift K a². With the monotonicity in the mass, their block averages at the scale 1/a have the same limit as those of the critical model. (4) So on the sphere the two-point functions for t = −1 and t = 0 differ little. The monotonicity of the four-point function in the masses (`DSTriviality.PhiFour.cjn`, proved here, known as the CJN inequality) gives a differential inequality in t for
this difference in the Hilbert-Schmidt norm, and it stays small for bounded t. This gives (R), and then the theorems on the sphere from (R) apply. (5) For t ≤ 0 the two-point function lies between that of a mass shift and the critical one.

**What is not proved here.** `RGInput` itself. Any rate. Offsets t_n that grow. Ising spins, the mass in the couplings (bond form), larger g. Uniformity as g → 0. Nothing is said about light fields at a fixed coupling, except that they need unbounded offsets.

The ten new files of this section (from `SmallOde.lean` to `BridgeSmallCoupling.lean`), and `CovFree.lean` and `CritScale.lean`, in which two proofs were split, were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed these 12 files through leanchecker and the 5322 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. It compared the hypothesis `FlatTriviality.RGInput` line by line with the published paper, arXiv:1511.02790, and found that it says no more than the paper. It did not check the proofs in that paper. The same session also checked the converted files (commit 58a04d2): it rebuilt the project, compared the ten new files and the two changed ones with the earlier version, found only the three standard axioms, passed these 12 files through leanchecker and the 5322 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Fields that are heavier than conformally coupled, in arbitrary regions (Theorem `thm:gauss` of `triviality_paper.tex`)

**To check this claim, read `DSTriviality/StatementRegion.lean`** (one page; it uses `Statement.lean` and the average `gibbsK` of `StatementAdS.lean`), and the type of `FlatTriviality.region_gauss : Region`.

The spins live on an arbitrary set D_n of sites of ℤ⁴ with spacing 1/L_n and are absent elsewhere. The couplings of neighbours are between 0 and J_n, where J_n is at most the critical coupling of ℤ⁴, and there is a mass term with an arbitrary v_n ≥ 0. All of this may change with n in any way. The laws are φ⁴ laws that may change with n, or Ising spins. L_n → ∞. The field is smeared with continuous functions of compact support in ℝ⁴ and divided by the size of the field on ℤ⁴.

| Statement | Where |
|---|---|
| The variances are bounded, and the characteristic functions approach those of normal laws with the same variances | `FlatTriviality.RegionGauss`, first part |
| For several test functions, of any sign, limits in law exist along subsequences, and every limit is a centred Gaussian vector | second part |
| If the variance stays above some δ > 0, the smeared field divided by its standard deviation converges in law to a standard normal variable | last part |
| States in infinite volume exist | `FlatTriviality.RegionExist` |

**The argument.** It is the one of the next section. There the test functions vanish outside the region. Here they need not, so the sum over D_n in the flat model has to be compared with the sum over all sites. Both the variance and 3⟨S²⟩² − ⟨S⁴⟩ increase with nonnegative weights, because −U₄ ≥ 0 by Lebowitz' inequality (`Dom.flat_mono`, `Dom.dom_all`).

**What is not proved here.** Which Gaussian field a limit is; a limit may be zero. Bare masses below the conformally coupled one. Sequences that contain both Ising spins and φ⁴ spins; each of the two parts is covered.

The check of these files is described at the end of the section "One logarithm, with the lowest mode in the average".

## Euclidean anti-de Sitter space

Put lattice φ⁴ with fixed parameters l > 0 and b, or Ising spins with the mass in the couplings, on the half-space model of Euclidean AdS₄, with zero field at the boundary. Take any couplings 0 < J_n ≤ J_c, the critical
coupling of flat ℤ⁴, and any bare masses M_n² ≥ −2, which may change with the spacing. Then every scaling limit of the field smeared inside AdS, divided by the size of the field on ℤ⁴, is Gaussian. The limits are not zero if the bare masses are bounded; see the next section.

**To check this claim, read `DSTriviality/StatementAdS.lean`**, two pages that use only Mathlib and `Statement.lean`. `FlatTriviality.Ads` is proved for Ising spins (`FlatTriviality.ads_ising`) and for every
φ⁴ model with l > 0 (`FlatTriviality.ads_phi`); `FlatTriviality.UrsellMono` is `FlatTriviality.ursell_mono_ising`.

| Statement | In Lean |
|---|---|
| Every limit in law of (T_f₁, …, T_f_k) is a centred Gaussian vector, possibly degenerate, for continuous f_i with compact support in z > 0. T_f is the field smeared with the volume of AdS and divided by the size of the field on ℤ⁴ | `FlatTriviality.AdsGauss` |
| Without passing to a limit: the variances of T_f are bounded, and ⟨exp(iT_f)⟩ − exp(−½⟨T_f²⟩) → 0 | `FlatTriviality.AdsNear` |
| States on the half-space exist, and scaling limits exist along subsequences | `FlatTriviality.AdsExist` |
| −U₄ increases with the couplings, for Ising spins on a finite set; the four spins may coincide (Camia, Jiang and Newman, arXiv:2207.12247, erratum arXiv:2611.09151) | `Current.ursell_mono`, `FlatTriviality.UrsellMono` |
| The same for finite φ⁴ systems with symmetric couplings A ≥ 0, diagonal ones included, so also for a mass that depends on the site | `Dom.mon_phi` |
| The general form, for one test function: any part of ℤ⁴ (it may change with n), couplings 0 ≤ J_xy ≤ J between neighbours, any extra masses ≥ 0, free boundary. It takes the result on flat space as a hypothesis (`FlatIn`, with `Nice` and `Bdd`); `BridgeAdS.lean` supplies it (`FlatTriviality.flat_phi_ok`, `FlatTriviality.flat_ising_ok`) | `Dom.dom_gauss` |

**The argument.** Newman's inequalities bound the distance to a Gaussian by −U₄, summed over the test function. By the monotonicity this sum is at most the one on ℤ⁴, which tends to zero by the theorem on flat space;
the variance is at most the one on ℤ⁴ by Griffiths' second inequality. The monotonicity is proved here for four points only. The derivative of −U₄ in one coupling is a combination of six-spin correlations, and
one switching of random currents, followed by the inequalities of Griffiths and Lebowitz off a cluster (`UrsellCur.lean`), shows that it is not negative. This is the four-point case of the proof in the erratum of
Camia, Jiang and Newman (arXiv:2611.09151), written out with double currents; for four points, the Lebowitz and Griffiths inequalities replace the induction. It is not a new argument. For φ⁴ it follows by the approximation of Griffiths and Simon.

**What is not proved here.** A limit may be zero; the next section excludes this for bounded bare masses. In the statements above the parameters l and b of the φ⁴ measure are fixed; `FlatTriviality.ads_seq_site` lets them vary. The spacing is 1/L in the coordinates of the half-space, so
a/z in the metric of AdS, and L is an integer. M² is the bare mass in the action; the mass of a limit is not identified. For Ising the mass is in the couplings, J·max(0, 1 − (M²+2)/(8x₃y₃)).
Nothing is said about M² < −2, the other boundary condition, the broken phase, correlations at the boundary, invariance under the symmetries of AdS, or real time for these limits.

The files of this section were checked, before their conversion to the module system, by a second AI session, which had not written them. It rebuilt the project, passed the files through leanchecker and the 1871 theorems then listed
in `CheckAxioms.lean` through nanoda. It read the statements and definitions, and checked `Current.six_le` and `Current.six_nonneg` by hand. It did not read every proof, and no human expert has read any of it. The same session also checked the converted files (commit fceb1a4): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new files through leanchecker and the 1882 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. Since then, in `BridgeAdS.lean`, the proof of `ads_gauss` goes through `gauss_var`, which also gives lower bounds for the variance of the limit. The hypothesis `CJN` in the first table has not been replaced by the inequality proved here.

## Euclidean anti-de Sitter space: the limits are not zero

In the same setting let the bare masses be bounded, −2 ≤ M² ≤ B, and let f ≥ 0 be a continuous function with compact support in z > 0 that is not zero everywhere. Then the variance of T_f stays above a positive constant,
so the scaling limits are Gaussian fields that are not zero. Nothing is assumed about the models.

**To check this claim, read `DSTriviality/StatementAdS2.lean`**, one page that uses only the definitions of `StatementAdS.lean`. `FlatTriviality.Ads2` is proved for Ising spins (`FlatTriviality.ads2_ising`) and for every φ⁴ model with
l > 0 (`FlatTriviality.ads2_phi`).

| Statement | In Lean |
|---|---|
| ⟨φ_x φ_y⟩_V ≤ ⟨φ_x φ_y⟩_{V₊} + ⟨φ_x φ_{θy}⟩_V for a finite set V of sites that is symmetric under θ: x₃ ↦ −x₃, and x, y in the part V₊ with x₃ > 0. It holds for reflections in every lattice plane through sites (`Flat.ReflLaw`), for φ⁴ only on such sets of lattice sites, and for Ising models also on finite graphs (`Current.refl_low`) | `FlatTriviality.ReflIneq` |
| Var T_f ≥ c > 0 for all L ≥ L₀, all couplings 0 < J ≤ J_c and all bare masses −2 ≤ M² ≤ B; c and L₀ depend on the single-spin law, f and B only | `FlatTriviality.AdsLow` |
| T_f divided by its own standard deviation converges to a standard normal variable | `FlatTriviality.AdsNormal` |
| In every scaling limit the variance of T_f is positive | `FlatTriviality.AdsNonzero` |

**The argument.** The reflection inequality is not new; it is contained in Section 2.2 of Duminil-Copin and Panis (arXiv:2404.05700). The proof here is theirs, with folded random currents: ⟨σ_x σ_y⟩ − ⟨σ_x σ_{θy}⟩ is an average of
⟨σ_x σ_y⟩ in random subsets of V₊.
The mass is treated with the inequality for added bonds (`AddBonds.lean`). Together, for x, y above a lattice plane at height h,
G(x, y) ≥ S(x − y) − S(x − θy) − ∑ S(x − u) (J_uv − K_uv) S(v − y), where S is the two-point function on ℤ⁴ and u, v run over the sites above the plane (`Dom.low_state`). Summed over a small cube, the second and the third term are small
by the sliding-scale infrared bound and the monotonicity of S (`Flat.est`).

**What is not proved here.** Unbounded bare masses, functions f that change sign, the covariance of the limits (the next section has bounds at M² = −2), and their mass. In the statements above the parameters l and b of the φ⁴ measure are fixed; `FlatTriviality.ads_seq_site` and `FlatTriviality.ads_low_site` cover parameters that vary, see the next paragraph.

**φ⁴ models that change with the spacing.** To check this, read `DSTriviality/StatementLawSeq.lean`, one page. The parameters l_n > 0 and b_n may change with L_n in any way, and J_n is at most the critical coupling of the model with these
parameters. Nothing is assumed about the models.

| Statement | In Lean |
|---|---|
| ℤ⁴: every scaling limit is Gaussian, and not zero in the sense of `FlatTriviality.LimitsNonzero` (Theorem `thm:flat` of `triviality_paper.tex`) | `FlatTriviality.flat_seq` |
| Anti-de Sitter space, M_n² ≥ −2: limits exist along subsequences and are Gaussian; if M_n² ≤ B they are not zero, and the field divided by its standard deviation converges to a standard normal variable (`cor:ads`, `thm:nonzero`) | `FlatTriviality.ads_seq_site`, and `FlatTriviality.ads_seq_bond` with the mass in the couplings |
| The lower bound for the variance, with one constant for all φ⁴ models up to their critical couplings; it depends on f and B only | `FlatTriviality.ads_low_site`, `FlatTriviality.ads_low_bond` |
| One φ⁴ law with the mass in the couplings: the statements `Ads`, `Ads2` and `AdsConf` | `FlatTriviality.ads_phi_bond`, `FlatTriviality.ads2_phi_bond`, `FlatTriviality.conf_phi_bond` |

*The argument.* W ≤ ε S² for all spacings a < a₀, with one a₀ for all these laws and all couplings 0 < J ≤ J_c (`Flat.w_all`). Either Y_r > ½ for all r ≤ 4m, and the lower bounds for the two-point function that the proof at J_c uses hold up to distance m;
or Y_r ≤ ½ for some r ≤ 4m, and then J χ is bounded in terms of m. Here Y_r is the sum of J⟨φ₀φ_x⟩ over the edges at the surface of a cube, and both bounds have constants common to all laws.

## Euclidean anti-de Sitter space at bare mass² −2: which free fields

For free fields M² = −2 is the conformally coupled mass, and there are two free fields with it, with Δ = 1 and Δ = 2 (Δ(Δ − 3) = M²). Their covariances are G₁ = cosh d/(4π² sinh² d) and G₂ = 1/(4π² sinh² d), with d the
hyperbolic distance. Take the critical coupling, and scales L outside a set of density zero in log₂ L, as in the part "The critical coupling" of `Statement.lean`. Nothing is assumed about the models.

**To check this claim, read `DSTriviality/StatementAdS3.lean`**, one page that uses the definitions of `StatementAdS.lean` and `Statement.lean`. `FlatTriviality.AdsConf` is proved for Ising spins (`FlatTriviality.conf_ising`) and for
every φ⁴ model with l > 0 (`FlatTriviality.conf_phi`); `FlatTriviality.Greens` is `FlatTriviality.greens`.

| Statement | In Lean |
|---|---|
| G₁ and G₂ solve G″ + 3 coth(d) G′ = −2G for d > 0, behave like 1/(4π²d²) at short distance, and fall off like exp(−Δd), with no part that falls off like exp(−(3 − Δ)d). For each Δ it is the only function of d > 0 with these properties | `FlatTriviality.IsGreen` in `FlatTriviality.Greens` |
| (a) The critical model on the whole lattice ℤ⁴, observed in x₃ > 0 only, becomes the Gaussian field with covariance ½(G₁ + G₂) | first part of `FlatTriviality.AdsConf` |
| (b) In the same model (φ_x + φ_{θx})/√2 and (φ_x − φ_{θx})/√2, with θ: x₃ ↦ −x₃, converge jointly to independent free fields with Δ = 1 and Δ = 2 | second part |
| (c) In the model on the half-space with zero field at the boundary and M² = −2, ⟨T_f T_h⟩ for f, h ≥ 0 lies between the values for G₂ and for ½(G₁ + G₂), up to errors that tend to zero | third part |

As before, the fields are divided by the size of the field on ℤ⁴. This multiplies all covariances in (a), (b) and (c) by the same constant, 1/`unit`.

**The argument.** (a) and (b) are the flat theorem `CritFree` for the test functions z⁻³f and for combinations of them with their images, and the identity zz′/|x − y|² ± zz′/|x − θy|² = 4π² G₁ or 4π² G₂. (c) is the
reflection inequality of the section above and Griffiths' second inequality, with the limit of the covariances on ℤ⁴.

**What is not proved here.** (a) and (b) are not models of one field with a local action on anti-de Sitter space: the two sides of the plane are coupled. The model in (c) is one. **That its limit is the free field with
Δ = 2 is not proved**, only the two bounds; nor is it proved that its limits are invariant under the symmetries of AdS. For (a) and (b) the invariance is not a separate statement in Lean; it follows because the
covariances depend only on the distance. Nothing is said about other bare masses, or about scales in the exceptional set.
The files of this section and of the previous one were checked, before their conversion to the module system, by a second AI session, which had not written them. It rebuilt the project, passed the new statement files and the proofs of the main theorems through leanchecker and the 1968 theorems then listed in `CheckAxioms.lean` through nanoda, read the statements and definitions, and followed the main proof steps by hand. It did not read every proof, and no human expert has read any of it. The same session also checked the converted files (commit 1ad62c2): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new files and the two changed ones through leanchecker and the 1979 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## The effect of the wall, exactly (Proposition `prop:wall` and equation `wallphi` of `triviality_paper.tex`)

The model on the half-space with zero field at the boundary, at bare mass² −2, has limits whose covariance is only bounded in Lean. These two exact formulas say what is missing. They hold on finite lattices S ∪ θS,
where θ is the reflection in the wall, and G is the two-point function on the whole lattice. No limit is taken here, and nothing is assumed about the models.

**To check them, read `DSTriviality/StatementWall.lean` and `DSTriviality/StatementWallIsing.lean`**, one and two pages that use only Mathlib.

| Statement | In Lean |
|---|---|
| ⟨φ_x φ_y⟩_S − [G(x,y) − G(x,θy)] is the integral over the strength ε ∈ [0,1] of the wall bonds of ∑_u W_u {α_u β_u + U(y)_u − U(θy)_u}, for every even single-spin measure with Gaussian moments, so for φ⁴ and Ising spins, and for couplings of any sign | `FlatTriviality.wall` |
| For Ising spins with couplings ≥ 0: ⟨σ_x σ_y⟩_S = G(x,y) − G(x,θy) + A + B with A ≥ 0 and B ≥ 0. A is a sum over the pieces of the backbone up to its first wall bond, and B is G(x,y) times a probability for two random currents. Both are defined explicitly. The bonds at each site can be examined in any order (`FlatTriviality.IsingWall.order_exists` shows that such an order exists) | `FlatTriviality.IsingWall.wall_ising` |

**The argument** is that of the paper. For A ≥ 0 the spins at mirror points are replaced by their sums and differences, and all coefficients are then non-negative (`FlatTriviality.IsingWall.gin_mat`).

**What is not proved here.** That A and B, or the integral, vanish in the scaling limit. That the limit of the half-space model is the free field with Δ = 2 is proved for φ⁴ at a small fixed coupling (`RealTime.Soft.wall_free`); for Ising spins and larger couplings it is open.

**The criterion in the limit (`cor:wall`).** To check it, read `DSTriviality/StatementWallLim.lean`, two pages. For Ising spins at the critical coupling, bare mass² −2 and zero field at the boundary, along all scales L_n outside a fixed set
of density zero, the smeared fields of the half-space model converge in law to the free field with Δ = 2 if and only if the smeared A and the smeared B become small, first as the box grows to the whole lattice and then as L_n → ∞ (`FlatTriviality.wall_limit`).
This holds for every order in which the bonds are examined. For φ⁴ the same is true with the integral of the first formula in place of A and B (`FlatTriviality.wall_limit_phi`). The test functions are continuous with compact support inside the half-space, which is more than the
smooth ones, and the terms with x = y are left out of A and B because they do not matter. This is an equivalence only. For φ⁴ at a small fixed coupling the limit has Δ = 2 by `RealTime.Soft.wall_free`; otherwise it is open whether the terms are small.

The results for φ⁴ models that change with the spacing on ℤ⁴, in anti-de Sitter space and for bare M² ≥ 2 on the sphere, and the two formulas for the wall (nine files, from `StatementSphereAll.lean` to `WallIsing.lean`, and changes to ten older files) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the new and changed files through leanchecker and the 3362 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms in every constant, and found that no earlier main statement had changed. It read the new statements, definitions and proofs, and compared the terms A and B of the wall formula with their definitions in the paper, but it did not read all of the earlier lemmas they use. The same session also checked the converted files (commit fc858bf): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 19 new or changed files through leanchecker and the 3373 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. No human expert has read any of it.

The criterion for the half-space limit, and the results on the critical mass and on continuity of the critical coupling (eight files: `StatementWallLim.lean`, `WallBox.lean`, `WallLim.lean`, `StatementMass.lean`, `MassSite.lean`, `MassPath.lean`, `MassCont.lean`, `BridgeMass.lean`), were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the eight new files through leanchecker and the 3451 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms in every constant, and found that no older statement or definition had changed. It read the new statements, definitions and proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit bc2161e): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the eight new files through leanchecker and the 3462 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. No human expert has read any of it.

## Anti-de Sitter space below bare mass² −2: a conditional theorem (Theorem `thm:BF` of `triviality_paper.tex`)

For a coupling that goes to zero with the spacing the hypothesis is proved, see the section after the next one. The next section has a condition under which it holds at any coupling; that condition is not proved at a fixed coupling, so (BD) stays open there.

Take φ⁴ on the half-space with bare mass² −2 − t, t ≥ 0. The mass term now strengthens the model, and the comparison with ℤ⁴ has the wrong sign. The paper replaces it by a bound that has two inputs. One is Shlosman's sign U₆ ≥ 0, which is
**proved here**. The other is the decay (BD) of the two-point function at M² = −2 near the boundary, which is **open** and is a hypothesis of the theorem.

**To check this claim, read `DSTriviality/StatementAdSBF.lean`**, one page that uses the definitions of `StatementAdS.lean`, and the types of `FlatTriviality.ads_below : AdsBelow`, `FlatTriviality.below_exist : BelowExist` and `FlatTriviality.ursell_six : UrsellSix`.

| Statement | In Lean |
|---|---|
| (BD): ∫ g_D(x,y) y_z⁻³ ω(y)^q dy ≤ K s x_z⁻¹ ω(x)^q for all x in the half-space and all small spacings, q > 3/2 | `FlatTriviality.BD`, a **hypothesis**, not proved |
| If (BD) holds and t K s ≤ θ < 1 for all small spacings, the variance of s^{−1/2} χ(f) is bounded, limits in law exist along subsequences, and all of them are Gaussian | `FlatTriviality.AdsBelow`, proved from `FlatTriviality.BD` |
| The states on the half-space exist for every real bare mass² and every coupling J > 0, without (BD) | `FlatTriviality.BelowExist` |
| U₆ ≥ 0 for finite ferromagnetic Ising models, for any six sites, equal or not | `FlatTriviality.UrsellSix`; for φ⁴ `DSTriviality.Six.U6_nonneg` |

The models may change with the spacing: any l_n > 0, any real b_n, any coupling up to the critical one. As in the paper, s is the integral of the flat two-point function over the unit ball.

**The argument** is that of the paper: the two bounds of the comparison lemma in a finite part of the half-space, with the weight z⁻³ ω^q; the sum ∑ a⁴ z⁻⁴ ω^{2q}, which is bounded and small outside a compact set, for all spacings with the same constants;
and inside the compact set the comparison with ℤ⁴ at M² = −2. For the limit of large volume, a lowered mass is written as a change of the single-spin law together with couplings below those of ℤ⁴. For U₆ the proof takes three copies of the model
and the combinations of the three spins with the cube roots of unity. The inequality is known (Shlosman 1986), and no novelty is claimed for this proof.

**What is not proved here.** (BD) itself. For a fixed law and a fixed coupling below the critical one it fails: the term y = x next to the wall is of order 1/a, while s → 0. So the theorem says nothing there; at a fixed critical coupling (BD) is open. Also not proved: that the limits are not zero; their covariance. The offset t is the bare one, and at a fixed coupling the masses −9/4 < M² < −2 stay open even if (BD) holds, as the paper explains.

## Decay near a wall, and a condition for (BD) at any coupling (Lemma `lem:walldecay` and Proposition `prop:wallcond` of `triviality_paper.tex`)

**This does not prove (BD) at a fixed coupling.** It replaces it by a condition on cubes without a wall, which is also not proved at a fixed coupling, for any model.

**To check this claim, read `DSTriviality/StatementWallCond.lean`**, one page that uses the definitions of `StatementAdSBF.lean`, and the types of `FlatTriviality.wall_decay : WallDecay` and `FlatTriviality.wall_cond : WallCond`.

Let φ_j be J times the two-point function in the cube {|x| < j} between its centre and the surface, summed over the bonds that leave the cube (`FlatTriviality.exitW`). Both statements hold for Ising spins and for every φ⁴ law with l > 0, up to the critical coupling.

| Statement | In Lean |
|---|---|
| If φ_j (6 + 2^α)/8 ≤ 1 − η for 1 ≤ j ≤ I, 0 < α ≤ 1, then in every finite set of sites above a wall J⟨φ_x φ_y⟩ ≤ C R⁻² min(1, h/R)^α min(1, h'/R)^α for 1 ≤ R ≤ 8I, with R the distance and h, h' the heights of x, y. The two heights may belong to different walls. C depends on α and η only | `FlatTriviality.WallDecay` |
| If φ_j ≤ θ < 8/(6 + √2) = 1.079… for all large j, uniformly along the sequence of models, and the size s of the flat field stays above a positive constant, then (BD) holds with some K and some q between 3/2 and 2 | `FlatTriviality.WallCond` |

**The argument** for the decay is that of the paper, with the same weight (h + η(r − R/8)₊)^α, but the iteration is replaced by a maximum principle (`DSTriviality.ExitG.maxp`, `DSTriviality.ExitG.one_factor`). Only the infrared bound and the inequality of Lieb are used, so Ising spins are covered
(`ExitLaw.lean`). The paper goes from the decay to (BD) with averages over hyperbolic spheres. Here the half-space is cut into four parts, and each is summed over dyadic shells (`DSTriviality.HalfDyad.half_sum`).

**What is not proved here.** That the condition on φ_j or the bound for s holds at a fixed coupling, or that the first implies the second. At the critical coupling φ_j ≥ 1 always. The set in `WallDecay` is finite; the bound for an infinite set follows because the two-point function increases with the set, and `WallCond` is for the infinite half-space.

The check of these files is described at the end of the section "One logarithm, with the lowest mode in the average".

## Anti-de Sitter space below bare mass² −2 at small coupling, without an open hypothesis (Theorem `thm:wall`(a) of `triviality_paper.tex`)

At a coupling that goes to zero slowly with the spacing, (BD) is proved, and with it the theorem of the section before the last. **This says nothing at a fixed coupling, where (BD) stays open.**

**To check this claim, read `DSTriviality/StatementAdSSmall.lean`**, one page that uses the definitions of `StatementAdS.lean`, `StatementAdSBF.lean` and `Statement.lean`, and the types of `FlatTriviality.bd_small : BDSmall`, `FlatTriviality.ads_small : AdsSmall` and `FlatTriviality.small_exist : SmallExist`.

| Statement | In Lean |
|---|---|
| For every q with 1 < q < 2 there are c₀, K > 0, common to all critical φ⁴ models, such that (BD) without the factor s holds in every finite set of sites with heights between 1 and H, if (l/J²)(1 + log(1 + H))² ≤ c₀ and L ≥ K | `FlatTriviality.BDSmall` |
| Under the same condition, for regions that exhaust the half-space, and bare mass² −2 − t with t K ≤ θ < 1: the size s of the flat field is between two positive constants, the variances are bounded, limits in law exist along subsequences, and all of them are Gaussian. There is no further hypothesis | `FlatTriviality.AdsSmall` |
| These limits are not zero: for f ≥ 0, f ≠ 0, the variance stays above a positive constant | `FlatTriviality.AdsSmall`, third part |
| Such sequences of models exist for all scales L_n → ∞, all offsets t_n ≥ 0 and every c₀ > 0 | `FlatTriviality.SmallExist` |

The regions are finite and have a largest height H. Their extent along the boundary is not restricted, so a box as in the paper is a special case.

**The argument** starts as in the paper, and then takes a shorter way. The common part is the Simon–Lieb inequality with an error term (Lemma `lem:rsl`; `DSTriviality.Exit.sl_up`, `DSTriviality.Exit.sl_low`), proved from the random walk representation, and the bound for the exit weight φ_j of a cube
at the critical coupling (`DSTriviality.Exit.mass_le`). The paper then uses the power decay near the faces of a cube and sums over layers. Here all sums over a cube or over the half-space are bounded by explicit functions that decrease on average in one step of
the exit walk (`DSTriviality.Exit.maxp`): a quadratic function, the logarithm of the distance to a face, and for (BD) itself the weight z^{q−1}(1 + |y|²)^{−q}. The results are φ_j ≤ 1 + C (l/J²)(1 + log(1 + j)) (`DSTriviality.Exit.ph_bound`, Proposition `prop:exit`),
the lower bound for the sum of the two-point function over a cube (`DSTriviality.Exit.NN_low`, the part of Lemma `lem:ratio` that is needed), and (BD) (`DSTriviality.Exit.row_slab`). The power decay of Lemma `lem:walldecay` is not used; it is proved separately, see the last section.

**What is not proved here.** The covariance of the limits and convergence without subsequences, which need a coupling that vanishes a little faster; see the next section. Anything at a fixed coupling, or for Ising spins. The infinite half-space at fixed spacing.
The constants are not computed, and they are far from optimal. The method is not new, see the references in Section `sec:decay` of the paper.

The 19 files of this section and of the previous one (from `SixComb.lean` to `BridgeSmall.lean` in the list at the end) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the new files through leanchecker and the 3933 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. The same session also checked the converted files (commit f6f1ee6): it rebuilt the project, compared the 19 new files with the earlier version, found only the three standard axioms, passed the 19 files through leanchecker and the 3944 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Anti-de Sitter space at and below bare mass² −2 at vanishing coupling: the free field (Theorem `thm:wall`(b) of `triviality_paper.tex`)

If (l/J²)(1 + log(1 + H))² tends to zero, the limits of the last section have a known covariance, and no subsequence is needed. **This says nothing at a fixed coupling.**

**To check this claim, read `DSTriviality/StatementAdSCov.lean`**, one page that uses the definitions of `StatementAdSSmall.lean` and `StatementAdS3.lean`, and the types of `FlatTriviality.ads_cov : AdsCov` and `FlatTriviality.cov_exist : CovExist`.

| Statement | In Lean |
|---|---|
| There is a universal K > 0 such that, for 1/2 < α ≤ 1 with α(1 − α)K ≤ 1 and bare mass² −2 − t_n, t_n → α(1 − α), the fields χ(f_1), …, χ(f_k) converge jointly in law to the free field on anti-de Sitter space with Δ = α + 1, the larger root of Δ(Δ − 3) = −2 − α(1 − α). Their covariances converge too. The normalisation is the one of the free field, 1/(4π²d²) at short distance | `FlatTriviality.AdsCov`, no further hypothesis |
| Such sequences of models exist for all scales L_n → ∞ and all offsets t_n ≥ 0 | `FlatTriviality.CovExist` |

For α = 1 this is bare mass² −2 and Δ = 2: in this regime the model with zero field at the boundary has the expected limit. The regions are finite and exhaust the half-space, as in the last section.

**The argument.** For M² = −2, the two-point function summed against the source of the smeared free covariance is compared with that covariance. Both change in the same way in one step of the exit walk of a cube of side ρL, up to errors of order ρ³ from
Taylor's formula and of the order of the coupling times log². The weight of (BD) decreases in such a step by a larger amount, of order ρ², so the difference is small against that weight (`FlatTriviality.cmp0`). This uses both sides of Lemma `lem:ratio` (`DSTriviality.Exit.ratio_two`).
For M² < −2 the resolvent of the lowered mass is added (`FlatTriviality.RR_cov`), and the two-point function differs from it by a bubble sum of the order of the coupling times a logarithm (`FlatTriviality.RR_two`; the lower bound is `low_fin`). The smearing is then removed (`FlatTriviality.cov_small`).
The paper takes a compactness argument instead.

**What is not proved here.** Anything at a fixed coupling, or for Ising spins. The infinite half-space at fixed spacing. A rate. K is not computed and it is large, so the masses are close to −2; nothing is said about masses near −9/4.

The ten files of this section (from `RatioTwo.lean` to `BridgeCov.lean`) were checked before their conversion by a second AI session, which had not written them. It rebuilt the project, passed the new files through leanchecker and the 4008 theorems then listed in `CheckAxioms.lean` through nanoda, and found only the three standard axioms. The same session also checked the converted files (commit ca1b0e9): it rebuilt the project, compared the ten new files with the earlier version, found only the three standard axioms, passed the ten files through leanchecker and the 4019 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Anti-de Sitter space with a coupling that vanishes faster than the spacing 

This is the Theorem of a note, `ads_weak_window.md`, which is not in this repository.

Take φ⁴ on the half-space in the box |x_i| ≤ N, 1 ≤ z ≤ N, with spacing a → 0, aN → ∞ and bare coupling l > 0 with lN → 0. Fix α > −1/2. The explicit site terms 6 + (h(z+1) + h(z−1))/h(z), h(z) = z^α, h(0) = 0, give the mass
M² = Δ(Δ − 3) of anti-de Sitter space with Δ = α + 1, and a special value in the first layer. With the first-order mass counterterm the scaling limit is the free field with this M² and this Δ. The cases −9/4 ≤ M² < −2, and the smaller
root Δ for −9/4 < M² < −5/4, are included.

**This is proved for every α > −1/2, without hypotheses on the free lattice model** (`FlatTriviality.weak_free_all`). So all M² ≥ −9/4 occur, with the larger root Δ, and with the smaller root for −9/4 < M² < −5/4.

For α = 0 and α = 1 there is a second, separate proof (`FlatTriviality.weak_free0`, `FlatTriviality.weak_free1`), with explicit covariances. Both have M² = −2, the conformally coupled mass, with Δ = 1 and Δ = 2. The site terms are then the
critical value 8, except that for α = 0 the first layer has 7.

**To check this claim, read `DSTriviality/StatementWeak.lean`**, two pages that use the definitions of `StatementAdS.lean` and `StatementAdS3.lean`, and the type of `FlatTriviality.weak_free_all`: `WeakFree α (greenA α)` for −1/2 < α. The derivation has two parts.
`FlatTriviality.weak_free`: for α > −1/2, `GreenBound α` and `GreenLimit α g`, which are Lemma 1 and Lemma 2 of the note and say nothing about the interaction, imply `WeakFree α g`. `FlatTriviality.green_bound_all` and `FlatTriviality.green_limit_all` prove these two statements
for every α > −1/2, with g = `greenA α`. This g is an explicit integral, and `Light.is_greenA` proves that it has the properties `FlatTriviality.IsGreen` of the covariance with this Δ. These properties determine the function: `FlatTriviality.greenA_only` proves, for every α > −1/2, that no other function of d > 0 has them. The proof uses the Wronskian of two solutions (`FlatTriviality.green_unique`). For α = 0 and α = 1 it is the elementary function G₁ or G₂ (`FlatTriviality.greenA_zero_one`).

| Statement | In Lean |
|---|---|
| Lemma 1, `FlatTriviality.green_bound_all`: the covariance C of the free model satisfies C(x,y) ≤ c r⁻²(zz′/(max(z,r) max(z′,r)))^α, r = max(1, \|x − y\|), for all boxes with the same c | `FlatTriviality.GreenBound` |
| Lemma 2, `FlatTriviality.green_limit_all`: g is the covariance with this Δ (`FlatTriviality.IsGreen`), and the covariances of the smeared free lattice fields converge to those of g | `FlatTriviality.GreenLimit` |
| Conclusion: the characteristic functions of (Φ(f₁), …, Φ(f_k)), Φ = zφ/a, converge at every point to those of the free field with covariance g, and so do the covariances | `FlatTriviality.WeakFree` |
| In the box, without a limit: \|⟨φ_xφ_y⟩ − C(x,y)\| is at most a constant times (lN)² times the size of C | `Weak4.weak_prop` with `FlatTriviality.ker_box` |

**The argument** is that of the note: integration by parts twice, the tree bound, a bootstrap in the coupling, three sums of the kernel, and Newman's inequalities. The box here has the same half-width N in all directions, and the note's
condition λR/a → 0 is lN → 0.

**The second proof for α = 0 and α = 1.** The two lemmas are proved by reflection in the wall, not by the theorem of Delmotte. The function 1/(|v|² + b) is superharmonic on ℤ⁴ for b ≥ 64. Added to or subtracted from its mirror image, a constant multiple of it bounds the
covariance of the box from above. With b = ε²/a² it is the covariance smeared over the distance ε, and the limits a → 0 and then ε → 0 give the free field.

**The two lemmas for every α > −1/2.** In the note, Lemma 1 rests on a theorem of Delmotte on random walks. The proof here does not use that theorem. The covariance in the continuum is an integral over s ∈ [−1, 1] of powers of
|x′ − y′|² + z² + z′² + b − 2zz′s with the weight (1 − s²)^α; b = ε²/a² smears it over the distance ε. On the lattice it solves the equation of the free model up to errors that are estimated by Taylor's formula (`Light.FL_op`). Two further
functions, one of them for the layers near the wall, dominate these errors (`Light.barrier`), and the maximum principle gives the bound and, with a → 0 and then ε → 0, the limit.

**What is not proved here.** Nothing is said about a fixed coupling or one that vanishes like 1/log(1/a), about Ising spins, the broken phase, correlations at the boundary, or real time. The model is close to a free one.

The files of this section were checked, before their conversion to the module system, by a second AI session, which had not written them: first the conditional result, then the two hypotheses for α = 0 and α = 1. It rebuilt the project, passed the new files through leanchecker and the 2439 theorems then listed in `CheckAxioms.lean` through nanoda. It read the statements and definitions, and the proof of the bound by reflection up to its last steps and the final derivation. It did not read every proof, and no human expert has read any of it. That session also checked the converted files (commit 2652da0): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 12 new files through leanchecker and the 2450 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The 13 files that prove the two lemmas for every α > −1/2 (from `LightTay.lean` to `LightLim.lean` in the list at the end) were added later. The same session checked them before their conversion: it rebuilt the project, passed them through leanchecker and the 2592 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions, the proof that `greenA α` satisfies `IsGreen (α + 1)`, and the final derivation. It did not read every proof. The same session also checked the converted files (commit 6ab7d5e): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 13 new files through leanchecker and the 2603 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. No human expert has read any of it.

## The broken phase: changed models, and what is equivalent to triviality

**The unchanged lattice in its broken phase stays open: nothing here shows that its scaling limits are Gaussian.** All systems are finite, and the theorems keep the assumptions listed below. Theorems B, 1 and 2 below are about lattices with an added term whose coefficient tends to zero, and Theorem C and Proposition 3 are equivalences. Theorem A holds for every lattice, but its bound is small only in a
large source. No statement here uses four dimensions. Theorems A, B and C are from a note `broken_phase_notes.md`, the rest from a note `transport_notes.md`; neither is in this repository.

**To check this claim, read `DSTriviality/StatementBroken.lean`**, two pages, for sequences of finite φ⁴ models with l > 0 and Ising models with any weights w > 0 and couplings that are ≥ 0 off the diagonal. Infinite lattices are not treated.
No result from the literature is a hypothesis: the GHS inequality in a source ≥ 0 (`ghs_cov`, `four_phi4`, `four_ising`) and the absence of zeros for complex sources with positive real part (Lee and Yang; `ly_phi4`, `ly_ising`) are proved.

| Statement | In Lean | Assumptions of the theorem itself |
|---|---|---|
| Theorem A: in a source J ≥ h > r > 0 the n-th cumulant of φ(f), \|f\| ≤ 1, is at most n! V_r r^(2−n), for n ≥ 2 | `broken_cumulants` | None |
| Theorem B: with (δ/2)X² added, δ → 0, the lattice is the average of a law and its mirror image. In that law, which is the field given s > 0, every weak limit of finitely many smeared fields is Gaussian after centring, and X > 0 with probability → 1 | `broken_two_vacua`; the generating functions are in `theorem_b` | V(1) bounded, δ m(1) → ∞ |
| Theorem C, the equivalence: for the unchanged lattice in a uniform source h₀ → 0, all weak limits of φ − ⟨φ⟩ are Gaussian if and only if V(h₁) − V(h) → 0 for all fixed 0 < h₁ < h | `broken_one_vacuum` | V(h₀) bounded |
| Theorem 1: with (δ/2)X² added, δ → 0, the field is the original lattice in a random uniform source s with a symmetric law; \|s\| > κ/2 with probability → 1, κ → ∞, and there all cumulants of order ≥ 3 tend to zero uniformly | `broken_square`; with explicit bounds for one lattice, `transport_one` | m(1) → ∞ |
| The path of sources, H′(s) = −(added couplings)·(means at s) with H(τ) given, exists, and the identity (3.2) for the change of the generating function along it | `exists_flow`, `transport_id` | None |
| Theorem 2: with (τ/2)∑∑ w w K φφ added, τ sup K → 0, the generating function is that of a Gaussian field up to o(1), uniformly in 0 ≤ f ≤ R, and every weak limit of finitely many smeared fields is a Gaussian law | `broken_kernel`, `GaussLim.limit`; for one lattice, `transport_two` | (B1), (B2), (B3), see below |
| Proposition 3, the expansion | `prop_three`, first part; for one lattice, `transport_three` | (B2), (B3), and the bound χ on the local response |
| Proposition 3, the equivalence: for the unchanged φ⁴ lattice with its mass parameter raised by τ → 0, all weak limits of φ − ⟨φ⟩ are Gaussian if and only if (E) holds | `broken_plain` | The same |

Theorem 1 depends on the unit of φ: m(1) → ∞ can be forced by rescaling. It is a statement about cumulants given s; the variance given s is not bounded above or below.

In Theorem B the field is centred with the mean of the original lattice in a uniform source t → ∞. The limit in Theorems B and C may be zero. In Theorem C "one vacuum" means the source h₀.

**The assumptions.** Here X = ∑ w_x φ_x, and m(h) and V(h) are the mean and the variance of X in the uniform source h. In Theorem 2 the lattice M is changed to M + s w w K, 0 ≤ s ≤ τ, in a uniform source h ≥ 0.
- (B1): τ sup K → 0.
- (B2): the variance of X in the source h is at most a fixed number V, for all these lattices, 0 ≤ s ≤ τ.
- (B3): τ ∑_y w_y K_xy ⟨φ_y⟩ ≥ L at every site x, with L → ∞, where the mean is that of the unchanged lattice M in the source h. In Proposition 3 it reads τ ⟨φ_x⟩ ≥ L.
- χ, in Proposition 3: ∑_z w_z ⟨φ_x; φ_z⟩ ≤ χ at every site x, along the whole path of lattices and sources, with χ fixed.
- (E): summed over the sites with the weights w and integrated over 0 ≤ s ≤ τ along the path of sources, the change of the local variance of φ_x when a source f is added is a linear plus a quadratic form in u up to o(1), for f = ∑ u_i f_i with finitely many fixed f_i ≥ 0, uniformly for u_i ≥ 0 in a bounded range.

In Proposition 3 the added term is (τ/2)∑ w_x φ_x², a change of the mass parameter, with τ → 0, and (B2) and (B3) are asked for this term. (B2) and (B3), the assumptions of Theorem B, and the condition in Theorem C are not proved for any lattice at large coupling.

**Definitions.** `st ρ K H` is the state with couplings K and source H. `lg` is log⟨exp φ(f)⟩, `cv` the truncated two-point function, `vr` a variance, `cu` a cumulant,
`bs` the change of the local variances in (E), `LinQuad` the property (E), `mX` and `vX` are m(h) and V(h), `plus` is the law of the field given s > 0, and `AllGauss` says that every weak limit, along every subsequence, of the joint laws of finitely many smeared fields with bounded test functions is Gaussian.

The convergence in law for test functions of both signs needs one more step: generating functions are known only for f ≥ 0. A case of Vitali's theorem (`vit`) carries the convergence to complex arguments with positive real part
(`gauss_char`), and Lévy's theorem from Mathlib gives the limit law.

**What is not proved here.** The localised version of Theorem B in `broken_phase_notes.md`; the sufficient condition (E′), the remark on two vacua and the choice of a range that tends to zero in `transport_notes.md`; the broken phase at zero source (Theorem C allows h₀ = 0, but asks that V(h₀) is bounded, which fails there if the two vacua move apart); infinite lattices. Light fields are not covered either.

The files of this section were checked, before their conversion to the module system, by a second AI session, which had not written them. It rebuilt the project, passed the first 21 files through leanchecker and the 2838 theorems then listed in `CheckAxioms.lean` through nanoda, compared the statements and definitions with the notes, and read the proofs of Theorem 1, of the identity (3.2), of the expansion in Proposition 3, and the last step of Theorem 2. It did not read every proof, in particular not those of the GHS inequality and of Lee and Yang. The same session checked Theorems B and C, also before their conversion: it rebuilt the project, passed the new and changed files through leanchecker and the 2868 theorems then listed through nanoda, compared the statements with the note, and read the proofs of both theorems, but not every lemma they use. The same session also checked the converted files (commit fd4f03c): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 24 new files through leanchecker and the 2879 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error. No human expert has read any of it.

## De Sitter and anti-de Sitter space in real time

**To check this claim, read `DSTriviality/StatementCurved.lean`**, which uses only Mathlib and the earlier statement files. `FlatTriviality.DeSitterFree` and `FlatTriviality.AntiDeSitterFree` are `FlatTriviality.de_sitter_free` and
`FlatTriviality.anti_de_sitter_free`, without hypotheses. They say that the theories in real time which belong to four Euclidean covariances are free scalar fields:

| Euclidean limit | Field in real time | Two-point function, b = X·Y, up to a constant factor |
|---|---|---|
| The sphere at the critical coupling and zero offset (`FlatTriviality.SphereFree`) | De Sitter space, M² = 2H² | 1/(8π²(1 − b)) |
| The even part of the whole-lattice model, seen in x₃ > 0 (`FlatTriviality.AdsConf` (b)) | Anti-de Sitter space, M² = −2, Δ = 1, energies ≥ 1 | −b/(4π²(b² − 1)) |
| The odd part of the same model (`FlatTriviality.AdsConf` (b)) | Anti-de Sitter space, M² = −2, Δ = 2, energies ≥ 2 | 1/(4π²(b² − 1)) |
| The same model without the split (`FlatTriviality.AdsConf` (a)) | (φ₁ + φ₂)/√2 with the two independent fields above | half the sum |

For each of them Lean has the following.

| Statement | In Lean |
|---|---|
| Both spaces are conformal to parts of Minkowski space, and their complex domains (Z = X + iY, Y timelike, to the future) map into the forward tube | `Mink.ch_tube`, `Mink.hc_tube` |
| A strongly continuous unitary representation of the isometries that preserve the direction of time: of O(1,4) for de Sitter space, of O(2,3) for anti-de Sitter space | `Mink.US_iso`, `Mink.US_mul`, `Mink.US_cont` |
| The vectors of real test functions in space-time: existence, covariance, totality | `Mink.exists_isV`, `Mink.wS_cov`, `Mink.wS_total` |
| At separated supports their inner products are the integrals of the two-point function, so fields at spacelike separation commute | `Mink.local_ip`, `Mink.pair_ww` |
| Euclidean points at positive time are points of the complex domain; their inner products are the reflected Euclidean covariance, and they generate the whole space | `Mink.sphere_orth`, `Mink.half_orth`, `Mink.particle` |
| Positive energy in anti-de Sitter space | `Mink.energy_ker` |
| Fock space: it is the space reconstructed from the Euclidean Gaussian field; unique vacuum, Weyl operators exp(iφ(f)), covariance, locality, cyclic vacuum | `Mink.free_theory` |
| The two-point functions solve the Klein–Gordon equation with M² = 2 and M² = −2 away from the light cones | `Mink.ws_wave` |

**Which masses and scales this covers.** Only the coupling J = J_c, fixed parameters of the single-spin law, and most scales, counted logarithmically, because the Euclidean limits are known only there. De Sitter
space: only M² = 2H², the conformally coupled mass. Anti-de Sitter space: only M² = −2, for the critical model on the whole lattice ℤ⁴ seen in the half-space, and its even and odd parts.

**What is not proved here.** Other masses, the light fields and the broken phase; J_n < J_c; the scales in E. The model on the half-space with zero field at the boundary, whose limit at bare M² = −2 is not
identified: only the bounds in `FlatTriviality.AdsConf` (c) are known. For de Sitter space, that the vacuum is a thermal state for a freely falling observer. For anti-de Sitter space, the energy on the Fock space (only the energies
of one particle are stated), and the universal cover, where time is not periodic. The unbounded operators φ(f) and their products. At overlapping supports the inner products of
the vectors `w f` are determined by the conditions, but they are not stated as the boundary value of W (the iε formula), unlike in the part "Minkowski space" of `Statement.lean`.

The files of this section were checked, before their conversion to the module system, by a second AI session, which had not written them. It rebuilt the project, passed the 17 new files through leanchecker and the 2376 theorems then listed in `CheckAxioms.lean` through nanoda, and compared the statements and definitions with the claim. It did not read every proof, and no human expert has read any of it. That session also checked the converted files (commit a64f2ae): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 17 new files through leanchecker and the 2294 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

## Real time and renormalisation: the folder `RealTime`

These files (461, without the module system) contain newer results. For each part `X` the file `RealTime/XStatement.lean` has the statements with comments that say what is not claimed, and `RealTime/XMain.lean` (for some theorems another file) the proofs. Nothing is assumed about the models, except the condition `Spread` in two families of theorems on anti-de Sitter space.
All limits are free fields. In most parts the limit a → 0 is taken in the Euclidean theory and then continued to real time; in the parts `Lat` and `LatW` the lattice models have a dynamics of their own, and its convergence is proved.

| Theorem | Statement |
|---|---|
| `RealTime.lattice_mass_to_real_time` (`Together.lean`) | φ⁴ at a small fixed coupling g and the critical point. There are r > 0, \|r − 1\| ≤ Cg, and Zs(a) between two constants times log(1/a)^(1/3), such that for every 0 < M² < 5 and a_n → 0 the lattice fields with bare masses 2 − (1 − M²/2) Zs(a_n) converge in law, for smooth test functions, to the Gaussian field on the sphere with covariance r(−Δ + M²)⁻¹, and this field continues to the free field of mass M on de Sitter space |
| `Heavy.all_mass_law`, `Heavy.off_exists` | The mass law for every M² > 0 and t_n of any sign, jointly in law and with all moments, with its converse; the limit is zero if and only if t_n/Zs(a_n) → −∞ |
| `Heavy.lattice_all_mass_to_real_time`, `Heavy.lattice_inner_all`, `Heavy.lattice_dynamics_all` | `lattice_mass_to_real_time`, `DsM.lattice_inner` and `DsM.lattice_dynamics` for every M² > 0 |
| `Soft.mass_const` | Zs(a)/log(1/a)^(1/3) → A(g) > 0 for every scale with the mass law, and A(g) = 2(9g/(8π²))^(1/3)(1 + O(g(1 + \|log g\|))) |
| `Soft.soft_law` | The term ½ Zs(a) a² V(ax) φ_x² on ℤ⁴, V ≥ 0 smooth with compact support, gives the Gaussian field with covariance r(−Δ + V)⁻¹; here Zs is half the scale of the sphere |
| `AdsM.ads_mass_law`, `AdsM.green_ok` | The mass law on the half-space for bare M² = −2 + m_n, m_n ≥ 0, φ⁴ at a small fixed coupling, critical: m_n/((A/2)log(1/a_n)^(1/3)) → M² + 2 gives the free field of mass M with Δ = 3/2 + √(9/4 + M²), with the converse, the case of infinite mass, and the theory in real Poincaré time; r and A are those of the sphere |
| `Soft.half_upper`, `Soft.wall_free`, `Wall.two_theory` | φ⁴ at a small fixed coupling, critical, half-space with zero field at the boundary, M² = −2: along every sequence of spacings the limit is √r times the free field with Δ = 2, which continues to the free theory on anti-de Sitter space with energies 0, 2, 3, … |
| `Wall.wall_below_*`, `Wall.wall_criterion_*`, `Wall.wall_slow_*` | For every law on most scales, and for small coupling on all: the half-space limits do not decay faster than the field with Δ = 2, at the boundary and in time; no gap in Poincaré time; and the limit has Δ = 2 if and only if the upper bound on the variance holds. `Wall.wall_free_of_upper` and `Wall.wall_free_of_soft` are conditional on this bound, which `Soft.half_upper` proves |
| `Lat.ising_theory`, `Lat.phi_theory` | Every lattice model on ℤ⁴ has a Hilbert space, a transfer matrix 0 ≤ T ≤ 1, and a unitary evolution determined by T; on the kernel of T, if any, it is the identity by convention |
| `Lat.ising_real_time`, `Lat.phi_real_time`, `Lat.small_real_time`, `Lat.limit_exists`, `Lat.scales_exist`, `Lat.sharp_exists` | At J_c the correlation functions of exp(iφ(h)) at sharp times and arbitrary real times converge to those of the free massless field on Minkowski space: on most scales, and for φ⁴ at small fixed coupling along every sequence |
| `Lat.*_ads_time`, `Lat.ads_whole`, `Lat.ads_seq` | The lattice evolution on the half-space in Poincaré time, and convergence of its matrix elements for one time, along subsequences |
| `Lat.words_small`, `Lat.words_free`, `Lat.poincare_all`, `Lat.*_words` | Several insertions at sharp times on the half-space: for φ⁴ at small fixed coupling and M² = −2 along every sequence, to the free field with Δ = 2, where the evolution is an isometry; for the other critical models on most scales along subsequences |
| `Lat.small_two_point`, `Lat.*_two_point`, `Lat.small_ads_two`, `Lat.*_ads_two` | Two-point functions of the unbounded fields at real times |
| `Scale.no_exceptional_scales`, `Scale.every_scale_real_time` | φ⁴ at a small fixed coupling l and the critical point: G(x) 4π²\|x\|² → r with 1 − Cl ≤ r ≤ 1. The limits on flat space, on the sphere for 0 ≤ t_n → 0, and the statements of `FlatTriviality.AdsConf` hold along every sequence of spacings, and so do the theorems in real time |
| `Scale.weak_coupling` | The same with r = 1 for critical models with l_n/J_n² → 0 |
| `Scale.light_log_zero`, `Scale.light_log_paper_zero` | With the additional conclusion M²_n → 0: the first, the theorem on the plain average in regions that grow slowly (`LightLog`); the second, Theorem `thm:lightlog`, where also the eigenvalue of the lowest mode tends to 1/2 |
| `Mass.bounded_mass_small` | `BoundedMassAt` of `StatementSmallCoupling.lean` for all small g, without `RGInput` |
| `Mass.mass_law`, `Mass.full_mass_law` | Bare mass 2 − t_n with t_n/Zs(a_n) → τ gives M² = 2(1 − τ), for −3/2 < τ < 1; the converse, in terms of the second moment of the average over the sphere; every 0 < M² < 5 is reached. (`mass_law`: t_n ≥ 0, M² ≤ 2; `full_mass_law`: also t_n ≤ 0, M² < 5) |
| `DsM.deSitter_all_masses`, `DsM.green_massive`, `DsM.two_pt_two`, `DsM.short_distance` | The free field on de Sitter space for every M² > 0, from its covariance on the sphere, which is that of −Δ + M² |
| `DsM.lattice_to_real_time`, `DsM.lattice_inner`, `DsM.lattice_dynamics` | For 0 < M² ≤ 2: convergence jointly with all moments, and lattice expectations as inner products and as values of the continued correlation functions |
| `DsM.observer_geometry`, `DsM.thermal_all_masses`, `DsM.relax_all_masses`, `DsM.no_lowest_energy`, `DsM.second_law`, `DsM.detector_all_masses`, `DsM.detector_formula` | For every M² > 0 and every freely falling observer: equilibrium at the temperature 1/2π, return to it, and a detector |
| `DsM.late_times`, `DsM.relax_rate`, `DsM.late_tail`, `DsM.late_commutator`, `DsM.critical_tail`, `DsM.heavy_rate`, `DsM.heavy_tail`, `DsM.field_tail` | Rates and leading terms at late times for M² < 9/4, M² = 9/4 and M² > 9/4 |
| `DsM.light_field`, `DsM.light_field_sphere`, `DsM.massless_walk`, `DsM.slow_relaxation` | The limit M² → 0 of two-point functions, after a → 0. No theory at M² = 0 is constructed |
| `Kms.de_sitter_*`, `Kms.minkowski_*`, `Kms.unruh_planck_holds`, `Kms.ising_thermal`, `Kms.phi_thermal` | De Sitter space with M² = 2, and wedges in Minkowski space for the massless field: the KMS condition, Planck's formula, Reeh–Schlieder, uniqueness of the equilibrium among vectors of the Fock space, rates, passivity; the last two give the KMS condition on de Sitter space starting from the lattice |
| `AdsT.time_*` | Half-space model with zero field at the boundary, 0 < J_n ≤ J_c, bare M² ≥ −2: limits along subsequences are Gaussian and have a theory in Poincaré time with positive energy and only one state of energy zero |
| `AdsT.below_*`, `AdsT.noise_*` | J_n ≤ J′ < J_c: white noise, the theory has only the vacuum |
| `AdsT.particle_*`, `AdsT.conf_time_*` | At J_c, on most scales, for bounded bare masses: the theory has particles; for M² = −2 also bounds for the covariance |
| `AdsT.spread_*` | The same for any sequence of couplings at most critical with bounded bare masses, **under the condition `Spread`** on block spins |
| `AdsT.rg_*`, `AdsT.rg_crit_*`, `AdsT.noise_rg`, `AdsT.theory_unique` | Changes of scale act on these theories; at J_c, on most scales, without anomalous dimension |
| `AdsT.free_time`, `AdsT.weak_time`, `AdsT.small_time` | The free fields with M² = Δ(Δ − 3), Δ > 1/2, in Poincaré time; they are limits at vanishing coupling |
| `Wick.fock_fields`, `Wick.*_minkowski`, `Wick.*_de_sitter`, `Wick.*_anti_de_sitter` | Unbounded field operators, all Wightman functions and their properties, and convergence of all n-point functions of the smeared lattice fields, at J_c on most scales. De Sitter space: M² = 2; anti-de Sitter space: M² = −2, from the model on the whole lattice, not the half-space model |
| `Spec.minkowski_spectrum`, `Spec.ads_energy`, `Spec.ads_two_fields`, `Spec.boundary_values` | The joint spectrum on Fock space, the energy on anti-de Sitter space, the fields with Δ = 1 and Δ = 2 together, two-point functions at real points |
| `Gap.*_transform`, `Gap.*_critA`, `Gap.*_critScales`, `Gap.*_sphereCrit*`, `Gap.*_confCrit`, `Gap.comparable_all`, `Gap.zetaBounds_all`, `Gap.critLaws` | The function ζ and the criterion of Theorem `thm:crit`(a), in units of ζ(a), on flat space, the sphere and the half-space, also for laws that change with a |
| `Gap.*_allScales`, `Gap.*_rotAsym`, `Gap.*_rotLaws`, `Gap.*_rotLimits` | Proposition `prop:rot`, and invariance under rotations of all limits for 0 < J_n ≤ J_c |
| `Gap.*_corrLen`, `Gap.*_gapLimits`, `Gap.*_massiveLimits` | The correlation length; limits with a mass gap |
| `Gap.lowUnique`, `Gap.lightOne` | φ⁴: at most one lowest mode; exactly one for small spacings along the sequences of Theorem `thm:light`, and that theorem with it |
| `Gap.reflPhi`, `Gap.reflIsing`, `Gap.reflMix`, `Gap.*_reflHalf`, `Gap.*_reflCont`, `Gap.*_reflCrit` | Theorem `thm:refl` for φ⁴, Ising and mixed systems, and its consequences for the half-space |

**What is not proved here.** The hypothesis `RGInput` for tori. At a fixed coupling that is not small, or for Ising spins: that the limit on the exceptional scales is the free field, the mass law, and light fields. The mass law with the mass in the couplings. The values of most constants, and rates. In anti-de Sitter space: which field the limit of the half-space model is, and its symmetries beyond those listed, except for φ⁴ at a small fixed coupling with bare M² ≥ −2; masses below −2 at a fixed coupling; (BD) at any fixed critical coupling; the condition `Spread` in general. In the limits with a mass gap it is not excluded that the theory contains only the vacuum. The symmetry-broken phase. On the lattice in real time: correlations of three or more unbounded fields at different times, rates, that T has no kernel, and any dynamics for the model on the sphere.

**How they were checked.** `CheckAxiomsRealTime.lean` lists the axioms of the 4773 named theorems; every one of the 10316 constants in these files uses only `propext`, `Classical.choice` and `Quot.sound`. AI sessions that had not written the files compared the statements with their descriptions, looked for vacuous or misleading statements, and recomputed some constants numerically. What they found was corrected and looked at again. They did not read every proof. The files were built from source, all of them were passed through leanchecker, and 207 main theorems through nanoda, without errors. No human has read them.

## How (S) avoids the monotonicity of |U₄|

The bound (S) needs W_rt ≤ 6λ ∑ G G G G, where W = |U₄| and the index rt means that local times r·t are switched on.

1. The tree bound W ≤ 6λ ∑ G G G G holds in every ferromagnetic model (`walk_tree`). It follows from the walk formula for W (`repU`), from
   0 ≤ G − G_t ≤ 2λ ∑ t_w G(k,w) G(l,w) (`dE_le`), and from cutting the walk at w (`cut_le`). It uses Griffiths and Lebowitz only.
2. The measure with local times rt is again such a model, with larger masses. So W_rt ≤ 6λ ∑ G_rt G_rt G_rt G_rt.
3. G_rt ≤ G by Griffiths' second inequality (`S2_time_le`).

So W_rt ≤ W is never needed; see `second_order`. In (L) it is needed, because there W_t itself has to be compared with W.

## Files

- `LightFields.lean`, `LightMoments.lean`: Lemma 2, Theorem 3 and its corollary.
- `OneLoop.lean`: separate steps of Theorem 4.
- `Tilt.lean`, `WickField.lean`, `OneLoopLaw.lean`: the law of y in Theorem 4, assembled.
- `Window.lean`: the coupling window and the growth of I₂.
- `Modes.lean`: the cut-off field as a finite Gaussian sum of modes, and its moments.
- `Cascade.lean`: variances of the Wick powers from a Poincaré inequality, with sums over modes in place of kernels.
- `BrascampLieb.lean`: convexity from the window, rotation invariance, and the three variance bounds.
- `SphereLaw.lean`: the harmonics on the sphere, and the law of y in Theorem 4.
- `HeavyFields.lean`: steps of Theorem 1, and the mode sum.
- `Comparison.lean`: the differential inequalities and the resolvent behind Lemma 1.
- `PhiFour.lean`: finite lattice φ⁴. Integrability, and the derivatives of G and U₄ in the pair coupling.
- `Correlation.lean`: Griffiths' first and Lebowitz' inequalities, Lemma 1, the cumulant bound.
- `Walk.lean`: sums over walks with local times; cutting a walk, and splitting it at its first v-step.
- `WalkRep.lean`, `WalkFacts.lean`: the random-walk representation, and the formulas for G and U₄.
- `WalkTree.lean`, `WalkPerturb.lean`: the four inequalities behind Theorem 6.
- `Propagator.lean`, `QuarticSteps.lean`: steps (1) and (2) of Theorem 6.
- `PropagatorIter.lean`, `QuarticFluct.lean`, `QuarticCov.lean`: first half of step (3) of Theorem 6.
- `PropagatorPair.lean`, `QuarticOsc.lean`, `QuarticVar.lean`: the rest of step (3).
- `LeeYang.lean`, `LeeYangPhi.lean`: the Lee–Yang property and Newman's inequalities for lattice φ⁴.
- `QuarticLaw.lean`: selection of the quartic law. `QuarticTilt.lean`: tilting. `QuarticLimit.lean`: the limit law of Y.
- `QuarticBare.lean`: the bare mass, and the theorem for reference models. `QuarticFlat.lean`: the reference models from (P).
- `Spin.lean`: spin models with any even single-site law; comparison of two laws; Griffiths' second inequality.
- `Folding.lean`, `SphereFold.lean`: the reflection argument, on finite sets and on ℤ^d in infinite volume.
- `Wells.lean`: comparison of φ⁴ spins with Ising spins.
- `SphereTree.lean`: the tree bound in the normalisation of `sphere_paper.tex`.
- `Currents.lean`: random currents on finite graphs, the switching lemma with a surgery or a depleted graph, exploring one edge.
- `CurrentGraph.lean`: connections in a current, and the coarse bound for spins.
- `Backbone.lean`: the backbone as an exploration, the chain rule, and the current off the backbone.
- `CurrentBlocks.lean`: the same statements for blocks of spins, with the factors 2J, 4J² and 8J².
- `CurrentCluster.lean`: the current off a cluster, and the bound for two connections.
- `CurrentCount.lean`: exchangeable blocks; mean and second moment of the weighted number of connected sites.
- `CurrentJoint.lean`: families of independent currents, joint switching, and Step 1 of the mixing proposition.
- `CurrentStepTwo.lean`: Step 2 for one current: the surgery from clusters, and connections off the backbone.
- `CurrentMixing.lean`: independence of the pairs, the bound on P[𝒢ᶜ], and the mixing proposition on a finite graph.
- `MixingBox.lean`: boxes in ℤ⁴, their boundary edges, and the bounds with (H1), (C1), (C2) inserted.
- `Mixing.lean`: the mixing proposition, conditional on the four-dimensional estimates.
- `MixingVar.lean`: the variance of N from (H1), `lem:far` and (P1) to (P4), and the mixing proposition with it.
- `MixingThm.lean`: choice of the scales from (C5), `lem:far` for a single site, `lem:move`, and the mixing theorem.
- `InterGeom.lean`, `InterProb.lean`, `Inter.lean`, `InterBox.lean`, `InterThm.lean`: `lem:inter` (deterministic part, rare events, moments on a finite
  graph, estimates in boxes, lower bound).
- `Scales.lean`: the scales ℓ_k and the sum over sets of annuli.
- `Clust.lean`: `prop:clust` and the choice of Δ.
- `Cover.lean`: the covering lemma.
- `FourPoint.lean`, `CoarseSwitch.lean`: the four-point function through currents, removal of sources, coarse switching.
- `FewAnnuli.lean`, `TreeSums.lean`, `TreePoint.lean`, `TreeBound.lean`: the proof of `thm:tree`.
- `SphereSums.lean`, `Slow.lean`, `SphereGood.lean`, `SphereLimit.lean`, `SphereCrit.lean`, `SphereFinal.lean`: from `tree_bound` to W/S² → 0 on the sphere.
- `Griffiths4.lean`, `IsingCur.lean`, `IsingBond.lean`: Griffiths' inequality for four spins, Ising correlations as ratios of current sums, and W/S² → 0 for the Ising
  bond model.
- `IsingNewman.lean`, `GaussLimit.lean`, `IsingState.lean`, `IsingGauss.lean`: Newman's inequalities for Ising spins, a criterion for Gaussian limits,
  infinite-volume states, and consequence (a).
- `IsingVar.lean`: the lower bound for the variance, consequence (b), and the convergence to the flat model.
- `GriffithsSimon.lean`, `BlockPhi.lean`, `PhiBlock.lean`: the φ⁴ law as a limit of blocks of Ising spins, by the Hubbard–Stratonovich formula, and finite φ⁴ systems as limits
  of block-spin systems.
- `PhiMoments.lean`, `PhiBond.lean`: a bound on the moments that does not depend on the volume, and W/S² → 0 for the φ⁴ site and bond models.
- `Uniform.lean`, `Weak.lean`: the supremum statements, uniform in the bare parameters; the bound at weak bare coupling.
- `PhiState.lean`, `PhiField.lean`, `PhiGauss.lean`, `PhiVar.lean`: infinite-volume states with unbounded spins, averages of the field, and consequences (a) and (b) for φ⁴.
- `Griffiths2.lean`: Griffiths' second inequality, the norm condition, the diagonal form of Lemma 1.

- `FlatResp.lean`, `FlatTest.lean`, `FlatIsing.lean`, `FlatPhi.lean`: the theorem of Aizenman and Duminil-Copin on flat space, from (C1) to (C6).
- `FoldFix.lean`, `FlatMMS.lean`: (C3). `Lieb.lean`: the inequality of Simon and Lieb.
- `ReflPos.lean`, `Hankel.lean`, `Waves.lean`, `Fourier4.lean`: reflection positivity and the monotonicity of the Fourier transform.
- `Torus.lean`, `SlideBound.lean`, `FldGibbs.lean`: the Fejér kernel, (C4), and its application to lattice models.
- `GradEst.lean`, `RegScale.lean`, `ManyReg.lean`, `BubGrow.lean`: the gradient estimate, (C5) and (C6).
- `CritPoint.lean`, `CritFin.lean`, `CritThm.lean`: the critical coupling, (C1) to (C6) there, and the theorems without hypotheses on the models.
- `CritSphere.lean`: the theorems on the sphere at the critical coupling, with (C1) to (C6) proved.
- `AddBonds.lean`: the inequality of Simon and Lieb with old and new bonds, for Ising spins, for φ⁴, and in infinite volume.
- `SmallShift.lean`: (R) for a small offset, and the local flat limit from (R).
- `CritSmall.lean`: the theorems on the sphere at the critical coupling for small offsets, and for larger ones without a continuity assumption.
- `NearExt.lean`, `NearBound.lean`, `PosTwo.lean`, `NearThm.lean`: the same for every sequence of couplings 0 < J_n ≤ J_c.
- `NonZero.lean`: the scaling limits on flat space are not zero.
- `Statement.lean`: the results on flat space with Mathlib only, in four parts: the theorem on one page, real time, the critical coupling, and Minkowski space.
- `Bridge.lean`: the derivation of the first part.
- `Exist.lean`: states and scaling limits exist, and the critical coupling is positive and finite, in the terms of `Statement.lean`.
- `BridgeMink.lean`: the derivation of the part on real time.
- `OSSemigroup.lean`, `OSKernel.lean`, `OSGauss.lean`: from Euclidean to real time for a reflection-positive Gaussian field.
- `FlatCov.lean`, `FlatLim.lean`: the covariances of the smeared fields, and their limit along a subsequence.
- `BridgeCrit.lean`: the derivation of the part on the critical coupling.
- `BridgeLorentz.lean`: the derivation of the part on Minkowski space.
- `ConeKernel.lean`, `ConeSpace.lean`, `ConeOps.lean`, `ConeEvol.lean`: the invariant measure on the light cone, and the one-particle space reconstructed from the covariance 1/|x − y|².
- `ConeLorentz.lean`, `ConePoinc.lean`: Lorentz invariance of the measure, and the representation of the Poincaré group.
- `ConeField.lean`, `ConeDense.lean`: the field in real time on the one-particle space.
- `Fock.lean`, `FockRec.lean`: Fock space, Weyl operators, and the identification with the reconstructed space.
- `ReflCur.lean`, `DCPSet.lean`, `DCPCrit.lean`, `DCPLow.lean`: random currents with reflections, the inequality of Duminil-Copin and Panis, and the lower bound at the critical coupling.
- `Conc.lean`, `Profile.lean`, `ProfLim.lean`: concavity of 1/Ĝ, and the profile 1/\|p\|² at small momenta.
- `Kern.lean`, `BoxLim.lean`, `Cells.lean`, `PosLim.lean`, `CovFree.lean`: from momentum space back to smeared fields.
- `Theta.lean`, `BadScale.lean`, `ScaleLim.lean`, `CritScale.lean`: the function θ, and the scales where it varies slowly.
- `StatementSphere.lean`, `BridgeSphere.lean`: the free field with M² = 2H² on the sphere, on two pages, and the derivation.
- `Stereo.lean`, `SphLap.lean`, `SphGreen.lean`, `SphRot.lean`: S⁴ in the stereographic chart, its surface measure and Laplace operator, the Green function of −Δ + 2, and rotations.
- `SphCov.lean`: the covariances of the averages on the sphere from the flat theorem.
- `StatementGrowth.lean`, `Growth.lean`: the lower bound for the growth of the two-point function in the mass (`prop:growth`), on one page, and the proof.
- `StatementTune.lean`, `Tune.lean`: every large enough response is reached by some offset, on one page, and the proof.
- `StatementSphere3.lean`, `SphOffset.lean`: the sphere with bare mass² 2 − t, t S₀ → 0, on one page, and the derivation.
- `StatementSphere2.lean`, `BridgeSphere2.lean`: the sphere with bare mass² at or above 2, on two pages, and the derivation.
- `SphTail.lean`, `SphFlat.lean`: Gaussian limits for infinite sums, and the critical flat model with the weight of the sphere.
- `StatementAdS.lean`, `BridgeAdS.lean`: Gaussian scaling limits in Euclidean anti-de Sitter space, on two pages, and the derivation.
- `UrsellCur.lean`, `UrsellMono.lean`, `UrsellPhi.lean`: the monotonicity of −U₄ in the couplings, for Ising spins and for φ⁴.
- `DomState.lean`, `DomGauss.lean`: states on a part of ℤ⁴ with smaller couplings and larger masses, and their Gaussian limits by comparison with ℤ⁴.
- `StatementAdS2.lean`, `BridgeAdS2.lean`: the limits in anti-de Sitter space are not zero, on one page, and the derivation.
- `ReflLow.lean`, `DomLow.lean`: the reflection inequality, and the lower bound for the two-point function on a part of ℤ⁴.
- `HalfSum.lean`, `LowEst.lean`: a sum over the half-space, and the estimate of the three terms.
- `StatementAdS3.lean`, `BridgeAdS3.lean`: the free fields at bare mass² −2 in anti-de Sitter space, on one page, and the derivation.
- `AdSGreen.lean`: the covariances of these free fields, by the method of images.
- `StatementWeak.lean`, `WeakModel.lean`, `BridgeWeak.lean`: anti-de Sitter space with a rapidly vanishing coupling, on two pages, the model, and the derivation from the two lemmas on the free model.
- `WeakProp.lean`, `WeakSums.lean`, `WeakField.lean`, `WeakGauss.lean`: the bound on the two-point function in the box, the sums of the kernel, and Gaussian limits of finite models.
- `FlatKer.lean`, `FlatRiem.lean`, `HalfGreen.lean`, `HalfLim.lean`, `HalfLim2.lean`: the two lemmas for α = 0 and α = 1: the comparison function, sums that become integrals, the bound by reflection, and the limit.
- `LightTay.lean`, `LightInt.lean`, `LightStep.lean`, `LightAlg.lean`, `LightOp.lean`, `LightEq.lean`: the two lemmas for every α > −1/2: Taylor's formula, the integrals over s, and the equation on the lattice with its errors.
- `LightRat.lean`, `LightBar.lean`, `LightGreen.lean`: the site terms, the function that dominates the errors, and Lemma 1.
- `LightAsy.lean`, `LightCont.lean`, `LightLat.lean`, `LightLim.lean`: the covariance of the free field at short and long distance, the limits in the continuum, the estimates on the lattice, Lemma 2 and the theorem.
- `GreenUniq.lean`: the properties `IsGreen` determine the function, for every α > −1/2.
- `StatementCurved.lean`, `BridgeCurved.lean`: the free fields in real time on de Sitter and anti-de Sitter space, and the derivation.
- `CurvKernel.lean`, `CurvQuad.lean`, `CurvVec.lean`: plane waves at complex points, the complex domains of both spaces, and the representation of the isometries.
- `CurvVol.lean`, `CurvWave.lean`, `CurvField.lean`, `CurvTotal.lean`, `CurvLocal.lean`: the invariant volume, the vectors of test functions in real time, totality, locality.
- `CurvEuclid.lean`, `CurvPart.lean`, `CurvEnergy.lean`, `CurvFock.lean`, `CurvCont.lean`: Euclidean points, the one-particle spaces with the split into Δ = 1 and Δ = 2, the energy, the Fock space.
- `CurvSphere.lean`, `CurvHalf.lean`: the link with the limits on the sphere and in the half-space.
- `SrcState.lean`, `Ghs.lean`, `GhsMono.lean`: states in a source, and the GHS inequality. `CxTools.lean`, `LySrc.lean`, `LyLaw.lean`: no zeros for complex sources.
- `SrcCum.lean`, `SrcMix.lean`, `Transport1.lean`: Theorem A of the broken-phase notes and Theorem 1 of the transport notes. `OdeGlob.lean`, `SrcPath.lean`, `Transport2.lean`, `CumReal.lean`, `Transport3.lean`: the path, the identity, Theorem 2 and the expansion of Proposition 3 for one lattice.
- `BrokenC.lean`: Theorem C. `PlusLaw.lean`, `BrokenB.lean`: the law of the random source, and Theorem B.
- `Vit.lean`, `GaussChar.lean`, `SeqGauss.lean`, `GaussConv.lean`: Gaussian limits from generating functions. `SeqLim.lean`, `PropThree.lean`, `StatementBroken.lean`: the theorems along sequences, and their statements for φ⁴ and Ising.
- `StatementRight.lean`, `BridgeRight.lean`: continuity of the two-point function at the critical point, on one page, and the derivation, with the theorems on the sphere that use it.
- `FieldCur.lean`, `FieldIneq.lean`, `FieldGhost.lean`: the inequality for Ising spins in a field. `Homog.lean`, `BlockField.lean`, `HomIneq.lean`, `PhiHom.lean`: homogeneous systems, blocks, and φ⁴.
- `MagCore.lean`, `SuscPower.lean`: the real analysis. `TorBox.lean`, `Susc.lean`, `HomGrow.lean`: tori and boxes, the susceptibility near the critical point.
- `CritTor.lean`, `CritPhi.lean`, `RightCrit.lean`: the magnetization at the critical point for Ising spins and φ⁴, and the continuity.
- `StatementStrict.lean`, `Strict.lean`: the critical coupling increases strictly with the mass, on one page, and the proof.
- `StatementCritSeq.lean`, `BridgeCritSeq.lean`: the critical limits for φ⁴ models that change with the scale, on one page, and the end of the derivation. `BadUnif.lean`, `CritSeq.lean`, `SphSeq.lean`, `SphSeqOff.lean`: the count of the exceptional scales, and the steps in flat space and on the sphere for sequences of laws.
- `StatementPoint.lean`, `PointLim.lean`, `BridgePoint.lean`: the critical two-point function point by point, on one page, the step from averages to points, and the derivation.
- `InfraBound.lean`: the infrared bound for one reflection, and J ⟨φ_0²⟩ ≤ C with a constant common to all even laws.
- `UnifFacts.lean`, `UnifLoc.lean`, `UnifSmall.lean`: (C1) to (C6) with common constants, the comparison with flat space at fixed distances, and the theorems on the sphere for parameters that change with the spacing.
- `StatementUnif.lean`, `BridgeUnif.lean`: the bounds on the critical two-point function with common constants, on one page, and the derivation.
- `StatementTuneAll.lean`, `TuneAll.lean`: the choice of the mass for a prescribed response, with one constant for all φ⁴ models, on one page, and the derivation.
- `StatementSphereAll.lean`, `HeavyAll.lean`: heavier fields on the sphere for φ⁴ models that change with the spacing, on one page, and the derivation.
- `StatementLawSeq.lean`, `LawSeq.lean`: flat space and anti-de Sitter space for φ⁴ models that change with the spacing, on one page, and the derivation.
- `StatementWall.lean`, `WallPhi.lean`, `StatementWallIsing.lean`, `WallGin.lean`, `WallIsing.lean`: the exact formulas for the effect of the wall on finite lattices.
- `StatementWallLim.lean`, `WallBox.lean`, `WallLim.lean`: the criterion for the half-space model in the limit, on two pages, and the proof.
- `StatementAdSBF.lean`, `BridgeBF.lean`: anti-de Sitter space below bare mass² −2 under the hypothesis (BD), on one page, and the derivation.
- `SixComb.lean`, `SixPoint.lean`: the sign U₆ ≥ 0 for Ising spins and φ⁴. `BFFin.lean`, `BFSum.lean`, `BFGauss.lean`: the bounds on a finite lattice, the sums over the half-space, and Gaussian limits from bounds for the model itself.
- `StatementAdSSmall.lean`, `BridgeSmall.lean`: anti-de Sitter space below bare mass² −2 at small coupling, without the hypothesis (BD), on one page, and the derivation.
- `LocTime.lean`, `RevSL.lean`, `LatSL.lean`: local times of the random walk representation, and the Simon–Lieb inequality with an error term on finite graphs and in ℤ⁴. `CubeExit.lean`, `MassStep.lean`: the exit kernel of a cube, and its mass at the critical coupling.
- `PhiBound.lean`, `PhiInd.lean`, `LowSize.lean`: the comparison functions, the bound for the mass by induction, and the lower bound for the sum over a cube. `PowSuper.lean`, `RowSlab.lean`: Taylor bounds, and the bound near the boundary.
- `StatementAdSCov.lean`, `BridgeCov.lean`: the covariance of the limits at vanishing coupling, on one page, and the derivation.
- `StatementWallCond.lean`, `BridgeWallCond.lean`: the decay near a wall and a condition for (BD) at any coupling, on one page, and the derivation. `ExitLaw.lean`, `WallDecay.lean`: exits from cubes for general single-spin laws and the decay lemma. `HalfDyad.lean`: the sum over the half-space.
- `RatioTwo.lean`, `CmpStep.lean`, `CmpSmall.lean`: the ratio of the sum over a cube and the second moment of its exit kernel, one step of the comparison, and the comparison at bare mass² −2. `SmoothG.lean`: the smeared free covariance as a smooth function.
- `FlowLow.lean`, `ResFin.lean`, `ResSmall.lean`, `CovSmall.lean`: the lower bound for a lowered mass, its error term, the resolvent at small coupling, and the limit of the covariances.
- `StatementRegion.lean`, `BridgeRegion.lean`: Gaussian scaling limits in arbitrary regions for bare masses at or above the conformally coupled one, on one page, and the derivation. `DomAll.lean`: the comparison for test functions that do not vanish outside the region.
- `StatementSphereLight.lean`, `BridgeLight.lean`: the law of the average of a light field on the sphere, on two pages, and the derivation. `SphLight.lean`: the limits that the quartic law needs, and the volume of the sphere.
- `RiemG.lean`, `FlatCmp.lean`, `FlatPt.lean`: Riemann sums with a power decay, and the critical two-point function against the free one at small coupling. `Cjn.lean`: the monotonicity of \|U₄\| for couplings and masses that depend on the site.
- `SphSum.lean`, `SphRow.lean`, `GapFin.lean`, `RefSph.lean`: sums over the sphere, the bounds for its two-point function, the gap, and the reference models.
- `StatementSphereModes.lean`, `BridgeModes.lean`: the other modes of a light field on the sphere, on two pages, and the derivation. `ModeSph.lean`, `FlatGen.lean`: the lattice model on the sphere, and its two-point function against smooth functions.
- `StatementSphereLow.lean`, `BridgeLow.lean`: the lowest mode tends to one uniformly on compact sets, on one page, and the derivation.
- `StatementSphereInf.lean`, `BridgeInfFinal.lean`: light fields in all regions that contain a large cube, and on the infinite lattice, on two pages, and the end of the derivation. `RegionGks.lean`, `RegionStep.lean`, `RegionAbs.lean`, `RegionSph.lean`: what changes when the region grows. `RegionLaw.lean`, `BridgeInf.lean`: the law of the average. `RegionGrow.lean`, `BridgeInfModes.lean`, `BridgeInfMain.lean`: exponential moments, the size of the cubes, and the other modes.
- `StatementSphereExact.lean`, `StatementSphereFull.lean`, `BridgeExact.lean`, `BridgeFull.lean`: light fields on the infinite lattice with the exact second moment and with the lowest mode of ℤ⁴, the statements and the ends of the derivations. `RegionMass.lean`: the second moment as a function of the mass, uniformly in the region. `ModeCompare.lean`, `ModeInf.lean`: the lowest modes of a cube and of larger regions, and the limit.
- `StatementSpherePaper.lean`, `BridgePaper.lean`: light fields on the infinite lattice as in the paper, with the lowest mode in the average, on one page, and the end of the derivation. `LowInfUnif.lean`: the lowest mode of ℤ⁴ tends to one uniformly on compact sets. `MassMode.lean`: the second moment against the lowest mode as a function of the mass.
- `StatementSphereLog.lean`, `BridgeLog.lean`: the law of the average with one logarithm, on one page, and the derivation. `LayerSum.lean`, `ScaleZ.lean`, `ScaleProf.lean`: the exit mass of a cube with one logarithm, sums over cubes of two sizes, and the two-point function relative to its own constant. `CmpZ.lean`, `RowZ.lean`, `RefZ.lean`: the comparison with the free field, the bounds on the sphere, and the reference models, all with this constant.
- `StatementSphereLogInf.lean`, `BridgeLogInf.lean`: the law of the average with one logarithm in regions of any size and on the infinite lattice, on one page, and the end of the derivation.
- `StatementSphereLogPaper.lean`, `BridgeLogPaper.lean`: the same with the lowest mode of ℤ⁴ in the average, on one page, and the end of the derivation. `ModeLog.lean`: the lowest mode tends to one, with one logarithm.
- `StatementFlatFree.lean`, `BridgeFlatFree.lean`: the free two-point function for λ log^(3/2) → 0, on half a page, and the derivation. `MomConv.lean`, `MomOde.lean`, `MomTor.lean`, `MomLat.lean`, `MomSup.lean`, `MomChoose.lean`, `MomPt.lean`, `MomFlat.lean`, `InfraAll.lean`: the proof.
- `UrsCluster.lean`, `UrsStar.lean`, `UrsInd.lean`, `UrsMono.lean`: the cluster of two spins, the truncated two-point function in a source, power series with nonnegative coefficients, and the signs and monotonicity of all Ursell functions for Ising spins.
- `StatementLightGap.lean`, `BridgeLightGap.lean`: Theorem `thm:lightgap` on one page, and the derivation. `FreeBd.lean`: the two-point function at bounded distances. `LightHyp.lean`: forms of the condition λ log^(3/2) → 0. `CmpGap.lean`: finite regions in this range.
- `UrsRad.lean`, `UrsEval.lean`, `UrsReal.lean`, `UrsLaw.lean`, `UrsPhi.lean`: from the power series to real and imaginary sources, for Ising spins and φ⁴. `UrsSkel.lean`, `UrsZero.lean`, `UrsTwo.lean`, `UrsDef.lean`: the mean in a signed source, the first zero, the two-point function in an imaginary source, and the equation for the mean.
- `StatementSmallCoupling.lean`, `BridgeSmallCoupling.lean`: bounded bare masses at a small fixed coupling, conditional on published theorems that are not in Lean, on two pages, and the end of the derivation.
- `SmallTor.lean`, `SmallFlat.lean`, `SmallCov.lean`: from the tori to the infinite lattice, the block averages with a mass shift K a², and the covariances with the constant Z.
- `SmallOde.lean`, `SmallFin.lean`, `SmallVol.lean`, `SmallSph.lean`, `SmallLim.lean`: the differential inequality in the offset, (R) in a finite system, large boxes, the states, and the limits.
- `SrcWalk.lean`, `SrcGhs.lean`: random-walk inequalities and the GHS inequality in an external field. `LowMode.lean`, `ModeG.lean`, `ModeTv.lean`: the lowest mode, the gap, and the effect of a mass on the other modes.
- `ModeCond.lean`, `ModeMix.lean`, `ModeLim.lean`, `ModeFull.lean`: the other modes in a fixed external field, the law as a mixture over such fields, and the limit theorems.
- `StatementMass.lean`, `BridgeMass.lean`: the critical mass and the continuity of the critical coupling, on one page, and the derivation.
- `MassSite.lean`, `MassPath.lean`, `MassCont.lean`: the moment inequality for one spin, the path on which mass and coupling grow together, and the critical coupling as a function of the law.
- `StatementFree.lean`, `BridgeFree.lean`: free boxes above the critical coupling, on half a page, and the derivation.
- `Wick4.lean`, `HalfFold.lean`, `HalfBox.lean`, `HalfStep.lean`, `BoxGrow.lean`: the inequality for four sites, the two halves of a box, and the growth from one scale to all larger ones.
- `BoxFirst.lean`, `BoxSuper.lean`: a free box at the critical coupling, the first scale, and the theorem for J > J_c.
- `StatementSphereR.lean`, `RCrit.lean`, `BridgeSphereR.lean`: the sphere from (R) alone, on one page, the proof that (R) implies t a² → 0, and the derivation.
- `StatementSphereR2.lean`, `BridgeSphereR2.lean`: several averages at once, and bounds for all offsets with (R) together, on one page, and the derivation.
- `StatementSphereR3.lean`, `BridgeSphereR3.lean`: the same for all critical φ⁴ laws at once, on one page, and the derivation.
- `StatementSphereTa.lean`, `BridgeTa.lean`: t a² → 0 for the site model with laws that change with a, and the derivation.
- `UnifTa.lean`, `UnifCrit.lean`, `UnifAll.lean`: what (R) says about the offset, two-point functions near criticality, and the theorems on the sphere, for all critical φ⁴ laws.
- `TileA.lean`, `TileB.lean`, `NearIsing.lean`: free energies and boxes of a fixed size, and φ⁴ laws close to the Ising model.
- `Challenge.lean`, `Solution.lean` (root folder): the statements on flat space with Mathlib only, and their proofs, for `lake comparator`.
- `ChallengeMinkowski.lean`, `SolutionMinkowski.lean` (root folder): the same for the massless free field at the critical coupling and on Minkowski space.
