# φ⁴ triviality in de Sitter and Minkowski

A Lean 4 formalisation of the triviality of four-dimensional lattice φ⁴ and Ising models: on flat Euclidean space, at the critical coupling also in real time on Minkowski, de Sitter and anti-de Sitter space, and, in a restricted range, on the four-sphere, which is Euclidean de Sitter space, and on the half-space model of Euclidean anti-de Sitter space.

"Trivial" means that every scaling limit is a Gaussian field, so there is no interaction left in the continuum.

> **Status.** The mathematics and the Lean code were written with AI (Claude). A second AI session, which had not written the code, checked it (see [Checking it](#checking-it)). No human expert has reviewed the Lean code.

**Paper (preprint):** Robson Christie and a few GPUs, *Triviality of four-dimensional φ⁴ and Ising scaling limits in Minkowski, de Sitter and anti-de Sitter space*, [PDF](triviality_paper.pdf), [LaTeX source](triviality_paper.tex), 24 December 2026. It contains results that are not in Lean; its Section S26 says which ones are.

## What is proved

| Setting | Result in Lean | Assumed |
|---|---|---|
| Flat space ℤ⁴, Euclidean | Scaling limits are Gaussian at and below the critical coupling, and not zero, for Ising spins and for φ⁴ with parameters that may change with the scale | Nothing about the models |
| Flat space, at the critical coupling | The scaling limit is the massless free field, with covariance c/\|x − y\|², on most scales, counted logarithmically | Nothing about the models |
| The same, point by point | The two-point function, divided by its value at distance L on an axis, tends to 1/\|u\|² at the points Lu, u ≠ 0, on most scales L, counted logarithmically | Nothing about the models |
| Flat space, near the critical coupling | The infinite-volume two-point function ⟨φ₀φ_x⟩ at zero field is, for each x, continuous in the coupling at the critical coupling, and for φ⁴ also in the mass parameter there | Nothing about the models |
| Flat space, φ⁴ | For fixed l the critical coupling increases strictly with the mass parameter μ, and it is continuous in l and μ together. For every l > 0 and J > 0 there is exactly one μ for which J is the critical coupling | Nothing about the models |
| Flat space, at a fixed coupling above the critical one | In the cube {−n, …, n}⁴ with free boundary, ⟨(∑ φ_x)²⟩/n⁶ → ∞. **This is weaker than long-range order, which is not proved** | Nothing about the models |
| Minkowski space, at the critical coupling | The theory in real time that belongs to this limit is the free massless scalar field, with its Poincaré symmetry and locality | Nothing about the models |
| Four-sphere (Euclidean de Sitter), at the critical coupling, offset t = 0 | The scaling limit is the free field with M² = 2H², on most scales, counted logarithmically | Nothing about the models |
| The same, for offsets t_n ≥ 0 with t_n S₀ → 0, for example t_n → 0; S₀ is the variance of the average over the sphere at t = 0, defined below | The same free field, M² = 2H² | Nothing about the models |
| Four-sphere | Scaling limits are Gaussian at the critical coupling, for a small bare offset 0 ≤ t ≤ t₀ | Nothing about the models |
| The same, for larger t | The normalised fourth cumulant tends to zero and scaling limits are Gaussian | **Bounded response (R)** |
| Four-sphere, φ⁴ with l > 0 and μ that change with the spacing in any way, each model at its critical coupling, 0 ≤ t ≤ t₀ with one t₀ for all of them | The normalised fourth cumulant tends to zero | Nothing about the models |
| The same, for any t ≥ 0 | The normalised fourth cumulant tends to zero and scaling limits are Gaussian | **Bounded response (R)** |
| Four-sphere, at the critical coupling, bare M² ≥ 2H², which may change with the spacing | Scaling limits are Gaussian, and not zero if the bare masses are bounded, for Ising spins and for φ⁴ with parameters that may change with the spacing | Nothing about the models |
| Euclidean anti-de Sitter space (half-space lattice), zero field at the boundary, couplings up to the flat critical one, bare M² ≥ −2 | Scaling limits of the field smeared inside the space are Gaussian, for φ⁴ with parameters that may change with the spacing and for Ising spins with the mass in the couplings | Nothing about the models |
| The same, with bounded bare masses, −2 ≤ M² ≤ B | The limits are not zero | Nothing about the models |
| The same, at the critical coupling and bare M² = −2, on most scales, counted logarithmically | The covariance lies between those of two known Gaussian fields. **Which free field the limit is, is not proved** | Nothing about the models |
| The effect of the wall, **finite lattices only** | An exact formula for the difference between the two-point function on the half-space and that on the whole lattice minus its mirror image. **Whether this difference vanishes in the limit is not proved** | Nothing about the models |
| The half-space model at the critical coupling and bare M² = −2, on most scales, counted logarithmically | An equivalence: the limit is the free field with Δ = 2 if and only if the correction terms in these formulas vanish in the limit. **Whether they vanish is not proved** | Nothing about the models |
| φ⁴ on the half-space lattice with a coupling that vanishes faster than the spacing, and an explicit mass counterterm, every M² ≥ −9/4 | The scaling limit is the free field with this mass, with the larger Δ, and for −9/4 < M² < −5/4 also with the smaller Δ, depending on the site terms | Nothing about the models |
| De Sitter space in real time, at the critical coupling, M² = 2H², on most scales, counted logarithmically | The theory in real time that belongs to the limit on the sphere is a free scalar field | Nothing about the models |
| Anti-de Sitter space in real time, at the critical coupling, M² = −2, on most scales, counted logarithmically | For the critical model on the whole lattice ℤ⁴ seen in the half-space, and for its even and odd parts: free scalar fields. **Not for the half-space model with zero field at the boundary** | Nothing about the models |
| Euclidean anti-de Sitter space, φ⁴ with zero field at the boundary, at the critical coupling, bare M² = −2 − t with 0 ≤ t K ≤ θ < 1, **only at a small coupling**: (l/J²)(1 + log(1 + H))² ≤ c₀, where H is the largest height of the region in lattice units | Scaling limits are Gaussian along subsequences, and not zero. **Nothing at a fixed coupling** | Nothing about the models |
| The same, bare M² = −2 − t with t ≥ 0 and t K s ≤ θ < 1, where K is the constant in (BD) and s the size of the field on ℤ⁴, any coupling up to the critical one | Scaling limits are Gaussian, possibly zero | **Decay near the boundary (BD), which is open at a fixed critical coupling and fails at a fixed coupling below it** |
| Broken phase, **finite systems and changed models only** | With an added term whose coefficient tends to zero, the field in a source is asymptotically Gaussian. For the unchanged lattice, Gaussian limits are only shown to be equivalent to other properties, which are not proved. **Whether the unchanged lattice has Gaussian limits in its broken phase stays open** | **Conditions on the lattices, see [below](#the-broken-phase-changed-models-only)** |

### Flat space

This is a version of Theorem 1.2 of Aizenman and Duminil-Copin [ADC]. The theorem and the strategy of the proof are theirs.

Take the nearest-neighbour model on ℤ⁴ with free boundary conditions, with either Ising spins ±1 or real spins with single-site density proportional to exp(−l φ⁴ − ½ μ φ²), for any fixed l > 0 and real μ. Let J_c be its critical coupling, defined as the supremum of all J for which ∑_x ⟨φ_0 φ_x⟩ is finite. Take couplings 0 < J_n ≤ J_c and scales L_n → ∞, and consider the averages

    T_f = Σ_n^(−1/2) ∑_x f(x/L_n) φ_x,    f continuous with compact support,

in the infinite-volume state, where Σ_n is the variance of the sum of the spins in the box of size L_n. Then every limit in law of (T_{f_1}, …, T_{f_k}) is a centred Gaussian vector, and such limits exist along every subsequence.

| | Ising | φ⁴ |
|---|---|---|
| Limits are Gaussian, J_n ≤ J_c | `Flat.ising_near_gaussian` | `Flat.phi_near_gaussian` |
| Limits are not zero | `Flat.ising_near_nonzero` | `Flat.phi_near_nonzero` |
| Limits exist along subsequences | `Flat.ising_near_limits` | `Flat.phi_near_limits` |
| The case J_n = J_c | `Flat.ising_crit_gaussian` | `Flat.phi_crit_gaussian` |

These are statements about the joint law of finitely many averages. A random field on ℝ⁴ is not constructed. "Gaussian" allows variance zero: Lean states it as "every linear combination of the components has a centred normal law, possibly with variance zero". That the limits are not zero is a separate theorem: if g = ∑ c_i f_i ≥ 0 and g ≥ 1 on [−1,1]⁴, then the limit of T_g has variance at least 1.

The theorems are in [NearThm.lean](DSTriviality/NearThm.lean), [NonZero.lean](DSTriviality/NonZero.lean) and [CritThm.lean](DSTriviality/CritThm.lean), in the namespace `DSTriviality`.

**To check the claim, read [Challenge.lean](Challenge.lean).** It states ten theorems with Mathlib only, without the project's own definitions: for Ising and for φ⁴, that every scaling limit is Gaussian, that the limits are not zero, that they exist along subsequences, that infinite-volume states exist, and that the critical coupling is positive and finite. Each `sorry` in that file is a placeholder, not a gap in a proof: the format of the [Palomar registry](https://palomar-registry.org/) asks for a file of statements without proofs. [Solution.lean](Solution.lean) proves all ten, without `sorry`. They are derived from the theorems above in [Bridge.lean](DSTriviality/Bridge.lean) and [Exist.lean](DSTriviality/Exist.lean).

**Differences from the original theorem:**
- *Order of limits.* The original lets the size of the box and L go to infinity together. Here the infinite-volume state comes first, and then L_n → ∞.
- *Parameters.* The original lets the parameters of the model change along the sequence. In the theorems above J_n may change, up to J_c, but l and μ stay fixed. For φ⁴ they may also change, see the next paragraph.
- *Critical coupling.* The original defines it by the correlation length, and here it is defined by the finite sum above. The two agree by standard arguments, which are not in Lean.
- *Rate.* The original bounds the fourth cumulant with a power of log L. The theorems here are about limits only.
- *Correlation length.* No relation between L_n and the correlation length is needed here.

**φ⁴ with parameters that change along the sequence.** Let l_n > 0 and μ_n change with L_n in any way, with 0 < J_n ≤ J_c, where J_c is the critical coupling of the n-th model. Then every scaling limit is Gaussian, and not zero in the sense above (`FlatTriviality.flat_seq` in [LawSeq.lean](DSTriviality/LawSeq.lean)). Nothing is assumed about the models. To check this, read [StatementLawSeq.lean](DSTriviality/StatementLawSeq.lean), one page; it also has the results of this kind for anti-de Sitter space. This theorem is not one of the ten in `Challenge.lean`.

### The critical coupling: the massless free field

The theorem above says that the limits are Gaussian, but not which Gaussian field they are. At J_n = J_c this is settled for most scales. There is a set E of natural numbers of density zero, which depends on the model, such that along all scales L_n → ∞ with ⌊log₂ L_n⌋ outside E every T_f converges in law to a centred Gaussian variable with variance

    c ∬ f(x) f(y) / |x − y|² dx dy.

This is the massless free field. It is invariant under all rotations. No subsequence is taken. "Most scales" is meant logarithmically: one exponent j in E removes all L with 2^j ≤ L < 2^(j+1).

The theorems are `FlatTriviality.crit_free_ising` and `FlatTriviality.crit_free_phi` in [BridgeCrit.lean](DSTriviality/BridgeCrit.lean). The form of the covariance comes from reflection positivity in coordinate and diagonal planes, a mechanism due to Qiu [Q], who treats three dimensions, together with an averaged form of a lower bound of Duminil-Copin and Panis [DP]. We have not established whether the four-dimensional result is in the literature.

**Point by point.** On the same kind of scales the critical two-point function G itself, not only its averages, has this form: G(x_n)/G(L_n e₀) → 1/|u|² whenever x_n/L_n → u ≠ 0, where e₀ is the unit vector on an axis (`FlatTriviality.point_ising`, `FlatTriviality.point_phi` in [BridgePoint.lean](DSTriviality/BridgePoint.lean)). To check this, read [StatementPoint.lean](DSTriviality/StatementPoint.lean), one page. It says nothing about the size of G(L e₀), or about the exceptional scales.

**Bounds with constants common to all models.** There are constants C and c > 0 such that for Ising spins and for every φ⁴ model with l > 0, at its critical coupling J, the two-point function satisfies 1/8 ≤ J G(0) ≤ C and c/|x|³ ≤ J G(x) ≤ C/|x|² for x ≠ 0 (`FlatTriviality.unif_bounds` in [BridgeUnif.lean](DSTriviality/BridgeUnif.lean), stated in [StatementUnif.lean](DSTriviality/StatementUnif.lean)). These bounds are known; the theorems on the sphere for parameters that change with the spacing use them.

### The critical coupling as a function of the parameters

For φ⁴ with fixed l > 0 the critical coupling increases strictly with the mass parameter μ (`FlatTriviality.strict_mass`). At the critical coupling the sum ∑_x ⟨φ₀φ_x⟩ is infinite, for φ⁴ and for Ising spins (`FlatTriviality.inf_phi`, `FlatTriviality.inf_ising`). The theorems are in [Strict.lean](DSTriviality/Strict.lean). To check this, read [StatementStrict.lean](DSTriviality/StatementStrict.lean), one page. It is not shown by how much the critical coupling increases.

The critical coupling is also continuous in l > 0 and μ together (`FlatTriviality.coupling_cont`). For every l > 0 and J > 0 there is exactly one critical mass parameter μ_c, that is, one μ for which J is the critical coupling, and ∑_x ⟨φ₀φ_x⟩ at J is finite exactly for μ > μ_c (`FlatTriviality.crit_mass`). If l and J converge to positive limits, the critical mass parameters converge to that of the limit (`FlatTriviality.mass_lim`). The theorems are in [BridgeMass.lean](DSTriviality/BridgeMass.lean). To check this, read [StatementMass.lean](DSTriviality/StatementMass.lean), one page. Nothing is said about the two-point function above the critical coupling.

### Continuity at the critical point

With free boundary conditions and at zero field, the infinite-volume two-point function ⟨φ₀φ_x⟩ on ℤ⁴ is, for each x, continuous in the coupling at the critical coupling, from both sides, for Ising spins and for φ⁴ with any l > 0 (`FlatTriviality.cont_ising`, `FlatTriviality.cont_phi`). For φ⁴ with the coupling fixed at its critical value it is also continuous in the mass parameter there (`FlatTriviality.cont_mass`). To check this, read [StatementRight.lean](DSTriviality/StatementRight.lean), one page; the theorems are in [BridgeRight.lean](DSTriviality/BridgeRight.lean).

The proof is a variant of that of Aizenman and Fernández (J. Stat. Phys. 44, 1986). There is no rate, and no uniformity in x or in the parameters.

### Free boxes above the critical coupling

At a fixed coupling J > J_c, for Ising spins and for φ⁴ with fixed l > 0 and μ, take the cube {−n, …, n}⁴ with free boundary. Then ⟨(∑ φ_x)²⟩/n⁶ → ∞ (`FlatTriviality.free_growth_ising`, `FlatTriviality.free_growth_phi` in [BridgeFree.lean](DSTriviality/BridgeFree.lean)). This is weaker than long-range order, for which this second moment is of order n⁸; long-range order is not proved here. To check this, read [StatementFree.lean](DSTriviality/StatementFree.lean), half a page. We have not established whether this result is in the literature.

### Real time and Minkowski space

**At the critical coupling.** The quantum theory in real time that belongs to the covariance c/|x − y|² is the free massless scalar field on Minkowski space (`FlatTriviality.minkowski_free` in [BridgeLorentz.lean](DSTriviality/BridgeLorentz.lean)). Lean constructs the Fock space and shows that it is the space reconstructed from the Euclidean field, with a unitary representation of the Poincaré group (transformations that preserve the direction of time), a unique vacuum, and a field that is covariant and commutes at spacelike separation. So for most scales, counted logarithmically, the scaling limits of the critical models have no interaction in real time either.

**To check this, read [ChallengeMinkowski.lean](ChallengeMinkowski.lean).** It states six theorems with Mathlib only: the convergence to the massless free field and the existence of infinite-volume states, each for Ising and for φ⁴, the properties of the covariance, and the free field on Minkowski space. Its six `sorry` are placeholders too, and [SolutionMinkowski.lean](SolutionMinkowski.lean) proves all six.

**At and below the critical coupling, less is known.** For 0 < J_n ≤ J_c the limits along subsequences have a Hilbert space with a vacuum and a unitary time evolution with positive energy, without interaction (`FlatTriviality.real_time_ising`, `FlatTriviality.real_time_phi` in [BridgeMink.lean](DSTriviality/BridgeMink.lean)). Lorentz invariance is not proved there, nor that the theory contains more than the vacuum.

**What is not covered:**
- *The exceptional scales.* Nothing is proved about the scales in E beyond the limits being Gaussian, and E is not computed.
- *Couplings that approach J_c from below.* The massless free field is identified only at J_n = J_c.
- *A rate of convergence*, and parameters l, μ that change along the sequence.
- *Field operators.* The field on Minkowski space is given by the unitary operators exp(iφ(h)). The unbounded operators φ(h), Wightman functions of order above two, and the joint spectrum of energy and momentum on the Fock space are not treated.

### The four-sphere

The sphere is put on the lattice in stereographic coordinates, with lattice spacing a → 0. A local term of bare strength t ≥ 0 lowers the mass from its conformally coupled value, M² = 2H². The results here are at the critical coupling J_c. The parameters l and μ are fixed, except where it is said that they may change with the spacing.

**t = 0: the limit is identified.** On most scales, counted logarithmically, the averages converge to the free field with M² = 2H², which is invariant under all rotations of the sphere (`FlatTriviality.sphere_free_ising`, `FlatTriviality.sphere_free_phi`, `FlatTriviality.conformal_field` in [BridgeSphere.lean](DSTriviality/BridgeSphere.lean)). This lattice model is a definition: it is the flat critical model written in stereographic coordinates, so its spacing on the sphere varies from point to point, and the result is the flat one carried over to the sphere.

**Offsets that vanish: the same limit.** Let the bare mass be M² = (2 − t_n)H² with t_n ≥ 0 and t_n S₀ → 0, where S₀ is the second moment of the average over the whole sphere at t = 0, for the field √J φ/a. S₀ is bounded, so t_n → 0 is enough. On the same kind of scales the limit is again the free field with M² = 2H² (`FlatTriviality.near_phi_site`, `FlatTriviality.near_phi_bond` and `FlatTriviality.near_ising` in [SphOffset.lean](DSTriviality/SphOffset.lean)). To check this, read [StatementSphere3.lean](DSTriviality/StatementSphere3.lean), one page. It says nothing about a fixed t > 0.

**Small t: nothing is assumed about the models.** There is a t₀ > 0 such that for 0 ≤ t ≤ t₀ the normalised fourth cumulant tends to zero and the scaling limits are Gaussian (`Flat.ising_small`, `Flat.phi_small`, `Flat.ising_small_b`, `Flat.phi_small_b`). The number t₀ is not computed. In these theorems it depends on l and μ; for φ⁴ there is also one t₀ for all l > 0 and μ, see below. It is not shown that a fixed bare t changes the mass of the limit. So the result for small t may cover only the conformally coupled field, M² = 2H².

**Larger t: one assumption.** The same holds for any t_n ≥ 0 if

- **(R)** the response of the field to a uniform source stays bounded, in units of the variance of the critical model, with one bound for the whole sequence.

Then t_n a_n² → 0, the normalised fourth cumulant tends to zero (`Flat.ising_sphere_R`, `Flat.bond_sphere_R`, `Flat.site_sphere_R` in [RCrit.lean](DSTriviality/RCrit.lean)), and for every continuous h ≥ 0 on the sphere that is not zero everywhere, the average of the field against h, divided by its standard deviation, converges in law to a standard Gaussian variable (`FlatTriviality.sphere_reg_ising`, `FlatTriviality.sphere_reg_site`, `FlatTriviality.sphere_reg_bond` in [BridgeSphereR.lean](DSTriviality/BridgeSphereR.lean)). To check this, read [StatementSphereR.lean](DSTriviality/StatementSphereR.lean), one page.

Two more results hold from (R) alone:
- *Several averages.* For continuous functions h_1, …, h_k of any sign, the joint laws of the averages, divided by the standard deviation of the average over the whole sphere, have limits along subsequences, and every limit is a centred Gaussian vector, possibly degenerate (`FlatTriviality.reg_vec_ising`, `FlatTriviality.reg_vec_site`, `FlatTriviality.reg_vec_bond`).
- *All offsets together.* The bounds are uniform over all t ≥ 0 that satisfy (R) with a given constant (`FlatTriviality.reg_unif_ising`, `FlatTriviality.reg_unif_site`, `FlatTriviality.reg_unif_bond`).

These theorems are in [BridgeSphereR2.lean](DSTriviality/BridgeSphereR2.lean), stated in [StatementSphereR2.lean](DSTriviality/StatementSphereR2.lean), one page.

(R) is not proved here for a given larger t. Condition (R) is a normalisation: there is a Σ₀ such that for every spacing a ≤ 1 and every Σ ≥ Σ₀ some t ≥ 0 makes the largest response equal to Σ S₀ (`FlatTriviality.tune_phi_site`, `FlatTriviality.tune_phi_bond` and `FlatTriviality.tune_ising` in [Tune.lean](DSTriviality/Tune.lean), stated in [StatementTune.lean](DSTriviality/StatementTune.lean)). For φ⁴ one Σ₀ serves for all l > 0 and μ (`FlatTriviality.tune_all_site`, `FlatTriviality.tune_all_bond` in [TuneAll.lean](DSTriviality/TuneAll.lean), stated in [StatementTuneAll.lean](DSTriviality/StatementTuneAll.lean)). So there are sequences of models with (R), but it is not shown which mass or covariance a limit has. Condition (R) excludes light fields and the symmetry-broken phase, so **nothing is said about those**.

The theorems for small t are in [CritSmall.lean](DSTriviality/CritSmall.lean). The proof for larger t uses the [continuity at the critical point](#continuity-at-the-critical-point) and the result on [free boxes above the critical coupling](#free-boxes-above-the-critical-coupling).

**Parameters that change with the spacing.** For φ⁴ let l_n > 0 and μ_n change with the spacing in any way, with each model at its own critical coupling. The mass is in a site term or in the couplings. Let t_n ≥ 0 be arbitrary and assume (R) with one constant. Nothing else is assumed about the models. Then
- for every continuous h ≥ 0 that is not zero everywhere, the average against h, divided by its standard deviation, converges in law to a standard Gaussian variable (`FlatTriviality.all_gauss_site`, `FlatTriviality.all_gauss_bond`);
- the result on several averages holds too (`FlatTriviality.all_vec_site`, `FlatTriviality.all_vec_bond`);
- the bounds are uniform over all l > 0, all μ and all t ≥ 0 that satisfy (R) with a given constant (`FlatTriviality.all_unif_site`, `FlatTriviality.all_unif_bond`).

These theorems are in [BridgeSphereR3.lean](DSTriviality/BridgeSphereR3.lean). To check this, read [StatementSphereR3.lean](DSTriviality/StatementSphereR3.lean), one page. With the mass in the couplings also t_n a_n² → 0 (`FlatTriviality.all_offset_bond`); with the mass in a site term this is not shown when the parameters change.

For 0 ≤ t_n ≤ t₀, with one t₀ > 0 for all these models, (R) is proved, so there nothing is assumed (`Flat.phi_seq_small`, `Flat.phi_small_unif` in [UnifSmall.lean](DSTriviality/UnifSmall.lean)). It is not shown that a fixed t changes the mass of the limit. (R) itself is an assumption for larger t, and there is no rate. Light fields and the broken phase stay open here too.

**Heavier fields, bare M² ≥ 2H²: nothing is assumed about the models.** Take any sequence of spacings a_n → 0 and any bare masses M_n² ≥ 2H², which may change with the spacing. The mass is in a site term or in the couplings for φ⁴, and in the couplings for Ising spins. Then every scaling limit of the averages over the sphere is Gaussian, and such limits exist along subsequences. If the bare masses are bounded, the limits are not zero: for a continuous h ≥ 0 that is not zero everywhere, the variance of the average stays above a positive constant, in units of the variance at M² = 2H² of the average over the whole sphere. No scales are excluded. It is not shown which Gaussian field the limit is; M² is the parameter in the lattice action, not the mass of a limit. For φ⁴ the parameters l and μ may change with the spacing too, in any way, with each model at its own critical coupling. For bounded bare masses the lower bound for the variance then has one constant for all these models (`FlatTriviality.heavy_seq_site`, `FlatTriviality.heavy_seq_bond`, `FlatTriviality.heavy_low_site`, `FlatTriviality.heavy_low_bond` in [HeavyAll.lean](DSTriviality/HeavyAll.lean), stated in [StatementSphereAll.lean](DSTriviality/StatementSphereAll.lean)). For fixed parameters the theorems are `FlatTriviality.heavy_phi_site`, `FlatTriviality.heavy_phi_bond` and `FlatTriviality.heavy_ising` in [BridgeSphere2.lean](DSTriviality/BridgeSphere2.lean). To check this, read [StatementSphere2.lean](DSTriviality/StatementSphere2.lean), two pages that use the definitions of [StatementSphere.lean](DSTriviality/StatementSphere.lean) and [StatementAdS.lean](DSTriviality/StatementAdS.lean).

**What is not covered:** the limit for a fixed t > 0 and other masses below 2H² without assumptions, the limit field for parameters l and μ that change with the spacing, light fields, the broken phase, the exceptional scales, and other lattices on the sphere. These results are about the Euclidean sphere. For real time see [below](#de-sitter-and-anti-de-sitter-space-in-real-time); it covers only M² = 2H².

### Euclidean anti-de Sitter space

Four-dimensional Euclidean anti-de Sitter space is the half-space z > 0 with the metric (dx² + dz²)/z². The lattice is the part x₃ > 0 of ℤ⁴, and the spins outside it are zero. In units of the curvature radius, a bare mass M² adds the term ½ J (M² + 2) φ_x²/x₃² to the flat nearest-neighbour action. For Ising spins such a term does nothing, so there the mass is put into the couplings, J·max(0, 1 − (M² + 2)/(8 x₃ y₃)).

Take φ⁴ with fixed parameters l > 0 and μ, or Ising spins. Take couplings 0 < J_n ≤ J_c, where J_c is the critical coupling on flat ℤ⁴, and bare masses M_n² ≥ −2, which may both change with the spacing. Then every scaling limit of the field smeared with test functions supported inside the space, divided by the size of the field on ℤ⁴, is Gaussian, and such limits exist along subsequences (`FlatTriviality.ads_ising`, `FlatTriviality.ads_phi` in [BridgeAdS.lean](DSTriviality/BridgeAdS.lean)).

**The limits are not zero if the bare masses are bounded**, −2 ≤ M_n² ≤ B: for a continuous test function f ≥ 0 that is not zero everywhere and has compact support inside the space, the variance stays above a positive constant (`FlatTriviality.ads2_ising`, `FlatTriviality.ads2_phi` in [BridgeAdS2.lean](DSTriviality/BridgeAdS2.lean)). For unbounded bare masses a limit may be zero. The main tool is a reflection inequality that is contained in Section 2.2 of [DP].

**φ⁴ with parameters that change with the spacing.** Both results also hold if l_n > 0 and μ_n change with the spacing in any way, with J_n at most the critical coupling of the n-th model. If the bare masses are bounded, the lower bound for the variance has one constant for all these models. The mass is in a site term (`FlatTriviality.ads_seq_site`, `FlatTriviality.ads_low_site`) or in the couplings (`FlatTriviality.ads_seq_bond`, `FlatTriviality.ads_low_bond`), all in [LawSeq.lean](DSTriviality/LawSeq.lean), stated in [StatementLawSeq.lean](DSTriviality/StatementLawSeq.lean). The covariance and the mass of these limits are not identified.

**Which free fields appear at M² = −2.** There are two free fields with this mass, with Δ = 1 and Δ = 2, and covariances G₁ = cosh d/(4π² sinh² d) and G₂ = 1/(4π² sinh² d), where d is the hyperbolic distance. At the critical coupling, and on most scales, counted logarithmically (`FlatTriviality.conf_ising`, `FlatTriviality.conf_phi` in [BridgeAdS3.lean](DSTriviality/BridgeAdS3.lean)):
- The critical model on the *whole* lattice ℤ⁴, seen only in z > 0, becomes the Gaussian field with covariance ½(G₁ + G₂). Its even and odd parts under the reflection z ↦ −z become independent free fields with Δ = 1 and Δ = 2. These are not models of one field with a local action on anti-de Sitter space, because the two sides of the plane are coupled.
- For the model on the half-space, with zero field at the boundary and M² = −2, the covariance for test functions f, h ≥ 0 lies between those of G₂ and ½(G₁ + G₂), up to errors that tend to zero. **That its limit is the free field with Δ = 2 is not proved**, nor that its limits have the symmetries of the space.

The fields are again divided by the size of the field on ℤ⁴, so all these covariances are multiplied by one and the same fixed positive constant.

**The effect of the wall, exactly.** The two-point function on the half-space differs from that on the whole lattice minus its mirror image. On finite lattices, with the bare mass M² = −2, Lean proves an exact formula for this difference: an integral over the strength of the bonds through the wall, for φ⁴ and Ising spins (`FlatTriviality.wall` in [WallPhi.lean](DSTriviality/WallPhi.lean), stated in [StatementWall.lean](DSTriviality/StatementWall.lean)). For Ising spins the difference is also a sum of two explicit terms A ≥ 0 and B ≥ 0 given by random currents (`FlatTriviality.IsingWall.wall_ising` in [WallIsing.lean](DSTriviality/WallIsing.lean), stated in [StatementWallIsing.lean](DSTriviality/StatementWallIsing.lean)).

**What this says about the limit.** Take the half-space model at the critical coupling with bare M² = −2 and fixed parameters, on most scales, counted logarithmically. Its smeared fields converge to the free field with Δ = 2 *if and only if* the smeared correction terms tend to zero, first as the box grows to the whole lattice and then as the scale goes to infinity. For Ising spins these terms are A and B (`FlatTriviality.wall_limit`), and for φ⁴ the integral (`FlatTriviality.wall_limit_phi`), both in [WallLim.lean](DSTriviality/WallLim.lean). To check this, read [StatementWallLim.lean](DSTriviality/StatementWallLim.lean), two pages. **This is an equivalence only.** It is not proved that A, B or the integral vanish in the limit, so whether the limit has Δ = 2 stays open.

To check the claims on limits, read [StatementAdS.lean](DSTriviality/StatementAdS.lean), two pages that use only Mathlib and `Statement.lean`, and [StatementAdS2.lean](DSTriviality/StatementAdS2.lean) and [StatementAdS3.lean](DSTriviality/StatementAdS3.lean), one page each, which use the definitions of the first and of `Statement.lean`.

The proof that the limits are Gaussian compares the model with the one on ℤ⁴. It uses that minus the four-point Ursell function, −U₄, increases with the couplings (`FlatTriviality.ursell_mono_ising`). This is an inequality of Camia, Jiang and Newman [CJN]. The proof here is the four-point case of the one in their erratum, written out; it is not new.

**What is not covered:** M² < −2 (see the next section), other boundary conditions, the broken phase, correlations at the boundary, the symmetries, the mass and the real time of the limits on the half-space, and limits that are not zero when M² is unbounded. M² is the parameter in the lattice action, not the mass of a limit.

### Anti-de Sitter space with bare M² below −2

Here the bare mass is M² = −2 − t with t ≥ 0, for φ⁴ on the half-space lattice with zero field at the boundary. The mass term now strengthens the model, so the comparison with ℤ⁴ above does not apply.

**With one hypothesis.** Suppose that the two-point function at M² = −2 decays near the boundary as in the bound (BD) (`FlatTriviality.BD`), with the constant K, and that t K s ≤ θ < 1, where s measures the size of the field on ℤ⁴. Then the variances are bounded and all scaling limits are Gaussian (`FlatTriviality.ads_below` in [BridgeBF.lean](DSTriviality/BridgeBF.lean)). The parameters l, μ and the coupling J ≤ J_c may change with the spacing. **(BD) is not proved in general.** At a fixed coupling below J_c it fails, and at a fixed critical coupling it is open. The limits may be zero. The proof uses that the six-point Ursell function of ferromagnetic models is not negative, an inequality of Shlosman that is known and is proved here (`FlatTriviality.ursell_six`, and for φ⁴ `DSTriviality.Six.U6_nonneg`).

**Without a hypothesis, at small coupling.** Take the critical coupling, finite regions that exhaust the half-space, and let H be the largest height of the region in lattice units. There are constants c₀, K > 0 for all these models such that the following holds if (l/J²)(1 + log(1 + H))² ≤ c₀ and t K ≤ θ < 1. The variances are bounded, limits exist along subsequences, all of them are Gaussian, and they are not zero for a test function f ≥ 0 that is not zero everywhere (`FlatTriviality.ads_small` in [BridgeSmall.lean](DSTriviality/BridgeSmall.lean)). So the coupling goes to zero with the spacing, at least as fast as 1/log². For 1 < q < 2 the bound (BD) is proved here, with constants that depend on q (`FlatTriviality.bd_small`).

To check this, read [StatementAdSBF.lean](DSTriviality/StatementAdSBF.lean) and [StatementAdSSmall.lean](DSTriviality/StatementAdSSmall.lean), one page each, which use the definitions of the earlier statement files.

**What is not covered:** masses below −2 at a fixed coupling, Ising spins, the covariance and the mass of the limits, the values of the constants, and, in the second result, the infinite half-space at a fixed spacing. M² is the bare mass.

### Anti-de Sitter space with a rapidly vanishing coupling

Here the bare coupling l of φ⁴ goes to zero faster than the lattice spacing a, so the model is close to a free one. The box has N sites in the z direction, with a → 0, aN → ∞ and lN → 0. The mass term is explicit and contains the first-order counterterm. For α > −1/2 it gives the mass M² = Δ(Δ − 3) with Δ = α + 1. **The scaling limit is the free field with this M² and this Δ, for every α > −1/2** (`FlatTriviality.weak_free_all` in [LightLim.lean](DSTriviality/LightLim.lean)). This covers every M² ≥ −9/4, and both values of Δ for −9/4 < M² < −5/4. Nothing is assumed about the models.

The proof reduces the theorem to two statements about the free lattice model, `GreenBound` (a bound on its covariance) and `GreenLimit` (the convergence of its covariance), and proves both for every α > −1/2. The covariance of the limit is an explicit integral. It solves the radial equation for this M², behaves at short distance as in flat space, and falls off as it should for this Δ. These properties determine it: no other function of the distance d > 0 has them (`FlatTriviality.greenA_only` in [GreenUniq.lean](DSTriviality/GreenUniq.lean)). For M² = −2, with Δ = 1 and Δ = 2, there is also a separate proof (`FlatTriviality.weak_free0`, `FlatTriviality.weak_free1` in [HalfLim2.lean](DSTriviality/HalfLim2.lean)).

To check this, read [StatementWeak.lean](DSTriviality/StatementWeak.lean), two pages that use the definitions of [StatementAdS.lean](DSTriviality/StatementAdS.lean) and [StatementAdS3.lean](DSTriviality/StatementAdS3.lean), and the type of `weak_free_all`.

**What is not covered:** a fixed coupling, or one that vanishes only like 1/log(1/a), Ising spins, the broken phase, correlations at the boundary, and real time.

### De Sitter and anti-de Sitter space in real time

At the critical coupling, for Ising spins and for φ⁴ with fixed parameters, and on most scales, counted logarithmically, the Euclidean limits identified above for this coupling continue to free quantum fields in real time (`FlatTriviality.de_sitter_free`, `FlatTriviality.anti_de_sitter_free` in [BridgeCurved.lean](DSTriviality/BridgeCurved.lean)):
- **De Sitter space:** the limit on the sphere at t = 0 gives the free scalar field with M² = 2H².
- **Anti-de Sitter space, M² = −2:** for the critical model on the *whole* lattice ℤ⁴, seen only in z > 0, the even part gives the free field with Δ = 1 and the odd part the free field with Δ = 2. The model without this split gives (φ₁ + φ₂)/√2, with φ₁ and φ₂ these two independent fields.

In each case Lean constructs the Fock space and shows that it is the space reconstructed from the Euclidean field, with a unitary representation of the isometries that preserve the direction of time, a unique vacuum, and a field that is covariant and commutes at spacelike separation. In anti-de Sitter space the energy of one particle is positive. Anti-de Sitter space is here the hyperboloid, where time is periodic, not its universal cover.

To check this, read [StatementCurved.lean](DSTriviality/StatementCurved.lean), which uses only Mathlib and the earlier statement files.

**What is not covered:** other masses, light fields, the broken phase, couplings below J_c, the exceptional scales, and the model on the half-space with zero field at the boundary, whose limit is not identified. For de Sitter space it is not shown that the vacuum is a thermal state for a freely falling observer. The field is given by the unitary operators exp(iφ(f)); the unbounded operators φ(f) are not treated.

### The broken phase: changed models only

**These results do not settle the broken phase of the unchanged lattice.** They are about sequences of finite φ⁴ systems with l > 0 and Ising systems, with couplings ≥ 0 between different sites. The theorems are in [StatementBroken.lean](DSTriviality/StatementBroken.lean), in the namespace `DSTriviality.Src`:
- **A bound on cumulants** (`broken_cumulants`): in a source J ≥ h > r > 0 the cumulants of order n ≥ 2 of a smeared field are bounded by n! r^(2−n) times a variance. Nothing is assumed. The bound is small only in a large source.
- **A small multiple of X² added**, X the sum of the field with weights (`broken_square`): the field is then the original lattice in a random uniform source, and with probability tending to 1 all its cumulants of order ≥ 3 given that source are small. This assumes that the mean of X in a unit source tends to infinity, which depends on the unit of the field.
- **Two vacua** (`broken_two_vacua`): with a small multiple of X² added, the lattice is the average of a law and its mirror image. In that law X > 0 with probability tending to 1, and all limits, centred, are Gaussian. This assumes that the variance of X in a unit source stays bounded, and that the added coefficient times the mean of X in a unit source tends to infinity.
- **A small quadratic term with a kernel added**, (τ/2)∑∑ w_x w_y K_xy φ_x φ_y (`broken_kernel`): the limits in the source are Gaussian. This assumes that τ times the largest value of the kernel K tends to zero (B1), that the variance of X stays bounded (B2), and that the source which the added term makes out of the mean diverges at every site (B3).
- **The unchanged lattice in a uniform source that tends to zero** (`broken_one_vacuum`): all limits are Gaussian *if and only if* the variance of X becomes the same in all fixed uniform sources h > 0. This assumes that the variance of X stays bounded in the source. The condition is not proved.
- **The unchanged φ⁴ lattice with a raised mass parameter** (`broken_plain`): with the mass parameter raised by an amount that tends to zero, all limits are Gaussian *if and only if* a property (E) of the local variance holds. This assumes (B2), (B3) and a bound on the local response. (E) is not proved.

Neither (B2) nor (B3) is proved for any lattice at large coupling, nor are the assumptions about X in a unit source for the two vacua. The GHS inequality and the theorem of Lee and Yang, which the proofs use, are proved here for these models.

**What is not covered:** Gaussian limits for the unchanged lattice in its broken phase, light fields, the broken phase at zero source, and infinite lattices. [STATEMENTS.md](STATEMENTS.md) spells out the assumptions.

### Other files

The library also contains partial results on heavy and light fields on the sphere, and a lower bound for the growth of the two-point function of finite φ⁴ systems in the mass, which the paper uses (`FlatTriviality.growth` in [Growth.lean](DSTriviality/Growth.lean), stated with Mathlib only in [StatementGrowth.lean](DSTriviality/StatementGrowth.lean)). [STATEMENTS.md](STATEMENTS.md) lists every main statement with its hypotheses and with what is missing. It and some comments in the code use the numbering and labels of two drafts, `ds_triviality.tex` and `sphere_paper.tex`, and of three notes, `ads_weak_window.md`, `broken_phase_notes.md` and `transport_notes.md`, which are not in this repository.

## Checking it

You need [elan](https://github.com/leanprover/elan). The project uses Lean 4.37.0 and Mathlib v4.37.0.

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake comparator --config comparator.json
lake comparator --config comparator-minkowski.json
```

Apart from the placeholders in `Challenge.lean` (ten) and `ChallengeMinkowski.lean` (six) there is no `sorry`, and there is no added axiom. `CheckAxioms.lean` should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. This shows that the proofs are complete. `lake comparator` (Linux, needs `bwrap`) checks that `Solution.lean` and `SolutionMinkowski.lean` prove exactly the statements in `Challenge.lean` and `ChallengeMinkowski.lean`.

A second AI session, which had not written the code, did the following on 23 December 2026, for the first version of the project, before the conversion described below. It rebuilt all 126 files from source and found that every constant of the project uses only these three axioms. It passed all 1051 theorems listed in `CheckAxioms.lean` through a separate checker, [nanoda](https://github.com/ammkrn/nanoda_lib), without errors. It also wrote the flat theorem again from scratch, with Mathlib only, and derived that version from the theorems here (`Statement.lean` and `Bridge.lean`; the author later added the part on nonzero limits, which that session checked). It found no error and no hidden assumption. It read the main statements and definitions, but not all of the proofs, which only the machine has checked.

After that check the files were converted to the module system of Lean. This changed headers and a few imports; the namespace of the one-page statement was renamed from `Check` to `FlatTriviality`. [Exist.lean](DSTriviality/Exist.lean), with the theorems that states and limits exist and that the critical coupling is positive and finite, was added too. The same session later checked the converted version (commit a31ff8f): it rebuilt it, compared every old statement with the earlier version, read `Challenge.lean`, and passed the 1062 theorems then listed in `CheckAxioms.lean` and the ten in `Solution.lean` through nanoda. It found no error.

The results on the critical coupling, on real time and Minkowski space, and on the sphere at t = 0 were added later. The same session checked them before their conversion: it rebuilt the project, found only the three standard axioms, passed all 1763 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions, but not every proof. It found a mismatch in an earlier form of the statement about Minkowski space, which was corrected with three short lemmas that it supplied; for these the only independent check is the one by machine. The same session checked the converted version (commit 3b7a0fa): it rebuilt it, compared every statement with the earlier version, read `ChallengeMinkowski.lean`, found only the three standard axioms, and passed the 1774 theorems then listed in `CheckAxioms.lean` and the 16 in the two solution files through nanoda. It read the statements and definitions, not every proof.

The result that limits in anti-de Sitter space are Gaussian was added next. The same session checked it before its conversion: it rebuilt the project, passed the new files through leanchecker and the 1871 theorems then listed in `CheckAxioms.lean` through nanoda, read the statements and definitions, and checked two of the inequalities behind the monotonicity of −U₄ by hand. It did not read every proof. The same session also checked the converted files (commit fceb1a4): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new files through leanchecker and the 1882 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The results that these limits are not zero, and on the free fields at M² = −2, were added after that. The same session checked them before their conversion: it rebuilt the project, passed the new statement files and the proofs of the main theorems through leanchecker and the 1968 theorems then listed in `CheckAxioms.lean` through nanoda, read the statements and definitions, and followed the main proof steps by hand. It did not read every proof. The same session also checked the converted files (commit 1ad62c2): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new files and the two changed ones through leanchecker and the 1979 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The result on the sphere with bare M² ≥ 2H² was added next. The same session checked it before its conversion: it rebuilt the project, passed the new files through leanchecker and the 2015 theorems then listed in `CheckAxioms.lean` through nanoda, compared the statements and definitions with the paper, and followed the main steps of the proofs. It did not read every proof. The same session also checked the converted files (commit 7f66907): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new files through leanchecker and the 2026 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The results on real time in de Sitter and anti-de Sitter space were added after that. The same session checked them before their conversion: it rebuilt the project, passed the 17 new files through leanchecker and the 2376 theorems then listed in `CheckAxioms.lean` through nanoda, and compared the statements and definitions with the claim. It did not read every proof. The same session also checked the converted files (commit a64f2ae): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 17 new files through leanchecker and the 2294 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The first results on a rapidly vanishing coupling in anti-de Sitter space, without hypotheses only for M² = −2, were added next. The same session checked them before their conversion: it rebuilt the project, passed the new files through leanchecker and the 2439 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions, but not every proof. The same session also checked the converted files (commit 2652da0): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 12 new files through leanchecker and the 2450 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The proof for all M² ≥ −9/4 at a rapidly vanishing coupling was added after that. The same session checked it before its conversion: it rebuilt the project, passed the 13 new files through leanchecker and the 2592 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions and the final derivation, but not every proof. The same session also checked the converted files (commit 6ab7d5e): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 13 new files through leanchecker and the 2603 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The results on the broken phase were added after that. The same session checked them before their conversion: it rebuilt the project, passed the first 21 files through leanchecker and the 2838 theorems then listed in `CheckAxioms.lean` through nanoda, compared the statements and definitions with the notes, and read some of the main proofs, but not every proof, in particular not those of the GHS inequality and of Lee and Yang. The same session checked the parts on two vacua and on the unchanged lattice in a uniform source, also before their conversion: it rebuilt the project, passed the new and changed files through leanchecker and the 2868 theorems then listed through nanoda, compared the statements with the note, and read the proofs of both, but not every lemma they use. The same session also checked the converted files (commit fd4f03c): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 24 new files through leanchecker and the 2879 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The files on small offsets on the sphere, on the choice of the offset and on uniqueness of the covariance were added after that. The same session checked them before their conversion: it rebuilt the project, passed the five files through leanchecker and the 2923 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions and most of the proofs. The same session also checked the converted files (commit 7f40357): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the five new files through leanchecker and the 2934 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The two files on the growth inequality were added after that. The same session checked them before their conversion: it rebuilt the project, passed both files through leanchecker and the 2939 theorems then listed in `CheckAxioms.lean` through nanoda, compared the statement with the paper, and read the proof, but not the earlier lemmas it uses. The same session also checked the converted files (commit 8aee96a): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed both new files through leanchecker and the 2950 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The 17 files on continuity at the critical point were added after that. The same session checked them before their conversion: it rebuilt the project, passed the files through leanchecker and the 3209 theorems then listed in `CheckAxioms.lean` through nanoda, and read the statements and definitions, the real analysis, and the derivation of the continuity from the magnetization. It read only a part of the proofs of the inequalities from random currents and of their versions for blocks and tori. The same session also checked the converted files (commit b2c65be): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 17 new files through leanchecker and the 3220 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The 13 files on the strict increase of the critical coupling, on the limit point by point, on constants common to all φ⁴ models and on the sphere for parameters that change with the spacing (from `StatementStrict.lean` to `TuneAll.lean`), and changes to the proofs in `CritPoint.lean`, `CritScale.lean` and `Tune.lean`, were added after that. The same session checked them before their conversion: it rebuilt the project, passed the 16 new or changed files through leanchecker and the 3263 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms in every constant, and found that no older statement or definition had changed. It read the new statements, definitions and proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit 573ac56): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 16 new or changed files through leanchecker and the 3274 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The results for φ⁴ models that change with the spacing on ℤ⁴, in anti-de Sitter space and for bare M² ≥ 2 on the sphere, and the two formulas for the wall (nine files, from `StatementSphereAll.lean` to `WallIsing.lean`, and changes to ten older files) were added after that. The same session checked them before their conversion: it rebuilt the project, passed the new and changed files through leanchecker and the 3362 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms in every constant, and found that no earlier main statement had changed. It read the new statements, definitions and proofs, and compared the terms A and B of the wall formula with their definitions in the paper, but it did not read all of the earlier lemmas they use. The same session also checked the converted files (commit fc858bf): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 19 new or changed files through leanchecker and the 3373 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The criterion for the half-space limit, and the results on the critical mass and on continuity of the critical coupling (eight files: `StatementWallLim.lean`, `WallBox.lean`, `WallLim.lean`, `StatementMass.lean`, `MassSite.lean`, `MassPath.lean`, `MassCont.lean`, `BridgeMass.lean`), were added after that. The same session checked them before their conversion: it rebuilt the project, passed the eight new files through leanchecker and the 3451 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms in every constant, and found that no older statement or definition had changed. It read the new statements, definitions and proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit bc2161e): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the eight new files through leanchecker and the 3462 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The 12 files on bounded response alone and on free boxes above the critical coupling (`Wick4.lean`, `HalfFold.lean`, `HalfBox.lean`, `HalfStep.lean`, `BoxGrow.lean`, `BoxFirst.lean`, `BoxSuper.lean`, `RCrit.lean`, `StatementFree.lean`, `BridgeFree.lean`, `StatementSphereR.lean`, `BridgeSphereR.lean`) were added after that. The same session checked them before their conversion: it rebuilt the project, found only the three standard axioms, passed the 12 new files through leanchecker and the 3529 theorems then listed in `CheckAxioms.lean` through nanoda, and read the new proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit b2ff60f): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the 12 new files through leanchecker and the 3540 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The ten files on several averages, all offsets and all critical φ⁴ laws (`StatementSphereR2.lean`, `BridgeSphereR2.lean`, `UnifTa.lean`, `TileA.lean`, `TileB.lean`, `NearIsing.lean`, `UnifCrit.lean`, `UnifAll.lean`, `StatementSphereR3.lean`, `BridgeSphereR3.lean`), and changes to `DCPLow.lean`, `BoxGrow.lean`, `BoxSuper.lean`, `BridgeAdS2.lean`, `RightCrit.lean` and `BridgeSphereR.lean`, were added after that. The same session checked them before their conversion: it rebuilt the project, used leanchecker and nanoda, and read the written proof and the new statements, definitions and proofs, but not all of the earlier lemmas they use. The same session also checked the converted files (commit 9508adc): it rebuilt the project, compared every statement and definition with the earlier version, found only the three standard axioms, passed the new and changed files through leanchecker and the 3673 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

The 19 files on anti-de Sitter space with bare M² below −2 (`StatementAdSBF.lean`, `StatementAdSSmall.lean` and the files behind them) were added after that. The same session checked them before their conversion: it rebuilt the project, passed the new files through leanchecker and the 3933 theorems then listed in `CheckAxioms.lean` through nanoda, found only the three standard axioms, and found that no older statement had changed. The same session also checked the converted files (commit f6f1ee6): it rebuilt the project, compared the 19 new files with the earlier version, found only the three standard axioms, passed the 19 files through leanchecker and the 3944 theorems then listed in `CheckAxioms.lean` through nanoda, and found no error.

No human expert has reviewed the statements or the proofs. Whether the definitions and statements say what is claimed above has to be read by a person. Good places to start are `Challenge.lean`, `ChallengeMinkowski.lean`, the theorems named above, `Flat.Jc` in [CritPoint.lean](DSTriviality/CritPoint.lean), and `IsState` in [IsingState.lean](DSTriviality/IsingState.lean) and [PhiState.lean](DSTriviality/PhiState.lean).

## Licence and metadata

The repository is under the [Apache License 2.0](LICENSE). [formalization.yaml](formalization.yaml), for `Challenge.lean`, and [minkowski/formalization.yaml](minkowski/formalization.yaml), for `ChallengeMinkowski.lean`, record the sources, the use of AI, the differences from the original theorems and the state of the review.

## References

[ADC] M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄ models*, Annals of Mathematics 194 (2021), 163–235, [arXiv:1912.07973](https://arxiv.org/abs/1912.07973).

[Q] Z. Qiu, *Universal rotational invariance of two-point functions in cubic lattice models: Ising, Potts and O(N)*, [arXiv:2611.35889](https://arxiv.org/abs/2611.35889).

[DP] H. Duminil-Copin and R. Panis, *New lower bounds for the (near) critical Ising and φ⁴ models' two-point functions*, [arXiv:2404.05700](https://arxiv.org/abs/2404.05700).

[CJN] F. Camia, J. Jiang and C. M. Newman, *Monotonicity of Ursell functions in the Ising model*, [arXiv:2207.12247](https://arxiv.org/abs/2207.12247), with an erratum, [arXiv:2611.09151](https://arxiv.org/abs/2611.09151).

None of these authors is involved in this project.
