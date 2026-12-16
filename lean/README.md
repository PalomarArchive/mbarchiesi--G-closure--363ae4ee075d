# G-closure in Lean 4

A Lean 4 formalisation of M. Barchiesi, [*The local character of G-closure for nonconvex
integral functionals*](../G_closure.pdf), version of 13 December 2026.
Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

## What is proved

[Main.lean](Main.lean) proves `GClosureMain.main_goal : GClosureStatements.MainGoal`,
the conjunction of **18 statements** defined in [Statements.lean](Statements.lean).
That file imports only Mathlib. **Fifteen statements require no additional literature
hypotheses.** The other three assume only localized compactness (H1).

**H9 is proved.** [Planar geometric rigidity](GClosure/Example/GeometricRigidity.lean)
is available as `GClosureMain.geometricRigidity` for every nonempty bounded
open convex set in the plane. The constant depends only on the domain.
All seven parts of Theorem 1.2 and the sharp finite-family estimate of
Corollary 8.4 now follow without any of H1–H9.

**H2 follows from H1.** [The periodic homogenization theorem](GClosure/LocalClosure/PeriodicHomogenization.lean)
is available as `GClosureMain.periodicHomogenization_of_compactness` at the same
dimensions, exponent and growth constants. The identity (6.6), the local
characterization in Theorem 1.1 and the equivalence in Corollary 6.3 now require
**only H1**, localized Γ-compactness with strong recovery.

**H3 is proved.** [Stability of quasiconvex densities](GClosure/LocalClosure/QuasiconvexStability.lean)
is available as `GClosureMain.quasiconvexStability` for `1 < p < ∞`. The original
statement covers every open subset of a bounded open set.

**H5 is proved.** [The freezing lemma](GClosure/LocalClosure/Freezing.lean)
is available as `GClosureMain.freezingLemma` without any literature assumption.
The earlier implication `GClosureMain.freezingLemma_of_quasiconvexStability`
remains available.

**H6 is proved.** [The density of a localized Γ-limit is quasiconvex almost
everywhere](GClosure/LocalClosure/EffectiveQuasiconvexity.lean). Together H5
and H6 give the [forward implication (i) ⇒ (ii)](GClosure/LocalClosure/BlowUp.lean)
of Theorem 1.1 without any of H1–H9.

**H7 is proved.** [The uniform local Lipschitz estimate](GClosure/LocalClosure/QuasiconvexClosure.lean)
is available as `GClosureMain.quasiconvexLocallyLipschitz` with its original
quantifiers. It is used in the proof of H5 and in the converse of the local
characterization.

**H4 is proved.** [The proof](GClosure/LocalClosure/GammaDiagonal.lean)
establishes the original one-box diagonal property for every `1 < p < ∞`.
Theorem 1.1 and Corollary 6.3 no longer take it as a premise. The proof is
also available as `GClosureMain.gammaDiagonalProperty` in the vocabulary of
`Statements.lean`. It is used within the existing results and leaves the
number of conjuncts unchanged.

For `n > 0`, Corollaries 7.1 and 7.2 follow from a finite-cover argument without H8.
Corollary 8.4 gives the sharp order of the finite-family error for the mixture of
Theorem 1.2. Its lower estimate uses the new proof of H9.

| Paper | Name in `Statements.lean` | Assumed results in its hypotheses |
|---|---|---|
| Theorem 2.1 | `Theorem_2_1` | none |
| Corollary 2.2 | `Corollary_2_2` | none |
| Section 6, independence of `𝒢_θ(Ω)` from `Ω` | `DomainIndependence` | none |
| Theorem 1.1, inclusion `𝒢_θ(Ω) ⊆ G_θ` | `Theorem_1_1_inclusion` | none |
| Theorem 1.1, identity (6.6) `𝒢_θ(Ω) = G_θ` | `Theorem_1_1_identity` | H1 |
| Theorem 1.1, (i) ⇔ (ii) | `Theorem_1_1_local` | H1 |
| Corollary 6.3, realization on the whole cube `Q` implies `W* ∈ G_θ` | `Corollary_6_3_closure` | none |
| Corollary 6.3 (the equivalence, on `Q`) | `Corollary_6_3` | H1 |
| Corollary 7.1, (7.1) | `Corollary_7_1` | none |
| Corollary 7.2, (7.3) | `Corollary_7_2` | none |
| Theorem 1.2, frame-indifferent polyconvex `W_±` in a common class `𝓕(α,4)` and measurable 1-periodic `χ` with fractions `1/2` | `Theorem_1_2_constituents` | none |
| Theorem 1.2, `f_hom(0) = 0` | `Theorem_1_2_hom_zero` | none |
| Theorem 1.2, attainment of the minimum `δ_L` in (8.5) | `Theorem_1_2_attained` | none |
| Theorem 1.2, right inequalities of (1.3), `δ_L ≤ c_L(f,0) ≤ C dist(√2 L, ℤ)² / L²` and `c_L(f,0) ≤ C / L²` | `Theorem_1_2_upper` | none |
| Theorem 1.2, left inequality of (1.3), `c dist(√2 L, ℤ)² / L² ≤ δ_L` | `Theorem_1_2_lower` | none |
| Theorem 1.2, `0 < δ_L < ∞` for every `L ≥ 1` | `Theorem_1_2_positive` | none |
| Theorem 1.2, `δ_L ≤ c_L(f,ξ)` and `δ_L ≤ 𝒬[c_L(f,·)](ξ)` for all `L ≥ 1` and all `ξ`, and `0 < min_{1≤j≤J} δ_j ≤ 𝒬[b_J](0)` for all `J ≥ 1` | `Theorem_1_2_envelope` | none |
| Corollary 8.4, `c/J⁴ ≤ 𝒬[b_J](0) ≤ b_J(0) ≤ C/J⁴` for every `J ≥ 1` | `Corollary_8_4` | none |

Remarks on the table.

- Theorem 1.2 and Corollary 8.4 use the explicit densities `W_±` and partition `χ` of
  Section 8 (`twoPhaseW`, `twoPhaseChi`). Write `b_J(ξ) = min_{1≤j≤J} c_j(f,ξ)` for
  this mixture. In Lean this minimum is `twoPhaseBest J ξ`. The positive constants
  `c` and `C` in Corollary 8.4 are independent of `J`. For (1.3) the two constants
  are given by separate statements and `c ≤ C` follows from them.
- In `Theorem_1_1_local`, the Lean proof of (i) ⇒ (ii) uses no literature hypothesis. The proof of
  (ii) ⇒ (i) uses H1.
- `Corollary_6_3_closure` ends at the class `G_θ`. The return to `𝒢_θ` is the reverse
  inclusion of Theorem 1.1, which needs H1.
- When applying `theorem_1_1_identity`, `theorem_1_1_local` or `corollary_6_3`,
  pass the family of constituents `W` immediately after `LocalizedGammaCompactnessStrong`.
  These statements no longer take any of H2–H7 as arguments.
- The earlier statements of both Section 7 corollaries took an extra argument for
  integral Γ-compactness at every growth triple. Code applying those theorems should
  now omit that argument.

## The remaining assumption

H1 is an explicit premise of the identity and local characterization in Theorem 1.1
and the equivalence in Corollary 6.3. The next sections explain how H1 implies H2
and how H3 through H7 and H9 are proved. The proof of (7.2) avoids the compactness
theorem `IntegralGammaCompactness` formerly assumed as H8.

| | Name | What is assumed | What the paper has at that step |
|---|---|---|---|
| H1 | `LocalizedGammaCompactnessStrong` | On a bounded open `Ω`, every sequence of the class has a subsequence that `Γ`-converges on every open subset to one integral functional of the class, with recovery sequences converging strongly in `L^p`. | Cites [BD1998, Thm 12.5] and [Braides2006, Thm 4.2] for compactness and representation (l. 201-203). Lean assumes the strong `L^p` recovery discussed in Section 2. |

H1 and its consequence H2 both begin with `1 < p` and `p < ⊤`. This restricts their
conclusions to the range used by the paper. The
[formalisation report](../G_closure_formal_verification.pdf#page=21)
explains how Braides, Theorem 4.2, gives the mathematical statement of H1.
In [Braides–Defranceschi, Theorem 12.5](https://doi.org/10.1093/oso/9780198502463.003.0013)
(pp. 95–96), the book's $\mathcal A(\Omega)$ is the paper's $\mathcal O(\Omega)$,
the family of **all open subsets** of $\Omega$. One subsequence and one density
work for every such $U$. Equation (12.7) integrates over $U$ and tests maps
in `W^{1,p}(Ω)`. The report explains how cutoffs on interior domains and
the exhaustion argument in Section 2 of the paper yield the local statement
on `W^{1,p}(U)` without assuming an extension property for `U`.
It also records the direct checks of Dal Maso, Proposition 8.3 and Theorem 10.22(a).

## Planar geometric rigidity (H9)

For each nonempty bounded open convex domain $U$ in the plane, Lean proves
that there is $C(U)>0$ such that every $w \in W^{1,2}(U;\mathbb R^2)$
admits a rotation $R\in \mathrm{SO}(2)$ satisfying

$$
\int_U |\nabla w-R|^2 \le C(U) \int_U \operatorname{dist}^2(\nabla w,\mathrm{SO}(2)).
$$

This is the planar convex-domain case of the estimate cited from
[FJM2002, Thm 3.1] at lines 1316–1318 of the paper. The proof in
[GeometricRigidity.lean](GClosure/Example/GeometricRigidity.lean)
assembles four steps.

1. [Complex coordinates](GClosure/Example/RigidityBridge.lean) identify the
   columns of the gradient with complex functions $g_x,g_y$. For a rotation,
   $g_x+i g_y=0$ and $|g_x|=1$. The [matrix estimates](GClosure/Example/RigidityAlgebra.lean)
   control both errors by the distance to rotations.
2. [Orthogonal projection](GClosure/Analysis/Rigidity/DbarEstimate.lean) in
   $L^2$ and [Weyl’s lemma](GClosure/Analysis/Rigidity/DistributionalWeyl.lean)
   give a holomorphic $f$ with $\|g_x-f\|_2\le\|g_x+i g_y\|_2$.
3. [A disk estimate](GClosure/Analysis/Rigidity/HolomorphicLocal.lean) bounds
   $r^4 |f'(z)|^2$ by a constant times the integral of $(|f|-1)^2$ over
   $B(z,r)$ when the double disk lies in the domain. For small error the
   proof subtracts the conjugate reciprocal of $f$ on a smaller disk.
   Its first moment vanishes.
4. [Homothetic layers](GClosure/Analysis/Rigidity/HolomorphicLayers.lean)
   transfer this bound to the entire domain. Two inward shifts send a thin
   layer into disjoint parts of a deeper one. Including the area change
   gives a factor $9/10$ in the [summation](GClosure/Analysis/Rigidity/LayerSummation.lean).
   Choosing one unit complex number near the value of $f$ at an interior
   point gives [a uniform estimate](GClosure/Analysis/Rigidity/QuantitativeRigidity.lean)
   for the first column. The Cauchy–Riemann error then controls the second.

[The proof of Lemma 8.3](GClosure/Example/Chain.lean) uses this result on a
fixed reference triangle. It supplies the lower bounds in (1.3) and Corollary 8.4.

## How localized compactness gives periodic homogenization (H1 ⇒ H2)

Let `f` be a periodic density in the growth class and `jₖ → ∞` any sequence of
natural numbers. To identify the Γ-limit of `f(jₖ x, ξ)` on a bounded open set
`A`, replace any initial zero scales by one. Given any subsequence, apply H1 on
`A ∪ Q`, where `Q` is the open unit cube. This gives a further subsequence and
one density `g` on all open subsets. H6 gives quasiconvexity almost everywhere.

1. **Compare two cubes.** Fix a matrix `ξ` and cubes `x + rQ` and `y + sQ` in
   `A ∪ Q` with `0 < r < s`. [Round the translation](GClosure/LocalClosure/LatticeCubes.lean)
   up in each coordinate to a multiple of `1/jₖ`. The translated smaller cube
   eventually fits inside the larger one and periodicity preserves the energy.
   Restrict a strong recovery sequence for the affine map on the larger cube
   to the [moving smaller cube](GClosure/LocalClosure/MovingCube.lean). Strong
   convergence of the values and bounded gradients give weak convergence
   after pullback. Apply the lower bound on `x + rQ` in unit-cube coordinates,
   keeping the spatial argument `jₖ(x + rt)`. The [Γ-liminf inequality](GClosure/LocalClosure/PeriodicCubeComparison.lean)
   bounds the integral of `g(·, ξ)` on the smaller cube by that on the larger.
2. **Prove spatial constancy.** [Differentiate](GClosure/LocalClosure/HomogeneousLimit.lean)
   with `s = r(1+r)`. The volume ratio tends to one. Exchanging the centers
   gives equality at almost every pair of points, simultaneously for all
   matrices. Thus one homogeneous density `W` represents the limit.
3. **Identify the density.** [Integer dilation](GClosure/LocalClosure/PeriodicDilation.lean)
   preserves the multicell formula. Rescaling sends period `L` to `jₖ L`,
   and repeating a corrector preserves its mean energy. Corollary 2.2 on
   `Q` therefore gives `W = f_hom`, with the original growth bounds.
4. **Recover the full sequence.** Every subsequence has a further subsequence
   with the same limit and strong recovery on `A`. The [subsequence criterion](GClosure/LocalClosure/UrysohnClass.lean)
   gives Γ-convergence on `A`. This works for disconnected domains and requires
   no boundary regularity.

## How the diagonal property is proved

For one open box, suppose each row `f(ℓ,j)` Γ-converges to `g(ℓ)` and
`g(ℓ)` Γ-converges to `h`, with the same growth bounds throughout.
Lean constructs thresholds `J(ℓ)` that work for **every** sequence
`j(ℓ) ≥ J(ℓ)` eventually.

1. [Scalar selection](GClosure/LocalClosure/LpWeakSelection.lean) and
   [Sobolev selection](GClosure/LocalClosure/SobolevWeakSelection.lean)
   give weak sequential compactness on bounded sets of Sobolev pairs.
   A countable dense family of dual tests detects weak convergence there.
2. [The box estimate](GClosure/LocalClosure/BoxRecoveryBound.lean) controls
   the full value norm by an interior norm and the gradient norm. Combined
   with interior strong convergence and the lower growth bound, it gives
   [a uniform bound for recovery sequences](GClosure/LocalClosure/BoundedRecovery.lean)
   when the target norm and energy are bounded.
3. [Diagonal selection](GClosure/LocalClosure/DiagonalSelection.lean) gives
   uniform lower and upper comparisons on each fixed ball. In row ℓ the
   threshold is the maximum of the required indices for radii 0 through ℓ,
   with error `1/(ℓ+1)`. Thus comparison sequences for a fixed radius stay
   uniformly bounded as ℓ grows. This proves both Γ-convergence inequalities.

## How the Lipschitz estimate is proved

For `1 < p < ∞`, let `V` be continuous and quasiconvex with
`0 ≤ V(ξ) ≤ α₃ (1 + |ξ|^p)`. The norm on matrices is the Frobenius norm.
The estimate
`|V(ξ) − V(η)| ≤ C (1 + |ξ|^(p−1) + |η|^(p−1)) |ξ − η|`
holds with the same `C` for all such densities.

1. [Tent waves](GClosure/LocalClosure/TentWaves.lean) oscillate in one coordinate.
   Taking the minimum with the distance to the complement of the unit cube
   enforces zero boundary values. At almost every interior point the waves
   eventually have slope `±1` in that coordinate and zero in the others.
2. [Opposite tests](GClosure/LocalClosure/QuasiconvexMidpoint.lean) place a wave
   in one row and pair it with its negative. Both slopes give the same sum of
   energies. Dominated convergence gives
   `2 V(ξ) ≤ V(ξ + tE) + V(ξ − tE)` for each matrix unit `E`.
3. [Dyadic iteration](GClosure/LocalClosure/MidpointGrowth.lean) doubles a
   nonzero increment until its magnitude lies in `[R, 2R]`, where
   `R = max(1, |ξ|, |η|)`. The growth bound now controls the original increment.
4. [Replacing entries one at a time](GClosure/LocalClosure/EntrywiseGrowth.lean)
   and reversing the two endpoints gives the absolute difference estimate.
   One admissible constant is `m · n · max(α₃, 0) · (1 + 5^p)`. The proof also
   covers matrices with no entries.

## How pointwise convergence gives Γ-convergence (H3)

Suppose `Vₖ` and `f` share the growth bounds and almost every spatial slice of
each `Vₖ` is quasiconvex. At almost every point assume convergence
`Vₖ(x, A) → f(x, A)` for every matrix `A`. For any open subset of the domain,
[dominated convergence](GClosure/LocalClosure/StabilityEnergy.lean) gives recovery
by the constant sequence. The lower bound must hold along every strictly
increasing subsequence and every sequence `vₖ ⇀ u` in the weak Sobolev topology.

1. At almost every center `x` set `ξ = ∇u(x)`. On a cube `x + rQ`, pull back the
   maps and [adjust the weak limit](GClosure/LocalClosure/WeakAffineShift.lean)
   to the affine map with gradient `ξ`. The shift is `ξ − ∇u(x + ry)`.
   [H7 and coercivity](GClosure/LocalClosure/GradientShift.lean) bound its cost,
   and [gradient differentiation](GClosure/LocalClosure/GradientDifferentiation.lean)
   makes its mean p-th power tend to zero.
2. [Extend the pulled-back densities periodically](GClosure/LocalClosure/PeriodicExtension.lean).
   At each fixed radius, [glue to the affine map](GClosure/LocalClosure/AffineCellLower.lean)
   near the boundary. Selecting a low-energy shell for each index bounds the
   unit-cell infimum by the adjusted energy up to any positive tolerance.
3. [Bounded-slope replacement](GClosure/Homogenization/UniformSlopeReplacement.lean)
   gives one matrix box for all competitors below the frozen energy, independent
   of radius and index. [Periodic Lipschitz tests](GClosure/LocalClosure/PeriodicQuasiconvexity.lean)
   then give the [comparison with the frozen density](GClosure/LocalClosure/CellStability.lean).
4. [Take the lower limits in order](GClosure/LocalClosure/StabilityLimits.lean).
   At fixed radius the [error on the matrix box](GClosure/LocalClosure/CompactStability.lean)
   vanishes as the index grows. Then the freezing and gradient errors vanish as
   the radius shrinks. [Integrating over the centers](GClosure/LocalClosure/LocalFatou.lean)
   gives the lower bound on the open set.

The argument uses no boundary regularity of the open subset and no compactness
or homogenization assumption. It proves the sequential Γ-convergence used in
`GammaConvergesOn`.

## How H3 implies H5

The freezing step in Theorem 1.1 corresponds to Babadjian–Barchiesi, Lemma 2.3.
Let `1 < p < ∞`, let `Ω` be bounded and open, and take `f ∈ 𝓕(α, p, Ω)`.
Assume that `f(x, ·)` is quasiconvex for almost every `x ∈ Ω`. In the
[application to Theorem 1.1](GClosure/LocalClosure/BlowUp.lean#L124), H6
supplies this hypothesis for the effective density. Then at almost every
`x₀ ∈ Ω`, the densities `f(x₀ + ρₖ y, ξ)` Γ-converge on the unit cube to
`f(x₀, ξ)` for **every** sequence of positive scales tending to zero.

1. [Lebesgue differentiation](GClosure/LocalClosure/FreezingPoints.lean) gives
   convergence in `L¹` at each fixed matrix. Intersect the full-measure sets for
   a countable dense sequence of matrices before choosing the scales. Capping the
   first few scales keeps all the cubes in `Ω` without changing the tail.
2. From any subsequence, [one further subsequence](GClosure/LocalClosure/CountableL1.lean)
   converges almost everywhere at all the chosen matrices. H7 extends convergence
   to every matrix on the same full-measure set in the unit cube. H3 now applies.
3. [The subsequence criterion on a box](GClosure/LocalClosure/BoxUrysohn.lean)
   gives Γ-convergence of the whole sequence. The uniform recovery bound from
   the proof of H4 keeps the weakly convergent recovery sequences in a common
   ball after dropping finitely many terms. This step uses no compactness
   assumption H1.

The proof also gives [a stability result on boxes](GClosure/LocalClosure/Freezing.lean)
for spatially varying limits. If all densities belong to the same growth
class and the approximating densities are quasiconvex almost everywhere,
H3 gives Γ-convergence from `L¹` convergence at a dense sequence of matrices.

## Why a localized Γ-limit has quasiconvex density

The paper invokes weak lower semicontinuity at lines 881–882. The Lean proof
of [H6](GClosure/LocalClosure/EffectiveQuasiconvexity.lean) works in the
original range `1 < p < ∞`, including zero-dimensional matrix spaces.

1. [Lower semicontinuity on a box](GClosure/LocalClosure/GammaLimitLSC.lean)
   follows by choosing a diagonal of recovery sequences. The uniform Sobolev
   bound from H4 lets a countable family of dual tests detect weak convergence.
2. [Differentiate the density](GClosure/LocalClosure/UniformFreezingPoints.lean)
   in the supremum norm on each compact matrix box of integer radius. This
   fixes a full-measure set of points before choosing a matrix or test map.
3. [Extend a test map periodically](GClosure/LocalClosure/PeriodicTest.lean)
   and [rescale it](GClosure/LocalClosure/OscillatingTest.lean). The resulting
   maps converge weakly to the affine map. Their gradients stay in one box
   and their energy for the frozen density is independent of the frequency.
4. [Compare the energies](GClosure/LocalClosure/FrozenComparison.lean) on each
   rescaled cube. The same error controls the affine and oscillating gradients.
   First take the weak limit on that cube, then shrink it. Both errors vanish.

This proof applies to a density whose quasiconvexity is still to be established.
It does not invoke H5, which takes quasiconvexity as a hypothesis.

## What the checks establish

- **Kernel checking.** Lean checks the proof of `main_goal` with the hypotheses in
  the table as explicit premises. The axiom list records the logical axioms used.
  It cannot establish the truth of a premise.
- **Correspondence with the paper.** M. Barchiesi reviewed the definitions
  and the precise hypotheses of the paper. Three AI-assisted reviews found no
  substantive discrepancy in the eighteen statements. The
  [formalisation report](../G_closure_formal_verification.pdf#page=21) describes the
  reviews and their scope. To check the correspondence yourself, start with the
  [table in Statements.lean](Statements.lean#L41) and compare the definitions
  and quantifiers of each proposition with the paper.

The formalisation uses the following conventions.

- A periodic density, a periodic corrector and its gradient are functions on `ℝⁿ` that are
  exactly periodic at every point, and a partition is one measurable map
  `χ : ℝⁿ → Fin N`. The paper works with classes modulo null sets and allows any values
  on the faces of the grid. Energies and weak convergence depend only on the classes. No
  Lean theorem passes from an almost-everywhere periodic representative to an exactly
  periodic one.
- Densities must be nonnegative for almost every `x`.
- Energies take values in `[0, ∞]`. For `J ≥ 1` the minimum defining `twoPhaseBest`
  is finite by upper growth and the zero corrector, so the real conversion preserves it.
- The quasiconvex envelope is the supremum of the minorants that satisfy the
  quasiconvexity inequality for the Lipschitz test maps for which the integrand is
  integrable. The lower bounds of `Theorem_1_2_envelope` and `Corollary_8_4` use
  constant minorants and do not depend on this choice.

## Status of each numbered result of the paper

| Paper | In Lean |
|---|---|
| Theorem 1.1 | The inclusion and (i) ⇒ (ii) need no literature assumptions. The identity and (ii) ⇒ (i) use H1. |
| Theorem 1.2 | All seven statements are proved without literature assumptions. |
| Theorem 2.1, Corollary 2.2 | Statements of `Statements.lean`. |
| Lemma 3.1 | The library proves a sequential version with a subsequence (`exists_bounded_slope_replacement_varying`) and a version uniform in the period and the density at a fixed slope (`exists_uniform_bounded_slope_replacement`). That `M_ε` depends on `ξ` only through `\|ξ\|` is not formalised. |
| Lemma 4.1 | `sobolev_uniform_epiliminf` fixes the centre and gives an error `η_k → 0` without a monotonicity assertion. |
| Proposition 5.1 | In the library (`lowerComparison_of_gammaConverges`). |
| Lemma 5.2 | `exists_boundary_modified_recovery_strong` constructs its own recovery sequence from the `Γ`-convergence and concludes strong `L^p` convergence. Its statement omits weak `W^{1,p}` convergence. |
| Proposition 5.3 | The second half of `Theorem_2_1` combines the lower and upper comparisons at each fixed period. |
| Lemma 6.1 | In part. If two sequences of periodic mixtures of the same phases differ on sets of vanishing measure, the [difference of their homogenized energies](GClosure/LocalClosure/PhaseStability.lean#L306) tends to zero at each fixed slope. A common limit follows if either sequence converges. The quantitative estimate (6.5), uniform in the period, is not formalised. |
| Lemma 6.2 | In part. The diagonal property on one box (former H4) is proved. The library makes simultaneous choices for the rational boxes used later. A general strictly increasing diagonal for arbitrary countable cube families is outside the formalisation. |
| Corollary 6.3 | Statement of `Statements.lean`, relative to H1. |
| Corollaries 7.1, 7.2 | Both are proved for `n > 0` and `1 < p < ∞` without any extra literature hypothesis. Corollary 7.2 adds `n > 0` to the hypotheses of Theorem 2.1. The fixed-slope estimate (7.2) holds for every `n`. |
| Remark 7.3 | The growth-class result for mixtures and `Corollary_7_1` imply the remark. There is no separate statement. |
| Remark 7.4 | `Theorem_1_2_hom_zero`, `Theorem_1_2_envelope` and `quasiconvexEnvelope_le_twoPhaseBest` give the chain of inequalities without H9. `Corollary_8_4` gives the sharp order of the error. |
| Lemma 8.1 | In part. Without H9 the library proves that no affine-periodic competitor has zero energy and that `δ_L` is positive and attained. The classification `u = Rv + b` of all zero-energy maps is outside the formalisation. |
| Lemma 8.2 | The proof of the upper estimates constructs the competitor and proves its admissibility. The full estimate and the witness are not packaged as a separate statement. |
| Lemma 8.3 | Proved in the library (`exists_competitor_lower_bound`) using planar rigidity. The estimate (8.8) is proved for the two kinds of adjacent triangles that the chain uses (across a diagonal and across a vertical edge). |
| Corollary 8.4 | `Corollary_8_4` gives the full chain unconditionally. In [FiniteFamily.lean](GClosure/Example/FiniteFamily.lean), `quasiconvexEnvelope_le_twoPhaseBest` and `corollary_8_4_upper` prove the middle and upper bounds without H9. |
| Remarks 8.5, 8.6, 8.7 | Not formalised. |

The following points are also outside the formalisation.

- The remark in Section 2 that cell values depend only on the functional on `Q`
  (lines 288–292).
- The example in Section 6 of a representative that is not localized (lines 634–648).
- The exact fractions of the diagonal sequence in Step 2 of the proof of Theorem 1.1
  (lines 874–876).
- The facts of Section 8.1 about the zero sets `SO(2) P_±` and the zero energy of `v`.
  These follow from lemmas in `Example/Wells.lean`, `Example/WellsDistance.lean` and
  `Example/UpperBound.lean` but are not assembled into theorems.

The lemmas and propositions listed above have their Lean statements in the library.

## Where the proofs differ from the paper

This list includes the later changes to Sections 6–8. The library proofs have
not been compared line by line with the paper.

1. **Lemma 6.2 and Theorem 1.1.** The library proves the one-box diagonal property
   directly by uniform comparisons. Each use combines the thresholds for the
   required boxes. In (i) ⇒ (ii) the freezing step follows from H3.
   In (ii) ⇒ (i) the paper uses Lusin and Scorza–Dragoni.
   Lean approximates `W*` on a countable dense set of matrices and uses the
   proved Lipschitz estimate to extend convergence to all matrices. Outside
   the selected cubes it keeps the limit density of a subsequence given by H1.
   It proves the fraction convergence in (6.9) but omits the integrated
   supremum estimate for the densities. Uniqueness of measures identifies a limit
   density from its integrals on rational boxes. The passage from subsequences to
   the full sequence in the localization argument uses the strong recovery in H1.
2. **Lemma 3.1.** The library proves the sequential form using smooth
   approximation on the unit torus, diagonal cap selection, a
   maximal-function estimate and one Lipschitz truncation. The uniform form used for
   Corollary 7.1 is deduced from it by contradiction. The dyadic averaging argument of the
   paper is not formalised.
3. **Theorem 2.1.** The lower bound at a fixed period is obtained from the same comparison
   with varying periods that gives the homogenized lower bound (Lemma 3.1, Lemma 4.1 and
   gluing), specialized to a constant period. The paper normalizes the mean of the
   correctors and uses coercivity and the periodic Poincaré inequality.
4. **Positivity of `δ_L`.** The proof avoids H9. Exact rigidity on one triangle comes from
   the Weyl-lemma code of the library, and the chain argument of Lemma 8.3, run with
   zero energy, shows that a zero-energy competitor would force `z^L = 1`.
5. **Lemma 8.3.** For the estimate across an edge the paper uses Poincaré and a trace
   inequality on each triangle. Lean tests the curl-free identity with a fixed bump
   function across the edge, and reduces the diagonal edge to the vertical one by an
   area-preserving shear. H9 is applied on one fixed reference triangle, after an affine
   change of variables, so no invariance of its constant is needed.
6. **Corollaries 7.1 and 7.2.** For (7.2) the paper invokes integral Γ-compactness.
   [UniformFiniteSupercell.lean](GClosure/LocalClosure/UniformFiniteSupercell.lean)
   instead considers a sequence of putative counterexamples, indexed so that each
   density fails the estimate for all periods up to its index. After bounded-slope
   replacement, take a finite cover of the triples consisting of an anchored map,
   its unit-cube energy and the homogenized value. Infinitely many densities meet
   the same subset of the cover. The tile comparison transfers one good period to
   a later density whose forbidden range includes it, a contradiction.
   [UniformSupercell.lean](GClosure/LocalClosure/UniformSupercell.lean) then compares
   all sufficiently large periods with the finite family. In the cut-off step Lean
   clamps each component `u` to `min(u(0) + M d(x), max(u(0) − M d(x), u(x)))`,
   where `d` is the distance from the complement of the cube of side `L`. The
   paper uses a multiplicative cut-off and Poincaré's inequality. Scaling gives
   Corollary 7.1. Corollary 7.2 uses this large-period estimate and Theorem 2.1
   for the homogenized values and the finitely many remaining periods.
7. **Attainment of `δ_L`.** Lean normalizes the mean of the correctors, extracts strong
   `L²` limits of the values and weak `L²` limits of the gradients, rebuilds a periodic
   corrector from the limit, and proves lower semicontinuity on the whole cell with the
   phase-dependent matrices as coefficients. The weak limit of the determinants is
   identified by a proof of the special case needed.
8. **Corollary 8.4.** Write `d_j = dist(√2 j, ℤ)`. If `k` is the nearest integer to
   `√2 j`, then `|2j² − k²| ≥ 1` implies `d_j ≥ 1/(4j)`. The paper uses Pell
   convergents for the other direction. Lean applies Mathlib's Dirichlet theorem
   to find `1 ≤ j ≤ J` with `d_j ≤ 1/(J+1)`, which forces `j ≥ J/4`. Thus the
   minimum of `d_j²/j²` for `1 ≤ j ≤ J` lies between `1/(16J⁴)` and `16/J⁴`.
   Combining this with Theorem 1.2 gives the stated bounds for the same mixture.

## Layout

| Path | Content |
|---|---|
| [Statements.lean](Statements.lean) | The definitions and the 18 propositions. Imports Mathlib only. |
| [Main.lean](Main.lean) | Proves `main_goal` from 16 library results and assembles `Corollary_6_3` and `Corollary_6_3_closure` from library theorems. |
| `GClosure/Foundations/` | Vectors, matrices, weak gradients, periodic Sobolev correctors, quasiconvexity. |
| `GClosure/Homogenization/` | Sections 2–5, including Theorem 2.1, Corollary 2.2 and tools for the proof of Corollary 7.1. |
| `GClosure/LocalClosure/` | Sections 6–7, including Theorem 1.1 and Corollaries 6.3, 7.1 and 7.2. |
| `GClosure/Example/` | Section 8, including Theorem 1.2 and Corollary 8.4. |
| `GClosure/Analysis/` | Analytic tools adapted from other Lean developments (see "Provenance"). |
| `verify.sh`, `tests/verify.sh` | Single-file verifier and its regression tests. |
| [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean) | For the comparator: `Challenge.lean` repeats the definitions of `Statements.lean` verbatim and states the 18 propositions and `MainGoal` as theorems with `sorry`; `Solution.lean` proves them from `Main.lean`. |
| [comparator.json](comparator.json), `scripts/verify-comparator.sh` | Configuration of `lake comparator` and the script that runs it. |
| [formalization.yaml](formalization.yaml) | Metadata of the formalization. |

The three files that prove Lemma 3.1 (`Homogenization/DiagonalCap`,
`Homogenization/TorusLipschitzTruncation`, `Homogenization/BoundedSlopeReplacementVarying`)
and `LocalClosure/ExactFractions.lean` are organised differently from the text of the
paper. Each has a note at its top that says how it differs.

**Intermediate results.** `Main.lean` uses the named theorems in the namespaces
`GClosure.Registry` and `GClosure.Example`. The convergence lemmas at the end of
`Homogenization/UpperBoundAndMain.lean` take the cell limits and the homogenization
lower estimate as hypotheses. These are
numerical reductions, and `Main.lean` does not use them.
`uniform_finite_supercell_approximation` proves (7.2) inside the proof of
Corollary 7.1. The corollary itself is `uniform_supercell_approximation`.

## Build and checks

Run from this folder with the pinned Mathlib dependency in `lake-manifest.json`.
Keep the manifest fixed.

```sh
lake build
lake env lean --stdin <<'LEAN'
import Main
#check GClosureMain.main_goal
#check @GClosureMain.geometricRigidity
#print axioms GClosureMain.geometricRigidity
#print GClosureStatements.GeometricRigidity
#print GClosureStatements.Theorem_1_2_lower
#print axioms GClosureMain.theorem_1_2_lower
#check @GClosureMain.periodicHomogenization_of_compactness
#print axioms GClosureMain.periodicHomogenization_of_compactness
#check @GClosureMain.quasiconvexStability
#print axioms GClosureMain.quasiconvexStability
#check @GClosureMain.freezingLemma
#print axioms GClosureMain.freezingLemma
#check @GClosureMain.gammaDiagonalProperty
#print axioms GClosureMain.gammaDiagonalProperty
#check @GClosureMain.quasiconvexLocallyLipschitz
#print axioms GClosureMain.quasiconvexLocallyLipschitz
#check @GClosureMain.freezingLemma_of_quasiconvexStability
#print axioms GClosureMain.freezingLemma_of_quasiconvexStability
#check @GClosureMain.effectiveDensityQuasiconvex
#print axioms GClosureMain.effectiveDensityQuasiconvex
#print GClosureStatements.Theorem_1_1_identity
#print GClosureStatements.Theorem_1_1_local
#print GClosureStatements.Corollary_6_3
#print GClosureStatements.MainGoal
#print GClosureStatements.Corollary_7_1
#print GClosureStatements.Corollary_7_2
#print GClosureStatements.Corollary_8_4
#print axioms GClosureMain.corollary_7_1
#print axioms GClosureMain.corollary_7_2
#print axioms GClosureMain.corollary_8_4
#print axioms GClosure.Registry.uniform_finite_supercell_approximation
#print axioms GClosure.Example.quasiconvexEnvelope_le_twoPhaseBest
#print axioms GClosure.Example.corollary_8_4_upper
#print axioms GClosureMain.main_goal
LEAN
```

The expected axiom list is `[propext, Classical.choice, Quot.sound]`. Inspect the
printed propositions to see which mathematical hypotheses each result takes.

```sh
grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|opaque)\b|^\s*axiom\b|@\[extern|set_option' Statements.lean Main.lean GClosure.lean GClosure --include='*.lean'
```

The expected matches are ten `set_option` lines. Four disable the
`linter.unusedSectionVars` linter in the adapted code of
`Analysis/Compactness/EllipticPdes/Sobolev/`. Six raise the heartbeat limit of
one declaration each in `Foundations/PeriodicCorrector2D.lean` (two),
`Foundations/PeriodicSobolev.lean`, `Homogenization/PeriodicRescalingAndMollification.lean`
and `Homogenization/TorusLipschitzTruncation.lean` (two).

**Checks on 14 December 2026.** The updated package has 154 Lean source files.
The incremental build completed all 3,414 jobs without warnings.
The proofs of H3 through H7 and H9, the implications H1 ⇒ H2 and H3 ⇒ H5, the 18
statements and their conjunction each use the three standard axioms. The scan of all 3,331 project constants visible from `Main` found
no other axioms. The dependency walk reached 2,594 project constants, including
declarations from all 151 library modules. Nanoda independently accepted the
export of the 18-statement `main_goal` and its dependencies with only those
three axioms permitted.

The [verification section of the report](../G_closure_formal_verification.pdf#page=22)
summarizes the checks and the scope of the separate Nanoda replay.
The [LaTeX source](../G_closure_formal_verification.tex) accompanies the PDF.

### Checking a returned proof file

Use the build and axiom checks above for the full project. To check a
single file, keep a separate copy of the original stub at the same relative
path under `STUBS`. Run from this folder with the imports already built.

```sh
STUBS=/path/to/stubs NS=GClosure.Example ./verify.sh GClosure/Example/FiniteFamily.lean
./tests/verify.sh
```

The verifier elaborates both files with the pinned Lean frontend. The stub can
contain unfinished theorem proofs. At least one declaration must be in `NS`.
The submission must have the same module mode and the same parsed imports as
the stub, including their order and modifiers. Both files start from the same
imported environment, with separate command states. If a proof needs a new
import, review the dependency and update the reference stub first.
The verifier compares declarations across all namespaces, including their
elaborated types and definition bodies. New helpers must be private. It rejects
Lean errors, forbidden constructs such as `sorry` and `set_option` in the
submission, and dependencies on axioms outside the three listed above.
These checks apply even to private helpers. Use trusted inputs and imports
because elaboration can execute code.

The verifier exits with a nonzero status on failure. The 16 regression tests
use temporary files and include a check that the verifier rejects a submission
whose imports change the meaning of a constant.

## Who did what

Claude Fable 5.2 (Anthropic), with Claude Opus 5.5 subagents, produced the original
plan, statements, proofs, checks and README. The following reviews covered that
development.

- Claude Opus 5.5 reviewed the plan.
- GPT-6.3 Astra reviewed the statements before the proofs.
- Three GPT-6.3 Astra readers compared the original package
  with the paper after the proofs.
- Claude Opus 5.5 reviewed the exponent restrictions
  in the original H1–H8.

A subsequent audit involved two GPT-6.3 Astra Ultra
and ten GPT-6.2 Sol Max reviewers. An Astra reviewer proposed the finite-cover
argument. Codex formalised that argument and the Dirichlet proof of Corollary 8.4
and integrated both into the library, the statements and `main_goal`.

Codex and GPT-6.2 Sol agents formalised H4. Three GPT-6.2 Sol Max agents
worked with Codex on H7. Gemini 4 Neon High reviewed both proof strategies.
Codex and three GPT-6.2 Sol Max agents derived H5 from H3. Gemini 4 Carbon High
reviewed the argument, including the scale quantifiers and recovery bounds.
Codex and three GPT-6.2 Sol Max agents proved H6. Gemini 4 Carbon High reviewed
the proof strategy, including the exceptional sets and the zero-dimensional case.
Codex and three GPT-6.2 Sol Max agents proved H3. Gemini 4 Carbon High reviewed
the proposed argument, including the order of the limits and boundary gluing.
Codex and three GPT-6.2 Sol Max agents derived H2 from H1. Gemini 4 Carbon High
reviewed the argument, including the spatial rescaling and exceptional sets.
Codex and three GPT-6.2 Sol Max agents proved H9. Gemini 4 Carbon High reviewed
the proposed complex-analytic argument and the change of area in the boundary layers.

The reviews of proof strategies described above were carried out by AI systems.
The author's review covered the definitions and the precise hypotheses of the paper.

## Provenance

`GClosure/Analysis/` contains proofs adapted from three Lean developments, without adding
them as dependencies. The licence of each source is in its subfolder, and
`Analysis/Compactness/PROVENANCE.md` records what was taken from EllipticPDE.

- `Analysis/Rigidity/` includes the local Weyl lemma adapted from RiemannDynamics.
  The quantitative rigidity proof adds eight modules to this folder.
- `Analysis/Compactness/` adapts the Rellich embedding from EllipticPDE.
  [Rellich.lean](GClosure/Analysis/Compactness/Rellich.lean) gives an `L²`-convergent
  subsequence for bounded sequences of zero-boundary Sobolev graphs. On bounded
  open sets it also covers `H¹`-bounded sequences of weakly differentiable functions
  with compact support in the domain. [WeakCompactnessL2.lean](GClosure/Analysis/Compactness/WeakCompactnessL2.lean)
  adapts weak sequential compactness and Mazur’s lemma from RiemannDynamics.
- `Analysis/Maximal/` adapts the weak-type estimate for the maximal function from Carleson.

`Foundations/TorusSlicing.lean` and `Homogenization/SobolevGluing.lean` adapt
code from CoarseGraining. The former also uses AVAnomalousDiffusion.

The Apache-2.0 licence is in [`../LICENSE`](../LICENSE); see also [`../NOTICE`](../NOTICE).
