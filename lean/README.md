# Graph inequalities for the nonlinear Lewis problem

This project proves two finite-graph lemmas and the pointwise localization step of the accompanying [paper](../submission/main.pdf). It also proves a conditional comparison of graph energies for finite real coordinate spaces. The scalar estimate (9) is a hypothesis of the comparison. Proving this hypothesis and establishing the main distortion theorem in Lean remain open.

## Scalar results and conventions

The vertex set is finite and nonempty. The symmetric graph weights $B_{ij}$ are nonnegative and strictly positive off the diagonal. Every vertex has mass $\pi_i>0$. The paper allows connected graphs with missing edges. The scalar lemmas below concern the positive off-diagonal case. The comparison theorem removes that restriction in its conclusion.

[Definitions](Lewis/Defs.lean) use ordered pairs. For comparison with the paper, assign each unordered edge weight to both orientations and put zero on the diagonal. Thus `energy` is twice the paper's Dirichlet energy, and `Dominates B D` expresses exactly $D\preceq B$. In the incidence condition the sum for one vertex already counts each incident edge once.

The equation numbers in a few source comments follow an earlier draft. The table matches those comments to the distributed paper.

| Paper | Draft | Lean declaration | Result |
|---|---|---|---|
| §2, Lemma 3, (3) | (2) | [`Lewis.small_exponent`](Lewis/SmallExponent.lean) | Obstacle inequality for every real $1<q<2$. The ordered sum has constant $4/(q-1)$. |
| §3, Lemma 4, (6) | (3) | [`Lewis.entropy_weights`](Lewis/EntropyWeights.lean) | For each distinct pair the squared Hellinger distance is integrable in time and has positive integral. A single choice works for every dominated graph. The ordered sum is at most $m\log N/2$. |
| §5, (12) | (7) | [`Lewis.synthesis_pointwise`](Lewis/Synthesis.lean) | The squared normalized edge difference is bounded by four times the sum of the two row averages of the squares, summed over the grid. |
| §5, (14) | (9) | [`Lewis.cutoff_bound`](Lewis/Cutoff.lean) | The truncated inputs have pointwise sum of averaged squares at most $c$ on **all** vertices. |
| §5, after (14) | after (9) | [`Lewis.local_estimate`](Lewis/LocalEstimate.lean) | With the same resolvent and edge weights, the squared normalized edge difference of the good part is at most $8c$. Set $c=\alpha^2$. |

## Proof dependencies

* [The eigenbasis](Lewis/SpectralBasis.lean) is obtained by diagonal conjugation of the weighted Laplacian. [The square root](Lewis/SpectralSquare.lean) acts by the nonnegative square roots of its eigenvalues. [The resolvent integral](Lewis/SpectralBridge.lean) gives self-adjointness and the sign of the pairing for similarly ordered functions. The change of variable $t=s^2$ reduces the scalar integral to $\int_0^\infty a/(1+s^2 a)\,ds=(\pi/2)\sqrt a$, including $a=0$. [Minimization](Lewis/ObstacleKKT.lean), [truncation](Lewis/Obstacle.lean) and [integration](Lewis/ObstacleBound.lean) then give the small-exponent estimate. The theorem constructs its operator before quantifying over the edge weights, the radii, the exponent and the input.
* [The resolvent construction](Lewis/Resolvent.lean) proves stochasticity, positivity and the differential identities from the graph hypotheses. [The entropy argument](Lewis/Entropy.lean) uses the continuous extension of $x\log x$ at zero and differentiates only for positive times. [The improper integrals](Lewis/Weights.lean) use domination of each edge by the full $B$-energy, applied first with $D=B$.
* [The transition kernels](Lewis/Evolution.lean) propagate the squared resolvent at positive times. [Hellinger contraction](Lewis/Dyadic.lean) gives the grid bound. [Backward induction](Lewis/Stopping.lean) proves the cutoff estimate. The combined theorem uses the first $n+1$ terms of a sequence of positive times with $2t_k\le t_{k+1}$. Any finite segment of a dyadic grid can be reindexed and continued in this form.

## Conditional comparison in finite dimensions

[`Lewis.Bridge.finite_comparison`](Bridge/Finite.lean) is an implication. Its analytic hypothesis is the family $\forall r>2$, [`LargeAt r`](Bridge/Finite.lean), which expresses the weighted Riesz estimate (9) in §5. [`HighScalar`](Bridge/Geometry.lean) uses the spectral root of the actual weighted Laplacian and the Hellinger lengths of the squared resolvent. It asks for an estimate on the $r$-th powers. The constant must work uniformly in the vertex set, graph, vertex masses and scalar input.

The conclusion [`ComparisonAt p`](Bridge/Finite.lean) gives, for each $1<p<\infty$, a constant $C_p>0$ for which

$$
\sum_{i,j} D_{ij}\|F_i-F_j\|_p^2\le C_p(\log |V|)^{|1-2/p|}\sum_{i,j} B_{ij}\|F_i-F_j\|_p^2.
$$

Here $V$ is any finite set with at least two vertices. The coordinate set is arbitrary and finite. The edge weights are nonnegative, symmetric, zero on the diagonal and satisfy $D\preceq B$. The constant precedes all these choices. The exponent used in (9) is $p$ for $p>2$ and $p/(p-1)$ for $1<p<2$. [`comparison_two`](Bridge/Finite.lean) treats $p=2$ without any analytic hypothesis.

1. [Centered preimages](Bridge/Preimage.lean), [weighted Hölder](Bridge/Center.lean) and [duality](Bridge/Dual.lean) transfer each scalar forward inequality to a reverse inequality at the conjugate exponent.
2. [Finite summation](Bridge/Vector.lean) applies both scalar bounds to each coordinate with the same square root. [Moment comparison](Bridge/Moments.lean) and [scaling](Bridge/Scaling.lean) recover the logarithmic power.
3. [The two cases](Bridge/Comparison.lean) use the proved obstacle and entropy estimates. In the small-exponent case the added vertex mass is the ordered $D$-energy divided by $|V|$. This makes the total mass four times the paper's unordered energy instead of three times. Only the constant changes.
4. [Perturbation](Bridge/Perturb.lean) adds $t$ to off-diagonal $B$-weights and appends $t e_i$ to point $i$. Letting $t$ decrease to zero recovers arbitrary sparse weights and repeated vectors.

The reverse-martingale argument, the full estimate (9), the passage to general $L_p([0,1])$, the Hilbert embedding, the endpoint result and the matching examples remain outside the formalization. In particular, a successful axiom check of a conditional theorem does not discharge its hypothesis.

## Reproduction

Use Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) pins transitive dependencies. With Elan installed, run these commands from this directory. The first command downloads compatible precompiled Mathlib dependencies.

```sh
lake exe cache get
lake build Bridge
lake env lean Audit.lean
lake env lean BridgeAudit.lean
```

[Audit.lean](Audit.lean) requests the axiom dependencies of the 45 scalar-project theorems, including the three main declarations `small_exponent`, `entropy_weights` and `local_estimate`. [BridgeAudit.lean](BridgeAudit.lean) checks the 28 new declarations. [LocalAudit.lean](Lewis/LocalAudit.lean) is a smaller check of the entropy and localization arguments. To repeat it after the build, run `lake env lean Lewis/LocalAudit.lean`.

## Verification of this release

A separate clean compilation covered all 40 Lean source files, including the three diagnostic files. Across the two full audits, all 73 distinct public theorem declarations listed exactly `propext`, `Classical.choice` and `Quot.sound`. An independent Lake build used a fresh Linux project directory with the pinned dependencies already available. The dependency revisions were checked against the manifest. Both `lake build Bridge` and `lake env lean BridgeAudit.lean` succeeded. The cache download itself was not tested.
