# Graph inequalities for the nonlinear Lewis problem

This Lean 4 project verifies two finite-graph lemmas and the pointwise localization step of the accompanying [paper](../submission/main.pdf). The main distortion theorem and the full comparison of graph energies remain outside the formalization.

## Scope and conventions

The vertex set is finite and nonempty. The symmetric graph weights $B_{ij}$ are nonnegative and strictly positive off the diagonal. Every vertex has mass $\pi_i>0$. The paper allows connected graphs with missing edges. Its reduction by adding small positive weights to all pairs and then passing to the limit is outside this project.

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

The reverse-martingale bounds of §4, the full large-exponent Riesz estimate of §5, the comparison and duality steps, passage to $L_p([0,1])$, the endpoint estimate, and the matching examples are not verified here. No upper or lower asymptotic bound on distortion is asserted as a Lean theorem.

## Reproduction

Use Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) pins transitive dependencies. With Elan installed, run these commands from this directory. The first command downloads compatible precompiled Mathlib dependencies.

```sh
lake exe cache get
lake build Lewis
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) requests the axiom dependencies of all 45 public theorems, including the three main declarations `small_exponent`, `entropy_weights` and `local_estimate`. [LocalAudit.lean](Lewis/LocalAudit.lean) is a smaller check of the entropy and localization arguments. To repeat it after the build, run `lake env lean Lewis/LocalAudit.lean`.

## Verification of this release

A fresh Linux project directory was populated with these sources, these three configuration files and the precompiled dependency packages. The dependency revisions were checked against the manifest before building. Both `lake build Lewis` and `lake env lean Audit.lean` succeeded. All 45 reports listed exactly `propext`, `Classical.choice` and `Quot.sound`. A separate build compiled all 27 Lean source files directly against the pinned dependencies, including both diagnostic files. Neither build reused compiled files from this project. The test used the existing dependency cache, so a fresh download was not tested.
