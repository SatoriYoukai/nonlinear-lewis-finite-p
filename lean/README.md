# Graph inequalities for the nonlinear Lewis problem

This project proves the matching estimates of the [paper](../submission/main.pdf) for every fixed real $1<p<\infty$ in the exact unit interval model. The project also verifies the lower bound for $p=1$. The sharp upper bound at $p=1$ remains outside the formalization.

## Main results

* [`comparison_lp`](Embed/Comparison.lean) proves the graph inequality for arbitrary maps into real $L_p([0,1])$, including repeated values. The weights can be sparse.
* [`embedding_upper`](Embed/Upper.lean) chooses a positive constant $A_p$ before the integer $n\ge2$ and the set $s$ of between two and $n$ points. Membership in [`admissible s`](Embed/Upper.lean) includes a single map from $s$ to the target Hilbert space and the two metric bounds for every pair.
* [`distortion_upper`](Embed/Distortion.lean) gives $c_2^n(L_p)\le A_p(\log n)^{|1/2-1/p|}$. Here `c₂` is the infimum of admissible constants. The definition `c₂n` takes the supremum over all eligible finite sets. The proof checks nonemptiness and the necessary order bounds.
* [`distortion_lower` and `distortion_sharp`](Lower/Sharp.lean) give the matching lower bound for $1\le p<\infty$ and the two-sided estimates for $1<p<\infty$, respectively.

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

## The large-exponent scalar estimate

The statements below use the numbering in the distributed paper. The scalar hypothesis used inside the `Bridge` library is now proved in the `Scalar` library. Comments about unproved estimates in `Bridge` refer to that library in isolation.

| Paper | Lean implementation |
|---|---|
| §4, Lemma 5, (7)–(8) | [Finite reversible paths](Scalar/PathResolvent.lean) give the conditional identities. [Doob's inequality](Scalar/MaxDoob.lean), [the martingale square estimate](Scalar/Square.lean) and [conditional Jensen](Scalar/PathJensen.lean) give [the two estimates for $K$](Scalar/PathEstimate.lean). [A mean value argument](Scalar/UnSquare.lean) transfers the maximal inequality to $R$. |
| §5, (11) | [Quadratic synthesis](Scalar/Quadratic.lean) uses a telescoping multiplier bound. [The weighted spectral argument](Scalar/Frame.lean) allows an arbitrary basis in each repeated eigenspace. |
| §5, (13) | [Duality for the envelope](Scalar/MaxTheta.lean) uses both maximal estimates at exponent $r/(r-2)$. |
| §5, (10) | [The distribution estimate](Scalar/SynthWeak.lean) uses (11), (12) and (14). [Integration](Scalar/SynthIntegral.lean) and (13) give [strong synthesis](Scalar/Synth.lean). |
| §5, (9) | [Window integration](Scalar/RecoverWindow.lean) and [spectral recovery](Scalar/Recover.lean) identify the limiting edge differences. [`large_at`](Scalar/High.lean) supplies every hypothesis and fixes the constant before the graph. |

The recovery argument integrates with $du/(2u)$ on $[1,2]$ and uses $1/(2u)\le1$ before applying Jensen's inequality on that unit interval. The [scalar kernel](Scalar/RecoverKernel.lean) uses $y=\sqrt{t\lambda}$. The resulting $\gamma$ is half of the paper's normalization. The final constant on the $r$-th powers includes $\gamma^{-r}$. The zero eigenspace drops out of pairwise differences.

## Comparison in finite dimensions

[`Lewis.Bridge.finite_comparison`](Bridge/Finite.lean) is an implication. Its analytic hypothesis is the family $\forall r>2$, [`LargeAt r`](Bridge/Finite.lean), which expresses the weighted Riesz estimate (9) in §5. [`HighScalar`](Bridge/Geometry.lean) uses the spectral root of the actual weighted Laplacian and the Hellinger lengths of the squared resolvent. It asks for an estimate on the $r$-th powers. The constant must work uniformly in the vertex set, graph, vertex masses and scalar input.

[`Lewis.Bridge.comparison_all`](Scalar/High.lean) applies this implication to the proof of `LargeAt`. Its conclusion [`ComparisonAt p`](Bridge/Finite.lean) gives, for each $1<p<\infty$, a constant $C_p>0$ for which

$$
\sum_{i,j} D_{ij}\|F_i-F_j\|_p^2\le C_p(\log |V|)^{|1-2/p|}\sum_{i,j} B_{ij}\|F_i-F_j\|_p^2.
$$

Here $V$ is any finite set with at least two vertices. The coordinate set is arbitrary and finite. The edge weights are nonnegative, symmetric, zero on the diagonal and satisfy $D\preceq B$. The constant precedes all these choices. The exponent used in (9) is $p$ for $p>2$ and $p/(p-1)$ for $1<p<2$. [`comparison_two`](Bridge/Finite.lean) treats $p=2$ without any analytic hypothesis.

1. [Centered preimages](Bridge/Preimage.lean), [weighted Hölder](Bridge/Center.lean) and [duality](Bridge/Dual.lean) transfer each scalar forward inequality to a reverse inequality at the conjugate exponent.
2. [Finite summation](Bridge/Vector.lean) applies both scalar bounds to each coordinate with the same square root. [Moment comparison](Bridge/Moments.lean) and [scaling](Bridge/Scaling.lean) recover the logarithmic power.
3. [The two cases](Bridge/Comparison.lean) use the proved obstacle and entropy estimates. In the small-exponent case the added vertex mass is the ordered $D$-energy divided by $|V|$. This makes the total mass four times the paper's unordered energy instead of three times. Only the constant changes.
4. [Perturbation](Bridge/Perturb.lean) adds $t$ to off-diagonal $B$-weights and appends $t e_i$ to point $i$. Letting $t$ decrease to zero recovers arbitrary sparse weights and repeated vectors.

## From real functions to embeddings

[The model](Embed/Defs.lean) uses Mathlib's `MeasureTheory.Lp` of real functions, with Lebesgue measure restricted to $[0,1]$. Its elements are equivalence classes modulo almost-everywhere equality. The input exponent is `ENNReal.ofReal p` and the output exponent is two.

1. [The integral identity](Embed/InputGeneral.lean) places the vector of $p$-th powers of pairwise distances in the closed convex hull of scalar distance powers. More precisely, it proves membership in every closed convex set containing those vectors. [The finite moment cone](Embed/Moment.lean) is convex. [Applying the integral identity to its closure](Embed/Input.lean) and taking continuous $p$-th roots extends the finite-coordinate comparison to all input functions.
2. [Open-set separation](Embed/SeparateCore.lean) uses a relaxed box to avoid any closedness requirement on the cone of squared Euclidean distances. For a squared-energy comparison constant $C$, the inequalities on distinct pairs are $d_{ij}^2<x_{ij}<(2C+3)d_{ij}^2$. Diagonal coordinates are free in the box. [The signed weight argument](Embed/Signed.lean) turns a separating functional into symmetric nonnegative graphs by removing the diagonal and adding the transpose of each signed part. This rules out separation and yields [a finite-coordinate witness](Embed/Separate.lean).
3. [Normalized indicators of disjoint intervals](Embed/Euclidean.lean) give an isometry into real $L_2([0,1])$. [Taking square roots](Embed/Realize.lean) gives both metric bounds. [The final scaling](Embed/Scale.lean) absorbs the additive three using $\log n\ge\log 2$ and divides the exponent by two. This variant changes the multiplicative constant in the separation argument.

## Lower bounds

The formal proof gives the same powers of the logarithm as Section 7. It uses a different proof of the cube inequality and a smaller coordinate space for the iterated quadrilaterals. It also uses one common choice of integer depth.

* [Finite-coordinate realization](Lower/Isometry.lean) uses normalized indicators of disjoint subintervals to preserve all real $\ell_p$ distances. [Transfer to the supremum](Lower/Transfer.lean) preserves the cardinality by injectivity. A Hilbert map on the image of the witness set pulls back to the coordinate vectors in the witness set. The proof assigns zero elsewhere. The pairwise conditions apply only within the witness set.
* For $1\le p\le 2$, the [Boolean cube](Lower/Cube.lean) has $2^k$ points in $\{0,1\}^k$. The [antipodal inequality](Lower/CubeEnergy.lean) follows by induction on the dimension using the Hilbert quadrilateral inequality. If every squared edge length in the image is at most $L^2$, the sum of the squared distances to the antipodes is at most $2^k kL^2$. Noncontraction bounds that sum from below by $2^k k^{2/p}$.
* For $p>2$, [one quadrilateral](Lower/Corner.lean) inserts two points by displacing the midpoint by $\pm k^{-1/p}$ times half the parent edge length in a common unused coordinate. The [recursive argument](Lower/Diamond.lean) reuses the remaining coordinates in the four subtrees. Each subtree has its own estimate for the same map and the same distortion $L$. Taking unions allows point coincidences and gives at most $2\cdot4^k$ points. Starting from a unit edge, the [resulting inequality](Lower/Rate.lean) gives $k(k^{-1/p})^2\le (1+1/k)^{2k/p} L^2$. [The scalar bound](Lower/RatePower.lean) controls the accumulated factor by $e^{2/p}$.
* [The integer depth](Lower/Log.lean) is $k=\lfloor\log_8 n\rfloor$. For $k\ge1$ both cardinalities fit within $n$. For $2\le n<8$ the proof uses that distortion is at least one. The lower constant can be taken as $e^{-1/p}/(2\log 8)^{|1/2-1/p|}$.
* [The distance-coordinate map](Lower/Bounded.lean) supplies an admissible distortion $\sqrt n$ on each eligible set, including at $p=1$. This ensures that the real infimum is over a nonempty family and the set defining the supremum is bounded above. The endpoint estimate of order $\sqrt{\log n}$ is not invoked.

## Reproduction

Use Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) pins transitive dependencies. With Elan installed, run these commands from this directory. The first command downloads compatible precompiled Mathlib dependencies.

```sh
lake exe cache get
lake build Lower
lake env lean Audit.lean
lake env lean BridgeAudit.lean
lake env lean ScalarAudit.lean
lake env lean EmbedAudit.lean
lake env lean LowerAudit.lean
```

[Audit.lean](Audit.lean) checks 45 theorems in `Lewis`, [BridgeAudit.lean](BridgeAudit.lean) checks 28 in `Bridge`, [ScalarAudit.lean](ScalarAudit.lean) checks 96 in `Scalar`, [EmbedAudit.lean](EmbedAudit.lean) checks 25 in `Embed`, and [LowerAudit.lean](LowerAudit.lean) checks 25 in `Lower`. [LocalAudit.lean](Lewis/LocalAudit.lean) is a smaller overlapping check of the entropy and localization arguments. To repeat it after the build, run `lake env lean Lewis/LocalAudit.lean`.

## Verification of this release

A clean source-by-source build compiled all 98 Lean files without warnings. The six diagnostic files produced 237 reports for 219 distinct public theorems. The 18 repeated checks came from `Lewis/LocalAudit.lean`. Every theorem used a subset of `propext`, `Classical.choice` and `Quot.sound`.

An independent replay in a fresh Linux project directory verified all 101 input files, including the toolchain and both Lake configuration files. It ran `lake build Lower` and `lake env lean LowerAudit.lean` without warnings. The replay reused precompiled dependencies after checking the pinned revisions. A fresh network download of the dependency cache was not tested.
