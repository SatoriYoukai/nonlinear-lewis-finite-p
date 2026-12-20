# Euclidean distortion of finite subsets of Lp at fixed finite exponents

Siyuan Li

[Paper (PDF)](submission/main.pdf) · [Single-file LaTeX source](submission/main.tex)

For every fixed real $1\le p<\infty$, the largest Euclidean distortion of a subset of $L_p([0,1])$ with at most $n$ points has order $(\log n)^{|1/2-1/p|}$. This is the finite-exponent part of [Naor and Ren, Question 1.3](https://arxiv.org/pdf/2502.10543v3#page=5). Constants may depend on $p$. The upper bound is simultaneous over all pairs of points in the given set.

Theorem 2 compares two graph Dirichlet forms under scalar domination. Its proof in Sections 2–6 covers $1<p<\infty$. The endpoint $p=1$ uses [Chang, Naor and Ren, Theorem 20](https://arxiv.org/pdf/2410.21931v3#page=14). Section 7 gives the passage from $L_1$ to finite-dimensional $\ell_1$ and the matching lower bounds.

## Formal verification

The [Lean project](lean/README.md) proves both sides of Theorem 1 for every real $1<p<\infty$, as well as its lower bound at $p=1$. It also proves Theorem 2. The only part of Theorem 1 outside this formalization is the upper bound at $p=1$.

For each real $p>1$, the [main Lean theorem](lean/Lower/Sharp.lean) gives positive constants $b_p\le A_p$ with

$$
b_p (\log n)^{|1/2-1/p|}
\le c_2^n(L_p([0,1]))\le A_p(\log n)^{|1/2-1/p|}
\qquad (n\ge 2).
$$

Both the input and the Hilbert target are real function spaces modulo almost-everywhere equality on the unit interval. [The embedding theorem](lean/Embed/Upper.lean) gives a single noncontracting map for every eligible finite set, with a simultaneous upper bound on all pairs. [The distortion theorem](lean/Embed/Distortion.lean) takes the infimum over admissible distortions and the supremum over those sets.

| Paper | Lean declaration |
| --- | --- |
| Section 2, Lemma 3, obstacle inequality below exponent two | [Lewis.small_exponent](lean/Lewis/SmallExponent.lean) |
| Section 3, Lemma 4, entropy bound for squared resolvents | [Lewis.entropy_weights](lean/Lewis/EntropyWeights.lean) |
| Section 4, Lemma 5, maximal and square function estimates | [kernel_max and kernel_square](lean/Scalar/PathEstimate.lean), [unsquare](lean/Scalar/UnSquare.lean) |
| Section 5, Lemma 6, weighted scalar estimate (9) | [Lewis.Bridge.large_at](lean/Scalar/High.lean) |
| Section 6, finite-coordinate comparison | [Lewis.Bridge.comparison_all](lean/Scalar/High.lean) |
| Theorem 2, real $L_p$ energy comparison | [Lewis.Bridge.comparison_lp](lean/Embed/Comparison.lean) |
| Section 1, separation and Hilbert realization | [separate](lean/Embed/Separate.lean), [realize](lean/Embed/Realize.lean) |
| Theorem 1, upper bound for $1<p<\infty$ | [Lewis.Bridge.embedding_upper](lean/Embed/Upper.lean), [Lewis.Bridge.distortion_upper](lean/Embed/Distortion.lean) |
| Section 7, cube and iterated quadrilateral witnesses | [cube](lean/Lower/Cube.lean), [diamond](lean/Lower/Rate.lean) |
| Theorem 1, lower bound for $1\le p<\infty$ and two-sided bounds for $1<p<\infty$ | [Lewis.Bridge.distortion_lower and Lewis.Bridge.distortion_sharp](lean/Lower/Sharp.lean) |

The proof of (9) works with positive vertex masses and strictly positive off-diagonal supply weights. The [perturbation argument](lean/Bridge/Perturb.lean) removes the latter restriction in the vector comparison. The [conditional reduction](lean/Bridge/Finite.lean) remains available separately.

The manuscript and PDF are unchanged. Their formal verification note records the earlier state at the time of writing.

## Reproducing the checks

Check the distributed files from this directory with GNU Coreutils before rebuilding.

```sh
sha256sum -c SHA256SUMS
```

For the paper, run pdfLaTeX twice. The distributed PDF was typeset with pdfTeX 1.40.29. TeX installations and build timestamps can change PDF bytes. To keep the distributed PDF intact, use a separate output directory.

```sh
mkdir -p build
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build submission/main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build submission/main.tex
```

The Lean project pins Lean 4.33.1 and the Mathlib revision in [lakefile.toml](lean/lakefile.toml). With Elan and Git installed, use the commands below on a machine with enough memory. Dependency retrieval needs network access on a fresh installation.

```sh
cd lean
lake exe cache get
lake build Lower
lake env lean Audit.lean
lake env lean BridgeAudit.lean
lake env lean ScalarAudit.lean
lake env lean EmbedAudit.lean
lake env lean LowerAudit.lean
```

[Audit.lean](lean/Audit.lean), [BridgeAudit.lean](lean/BridgeAudit.lean), [ScalarAudit.lean](lean/ScalarAudit.lean), [EmbedAudit.lean](lean/EmbedAudit.lean) and [LowerAudit.lean](lean/LowerAudit.lean) report the axioms of 219 distinct theorems. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. See the [project instructions](lean/README.md) for scope, conventions and verification details.

## Contributions

Siyuan Li set the research goals and acceptance criteria. OpenAI’s Codex, using GPT models, developed the mathematical arguments, prepared the text and Lean source, and carried out internal checks. No independent human peer review is claimed.
