# Euclidean distortion of finite subsets of Lp at fixed finite exponents

Siyuan Li

[Paper (PDF)](submission/main.pdf) · [Single-file LaTeX source](submission/main.tex)

For every fixed real $1\le p<\infty$, the largest Euclidean distortion of a subset of $L_p([0,1])$ with at most $n$ points has order $(\log n)^{|1/2-1/p|}$. This is the finite-exponent part of [Naor and Ren, Question 1.3](https://arxiv.org/pdf/2502.10543v3#page=5). Constants may depend on $p$. The upper bound is simultaneous over all pairs of points in the given set.

Theorem 2 compares two graph Dirichlet forms under scalar domination. Its proof in Sections 2–6 covers $1<p<\infty$. The endpoint $p=1$ uses [Chang, Naor and Ren, Theorem 20](https://arxiv.org/pdf/2410.21931v3#page=14). Section 7 gives the passage from $L_1$ to finite-dimensional $\ell_1$ and the matching lower bounds.

## Formal verification

The [Lean project](lean/README.md) verifies selected scalar estimates on finite nonempty weighted graphs with **strictly positive off-diagonal supply weights** and positive vertex masses. It uses ordered pairs, so for symmetric weights and zero diagonal the edge sums count each unordered pair twice.

| In the paper | Formal statement |
| --- | --- |
| Section 2, Lemma 3, the obstacle bound below exponent two | [Lewis.small_exponent](lean/Lewis/SmallExponent.lean) |
| Section 3, Lemma 4, positivity, integrability and the entropy bound | [Lewis.entropy_weights](lean/Lewis/EntropyWeights.lean) |
| Section 5, the pointwise bound (12) and the cutoff estimate (14) | [Lewis.synthesis_pointwise](lean/Lewis/Synthesis.lean), [Lewis.cutoff_bound](lean/Lewis/Cutoff.lean), [Lewis.local_estimate](lean/Lewis/LocalEstimate.lean) |

The restriction on the supply weights is compatible with the perturbation at the start of Section 2. The passage to the limit is part of the written proof. Neither Theorem 1 nor Theorem 2 is formalized end to end. In particular the martingale argument, the full large-exponent estimate, the passage to the vector-valued comparison and metric embedding, the endpoint theorem used at $p=1$, and the matching examples remain outside the verified scope.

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
lake build Lewis
lake env lean Audit.lean
```

[Audit.lean](lean/Audit.lean) reports the axioms of the listed declarations. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. See the [project instructions](lean/README.md) for details.

A clean project build and a separate source-by-source check succeeded with the pinned dependencies already available. All 45 axiom reports listed exactly the three permitted axioms. A fresh network download of the dependency cache was not tested.

## Contributions

Siyuan Li set the research goals and acceptance criteria. OpenAI’s Codex, using GPT models, developed the mathematical arguments, prepared the text and Lean source, and carried out internal checks. No independent human peer review is claimed.

