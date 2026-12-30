# Covering random sets by restricted sumsets

**Juan Camilo Osorio-Oviedo** · Research manuscript · 30 December 2026

[Read the paper (PDF)](paper/cover.pdf) · [LaTeX source and references](paper/cover.tex) · [Lean statement](lean/SCMain.lean)

## What is proved

For a finite abelian group $G$ of order $N$, let $D(A)$ consist of all sums of **two distinct elements** of $A$. A cover of $R$ is a family of sets $A$ for which the union of the sets $D(A)$ equals $R$ exactly. Overlaps are allowed.

For a uniform random subset of $D(G)$, with probability tending to one the minimum cover size is

$$\Theta\!\left(\frac{N}{(\log N)^2}\right).$$

The constants and probability estimate are uniform over the groups. This removes both iterated logarithms in the question of [Alon and Zamir, Sections 7–8](https://arxiv.org/pdf/2403.16589v2#page=11), with a necessary qualification about sampling.

* When some $x+x$ is nonzero, every element is attainable and sampling from the whole group gives the result directly.
* When every $x+x$ is zero, only zero is unattainable. Exactly half of all whole-group samples have no cover. This disproves the literal whole-group assertion along the binary cubes. Conditional on representability, the stated order holds with high probability.

The manuscript also proves a covering theorem for locally bounded edge colourings with a lower bound on every colour class size. Its final mathematical section gives sharper estimates for proper colourings. The optimal leading constant for the cover size remains undetermined.

## What Lean checks

The Lean development handles the uniform group problem and its whole-group obstruction. It uses cardinalities of finite sets of outcomes. [RightOrder](lean/SCStatement.lean) requires both an upper-bound cover and a lower bound on every cover. [SCBinary](lean/SCBinary.lean) proves the obstruction for arbitrarily large cubes. [SCMain](lean/SCMain.lean) gives explicit exceptional proportions and a single threshold for all groups at any requested accuracy.

The general colouring theorem, the sharper estimates for proper colourings and the observation about ordinary sumsets in binary groups are written proofs. The finite tests below are independent checks. None is a premise in the formal argument.

## Reproduction

Use Python 3.10 or newer. For the full check, supply the actual toolchain directory containing both `lean` and `leanchecker` from Lean **4.33.1**, and the Lake packages directory of a compiled project containing [Mathlib at this revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies. The directory passed to `--packages` should contain the `mathlib` subdirectory. Only existing local dependencies are used.

```sh
python verify.py --packages /path/to/project/.lake/packages --bin /path/to/lean-4.33.1/bin --show
```

The script builds 15 modules in a new temporary directory at trust level zero, checks the axiom reports in [SCAudit](lean/SCAudit.lean), runs `leanchecker --fresh` on the main module and its imports, and compares the finite computations with the table. The check covers 88 public declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses Lean again. The revision check requires Git and a Mathlib checkout with Git metadata. If those are absent, verify the revision separately.

To run only the exhaustive checks, no Lean installation is needed.

```sh
python verify.py --finite-only
```

[The program](checks/small_groups.py) compares two ways to generate the restricted sumsets and two ways to compute the minimum cover size. It checks all 398,350 targets in the 25 abelian groups of orders 1 through 16 up to isomorphism. [The table](checks/small_groups.tsv) gives the distribution beginning at cover size zero, with impossible targets counted separately.

The PDF was built with pdfLaTeX from TeX Live 2025. Run `latexmk -pdf cover.tex` in `paper` with the packages in the preamble installed. [SHA256SUMS](SHA256SUMS) records the original file bytes, before any local line-ending conversion.

## Credit and review

OpenAI Codex selected the problem, developed the proof, wrote the manuscript and implemented the formalization for Juan Camilo Osorio-Oviedo. An AI assistant explored the lower bound and formalized the fourth-moment estimate. A separate AI reviewer compared the argument and main formal statements with the source question. No human verification, peer review or publication priority is claimed.
