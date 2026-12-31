# Lean formalizations

[![](https://img.shields.io/badge/manual-stable-blue.svg)](https://ulthiel.github.io/lean-formalizations/stable/)
[![](https://img.shields.io/badge/manual-dev-blue.svg)](https://ulthiel.github.io/lean-formalizations/dev/)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25188345.svg)](https://doi.org/10.5281/zenodo.25188345)

This is the personal [Lean](https://lean-lang.org) library of
[Ulrich Thiel](https://ulthiel.com/math). It builds on
[Mathlib](https://github.com/leanprover-community/mathlib4) and extends it by topics of my
interest. The [manual](https://ulthiel.github.io/lean-formalizations/stable/) is the entry point into the
formalization, with references, comments and corrections to the literature;
[books](https://ulthiel.github.io/lean-formalizations/stable/Books/) give human-readable accounts of
parts of it.

The whole library depends only on the standard axioms of Lean and Mathlib: propositional
extensionality (`propext`), the axiom of choice (`Classical.choice`) and the soundness of
quotients (`Quot.sound`). The library contains no `sorry` (a placeholder for a missing proof).
Every pull request and every push to `master` checks this with `scripts/CheckAxioms.lean`, which
lists the axioms of every declaration of the library, and checks with `scripts/check-imports.sh`
that `Ulthiel.lean` imports every file, so that `lake build` compiles all of them.

The following commands build the library and the manual. The first downloads the compiled files
of Mathlib; without it, `lake build` compiles Mathlib from source, which takes hours. The second
builds the library, the third generates the manual locally.

    lake exe cache get
    lake build
    julia --project=docs --startup-file=no docs/make.jl local   # manual in docs/build

The code and the manual were written by Claude Code (claude-opus-5-5).

License: Apache 2.0, see [LICENSE](LICENSE).
