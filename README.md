# Lean formalizations

The personal Lean library of [Ulrich Thiel](https://ulthiel.com/math). It builds on
[Mathlib](https://github.com/leanprover-community/mathlib4) and extends it by topics of my
interest. The
[manual](https://ulthiel.github.io/lean-formalizations/) is the entry point into the
formalization, with references, comments and corrections; *Literature* lists, for each source,
which of its results are formalized and the corrections to it.

    lake exe cache get
    lake build
    julia --project=docs --startup-file=no docs/make.jl local   # manual in docs/build

The code and the manual were written by Claude Code (claude-opus-5-5).

License: Apache 2.0, see [LICENSE](LICENSE).
