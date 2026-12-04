# Lean formalizations

The personal Lean library of [Ulrich Thiel](https://ulthiel.com/math), based on
[Mathlib](https://github.com/leanprover-community/mathlib4).
The [manual](https://ulthiel.github.io/lean-formalizations/) states the main definitions and
theorems with references and the differences to the literature. The code is in `Ulthiel/`, sorted
by topic; each of my formalized papers has a page in the manual under *Papers*.

    lake exe cache get
    lake build
    julia --project=docs --startup-file=no docs/make.jl local   # manual in docs/build

The code and the manual were written by Claude Code (claude-opus-5-5). The definitions and
conventions were chosen by Ulrich Thiel.

License: Apache 2.0, see [LICENSE](LICENSE).
