# Lean formalizations

This is the personal Lean library of [Ulrich Thiel](https://ulthiel.com/math). It is
developed with AI and is based on
[Mathlib](https://github.com/leanprover-community/mathlib4). The
[manual](https://ulthiel.github.io/lean-formalizations/) states the main
definitions and theorems, with references and the differences to the literature.

- `Common/`: general results, independent of any paper.
- `Papers/`: formalizations belonging to papers, one directory per paper.

`Papers` may import `Common`, but not conversely, and papers do not import
each other. A paper refers to a fixed commit or tag.

Build with

    lake exe cache get
    lake build

Build the manual with

    julia --project=docs --startup-file=no docs/make.jl local

and open `docs/build/index.html`.

## AI use

The Lean code and the documentation were written by Claude Code
(claude-opus-5-5). The definitions and conventions were chosen by Ulrich Thiel.

## License

Apache License 2.0, see [LICENSE](LICENSE).
