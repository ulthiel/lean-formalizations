# Lean formalizations

This is the personal Lean library of [Ulrich Thiel](https://ulthiel.com/math). It builds on
[Mathlib](https://github.com/leanprover-community/mathlib4) and extends it by topics of my
interest. The
[manual](https://ulthiel.github.io/lean-formalizations/) is the entry point into the
formalization, with references, comments and corrections; *Literature* lists, for each source,
which of its results are formalized and the corrections to it.

The library contains no `sorry`, and its declarations depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` of Lean and Mathlib.

The following commands build the library and the manual. The first downloads the compiled files
of Mathlib; without it, `lake build` compiles Mathlib from source, which takes hours. The second
builds the library, the third generates the manual locally.

    lake exe cache get
    lake build
    julia --project=docs --startup-file=no docs/make.jl local   # manual in docs/build

## Checking a theorem

Every theorem in the manual is given by its Lean name, for example
`ComplexReflectionGroup.shephardTodd_classification`, with a link to its place in the source.
The link shows the file that contains the theorem, here
`Ulthiel/ComplexReflectionGroup/Classification/ShephardTodd.lean`. Its module name is the path
of the file without `.lean` and with `/` replaced by `.`, here
`Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd`. A theorem is checked in three
steps.

1. Build the module and the modules it imports (`lake build` alone builds the whole library):

   ```bash
   lake exe cache get
   lake build Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd
   ```

2. Print the axioms the theorem depends on. Write a file `Check.lean` containing

   ```lean
   import Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd
   #print axioms ComplexReflectionGroup.shephardTodd_classification
   ```

   and run `lake env lean Check.lean`. The answer should be `[propext, Classical.choice,
   Quot.sound]`, the standard axioms of Lean and Mathlib. A `sorry` anywhere in the proof would
   appear as `sorryAx`. The build of the manual checks this for every declaration it shows.

3. Read the statement. The Lean kernel guarantees that the proof proves the statement, not that
   the statement says what is intended. Whether it does depends on the definitions it uses, here
   `STClass`, `IsOfClass`, `IsUnitaryReflectionGroup` and others, which have to be compared with
   the mathematics; the manual states and links them.

The code and the manual were written by Claude Code (claude-opus-5-5).

License: Apache 2.0, see [LICENSE](LICENSE).
