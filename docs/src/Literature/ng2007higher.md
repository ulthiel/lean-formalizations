# Higher Frobenius–Schur indicators for pivotal categories

[ng2007higher](@citet) introduce higher Frobenius–Schur indicators for pivotal categories. Of
their preliminaries, the duality transformation of a monoidal functor and the behaviour of traces
under monoidal functors are formalized, see
[Pivotal and spherical categories](../TensorCategory/Pivotal.md).

## Results

**Section 1.** The duality transformation of a monoidal functor, and monoidal functors preserving the pivotal structure.\
Status: Formalized\
Manual: [Pivotal and spherical categories › Pivotal functors](../TensorCategory/Pivotal.md#Pivotal-functors)\
Lean: [`TensorCategory.mapExactPairing`](@lean), [`TensorCategory.dualityIso`](@lean), [`TensorCategory.IsPivotalFunctor`](@lean)

**Lemma 6.1.** Monoidal functors preserve traces up to the duality transformation.\
Status: Partially formalized (the case of pivotal functors)\
Manual: [Pivotal and spherical categories › Monoidal functors preserve traces](../TensorCategory/Pivotal.md#Monoidal-functors-preserve-traces)\
Lean: [`TensorCategory.map_qtrace`](@lean), [`TensorCategory.IsPivotalFunctorAt.map_leftTrace`](@lean)
