# Checking skeletal data

The theorems of [Skeletal data](Skeletal.md) and
[Rigidity, pivotal structures and braidings](SkeletalStructures.md) give two checks by finite
computations; TensorCategories.jl implements them as
`certify`.

**Skeletal data.** If skeletal data satisfy the pentagon equation, have invertible F-matrices, are
normalized at the unit and are rigid, their category is a fusion category. Nonzero P-symbols that
satisfy the pivotal equations for all entries are those of exactly one pivotal structure, and
R-symbols defining a braiding give a braiding.

**A skeleton of a category.** Let $\mathcal C$ be semisimple with finitely many simple objects, let
$X_i$ be objects with scalar endomorphisms and $\operatorname{Hom}(X_i,X_j)=0$ for $i\neq j$, such
that every simple object is isomorphic to some $X_i$, and let $s_\mu$, $p_\mu$ be a fusion basis on
the $X_i$ normalized at the unit. If its F-matrices are the F-matrices of skeletal data $D$, the
functor of the basis is a monoidal equivalence from the category of $D$ to $\mathcal C$. If
$\mathcal C$ is braided and the R-matrices of the basis are the R-symbols of $D$, the equivalence is
braided. If $\mathcal C$ is rigid, the data $D$ are rigid, because the equivalence pulls back
the duals of $\mathcal C$. If $\mathcal C$ is moreover pivotal, the P-symbols of its pivotal
structure in this basis are $p_a=\varphi_a\dim X_a$. If the category of $D$ carries the pivotal structure with these
P-symbols, the equivalence is a pivotal functor (see [Pivotal functors](@ref)); in particular it
preserves left traces.

The trace of an endomorphism $f$ is the sum of its diagonal entries $f_c[v,v]$ weighted by
$\dim X_c$, on both sides, and $\dim X_c=p_c/\varphi_c$ on both sides because the two bases have the
same F-matrices. So the equivalence preserves traces, in particular the dimensions of the simple
objects, which are nonzero. The dimension criterion for pivotal functors applies.

```lean-decl
TensorCategory.SkeletalData.IsMonoidal
TensorCategory.SkeletalData.IsRigid
TensorCategory.SkeletalData.Cat.isFusion
TensorCategory.SkeletalData.Cat.pivotalEquiv
TensorCategory.SkeletalData.Cat.braided
TensorCategory.FusionBasis.functor_isEquivalence
TensorCategory.FusionBasis.monoidal
TensorCategory.FusionBasis.functorBraided
TensorCategory.FusionBasis.isRigid_of_isNormalized
TensorCategory.FusionBasis.leftDim_eq
TensorCategory.FusionBasis.leftTrace_functor_map
TensorCategory.FusionBasis.functor_isPivotalFunctor
```
