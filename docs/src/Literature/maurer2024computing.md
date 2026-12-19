# Computing the center of a fusion category

This page lists the results of [maurer2024computing](@citet) that are formalized and the
corrections to it, including the results from the literature on which the paper and its
implementation in TensorCategories.jl rely, under the paper's numbering. Throughout,
$\mathcal C$ is a pivotal fusion category over a field $k$ with $\dim(\mathcal C)\neq0$
[maurer2024computing; Assumption 4.1](@cite), $F$ is the forgetful functor from the center
$\mathcal Z(\mathcal C)$ and $I$ the induction functor.

The output of the implementation can be checked independently of the algorithms by the
[certificate for the simple objects of the center](../TensorCategory/CenterSimples.md#A-certificate-for-the-simple-objects).
