# Non-Abelian anyons and interferometry

[bonderson2007nonabelian](@citet) describes anyon models by F-symbols and R-symbols, that is, by
the skeletal data of a braided fusion category. The formalization follows its indexing, see
[Skeletal data](../TensorCategory/Skeletal.md) and
[Rigidity, pivotal structures and braidings](../TensorCategory/SkeletalStructures.md).

## Results

**Equation (2.6).** The F-symbols $[F^{abc}_d]_{(e,\alpha,\beta)(f,\mu,\nu)}$ are the coefficients of the change of basis between the two decompositions of the splitting space $V^{abc}_d$.\
Status: Formalized\
Manual: [Skeletal data › Fusion bases](../TensorCategory/Skeletal.md#Fusion-bases)\
Lean: [`TensorCategory.FusionBasis.Fmat`](@lean), [`TensorCategory.SkeletalData.F`](@lean)

**Equation (2.9).** The F-matrices of a fusion basis satisfy the pentagon equation.\
Status: Formalized with correction (see the [correction](#correction-equation-2.9))\
Manual: [Skeletal data › The F-matrices of a fusion basis](../TensorCategory/Skeletal.md#The-F-matrices-of-a-fusion-basis)\
Lean: [`TensorCategory.FusionBasis.data_pentagon`](@lean)

**Page 13, Equation (2.11).** Every charge $a$ has a conjugate charge $\bar a$ with $N_{a\bar a}^1=1$, and the quantum dimension is $d_a=|[F^{a\bar aa}_a]_{1,1}|^{-1}$.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › Rigid skeletal data](../TensorCategory/SkeletalStructures.md#Rigid-skeletal-data)\
Lean: [`TensorCategory.SkeletalData.IsRigid`](@lean)

**Pages 13 and 15.** Fusion with the vacuum is trivial: $N_{a1}^c=N_{1a}^c=\delta_{ac}$, and $F^{abc}_d$ is trivial when one of $a$, $b$, $c$ is the vacuum.\
Status: Formalized\
Manual: [Skeletal data › Skeletal data and the pentagon equation](../TensorCategory/Skeletal.md#Skeletal-data-and-the-pentagon-equation)\
Lean: [`TensorCategory.SkeletalData.UnitNormalized`](@lean), [`TensorCategory.FusionBasis.IsNormalized`](@lean)

**Page 15, footnote 2.** The F-matrices can be made trivial whenever one of $a$, $b$, $c$ is the unit by a gauge choice.\
Status: Formalized\
Manual: [Skeletal data › The F-matrices of a fusion basis](../TensorCategory/Skeletal.md#The-F-matrices-of-a-fusion-basis)\
Lean: [`TensorCategory.FusionBasis.normalize_isNormalized`](@lean), [`TensorCategory.FusionBasis.IsNormalized.data_unitNormalized`](@lean)

**Equation (2.54).** The R-symbols $[R^{ab}_c]_{\mu\nu}$ are the matrix entries of the braiding $V^{ab}_c\to V^{ba}_c$ in the chosen bases.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › R-symbols and the hexagon equation](../TensorCategory/SkeletalStructures.md#R-symbols-and-the-hexagon-equation)\
Lean: [`TensorCategory.SkeletalData.RSymbols`](@lean), [`TensorCategory.FusionBasis.Rmat`](@lean)

**Equations (2.57) and (2.58).** The F- and R-symbols of a braided fusion category satisfy the hexagon equations.\
Status: Formalized with correction (see the [correction](#correction-equations-2.57-and-2.58))\
Manual: [Rigidity, pivotal structures and braidings › The R-symbols of a fusion basis](../TensorCategory/SkeletalStructures.md#The-R-symbols-of-a-fusion-basis)\
Lean: [`TensorCategory.FusionBasis.Rmat`](@lean), [`TensorCategory.FusionBasis.Rmat_isBraiding`](@lean)

**Equation (2.59).** Braiding with the vacuum is trivial: $R^{1b}_b=R^{a1}_a=1$.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › Classification of braided categories by skeletal data](../TensorCategory/SkeletalStructures.md#Classification-of-braided-categories-by-skeletal-data)\
Lean: [`TensorCategory.SkeletalData.Cat.R_unit`](@lean), [`TensorCategory.skeletalR_unit`](@lean)

```correction
item: Equation (2.9)
status: formalized

The pentagon equation (2.9) is stated as
$\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\delta,\nu)]F^{abl}_e[(f,\alpha,\delta),(k,\lambda,\mu)]
=\sum_{h,\sigma,\psi,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\sigma,\psi)]F^{ahd}_e[(g,\sigma,\gamma),(k,\lambda,\rho)]
F^{bcd}_k[(h,\psi,\rho),(l,\mu,\nu)]$. With the indexing of Equation (2.6), $\delta$ is then both a
vertex $c\otimes d\to l$ and a vertex $f\otimes l\to e$, and similarly $\lambda$, $\mu$, $\nu$,
$\sigma$, $\psi$ and $\rho$ get two different types. The correct equation is
$\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\nu,\delta)]F^{abl}_e[(f,\alpha,\delta),(k,\lambda,\mu)]
=\sum_{h,\sigma,\psi,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\psi,\sigma)]F^{ahd}_e[(g,\sigma,\gamma),(k,\rho,\mu)]
F^{bcd}_k[(h,\psi,\rho),(l,\nu,\lambda)]$, with $\nu\colon c\otimes d\to l$,
$\delta\colon f\otimes l\to e$, $\lambda\colon b\otimes l\to k$, $\mu\colon a\otimes k\to e$,
$\psi\colon b\otimes c\to h$, $\sigma\colon a\otimes h\to g$ and $\rho\colon h\otimes d\to k$.
It is the pentagon equation of [Skeletal data](../TensorCategory/Skeletal.md), which the
F-matrices of a fusion basis satisfy.

Lean: [`TensorCategory.SkeletalData.Pentagon`](@lean), [`TensorCategory.FusionBasis.data_pentagon`](@lean).
```

```correction
item: Equations (2.57) and (2.58)
status: formalized

The hexagon equation (2.57) is stated as
$\sum_{\lambda,\gamma}[R^{ca}_e]_{\alpha\lambda}F^{acb}_d[(e,\lambda,\beta),(g,\mu,\gamma)][R^{cb}_g]_{\gamma\nu}
=\sum_{f,\sigma,\delta,\psi}F^{cab}_d[(e,\alpha,\beta),(f,\sigma,\delta)][R^{cf}_d]_{\sigma\psi}
F^{abc}_d[(f,\delta,\psi),(g,\mu,\nu)]$. With the indexing of Equation (2.6), $\gamma$ is then both a
vertex $a\otimes g\to d$ and a vertex $c\otimes b\to g$, $\sigma$ both $a\otimes b\to f$ and
$c\otimes f\to d$, $\delta$ both $c\otimes f\to d$ and $a\otimes b\to f$, and $\mu$ is
$c\otimes b\to g$ on the left and $b\otimes c\to g$ on the right. The correct equation is
$\sum_{\lambda,\mu}[R^{ca}_e]_{\alpha\lambda}F^{acb}_d[(e,\lambda,\beta),(g,\mu,\gamma)][R^{cb}_g]_{\mu\nu}
=\sum_{f,\sigma,\delta,\psi}F^{cab}_d[(e,\alpha,\beta),(f,\sigma,\delta)][R^{cf}_d]_{\delta\psi}
F^{abc}_d[(f,\sigma,\psi),(g,\nu,\gamma)]$, with $\lambda\colon a\otimes c\to e$,
$\mu\colon c\otimes b\to g$, $\nu\colon b\otimes c\to g$, $\gamma\colon a\otimes g\to d$,
$\sigma\colon a\otimes b\to f$, $\delta\colon c\otimes f\to d$ and $\psi\colon f\otimes c\to d$.
Equation (2.58) has the same indices with $R$ replaced by the inverse matrices and needs the same
correction. These are the hexagon equations of
[Rigidity, pivotal structures and braidings](../TensorCategory/SkeletalStructures.md#R-symbols-and-the-hexagon-equation),
which the R-symbols of a fusion basis satisfy.

Lean: [`TensorCategory.SkeletalData.IsBraiding`](@lean), [`TensorCategory.FusionBasis.Rmat_isBraiding`](@lean), [`TensorCategory.SkeletalData.Cat.braided`](@lean).
```
